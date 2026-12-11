#!/usr/bin/env python3
"""Reference checker for GKPC v1 certificates (15x15 freestyle gomoku, Black wins).

This file is deliberately self-contained (standard library only) and written
for readability.  Every rule it applies is stated and proved in
../../docs/定理与引理.md; the byte layout is specified in ../../docs/证书格式.md.

Terminology (see the lemma document):
  * window      - five consecutive cells on one line (572 of them);
  * FP_c(X)     - five-points of colour c: empty cells p such that some window
                  through p has its other four cells occupied by c;
  * F4_c(X)     - empty cells q lying in a window that holds exactly three
                  stones of c and two empty cells (q and one more);
  * budget      - number of plies Black may still use, counted from the
                  position under consideration, up to and including the
                  black stone that completes five.

Exit status: 0 = ACCEPT, 1 = REJECT, 2 = usage error or unreadable file.
"""

import hashlib
import sys

N = 15
CELLS = N * N
EMPTY, BLACK, WHITE = 0, 1, 2
MAX_VCF_CAP = 12
MAX_LINE = 32
MAX_DEFAULTS = 4
MAX_DEF_DEPTH = 4
MAX_BOUND = 225
TAG_MOVE, TAG_VCF, TAG_WHITE = 1, 2, 3


class Reject(Exception):
    """A certificate defect.  `code` is the stable error code of the spec."""

    def __init__(self, code, detail):
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def label(cell):
    """Cell index (row-major from the top-left corner) to a label like 'H8'."""
    return "ABCDEFGHIJKLMNO"[cell % N] + str(N - cell // N)


# ---------------------------------------------------------------- geometry

def _windows():
    out = []
    for r in range(N):
        for c in range(N):
            for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
                rr, cc = r + 4 * dr, c + 4 * dc
                if 0 <= rr < N and 0 <= cc < N:
                    out.append(tuple((r + i * dr) * N + (c + i * dc) for i in range(5)))
    return out


WINDOWS = _windows()
assert len(WINDOWS) == 572
WINDOWS_AT = [[] for _ in range(CELLS)]
for _wi, _w in enumerate(WINDOWS):
    for _cell in _w:
        WINDOWS_AT[_cell].append(_wi)


def _symmetry_tables():
    """SYM[s][cell]: image of a cell under dihedral map s (certificate format, section 2)."""
    maps = (
        lambda r, c: (r, c),
        lambda r, c: (c, N - 1 - r),
        lambda r, c: (N - 1 - r, N - 1 - c),
        lambda r, c: (N - 1 - c, r),
        lambda r, c: (r, N - 1 - c),
        lambda r, c: (N - 1 - r, c),
        lambda r, c: (c, r),
        lambda r, c: (N - 1 - c, N - 1 - r),
    )
    tables = []
    for f in maps:
        t = []
        for cell in range(CELLS):
            r, c = f(cell // N, cell % N)
            t.append(r * N + c)
        tables.append(t)
    return tables


SYM = _symmetry_tables()
SYM_INVERSE = (0, 3, 2, 1, 4, 5, 6, 7)
for _s in range(8):
    assert all(SYM[SYM_INVERSE[_s]][SYM[_s][c]] == c for c in range(CELLS))


def bits(mask):
    """Cell indices present in an integer bit mask, ascending."""
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def map_mask(s, mask):
    out = 0
    for cell in bits(mask):
        out |= 1 << SYM[s][cell]
    return out


# ---------------------------------------------------------------- board

class Board:
    """A position: one colour per cell plus per-window stone counts."""

    def __init__(self, black_mask=0, white_mask=0):
        self.cell = [EMPTY] * CELLS
        self.count = {BLACK: [0] * len(WINDOWS), WHITE: [0] * len(WINDOWS)}
        self.mask = {BLACK: 0, WHITE: 0}
        for p in bits(black_mask):
            self.place(p, BLACK)
        for p in bits(white_mask):
            self.place(p, WHITE)

    def key(self):
        return (self.mask[BLACK], self.mask[WHITE])

    def place(self, p, colour):
        assert self.cell[p] == EMPTY
        self.cell[p] = colour
        self.mask[colour] |= 1 << p
        cnt = self.count[colour]
        for wi in WINDOWS_AT[p]:
            cnt[wi] += 1

    def remove(self, p):
        colour = self.cell[p]
        assert colour != EMPTY
        self.cell[p] = EMPTY
        self.mask[colour] &= ~(1 << p)
        cnt = self.count[colour]
        for wi in WINDOWS_AT[p]:
            cnt[wi] -= 1

    def stones(self, colour):
        return bin(self.mask[colour]).count("1")

    def empties(self):
        return [p for p in range(CELLS) if self.cell[p] == EMPTY]

    def has_five(self, colour):
        return any(n == 5 for n in self.count[colour])

    def five_points(self, colour):
        """FP_colour: empty cells completing a five for `colour`."""
        own, opp = self.count[colour], self.count[BLACK + WHITE - colour]
        out = set()
        for wi, w in enumerate(WINDOWS):
            if own[wi] == 4 and opp[wi] == 0:
                for p in w:
                    if self.cell[p] == EMPTY:
                        out.add(p)
        return out

    def four_cells(self, colour):
        """Fours_colour: empty cells in a window with 3 stones of colour + 2 empty."""
        own, opp = self.count[colour], self.count[BLACK + WHITE - colour]
        out = set()
        for wi, w in enumerate(WINDOWS):
            if own[wi] == 3 and opp[wi] == 0:
                for p in w:
                    if self.cell[p] == EMPTY:
                        out.add(p)
        return out


# ---------------------------------------------------------------- VCF

class VcfOracle:
    """Exact evaluation of the predicate VCF_k (lemma document, Definition 7).

    Memo entries are keyed by the full position, so no hash collision can
    change an answer.  `lo_true[key]` is the least k known true,
    `hi_false[key]` the largest k known false (VCF_k is monotone in k).
    """

    def __init__(self):
        self.lo_true = {}
        self.hi_false = {}
        self.calls = 0

    def vcf(self, board, k):
        """Black to move on `board` (which has no five on it)."""
        if k <= 0:
            return False
        if board.five_points(BLACK):
            return True
        if k == 1:
            return False
        key = board.key()
        t = self.lo_true.get(key)
        if t is not None and t <= k:
            return True
        f = self.hi_false.get(key)
        if f is not None and f >= k:
            return False
        self.calls += 1
        result = self._expand(board, k)
        if result:
            if t is None or k < t:
                self.lo_true[key] = k
        elif f is None or k > f:
            self.hi_false[key] = k
        return result

    def _expand(self, board, k):
        threats = board.five_points(WHITE)
        if len(threats) >= 2:
            return False
        candidates = sorted(threats) if threats else sorted(board.four_cells(BLACK))
        for m in candidates:
            board.place(m, BLACK)
            try:
                if board.five_points(WHITE):
                    continue
                fives = board.five_points(BLACK)
                if not fives:
                    continue
                if len(fives) >= 2:
                    return True
                (f,) = fives
                board.place(f, WHITE)
                try:
                    if self.vcf(board, k - 1):
                        return True
                finally:
                    board.remove(f)
            finally:
                board.remove(m)
        return False


# ---------------------------------------------------------------- parsing

class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def u8(self):
        if self.pos >= len(self.data):
            raise Reject("E_TRUNCATED", "unexpected end of file")
        v = self.data[self.pos]
        self.pos += 1
        return v

    def u32(self):
        v = 0
        for i in range(4):
            v |= self.u8() << (8 * i)
        return v

    def cell(self, what):
        v = self.u8()
        if v >= CELLS:
            raise Reject("E_CELL", f"{what}: cell {v} out of range")
        return v

    def varint(self):
        value, shift, length = 0, 0, 0
        while True:
            byte = self.u8()
            length += 1
            value |= (byte & 0x7F) << shift
            if not byte & 0x80:
                break
            shift += 7
            if length == 5:
                raise Reject("E_VARINT", "varint longer than 5 bytes")
        if length > 1 and byte == 0:
            raise Reject("E_VARINT", "non-minimal varint")
        if value >= 1 << 32:
            raise Reject("E_VARINT", "varint exceeds 32 bits")
        return value


class Node:
    __slots__ = ("tag", "bound", "move", "line", "defaults", "explicit")

    def __init__(self, tag, bound, move=None, line=(), defaults=(), explicit=()):
        self.tag, self.bound, self.move = tag, bound, move
        self.line, self.defaults, self.explicit = line, defaults, explicit


def parse(data):
    rd = Reader(data)
    if bytes(rd.u8() for _ in range(4)) != b"GKPC":
        raise Reject("E_MAGIC", "bad magic")
    if rd.u8() != 1:
        raise Reject("E_VERSION", "unsupported version")
    if rd.u8() != N:
        raise Reject("E_BOARD", "board size must be 15")
    if rd.u8() != 0:
        raise Reject("E_RULE", "rule must be 0 (freestyle)")
    cap = rd.u8()
    if cap > MAX_VCF_CAP:
        raise Reject("E_VCFCAP", f"vcf_cap {cap} > {MAX_VCF_CAP}")
    count = rd.u32()
    if count == 0:
        raise Reject("E_NODECOUNT", "no nodes")
    root_id = rd.u32()
    if root_id >= count:
        raise Reject("E_ROOTID", "root id out of range")
    root_sym = rd.u8()
    if root_sym >= 8:
        raise Reject("E_ROOTSYM", "root symmetry out of range")
    black = [rd.cell("root black") for _ in range(rd.u8())]
    white = [rd.cell("root white") for _ in range(rd.u8())]

    def read_line(nid):
        length = rd.u8()
        if length > MAX_LINE:
            raise Reject("E_LINELEN", f"node {nid}: line length {length}")
        return tuple(rd.cell(f"node {nid} line") for _ in range(length))

    def read_templates(nid, depth):
        """A list of default templates (move, line, sub-templates) at `depth`."""
        n = rd.u8()
        if n > MAX_DEFAULTS:
            raise Reject("E_DEFCOUNT", f"node {nid}: {n} default replies")
        if n and depth > MAX_DEF_DEPTH:
            raise Reject("E_DEFDEPTH", f"node {nid}: default templates nested too deep")
        out = []
        for _ in range(n):
            d = rd.cell(f"node {nid} default")
            line = read_line(nid)
            out.append((d, line, read_templates(nid, depth + 1)))
        return tuple(out)

    nodes = []
    for nid in range(count):
        tag = rd.u8()
        if tag not in (TAG_MOVE, TAG_VCF, TAG_WHITE):
            raise Reject("E_TAG", f"node {nid}: unknown tag {tag}")
        bound = rd.u8()
        if bound < 1 or bound > MAX_BOUND:
            raise Reject("E_BOUND", f"node {nid}: bound {bound} out of range")
        if tag == TAG_VCF:
            nodes.append(Node(tag, bound))
            continue
        move = rd.cell(f"node {nid} move") if tag == TAG_MOVE else None
        line = read_line(nid)
        defaults = read_templates(nid, 1)
        explicit = []
        previous = -1
        for _ in range(rd.u8()):
            w = rd.cell(f"node {nid} reply")
            if w <= previous:
                raise Reject("E_ORDER", f"node {nid}: replies not strictly increasing")
            previous = w
            ref = rd.varint()
            child, sym = ref >> 3, ref & 7
            if child >= count:
                raise Reject("E_REF", f"node {nid}: child {child} out of range")
            explicit.append((w, child, sym))
        nodes.append(Node(tag, bound, move, line, tuple(defaults), tuple(explicit)))
    if rd.pos != len(data):
        raise Reject("E_TRAILING", "bytes after the last node")
    return cap, root_id, root_sym, black, white, nodes


# ---------------------------------------------------------------- checking

def pass_line(board, line):
    """Lemma document, Definition 8: validate a pass line on a copy of `board` (White to move).

    Returns (k, R) for a valid line, or a string naming the first defect.
    """
    x = Board(*board.key())
    relevant = set()
    k = len(line)
    for i, m in enumerate(line):
        if x.cell[m] != EMPTY:
            return f"move {i + 1} occupied"
        if not x.five_points(WHITE) <= {m}:
            return f"move {i + 1} ignores a white five-point"
        if m in x.five_points(BLACK):
            return f"move {i + 1} completes five"
        relevant |= x.four_cells(WHITE)
        relevant.add(m)
        x.place(m, BLACK)
        fives = x.five_points(BLACK)
        if not fives:
            return f"move {i + 1} makes no four"
        if x.five_points(WHITE):
            return f"move {i + 1} leaves a white five-point"
        if i < k - 1:
            if len(fives) != 1:
                return f"move {i + 1} must leave exactly one five-point"
            (f,) = fives
            relevant.add(f)
            x.place(f, WHITE)
        else:
            if len(fives) < 2:
                return "does not end with two five-points"
            relevant |= fives
    return k, relevant


class Checker:
    def __init__(self, cap, nodes):
        self.cap = cap
        self.nodes = nodes
        self.position = [None] * len(nodes)  # node-frame (black, white) masks
        self.oracle = VcfOracle()
        self.stats = dict(b_move=0, b_five=0, b_vcf=0, w_node=0, refs=0, sym_refs=0, revisits=0,
                          replies=0, explicit=0, imm=0, null=0, vcf=0, dflt=0)

    # A reference from a parent: the child's node-frame position mapped by
    # `sym` must equal `actual`; its claimed bound must fit the budget.
    def visit(self, nid, sym, actual, budget):
        st = self.stats
        st["refs"] += 1
        if sym:
            st["sym_refs"] += 1
        inv = SYM_INVERSE[sym]
        local = (map_mask(inv, actual[0]), map_mask(inv, actual[1]))
        first = self.position[nid] is None
        if first:
            self.position[nid] = local
        elif self.position[nid] != local:
            raise Reject("E_SYMPOS", f"node {nid}: position does not match reference")
        node = self.nodes[nid]
        if node.bound > budget:
            raise Reject("E_BOUNDGT", f"node {nid}: bound {node.bound} exceeds budget {budget}")
        if not first:
            st["revisits"] += 1
            return
        self.verify(nid, Board(*local))

    def verify(self, nid, board):
        node = self.nodes[nid]
        nb, nw = board.stones(BLACK), board.stones(WHITE)
        if node.tag == TAG_WHITE:
            if nb != nw + 1:
                raise Reject("E_SIDE", f"node {nid}: white node but black to move")
            self.stats["w_node"] += 1
            self.white_part(nid, board, node.bound, node)
            return
        if nb != nw:
            raise Reject("E_SIDE", f"node {nid}: black node but white to move")
        if node.tag == TAG_VCF:
            self.stats["b_vcf"] += 1
            k = min((node.bound + 1) // 2, self.cap)
            if not self.oracle.vcf(board, k):
                raise Reject("E_VCFFAIL", f"node {nid}: no VCF within {k} black moves")
            return
        m = node.move
        if board.cell[m] != EMPTY:
            raise Reject("E_NOTEMPTY", f"node {nid}: move {label(m)} is occupied")
        if m in board.five_points(BLACK):
            if node.line or node.defaults or node.explicit:
                raise Reject("E_EXTRA", f"node {nid}: data after a five-completing move")
            self.stats["b_five"] += 1
            return
        self.stats["b_move"] += 1
        board.place(m, BLACK)
        self.white_part(nid, board, node.bound - 1, node)

    def vcf_after(self, board, w, k):
        """VCF_k for Black after White plays w on `board`."""
        if k < 2:
            return False
        board.place(w, WHITE)
        ok = self.oracle.vcf(board, k)
        board.remove(w)
        return ok

    def default_ok(self, board, w, template, budget):
        """Rule DEF (lemma document, Lemma 12): reply w answered by a default template.

        `board` has White to move; `budget` counts plies from it.  The
        template (d, line, subs) is re-verified concretely after w.
        """
        d, line, subs = template
        if budget < 2 or d == w or board.cell[d] != EMPTY:
            return False
        board.place(w, WHITE)
        try:
            if d in board.five_points(BLACK):
                return True
            board.place(d, BLACK)
            try:
                if board.five_points(WHITE):
                    return False
                inner = budget - 2
                relevant = None
                if line:
                    res = pass_line(board, line)
                    if isinstance(res, str) or 2 * res[0] + 2 > inner:
                        return False
                    relevant = res[1]
                fives = board.five_points(BLACK)
                kmax = min(inner // 2, self.cap)
                empties = board.empties()
                if not empties:
                    return False
                for v in empties:
                    if inner >= 2 and fives - {v}:
                        continue
                    if relevant is not None and v not in relevant:
                        continue
                    if self.vcf_after(board, v, kmax):
                        continue
                    if any(self.default_ok(board, v, t, inner) for t in subs):
                        continue
                    return False
                return True
            finally:
                board.remove(d)
        finally:
            board.remove(w)

    def white_part(self, nid, board, budget, node):
        """White to move on `board`; every legal reply must be covered."""
        st = self.stats
        empties = board.empties()
        if not empties:
            raise Reject("E_FULL", f"node {nid}: board full (draw)")
        if board.five_points(WHITE):
            raise Reject("E_WHITEFIVEPT", f"node {nid}: White has a five-point")
        relevant = None
        if node.line:
            res = pass_line(board, node.line)
            if isinstance(res, str):
                raise Reject("E_LINE", f"node {nid}: pass line {res}")
            k, relevant = res
            if 2 * k + 2 > budget:
                raise Reject("E_LINEBOUND", f"node {nid}: pass line needs {2 * k + 2} > {budget}")
        black_fives = board.five_points(BLACK)
        children = {w: (child, sym) for w, child, sym in node.explicit}
        kmax = min(budget // 2, self.cap)
        for w in range(CELLS):
            if board.cell[w] != EMPTY:
                if w in children:
                    raise Reject("E_NOTEMPTY", f"node {nid}: explicit reply {label(w)} occupied")
                continue
            st["replies"] += 1
            if w in children:
                st["explicit"] += 1
                child, sym = children[w]
                board.place(w, WHITE)
                actual = board.key()
                board.remove(w)
                self.visit(child, sym, actual, budget - 1)
                continue
            if budget >= 2 and black_fives - {w}:
                st["imm"] += 1
                continue
            if relevant is not None and w not in relevant:
                st["null"] += 1
                continue
            if self.vcf_after(board, w, kmax):
                st["vcf"] += 1
                continue
            if any(self.default_ok(board, w, t, budget) for t in node.defaults):
                st["dflt"] += 1
                continue
            raise Reject("E_UNDISCHARGED", f"node {nid}: white reply {label(w)} not covered")


def check(data):
    """Return (checker, root bound, root side, #black, #white) or raise Reject."""
    cap, root_id, root_sym, black, white, nodes = parse(data)
    bmask = wmask = 0
    for p in black:
        if bmask >> p & 1:
            raise Reject("E_ROOTPOS", "duplicate black root stone")
        bmask |= 1 << p
    for p in white:
        if wmask >> p & 1 or bmask >> p & 1:
            raise Reject("E_ROOTPOS", "duplicate or overlapping white root stone")
        wmask |= 1 << p
    if len(black) not in (len(white), len(white) + 1):
        raise Reject("E_ROOTPOS", "stone counts impossible with Black moving first")
    root_board = Board(bmask, wmask)
    if root_board.has_five(BLACK) or root_board.has_five(WHITE):
        raise Reject("E_ROOTPOS", "root position already contains a five")
    checker = Checker(cap, nodes)
    checker.visit(root_id, root_sym, (bmask, wmask), MAX_BOUND)
    unreached = sum(1 for p in checker.position if p is None)
    if unreached:
        raise Reject("E_UNREACHABLE", f"{unreached} node(s) not reachable from the root")
    side = "black" if len(black) == len(white) else "white"
    return checker, nodes[root_id].bound, side, len(black), len(white)


def main(argv):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(newline="\n")   # format 7.1: lines end in LF only, also on Windows
    if len(argv) != 2:
        print("usage: gkpc_check.py CERTIFICATE.gkpc", file=sys.stderr)
        return 2
    try:
        with open(argv[1], "rb") as fh:
            data = fh.read()
    except OSError as err:
        print(f"cannot read {argv[1]}: {err}", file=sys.stderr)
        return 2
    print(f"sha256 {hashlib.sha256(data).hexdigest()}")
    print(f"bytes {len(data)}")
    try:
        checker, bound, side, nb, nw = check(data)
    except Reject as err:
        print(f"REJECT {err.code} {err.detail}")
        return 1
    s = checker.stats
    nodes = s["b_move"] + s["b_five"] + s["b_vcf"] + s["w_node"]
    print(f"root side={side} black={nb} white={nw} vcf_cap={checker.cap}")
    print(f"nodes {nodes} b_move={s['b_move']} b_five={s['b_five']} b_vcf={s['b_vcf']} w_node={s['w_node']}")
    print(f"refs {s['refs']} symmetric={s['sym_refs']} revisits={s['revisits']}")
    print(f"replies {s['replies']} explicit={s['explicit']} imm={s['imm']} null={s['null']} "
          f"vcf={s['vcf']} def={s['dflt']}")
    print(f"ACCEPT root_bound={bound}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
