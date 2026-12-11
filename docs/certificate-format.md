English translation of [证书格式.md](证书格式.md) (GKPC v1.1). Where the two differ, the Chinese text is authoritative.

# GKPC certificate format v1.1

GKPC (Gomoku Proof Certificate) records a proof that "in 15×15 freestyle gomoku, from a given position, Black wins by force within $d$ plies". The mathematical meaning of each rule and its proof are in the rules document (Appendix A of the paper and [定理与引理.md](定理与引理.md)) (below, §n refers to a section of that document). Checkers read the binary file. JSON is only an equivalent notation for humans and for small examples; `tools/gkpc_tool.py` converts in both directions.

**Relation between v1.1 and v1.** The byte format is unchanged. The version byte in the file header is still 1. v1.1 pins down the order of reading and of error reports, the scan range, the output format and the counting conventions, so that any checker written from this document and the rules document (Appendix A of the paper and [定理与引理.md](定理与引理.md)) gives the same exit code and error code on any input.

## 1. Design points

* **Directed acyclic graph.** Nodes are stored by index. A child node is referenced by "index + symmetry index". So the same position reached by different move orders (a transposition), and positions that become identical under a symmetry transformation, can share one node. The checker recomputes the position of each node along the references. It checks that the position at each reference is exactly equal to the node's own position under the given symmetry (stone-by-stone comparison, not hash comparison).
* **A node proves a position only; it records no history** (§1 Lemma 1).
* **Each node carries a bound**: an upper bound on the number of plies Black needs to make five from that position (including the move that makes five). Bounds strictly decrease along references, so cycles are impossible. Bounds and budgets are computed as **mathematical integers** and may be negative (Section 4.2).
* **Each White reply is either given explicitly or covered by a named rule.** There are only four rules: IMM, NULL, VCF, DEF (§2, §4–§6).
* **The checker itself searches VCF exactly**; the certificate does not need to write out every line of fours. Reasons: (1) VCF is a precisely defined predicate (§4 Definition 7); the two checkers each search it exhaustively, and their results must agree; (2) the final segment of the vast majority of finishes is a VCF, and writing it out would make the certificate several times larger; (3) fours have very few branches. Limits: the depth cap `vcf_cap ≤ 12` is given in the file header; there is no node limit (a node limit would make the result depend on the search order). A VCF whose running time is an outlier can be written out in the certificate as M nodes (one M per Black move; the unique block point points explicitly to the next M; all other White moves are covered by IMM).
* **Null lines (NULL)** let a Black move that makes a three or a four require separate checks only for the White moves in a very small "relevant set" (§5).
* **Default templates (DEF)** handle quiet Black moves (§6). A template references no node. It is re-checked in the actual position every time.
* **Monotonicity.** If a certificate is accepted under `vcf_cap = c`, it is also accepted under any `c' ≥ c` (not exceeding 12). `vcf_cap` appears in only three places: V nodes, VCF covering, and VCF covering inside templates. Each of them can only become easier to satisfy as $k$ grows (§4 Lemma 9). When merging shards from different sources, the largest `vcf_cap` can be used.

## 2. Coordinates and symmetries

The point number is $15r+c$, where $r$ is the row from top to bottom (0–14) and $c$ is the column from left to right (0–14). The label is the column letter A–O followed by the row number $15-r$: H8 = 112 (the centre point), A15 = 0, O1 = 224. That is, the point number is the row-major index from the top left to the bottom right.

Symmetry indices 0–7 (§3 Definition 6):

| Index | $(r,c)\mapsto$ | Description |
|---|---|---|
| 0 | $(r,c)$ | identity |
| 1 | $(c,14-r)$ | rotate 90° clockwise |
| 2 | $(14-r,14-c)$ | rotate 180° |
| 3 | $(14-c,r)$ | rotate 90° counterclockwise |
| 4 | $(r,14-c)$ | left-right flip |
| 5 | $(14-r,c)$ | top-bottom flip |
| 6 | $(c,r)$ | flip about the main diagonal |
| 7 | $(14-c,14-r)$ | flip about the anti-diagonal |

Inverse maps: 1 and 3 are inverses of each other; all others are self-inverse. The composition $a\circ b$ means $b$ first, then $a$.

**Meaning of a reference:** a reference $(n,s)$ that appears where the actual position is $A$ (in the parent node's coordinate frame) means $\sigma_s(N_n)=A$, where $N_n$ is the position of node $n$ in its own coordinate frame. That is, the symmetry maps **child-node coordinates to parent-node coordinates**. On first arrival, $N_n$ is recorded with the inverse map $\sigma_s^{-1}(A)$. All points stored in a node (Black move, null line, templates, explicit White moves) use the node's own coordinates.

## 3. Binary layout

### 3.0 Reading conventions

* All multi-byte integers are little-endian. `u8` is one byte, `u32` is four bytes, `cell` is a `u8` that must be < 225, and `varint` is described in 3.4.
* **Each field is first read completely; then its value is checked.** If the file ends partway through a field, report `E_TRUNCATED`. If the value read is invalid, report that field's error code. For example, a file of only 1 byte that is not `G` reports `E_TRUNCATED` (the magic field was not fully read), not `E_MAGIC`.
* **`cell × n` is $n$ separate `cell` fields.** They are read one at a time, and each is checked as soon as it is read: the first out-of-range point reports `E_CELL` at once, whether or not the following bytes are present. For example, if 2 black stones are declared, the first is `FF`, and then the file ends, report `E_CELL`, not `E_TRUNCATED`. The White move $w$ of an explicit entry is likewise checked before its varint is read.
* **First parse the whole file by the syntax** (including templates and nodes that are never used). Then check the end of the file, then the root position, and only then traverse. Errors of an earlier stage take precedence over errors of a later stage.

### 3.1 File header (16 bytes)

| Offset | Type | Content | Check after reading |
|---:|---|---|---|
| 0 | 4 bytes | magic | must be `47 4B 50 43` (ASCII `GKPC`), otherwise `E_MAGIC` |
| 4 | u8 | version | must be 1, otherwise `E_VERSION` |
| 5 | u8 | board side length | must be 15, otherwise `E_BOARD` |
| 6 | u8 | rule | must be 0 (freestyle: five in a row or an overline wins, for either side), otherwise `E_RULE` |
| 7 | u8 | `vcf_cap` | 0–12, otherwise `E_VCFCAP` (0 means no VCF search) |
| 8 | u32 | node count $M$ | $M\ge1$, otherwise `E_NODECOUNT` |
| 12 | u32 | root node index $n_0$ | $n_0<M$, otherwise `E_ROOTID` |

### 3.2 Root position

| Type | Content | Check after reading |
|---|---|---|
| u8 | symmetry index $s_0$ of the root reference | 0–7, otherwise `E_ROOTSYM` |
| u8 | number of black stones $n_B$ | none |
| cell × $n_B$ | black stones | each < 225, otherwise `E_CELL` |
| u8 | number of white stones $n_W$ | none |
| cell × $n_W$ | white stones | each < 225, otherwise `E_CELL` |

The other conditions on the root position are checked after the whole file has been parsed (Section 4.1): no duplicates among the black stones or among the white stones, no overlap between black and white, $n_B=n_W$ (Black to move) or $n_B=n_W+1$ (White to move), and no five in a row. The empty board is $n_B=n_W=0$.

### 3.3 Nodes (stored in order of index 0…M−1)

| Type | Content | Check after reading |
|---|---|---|
| u8 | tag: 1 = M (Black to move, gives one Black move), 2 = V (Black to move, finished by VCF), 3 = W (White to move) | 1–3, otherwise `E_TAG` |
| u8 | bound $b$ (plies) | 1–225, otherwise `E_BOUND` |

Then:

* **V**: no further content.
* **M**: a `cell` Black move $m$, then a **white part**. An M whose Black move makes five at once must still carry the three count bytes of the white part (`00 00 00`). A nonzero value is reported as `E_EXTRA` during traversal.
* **W**: a **white part** directly.

A **white part** consists of, in order:

| Type | Content | Check after reading |
|---|---|---|
| u8 | null line length $k$ | ≤ 32, otherwise `E_LINELEN` (before the points of the line are read) |
| cell × $k$ | the Black moves $m_1\dots m_k$ of the null line (White's block points are computed by the checker and are not written) | each < 225 |
| template table (depth 1) | see below | |
| u8 | number of explicit replies $x$ | **not checked on its own** (see below) |
| $x$ entries | each entry: first a `cell` White move $w$, then a `varint` reference value $v$ | $w$ < 225 (`E_CELL`); $w$ strictly greater than the White move of the previous entry in this table, otherwise `E_ORDER` (before the varint is read); $v$ well-formed, otherwise `E_VARINT`; child node $n=\lfloor v/8\rfloor<M$, otherwise `E_REF`; symmetry $s=v\bmod 8$ |

$x$ is read as a `u8` with no range check. A valid table has at most 225 entries. If more are declared, an error from the table above is necessarily reported at the first entry that is out of range, not increasing, or cut off by the end of the file.

**Template table** (depth $t$; the top level is $t=1$):

| Type | Content | Check after reading |
|---|---|---|
| u8 | number of templates $c$ | first check $c\le4$, otherwise `E_DEFCOUNT`; then, if $c>0$, check $t\le4$, otherwise `E_DEFDEPTH` |
| $c$ entries | each entry: a `cell` Black move $d$; a u8 null line length (≤ 32, `E_LINELEN`) and the line's Black moves; then a template table of depth $t+1$ | |

So a depth-4 template must be followed by a depth-5 template table with count 0. A nonzero count at depth 5 reports `E_DEFDEPTH`; if the count is also greater than 4, it reports `E_DEFCOUNT`.

The file must end after the last node, otherwise `E_TRAILING`.

### 3.4 varint and sizes

`varint` is unsigned LEB128: the low 7 bits of each byte are data (low-order bits first), and a high bit of 1 means that more bytes follow. Read one byte at a time. Stop after reading a byte whose high bit is 0, or after reading 5 bytes:

1. If another byte must be read before stopping but the file has ended: `E_TRUNCATED` (a 1–5-byte varint that ends in a byte with high bit 0 exactly at the end of the file is valid);
2. If the high bit of the 5th byte is still 1: `E_VARINT` (the 6th byte is not read);
3. If the length is greater than 1 and the last byte is 0 (not the shortest encoding): `E_VARINT`;
4. If the value is ≥ $2^{32}$: `E_VARINT`;
5. Only then is the child node index checked (`E_REF`).

| Range of the reference value $v=8n+s$ | varint bytes | Node indices $n$ that can be referenced |
|---|---:|---|
| $0\le v<2^7$ | 1 | 0–15 |
| $2^7\le v<2^{14}$ | 2 | 16–2,047 |
| $2^{14}\le v<2^{21}$ | 3 | 2,048–262,143 |
| $2^{21}\le v<2^{28}$ | 4 | 262,144–33,554,431 |
| $2^{28}\le v<2^{32}$ | 5 | 33,554,432–536,870,911 |

* An explicit entry is 1 point byte plus a varint of 1–5 bytes, that is, **2–6 bytes**. Example: for child node 262,144 and symmetry 0, $v=2{,}097{,}152$, which needs 4 bytes; the whole entry is 5 bytes.
* The largest node index that can be referenced explicitly is $2^{29}-1=536{,}870{,}911$. The node count and the root index in the file header are 32-bit. A node with index ≥ $2^{29}$ can only be the root; otherwise it is necessarily unreachable (`E_UNREACHABLE`).
* An M node with only a Black move and no null line, templates or explicit entries is 6 bytes. Each Black move of a null line is 1 byte. Each template entry is at least 3 bytes (Black move, line length, number of sub-templates).

## 4. Checking order (part of the specification)

The checker checks in the order below. It stops at the first defect and reports its error code.

### 4.1 Stages

1. **Parse** the whole file (Section 3, in byte order; within a field, read first, then validate).
2. **End of file**: extra bytes report `E_TRAILING`. (This is checked at the end of stage 1, so any earlier parse error takes precedence.)
3. **Root position** (`E_ROOTPOS`), checked in this order: are any black stones duplicated; are any white stones duplicated or overlapping black stones; do the stone counts satisfy $n_B\in\{n_W,n_W+1\}$; is there a five in a row.
4. **Traversal**: start from the root reference $(n_0,s_0)$ with root budget 225, depth first.
5. **Reachability**: if some node has not been reached when traversal ends, report `E_UNREACHABLE`.

### 4.2 One reference REF$(n,s,A,\beta)$

$A$ is the actual position in the parent node's coordinate frame. $\beta$ is the budget given by the parent node (a mathematical integer; it may be negative).

1. Compute $L=\sigma_s^{-1}(A)$. If $n$ has not been reached before, record $N_n:=L$. Otherwise require $L=N_n$ (stone by stone, for both colors); if they differ, report `E_SYMPOS`.
2. Require $b_n\le\beta$, otherwise `E_BOUNDGT`. **This is checked on every reference**, including revisits.
3. Check the node's content (4.3) only on first arrival. A revisit ends here.

**Budgets are always computed as signed (mathematical) integers.** Example: for an M node with bound 1 whose Black move does not make five, the budget of the white part is 0 and the budget of an explicit child is −1. So no explicit reference can pass: if it first passes R1 (for example, on the first arrival at the child), it reports `E_BOUNDGT`; if it points back to an already reached node and the configuration does not match, `E_SYMPOS` is reported first. Unsigned subtraction would wrap around to a large positive number and accept a wrong certificate.

### 4.3 Node content

* **M**: the side to move must be Black ($|B|=|W|$), otherwise `E_SIDE`. The Black move must be on an empty point, otherwise `E_NOTEMPTY`. If the Black move makes five on $N_n$, require all three counts of the white part to be 0 (otherwise `E_EXTRA`), and the node is done. Otherwise check the white part on the position after the move, with budget $b-1$.
* **V**: the side to move must be Black, otherwise `E_SIDE`. Require $\mathrm{VCF}_k(N_n)$ with $k=\min(\lfloor(b+1)/2\rfloor,\texttt{vcf\_cap})$, otherwise `E_VCFFAIL`. So with `vcf_cap = 0` a V node always fails, and with `vcf_cap = 1` a V node holds only when Black already has a five point.
* **W**: the side to move must be White ($|B|=|W|+1$), otherwise `E_SIDE`. Check the white part with budget $b$.

### 4.4 White part (White-to-move position $Q$, budget $\beta$)

1. $Q$ has no empty point: `E_FULL` (draw).
2. White has a five point on $Q$: `E_WHITEFIVEPT`.
3. If a null line is written ($k>0$): an invalid line reports `E_LINE`; a valid line with $2k+2>\beta$ reports `E_LINEBOUND`. **This item applies to the whole node, before the scan.** Even if every White move is given explicitly and the line is never needed, an invalid line, or a line that exceeds the budget, causes the whole certificate to be rejected (W1 in Section 7 of the rules document).
4. **Scan**: process **all** points in order of point number from 0 to 224:
   * occupied and in the explicit table: `E_NOTEMPTY`;
   * occupied and not in the explicit table: skip;
   * empty point $w$ in the explicit table: immediately execute REF$(n',s',Q\oplus w,\beta-1)$ (depth first; the scan continues after the subtree has been checked);
   * empty point $w$ not in the explicit table: try IMM, NULL, VCF, DEF in that order (4.5); the first one that holds is counted for that rule; if none holds, report `E_UNDISCHARGED`.

   Example: the root is White to move and has only black H8, `vcf_cap = 0`, no line and no templates, and the explicit table lists only H8 (pointing to any valid index). The scan starts at A15 (number 0). A15 is empty and no rule covers it, so the report is `E_UNDISCHARGED`. H8 (number 112) has not been scanned yet, so `E_NOTEMPTY` is not reported.

### 4.5 The four covering rules

| Rule | Condition for the White move $w$ to be covered | Plies from the White node |
|---|---|---:|
| IMM | $\beta\ge2$, and Black has a five point on $Q$ other than $w$ | 2 |
| NULL | there is a null line $L$ (of length $k$; already verified in item 3 of 4.4), and $w\notin R(L)$ | $\le 2k+2$ |
| VCF | $k=\min(\lfloor\beta/2\rfloor,\texttt{vcf\_cap})\ge2$, and $\mathrm{VCF}_k(Q\oplus w)$ | $\le 2k$ |
| DEF | the templates are tried in table order, and one of them satisfies $\mathrm{DEFOK}(Q,w,T,\beta)$ | $\le\beta$ |

* **Valid null line** (§5 Definition 8): treat $Q$ as Black to move, and let Black play $m_1,\dots,m_k$ in turn. Before each step, White's five points consist at most of $m_i$ itself. $m_i$ is empty and does not make five. After it is placed, Black has at least one five point and White has no five point. After each of the first $k-1$ steps, Black has exactly one five point $f_i$, and White is assumed to block at $f_i$. After the last step, Black has at least two five points.
* **Relevant set** $R(L)$: all $m_i$; all $f_i$; **all** of the final five points ($F_k$); and, before each step, White's four points $\mathrm{F4}_W(X_{i-1})$ on **the configuration at that time** $X_{i-1}$ (which already contains the earlier hypothetical blocks), that is, the empty points of windows that contain exactly 3 white stones and 2 empty points. Omitting $F_k$, or computing the four points only on the initial configuration, gives wrong results; see the regression vectors `null_end_points.json`, `null_white_four_later.json`.
* **DEFOK** (§6 Definition 9): $\beta\ge2$; $d\ne w$, and $d$ is empty on $Q$. If $d$ makes five after White plays $w$, DEFOK holds. Otherwise Black plays $d$, and it is required that White has no five point and the board is not full. If the template carries a null line, that line must be valid on this actual position with $2k+2\le\beta-2$. **Otherwise, only this template fails for this $w$** (try the next template; `E_UNDISCHARGED` is possible only when all fail); `E_LINE` is not reported. Finally, **every** empty point of this position must be covered by IMM, NULL (the template's own line), VCF or a next-level template, with budget $\beta-2$. A template that holds for one $w$ does not carry over to other $w$ (see the regression vector `def_review.json`).

## 5. Error codes

| Code | Stage | Meaning |
|---|---|---|
| E_TRUNCATED | parse | the file ends before a field is fully read (including end of file before the terminating byte of a varint, and the empty file) |
| E_MAGIC / E_VERSION / E_BOARD / E_RULE | parse | wrong value in the file header |
| E_VCFCAP | parse | `vcf_cap` > 12 |
| E_NODECOUNT | parse | the node count is 0 |
| E_ROOTID / E_ROOTSYM | parse | root index ≥ node count / root symmetry > 7 |
| E_CELL | parse | point ≥ 225 |
| E_TAG / E_BOUND | parse | unknown tag / bound not in 1–225 |
| E_LINELEN | parse | null line length > 32 |
| E_DEFCOUNT / E_DEFDEPTH | parse | template count > 4 / nonzero template count at depth 5 (if both hold, report E_DEFCOUNT) |
| E_ORDER | parse | explicit White moves not strictly increasing |
| E_VARINT | parse | the 5th byte of a varint still has the continuation bit, the encoding is not the shortest, or the value is ≥ $2^{32}$ |
| E_REF | parse | child node index ≥ node count |
| E_TRAILING | end of parse | bytes remain after the last node |
| E_ROOTPOS | root | the root position has duplicates, overlaps, wrong stone counts, or already a five in a row |
| E_SYMPOS | traversal | the position at the reference does not match the node's position under the given symmetry |
| E_BOUNDGT | traversal | the node's bound exceeds the budget of this reference |
| E_SIDE | traversal | the node type does not match the side to move |
| E_NOTEMPTY | traversal | a Black move or an explicit White move is on an occupied point |
| E_EXTRA | traversal | the white part after a Black move that makes five is not entirely empty |
| E_FULL | traversal | White has nowhere to play (draw) |
| E_WHITEFIVEPT | traversal | White has a five point (can win at once) |
| E_LINE / E_LINEBOUND | traversal | the node's null line is invalid / exceeds the budget |
| E_UNDISCHARGED | traversal | some White move is neither given explicitly nor covered by any rule |
| E_VCFFAIL | traversal | the V node has no VCF within the bound |
| E_UNREACHABLE | after traversal | some node was not reached |

## 6. JSON notation and a minimal example

```json
{"gkpc": 1, "vcf_cap": 10,
 "root": {"black": ["G6", "G7", "G8", "I6", "J7", "C5"], "white": ["G9", "D5", "E5", "F5", "O15", "A1"], "node": 0, "sym": 0},
 "nodes": [{"t": "M", "b": 5, "m": "G4", "x": {"G5": [1, 0]}},
           {"t": "M", "b": 3, "m": "H5"}]}
```

This is the test case `vcf_chain.json` in the corpus. Black G4 makes a four. White can only block at G5 (the block makes a white four, with five point H5). Black H5 both blocks it and makes an open four. The corresponding binary (45 bytes):

```
47 4b 50 43 01 0f 00 0a 02 00 00 00 00 00 00 00
00 06 8d 7e 6f 8f 81 98 06 60 99 9a 9b 0e d2 01
05 ab 00 00 01 9c 08 01 03 9d 00 00 00
```

Expected output (byte-for-byte identical from the two checkers, exit code 0):

```
sha256 dd31ee01d7a310a5ac615a47472981b861f8a5679754fdd00104f5d7b8d4c909
bytes 45
root side=black black=6 white=6 vcf_cap=10
nodes 2 b_move=2 b_five=0 b_vcf=0 w_node=0
refs 2 symmetric=0 revisits=0
replies 422 explicit=1 imm=421 null=0 vcf=0 def=0
ACCEPT root_bound=5
```

JSON conventions:

* `t`: `M`, `V`, `W`; `b`: bound; `m`: Black move; `line`: null line; `def`: list of templates, each template written as `[Black move, null line, list of next-level templates]` (the last two items may be omitted); `x`: explicit replies `{White move: [child node index, symmetry index]}`. A node's index is its position in `nodes`.
* A point can be written as a label (`"H8"`), an integer (112) or a numeric string (`"112"`). `x` is treated as a set and is encoded in ascending order of **point number**. If the same point appears twice in two notations (for example `"H8"` and `"112"`), `gkpc_tool.py` exits with an error and does not choose for the user.
* What is checked is always the binary file. JSON is only a convenience for generating and reading.
* From the top of the repository, `python3 tools/gkpc_tool.py encode in.json out.gkpc` encodes the JSON as a certificate, and `python3 tools/gkpc_tool.py decode out.gkpc out.json` decodes it again.

## 7. Checker output

### 7.1 Format

* Output goes to **standard output**. It contains only ASCII. Each line ends with a single LF (`\n`). Fields are separated by a single space. Integers are in decimal, with no leading zeros and no thousands separators.
* Line 1 is `sha256 <SHA-256 of the file contents, 64 lowercase hexadecimal digits>`; line 2 is `bytes <file size in bytes>`. As long as the file can be read, these two lines are always output first (even if the file is empty or is rejected at once).
* **Accept**: output 5 more lines, 7 lines in total, exit code 0:

```
root side=<black|white> black=<n_B> white=<n_W> vcf_cap=<k>
nodes <N> b_move=<a> b_five=<b> b_vcf=<c> w_node=<d>
refs <R> symmetric=<S> revisits=<V>
replies <P> explicit=<x> imm=<i> null=<u> vcf=<f> def=<t>
ACCEPT root_bound=<bound of the root node>
```

* **Reject**: line 3 is `REJECT <error-code> <message>`, exit code 1, and nothing more is output. The message is a piece of English text without line breaks, meant to help locate the defect. It is **not part of the specification**.
* Usage error, or the file cannot be read: exit code 2, with a message on standard error. Standard output may be empty.
* Standard error may carry any diagnostics (the C version writes the number of VCF expansions). They are not part of the specification.

### 7.2 Counting conventions (output only on acceptance)

* `nodes` = total number of nodes = `b_move + b_five + b_vcf + w_node`. `b_move` counts M nodes whose Black move does not make five; `b_five` counts M nodes whose Black move makes five at once; `b_vcf` counts V nodes; `w_node` counts W nodes. Since every node must be reachable, `nodes` equals the node count in the file header.
* `refs` = number of reference checks performed = 1 (the root) + the sum, over all nodes (each checked once), of the number of entries in their explicit tables. `revisits = refs − nodes`, that is, the number of arrivals at an already checked node. `symmetric` = number of references whose symmetry index is not 0 (including the root reference).
* `replies` = the total number of empty points scanned in white parts (of M nodes that do not make five, and of W nodes), with each node checked only once. Each empty point is counted in exactly one of `explicit`, `imm`, `null`, `vcf`, `def` (the first case that holds in item 4 of 4.4). So `replies = explicit + imm + null + vcf + def`, and `explicit = refs − 1`. Trial moves inside DEF and inside VCF are never counted.

### 7.3 What must agree

* When any checker (including a third one) is compared with the two existing checkers, the following must agree: the **exit code**; on rejection, the **error code** (field 2 of line 3) and the first two lines; on acceptance, **all 7 lines**, byte for byte.
* The existing Python and C versions also guarantee that the message text on rejection is identical (they agree line by line on the 703 rejected files of the test corpus; `tests/compare.py` compares only the first two lines and the error code). This is not a requirement on a third checker.
* Only a certificate whose root is the empty board with Black to move gives the main theorem of the rules document (Appendix A of the paper and [定理与引理.md](定理与引理.md)). For publication, besides `ACCEPT`, also check that line 3 begins `root side=black black=0 white=0`, that is, the whole line is `root side=black black=0 white=0 vcf_cap=<k>` ($k$ is the `vcf_cap` of the file header; its value does not affect the conclusion). A local certificate also produces `ACCEPT`.

## 8. Regression vectors

The test corpus in `tests/corpus/` contains these regression vectors, labelled by name, with the expected output of every file. Among them are the two NULL counterexamples, the unsigned-budget example, the DEF example, a full-board draw, rotations 1/3, a nonzero root symmetry, a nonzero root index with forward references, two paths that reach the same node where the second has too little budget, V and IMM under `vcf_cap` 0/1, template depth 4/5, the scan-order example, and the error precedence for various compound bad inputs.
