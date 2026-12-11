/*
 * Fast checker for GKPC v1 certificates (15x15 freestyle gomoku, Black wins).
 *
 * Design:
 *   - positions are 256-bit bitboards on a padded 16-column layout
 *     (bit = 16*row + col, column 15 and rows >= 15 always empty), so a
 *     shift by 1, 16, 17 or 15 moves along one of the four line directions
 *     and the padding column stops wrap-around;
 *   - five-points and four-cells are found with bit-sliced counters over all
 *     window starts of one direction at once;
 *   - the VCF predicate is evaluated exactly, with a memo keyed by the full
 *     position (no hash value ever decides an answer).
 *
 * The rules applied are stated and proved in ../../docs/定理与引理.md and the
 * byte layout is in ../../docs/证书格式.md.  Build:  gcc -std=gnu11 -O2 -o gkpc_check gkpc_check.c
 * (Windows: the same with MinGW-w64 gcc or llvm-mingw clang, output gkpc_check.exe)
 * Exit status: 0 = ACCEPT, 1 = REJECT, 2 = usage or I/O error.
 */
#define __USE_MINGW_ANSI_STDIO 1 /* MinGW: C99 printf formats such as %zu */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

#define SIZE 15
#define CELLS 225
#define MAX_VCF_CAP 12
#define MAX_LINE 32
#define MAX_DEFAULTS 4
#define MAX_DEF_DEPTH 4
#define MAX_BOUND 225

typedef struct { uint64_t w[4]; } bb;

static bb bb_zero(void) { bb r = {{0, 0, 0, 0}}; return r; }
static bb bb_and(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] &= b.w[i]; return a; }
static bb bb_or(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] |= b.w[i]; return a; }
static bb bb_xor(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] ^= b.w[i]; return a; }
static bb bb_andnot(bb a, bb b) { for (int i = 0; i < 4; i++) a.w[i] &= ~b.w[i]; return a; }
static int bb_any(bb a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) != 0; }
static int bb_eq(bb a, bb b) { return !bb_any(bb_xor(a, b)); }
static int bb_pop(bb a) {
    return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1]) +
           __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]);
}
static int bb_has(bb a, int bit) { return (int)((a.w[bit >> 6] >> (bit & 63)) & 1); }
static void bb_set(bb *a, int bit) { a->w[bit >> 6] |= 1ULL << (bit & 63); }
static int bb_first(bb a) {
    for (int i = 0; i < 4; i++)
        if (a.w[i]) return i * 64 + __builtin_ctzll(a.w[i]);
    return -1;
}
/* bit x of the result = bit x+k of a */
static bb bb_shr(bb a, int k) {
    bb r = bb_zero();
    int q = k >> 6, s = k & 63;
    for (int i = 0; i < 4; i++) {
        uint64_t v = 0;
        if (i + q < 4) v = a.w[i + q] >> s;
        if (s && i + q + 1 < 4) v |= a.w[i + q + 1] << (64 - s);
        r.w[i] = v;
    }
    return r;
}
/* bit x+k of the result = bit x of a */
static bb bb_shl(bb a, int k) {
    bb r = bb_zero();
    int q = k >> 6, s = k & 63;
    for (int i = 0; i < 4; i++) {
        uint64_t v = 0;
        if (i - q >= 0) v = a.w[i - q] << s;
        if (s && i - q - 1 >= 0) v |= a.w[i - q - 1] >> (64 - s);
        r.w[i] = v;
    }
    return r;
}

static const int DIR[4] = {1, 16, 17, 15};
static bb ONBOARD, VALID[4];
static int CELL_BIT[CELLS], BIT_CELL[256];
static int SYMT[8][CELLS];
static const int SYM_INV[8] = {0, 3, 2, 1, 4, 5, 6, 7};

static void init_tables(void) {
    for (int i = 0; i < 256; i++) BIT_CELL[i] = -1;
    ONBOARD = bb_zero();
    for (int c = 0; c < CELLS; c++) {
        int b = (c / SIZE) * 16 + c % SIZE;
        CELL_BIT[c] = b;
        BIT_CELL[b] = c;
        bb_set(&ONBOARD, b);
    }
    for (int d = 0; d < 4; d++) {
        VALID[d] = bb_zero();
        for (int c = 0; c < CELLS; c++) {
            int r = c / SIZE, col = c % SIZE, ok = 1;
            for (int i = 0; i < 5 && ok; i++) {
                int rr = r, cc = col;
                if (DIR[d] == 1) cc += i;
                else if (DIR[d] == 16) rr += i;
                else if (DIR[d] == 17) { rr += i; cc += i; }
                else { rr += i; cc -= i; }
                ok = rr >= 0 && rr < SIZE && cc >= 0 && cc < SIZE;
            }
            if (ok) bb_set(&VALID[d], CELL_BIT[c]);
        }
    }
    for (int c = 0; c < CELLS; c++) {
        int r = c / SIZE, col = c % SIZE, m = SIZE - 1;
        int img[8][2] = {{r, col}, {col, m - r}, {m - r, m - col}, {m - col, r},
                         {r, m - col}, {m - r, col}, {col, r}, {m - col, m - r}};
        for (int s = 0; s < 8; s++) SYMT[s][c] = img[s][0] * SIZE + img[s][1];
    }
}

/*
 * For colour `own` against `opp`: cells completing five (fives) and cells in a
 * window with exactly three own stones and two empty cells (fours).
 */
static void scan(bb own, bb opp, bb *fives, bb *fours) {
    bb f = bb_zero(), t = bb_zero();
    for (int d = 0; d < 4; d++) {
        int s = DIR[d];
        bb a = own, b = bb_shr(own, s), c = bb_shr(own, 2 * s), e = bb_shr(own, 3 * s), g = bb_shr(own, 4 * s);
        bb o = bb_or(bb_or(bb_or(opp, bb_shr(opp, s)), bb_or(bb_shr(opp, 2 * s), bb_shr(opp, 3 * s))), bb_shr(opp, 4 * s));
        /* bit-sliced population count of five inputs: ones + 2*twos + 4*fours */
        bb s1 = bb_xor(bb_xor(a, b), c);
        bb c1 = bb_or(bb_or(bb_and(a, b), bb_and(a, c)), bb_and(b, c));
        bb s2 = bb_xor(e, g), c2 = bb_and(e, g);
        bb ones = bb_xor(s1, s2), c3 = bb_and(s1, s2);
        bb twos = bb_xor(bb_xor(c1, c2), c3);
        bb quad = bb_or(bb_or(bb_and(c1, c2), bb_and(c1, c3)), bb_and(c2, c3));
        bb live = bb_andnot(VALID[d], o);
        bb eq4 = bb_and(live, bb_andnot(bb_andnot(quad, ones), twos));
        bb eq3 = bb_and(live, bb_andnot(bb_and(ones, twos), quad));
        for (int i = 0; i < 5; i++) {
            f = bb_or(f, bb_shl(eq4, i * s));
            t = bb_or(t, bb_shl(eq3, i * s));
        }
    }
    bb empty = bb_andnot(bb_andnot(ONBOARD, own), opp);
    if (fives) *fives = bb_and(f, empty);
    if (fours) *fours = bb_and(t, empty);
}

static bb five_points(bb own, bb opp) { bb f; scan(own, opp, &f, NULL); return f; }

static int has_five(bb own) {
    for (int d = 0; d < 4; d++) {
        int s = DIR[d];
        bb x = bb_and(VALID[d], own);
        for (int i = 1; i < 5; i++) x = bb_and(x, bb_shr(own, i * s));
        if (bb_any(x)) return 1;
    }
    return 0;
}

/* ------------------------------------------------------------- VCF memo */

typedef struct { bb b, w; int8_t lo_true, hi_false; uint8_t used; } memo_t;
#define MEMO_BITS 19
static memo_t *memo;
static uint64_t vcf_calls;

static uint64_t pos_hash(bb b, bb w) {
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    for (int i = 0; i < 4; i++) {
        h ^= b.w[i] + 0x632BE59BD9B4E019ULL + (h << 6) + (h >> 2);
        h ^= w.w[i] * 0xC2B2AE3D27D4EB4FULL + (h << 6) + (h >> 2);
    }
    h ^= h >> 31;
    h *= 0x94D049BB133111EBULL;
    return h ^ (h >> 29);
}

/* VCF_k for Black to move with black stones b and white stones w. */
static int vcf(bb b, bb w, int k) {
    if (k <= 0) return 0;
    bb fb, quads;
    scan(b, w, &fb, &quads);
    if (bb_any(fb)) return 1;
    if (k == 1) return 0;
    memo_t *slot = &memo[pos_hash(b, w) & ((1u << MEMO_BITS) - 1)];
    int hit = slot->used && bb_eq(slot->b, b) && bb_eq(slot->w, w);
    if (hit) {
        if (slot->lo_true > 0 && slot->lo_true <= k) return 1;
        if (slot->hi_false >= k) return 0;
    }
    vcf_calls++;
    int result = 0;
    bb fw = five_points(w, b);
    if (bb_pop(fw) < 2) {
        bb cand = bb_any(fw) ? fw : quads;
        while (bb_any(cand) && !result) {
            int m = bb_first(cand);
            cand.w[m >> 6] &= cand.w[m >> 6] - 1;
            bb b2 = b;
            bb_set(&b2, m);
            if (bb_any(five_points(w, b2))) continue;
            bb f = five_points(b2, w);
            int n = bb_pop(f);
            if (n == 0) continue;
            if (n >= 2) { result = 1; break; }
            result = vcf(b2, bb_or(w, f), k - 1);
        }
    }
    /* Re-fetch: the recursion may have reused this slot for another key. */
    hit = slot->used && bb_eq(slot->b, b) && bb_eq(slot->w, w);
    if (!hit) { slot->used = 1; slot->b = b; slot->w = w; slot->lo_true = 0; slot->hi_false = 0; }
    if (result) { if (slot->lo_true == 0 || k < slot->lo_true) slot->lo_true = (int8_t)k; }
    else if (k > slot->hi_false) slot->hi_false = (int8_t)k;
    return result;
}

/* ------------------------------------------------------------- errors */

static void reject(const char *code, const char *fmt, ...) __attribute__((noreturn, format(printf, 2, 3)));
#include <stdarg.h>
static void reject(const char *code, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    printf("REJECT %s ", code);
    vprintf(fmt, ap);
    printf("\n");
    va_end(ap);
    exit(1);
}

static const char *label(int cell, char *buf) {
    sprintf(buf, "%c%d", "ABCDEFGHIJKLMNO"[cell % SIZE], SIZE - cell / SIZE);
    return buf;
}

/* ------------------------------------------------------------- parsing */

typedef struct { uint8_t cell; uint32_t child; uint8_t sym; } entry_t;
typedef struct {
    uint8_t tag, bound, move, line_len, n_def;
    uint32_t line_off, x_off, x_len, def_off;
} node_t;
/* A default template: black move, pass line, contiguous block of sub-templates. */
typedef struct { uint8_t move, line_len, n_sub; uint32_t line_off, sub_off; } tmpl_t;

static const uint8_t *data;
static size_t data_len, rpos;
static node_t *nodes;
static uint32_t node_count;
static uint8_t *line_pool;
static size_t line_used, line_cap;
static entry_t *x_pool;
static size_t x_used, x_cap;
static int vcf_cap;
static tmpl_t *t_pool;
static size_t t_used, t_cap;

static uint8_t rd_u8(void) {
    if (rpos >= data_len) reject("E_TRUNCATED", "unexpected end of file");
    return data[rpos++];
}
static uint32_t rd_u32(void) {
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) v |= (uint32_t)rd_u8() << (8 * i);
    return v;
}
static uint8_t rd_cell(const char *what) {
    uint8_t v = rd_u8();
    if (v >= CELLS) reject("E_CELL", "%s: cell %d out of range", what, v);
    return v;
}
static uint64_t rd_varint(void) {
    uint64_t value = 0;
    int shift = 0, len = 0;
    uint8_t byte;
    for (;;) {
        byte = rd_u8();
        len++;
        value |= (uint64_t)(byte & 0x7F) << shift;
        if (!(byte & 0x80)) break;
        shift += 7;
        if (len == 5) reject("E_VARINT", "varint longer than 5 bytes");
    }
    if (len > 1 && byte == 0) reject("E_VARINT", "non-minimal varint");
    if (value >> 32) reject("E_VARINT", "varint exceeds 32 bits");
    return value;
}

static int root_sym, root_nb, root_nw;
static uint32_t root_id;
static uint8_t root_black[256], root_white[256];

static uint8_t read_line(uint32_t id, uint32_t *off) {
    char what[64];
    uint8_t len = rd_u8();
    if (len > MAX_LINE) reject("E_LINELEN", "node %u: line length %d", id, len);
    if (line_used + len > line_cap) {
        while (line_used + len > line_cap) line_cap *= 2;
        line_pool = realloc(line_pool, line_cap);
        if (!line_pool) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    *off = (uint32_t)line_used;
    sprintf(what, "node %u line", id);
    for (int i = 0; i < len; i++) line_pool[line_used++] = rd_cell(what);
    return len;
}

static uint32_t t_alloc(int n) {
    while (t_used + n > t_cap) {
        t_cap = t_cap ? 2 * t_cap : 1024;
        t_pool = realloc(t_pool, t_cap * sizeof *t_pool);
        if (!t_pool) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    uint32_t off = (uint32_t)t_used;
    t_used += n;
    return off;
}

/* Read a list of templates at nesting depth `depth`; returns its count. */
static uint8_t read_templates(uint32_t id, int depth, uint32_t *off) {
    uint8_t n = rd_u8();
    if (n > MAX_DEFAULTS) reject("E_DEFCOUNT", "node %u: %d default replies", id, n);
    if (n && depth > MAX_DEF_DEPTH) reject("E_DEFDEPTH", "node %u: default templates nested too deep", id);
    *off = t_alloc(n);
    for (int i = 0; i < n; i++) {
        char what[64];
        sprintf(what, "node %u default", id);
        uint8_t mv = rd_cell(what);
        uint32_t loff;
        uint8_t ll = read_line(id, &loff);
        uint32_t soff;
        uint8_t ns = read_templates(id, depth + 1, &soff);
        tmpl_t *t = &t_pool[*off + i];
        t->move = mv; t->line_len = ll; t->line_off = loff; t->n_sub = ns; t->sub_off = soff;
    }
    return n;
}

static void parse(void) {
    /* v1.1: every field is read completely (E_TRUNCATED) before its value is checked. */
    uint8_t magic[4];
    for (int i = 0; i < 4; i++) magic[i] = rd_u8();
    if (memcmp(magic, "GKPC", 4) != 0) reject("E_MAGIC", "bad magic");
    if (rd_u8() != 1) reject("E_VERSION", "unsupported version");
    if (rd_u8() != SIZE) reject("E_BOARD", "board size must be 15");
    if (rd_u8() != 0) reject("E_RULE", "rule must be 0 (freestyle)");
    vcf_cap = rd_u8();
    if (vcf_cap > MAX_VCF_CAP) reject("E_VCFCAP", "vcf_cap %d > %d", vcf_cap, MAX_VCF_CAP);
    node_count = rd_u32();
    if (node_count == 0) reject("E_NODECOUNT", "no nodes");
    root_id = rd_u32();
    if (root_id >= node_count) reject("E_ROOTID", "root id out of range");
    root_sym = rd_u8();
    if (root_sym >= 8) reject("E_ROOTSYM", "root symmetry out of range");
    root_nb = rd_u8();
    for (int i = 0; i < root_nb; i++) root_black[i] = rd_cell("root black");
    root_nw = rd_u8();
    for (int i = 0; i < root_nw; i++) root_white[i] = rd_cell("root white");
    size_t cap_nodes = 1024;
    nodes = malloc(cap_nodes * sizeof *nodes);
    line_cap = 4096; line_pool = malloc(line_cap);
    x_cap = 4096; x_pool = malloc(x_cap * sizeof *x_pool);
    if (!nodes || !line_pool || !x_pool) { fprintf(stderr, "out of memory\n"); exit(2); }
    for (uint32_t id = 0; id < node_count; id++) {
        if (id == cap_nodes) {
            cap_nodes *= 2;
            nodes = realloc(nodes, cap_nodes * sizeof *nodes);
            if (!nodes) { fprintf(stderr, "out of memory\n"); exit(2); }
        }
        node_t *n = &nodes[id];
        memset(n, 0, sizeof *n);
        n->tag = rd_u8();
        if (n->tag < 1 || n->tag > 3) reject("E_TAG", "node %u: unknown tag %d", id, n->tag);
        n->bound = rd_u8();
        if (n->bound < 1 || n->bound > MAX_BOUND) reject("E_BOUND", "node %u: bound %d out of range", id, n->bound);
        if (n->tag == 2) continue;
        char what[64];
        if (n->tag == 1) { sprintf(what, "node %u move", id); n->move = rd_cell(what); }
        n->line_len = read_line(id, &n->line_off);
        n->n_def = read_templates(id, 1, &n->def_off);
        int cnt = rd_u8(), prev = -1;
        n->x_off = (uint32_t)x_used;
        n->x_len = (uint32_t)cnt;
        sprintf(what, "node %u reply", id);
        for (int i = 0; i < cnt; i++) {
            int wcell = rd_cell(what);
            if (wcell <= prev) reject("E_ORDER", "node %u: replies not strictly increasing", id);
            prev = wcell;
            uint64_t ref = rd_varint();
            uint32_t child = (uint32_t)(ref >> 3);
            if (child >= node_count) reject("E_REF", "node %u: child %u out of range", id, child);
            if (x_used == x_cap) {
                x_cap *= 2;
                x_pool = realloc(x_pool, x_cap * sizeof *x_pool);
                if (!x_pool) { fprintf(stderr, "out of memory\n"); exit(2); }
            }
            x_pool[x_used].cell = (uint8_t)wcell;
            x_pool[x_used].child = child;
            x_pool[x_used].sym = (uint8_t)(ref & 7);
            x_used++;
        }
    }
    if (rpos != data_len) reject("E_TRAILING", "bytes after the last node");
}

/* ------------------------------------------------------------- checking */

static bb *pos_b, *pos_w;
static uint8_t *seen;
static struct {
    uint64_t b_move, b_five, b_vcf, w_node, refs, sym_refs, revisits;
    uint64_t replies, expl, imm, null_, vcf, dflt;
} st;

static bb map_bb(int s, bb x) {
    bb r = bb_zero();
    while (bb_any(x)) {
        int bit = bb_first(x);
        x.w[bit >> 6] &= x.w[bit >> 6] - 1;
        bb_set(&r, CELL_BIT[SYMT[s][BIT_CELL[bit]]]);
    }
    return r;
}

static void verify(uint32_t id, bb b, bb w);

static void visit(uint32_t id, int sym, bb ab, bb aw, int budget) {
    st.refs++;
    if (sym) st.sym_refs++;
    int inv = SYM_INV[sym];
    bb lb = map_bb(inv, ab), lw = map_bb(inv, aw);
    int first = !seen[id];
    if (first) { seen[id] = 1; pos_b[id] = lb; pos_w[id] = lw; }
    else if (!bb_eq(pos_b[id], lb) || !bb_eq(pos_w[id], lw))
        reject("E_SYMPOS", "node %u: position does not match reference", id);
    if (nodes[id].bound > budget)
        reject("E_BOUNDGT", "node %u: bound %d exceeds budget %d", id, nodes[id].bound, budget);
    if (!first) { st.revisits++; return; }
    verify(id, lb, lw);
}

/*
 * Pass line (lemma document, Definition 8) on black stones b / white stones w with White to
 * move.  Returns k > 0 and fills the relevant set, or 0 and sets *why.
 */
static int line_eval(bb b, bb w, const uint8_t *line, int k, bb *rel, const char **why) {
    static char msg[96];
    *rel = bb_zero();
    for (int i = 0; i < k; i++) {
        int m = CELL_BIT[line[i]];
        if (bb_has(b, m) || bb_has(w, m)) { snprintf(msg, sizeof msg, "move %d occupied", i + 1); *why = msg; return 0; }
        bb fw, tw;
        scan(w, b, &fw, &tw);
        bb mm = bb_zero();
        bb_set(&mm, m);
        if (bb_any(bb_andnot(fw, mm))) { snprintf(msg, sizeof msg, "move %d ignores a white five-point", i + 1); *why = msg; return 0; }
        if (bb_has(five_points(b, w), m)) { snprintf(msg, sizeof msg, "move %d completes five", i + 1); *why = msg; return 0; }
        *rel = bb_or(bb_or(*rel, tw), mm);
        bb_set(&b, m);
        bb f = five_points(b, w);
        if (!bb_any(f)) { snprintf(msg, sizeof msg, "move %d makes no four", i + 1); *why = msg; return 0; }
        if (bb_any(five_points(w, b))) { snprintf(msg, sizeof msg, "move %d leaves a white five-point", i + 1); *why = msg; return 0; }
        if (i < k - 1) {
            if (bb_pop(f) != 1) { snprintf(msg, sizeof msg, "move %d must leave exactly one five-point", i + 1); *why = msg; return 0; }
            *rel = bb_or(*rel, f);
            w = bb_or(w, f);
        } else {
            if (bb_pop(f) < 2) { *why = "does not end with two five-points"; return 0; }
            *rel = bb_or(*rel, f);
        }
    }
    return k;
}

static int vcf_after(bb b, bb w, int bit, int k) {
    if (k < 2) return 0;
    bb_set(&w, bit);
    return vcf(b, w, k);
}

/* Rule DEF (lemma document, Lemma 12): reply at `wbit` answered by template t (White to move on b/w). */
static int default_ok(bb b, bb w, int wbit, const tmpl_t *t, int budget) {
    int d = CELL_BIT[t->move];
    if (budget < 2 || d == wbit || bb_has(b, d) || bb_has(w, d)) return 0;
    bb_set(&w, wbit);
    if (bb_has(five_points(b, w), d)) return 1;
    bb_set(&b, d);
    if (bb_any(five_points(w, b))) return 0;
    int inner = budget - 2;
    bb rel = bb_zero();
    if (t->line_len) {
        const char *why;
        int k = line_eval(b, w, line_pool + t->line_off, t->line_len, &rel, &why);
        if (!k || 2 * k + 2 > inner) return 0;
    }
    bb occ = bb_or(b, w), empty = bb_andnot(ONBOARD, occ);
    if (!bb_any(empty)) return 0;
    bb fb = five_points(b, w);
    int nfb = bb_pop(fb);
    int kmax = inner / 2 < vcf_cap ? inner / 2 : vcf_cap;
    while (bb_any(empty)) {
        int v = bb_first(empty);
        empty.w[v >> 6] &= empty.w[v >> 6] - 1;
        if (inner >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, v)))) continue;
        if (t->line_len && !bb_has(rel, v)) continue;
        if (vcf_after(b, w, v, kmax)) continue;
        int ok = 0;
        for (int i = 0; i < t->n_sub && !ok; i++) ok = default_ok(b, w, v, &t_pool[t->sub_off + i], inner);
        if (!ok) return 0;
    }
    return 1;
}

static void white_part(uint32_t id, bb b, bb w, int budget, const node_t *n) {
    bb occ = bb_or(b, w);
    if (!bb_any(bb_andnot(ONBOARD, occ))) reject("E_FULL", "node %u: board full (draw)", id);
    if (bb_any(five_points(w, b))) reject("E_WHITEFIVEPT", "node %u: White has a five-point", id);
    bb rel = bb_zero();
    int have_line = n->line_len > 0;
    if (have_line) {
        const char *why = "";
        int k = line_eval(b, w, line_pool + n->line_off, n->line_len, &rel, &why);
        if (!k) reject("E_LINE", "node %u: pass line %s", id, why);
        if (2 * k + 2 > budget) reject("E_LINEBOUND", "node %u: pass line needs %d > %d", id, 2 * k + 2, budget);
    }
    bb fb = five_points(b, w);
    int nfb = bb_pop(fb);
    int kmax = budget / 2 < vcf_cap ? budget / 2 : vcf_cap;
    uint32_t xi = 0;
    char lb[8];
    for (int cell = 0; cell < CELLS; cell++) {
        int bit = CELL_BIT[cell];
        int is_x = xi < n->x_len && x_pool[n->x_off + xi].cell == cell;
        if (bb_has(occ, bit)) {
            if (is_x) reject("E_NOTEMPTY", "node %u: explicit reply %s occupied", id, label(cell, lb));
            continue;
        }
        st.replies++;
        bb w2 = w;
        bb_set(&w2, bit);
        if (is_x) {
            const entry_t *e = &x_pool[n->x_off + xi++];
            st.expl++;
            visit(e->child, e->sym, b, w2, budget - 1);
            continue;
        }
        if (budget >= 2 && (nfb >= 2 || (nfb == 1 && !bb_has(fb, bit)))) { st.imm++; continue; }
        if (have_line && !bb_has(rel, bit)) { st.null_++; continue; }
        if (vcf_after(b, w, bit, kmax)) { st.vcf++; continue; }
        {
            int ok = 0;
            for (int i = 0; i < n->n_def && !ok; i++) ok = default_ok(b, w, bit, &t_pool[n->def_off + i], budget);
            if (ok) { st.dflt++; continue; }
        }
        reject("E_UNDISCHARGED", "node %u: white reply %s not covered", id, label(cell, lb));
    }
}

static void verify(uint32_t id, bb b, bb w) {
    const node_t *n = &nodes[id];
    int nb = bb_pop(b), nw = bb_pop(w);
    char lb[8];
    if (n->tag == 3) {
        if (nb != nw + 1) reject("E_SIDE", "node %u: white node but black to move", id);
        st.w_node++;
        white_part(id, b, w, n->bound, n);
        return;
    }
    if (nb != nw) reject("E_SIDE", "node %u: black node but white to move", id);
    if (n->tag == 2) {
        st.b_vcf++;
        int k = (n->bound + 1) / 2 < vcf_cap ? (n->bound + 1) / 2 : vcf_cap;
        if (!vcf(b, w, k)) reject("E_VCFFAIL", "node %u: no VCF within %d black moves", id, k);
        return;
    }
    int m = CELL_BIT[n->move];
    if (bb_has(b, m) || bb_has(w, m)) reject("E_NOTEMPTY", "node %u: move %s is occupied", id, label(n->move, lb));
    if (bb_has(five_points(b, w), m)) {
        if (n->line_len || n->n_def || n->x_len) reject("E_EXTRA", "node %u: data after a five-completing move", id);
        st.b_five++;
        return;
    }
    st.b_move++;
    bb_set(&b, m);
    white_part(id, b, w, n->bound - 1, n);
}

/* ------------------------------------------------------------- SHA-256 */

static const uint32_t K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

static void sha256_block(uint32_t h[8], const uint8_t *p) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++)
        w[i] = (uint32_t)p[4 * i] << 24 | (uint32_t)p[4 * i + 1] << 16 | (uint32_t)p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t t1 = hh + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i];
        uint32_t t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void sha256_hex(const uint8_t *msg, size_t len, char out[65]) {
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    size_t full = len / 64;
    for (size_t i = 0; i < full; i++) sha256_block(h, msg + 64 * i);
    uint8_t tail[128];
    size_t rem = len - 64 * full;
    memcpy(tail, msg + 64 * full, rem);
    tail[rem] = 0x80;
    size_t tl = rem + 1 + 8 <= 64 ? 64 : 128;
    memset(tail + rem + 1, 0, tl - rem - 1);
    uint64_t bits = (uint64_t)len * 8;
    for (int i = 0; i < 8; i++) tail[tl - 1 - i] = (uint8_t)(bits >> (8 * i));
    sha256_block(h, tail);
    if (tl == 128) sha256_block(h, tail + 64);
    for (int i = 0; i < 8; i++) sprintf(out + 8 * i, "%08x", h[i]);
}

/* ------------------------------------------------------------- main */

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: gkpc_check CERTIFICATE.gkpc\n"); return 2; }
#ifdef _WIN32
    _setmode(_fileno(stdout), _O_BINARY); /* format 7.1: lines end in LF only, also on Windows */
#endif
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror(argv[1]); return 2; }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    uint8_t *buf = malloc(sz > 0 ? (size_t)sz : 1);
    if (!buf || fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fprintf(stderr, "read error\n"); return 2; }
    fclose(fp);
    data = buf;
    data_len = (size_t)sz;
    char hex[65];
    sha256_hex(data, data_len, hex);
    printf("sha256 %s\nbytes %zu\n", hex, data_len);
    fflush(stdout);
    init_tables();
    parse();
    bb rb = bb_zero(), rw = bb_zero();
    for (int i = 0; i < root_nb; i++) {
        int bit = CELL_BIT[root_black[i]];
        if (bb_has(rb, bit)) reject("E_ROOTPOS", "duplicate black root stone");
        bb_set(&rb, bit);
    }
    for (int i = 0; i < root_nw; i++) {
        int bit = CELL_BIT[root_white[i]];
        if (bb_has(rw, bit) || bb_has(rb, bit)) reject("E_ROOTPOS", "duplicate or overlapping white root stone");
        bb_set(&rw, bit);
    }
    if (!(root_nb == root_nw || root_nb == root_nw + 1)) reject("E_ROOTPOS", "stone counts impossible with Black moving first");
    if (has_five(rb) || has_five(rw)) reject("E_ROOTPOS", "root position already contains a five");
    memo = calloc((size_t)1 << MEMO_BITS, sizeof *memo);
    pos_b = malloc((size_t)node_count * sizeof *pos_b);
    pos_w = malloc((size_t)node_count * sizeof *pos_w);
    seen = calloc(node_count, 1);
    if (!memo || !pos_b || !pos_w || !seen) { fprintf(stderr, "out of memory\n"); return 2; }
    visit(root_id, root_sym, rb, rw, MAX_BOUND);
    uint64_t unreached = 0;
    for (uint32_t i = 0; i < node_count; i++) unreached += !seen[i];
    if (unreached) reject("E_UNREACHABLE", "%llu node(s) not reachable from the root", (unsigned long long)unreached);
    printf("root side=%s black=%d white=%d vcf_cap=%d\n", root_nb == root_nw ? "black" : "white", root_nb, root_nw, vcf_cap);
    printf("nodes %llu b_move=%llu b_five=%llu b_vcf=%llu w_node=%llu\n",
           (unsigned long long)(st.b_move + st.b_five + st.b_vcf + st.w_node), (unsigned long long)st.b_move,
           (unsigned long long)st.b_five, (unsigned long long)st.b_vcf, (unsigned long long)st.w_node);
    printf("refs %llu symmetric=%llu revisits=%llu\n", (unsigned long long)st.refs, (unsigned long long)st.sym_refs,
           (unsigned long long)st.revisits);
    printf("replies %llu explicit=%llu imm=%llu null=%llu vcf=%llu def=%llu\n", (unsigned long long)st.replies,
           (unsigned long long)st.expl, (unsigned long long)st.imm, (unsigned long long)st.null_, (unsigned long long)st.vcf,
           (unsigned long long)st.dflt);
    printf("ACCEPT root_bound=%d\n", nodes[root_id].bound);
    fprintf(stderr, "vcf_expansions %llu\n", (unsigned long long)vcf_calls);
    return 0;
}
