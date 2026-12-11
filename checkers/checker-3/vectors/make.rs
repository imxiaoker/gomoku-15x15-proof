// Standalone authoring tool. Expected decisions, bounds and selected counters are input data.
// Run in vectors/. This file does not import the checker or inspect any corpus or actual results.
use std::{fs, io, path::Path};

type Bytes = Vec<u8>;

#[derive(Clone)]
struct Template(u8, Bytes, Vec<Template>);

fn play(d: u8) -> Template {
    Template(d, vec![], vec![])
}

fn list(out: &mut Bytes, cells: &[u8]) {
    out.push(cells.len().try_into().unwrap());
    out.extend_from_slice(cells);
}

fn templates(out: &mut Bytes, ts: &[Template]) {
    out.push(ts.len().try_into().unwrap());
    for Template(d, line, children) in ts {
        out.push(*d);
        list(out, line);
        templates(out, children);
    }
}

fn part(line: &[u8], ts: &[Template], replies: &[(u8, u32)]) -> Bytes {
    let mut out = vec![];
    list(&mut out, line);
    templates(&mut out, ts);
    out.push(replies.len().try_into().unwrap());
    for &(p, mut v) in replies {
        out.push(p);
        while v >= 128 {
            out.push((v % 128) as u8 + 128);
            v /= 128;
        }
        out.push(v as u8);
    }
    out
}

fn m(bound: u8, p: u8, line: &[u8], ts: &[Template], edges: &[(u8, u32)]) -> Bytes {
    [vec![1, bound, p], part(line, ts, edges)].concat()
}

fn w(bound: u8, line: &[u8], ts: &[Template], edges: &[(u8, u32)]) -> Bytes {
    [vec![3, bound], part(line, ts, edges)].concat()
}

fn v(bound: u8) -> Bytes {
    vec![2, bound]
}

fn cert(cap: u8, blacks: &[u8], whites: &[u8], root: u32, sym: u8, records: &[Bytes]) -> Bytes {
    let mut out = Vec::from(*b"GKPC");
    out.extend([1, 15, 0, cap]);
    out.extend((records.len() as u32).to_le_bytes());
    out.extend(root.to_le_bytes());
    out.push(sym);
    list(&mut out, blacks);
    list(&mut out, whites);
    for record in records {
        out.extend(record);
    }
    out
}

fn one(cap: u8, blacks: &[u8], whites: &[u8], node: Bytes) -> Bytes {
    cert(cap, blacks, whites, 0, 0, &[node])
}

fn raw_ref(bytes: &[u8]) -> Bytes {
    one(0, &[112], &[], [vec![3, 2, 0, 0, 1, 0], bytes.to_vec()].concat())
}

struct Author(Vec<String>);

impl Author {
    fn save(&mut self, name: &str, bytes: Bytes, expect: String, why: &str, counts: &[(&str, u64)]) {
        assert!(name.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'-'));
        assert!(why.is_ascii() && !why.contains(['"', '\\', '\n']));
        let counters = counts.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect::<Vec<_>>().join(",");
        fs::write(format!("{name}.gkpc"), bytes).unwrap();
        self.0.push(format!(
            "  {{\"file\":\"{name}.gkpc\",\"expect\":{expect},\"counts\":{{{counters}}},\"why\":\"{why}\"}}"
        ));
    }

    fn yes(&mut self, name: &str, bytes: Bytes, bound: u8, why: &str, counts: &[(&str, u64)]) {
        self.save(name, bytes, format!("[\"ACCEPT\",{bound}]"), why, counts);
    }

    fn no(&mut self, name: &str, bytes: Bytes, code: &str, why: &str) {
        self.save(name, bytes, format!("[\"REJECT\",\"{code}\"]"), why, &[]);
    }
}

fn references(a: &mut Author) {
    let axis_b = [67, 82, 97, 112];
    let axis_w = [7, 157, 217];
    let final_m = || m(1, 52, &[], &[], &[]);
    let shared = |s| cert(0, &axis_b, &axis_w, 1, 0, &[final_m(), w(2, &[], &[], &[(0, 0), (14, s)])]);
    a.yes(
        "backref-mirror-revisit",
        shared(4),
        2,
        "Root 1 sends two mirror replies to the same winning node 0.",
        &[("refs", 3), ("revisits", 1), ("symmetric", 1), ("explicit", 2), ("imm", 216)],
    );
    a.no(
        "revisit-wrong-frame",
        shared(0),
        "E_SYMPOS",
        "Two different white stones register different local positions.",
    );
    let diamond = |second_budget, last_w| {
        cert(
            0,
            &axis_b,
            &axis_w,
            0,
            0,
            &[
                w(6, &[], &[], &[(0, 8), (14, 20)]),
                m(5, 1, &[], &[], &[(2, 24)]),
                m(second_budget, 1, &[], &[], &[(last_w, 24)]),
                m(3, 52, &[], &[], &[]),
            ],
        )
    };
    a.yes(
        "diamond-both-budgets",
        diamond(5, 2),
        6,
        "Both paths allow the shared leaf three plies.",
        &[("refs", 5), ("revisits", 1)],
    );
    a.no(
        "diamond-second-budget",
        diamond(3, 2),
        "E_BOUNDGT",
        "The second parent leaves one ply for a previously accepted bound-three child.",
    );
    a.no(
        "diamond-frame-before-budget",
        diamond(3, 3),
        "E_SYMPOS",
        "An inconsistent second position is tested before its smaller budget.",
    );
    a.no(
        "negative-child-budget",
        cert(0, &[], &[], 0, 0, &[m(1, 112, &[], &[], &[(0, 8)]), v(1)]),
        "E_BOUNDGT",
        "One minus two is a negative child budget.",
    );
    a.no(
        "unused-node",
        cert(0, &[0, 1, 2, 3], &[30, 74, 151, 223], 0, 0, &[m(1, 4, &[], &[], &[]), v(1)]),
        "E_UNREACHABLE",
        "The second well-formed node has no incoming edge.",
    );
    a.no(
        "scan-occupied-first",
        one(0, &[0], &[], w(2, &[], &[], &[(0, 0)])),
        "E_NOTEMPTY",
        "Listed occupied cell 0 is the first scanned.",
    );
    a.no(
        "scan-empty-first",
        one(0, &[1], &[], w(2, &[], &[], &[(1, 0)])),
        "E_UNDISCHARGED",
        "Uncovered empty cell 0 precedes occupied cell 1.",
    );
    a.no(
        "descend-before-occupied",
        cert(0, &[112], &[], 0, 0, &[w(2, &[], &[], &[(0, 8), (112, 8)]), v(1)]),
        "E_VCFFAIL",
        "The first explicit child is verified before occupied 112 is scanned.",
    );
    a.no(
        "wrong-side-m",
        one(0, &[0], &[], m(1, 0, &[], &[], &[])),
        "E_SIDE",
        "M requires equal populations before testing its chosen cell.",
    );
    a.no("wrong-side-v", one(0, &[12], &[], v(1)), "E_SIDE", "A V root has one extra black stone.");
    a.no("wrong-side-w", one(0, &[], &[], w(2, &[], &[], &[])), "E_SIDE", "The empty root is black to move.");
    let replies: Vec<_> =
        (0..=16).filter(|&p| p != 7).enumerate().map(|(i, p)| (p, 8 * (i as u32 + 1))).collect();
    let mut many = vec![w(2, &[], &[], &replies)];
    many.extend((0..16).map(|_| v(1)));
    a.yes(
        "two-byte-forward-ref",
        cert(1, &axis_b, &axis_w, 0, 0, &many),
        2,
        "Sixteen reachable children straddle the one-byte reference boundary.",
        &[("refs", 17), ("b_vcf", 16), ("explicit", 16), ("imm", 202)],
    );
    let mut tree = play(222);
    for _ in 1..4 {
        tree = Template(222, vec![], vec![tree]);
    }
    a.yes(
        "four-template-levels",
        one(0, &axis_b, &axis_w, w(2, &[], &[tree.clone()], &[])),
        2,
        "IMM covers the moves; the empty fifth-level list is well formed.",
        &[("imm", 218), ("def", 0)],
    );
    a.no(
        "fifth-template-level",
        one(0, &axis_b, &axis_w, w(2, &[], &[Template(222, vec![], vec![tree])], &[])),
        "E_DEFDEPTH",
        "All templates are parsed, including unreachable depth five.",
    );
}

fn syntax(a: &mut Author) {
    let blank = || one(0, &[], &[], v(1));
    a.no("empty-file", vec![], "E_TRUNCATED", "No complete magic field.");
    a.no(
        "short-wrong-magic",
        b"bad".to_vec(),
        "E_TRUNCATED",
        "Three wrong bytes still leave the field incomplete.",
    );
    a.no(
        "wrong-magic-only",
        b"GPCK".to_vec(),
        "E_MAGIC",
        "Four wrong bytes suffice to reject the signature.",
    );
    for (name, off, val, code) in [
        ("bad-version", 4, 2, "E_VERSION"),
        ("bad-board", 5, 14, "E_BOARD"),
        ("bad-rule", 6, 1, "E_RULE"),
        ("bad-cap", 7, 13, "E_VCFCAP"),
        ("zero-nodes", 8, 0, "E_NODECOUNT"),
        ("root-outside", 12, 1, "E_ROOTID"),
        ("root-sym-eight", 16, 8, "E_ROOTSYM"),
    ] {
        let mut data = blank();
        data[off] = val;
        a.no(name, data, code, "This is the first invalid fixed-size field.");
    }
    let base = blank();
    a.no(
        "count-partial",
        base[..11].to_vec(),
        "E_TRUNCATED",
        "Only three bytes of the node count are present.",
    );
    a.no("root-id-partial", base[..14].to_vec(), "E_TRUNCATED", "Only two bytes of the root ID are present.");
    let mut huge = blank();
    huge[8..12].fill(255);
    a.no(
        "huge-count-short-file",
        huge,
        "E_TRUNCATED",
        "A maximal declared count still requires another record.",
    );
    let mut badcell = base[..17].to_vec();
    badcell.extend([2, 225]);
    a.no(
        "cell-before-short-list",
        badcell,
        "E_CELL",
        "The first individual root cell is already out of range.",
    );
    for (name, node, code) in [
        ("tag-before-bound", vec![9], "E_TAG"),
        ("bound-zero", vec![2, 0], "E_BOUND"),
        ("bound-226", vec![1, 226], "E_BOUND"),
        ("bad-move-cell", vec![1, 1, 254], "E_CELL"),
        ("line-length-33", vec![3, 1, 33], "E_LINELEN"),
        ("template-count-five", vec![3, 1, 0, 5], "E_DEFCOUNT"),
        ("template-line-33", vec![3, 1, 0, 1, 0, 33], "E_LINELEN"),
        ("template-cell-range", vec![3, 1, 0, 1, 225], "E_CELL"),
        ("order-before-missing-ref", vec![3, 2, 0, 0, 2, 10, 0, 10], "E_ORDER"),
        ("cell-before-order", vec![3, 2, 0, 0, 2, 224, 0, 225], "E_CELL"),
        ("explicit-count-255", vec![3, 2, 0, 0, 255, 0, 0], "E_TRUNCATED"),
        ("missing-terminal-counts", vec![1, 1, 4, 0, 0], "E_TRUNCATED"),
    ] {
        a.no(name, one(0, &[], &[], node), code, "Checks follow the fields in wire order.");
    }
    let mut depth = vec![3, 2, 0];
    for _ in 0..4 {
        depth.extend([1, 42, 0]);
    }
    depth.push(5);
    a.no(
        "count-before-depth",
        one(0, &[], &[], depth),
        "E_DEFCOUNT",
        "A depth-five list with five entries fails the count check first.",
    );
    a.no(
        "invalid-unreachable-parsed",
        cert(0, &[0, 0], &[], 0, 0, &[v(1), vec![7]]),
        "E_TAG",
        "Parsing the unused record precedes root validation.",
    );
    for (name, reference, code) in [
        ("var-no-first-byte", vec![], "E_TRUNCATED"),
        ("var-four-continuations-eof", vec![128; 4], "E_TRUNCATED"),
        ("var-five-continuations", vec![128; 5], "E_VARINT"),
        ("var-sixth-byte-irrelevant", vec![255, 255, 255, 255, 255, 0], "E_VARINT"),
        ("var-nonminimal", vec![129, 0], "E_VARINT"),
        ("var-fifth-zero", vec![255, 255, 255, 255, 0], "E_VARINT"),
        ("var-u32-overflow", vec![128, 128, 128, 128, 16], "E_VARINT"),
        ("var-max-u32", vec![255, 255, 255, 255, 15], "E_REF"),
        ("var-largest-one", vec![127], "E_REF"),
        ("var-smallest-two", vec![128, 1], "E_REF"),
        ("var-largest-two", vec![255, 127], "E_REF"),
        ("var-smallest-three", vec![128, 128, 1], "E_REF"),
        ("var-largest-three", vec![255, 255, 127], "E_REF"),
        ("var-smallest-four", vec![128, 128, 128, 1], "E_REF"),
        ("var-largest-four", vec![255, 255, 255, 127], "E_REF"),
        ("var-smallest-five", vec![128, 128, 128, 128, 1], "E_REF"),
        ("var-canonical-zero", vec![0], "E_SYMPOS"),
    ] {
        a.no(
            name,
            raw_ref(&reference),
            code,
            "Check LEB128 termination, minimality and width before resolving the node.",
        );
    }
    a.no("duplicate-black", one(0, &[10, 10], &[11, 12], v(1)), "E_ROOTPOS", "Repeated black coordinate.");
    a.no("duplicate-white", one(0, &[10, 11], &[12, 12], v(1)), "E_ROOTPOS", "Repeated white coordinate.");
    a.no("bad-population", one(0, &[], &[224], v(1)), "E_ROOTPOS", "White has more stones.");
    a.no(
        "root-overline",
        one(0, &[45, 46, 47, 48, 49, 50], &[0, 14, 75, 91, 210, 224], v(1)),
        "E_ROOTPOS",
        "Root contains a six-stone run.",
    );
    let mut trailer = one(0, &[10, 10], &[], v(1));
    trailer.extend([10, 13]);
    a.no("trailing-before-root", trailer, "E_TRAILING", "Trailing bytes precede the repeated-stone error.");
    let mut padding = one(0, &[0, 1, 2, 3], &[30, 74, 151, 223], m(1, 4, &[], &[], &[]));
    padding.push(0);
    a.no(
        "trailing-after-win",
        padding,
        "E_TRAILING",
        "Even a single zero after a complete winning certificate is extra.",
    );
}

fn main() -> io::Result<()> {
    assert!(Path::new("make.rs").is_file(), "run in vectors/");
    let mut author = Author(vec![]);
    rules(&mut author);
    references(&mut author);
    syntax(&mut author);
    fs::write("predictions.json", format!("[\n{}\n]\n", author.0.join(",\n")))?;
    println!("{} independent predictions", author.0.len());
    Ok(())
}

fn rules(a: &mut Author) {
    let edge = [0, 1, 2, 3];
    let scatter = [30, 74, 151, 223];
    let immediate = |cap, node| one(cap, &edge, &scatter, node);
    for (s, p) in [4, 150, 220, 74, 10, 214, 60, 164].into_iter().enumerate() {
        a.yes(
            &format!("frame-{s}"),
            cert(0, &edge, &scatter, 0, s as u8, &[m(1, p, &[], &[], &[])]),
            1,
            "Node-local move maps to the unique winning cell 4.",
            &[("symmetric", u64::from(s != 0))],
        );
    }
    a.yes(
        "overline-gap",
        one(0, &[45, 46, 47, 49, 50], &[0, 14, 75, 210, 224], m(1, 48, &[], &[], &[])),
        1,
        "A single black move joins five existing stones into six.",
        &[("b_five", 1)],
    );
    a.yes(
        "antidiagonal-gap",
        one(0, &[14, 28, 56, 70], &scatter, m(1, 42, &[], &[], &[])),
        1,
        "The anti-diagonal from the top right contains a one-cell gap.",
        &[("b_five", 1)],
    );
    a.no(
        "row-wrap",
        one(1, &[13, 14, 15, 16], &scatter, v(1)),
        "E_VCFFAIL",
        "Consecutive byte indices straddle the row boundary.",
    );
    a.yes("v-cap-one", immediate(1, v(1)), 1, "Depth one permits immediate completion.", &[("b_vcf", 1)]);
    a.no("v-cap-zero", immediate(0, v(225)), "E_VCFFAIL", "A zero cap applies even with a winning move.");
    a.no(
        "v-before-first-stone",
        one(12, &[], &[], v(225)),
        "E_VCFFAIL",
        "The empty board has no candidates for a first check.",
    );
    a.yes(
        "win-before-white-threat",
        one(1, &edge, &[45, 46, 47, 48], v(1)),
        1,
        "Black wins on its turn with a white threat present.",
        &[],
    );
    a.no(
        "extra-after-five",
        immediate(1, m(1, 4, &[], &[play(222)], &[])),
        "E_EXTRA",
        "A winning M carries a nonempty template list.",
    );
    a.no(
        "black-cell-occupied",
        immediate(0, m(1, 151, &[], &[], &[])),
        "E_NOTEMPTY",
        "The proposed M is already white.",
    );

    let row = [95, 96, 97];
    let quiet = [0, 14, 210];
    a.yes(
        "move-to-imm",
        one(0, &row, &quiet, m(3, 98, &[], &[], &[])),
        3,
        "The open four leaves two wins for every white reply.",
        &[("imm", 218), ("b_move", 1)],
    );
    a.no(
        "imm-too-short",
        one(0, &row, &quiet, m(2, 98, &[], &[], &[])),
        "E_UNDISCHARGED",
        "The white part only receives one ply.",
    );
    a.no(
        "root-overlap",
        one(0, &edge, &quiet, w(2, &[], &[], &[])),
        "E_ROOTPOS",
        "A white stone overlaps the edge group.",
    );
    a.no(
        "imm-unique-end",
        one(0, &edge, &[30, 74, 151], w(2, &[], &[], &[])),
        "E_UNDISCHARGED",
        "White occupies the only winning point at 4.",
    );

    let double_row = [95, 96, 97, 155, 156, 157];
    let five_white = [0, 3, 11, 196, 223];
    let root = |cap, node| one(cap, &double_row, &five_white, node);
    a.yes(
        "all-replies-vcf",
        root(2, w(4, &[], &[], &[])),
        4,
        "A white move cannot spoil open-four continuations on both rows.",
        &[("vcf", 214)],
    );
    a.no(
        "white-vcf-cap-one",
        root(1, w(4, &[], &[], &[])),
        "E_UNDISCHARGED",
        "White coverage requires VCF depth at least two.",
    );
    a.yes(
        "null-with-three-exceptions",
        root(0, w(4, &[98], &[play(158)], &[])),
        4,
        "98 and both final ends need the other row's template.",
        &[("null", 211), ("def", 3)],
    );
    a.no(
        "null-endpoints-still-need-cover",
        one(0, &row, &[0, 14], w(4, &[98], &[], &[])),
        "E_UNDISCHARGED",
        "The final ends belong to the exclusion set.",
    );
    a.no(
        "null-over-budget",
        root(2, w(3, &[98], &[], &[])),
        "E_LINEBOUND",
        "A correct one-move line costs four plies.",
    );
    a.no(
        "null-on-stone",
        root(0, w(1, &[95], &[], &[])),
        "E_LINE",
        "The invalid line is checked before its budget.",
    );
    a.no(
        "null-continues-after-fork",
        root(0, w(6, &[98, 158], &[], &[])),
        "E_LINE",
        "The first continuation has two possible blocks.",
    );
    a.yes(
        "def-two-rows",
        root(0, w(4, &[], &[play(98), play(158)], &[])),
        4,
        "For each actual reply at least one row can make an open four.",
        &[("def", 214)],
    );
    a.no(
        "def-one-row-only",
        root(0, w(4, &[], &[play(98)], &[])),
        "E_UNDISCHARGED",
        "White can spoil the only template.",
    );
    let bad_line = Template(98, vec![98], vec![]);
    a.no(
        "def-invalid-line-local",
        root(0, w(4, &[], std::slice::from_ref(&bad_line), &[])),
        "E_UNDISCHARGED",
        "The occupied template line fails locally.",
    );
    a.yes(
        "def-next-after-invalid",
        root(0, w(4, &[], &[bad_line, play(98), play(158)], &[])),
        4,
        "Later templates can still discharge every move.",
        &[("def", 214)],
    );
    a.yes(
        "vcf-before-def",
        root(2, w(4, &[], &[play(98), play(158)], &[])),
        4,
        "The parallel VCF and DEF arguments are attributed to VCF first.",
        &[("vcf", 214), ("def", 0)],
    );

    let corner = [60, 61, 62, 78, 93];
    let far = [0, 7, 14, 210, 224];
    a.yes(
        "vcf-depth-three",
        one(3, &corner, &far, v(5)),
        5,
        "63 forces 64, then 108 makes a double-ended vertical four.",
        &[("b_vcf", 1)],
    );
    a.no(
        "vcf-depth-two-short",
        one(2, &corner, &far, v(225)),
        "E_VCFFAIL",
        "Only the short edge row has three aligned initial stones.",
    );
    a.no(
        "vcf-must-block-white",
        one(12, &[95, 96, 97, 180], &edge, v(23)),
        "E_VCFFAIL",
        "The forced block at 4 creates no black four.",
    );
    a.yes(
        "vcf-countercheck",
        one(2, &[65, 66, 67, 211], &[8, 23, 38, 53], v(3)),
        3,
        "Black must block 68 and that block is itself a double-ended four.",
        &[("b_vcf", 1)],
    );
    a.no(
        "vcf-two-white-wins",
        one(12, &[95, 96, 97, 180], &[23, 24, 25, 26], v(23)),
        "E_VCFFAIL",
        "White has two different immediate wins.",
    );
    let corner_spare = [60, 61, 62, 78, 93, 158, 159, 160];
    let line_whites = [34, 79, 0, 14, 210, 224, 119];
    a.yes(
        "null-later-white-pairs",
        one(0, &corner_spare, &line_whites, w(6, &[63, 108], &[play(161)], &[])),
        6,
        "After forced 64 the white F4 adds 19, 49, 94 to five black-line and block cells.",
        &[("null", 202), ("def", 8)],
    );
    a.no(
        "null-single-end-at-last",
        one(0, &corner_spare, &line_whites, w(6, &[63], &[], &[])),
        "E_LINE",
        "A final move with just one winning point is insufficient.",
    );

    let crosses = [65, 66, 79, 94, 161, 162, 175, 190];
    let isolated = [0, 7, 14, 105, 119, 210, 224];
    let cross_plans =
        [Template(64, vec![], vec![play(63), play(49)]), Template(160, vec![], vec![play(159), play(145)])];
    a.yes(
        "def-child-needed",
        one(0, &crosses, &isolated, w(6, &[], &cross_plans, &[])),
        6,
        "One intact cross makes two threes; after the next white reply a child makes an open four.",
        &[("def", 210)],
    );
    let inner_lines = [Template(64, vec![63], vec![play(49)]), Template(160, vec![159], vec![play(145)])];
    a.yes(
        "def-own-null-line",
        one(0, &crosses, &isolated, w(6, &[], &inner_lines, &[])),
        6,
        "Inside an intact cross the horizontal line and vertical child cover the next reply.",
        &[("def", 210), ("null", 0)],
    );
    a.no(
        "def-own-line-over-budget",
        one(0, &crosses, &isolated, w(5, &[], &inner_lines, &[])),
        "E_UNDISCHARGED",
        "The template's white budget is three and its valid null line costs four.",
    );
    a.no(
        "def-child-removed",
        one(0, &crosses, &isolated, w(6, &[], &[play(64), play(160)], &[])),
        "E_UNDISCHARGED",
        "Making two threes without a second template discharges no quiet reply.",
    );
    a.no(
        "def-child-short-budget",
        one(0, &crosses, &isolated, w(5, &[], &cross_plans, &[])),
        "E_UNDISCHARGED",
        "The last open four still needs two plies.",
    );

    a.no(
        "white-can-win",
        one(0, &[22, 55, 88, 121, 150], &edge, w(1, &[22], &[], &[])),
        "E_WHITEFIVEPT",
        "White can complete the edge row before the invalid line matters.",
    );
    let (full_b, full_w): (Bytes, Bytes) = (0u8..225).partition(|&p| ((p / 15 + 2 * (p % 15)) % 4) < 2);
    a.no(
        "last-cell-draw",
        one(0, &full_b, &full_w, w(225, &[0], &[], &[])),
        "E_FULL",
        "The full period-four coloring contains no monochrome five.",
    );
}
