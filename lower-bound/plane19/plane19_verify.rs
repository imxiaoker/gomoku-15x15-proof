// plane19_verify: an independent check of the claim that on the infinite
// board White can keep Black from completing five in a row with Black's first
// nine stones, hence N_inf >= 19 (freestyle gomoku on Z^2). Rust standard
// library only, one file.
//
//   rustc --edition 2021 -O -D warnings plane19_verify.rs -o plane19_verify
//   ./plane19_verify [--threads N] [--no-prune]
//
// This program was written from the mathematical description of the claim
// (sections 1-3, 5 and 7 of the draft) without access to the author's
// programs; its algorithms are our own. Part 1 reuses the requirement-family
// code of our earlier independent verifier for the 15x15 board
// (lb21/lb21_verify.rs) with every condition that a configuration fit into a
// 15x15 box removed.
//
// The claim
// ---------
// Black moves first; the players alternately occupy empty points of Z^2;
// five or more black stones in a row (horizontally, vertically or
// diagonally) win; no forbidden moves. White's own fives are ignored and
// White may pass (both only help Black). Claim: White can play so that none
// of b1..b9 completes five. Black moves on odd plies only, so Black cannot
// force five by ply 17, and N_inf >= 19.
//
// X and W denote the (disjoint, finite) sets of black and white points; a
// window is p + {0,1,2,3,4}d with d in {(1,0), (0,1), (1,1), (1,-1)}. Every
// family below is used with all translates of its members; since everything
// is symmetric the computation also uses the 8 symmetries of the square, but
// counts are reported up to translation only (summing the orbit sizes
// 8/|Aut| over the symmetry classes).
//
// Part 1: White's moves 6 to 8, requirement families
// ---------------------------------------------------
// A requirement (A,h), A and h finite and disjoint, says: if A lies in X then
// h meets W. R7 (to hold after w7) consists of
//   (L\{a}, {a})       for every window L and a in L, and
//   (A, {a,b,c})       for windows L, M and distinct a, b, c with {a,b} in L,
//                      {a,c} in M, A = (L\{a,b}) u (M\{a,c}) disjoint from
//                      {a,b,c}.
// If R7 holds after w7, White stops b8 and b9 from completing five. For
// m = 6, 5, R_m comes from R_{m+1}: keep the requirements with |A| <= m, and
// for a point p and a nonempty family (B_i u {p}, h_i) of R_{m+1} with p not
// in B_i, with
//   U = u B_i,  F_i = h_i \ U,  I = n F_i,  V = u F_i,  Z = U u I,
// add (Z, {p} u (V \ I)) whenever |Z| <= m; there is no span condition. If
// R_m holds after w_m, then after any b_{m+1} one White move makes R_{m+1}
// hold. Requirements implied by others ((A',h') implies (A,h) if A' lies in A
// and h' \ A in h) are dropped. Checked for R7 / R6 / R5: requirements up to
// translation 2,460 / 60,156 / 815,736, supports (distinct sets A) up to
// translation 1,588 / 28,666 / 107,149, smallest |A| = 3.
//
// Part 2: White's moves 2 to 5, localization
// -------------------------------------------
// A test (A, D, f) has a nonempty finite support A, a finite query set D
// disjoint from A, and f(W) in {0,1} depending only on W n D and monotone
// (adding white points never turns 0 into 1). It is active when A lies in X
// and then fails if f(W) = 1. The tests of level 5 are, for each (A,h) of R5,
// (A, h, [W n h is empty]).
// For |X| <= j and W disjoint from X, F_j(X,W) = 1 iff for every White option
// Y in {empty} u {{y} : y not in X u W} some active level-j test has
// f(W u Y) = 1 (White's move j cannot make every level-j test pass).
// The records of level j are the sets T, up to translation, with |T| <= j
// and F_j(T,{}) = 1 such that T = U u E, where U, the union of all level-j
// supports inside T, is nonempty and E = T \ U lies in D(U), the union of the
// query sets of the level-j tests whose support lies in U. With s the least
// support size and 2s > j this is the same as T = U u E for some union U of
// supports with |U| <= j and E in D(U) \ U (D is monotone, and two supports
// inside one T always meet). Localization lemma (2s > j): F_j(X,W) = 1 iff
// some translate of a record T lies in X with F_j(T,W) = 1.
// The tests of level j-1 come from the records of level j: for a record T and
// p in T, the test (T\{p}, {p} u D_T, f) with D_T = D(T) \ T and
// f(W) = [p not in W] and F_j(T, W n D_T); p may already be black in X.
// The records are computed for j = 5, 4, 3, 2 in this order. Checked: before
// each level, s and the hypothesis 2s > j (the program stops otherwise);
// that records have at least 2 stones (so supports are nonempty); s = 3, 3,
// 2, 2; records 42,295 (344 of 4 and 41,951 of 5 stones), 5,472 (12 of 3 and
// 5,460 of 4), 214 (all of 3 stones: no record of 2 stones at level 3), 4
// (exactly the pairs {(0,0),v}, v in (1,0), (0,1), (1,1), (1,-1)).
//
// Part 3: the opening
// -------------------
// b1 = (0,0). For each of the 20 first White moves w1 = (dx,dy) with
// |dx|,|dy| <= 2 other than (0,0), (+-2,0), (0,+-2), and each of the 8
// neighbours b2 != w1 of b1: F_2({b1,b2},{w1}) = 0; a successful w2 is
// printed. The w2 of the table of section 5 (w1 = (1,-1), (1,0), (2,1),
// (2,2)) must each make every level-2 test pass. For a non-adjacent b2 the
// lemma gives F_2 = 0, since every level-2 record is an adjacent pair and no
// record has one stone (also evaluated directly for nearby b2). Control: with
// w1 a pass, F_2({b1,b2},{}) = 1 for all 8 adjacent b2. From F_2 = 0: after
// w2 every level-2 test passes, so after any b3 F_3 = 0, and so on; after w5
// every requirement of R5 holds and Part 1 takes over.
//
// Part 4: board counts (section 7.2)
// ----------------------------------
// On the 15x15 board, the ordered pairs (b1,w1) of distinct points with b1 at
// distance 0 or 1 from the border, or w1 - b1 among the 20 offsets: 25,716 of
// 50,400; their classes under the 8 symmetries of the board: 3,259, both by
// canonical forms and by Burnside's lemma.
//
// Output
// ------
// Every check prints the computed value and the expected one. The program
// prints PASS and exits with status 0 only if every check holds; otherwise
// it prints FAIL and exits with status 1 (also on any internal
// inconsistency). Lines marked "information" are not checks. In particular
// the numbers of records reported in the description depend on the query
// range used to build them (the description's own program used a smaller one
// at level 5); they are compared and summarised but do not enter the verdict,
// whereas 2s > j, the records of levels 3 and 2 and the opening are checks.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const BOUND: i32 = 2000;
const CAP: usize = 8;

fn fatal(msg: &str) -> ! {
    println!("FAIL: {}", msg);
    eprintln!("FAIL: {}", msg);
    std::process::exit(1);
}

// Peak resident memory of this process, where the system reports it.
fn peak_mem() -> String {
    match std::fs::read_to_string("/proc/self/status") {
        Ok(s) => s
            .lines()
            .find(|l| l.starts_with("VmHWM:"))
            .map(|l| l[6..].trim().to_string())
            .unwrap_or_else(|| "n/a".to_string()),
        Err(_) => "n/a".to_string(),
    }
}

// ---------------------------------------------------------------- geometry

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
struct P {
    x: i16,
    y: i16,
}

const O: P = P { x: 0, y: 0 };
const INV: [u8; 8] = [0, 3, 2, 1, 4, 5, 6, 7];

fn pt(x: i32, y: i32) -> P {
    if x.abs() > BOUND || y.abs() > BOUND {
        fatal(&format!("coordinate out of range: ({}, {})", x, y));
    }
    P { x: x as i16, y: y as i16 }
}

impl P {
    #[inline]
    fn add(self, o: P) -> P {
        pt(self.x as i32 + o.x as i32, self.y as i32 + o.y as i32)
    }
    #[inline]
    fn sub(self, o: P) -> P {
        pt(self.x as i32 - o.x as i32, self.y as i32 - o.y as i32)
    }
    // 0 identity, 1-3 rotations by 90, 180, 270 degrees, 4-7 reflections.
    #[inline]
    fn rot(self, r: u8) -> P {
        let (x, y) = (self.x, self.y);
        match r {
            0 => P { x, y },
            1 => P { x: -y, y: x },
            2 => P { x: -x, y: -y },
            3 => P { x: y, y: -x },
            4 => P { x: -x, y },
            5 => P { x: y, y: x },
            6 => P { x, y: -y },
            7 => P { x: -y, y: -x },
            _ => unreachable!(),
        }
    }
}

// z -> rot(z, r) - t
#[derive(Copy, Clone, Debug)]
struct Xf {
    r: u8,
    t: P,
}

impl Xf {
    #[inline]
    fn fwd(&self, z: P) -> P {
        z.rot(self.r).sub(self.t)
    }
    #[inline]
    fn back(&self, q: P) -> P {
        q.add(self.t).rot(INV[self.r as usize])
    }
}

fn sort_small(a: &mut [P]) {
    for i in 1..a.len() {
        let v = a[i];
        let mut j = i;
        while j > 0 && a[j - 1] > v {
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = v;
    }
}

// ------------------------------------------------------------- small sets

// A sorted set of at most CAP points; unused slots hold the origin.
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
struct S {
    n: u8,
    p: [P; CAP],
}

impl S {
    fn new() -> S {
        S { n: 0, p: [O; CAP] }
    }
    fn from(v: &[P]) -> S {
        let mut a = v.to_vec();
        a.sort();
        a.dedup();
        if a.len() > CAP {
            fatal("point set larger than the capacity");
        }
        let mut s = S::new();
        for (i, &q) in a.iter().enumerate() {
            s.p[i] = q;
        }
        s.n = a.len() as u8;
        s
    }
    #[inline]
    fn len(&self) -> usize {
        self.n as usize
    }
    #[inline]
    fn sl(&self) -> &[P] {
        &self.p[..self.n as usize]
    }
    #[inline]
    fn has(&self, q: P) -> bool {
        self.sl().binary_search(&q).is_ok()
    }
    fn subset_of(&self, o: &S) -> bool {
        is_subset(self.sl(), o.sl())
    }
    fn union(&self, o: &S) -> Option<S> {
        let v = union(self.sl(), o.sl());
        if v.len() > CAP {
            None
        } else {
            Some(S::from(&v))
        }
    }
    fn sub_mask(&self, mask: u32) -> S {
        let mut s = S::new();
        let mut k = 0;
        for i in 0..self.len() {
            if mask & (1 << i) != 0 {
                s.p[k] = self.p[i];
                k += 1;
            }
        }
        s.n = k as u8;
        s
    }
}

// Canonical form under translations and the eight symmetries: the
// lexicographically least image whose least point is the origin.
fn canon_one(s: &S) -> (S, Xf) {
    let n = s.len();
    if n == 0 {
        return (S::new(), Xf { r: 0, t: O });
    }
    let mut best = S::new();
    let mut bx = Xf { r: 0, t: O };
    let mut first = true;
    let mut buf = [O; CAP];
    for r in 0..8u8 {
        for i in 0..n {
            buf[i] = s.p[i].rot(r);
        }
        sort_small(&mut buf[..n]);
        let t = buf[0];
        let mut c = S { n: n as u8, p: [O; CAP] };
        for i in 0..n {
            c.p[i] = buf[i].sub(t);
        }
        if first || c.sl() < best.sl() {
            best = c;
            bx = Xf { r, t };
            first = false;
        }
    }
    (best, bx)
}

// The same, with every transformation that reaches the canonical form.
fn canon_all(s: &S) -> (S, Vec<Xf>) {
    let n = s.len();
    if n == 0 {
        return (S::new(), (0..8u8).map(|r| Xf { r, t: O }).collect());
    }
    let mut best = S::new();
    let mut xs: Vec<Xf> = Vec::new();
    let mut buf = [O; CAP];
    for r in 0..8u8 {
        for i in 0..n {
            buf[i] = s.p[i].rot(r);
        }
        sort_small(&mut buf[..n]);
        let t = buf[0];
        let mut c = S { n: n as u8, p: [O; CAP] };
        for i in 0..n {
            c.p[i] = buf[i].sub(t);
        }
        if xs.is_empty() || c.sl() < best.sl() {
            best = c;
            xs.clear();
            xs.push(Xf { r, t });
        } else if c.sl() == best.sl() {
            xs.push(Xf { r, t });
        }
    }
    (best, xs)
}

// Canonical form under the eight symmetries fixing the origin (no translation).
fn canon0(s: &S) -> S {
    let n = s.len();
    let mut best = *s;
    let mut buf = [O; CAP];
    for r in 1..8u8 {
        for i in 0..n {
            buf[i] = s.p[i].rot(r);
        }
        sort_small(&mut buf[..n]);
        if buf[..n] < *best.sl() {
            best.p[..n].copy_from_slice(&buf[..n]);
        }
    }
    best
}

// ------------------------------------------------------ sorted point lists

fn contains(a: &[P], q: P) -> bool {
    a.binary_search(&q).is_ok()
}

fn is_subset(a: &[P], b: &[P]) -> bool {
    let mut j = 0;
    for &x in a {
        while j < b.len() && b[j] < x {
            j += 1;
        }
        if j == b.len() || b[j] != x {
            return false;
        }
        j += 1;
    }
    true
}

fn union(a: &[P], b: &[P]) -> Vec<P> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

fn insert_min_box(list: &mut Vec<Box<[P]>>, h: Box<[P]>) {
    if list.iter().any(|g| is_subset(g, &h)) {
        return;
    }
    list.retain(|g| !is_subset(&h, g));
    list.push(h);
}

fn sorted_image(h: &[P], f: impl Fn(P) -> P) -> Vec<P> {
    let mut v: Vec<P> = h.iter().map(|&q| f(q)).collect();
    v.sort();
    v
}

// --------------------------------------------------- requirement families

#[derive(Default)]
struct Db {
    map: HashMap<S, Vec<Box<[P]>>>,
    min: usize,
    max: usize,
}

struct Stats {
    sup_d4: Vec<u64>,
    sup_tr: Vec<u64>,
    cl_d4: Vec<u64>,
    cl_tr: Vec<u64>,
}

impl Db {
    fn new() -> Db {
        Db { map: HashMap::new(), min: usize::MAX, max: 0 }
    }

    // Insert (a,h) and its images under the automorphisms of canonical a.
    fn add_closed(&mut self, a: &S, h: &[P]) {
        let (key, xs) = canon_all(a);
        let n = key.len();
        self.min = self.min.min(n);
        self.max = self.max.max(n);
        let list = self.map.entry(key).or_default();
        for xf in xs {
            let img = sorted_image(h, |q| xf.fwd(q));
            insert_min_box(list, img.into_boxed_slice());
        }
    }

    // Is (a,h) implied by a stored requirement, in any position?
    fn implied(&self, a: &S, h: &[P]) -> bool {
        if self.map.is_empty() {
            return false;
        }
        let n = a.len();
        for mask in 1u32..(1u32 << n) {
            let c = mask.count_ones() as usize;
            if c < self.min || c > self.max {
                continue;
            }
            let sub = a.sub_mask(mask);
            let (key, xf) = canon_one(&sub);
            if let Some(list) = self.map.get(&key) {
                for g in list {
                    if g.iter().all(|&q| {
                        let z = xf.back(q);
                        a.has(z) || contains(h, z)
                    }) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn stats(&self) -> Stats {
        let k = self.max.max(1) + 1;
        let mut st = Stats { sup_d4: vec![0; k], sup_tr: vec![0; k], cl_d4: vec![0; k], cl_tr: vec![0; k] };
        for (key, list) in &self.map {
            let n = key.len();
            let (_, xs) = canon_all(key);
            let tr = (8 / xs.len()) as u64;
            st.sup_d4[n] += 1;
            st.sup_tr[n] += tr;
            st.cl_tr[n] += tr * list.len() as u64;
            let mut orbits: HashSet<Vec<P>> = HashSet::new();
            for h in list {
                let mut best: Option<Vec<P>> = None;
                for xf in &xs {
                    let img = sorted_image(h, |q| xf.fwd(q));
                    if best.as_ref().map_or(true, |b| img < *b) {
                        best = Some(img);
                    }
                }
                orbits.insert(best.unwrap());
            }
            st.cl_d4[n] += orbits.len() as u64;
        }
        st
    }

    fn print_stats(&self, name: &str) -> Stats {
        let st = self.stats();
        println!("{}: |A|  supports (D4 / translation)  requirements (D4 / translation)", name);
        let (mut a, mut b, mut c, mut d) = (0, 0, 0, 0);
        for n in 0..st.sup_d4.len() {
            if st.sup_d4[n] == 0 {
                continue;
            }
            println!("  {:>2}  {:>10} / {:>10}  {:>10} / {:>10}", n, st.sup_d4[n], st.sup_tr[n], st.cl_d4[n], st.cl_tr[n]);
            a += st.sup_d4[n];
            b += st.sup_tr[n];
            c += st.cl_d4[n];
            d += st.cl_tr[n];
        }
        println!("  all {:>10} / {:>10}  {:>10} / {:>10}   fingerprint {:016x}", a, b, c, d, self.fingerprint());
        st
    }

    fn sorted_entries(&self) -> Vec<(S, Vec<Vec<P>>)> {
        let mut v: Vec<(S, Vec<Vec<P>>)> = self
            .map
            .iter()
            .map(|(k, l)| {
                let mut hs: Vec<Vec<P>> = l.iter().map(|h| h.to_vec()).collect();
                hs.sort();
                (*k, hs)
            })
            .collect();
        v.sort_by(|a, b| a.0.sl().cmp(b.0.sl()).then(a.0.n.cmp(&b.0.n)));
        v
    }

    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for (k, hs) in self.sorted_entries() {
            out.push(k.n);
            for q in k.sl() {
                out.extend_from_slice(&q.x.to_le_bytes());
                out.extend_from_slice(&q.y.to_le_bytes());
            }
            out.extend_from_slice(&(hs.len() as u32).to_le_bytes());
            for h in hs {
                out.extend_from_slice(&(h.len() as u16).to_le_bytes());
                for q in h {
                    out.extend_from_slice(&q.x.to_le_bytes());
                    out.extend_from_slice(&q.y.to_le_bytes());
                }
            }
        }
        out
    }

    fn fingerprint(&self) -> u64 {
        fnv(&self.bytes())
    }
}

fn fnv(b: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &x in b {
        h ^= x as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

// Keep exactly the requirements not implied by others (smallest first). On
// the plane there is no span condition: only the size bound |A| <= maxsz.
fn reduce(mut raw: Vec<(S, Box<[P]>)>, maxsz: usize) -> Db {
    raw.retain(|(a, h)| {
        if h.iter().any(|&q| a.has(q)) {
            fatal("requirement whose support meets its hit set");
        }
        a.len() <= maxsz
    });
    raw.sort_by(|x, y| (x.0.len(), x.1.len()).cmp(&(y.0.len(), y.1.len())));
    let mut db = Db::new();
    for (a, h) in raw {
        if !db.implied(&a, &h) {
            db.add_closed(&a, &h);
        }
    }
    db
}

fn canon_pair(a: &S, h: &[P]) -> (S, Box<[P]>) {
    let (key, xs) = canon_all(a);
    let mut best: Option<Vec<P>> = None;
    for xf in &xs {
        let img = sorted_image(h, |q| xf.fwd(q));
        if best.as_ref().map_or(true, |b| img < *b) {
            best = Some(img);
        }
    }
    (key, best.unwrap().into_boxed_slice())
}

// ------------------------------------------------------- R7 = terminal family

fn build_terminal() -> Db {
    let dirs = [(1, 0), (0, 1), (1, 1), (1, -1)];
    let mut through0: Vec<Vec<P>> = Vec::new();
    for &(dx, dy) in &dirs {
        for off in 0..5i32 {
            let w: Vec<P> = (0..5i32).map(|i| pt((i - off) * dx, (i - off) * dy)).collect();
            through0.push(w);
        }
    }
    let mut raw: Vec<(S, Box<[P]>)> = Vec::new();
    for &(dx, dy) in &dirs {
        let l: Vec<P> = (0..5i32).map(|i| pt(i * dx, i * dy)).collect();
        for i in 0..5 {
            let a: Vec<P> = l.iter().copied().filter(|&q| q != l[i]).collect();
            raw.push((S::from(&a), vec![l[i]].into_boxed_slice()));
        }
    }
    for i in 0..through0.len() {
        for j in (i + 1)..through0.len() {
            let (l, m) = (&through0[i], &through0[j]);
            for &b in l {
                if b == O {
                    continue;
                }
                for &c in m {
                    if c == O || c == b {
                        continue;
                    }
                    let mut a: Vec<P> = l.iter().copied().filter(|&q| q != O && q != b).collect();
                    a.extend(m.iter().copied().filter(|&q| q != O && q != c));
                    let s = S::from(&a);
                    if s.has(O) || s.has(b) || s.has(c) {
                        continue;
                    }
                    let mut h = vec![O, b, c];
                    h.sort();
                    raw.push((s, h.into_boxed_slice()));
                }
            }
        }
    }
    reduce(raw, CAP)
}

// ------------------------------------------------------- the backward step

// The supports of R_{m+1} rooted at each of their points, in every
// orientation: the support minus the root, translated so the root is 0.
fn rooted_keys(prev: &Db, m: usize) -> HashSet<S> {
    let mut keys: HashSet<S> = HashSet::new();
    for a in prev.map.keys() {
        if a.len() > m + 1 {
            continue;
        }
        for r in 0..8u8 {
            let ra: Vec<P> = a.sl().iter().map(|q| q.rot(r)).collect();
            for &p in &ra {
                keys.insert(S::from(&ra.iter().filter(|&&q| q != p).map(|q| q.sub(p)).collect::<Vec<P>>()));
            }
        }
    }
    keys
}

fn subsets_of_size(s: &S, r: usize) -> Vec<S> {
    let n = s.len();
    let mut out = Vec::new();
    for mask in 0u32..(1u32 << n) {
        if mask.count_ones() as usize == r {
            out.push(s.sub_mask(mask));
        }
    }
    out
}

fn n_threads(req: usize) -> usize {
    if req > 0 {
        req
    } else {
        std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4)
    }
}

// All unions of rooted supports with at most m points (no span condition on
// the plane), up to the symmetries fixing the root. A union is built from one of its
// largest members by adding members no larger than the current union; a
// member b added to a union u of size k must share r = max(0, k+|b|-m) points
// with it, so it is indexed by each of its r-subsets.
fn enumerate_unions(rt: &HashSet<S>, m: usize, threads: usize) -> Vec<S> {
    let mut layers: Vec<HashSet<S>> = (0..=m).map(|_| HashSet::new()).collect();
    for b in rt.iter() {
        if b.len() <= m {
            layers[b.len()].insert(canon0(b));
        }
    }
    let mut index: Vec<HashMap<S, Vec<S>>> = (0..m).map(|_| HashMap::new()).collect();
    for b in rt.iter() {
        for k in b.len()..m {
            let r = (k + b.len()).saturating_sub(m);
            if r == 0 {
                index[k].entry(S::new()).or_default().push(*b);
            } else {
                for q in subsets_of_size(b, r) {
                    index[k].entry(q).or_default().push(*b);
                }
            }
        }
    }
    for k in 0..m {
        let cur: Vec<S> = layers[k].iter().copied().collect();
        if cur.is_empty() {
            continue;
        }
        let next = AtomicUsize::new(0);
        let found: Mutex<Vec<HashSet<S>>> = Mutex::new(Vec::new());
        let idx = &index[k];
        std::thread::scope(|sc| {
            for _ in 0..threads {
                sc.spawn(|| {
                    let mut local: HashSet<S> = HashSet::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= cur.len() {
                            break;
                        }
                        let u = cur[i];
                        for mask in 0u32..(1u32 << k) {
                            let a = u.sub_mask(mask);
                            if let Some(list) = idx.get(&a) {
                                for b in list {
                                    if b.subset_of(&u) {
                                        continue;
                                    }
                                    let v = match u.union(b) {
                                        Some(v) => v,
                                        None => fatal("union overflow"),
                                    };
                                    if v.len() > m {
                                        fatal("union larger than m");
                                    }
                                    local.insert(canon0(&v));
                                }
                            }
                        }
                    }
                    found.lock().unwrap().push(local);
                });
            }
        });
        for set in found.into_inner().unwrap() {
            for v in set {
                layers[v.len()].insert(v);
            }
        }
    }
    let sizes: Vec<usize> = layers.iter().map(|l| l.len()).collect();
    println!("    unions by size {:?}", sizes);
    let mut all: Vec<S> = Vec::new();
    for l in layers {
        let mut v: Vec<S> = l.into_iter().collect();
        v.sort_by(|a, b| a.sl().cmp(b.sl()));
        all.extend(v);
    }
    all
}

// ------------------------------------------------- bit sets over local points
//
// Within one union U all candidate sets F_i = h_i \ U are subsets of a small
// set of points. These points get local indices 0..n and the sets become bit
// sets of L = max(1, ceil(n/64)) words. Only the representation changes: the
// sets, their intersections and unions are the same as with point lists.

// A fast hash for bit-set keys (only the speed of the maps depends on it).
#[derive(Default)]
struct FxH(u64);

impl std::hash::Hasher for FxH {
    #[inline]
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut w = [0u8; 8];
            w[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(w));
        }
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

type BsMap<V> = HashMap<Box<[u64]>, V, std::hash::BuildHasherDefault<FxH>>;

#[inline]
fn bs_subset(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b.iter()).all(|(x, y)| x & !y == 0)
}

#[inline]
fn bs_zero(a: &[u64]) -> bool {
    a.iter().all(|&x| x == 0)
}

#[inline]
fn bs_count(a: &[u64]) -> u32 {
    a.iter().map(|x| x.count_ones()).sum()
}

fn bs_min(a: &[u64]) -> Option<usize> {
    for (w, &x) in a.iter().enumerate() {
        if x != 0 {
            return Some(w * 64 + x.trailing_zeros() as usize);
        }
    }
    None
}

fn bs_and(a: &[u64], b: &[u64]) -> Box<[u64]> {
    a.iter().zip(b.iter()).map(|(x, y)| x & y).collect()
}

fn bs_or(a: &[u64], b: &[u64]) -> Box<[u64]> {
    a.iter().zip(b.iter()).map(|(x, y)| x | y).collect()
}

fn bs_andnot(a: &[u64], b: &[u64]) -> Box<[u64]> {
    a.iter().zip(b.iter()).map(|(x, y)| x & !y).collect()
}

struct BitIter {
    x: u64,
    base: usize,
}

impl Iterator for BitIter {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.x == 0 {
            return None;
        }
        let t = self.x.trailing_zeros() as usize;
        self.x &= self.x - 1;
        Some(self.base + t)
    }
}

fn bs_bits(a: &[u64]) -> impl Iterator<Item = usize> + '_ {
    a.iter().enumerate().flat_map(|(w, &x)| BitIter { x, base: w * 64 })
}

// Keep a list of bit sets inclusion-minimal (the same rule as insert_min).
fn insert_min_bs(list: &mut Vec<Box<[u64]>>, h: Box<[u64]>) {
    if list.iter().any(|g| bs_subset(g, &h)) {
        return;
    }
    list.retain(|g| !bs_subset(&h, g));
    list.push(h);
}

// An inclusion-minimal antichain with buckets by lowest point, so that the
// test "some member is a subset of v" only looks at members whose lowest
// point lies in v (a subset of v must contain its own lowest point in v).
struct Anti {
    n: usize,
    rows: Vec<Box<[u64]>>,
    alive: Vec<bool>,
    buckets: Vec<Vec<u32>>, // buckets[n] holds the empty set
}

impl Anti {
    fn new(n: usize) -> Anti {
        Anti { n, rows: Vec::new(), alive: Vec::new(), buckets: (0..=n).map(|_| Vec::new()).collect() }
    }

    fn dominates(&self, v: &[u64]) -> bool {
        if self.buckets[self.n].iter().any(|&id| self.alive[id as usize]) {
            return true;
        }
        for b in bs_bits(v) {
            for &id in &self.buckets[b] {
                let id = id as usize;
                if self.alive[id] && bs_subset(&self.rows[id], v) {
                    return true;
                }
            }
        }
        false
    }

    // Insert v, which no member dominates, and drop the members it dominates.
    fn insert(&mut self, v: Box<[u64]>) {
        for id in 0..self.rows.len() {
            if self.alive[id] && bs_subset(&v, &self.rows[id]) {
                self.alive[id] = false;
            }
        }
        let b = bs_min(&v).unwrap_or(self.n);
        self.buckets[b].push(self.rows.len() as u32);
        self.rows.push(v);
        self.alive.push(true);
    }

    fn members(&self) -> impl Iterator<Item = &Box<[u64]>> + '_ {
        self.rows.iter().zip(self.alive.iter()).filter(|(_, &a)| a).map(|(r, _)| r)
    }
}

// Local indices for the points of one union; reused across unions.
const GRID: i32 = 128;
const GRID_W: usize = (2 * GRID + 1) as usize;

struct Scratch {
    grid: Vec<u32>, // local index + 1, 0 for none
    touched: Vec<usize>,
    extra: HashMap<P, u32>,
    pts: Vec<P>,
    flat: Vec<u32>,
    starts: Vec<usize>,
}

impl Scratch {
    fn new() -> Scratch {
        Scratch {
            grid: vec![0; GRID_W * GRID_W],
            touched: Vec::new(),
            extra: HashMap::new(),
            pts: Vec::new(),
            flat: Vec::new(),
            starts: Vec::new(),
        }
    }

    fn reset(&mut self) {
        for &c in &self.touched {
            self.grid[c] = 0;
        }
        self.touched.clear();
        self.extra.clear();
        self.pts.clear();
        self.flat.clear();
        self.starts.clear();
    }

    #[inline]
    fn index(&mut self, q: P) -> u32 {
        let (x, y) = (q.x as i32, q.y as i32);
        if x.abs() <= GRID && y.abs() <= GRID {
            let c = (y + GRID) as usize * GRID_W + (x + GRID) as usize;
            let v = self.grid[c];
            if v != 0 {
                return v - 1;
            }
            let id = self.pts.len() as u32;
            self.pts.push(q);
            self.grid[c] = id + 1;
            self.touched.push(c);
            id
        } else {
            if let Some(&id) = self.extra.get(&q) {
                return id;
            }
            let id = self.pts.len() as u32;
            self.pts.push(q);
            self.extra.insert(q, id);
            id
        }
    }

    // The local index of q if q already has one (no new index is made).
    #[inline]
    fn find(&self, q: P) -> Option<u32> {
        let (x, y) = (q.x as i32, q.y as i32);
        if x.abs() <= GRID && y.abs() <= GRID {
            let v = self.grid[(y + GRID) as usize * GRID_W + (x + GRID) as usize];
            if v != 0 {
                Some(v - 1)
            } else {
                None
            }
        } else {
            self.extra.get(&q).copied()
        }
    }
}

const MEMO_CAP_WORDS: usize = 1 << 22;

// r = 0: every inclusion-minimal union V of a nonempty subfamily of F whose
// intersection is empty. The search keeps (I, V), the intersection and union
// of the sets chosen so far, starting from I = all points that occur and
// V = empty, and branches on one point p of I: a subfamily that ends with an
// empty intersection contains a set without p, so it suffices to add each
// such set in turn (any choice of p is complete; p is the point contained in
// the most sets, so that the fewest branches remain). Two prunings, both of
// which only drop unions that contain a union found elsewhere:
//  * if a member d of the found antichain lies in V, every completion of V
//    contains d, which is itself a valid union, so it cannot be minimal
//    unless it equals d, which is already recorded;
//  * if the same I was reached before with a union V0 contained in V, the
//    branching from I depends only on I, so every completion V u W of the
//    present state contains the completion V0 u W found from the earlier
//    state, which was explored completely (I strictly shrinks along a path,
//    so the earlier state is not an ancestor).
// The result is therefore exactly the set of minimal unions.
//
// Seeds (pruning by implication). The caller may give seed sets G: a union
// V that contains a seed yields a requirement implied by a requirement that
// is already in the raw set of the step (see seed_sets), so it is not
// needed. A state whose V contains a seed is cut like a dominated one: every
// completion contains the seed too. With seeds the result is exactly the
// set of minimal unions that contain no seed. Proof: every union found is
// minimal, as without seeds, because a smaller union V' would contain no
// seed either and so would be dominated at the end by a member d of the
// antichain with d inside V' (the argument above, with "dominated by a
// member or a seed" in place of "dominated by a member"); conversely a
// minimal union without a seed is dominated at the end by a member, which
// is a union inside it, hence equal to it.
struct EmptyInter<'a> {
    f: &'a [Box<[u64]>],
    nf: usize,
    fl: usize,
    cols: Vec<u64>, // cols[p * fl ..] = the sets that contain point p
    colcount: Vec<u32>,
    done: Anti,
    seed: Anti,
    memo: BsMap<Vec<Box<[u64]>>>,
    memo_words: usize,
}

impl<'a> EmptyInter<'a> {
    fn visit(&mut self, i: &[u64], v: &[u64]) {
        if self.done.dominates(v) || self.seed.dominates(v) {
            return;
        }
        if bs_zero(i) {
            self.done.insert(v.into());
            return;
        }
        if let Some(list) = self.memo.get(i) {
            if list.iter().any(|v0| bs_subset(v0, v)) {
                return;
            }
        }
        if self.memo_words < MEMO_CAP_WORDS {
            self.memo_words += i.len() + v.len();
            insert_min_bs(self.memo.entry(i.into()).or_default(), v.into());
        }
        let mut best = usize::MAX;
        let mut best_count = 0u32;
        for b in bs_bits(i) {
            let c = self.colcount[b];
            if best == usize::MAX || c > best_count {
                best = b;
                best_count = c;
            }
        }
        if best_count as usize == self.nf {
            return; // every set contains this point of I: no completion
        }
        let col: Vec<u64> = self.cols[best * self.fl..(best + 1) * self.fl].to_vec();
        let f = self.f;
        for w in 0..self.fl {
            let mut lack = !col[w];
            let hi = (w + 1) * 64;
            if hi > self.nf {
                let keep = self.nf - w * 64;
                lack &= if keep == 64 { u64::MAX } else { (1u64 << keep) - 1 };
            }
            while lack != 0 {
                let t = lack.trailing_zeros() as usize;
                lack &= lack - 1;
                let s = &f[w * 64 + t];
                let ni = bs_and(i, s);
                let nv = bs_or(v, s);
                self.visit(&ni, &nv);
            }
        }
    }
}

fn empty_intersections(f: &[Box<[u64]>], n: usize, l: usize, seeds: Vec<Box<[u64]>>) -> Vec<Box<[u64]>> {
    let nf = f.len();
    // The seeds as an inclusion-minimal antichain (smallest first).
    let mut seeds = seeds;
    seeds.sort_by_key(|s| bs_count(s));
    let mut seed = Anti::new(n);
    for s in seeds {
        if !seed.dominates(&s) {
            seed.insert(s);
        }
    }
    let zero = vec![0u64; l];
    if seed.dominates(&zero) {
        // An empty seed: every requirement of this union is implied.
        return Vec::new();
    }
    if f.iter().any(|s| bs_zero(s)) {
        // F is an antichain, so the empty set is its only member; it
        // contains no seed (checked above).
        return vec![zero.into_boxed_slice()];
    }
    let fl = nf.div_ceil(64);
    let mut cols = vec![0u64; n * fl];
    let mut colcount = vec![0u32; n];
    for (j, s) in f.iter().enumerate() {
        for b in bs_bits(s) {
            cols[b * fl + j / 64] |= 1u64 << (j % 64);
            colcount[b] += 1;
        }
    }
    let mut universe = vec![0u64; l];
    for s in f {
        for (u, x) in universe.iter_mut().zip(s.iter()) {
            *u |= x;
        }
    }
    let mut st = EmptyInter {
        f,
        nf,
        fl,
        cols,
        colcount,
        done: Anti::new(n),
        seed,
        memo: BsMap::default(),
        memo_words: 0,
    };
    st.visit(&universe, &zero);
    st.done.members().cloned().collect()
}

// Seeds for a union u with |u| = m (see EmptyInter): for every requirement
// (A', h') of the seed family placed with A' inside u, the set h' \ u \ {0}
// as a bit set over the local points of u, when all its points are local (a
// seed with any other point can never lie in a union V of local points).
// (A', h') implies (u, {0} u V) for every V that contains the seed, since A'
// lies in u and h' \ u in {0} u V. The seed family consists of requirements
// of the raw set of the step that pass its size filter, so every
// requirement left out this way is dropped by the reduction anyway: the
// reduction keeps exactly the requirements of the raw set that no other
// requirement of it implies, and implication is transitive. The lists of a
// family are closed under the symmetries of their key, so one placement of
// each key suffices, as in Db::implied.
fn seed_sets(sd: &Db, u: &S, sc: &Scratch, l: usize) -> Vec<Box<[u64]>> {
    let mut out = Vec::new();
    let k = u.len();
    for mask in 1u32..(1u32 << k) {
        let c = mask.count_ones() as usize;
        if c < sd.min || c > sd.max {
            continue;
        }
        let sub = u.sub_mask(mask);
        let (key, xf) = canon_one(&sub);
        if let Some(list) = sd.map.get(&key) {
            'g: for g in list {
                let mut row = vec![0u64; l];
                for &q in g.iter() {
                    let z = xf.back(q);
                    if z == O || u.has(z) {
                        continue;
                    }
                    match sc.find(z) {
                        Some(id) => row[id as usize / 64] |= 1u64 << (id % 64),
                        None => continue 'g,
                    }
                }
                out.push(row.into_boxed_slice());
            }
        }
    }
    out
}

// r > 0: for every intersection I of a nonempty subfamily, the minimal unions
// V of the subfamilies with that intersection, found by adding the sets of F
// one at a time to groups keyed by intersection, on bit sets. Its result
// does not depend on the order of F: a state
// is kept for (I, V) only if a subfamily has intersection I and union V, and
// every subfamily is dominated by a state with its intersection.
fn small_intersections(f: &[Box<[u64]>]) -> BsMap<Vec<Box<[u64]>>> {
    let mut groups: BsMap<Vec<Box<[u64]>>> = BsMap::default();
    for s in f {
        let mut todo: Vec<(Box<[u64]>, Box<[u64]>)> = vec![(s.clone(), s.clone())];
        for (i, vs) in groups.iter() {
            if bs_subset(i, s) {
                continue;
            }
            let ni = bs_and(i, s);
            for v in vs {
                todo.push((ni.clone(), bs_or(v, s)));
            }
        }
        for (i, v) in todo {
            insert_min_bs(groups.entry(i).or_default(), v);
        }
    }
    groups
}

// The new requirements of the backward step that come from one union u of
// rooted supports (all of which lie in u): the candidate sets F_i = h_i \ u of
// the requirements with B_i in u, reduced to the inclusion-minimal ones, then
// for each nonempty subfamily with intersection I (|I| <= m - |u|, and I = 0
// when |u| = m) and minimal union V, the requirement (u u I, {0} u (V \ I)).
fn union_requirements(
    prev: &Db,
    rt: &HashSet<S>,
    u: &S,
    m: usize,
    seeds: Option<&Db>,
    sc: &mut Scratch,
    out: &mut HashSet<(S, Box<[P]>)>,
) {
    sc.reset();
    let k = u.len();
    for mask in 0u32..(1u32 << k) {
        let sub = u.sub_mask(mask);
        if !rt.contains(&sub) {
            continue;
        }
        let mut v = sub.sl().to_vec();
        v.push(O);
        let a = S::from(&v);
        if a.len() != sub.len() + 1 {
            fatal("rooted support contains the root");
        }
        let (key, xf) = canon_one(&a);
        if let Some(list) = prev.map.get(&key) {
            for g in list {
                sc.starts.push(sc.flat.len());
                for &q in g.iter() {
                    let z = xf.back(q);
                    if u.has(z) {
                        continue;
                    }
                    let id = sc.index(z);
                    sc.flat.push(id);
                }
            }
        }
    }
    let nraw = sc.starts.len();
    if nraw == 0 {
        fatal("a union without requirements");
    }
    let n = sc.pts.len();
    let l = n.div_ceil(64).max(1);
    let mut raw: Vec<Box<[u64]>> = Vec::with_capacity(nraw);
    for r in 0..nraw {
        let a = sc.starts[r];
        let b = if r + 1 < nraw { sc.starts[r + 1] } else { sc.flat.len() };
        let mut row = vec![0u64; l];
        for &id in &sc.flat[a..b] {
            row[id as usize / 64] |= 1u64 << (id % 64);
        }
        raw.push(row.into_boxed_slice());
    }
    // Inclusion-minimal sets, smallest first: a set can only be dominated by
    // a set of at most its size, which comes earlier; equal sets are dropped.
    raw.sort_by_key(|s| bs_count(s));
    let mut kept = Anti::new(n);
    for s in raw {
        if !kept.dominates(&s) {
            kept.insert(s);
        }
    }
    let f: Vec<Box<[u64]>> = kept.members().cloned().collect();
    let r = m - k;
    let pts = &sc.pts;
    let mut emit = |iset: &[u64], d: &[u64]| {
        let mut zp: Vec<P> = u.sl().to_vec();
        zp.extend(bs_bits(iset).map(|b| pts[b]));
        let z = S::from(&zp);
        if z.len() > m {
            fatal("support larger than m");
        }
        let mut h: Vec<P> = bs_bits(d).map(|b| pts[b]).collect();
        h.push(O);
        h.sort();
        out.insert(canon_pair(&z, &h));
    };
    if r == 0 {
        let zero = vec![0u64; l];
        let gs = match seeds {
            Some(sd) => seed_sets(sd, u, sc, l),
            None => Vec::new(),
        };
        for v in empty_intersections(&f, n, l, gs) {
            emit(&zero, &v);
        }
    } else {
        for (i, vs) in small_intersections(&f) {
            if bs_count(&i) as usize <= r {
                for v in vs {
                    emit(&i, &bs_andnot(&v, &i));
                }
            }
        }
    }
}

// The unions of one group are processed in chunks, only to print progress.
const CHUNK: usize = 25_000;

// One pass over a group of unions (a: fewer than m points, b: m points),
// spread over the threads; the union of the new requirements they produce.
fn run_group(
    prev: &Db,
    rt: &HashSet<S>,
    unions: &[S],
    m: usize,
    threads: usize,
    seeds: Option<&Db>,
    group: char,
    t0: Instant,
) -> HashSet<(S, Box<[P]>)> {
    let mut all: HashSet<(S, Box<[P]>)> = HashSet::new();
    let total = unions.len();
    if total == 0 {
        return all;
    }
    let nchunks = total.div_ceil(CHUNK);
    println!(
        "    group {}: {} unions {}, {} chunks{}",
        group,
        total,
        if group == 'a' { "with fewer than m points" } else { "with m points" },
        nchunks,
        if seeds.is_some() { ", pruned by the seed family" } else { "" }
    );
    let mut compute_secs = 0f64;
    let mut finished = 0usize;
    for c in 0..nchunks {
        let lo = c * CHUNK;
        let hi = ((c + 1) * CHUNK).min(total);
        let tc = Instant::now();
        let next = AtomicUsize::new(lo);
        let parts: Mutex<Vec<HashSet<(S, Box<[P]>)>>> = Mutex::new(Vec::new());
        std::thread::scope(|sc| {
            for _ in 0..threads {
                sc.spawn(|| {
                    let mut local: HashSet<(S, Box<[P]>)> = HashSet::new();
                    let mut scratch = Scratch::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= hi {
                            break;
                        }
                        union_requirements(prev, rt, &unions[i], m, seeds, &mut scratch, &mut local);
                    }
                    parts.lock().unwrap().push(local);
                });
            }
        });
        for p in parts.into_inner().unwrap() {
            all.extend(p);
        }
        finished += hi - lo;
        compute_secs += tc.elapsed().as_secs_f64();
        let eta = compute_secs / finished as f64 * (total - finished) as f64;
        if nchunks > 1 || c + 1 == nchunks {
            println!(
                "    group {}: {} / {} unions processed, chunk {} / {}  ({:.1}s, about {:.0}s to go in this group)",
                group,
                finished,
                total,
                c + 1,
                nchunks,
                t0.elapsed().as_secs_f64(),
                eta
            );
        }
    }
    all
}

// One backward step, in two groups of unions: a, those with fewer than m
// points, and b, those with m points (for m = 5 these are almost all of the
// unions and of the time). The new requirements of group a, together with
// the inherited ones, are reduced to the seed family, which prunes the search
// of group b (see seed_sets and EmptyInter); with prune = false (--no-prune)
// group b runs without seeds. The reduced family is the same either way: the
// requirements that pruning leaves out are implied by requirements of the raw
// set. The unions are taken in a fixed order (sorted, then a fixed shuffle),
// so that the expensive unions are spread over the run; the result does not
// depend on the order.
fn step(prev: &Db, m: usize, threads: usize, label: &str, prune: bool) -> Db {
    let t0 = Instant::now();
    println!("[{}] backward step to m = {}", label, m);
    let rt = rooted_keys(prev, m);
    println!("    rooted supports {}  ({:.1}s)", rt.len(), t0.elapsed().as_secs_f64());
    let mut unions = enumerate_unions(&rt, m, threads);
    println!("    unions {}  ({:.1}s)", unions.len(), t0.elapsed().as_secs_f64());
    unions.sort_by(|a, b| a.sl().cmp(b.sl()));
    let mut seed: u64 = 0x9e3779b97f4a7c15;
    for i in (1..unions.len()).rev() {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let j = (seed % (i as u64 + 1)) as usize;
        unions.swap(i, j);
    }
    let (small, full): (Vec<S>, Vec<S>) = unions.into_iter().partition(|u| u.len() < m);
    let mut inherited: Vec<(S, Box<[P]>)> = Vec::new();
    for (a, hs) in &prev.map {
        if a.len() <= m {
            for h in hs {
                inherited.push((*a, h.clone()));
            }
        }
    }
    let mut all = run_group(prev, &rt, &small, m, threads, None, 'a', t0);
    let seeds = if prune && !full.is_empty() {
        let mut raw: Vec<(S, Box<[P]>)> = inherited.clone();
        raw.extend(all.iter().cloned());
        let sd = reduce(raw, m);
        println!("    seed family: {} supports  ({:.1}s)", sd.map.len(), t0.elapsed().as_secs_f64());
        Some(sd)
    } else {
        None
    };
    let gb = run_group(prev, &rt, &full, m, threads, seeds.as_ref(), 'b', t0);
    drop(seeds);
    all.extend(gb);
    let new_count = all.len();
    for x in inherited {
        all.insert(x);
    }
    println!("    raw requirements {} new, {} with inherited  ({:.1}s)", new_count, all.len(), t0.elapsed().as_secs_f64());
    drop(rt);
    let db = reduce(all.into_iter().collect(), m);
    println!("    reduced  ({:.1}s, peak memory {})", t0.elapsed().as_secs_f64(), peak_mem());
    db
}

// ============================================================ localization
//
// Part 2 (section 3 of the description): levels j = 5, 4, 3, 2. At level j
// White's move j is next and Black has at most j stones.

const LEAF: u32 = u32::MAX; // marks the test of a requirement of R5
const PMARK: u16 = u16::MAX - 1; // map code of the deleted point p of a test
const PASS: u16 = u16::MAX; // the White option "pass" in a result of eval
const WCAP: usize = 6; // most white stones that F is ever evaluated with
const MEMO_CAP: usize = 1 << 25; // entries per level; beyond it nothing is stored

// A black set X together with all level-j tests whose support lies in X.
//   d: D_X = (union of the query sets of these tests) \ X, sorted. A white set
//      W (disjoint from X) matters only through W n d; it is passed around as
//      the sorted list of the indices of its points in d. White moves outside
//      d are equivalent to passing, moves in X are illegal.
//   test t: q(t) = its query set minus X, as a bit set over d (points of X are
//      black and never white);
//      sub[t] = LEAF for a requirement (A,h) of R5, which fails iff W misses h;
//      otherwise sub[t] = r for the test (T\{p}, {p} u D_T, f) made from the
//      record T = number r of level j+1, f(W) = [p not in W] and
//      F_{j+1}(T, W n D_T). Then maps[moff[t]..moff[t+1]] gives, for the
//      points of q(t) in increasing order, PMARK for p and otherwise the
//      index of the point in the d of record r (in the record's canonical
//      coordinates).
struct Info {
    pts: S,
    d: Vec<P>,
    l: usize,
    qbits: Vec<u64>,
    sub: Vec<u32>,
    moff: Vec<u32>,
    maps: Vec<u16>,
}

impl Info {
    #[inline]
    fn ntests(&self) -> usize {
        self.sub.len()
    }
    #[inline]
    fn q(&self, t: usize) -> &[u64] {
        &self.qbits[t * self.l..(t + 1) * self.l]
    }
    fn index_of(&self, z: P) -> Option<u16> {
        self.d.binary_search(&z).ok().map(|i| i as u16)
    }
}

#[inline]
fn has_bit(q: &[u64], i: u16) -> bool {
    (q[i as usize / 64] >> (i % 64)) & 1 != 0
}

// The number of set bits of q below position i.
#[inline]
fn rank(q: &[u64], i: u16) -> usize {
    let w = i as usize / 64;
    let mut r: u32 = q[..w].iter().map(|x| x.count_ones()).sum();
    r += (q[w] & ((1u64 << (i % 64)) - 1)).count_ones();
    r as usize
}

// Build an Info from the active tests of x, each given as (sub, its query
// points outside x with their map codes).
fn assemble(x: &S, raw: Vec<(u32, Vec<(P, u16)>)>) -> Info {
    let mut d: Vec<P> = Vec::new();
    for (_, v) in &raw {
        for &(z, _) in v {
            d.push(z);
        }
    }
    d.sort_unstable();
    d.dedup();
    if d.len() >= 65_000 {
        fatal("query range too large");
    }
    if d.iter().any(|&z| x.has(z)) {
        fatal("a black point in the query range");
    }
    let l = d.len().div_ceil(64).max(1);
    let mut info = Info {
        pts: *x,
        d,
        l,
        qbits: Vec::with_capacity(raw.len() * l),
        sub: Vec::with_capacity(raw.len()),
        moff: Vec::with_capacity(raw.len() + 1),
        maps: Vec::new(),
    };
    info.moff.push(0);
    let mut v: Vec<(u16, u16)> = Vec::new();
    for (sub, pts) in raw {
        v.clear();
        for (z, c) in pts {
            match info.d.binary_search(&z) {
                Ok(i) => v.push((i as u16, c)),
                Err(_) => fatal("query point missing from the query range"),
            }
        }
        v.sort_unstable();
        if v.windows(2).any(|w| w[0].0 == w[1].0) {
            fatal("a point occurs twice in the query set of one test");
        }
        let base = info.qbits.len();
        info.qbits.resize(base + l, 0);
        for &(i, c) in &v {
            info.qbits[base + i as usize / 64] |= 1u64 << (i % 64);
            if sub != LEAF {
                info.maps.push(c);
            }
        }
        info.sub.push(sub);
        info.moff.push(info.maps.len() as u32);
    }
    info
}

// Level 5: the requirements (A,h) of R5 with A in x. The list stored for a
// canonical support is closed under its automorphisms, so one transform per
// subset finds every placement with support exactly that subset.
fn build_leaf(db: &Db, x: &S) -> Info {
    let n = x.len();
    let mut raw: Vec<(u32, Vec<(P, u16)>)> = Vec::new();
    for mask in 1u32..(1u32 << n) {
        let c = mask.count_ones() as usize;
        if c < db.min || c > db.max {
            continue;
        }
        let sub = x.sub_mask(mask);
        let (key, xf) = canon_one(&sub);
        if let Some(list) = db.map.get(&key) {
            for h in list {
                let pts: Vec<(P, u16)> = h.iter().map(|&q| xf.back(q)).filter(|z| !x.has(*z)).map(|z| (z, 0u16)).collect();
                raw.push((LEAF, pts));
            }
        }
    }
    assemble(x, raw)
}

// The tests of level j < 5, made from the records of level j+1, indexed by
// their canonical support K. An entry says: record sub, placed by xf (record
// coordinates -> coordinates of K) so that it becomes K u {pk}, with p = pk.
// For each (record, p) every transform onto K is entered, so the list of K is
// closed under the automorphisms of K; two entries with the same pk are the
// same test (the placed record and p determine the test) and are kept once.
struct Entry {
    sub: u32,
    pk: P,
    xf: Xf,
}

struct InnerFam {
    idx: HashMap<S, Vec<Entry>>,
    min: usize,
    max: usize,
}

fn inner_family(recs: &[Info]) -> InnerFam {
    let mut idx: HashMap<S, Vec<Entry>> = HashMap::new();
    let (mut min, mut max) = (usize::MAX, 0usize);
    for (r, info) in recs.iter().enumerate() {
        let t = &info.pts;
        if t.len() < 2 {
            fatal("a record with fewer than two stones: a test would have an empty support");
        }
        for &p in t.sl() {
            let rest: Vec<P> = t.sl().iter().copied().filter(|&q| q != p).collect();
            let a = S::from(&rest);
            let (key, xs) = canon_all(&a);
            min = min.min(a.len());
            max = max.max(a.len());
            let list = idx.entry(key).or_default();
            for xf in xs {
                let pk = xf.fwd(p);
                let img = S::from(&t.sl().iter().map(|&q| xf.fwd(q)).collect::<Vec<P>>());
                let mut want = key.sl().to_vec();
                want.push(pk);
                if img != S::from(&want) || key.has(pk) {
                    fatal("inconsistent placement of a record");
                }
                if let Some(e) = list.iter().find(|e| e.pk == pk) {
                    if e.sub != r as u32 {
                        fatal("two records with the same placement");
                    }
                    continue;
                }
                list.push(Entry { sub: r as u32, pk, xf });
            }
        }
    }
    InnerFam { idx, min, max }
}

// Level j < 5: the tests of fam (from the records subs of level j+1) whose
// support lies in x. A subset of x is mapped onto its canonical form K by
// tau; an entry of K then places its record in the coordinates of x by
// z -> tau^-1(xf(z)).
fn build_inner(fam: &InnerFam, subs: &[Info], x: &S) -> Info {
    let n = x.len();
    let mut raw: Vec<(u32, Vec<(P, u16)>)> = Vec::new();
    for mask in 1u32..(1u32 << n) {
        let c = mask.count_ones() as usize;
        if c < fam.min || c > fam.max {
            continue;
        }
        let sub = x.sub_mask(mask);
        let (key, tau) = canon_one(&sub);
        if let Some(list) = fam.idx.get(&key) {
            for e in list {
                let si = &subs[e.sub as usize];
                let mut pts: Vec<(P, u16)> = Vec::with_capacity(si.d.len() + 1);
                let p = tau.back(e.pk);
                if sub.has(p) {
                    fatal("the point p of a test lies in its support");
                }
                if !x.has(p) {
                    pts.push((p, PMARK));
                }
                for (i, &dq) in si.d.iter().enumerate() {
                    let z = tau.back(e.xf.fwd(dq));
                    if !x.has(z) {
                        pts.push((z, i as u16));
                    }
                }
                raw.push((e.sub, pts));
            }
        }
    }
    assemble(x, raw)
}

// Memo key: a record of some level (its number) and a white set inside its
// D_T, as the sorted indices of the points in the record's sorted D_T (in the
// record's canonical coordinates). The indices encode the point set exactly;
// the hash is used only to find the entry, equality compares everything.
#[derive(Clone, Copy, PartialEq, Eq)]
struct MKey {
    r: u32,
    n: u8,
    w: [u16; WCAP],
}

impl MKey {
    fn new(r: u32, w: &[u16]) -> MKey {
        if w.len() > WCAP {
            fatal("too many white stones for a memo key");
        }
        let mut k = MKey { r, n: w.len() as u8, w: [0; WCAP] };
        k.w[..w.len()].copy_from_slice(w);
        k
    }
}

impl Hash for MKey {
    fn hash<H: Hasher>(&self, h: &mut H) {
        let w = &self.w;
        h.write_u64(((self.r as u64) << 32) | ((self.n as u64) << 16) | w[0] as u64);
        h.write_u64(w[1] as u64 | (w[2] as u64) << 16 | (w[3] as u64) << 32 | (w[4] as u64) << 48);
        h.write_u64(w[5] as u64);
    }
}

type MemoMap = HashMap<MKey, bool, BuildHasherDefault<FxH>>;

// w plus the new index y (not in w), sorted, written to out; its length.
fn with_white(w: &[u16], y: u16, out: &mut [u16; WCAP]) -> usize {
    if w.len() + 1 > WCAP {
        fatal("too many white stones");
    }
    let mut n = 0;
    let mut placed = false;
    for &x in w {
        if !placed && y < x {
            out[n] = y;
            n += 1;
            placed = true;
        }
        out[n] = x;
        n += 1;
    }
    if !placed {
        out[n] = y;
        n += 1;
    }
    n
}

// Evaluation of F. recs[j] are the records of level j (with their Info);
// memo[j] holds F_j(record, W) for the records of level j.
struct Ctx<'a> {
    recs: &'a [Vec<Info>],
    memo: &'a mut [MemoMap],
    evals: [u64; 6],
}

impl<'a> Ctx<'a> {
    fn new(recs: &'a [Vec<Info>], memo: &'a mut [MemoMap]) -> Ctx<'a> {
        Ctx { recs, memo, evals: [0; 6] }
    }

    // F_j(record r of level j, W), memoised.
    fn f_rec(&mut self, j: usize, r: u32, w: &[u16]) -> bool {
        let key = MKey::new(r, w);
        if let Some(&v) = self.memo[j].get(&key) {
            return v;
        }
        let recs = self.recs;
        let v = self.eval(j, &recs[j][r as usize], w).is_none();
        if self.memo[j].len() < MEMO_CAP {
            self.memo[j].insert(key, v);
        }
        v
    }

    // Does test t of info (level j) fail, f(W) = 1?
    fn fails(&mut self, j: usize, info: &Info, t: usize, w: &[u16]) -> bool {
        let q = info.q(t);
        let sub = info.sub[t];
        if sub == LEAF {
            return !w.iter().any(|&y| has_bit(q, y));
        }
        let base = info.moff[t] as usize;
        let mut ww = [0u16; WCAP];
        let mut n = 0;
        for &y in w {
            if has_bit(q, y) {
                let c = info.maps[base + rank(q, y)];
                if c == PMARK {
                    return false; // p is white
                }
                ww[n] = c;
                n += 1;
            }
        }
        if n == 0 {
            // F_{j+1}(T, {}) = 1 for every record T: that is how records are chosen.
            return true;
        }
        ww[..n].sort_unstable();
        self.f_rec(j + 1, sub, &ww[..n])
    }

    // F_j(info.pts, W) by its definition. Returns None if F_j = 1 (every White
    // option leaves some active test failing), otherwise the option that makes
    // every test pass: PASS, or the index in info.d of a White move. If some
    // test fails with White passing, only a move in its query set can change
    // that test, so the candidate moves are the points of the intersection of
    // the query sets of all failing tests (minus X and W); each candidate y
    // must make every test pass, and only tests whose query set contains y can
    // change their value.
    fn eval(&mut self, j: usize, info: &Info, w: &[u16]) -> Option<u16> {
        self.evals[j] += 1;
        let l = info.l;
        let mut acc = vec![0u64; l];
        let mut any = false;
        for t in 0..info.ntests() {
            if self.fails(j, info, t, w) {
                let q = info.q(t);
                if !any {
                    acc.copy_from_slice(q);
                    for &y in w {
                        acc[y as usize / 64] &= !(1u64 << (y % 64));
                    }
                    any = true;
                } else {
                    for (a, b) in acc.iter_mut().zip(q.iter()) {
                        *a &= b;
                    }
                }
                if acc.iter().all(|&x| x == 0) {
                    return None;
                }
            }
        }
        if !any {
            return Some(PASS);
        }
        let mut w2 = [0u16; WCAP];
        for y in bs_bits(&acc) {
            let y = y as u16;
            let n2 = with_white(w, y, &mut w2);
            let mut ok = true;
            for t in 0..info.ntests() {
                if has_bit(info.q(t), y) && self.fails(j, info, t, &w2[..n2]) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Some(y);
            }
        }
        None
    }

    fn report(&self) {
        let ev: Vec<String> = (2..=5).map(|j| format!("F_{} {}", j, self.evals[j])).collect();
        let me: Vec<String> = (2..=5).map(|j| format!("level {} {}", j, self.memo[j].len())).collect();
        println!("    evaluations: {};  memo entries: {}", ev.join(", "), me.join(", "));
    }
}

// --------------------------------------------------- records of one level

fn tr_count(s: &S) -> u64 {
    (8 / canon_all(s).1.len()) as u64
}

// s translated so that its least point is the origin, and the translation.
fn normalize(s: &S) -> (S, P) {
    if s.len() == 0 {
        return (*s, O);
    }
    let m = s.p[0];
    let mut o = S::new();
    o.n = s.n;
    for i in 0..s.len() {
        o.p[i] = s.p[i].sub(m);
    }
    (o, m)
}

fn shift(s: &S, t: P) -> S {
    let mut o = *s;
    for i in 0..s.len() {
        o.p[i] = s.p[i].add(t);
    }
    o
}

fn rot_set(s: &S, r: u8) -> S {
    S::from(&s.sl().iter().map(|q| q.rot(r)).collect::<Vec<P>>())
}

// All unions U of supports (keys: the canonical supports of the level-j
// tests) with |U| <= j, up to translation and symmetry. Since 2s > j, two
// supports in such a union always meet (otherwise |U| >= 2s > j). Every such
// union is reached from one of its supports by adding the others one at a
// time: a support B added to the current union U (|U| = k, B not inside U)
// meets U in at least r = max(1, k + |B| - j) points. If r >= k, B contains
// U and the new union is B itself, which is a start; so only r < k and
// r < |B| are needed. Each orientation of each support is indexed by each of
// its r-subsets (translated so that the subset's least point is the origin),
// and a union U looks up each of its proper subsets.
fn record_unions(keys: &[S], j: usize) -> (Vec<S>, Vec<usize>) {
    let mut layers: Vec<HashSet<S>> = (0..=j).map(|_| HashSet::new()).collect();
    let mut orient: Vec<S> = Vec::new();
    for k in keys {
        if k.len() == 0 || k.len() > j {
            fatal("support size out of range");
        }
        layers[k.len()].insert(canon_one(k).0);
        let mut seen: Vec<S> = Vec::new();
        for r in 0..8u8 {
            let o = normalize(&rot_set(k, r)).0;
            if !seen.contains(&o) {
                seen.push(o);
            }
        }
        orient.extend(seen);
    }
    for k in 1..j {
        if layers[k].is_empty() {
            continue;
        }
        let mut index: HashMap<S, Vec<S>> = HashMap::new();
        for b in &orient {
            let r = (k + b.len()).saturating_sub(j).max(1);
            if r >= b.len() || r >= k {
                continue;
            }
            for q in subsets_of_size(b, r) {
                let (qn, m0) = normalize(&q);
                // b placed so that the least point of q is the origin
                index.entry(qn).or_default().push(shift(b, O.sub(m0)));
            }
        }
        let cur: Vec<S> = layers[k].iter().copied().collect();
        for u in &cur {
            for mask in 1u32..((1u32 << k) - 1) {
                let (qn, m0) = normalize(&u.sub_mask(mask));
                if let Some(list) = index.get(&qn) {
                    for bn in list {
                        let b = shift(bn, m0);
                        if b.subset_of(u) {
                            continue;
                        }
                        let v = u.union(&b).unwrap_or_else(|| fatal("union overflow"));
                        if v.len() > j || v.len() <= k {
                            fatal("union of unexpected size");
                        }
                        layers[v.len()].insert(canon_one(&v).0);
                    }
                }
            }
        }
    }
    let sizes: Vec<usize> = layers.iter().map(|l| l.len()).collect();
    let mut all: Vec<S> = Vec::new();
    for l in layers {
        let mut v: Vec<S> = l.into_iter().collect();
        v.sort_by(|a, b| a.sl().cmp(b.sl()));
        all.extend(v);
    }
    (all, sizes)
}

// All subsets of 0..n with 1..=kmax elements.
fn combos(n: usize, kmax: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, kmax: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if !cur.is_empty() {
            out.push(cur.clone());
        }
        if cur.len() == kmax {
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(i + 1, n, kmax, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    rec(0, n, kmax, &mut cur, &mut out);
    out
}

struct Checks {
    items: Vec<(String, bool)>,
    // Comparisons with numbers reported in the description that depend on
    // choices the proof leaves open (the query range D used to build the
    // records): printed and summarised, but not part of the verdict.
    agree: Vec<(String, bool)>,
}

impl Checks {
    fn check(&mut self, what: String, ok: bool) -> bool {
        println!("  check {}  {}", if ok { "ok  " } else { "FAIL" }, what);
        self.items.push((what, ok));
        ok
    }
    fn eq(&mut self, what: &str, got: u64, want: u64) -> bool {
        self.check(format!("{}: {} (expected {})", what, got, want), got == want)
    }
    fn doc(&mut self, what: &str, got: u64, want: u64) {
        let ok = got == want;
        println!(
            "  information {}  {}: {} (the description reports {})",
            if ok { "agrees " } else { "DIFFERS" },
            what,
            got,
            want
        );
        self.agree.push((format!("{}: {} (description {})", what, got, want), ok));
    }
}

struct LevelWant {
    j: usize,
    s: usize,
    total: u64,
    by_size: &'static [(usize, u64)],
    doc_sets: u64,
}

// The values of the description (section 4), up to translation.
const LEVELS: [LevelWant; 4] = [
    LevelWant { j: 5, s: 3, total: 42_295, by_size: &[(4, 344), (5, 41_951)], doc_sets: 129_774 },
    LevelWant { j: 4, s: 3, total: 5_472, by_size: &[(3, 12), (4, 5_460)], doc_sets: 22_514 },
    LevelWant { j: 3, s: 2, total: 214, by_size: &[(3, 214)], doc_sets: 1_678 },
    LevelWant { j: 2, s: 2, total: 4, by_size: &[(2, 4)], doc_sets: 34 },
];

// The records of level j. fam = None: level 5, tests from R5; otherwise the
// tests made from the records recs[j+1]. Candidates: every union U of
// supports with |U| <= j, and U u E for every nonempty E in D(U) \ U with
// |U u E| <= j (D(U) = the query range of the Info of U); each distinct T
// (up to symmetry) is evaluated with all the tests active in T, and kept if
// F_j(T, {}) = 1.
fn records_at(j: usize, r5: &Db, fam: Option<&InnerFam>, recs: &[Vec<Info>], memo: &mut [MemoMap], ck: &mut Checks, want: &LevelWant) -> Vec<Info> {
    let t0 = Instant::now();
    println!("[level {}] records before White's move {} (Black has at most {} stones)", j, j, j);
    let mut keys: Vec<S> = match fam {
        None => r5.map.keys().copied().collect(),
        Some(f) => f.idx.keys().copied().collect(),
    };
    keys.sort_by(|a, b| (a.len(), a.sl()).cmp(&(b.len(), b.sl())));
    let ntests: u64 = match fam {
        None => r5.map.iter().map(|(k, l)| tr_count(k) * l.len() as u64).sum(),
        Some(f) => f.idx.iter().map(|(k, l)| tr_count(k) * l.len() as u64).sum(),
    };
    let nsup: u64 = keys.iter().map(tr_count).sum();
    let s = keys.iter().map(|k| k.len()).min().unwrap_or(0);
    let smax = keys.iter().map(|k| k.len()).max().unwrap_or(0);
    println!(
        "  level-{} tests: {} up to translation, on {} supports up to translation ({} up to symmetry), support sizes {}..{}",
        j,
        ntests,
        nsup,
        keys.len(),
        s,
        smax
    );
    ck.doc(&format!("level {}: smallest support size s", j), s as u64, want.s as u64);
    if s == 0 || 2 * s <= j {
        fatal(&format!("level {}: the hypothesis 2s > j of the localization lemma fails (s = {})", j, s));
    }
    println!("  hypothesis of the localization lemma: 2s = {} > j = {}", 2 * s, j);
    let (unions, sizes) = record_unions(&keys, j);
    println!(
        "  unions of supports with at most {} points: {} up to symmetry, by size {:?}  ({:.1}s)",
        j,
        unions.len(),
        sizes,
        t0.elapsed().as_secs_f64()
    );
    let build = |x: &S| -> Info {
        match fam {
            None => build_leaf(r5, x),
            Some(f) => build_inner(f, &recs[j + 1], x),
        }
    };
    let mut cand: HashSet<S> = HashSet::new();
    let mut max_du = 0usize;
    for u in &unions {
        cand.insert(*u);
        let room = j - u.len();
        if room == 0 {
            continue;
        }
        let info = build(u);
        max_du = max_du.max(info.d.len());
        for e in combos(info.d.len(), room) {
            let mut v = u.sl().to_vec();
            v.extend(e.iter().map(|&i| info.d[i]));
            let t = S::from(&v);
            if t.len() != v.len() {
                fatal("an extra stone inside the union");
            }
            cand.insert(canon_one(&t).0);
        }
    }
    let mut cand: Vec<S> = cand.into_iter().collect();
    cand.sort_by(|a, b| (a.len(), a.sl()).cmp(&(b.len(), b.sl())));
    let cand_tr: u64 = cand.iter().map(tr_count).sum();
    println!(
        "  sets T = U u E to evaluate: {} up to symmetry, {} up to translation (largest D(U) \\ U of a union with room: {} points)  ({:.1}s)",
        cand.len(),
        cand_tr,
        max_du,
        t0.elapsed().as_secs_f64()
    );
    println!("  information: the description reports {} sets tested by its own program at this level", want.doc_sets);
    let mut out: Vec<Info> = Vec::new();
    let mut ctx = Ctx::new(recs, memo);
    let every = (cand.len() / 10).max(1);
    for (i, t) in cand.iter().enumerate() {
        let info = build(t);
        if ctx.eval(j, &info, &[]).is_none() {
            out.push(info);
        }
        if (i + 1) % every == 0 || i + 1 == cand.len() {
            println!(
                "    {} / {} sets evaluated, {} records  ({:.1}s)",
                i + 1,
                cand.len(),
                out.len(),
                t0.elapsed().as_secs_f64()
            );
        }
    }
    ctx.report();
    let mut tr = vec![0u64; j + 1];
    let mut d4 = vec![0u64; j + 1];
    let (mut max_d, mut max_t, mut tests) = (0usize, 0usize, 0usize);
    for info in &out {
        let n = info.pts.len();
        if n > j || n == 0 {
            fatal("a record of impossible size");
        }
        tr[n] += tr_count(&info.pts);
        d4[n] += 1;
        max_d = max_d.max(info.d.len());
        max_t = max_t.max(info.ntests());
        tests += info.ntests();
    }
    let total: u64 = tr.iter().sum();
    println!("  records of level {}: stones  up to symmetry / up to translation", j);
    for n in 1..=j {
        if d4[n] > 0 {
            println!("    {:>2}  {:>8} / {:>8}", n, d4[n], tr[n]);
        }
    }
    println!(
        "    all {:>8} / {:>8}   (largest D_T: {} points, most tests in one record: {}, tests stored: {})",
        out.len(),
        total,
        max_d,
        max_t,
        tests
    );
    ck.doc(&format!("level {}: records up to translation", j), total, want.total);
    for n in 1..=j {
        let w = want.by_size.iter().find(|x| x.0 == n).map_or(0, |x| x.1);
        ck.doc(&format!("level {}: records of {} stones", j, n), tr[n], w);
    }
    if j > 2 && out.iter().any(|i| i.pts.len() < 2) {
        fatal("a record with fewer than two stones: the next level would have a test with an empty support");
    }
    if j > 2 {
        println!("  every record has at least 2 stones, so every level-{} test has a nonempty support", j - 1);
    }
    println!("  level {} done ({:.1}s, peak memory {})", j, t0.elapsed().as_secs_f64(), peak_mem());
    out
}

// Information only, not a check, at level 5. Within a union U of supports,
// a set h \ U that contains another set h' \ U of the same union is met by
// White whenever h' \ U is, and this stays so when further black points are
// added; so an extra black point that lies in no inclusion-minimal set h \ U
// and activates no further requirement never changes F_5. This counts the
// records T for which some union U of supports inside T has every point of
// T \ U in an inclusion-minimal set h \ U: the records that would remain if
// D(U) were replaced by the union of these minimal sets. Should the record
// counts differ from the expected ones, this number shows whether the choice
// of the query range explains it. The checks use D(U) as defined (the union
// of all the query sets).
fn minimal_query_info(r5: &Db, recs: &[Info]) {
    let mut yes = [0u64; 6];
    let mut no = [0u64; 6];
    for info in recs {
        let t = &info.pts;
        let n = t.len();
        let full = (1u32 << n) - 1;
        let mut reqs: Vec<Option<Vec<Vec<P>>>> = vec![None; 1 << n];
        for m in 1..=full {
            let s = t.sub_mask(m);
            let (key, xf) = canon_one(&s);
            if let Some(list) = r5.map.get(&key) {
                reqs[m as usize] = Some(list.iter().map(|h| sorted_image(h, |q| xf.back(q))).collect());
            }
        }
        let mut ok = false;
        for um in 1..=full {
            let mut cover = 0u32;
            for m in 1..=full {
                if m & !um == 0 && reqs[m as usize].is_some() {
                    cover |= m;
                }
            }
            if cover != um {
                continue;
            }
            let u = t.sub_mask(um);
            let mut sets: Vec<Vec<P>> = Vec::new();
            for m in 1..=full {
                if m & !um != 0 {
                    continue;
                }
                if let Some(hs) = &reqs[m as usize] {
                    for h in hs {
                        sets.push(h.iter().copied().filter(|z| !u.has(*z)).collect());
                    }
                }
            }
            sets.sort_by_key(|s| s.len());
            let mut mins: Vec<Vec<P>> = Vec::new();
            for s in sets {
                if !mins.iter().any(|g| is_subset(g, &s)) {
                    mins.push(s);
                }
            }
            if t.sl().iter().all(|&z| u.has(z) || mins.iter().any(|g| contains(g, z))) {
                ok = true;
                break;
            }
        }
        if ok {
            yes[n] += tr_count(t);
        } else {
            no[n] += tr_count(t);
        }
    }
    let ty: u64 = yes.iter().sum();
    let tn: u64 = no.iter().sum();
    println!(
        "  information (not a check): {} level-5 records (4 stones {}, 5 stones {}) have, for some union U of supports inside T, every stone of T \\ U in an inclusion-minimal set h \\ U; the other {} (4 stones {}, 5 stones {}) do not",
        ty, yes[4], yes[5], tn, no[4], no[5]
    );
}

// Level 2: the records must be exactly the four adjacent pairs.
fn level2_records_check(out: &[Info], ck: &mut Checks) {
    let mut got: BTreeSet<Vec<P>> = BTreeSet::new();
    for info in out {
        let v: Vec<String> = info.pts.sl().iter().map(|&q| fmt_p(q)).collect();
        println!("  level-2 record (canonical form): {{{}}}", v.join(", "));
        for r in 0..8u8 {
            got.insert(normalize(&rot_set(&info.pts, r)).0.sl().to_vec());
        }
    }
    let want: BTreeSet<Vec<P>> =
        [(1, 0), (0, 1), (1, 1), (1, -1)].iter().map(|&(x, y)| normalize(&S::from(&[O, pt(x, y)])).0.sl().to_vec()).collect();
    ck.check(
        "level 2: the records are exactly {(0,0),v} for v = (1,0), (0,1), (1,1), (1,-1), up to translation".to_string(),
        got == want,
    );
    ck.check("level 2: no record of fewer than 2 stones".to_string(), out.iter().all(|i| i.pts.len() >= 2));
}

fn fmt_p(p: P) -> String {
    format!("({},{})", p.x, p.y)
}

// =================================================================== opening

// The 20 offsets of section 5: |dx|, |dy| <= 2, not (0,0), (+-2,0), (0,+-2).
fn offsets20() -> Vec<(i32, i32)> {
    let mut v = Vec::new();
    for dx in -2..=2i32 {
        for dy in -2..=2i32 {
            if (dx, dy) == (0, 0) || (dy == 0 && dx.abs() == 2) || (dx == 0 && dy.abs() == 2) {
                continue;
            }
            v.push((dx, dy));
        }
    }
    v
}

const TABLE_W1: [(i32, i32); 4] = [(1, -1), (1, 0), (2, 1), (2, 2)];

// The table of section 5: for b2 (row), the w2 for each of the four w1;
// None where b2 is the point of w1.
type Row = ((i32, i32), [Option<(i32, i32)>; 4]);
const TABLE: [Row; 8] = [
    ((-1, -1), [Some((-2, -2)), Some((-2, -2)), Some((0, -1)), Some((0, -1))]),
    ((0, -1), [Some((0, -2)), Some((0, -2)), Some((-1, -1)), Some((0, -2))]),
    ((1, -1), [None, Some((0, -1)), Some((2, -2)), Some((0, -1))]),
    ((-1, 0), [Some((-2, 0)), Some((-2, 0)), Some((-2, 0)), Some((-2, 0))]),
    ((1, 0), [Some((2, 0)), None, Some((1, -1)), Some((0, -1))]),
    ((-1, 1), [Some((0, 1)), Some((-2, 2)), Some((-1, 0)), Some((0, 1))]),
    ((0, 1), [Some((0, 2)), Some((0, 2)), Some((0, 2)), Some((-1, 0))]),
    ((1, 1), [Some((2, 2)), Some((0, 1)), Some((-1, -1)), Some((0, 1))]),
];

// The indices in info.d of those of the points that lie there, sorted.
fn whites(info: &Info, pts: &[P]) -> Vec<u16> {
    let mut v: Vec<u16> = pts.iter().filter_map(|&z| info.index_of(z)).collect();
    v.sort_unstable();
    v.dedup();
    v
}

fn opening(fam2: &InnerFam, recs: &[Vec<Info>], memo: &mut [MemoMap], ck: &mut Checks) {
    let t0 = Instant::now();
    println!("[opening] b1 = (0,0), x to the right, y upwards; level-2 tests from the level-3 records");
    // The 20 first White moves and the four representatives.
    let offs: Vec<P> = offsets20().iter().map(|&(x, y)| pt(x, y)).collect();
    let offs_set: BTreeSet<P> = offs.iter().copied().collect();
    let mut orbits: Vec<Vec<P>> = Vec::new();
    let mut union: BTreeSet<P> = BTreeSet::new();
    for &(x, y) in &TABLE_W1 {
        let orb: BTreeSet<P> = (0..8u8).map(|r| pt(x, y).rot(r)).collect();
        union.extend(orb.iter().copied());
        orbits.push(orb.into_iter().collect());
    }
    let sizes: Vec<usize> = orbits.iter().map(|o| o.len()).collect();
    ck.check(
        format!(
            "the 20 offsets are the symmetry images of (1,-1), (1,0), (2,1), (2,2), orbit sizes {:?} (expected [4, 4, 8, 4])",
            sizes
        ),
        offs.len() == 20 && union == offs_set && sizes == vec![4, 4, 8, 4],
    );
    let nbrs: Vec<P> = [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)].iter().map(|&(x, y)| pt(x, y)).collect();
    let mut ctx = Ctx::new(recs, memo);
    let level2 = |x: &S| build_inner(fam2, &recs[3], x);

    // Every w1 of the 20 and every adjacent b2.
    println!("  for each w1 and adjacent b2: a w2 after which every level-2 test passes");
    let (mut good, mut bad) = (0u64, 0u64);
    for orb in &orbits {
        for &w1 in orb {
            let mut line = format!("  w1 {:>7}:", fmt_p(w1));
            for &b2 in &nbrs {
                if b2 == w1 {
                    line += &format!(" {:>7} occupied;", fmt_p(b2));
                    continue;
                }
                let info = level2(&S::from(&[O, b2]));
                let w = whites(&info, &[w1]);
                match ctx.eval(2, &info, &w) {
                    Some(y) => {
                        good += 1;
                        let m = if y == PASS { "pass".to_string() } else { fmt_p(info.d[y as usize]) };
                        line += &format!(" {:>7} -> {:>7};", fmt_p(b2), m);
                    }
                    None => {
                        bad += 1;
                        line += &format!(" {:>7} -> NONE;", fmt_p(b2));
                    }
                }
            }
            println!("{}", line);
        }
    }
    ck.eq("opening: (w1, adjacent b2) with F_2({b1,b2},{w1}) = 0 (White has a w2)", good, 152);
    ck.eq("opening: (w1, adjacent b2) with F_2({b1,b2},{w1}) = 1", bad, 0);
    ctx.report();

    // The w2 of the table of section 5.
    let (mut tab_ok, mut tab_bad, mut occ) = (0u64, 0u64, 0u64);
    for &((bx, by), row) in &TABLE {
        let b2 = pt(bx, by);
        for (c, cell) in row.iter().enumerate() {
            let w1 = pt(TABLE_W1[c].0, TABLE_W1[c].1);
            match *cell {
                None => {
                    if b2 == w1 {
                        occ += 1;
                    } else {
                        tab_bad += 1;
                        println!("  table: no w2 for b2 {} and w1 {}", fmt_p(b2), fmt_p(w1));
                    }
                }
                Some((x, y)) => {
                    let w2 = pt(x, y);
                    if b2 == w1 || w2 == O || w2 == b2 || w2 == w1 {
                        tab_bad += 1;
                        println!("  table: w2 {} is not a legal move for b2 {} and w1 {}", fmt_p(w2), fmt_p(b2), fmt_p(w1));
                        continue;
                    }
                    let info = level2(&S::from(&[O, b2]));
                    let w = whites(&info, &[w1, w2]);
                    let mut all_pass = true;
                    for t in 0..info.ntests() {
                        if ctx.fails(2, &info, t, &w) {
                            all_pass = false;
                            break;
                        }
                    }
                    if all_pass {
                        tab_ok += 1;
                    } else {
                        tab_bad += 1;
                        println!("  table: after w1 {}, b2 {}, w2 {} some level-2 test fails", fmt_p(w1), fmt_p(b2), fmt_p(w2));
                    }
                }
            }
        }
    }
    ck.eq("table of section 5: entries whose w2 makes every level-2 test pass", tab_ok, 30);
    ck.eq("table of section 5: entries marked occupied exactly where b2 = w1", occ, 2);
    ck.eq("table of section 5: bad entries", tab_bad, 0);

    // Non-adjacent b2: by the lemma (level 2: 2s > 2), F_2({b1,b2},W) = 1
    // would need a record inside {b1,b2}; the records are the adjacent pairs
    // (checked at level 2) and there is no record of one stone. A direct
    // evaluation for nearby b2, without any white stone, agrees.
    let r = 8i32;
    let (mut far, mut far_bad) = (0u64, 0u64);
    for x in -r..=r {
        for y in -r..=r {
            if x.abs() <= 1 && y.abs() <= 1 {
                continue;
            }
            far += 1;
            let info = level2(&S::from(&[O, pt(x, y)]));
            if ctx.eval(2, &info, &[]).is_none() {
                far_bad += 1;
                println!("  non-adjacent b2 ({},{}) has F_2 = 1", x, y);
            }
        }
    }
    println!(
        "  non-adjacent b2: no level-2 record lies in {{b1,b2}} (all records are adjacent pairs, none has one stone), so F_2 = 0 by the lemma"
    );
    ck.eq(&format!("direct check: non-adjacent b2 with max(|x|,|y|) <= {} and F_2({{b1,b2}},{{}}) = 1 (of {})", r, far), far_bad, 0);

    // Control: with w1 a pass, every adjacent b2 makes F_2 = 1.
    let mut ctl = 0u64;
    for &b2 in &nbrs {
        let info = level2(&S::from(&[O, b2]));
        if ctx.eval(2, &info, &[]).is_none() {
            ctl += 1;
        }
    }
    ck.eq("control: adjacent b2 with F_2({b1,b2},{}) = 1 when w1 is a pass", ctl, 8);
    ctx.report();
    println!("  opening done ({:.1}s, peak memory {})", t0.elapsed().as_secs_f64(), peak_mem());
}

// ============================================================= board counts

fn board_counts(ck: &mut Checks) {
    println!("[board] 15x15: ordered pairs (b1, w1) covered by section 7.2");
    let n = 15i32;
    let offs: Vec<(i32, i32)> = offsets20();
    let covered = |b: (i32, i32), w: (i32, i32)| -> bool {
        let d = b.0.min(b.1).min(n - 1 - b.0).min(n - 1 - b.1);
        d <= 1 || offs.contains(&(w.0 - b.0, w.1 - b.1))
    };
    let cells: Vec<(i32, i32)> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).collect();
    let mut all = 0u64;
    let mut pairs: Vec<((i32, i32), (i32, i32))> = Vec::new();
    for &b in &cells {
        for &w in &cells {
            if b == w {
                continue;
            }
            all += 1;
            if covered(b, w) {
                pairs.push((b, w));
            }
        }
    }
    // The 8 symmetries of the board, about its centre (7,7).
    let g = |r: u8, c: (i32, i32)| -> (i32, i32) {
        let q = pt(c.0 - 7, c.1 - 7).rot(r);
        (q.x as i32 + 7, q.y as i32 + 7)
    };
    let invariant = pairs.iter().all(|&(b, w)| (0..8u8).all(|r| covered(g(r, b), g(r, w))));
    let mut classes: HashSet<((i32, i32), (i32, i32))> = HashSet::new();
    let mut fix = [0u64; 8];
    for &(b, w) in &pairs {
        let best = (0..8u8).map(|r| (g(r, b), g(r, w))).min().unwrap();
        classes.insert(best);
        for r in 0..8u8 {
            if g(r, b) == b && g(r, w) == w {
                fix[r as usize] += 1;
            }
        }
    }
    let sum: u64 = fix.iter().sum();
    println!(
        "  fixed pairs: identity {}, rotations {} {} {}, reflections x->-x {}, diagonal {}, y->-y {}, antidiagonal {}",
        fix[0], fix[1], fix[2], fix[3], fix[4], fix[5], fix[6], fix[7]
    );
    ck.eq("board: ordered pairs of distinct points", all, 50_400);
    ck.eq("board: covered ordered pairs", pairs.len() as u64, 25_716);
    ck.check("board: the covered set is invariant under the 8 symmetries".to_string(), invariant);
    ck.check(
        "board: fixed pairs per symmetry 25716, 0, 0, 0, 78, 100, 78, 100 (section 7.2)".to_string(),
        fix == [25_716, 0, 0, 0, 78, 100, 78, 100],
    );
    ck.eq("board: classes by canonical forms", classes.len() as u64, 3_259);
    ck.check(format!("board: Burnside sum {} divisible by 8", sum), sum % 8 == 0);
    ck.eq("board: classes by Burnside's lemma", sum / 8, 3_259);
}

// ==================================================================== main

// Fingerprints of R7, R6 and R5 as computed for the 15x15 board by
// lb21_verify (its C8 and its self-test families R6, R5). Information only:
// equality means that the span condition never removed anything.
const LB21_FINGERPRINTS: [u64; 3] = [0xecdf5938b9b646a6, 0x22d3c1c85c4052da, 0xf908a37d5174b76e];

fn family_checks(ck: &mut Checks, name: &str, db: &Db, st: &Stats, reqs: u64, sups: u64, lb21: u64) {
    let s: u64 = st.sup_tr.iter().sum();
    let c: u64 = st.cl_tr.iter().sum();
    ck.eq(&format!("{}: requirements up to translation", name), c, reqs);
    ck.eq(&format!("{}: supports up to translation", name), s, sups);
    ck.eq(&format!("{}: smallest |A|", name), db.min as u64, 3);
    let fp = db.fingerprint();
    println!(
        "  information: fingerprint {:016x}; the 15x15 family of lb21_verify has {:016x}: {}",
        fp,
        lb21,
        if fp == lb21 { "identical" } else { "different" }
    );
}

fn main() {
    let t0 = Instant::now();
    let args: Vec<String> = std::env::args().collect();
    let mut threads = 0usize;
    let mut prune = true;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                threads = args.get(i).and_then(|v| v.parse().ok()).unwrap_or_else(|| fatal("bad value after --threads"));
            }
            "--no-prune" => prune = false,
            other => fatal(&format!("unknown argument {}", other)),
        }
        i += 1;
    }
    let threads = n_threads(threads);
    println!("plane19_verify: N_inf >= 19 on the infinite board; threads {}, pruning {}", threads, prune);
    let mut ck = Checks { items: Vec::new(), agree: Vec::new() };

    // Part 1: R7, R6, R5.
    let r7 = build_terminal();
    let st = r7.print_stats("R7 (after White's move 7)");
    family_checks(&mut ck, "R7", &r7, &st, 2_460, 1_588, LB21_FINGERPRINTS[0]);
    let r6 = step(&r7, 6, threads, "R6", prune);
    drop(r7);
    let st = r6.print_stats("R6 (after White's move 6)");
    family_checks(&mut ck, "R6", &r6, &st, 60_156, 28_666, LB21_FINGERPRINTS[1]);
    let r5 = step(&r6, 5, threads, "R5", prune);
    drop(r6);
    let st = r5.print_stats("R5 (after White's move 5)");
    family_checks(&mut ck, "R5", &r5, &st, 815_736, 107_149, LB21_FINGERPRINTS[2]);
    println!("families done ({:.1}s, peak memory {})", t0.elapsed().as_secs_f64(), peak_mem());

    // Part 2: records of levels 5, 4, 3, 2.
    let mut recs: Vec<Vec<Info>> = (0..=6).map(|_| Vec::new()).collect();
    let mut memo: Vec<MemoMap> = (0..=6).map(|_| MemoMap::default()).collect();
    let mut fam2: Option<InnerFam> = None;
    for want in &LEVELS {
        let j = want.j;
        let fam = if j == 5 { None } else { Some(inner_family(&recs[j + 1])) };
        let out = records_at(j, &r5, fam.as_ref(), &recs, &mut memo, &mut ck, want);
        if j == 5 {
            minimal_query_info(&r5, &out);
        }
        if j == 3 {
            let two = out.iter().filter(|i| i.pts.len() == 2).count() as u64;
            ck.eq(
                "level 3: records of 2 stones (there must be none: one would give a level-2 test with a 1-stone support, and 2s > 2 would fail)",
                two,
                0,
            );
        }
        if j == 2 {
            level2_records_check(&out, &mut ck);
            fam2 = fam;
        }
        recs[j] = out;
    }
    println!("localization done ({:.1}s, peak memory {})", t0.elapsed().as_secs_f64(), peak_mem());

    // Part 3: the opening.
    match &fam2 {
        Some(f) => opening(f, &recs, &mut memo, &mut ck),
        None => fatal("no level-2 tests"),
    }

    // Part 4: board counts.
    board_counts(&mut ck);

    let failed: Vec<&(String, bool)> = ck.items.iter().filter(|x| !x.1).collect();
    let differ: Vec<&(String, bool)> = ck.agree.iter().filter(|x| !x.1).collect();
    println!("elapsed {:.1}s, peak memory {}", t0.elapsed().as_secs_f64(), peak_mem());
    println!(
        "comparison with the record counts of the description (information, not part of the verdict): {} of {} agree",
        ck.agree.len() - differ.len(),
        ck.agree.len()
    );
    for (what, _) in &differ {
        println!("  differs: {}", what);
    }
    println!("{} checks, {} failed", ck.items.len(), failed.len());
    if failed.is_empty() {
        println!("PASS: every check holds. White can keep Black from five with b1..b9 on the infinite board, so N_inf >= 19.");
        std::process::exit(0);
    }
    for (what, _) in &failed {
        println!("  failed: {}", what);
    }
    println!("FAIL: {} of {} checks failed", failed.len(), ck.items.len());
    std::process::exit(1);
}
