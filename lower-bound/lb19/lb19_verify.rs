// Independent Computer-Assisted Proof Verifier for 15x15 Freestyle Gomoku: N >= 19
// Pure Rust standard library, single file.
// Compile: rustc -O lb19_verify.rs -o lb19_verify.exe
// Run:     .\lb19_verify.exe
// Control: .\lb19_verify.exe --white-passes-first

use std::collections::{HashMap, HashSet};
use std::env;
use std::process;
use std::time::Instant;

const SPAN_LIMIT: i16 = 14;
// Proven coordinate bound is within [-60, 60]; COORD_BOUND = 1000 provides wide headroom
// while guaranteeing zero aliasing and zero i16 arithmetic overflow.
const COORD_BOUND: i16 = 1000;

const INV_D4: [u8; 8] = [0, 3, 2, 1, 4, 5, 6, 7];

#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug, Default)]
struct Pt {
    x: i16,
    y: i16,
}

impl Pt {
    #[inline]
    fn new(x: i16, y: i16) -> Self {
        if x < -COORD_BOUND || x > COORD_BOUND || y < -COORD_BOUND || y > COORD_BOUND {
            eprintln!("FAIL: coordinate out of bounds: ({}, {})", x, y);
            process::exit(2);
        }
        Pt { x, y }
    }

    #[inline]
    fn origin() -> Self {
        Pt { x: 0, y: 0 }
    }

    #[inline]
    fn add(self, o: Pt) -> Self {
        let x = self.x.checked_add(o.x).unwrap_or_else(|| {
            eprintln!("FAIL: x coordinate overflow");
            process::exit(2);
        });
        let y = self.y.checked_add(o.y).unwrap_or_else(|| {
            eprintln!("FAIL: y coordinate overflow");
            process::exit(2);
        });
        Pt::new(x, y)
    }

    #[inline]
    fn sub(self, o: Pt) -> Self {
        let x = self.x.checked_sub(o.x).unwrap_or_else(|| {
            eprintln!("FAIL: x coordinate underflow");
            process::exit(2);
        });
        let y = self.y.checked_sub(o.y).unwrap_or_else(|| {
            eprintln!("FAIL: y coordinate underflow");
            process::exit(2);
        });
        Pt::new(x, y)
    }

    #[inline]
    fn neg(self) -> Self {
        Pt::new(-self.x, -self.y)
    }

    #[inline]
    fn rot(self, r: u8) -> Self {
        match r {
            0 => Pt::new(self.x, self.y),
            1 => Pt::new(-self.y, self.x),
            2 => Pt::new(-self.x, -self.y),
            3 => Pt::new(self.y, -self.x),
            4 => Pt::new(-self.x, self.y),
            5 => Pt::new(self.y, self.x),
            6 => Pt::new(self.x, -self.y),
            7 => Pt::new(-self.y, -self.x),
            _ => unreachable!("invalid D4 rotation index"),
        }
    }
}

/// Affine rigid transformation on Z^2: p -> p.rot(rot) + shift
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
struct Xf {
    rot: u8,
    shift: Pt,
}

impl Xf {
    #[inline]
    fn apply(self, p: Pt) -> Pt {
        p.rot(self.rot).add(self.shift)
    }

    #[inline]
    fn inv(self) -> Self {
        let r_inv = INV_D4[self.rot as usize];
        let s_inv = self.shift.neg().rot(r_inv);
        Xf {
            rot: r_inv,
            shift: s_inv,
        }
    }
}

/// Exact sorted point set of cardinality <= 6 (stack allocated, Copy, exact Eq/Ord/Hash).
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
struct SmallSet6 {
    len: u8,
    pts: [Pt; 6],
}

impl SmallSet6 {
    #[inline]
    fn new() -> Self {
        SmallSet6 {
            len: 0,
            pts: [Pt::origin(); 6],
        }
    }

    fn from_slice(src: &[Pt]) -> Self {
        assert!(src.len() <= 6, "SmallSet6 capacity exceeded");
        let mut arr = [Pt::origin(); 6];
        let mut n = 0usize;
        for &p in src {
            arr[n] = p;
            n += 1;
        }
        arr[..n].sort_unstable();
        let mut w = 0usize;
        for i in 0..n {
            if w == 0 || arr[i] != arr[w - 1] {
                arr[w] = arr[i];
                w += 1;
            }
        }
        for i in w..6 {
            arr[i] = Pt::origin();
        }
        SmallSet6 {
            len: w as u8,
            pts: arr,
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn as_slice(&self) -> &[Pt] {
        &self.pts[..self.len as usize]
    }

    #[inline]
    fn contains(&self, p: Pt) -> bool {
        let s = self.as_slice();
        for &q in s {
            if q == p {
                return true;
            }
            if q > p {
                return false;
            }
        }
        false
    }

    fn insert(&self, p: Pt, max_len: usize) -> Option<Self> {
        let n = self.len as usize;
        let mut pos = 0usize;
        while pos < n && self.pts[pos] < p {
            pos += 1;
        }
        if pos < n && self.pts[pos] == p {
            return Some(*self);
        }
        if n + 1 > max_len || n + 1 > 6 {
            return None;
        }
        let mut out = *self;
        for i in (pos..n).rev() {
            out.pts[i + 1] = out.pts[i];
        }
        out.pts[pos] = p;
        out.len = (n + 1) as u8;
        Some(out)
    }

    fn remove(&self, p: Pt) -> Self {
        let n = self.len as usize;
        let mut out = SmallSet6::new();
        let mut w = 0usize;
        for i in 0..n {
            if self.pts[i] != p {
                out.pts[w] = self.pts[i];
                w += 1;
            }
        }
        out.len = w as u8;
        out
    }

    fn union(&self, other: SmallSet6, max_len: usize) -> Option<Self> {
        let a = self.as_slice();
        let b = other.as_slice();
        let mut out = [Pt::origin(); 6];
        let mut i = 0usize;
        let mut j = 0usize;
        let mut w = 0usize;
        while i < a.len() && j < b.len() {
            let p = if a[i] < b[j] {
                let v = a[i];
                i += 1;
                v
            } else if b[j] < a[i] {
                let v = b[j];
                j += 1;
                v
            } else {
                let v = a[i];
                i += 1;
                j += 1;
                v
            };
            if w >= max_len || w >= 6 {
                return None;
            }
            out[w] = p;
            w += 1;
        }
        while i < a.len() {
            if w >= max_len || w >= 6 {
                return None;
            }
            out[w] = a[i];
            w += 1;
            i += 1;
        }
        while j < b.len() {
            if w >= max_len || w >= 6 {
                return None;
            }
            out[w] = b[j];
            w += 1;
            j += 1;
        }
        Some(SmallSet6 {
            len: w as u8,
            pts: out,
        })
    }

    fn bbox(&self) -> (i16, i16, i16, i16) {
        let s = self.as_slice();
        assert!(!s.is_empty());
        let mut min_x = s[0].x;
        let mut max_x = s[0].x;
        let mut min_y = s[0].y;
        let mut max_y = s[0].y;
        for &p in &s[1..] {
            if p.x < min_x {
                min_x = p.x;
            }
            if p.x > max_x {
                max_x = p.x;
            }
            if p.y < min_y {
                min_y = p.y;
            }
            if p.y > max_y {
                max_y = p.y;
            }
        }
        (min_x, max_x, min_y, max_y)
    }

    #[inline]
    fn span_ok(&self) -> bool {
        if self.len <= 1 {
            return true;
        }
        let (min_x, max_x, min_y, max_y) = self.bbox();
        (max_x - min_x) <= SPAN_LIMIT && (max_y - min_y) <= SPAN_LIMIT
    }

    #[inline]
    fn span_with_origin_ok(&self) -> bool {
        let s = self.as_slice();
        let mut min_x = 0i16;
        let mut max_x = 0i16;
        let mut min_y = 0i16;
        let mut max_y = 0i16;
        for &p in s {
            if p.x < min_x {
                min_x = p.x;
            }
            if p.x > max_x {
                max_x = p.x;
            }
            if p.y < min_y {
                min_y = p.y;
            }
            if p.y > max_y {
                max_y = p.y;
            }
        }
        (max_x - min_x) <= SPAN_LIMIT && (max_y - min_y) <= SPAN_LIMIT
    }

    fn shift_by(&self, delta: Pt) -> Self {
        let mut arr = [Pt::origin(); 6];
        let n = self.len as usize;
        for i in 0..n {
            arr[i] = self.pts[i].add(delta);
        }
        // Translation preserves lexicographical order!
        SmallSet6 {
            len: self.len,
            pts: arr,
        }
    }

    fn apply_rot_and_norm(&self, r: u8) -> (Self, Pt) {
        let n = self.len as usize;
        assert!(n > 0);
        let mut arr = [Pt::origin(); 6];
        let mut min_x = i16::MAX;
        let mut min_y = i16::MAX;
        for i in 0..n {
            let q = self.pts[i].rot(r);
            arr[i] = q;
            if q.x < min_x {
                min_x = q.x;
            }
            if q.y < min_y {
                min_y = q.y;
            }
        }
        let shift = Pt::new(-min_x, -min_y);
        for i in 0..n {
            arr[i] = arr[i].add(shift);
        }
        arr[..n].sort_unstable();
        (
            SmallSet6 {
                len: self.len,
                pts: arr,
            },
            shift,
        )
    }

    fn apply_rot(&self, r: u8) -> Self {
        let n = self.len as usize;
        let mut arr = [Pt::origin(); 6];
        for i in 0..n {
            arr[i] = self.pts[i].rot(r);
        }
        arr[..n].sort_unstable();
        SmallSet6 {
            len: self.len,
            pts: arr,
        }
    }
}

/// Returns (canon, one Xf such that xf(s) == canon).
fn canon_set_one(s: SmallSet6) -> (SmallSet6, Xf) {
    let (mut best, mut best_shift) = s.apply_rot_and_norm(0);
    let mut best_r = 0u8;
    for r in 1..8u8 {
        let (cand, shift) = s.apply_rot_and_norm(r);
        if cand < best {
            best = cand;
            best_r = r;
            best_shift = shift;
        }
    }
    (
        best,
        Xf {
            rot: best_r,
            shift: best_shift,
        },
    )
}

/// Returns (canon, ALL Xf such that xf(s) == canon). Count equals |Aut(canon)|.
fn canon_set_all(s: SmallSet6) -> (SmallSet6, Vec<Xf>) {
    let mut best: Option<SmallSet6> = None;
    let mut xfs: Vec<Xf> = Vec::with_capacity(8);
    for r in 0..8u8 {
        let (cand, shift) = s.apply_rot_and_norm(r);
        match best {
            None => {
                best = Some(cand);
                xfs.push(Xf { rot: r, shift });
            }
            Some(b) if cand < b => {
                best = Some(cand);
                xfs.clear();
                xfs.push(Xf { rot: r, shift });
            }
            Some(b) if cand == b => {
                xfs.push(Xf { rot: r, shift });
            }
            _ => {}
        }
    }
    let b = best.unwrap();
    assert!(8 % xfs.len() == 0);
    (b, xfs)
}

fn aut_size_set(canon: SmallSet6) -> usize {
    let mut cnt = 0usize;
    for r in 0..8u8 {
        let (cand, _) = canon.apply_rot_and_norm(r);
        if cand == canon {
            cnt += 1;
        }
    }
    assert!(cnt > 0 && 8 % cnt == 0);
    cnt
}

fn transform_vec(pts: &[Pt], xf: Xf) -> Vec<Pt> {
    let mut out: Vec<Pt> = pts.iter().map(|&p| xf.apply(p)).collect();
    out.sort_unstable();
    out
}

fn rot_vec(pts: &[Pt], r: u8) -> Vec<Pt> {
    let mut out: Vec<Pt> = pts.iter().map(|&p| p.rot(r)).collect();
    out.sort_unstable();
    out
}

/// Canonicalize a pair (a, h) under translations + D4 (translation determined by min bbox of a).
/// Returns (canon_a, canon_h, aut_size, one_xf_to_canon).
fn canon_pair(a: SmallSet6, h: &[Pt]) -> (SmallSet6, Vec<Pt>, usize, Xf) {
    let mut best_a = SmallSet6::new();
    let mut best_h: Vec<Pt> = Vec::new();
    let mut best_xf = Xf {
        rot: 0,
        shift: Pt::origin(),
    };
    let mut aut = 0usize;
    let mut init = false;

    for r in 0..8u8 {
        let (ca, shift) = a.apply_rot_and_norm(r);
        let xf = Xf { rot: r, shift };
        let ch = transform_vec(h, xf);
        if !init || ca < best_a || (ca == best_a && ch < best_h) {
            init = true;
            best_a = ca;
            best_h = ch;
            best_xf = xf;
            aut = 1;
        } else if ca == best_a && ch == best_h {
            aut += 1;
        }
    }
    assert!(aut > 0 && 8 % aut == 0);
    (best_a, best_h, aut, best_xf)
}

/// Canonicalize (b, h) under D4 fixing the origin (0, 0).
fn d4_canon_origin(b: SmallSet6, h: &[Pt]) -> (SmallSet6, Vec<Pt>) {
    let mut best_b = b.apply_rot(0);
    let mut best_h = rot_vec(h, 0);
    for r in 1..8u8 {
        let cb = b.apply_rot(r);
        if cb > best_b {
            continue;
        }
        let ch = rot_vec(h, r);
        if cb < best_b || (cb == best_b && ch < best_h) {
            best_b = cb;
            best_h = ch;
        }
    }
    (best_b, best_h)
}

// Sorted Vec<Pt> set utilities

#[inline]
fn contains_sorted(s: &[Pt], p: Pt) -> bool {
    s.binary_search(&p).is_ok()
}

fn insert_sorted(s: &[Pt], p: Pt) -> Vec<Pt> {
    match s.binary_search(&p) {
        Ok(_) => s.to_vec(),
        Err(pos) => {
            let mut out = Vec::with_capacity(s.len() + 1);
            out.extend_from_slice(&s[..pos]);
            out.push(p);
            out.extend_from_slice(&s[pos..]);
            out
        }
    }
}

fn remove_sorted(s: &[Pt], p: Pt) -> Vec<Pt> {
    match s.binary_search(&p) {
        Ok(pos) => {
            let mut out = Vec::with_capacity(s.len() - 1);
            out.extend_from_slice(&s[..pos]);
            out.extend_from_slice(&s[pos + 1..]);
            out
        }
        Err(_) => s.to_vec(),
    }
}

fn union_sorted(a: &[Pt], b: &[Pt]) -> Vec<Pt> {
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

fn intersect_sorted(a: &[Pt], b: &[Pt]) -> Vec<Pt> {
    let mut out = Vec::with_capacity(a.len().min(b.len()));
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            i += 1;
        } else if b[j] < a[i] {
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

fn diff_sorted_small(a: &[Pt], b: SmallSet6) -> Vec<Pt> {
    let bs = b.as_slice();
    let mut out = Vec::with_capacity(a.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < bs.len() {
        if a[i] < bs[j] {
            out.push(a[i]);
            i += 1;
        } else if bs[j] < a[i] {
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out
}

fn is_subset_sorted(sub: &[Pt], sup: &[Pt]) -> bool {
    if sub.len() > sup.len() {
        return false;
    }
    let (mut i, mut j) = (0, 0);
    while i < sub.len() && j < sup.len() {
        if sub[i] == sup[j] {
            i += 1;
            j += 1;
        } else if sup[j] < sub[i] {
            j += 1;
        } else {
            return false;
        }
    }
    i == sub.len()
}

fn is_disjoint_sorted(a: &[Pt], b: &[Pt]) -> bool {
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            i += 1;
        } else if b[j] < a[i] {
            j += 1;
        } else {
            return false;
        }
    }
    true
}

/// Clause family R_k, closed under translations + D4.
/// Keyed by canonical support canon_A; value stores ALL hit sets h under Aut(canon_A).
struct ClauseDb {
    by_support: HashMap<SmallSet6, Vec<Vec<Pt>>>,
    min_sz: usize,
    max_sz: usize,
}

impl ClauseDb {
    fn new() -> Self {
        ClauseDb {
            by_support: HashMap::new(),
            min_sz: usize::MAX,
            max_sz: 0,
        }
    }

    fn is_empty(&self) -> bool {
        self.by_support.is_empty()
    }

    /// Check if (a, h) is subsumed by any clause in self:
    /// exists (A', h') in R^{full} with A' <= a and (h' \ a) <= h.
    /// Equivalently: for every q in h', q in a || q in h.
    fn is_subsumed(&self, a: SmallSet6, h: &[Pt]) -> bool {
        if self.is_empty() {
            return false;
        }
        let pts = a.as_slice();
        let n = pts.len();
        let total_masks = 1usize << n;
        for mask in 1..total_masks {
            let sz = mask.count_ones() as usize;
            if sz < self.min_sz || sz > self.max_sz {
                continue;
            }
            let mut sub = SmallSet6::new();
            let mut w = 0usize;
            for i in 0..n {
                if (mask & (1 << i)) != 0 {
                    sub.pts[w] = pts[i];
                    w += 1;
                }
            }
            sub.len = w as u8;
            let (canon_s, xf_to_canon) = canon_set_one(sub);
            if let Some(hit_list) = self.by_support.get(&canon_s) {
                let xf_back = xf_to_canon.inv();
                for hp in hit_list {
                    let mut all_covered = true;
                    for &q in hp {
                        let qm = xf_back.apply(q);
                        if !a.contains(qm) && !contains_sorted(h, qm) {
                            all_covered = false;
                            break;
                        }
                    }
                    if all_covered {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Same check, but where the target hit set is `h ∪ {origin}` (avoids allocating a merged Vec).
    fn is_subsumed_with_origin(&self, a: SmallSet6, h: &[Pt]) -> bool {
        if self.is_empty() {
            return false;
        }
        let origin = Pt::origin();
        let pts = a.as_slice();
        let n = pts.len();
        let total_masks = 1usize << n;
        for mask in 1..total_masks {
            let sz = mask.count_ones() as usize;
            if sz < self.min_sz || sz > self.max_sz {
                continue;
            }
            let mut sub = SmallSet6::new();
            let mut w = 0usize;
            for i in 0..n {
                if (mask & (1 << i)) != 0 {
                    sub.pts[w] = pts[i];
                    w += 1;
                }
            }
            sub.len = w as u8;
            let (canon_s, xf_to_canon) = canon_set_one(sub);
            if let Some(hit_list) = self.by_support.get(&canon_s) {
                let xf_back = xf_to_canon.inv();
                for hp in hit_list {
                    let mut all_covered = true;
                    for &q in hp {
                        let qm = xf_back.apply(q);
                        if qm != origin && !a.contains(qm) && !contains_sorted(h, qm) {
                            all_covered = false;
                            break;
                        }
                    }
                    if all_covered {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Insert a clause (a, h) into self (closing under Aut(canon_a) and dropping same-support supersets).
    fn insert_dynamic(&mut self, a: SmallSet6, h: &[Pt]) {
        let (canon_a, all_xfs) = canon_set_all(a);
        let sz = canon_a.len();
        if sz < self.min_sz {
            self.min_sz = sz;
        }
        if sz > self.max_sz {
            self.max_sz = sz;
        }
        let entry = self.by_support.entry(canon_a).or_default();
        for xf in all_xfs {
            let ht = transform_vec(h, xf);
            // Skip if an existing hit set on canon_a is a subset of ht
            if entry.iter().any(|ex| is_subset_sorted(ex, &ht)) {
                continue;
            }
            // Remove any existing hit set that is a strict superset of ht
            entry.retain(|ex| !is_subset_sorted(&ht, ex));
            entry.push(ht);
        }
    }

    /// Build the unique canonically minimal subsumption-reduced ClauseDb from raw clauses.
    fn from_raw_clauses(raw: Vec<(SmallSet6, Vec<Pt>)>, max_support: usize) -> Self {
        let mut unique: HashSet<(SmallSet6, Vec<Pt>)> = HashSet::new();
        for (a, mut h) in raw {
            if a.is_empty() || a.len() > max_support || !a.span_ok() {
                continue;
            }
            h.sort_unstable();
            h.dedup();
            // Verify A and h are disjoint
            for &q in &h {
                assert!(!a.contains(q), "clause support and hit set not disjoint!");
            }
            let (ca, ch, _, _) = canon_pair(a, &h);
            unique.insert((ca, ch));
        }

        let mut list: Vec<(SmallSet6, Vec<Pt>)> = unique.into_iter().collect();
        // Sort by (|A|, |h|, A, h): guarantees single-pass exact subsumption minimization!
        list.sort_unstable_by(|(a1, h1), (a2, h2)| {
            a1.len()
                .cmp(&a2.len())
                .then_with(|| h1.len().cmp(&h2.len()))
                .then_with(|| a1.cmp(a2))
                .then_with(|| h1.cmp(h2))
        });

        let mut db = ClauseDb::new();
        for (a, h) in list {
            if !db.is_subsumed(a, &h) {
                db.insert_dynamic(a, &h);
            }
        }
        db
    }

    /// Print support & clause counts by support size, both (trans+D4) and (trans-only),
    /// and verify Orbit-Stabilizer consistency.
    fn print_stats(&self, name: &str, max_support: usize) {
        let mut sup_d4 = vec![0usize; max_support + 1];
        let mut sup_tr = vec![0usize; max_support + 1];
        let mut cls_tr_from_sup = vec![0usize; max_support + 1];
        let mut orbit_set: HashMap<(SmallSet6, Vec<Pt>), usize> = HashMap::new();

        for (&canon_a, hits) in &self.by_support {
            let sz = canon_a.len();
            let aut_a = aut_size_set(canon_a);
            let tr_a = 8 / aut_a;
            sup_d4[sz] += 1;
            sup_tr[sz] += tr_a;
            cls_tr_from_sup[sz] += tr_a * hits.len();
            for h in hits {
                let (ca, ch, aut_c, _) = canon_pair(canon_a, h);
                orbit_set.entry((ca, ch)).or_insert(8 / aut_c);
            }
        }

        let mut cls_d4 = vec![0usize; max_support + 1];
        let mut cls_tr = vec![0usize; max_support + 1];
        for ((ca, _), tr_c) in &orbit_set {
            let sz = ca.len();
            cls_d4[sz] += 1;
            cls_tr[sz] += *tr_c;
        }

        for sz in 0..=max_support {
            assert_eq!(
                cls_tr[sz], cls_tr_from_sup[sz],
                "Orbit-Stabilizer mismatch in {} at size {}",
                name, sz
            );
        }

        println!(
            "=== {} (full canonical subsumption reduction + span <= 14) ===",
            name
        );
        println!(
            "  {:>4} | {:>12} | {:>14} | {:>12} | {:>14}",
            "|A|", "Supp(T+D4)", "Supp(T-only)", "Clause(T+D4)", "Clause(T-only)"
        );
        let mut tot_sd4 = 0;
        let mut tot_str = 0;
        let mut tot_cd4 = 0;
        let mut tot_ctr = 0;
        for sz in 1..=max_support {
            if sup_d4[sz] > 0 || cls_d4[sz] > 0 {
                println!(
                    "  {:>4} | {:>12} | {:>14} | {:>12} | {:>14}",
                    sz, sup_d4[sz], sup_tr[sz], cls_d4[sz], cls_tr[sz]
                );
                tot_sd4 += sup_d4[sz];
                tot_str += sup_tr[sz];
                tot_cd4 += cls_d4[sz];
                tot_ctr += cls_tr[sz];
            }
        }
        println!(
            "  {:>4} | {:>12} | {:>14} | {:>12} | {:>14}",
            "ALL", tot_sd4, tot_str, tot_cd4, tot_ctr
        );
    }

    /// Return all activated, unsatisfied hit sets (h \ X) for state (x, w).
    fn activated_unsat(&self, x: SmallSet6, w: &[Pt]) -> Vec<Vec<Pt>> {
        let mut unsat: Vec<Vec<Pt>> = Vec::new();
        if self.is_empty() {
            return unsat;
        }
        let pts = x.as_slice();
        let n = pts.len();
        let total_masks = 1usize << n;
        for mask in 1..total_masks {
            let sz = mask.count_ones() as usize;
            if sz < self.min_sz || sz > self.max_sz {
                continue;
            }
            let mut sub = SmallSet6::new();
            let mut k = 0usize;
            for i in 0..n {
                if (mask & (1 << i)) != 0 {
                    sub.pts[k] = pts[i];
                    k += 1;
                }
            }
            sub.len = k as u8;
            let (canon_s, xf_to_canon) = canon_set_one(sub);
            if let Some(hit_list) = self.by_support.get(&canon_s) {
                let xf_back = xf_to_canon.inv();
                for hp in hit_list {
                    let mut hit_by_w = false;
                    let mut avail = Vec::with_capacity(hp.len());
                    for &q in hp {
                        let qm = xf_back.apply(q);
                        if contains_sorted(w, qm) {
                            hit_by_w = true;
                            break;
                        }
                        if !x.contains(qm) {
                            avail.push(qm);
                        }
                    }
                    if !hit_by_w {
                        avail.sort_unstable();
                        unsat.push(avail);
                    }
                }
            }
        }
        unsat
    }
}

/// Generate R_7 purely from 5-cell windows.
fn build_r7() -> ClauseDb {
    let dirs = [(1i16, 0i16), (0, 1), (1, 1), (1, -1)];
    let mut windows_at_0: Vec<[Pt; 5]> = Vec::with_capacity(20);
    for &(dx, dy) in &dirs {
        for offset in -4..=0i16 {
            let mut w = [Pt::origin(); 5];
            for t in 0..5i16 {
                w[t as usize] = Pt::new(dx * (offset + t), dy * (offset + t));
            }
            windows_at_0.push(w);
        }
    }

    let mut raw: Vec<(SmallSet6, Vec<Pt>)> = Vec::new();

    // Family 1: For each window L and a in L, (L \ {a}, {a}).
    for &(dx, dy) in &dirs {
        let mut l = [Pt::origin(); 5];
        for t in 0..5i16 {
            l[t as usize] = Pt::new(dx * t, dy * t);
        }
        for i in 0..5 {
            let a = l[i];
            let mut sup = Vec::with_capacity(4);
            for j in 0..5 {
                if j != i {
                    sup.push(l[j]);
                }
            }
            raw.push((SmallSet6::from_slice(&sup), vec![a]));
        }
    }

    // Family 2: Windows L, M and pairwise distinct a, b, c with {a,b} <= L, {a,c} <= M.
    // By translation invariance, fix a = (0, 0).
    let a = Pt::origin();
    for i in 0..windows_at_0.len() {
        let l = &windows_at_0[i];
        for j in (i + 1)..windows_at_0.len() {
            let m = &windows_at_0[j];
            for &b in l {
                if b == a {
                    continue;
                }
                for &c in m {
                    if c == a || c == b {
                        continue;
                    }
                    let mut sup_pts: Vec<Pt> = Vec::with_capacity(6);
                    for &p in l {
                        if p != a && p != b {
                            sup_pts.push(p);
                        }
                    }
                    for &p in m {
                        if p != a && p != c {
                            sup_pts.push(p);
                        }
                    }
                    let sup = SmallSet6::from_slice(&sup_pts);
                    if !sup.contains(a) && !sup.contains(b) && !sup.contains(c) {
                        let mut h = vec![a, b, c];
                        h.sort_unstable();
                        raw.push((sup, h));
                    }
                }
            }
        }
    }

    ClauseDb::from_raw_clauses(raw, 6)
}

// ============================================================================
// Section 5: Backward Induction R_k -> R_m (m = k - 1)
// ============================================================================

struct R0Clause {
    b: SmallSet6,
    h: Vec<Pt>,
    orbit_id: u32,
}

struct R0Index {
    clauses: Vec<R0Clause>,
    orbit_reps: Vec<usize>,
    m: usize,
    all_by_bsz: Vec<Vec<u32>>,
    by_sub: Vec<HashMap<SmallSet6, Vec<u32>>>,
    by_hit: Vec<HashMap<Pt, Vec<u32>>>,
    hit_freq: HashMap<Pt, usize>,
}

impl R0Index {
    fn build(rk: &ClauseDb, m: usize) -> Self {
        let mut unique_r0: HashSet<(SmallSet6, Vec<Pt>)> = HashSet::new();
        for (&canon_a, hits) in &rk.by_support {
            if canon_a.len() > m + 1 {
                continue;
            }
            for r in 0..8u8 {
                let ra = canon_a.apply_rot(r);
                for h in hits {
                    let rh = rot_vec(h, r);
                    for &p in ra.as_slice() {
                        let neg_p = p.neg();
                        let b = ra.remove(p).shift_by(neg_p);
                        let hs: Vec<Pt> = rh.iter().map(|&q| q.add(neg_p)).collect();
                        // Translation preserves sorted order!
                        unique_r0.insert((b, hs));
                    }
                }
            }
        }

        // Compute D4 orbits fixing the origin
        let mut orbit_keys: HashSet<(SmallSet6, Vec<Pt>)> = HashSet::new();
        let mut r0_with_key: Vec<(SmallSet6, Vec<Pt>, (SmallSet6, Vec<Pt>))> =
            Vec::with_capacity(unique_r0.len());
        for (b, h) in unique_r0 {
            let key = d4_canon_origin(b, &h);
            orbit_keys.insert(key.clone());
            r0_with_key.push((b, h, key));
        }

        let mut sorted_orbits: Vec<(SmallSet6, Vec<Pt>)> = orbit_keys.into_iter().collect();
        sorted_orbits.sort_unstable_by(|(b1, h1), (b2, h2)| {
            h1.len()
                .cmp(&h2.len())
                .then_with(|| b1.len().cmp(&b2.len()))
                .then_with(|| b1.cmp(b2))
                .then_with(|| h1.cmp(h2))
        });

        let mut key_to_oid: HashMap<(SmallSet6, Vec<Pt>), u32> =
            HashMap::with_capacity(sorted_orbits.len());
        for (idx, key) in sorted_orbits.iter().enumerate() {
            key_to_oid.insert(key.clone(), idx as u32);
        }

        let mut clauses: Vec<R0Clause> = r0_with_key
            .into_iter()
            .map(|(b, h, key)| {
                let orbit_id = key_to_oid[&key];
                R0Clause { b, h, orbit_id }
            })
            .collect();

        clauses.sort_unstable_by(|c1, c2| {
            c1.orbit_id
                .cmp(&c2.orbit_id)
                .then_with(|| c1.b.cmp(&c2.b))
                .then_with(|| c1.h.cmp(&c2.h))
        });

        let mut orbit_reps = vec![usize::MAX; sorted_orbits.len()];
        for (cid, c) in clauses.iter().enumerate() {
            let oid = c.orbit_id as usize;
            if orbit_reps[oid] == usize::MAX
                && c.b == sorted_orbits[oid].0
                && c.h == sorted_orbits[oid].1
            {
                orbit_reps[oid] = cid;
            }
        }
        for &rep in &orbit_reps {
            assert!(rep != usize::MAX, "missing orbit representative");
        }

        let mut all_by_bsz: Vec<Vec<u32>> = vec![Vec::new(); m + 1];
        let mut by_sub: Vec<HashMap<SmallSet6, Vec<u32>>> =
            (0..=m).map(|_| HashMap::new()).collect();
        let mut by_hit: Vec<HashMap<Pt, Vec<u32>>> = (0..=m).map(|_| HashMap::new()).collect();
        let mut hit_freq: HashMap<Pt, usize> = HashMap::new();

        for (cid, c) in clauses.iter().enumerate() {
            let cid_u32 = cid as u32;
            let bsz = c.b.len();
            assert!(bsz <= m);
            all_by_bsz[bsz].push(cid_u32);
            let pts = c.b.as_slice();
            let masks = 1usize << bsz;
            for mask in 1..masks {
                let mut sub = SmallSet6::new();
                let mut w = 0usize;
                for i in 0..bsz {
                    if (mask & (1 << i)) != 0 {
                        sub.pts[w] = pts[i];
                        w += 1;
                    }
                }
                sub.len = w as u8;
                by_sub[bsz].entry(sub).or_default().push(cid_u32);
            }
            for &q in &c.h {
                by_hit[bsz].entry(q).or_default().push(cid_u32);
                *hit_freq.entry(q).or_insert(0) += 1;
            }
        }

        R0Index {
            clauses,
            orbit_reps,
            m,
            all_by_bsz,
            by_sub,
            by_hit,
            hit_freq,
        }
    }

    /// Collect all clauses c with b <= u, k <= h, orbit_id >= min_oid.
    fn clauses_subset_of(&self, u: SmallSet6, k: &[Pt], min_oid: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let pts = u.as_slice();
        let n = pts.len();
        let masks = 1usize << n;
        for mask in 1..masks {
            let bsz = mask.count_ones() as usize;
            if bsz > self.m {
                continue;
            }
            let mut sub = SmallSet6::new();
            let mut w = 0usize;
            for i in 0..n {
                if (mask & (1 << i)) != 0 {
                    sub.pts[w] = pts[i];
                    w += 1;
                }
            }
            sub.len = w as u8;
            if let Some(list) = self.by_sub[bsz].get(&sub) {
                let start = list.partition_point(|&cid| self.clauses[cid as usize].orbit_id < min_oid);
                for &cid in &list[start..] {
                    if k.is_empty() || is_subset_sorted(k, &self.clauses[cid as usize].h) {
                        out.push(cid);
                    }
                }
            }
        }
        // Also check bsz == 0 (impossible for R_7/R_6, handled for completeness)
        if !self.all_by_bsz[0].is_empty() {
            let list = &self.all_by_bsz[0];
            let start = list.partition_point(|&cid| self.clauses[cid as usize].orbit_id < min_oid);
            for &cid in &list[start..] {
                if k.is_empty() || is_subset_sorted(k, &self.clauses[cid as usize].h) {
                    out.push(cid);
                }
            }
        }
        out
    }

    /// Collect candidate clause IDs for Branch 2:
    /// orbit_id >= min_oid, p not in h, k <= h, |u U b| <= m, span(u U b U {0}) <= 14.
    fn query_branch2(&self, u: SmallSet6, k: &[Pt], p: Pt, min_oid: u32) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let u_len = u.len();
        let u_pts = u.as_slice();

        for bsz in 0..=self.m {
            if self.all_by_bsz[bsz].is_empty() {
                continue;
            }
            let req_overlap = (u_len + bsz).saturating_sub(self.m);
            if req_overlap > u_len || req_overlap > bsz {
                continue;
            }

            // If k is non-empty, check smallest by_hit[bsz][kq] list!
            let mut best_hit_list: Option<&[u32]> = None;
            if !k.is_empty() {
                let mut empty_hit = false;
                for &kq in k {
                    match self.by_hit[bsz].get(&kq) {
                        None => {
                            empty_hit = true;
                            break;
                        }
                        Some(v) => {
                            let start = v.partition_point(|&cid| {
                                self.clauses[cid as usize].orbit_id < min_oid
                            });
                            let sl = &v[start..];
                            if sl.is_empty() {
                                empty_hit = true;
                                break;
                            }
                            if best_hit_list.map_or(true, |cur| sl.len() < cur.len()) {
                                best_hit_list = Some(sl);
                            }
                        }
                    }
                }
                if empty_hit {
                    continue;
                }
            }

            // Estimate subset-index cost
            if let Some(hl) = best_hit_list {
                if req_overlap == 0 || hl.len() <= 64 {
                    for &cid in hl {
                        let c = &self.clauses[cid as usize];
                        if contains_sorted(&c.h, p) {
                            continue;
                        }
                        if k.len() > 1 && !is_subset_sorted(k, &c.h) {
                            continue;
                        }
                        if let Some(u2) = u.union(c.b, self.m) {
                            if u2.span_with_origin_ok() {
                                out.push(cid);
                            }
                        }
                    }
                    continue;
                }
            }

            if req_overlap == 0 {
                let list = &self.all_by_bsz[bsz];
                let start =
                    list.partition_point(|&cid| self.clauses[cid as usize].orbit_id < min_oid);
                for &cid in &list[start..] {
                    let c = &self.clauses[cid as usize];
                    if contains_sorted(&c.h, p) {
                        continue;
                    }
                    if !k.is_empty() && !is_subset_sorted(k, &c.h) {
                        continue;
                    }
                    if let Some(u2) = u.union(c.b, self.m) {
                        if u2.span_with_origin_ok() {
                            out.push(cid);
                        }
                    }
                }
            } else {
                // Enumerate all subsets of u of size req_overlap
                let mut local: Vec<u32> = Vec::new();
                let masks = 1usize << u_len;
                for mask in 1..masks {
                    if mask.count_ones() as usize != req_overlap {
                        continue;
                    }
                    let mut sub = SmallSet6::new();
                    let mut w = 0usize;
                    for i in 0..u_len {
                        if (mask & (1 << i)) != 0 {
                            sub.pts[w] = u_pts[i];
                            w += 1;
                        }
                    }
                    sub.len = w as u8;
                    if let Some(list) = self.by_sub[bsz].get(&sub) {
                        let start = list.partition_point(|&cid| {
                            self.clauses[cid as usize].orbit_id < min_oid
                        });
                        for &cid in &list[start..] {
                            local.push(cid);
                        }
                    }
                }
                if local.len() > 1 {
                    local.sort_unstable();
                    local.dedup();
                }
                for cid in local {
                    let c = &self.clauses[cid as usize];
                    if contains_sorted(&c.h, p) {
                        continue;
                    }
                    if !k.is_empty() && !is_subset_sorted(k, &c.h) {
                        continue;
                    }
                    if let Some(u2) = u.union(c.b, self.m) {
                        if u2.span_with_origin_ok() {
                            out.push(cid);
                        }
                    }
                }
            }
        }
        out
    }
}

struct StepBackCtx<'a> {
    idx: &'a R0Index,
    known_rm: ClauseDb,
    emitted: Vec<(SmallSet6, Vec<Pt>)>,
    nodes: u64,
    leaves: u64,
}

impl<'a> StepBackCtx<'a> {
    fn emit_leaf(&mut self, u: SmallSet6, v: &[Pt]) {
        self.leaves += 1;
        if self.known_rm.is_subsumed_with_origin(u, v) {
            return;
        }
        let h = insert_sorted(v, Pt::origin());
        self.known_rm.insert_dynamic(u, &h);
        self.emitted.push((u, h));
    }

    fn branch_fixed_u(&mut self, u: SmallSet6, i: &[Pt], v: &[Pt], cands: &[u32]) {
        self.nodes += 1;
        if self.known_rm.is_subsumed_with_origin(u, v) {
            return;
        }
        if i.is_empty() {
            self.emit_leaf(u, v);
            return;
        }
        // Pick p in i with minimum number of eliminating clauses in cands (MRV)
        let mut best_p = i[0];
        let mut best_cnt = usize::MAX;
        for &q in i {
            let mut cnt = 0usize;
            for &cid in cands {
                if !contains_sorted(&self.idx.clauses[cid as usize].h, q) {
                    cnt += 1;
                }
            }
            if cnt == 0 {
                // No clause can eliminate q and |u| == m so Branch 1 is forbidden -> prune!
                return;
            }
            if cnt < best_cnt {
                best_cnt = cnt;
                best_p = q;
            }
        }

        for &cid in cands {
            let ch = &self.idx.clauses[cid as usize].h;
            if contains_sorted(ch, best_p) {
                continue;
            }
            let i_next = intersect_sorted(i, ch); // i is already disjoint from u
            let v_next = diff_sorted_small(&union_sorted(v, ch), u);
            self.branch_fixed_u(u, &i_next, &v_next, cands);
        }
    }

    fn branch(&mut self, u: SmallSet6, i: &[Pt], v: &[Pt], k: &[Pt], min_oid: u32) {
        self.nodes += 1;
        if self.known_rm.is_subsumed_with_origin(u, v) {
            return;
        }
        if i.is_empty() {
            self.emit_leaf(u, v);
            return;
        }
        if u.len() == self.idx.m {
            let cands = self.idx.clauses_subset_of(u, k, min_oid);
            if !cands.is_empty() {
                self.branch_fixed_u(u, i, v, &cands);
            }
            return;
        }

        // Choose p in i with highest hit_freq (minimizes Branch 2 candidates)
        let mut best_p = i[0];
        let mut best_freq = 0usize;
        for &q in i {
            let f = self.idx.hit_freq.get(&q).copied().unwrap_or(0);
            if f >= best_freq {
                best_freq = f;
                best_p = q;
            }
        }

        // Branch 1: best_p is in h_c for all c in U (hence best_p in X)
        if let Some(u1) = u.insert(best_p, self.idx.m) {
            if u1.span_with_origin_ok() {
                let i1 = remove_sorted(i, best_p);
                let v1 = remove_sorted(v, best_p);
                let k1 = insert_sorted(k, best_p);
                self.branch(u1, &i1, &v1, &k1, min_oid);
            }
        }

        // Branch 2: some c in U has best_p not in h_c
        let cands = self.idx.query_branch2(u, k, best_p, min_oid);
        for cid in cands {
            let c = &self.idx.clauses[cid as usize];
            let u2 = u.union(c.b, self.idx.m).unwrap();
            let i2 = diff_sorted_small(&intersect_sorted(i, &c.h), u2);
            let v2 = diff_sorted_small(&union_sorted(v, &c.h), u2);
            self.branch(u2, &i2, &v2, k, min_oid);
        }
    }
}

fn step_back(rk: &ClauseDb, m: usize, label: &str) -> ClauseDb {
    let t0 = Instant::now();
    // 1. Inherited clauses from R_k with |A| <= m
    let mut inherited: Vec<(SmallSet6, Vec<Pt>)> = Vec::new();
    for (&canon_a, hits) in &rk.by_support {
        if canon_a.len() <= m {
            for h in hits {
                inherited.push((canon_a, h.clone()));
            }
        }
    }
    let base_rm = ClauseDb::from_raw_clauses(inherited.clone(), m);

    // 2. Build R_0 index
    let idx = R0Index::build(rk, m);
    println!(
        "[{}] R0 size = {} ({} D4-orbits), inherited supports = {}",
        label,
        idx.clauses.len(),
        idx.orbit_reps.len(),
        base_rm.by_support.len()
    );

    // 3. Branch from every D4-orbit representative
    let mut ctx = StepBackCtx {
        idx: &idx,
        known_rm: base_rm,
        emitted: inherited,
        nodes: 0,
        leaves: 0,
    };

    for &rep_cid in &idx.orbit_reps {
        let c = &idx.clauses[rep_cid];
        if c.b.span_with_origin_ok() {
            ctx.branch(c.b, &c.h, &c.h, &[], c.orbit_id);
        }
    }

    println!(
        "[{}] branch finished in {:.2}s: nodes = {}, leaves = {}, raw_emitted = {}",
        label,
        t0.elapsed().as_secs_f64(),
        ctx.nodes,
        ctx.leaves,
        ctx.emitted.len()
    );

    // 4. Final exact canonical subsumption minimization
    let rm = ClauseDb::from_raw_clauses(ctx.emitted, m);
    println!(
        "[{}] reduction finished in {:.2}s total",
        label,
        t0.elapsed().as_secs_f64()
    );
    rm
}

// ============================================================================
// Section 6: S_5 Evaluation, F_5 Generation, and Opening Solver S_4..S_1
// ============================================================================

#[derive(Clone, Debug)]
enum SolveRes {
    Pass(Option<Pt>),
    Fail(Vec<Pt>), // valid failure witness C disjoint from X U W
}

/// Evaluate S_5(X, W) exactly; if Fail, compute a small valid failure witness C.
fn eval_s5(r5: &ClauseDb, x: SmallSet6, w: &[Pt]) -> SolveRes {
    let mut unsat = r5.activated_unsat(x, w);
    if unsat.is_empty() {
        return SolveRes::Pass(None);
    }

    // Check common intersection of all unsat hit sets (h \ X)
    let mut common = unsat[0].clone();
    for e in &unsat[1..] {
        common = intersect_sorted(&common, e);
        if common.is_empty() {
            break;
        }
    }
    if !common.is_empty() {
        return SolveRes::Pass(Some(common[0]));
    }

    // Fail! Construct a small minimal subfamily B with empty intersection.
    unsat.sort_unstable_by_key(|e| e.len());
    if unsat[0].is_empty() {
        // Unsavable even with arbitrary extra White stones!
        return SolveRes::Fail(Vec::new());
    }

    let mut chosen: Vec<usize> = vec![0];
    let mut cur = unsat[0].clone();
    while !cur.is_empty() {
        let mut best_i = 0usize;
        let mut best_rem = usize::MAX;
        let mut best_len = usize::MAX;
        for (idx, e) in unsat.iter().enumerate() {
            let rem = intersect_sorted(&cur, e).len();
            if rem < best_rem || (rem == best_rem && e.len() < best_len) {
                best_rem = rem;
                best_len = e.len();
                best_i = idx;
            }
        }
        assert!(best_rem < cur.len(), "empty intersection must shrink");
        cur = intersect_sorted(&cur, &unsat[best_i]);
        chosen.push(best_i);
    }

    // Backward prune redundant clauses from chosen
    let mut k = 0usize;
    while k < chosen.len() && chosen.len() > 1 {
        let mut inter: Option<Vec<Pt>> = None;
        for (pos, &idx) in chosen.iter().enumerate() {
            if pos == k {
                continue;
            }
            inter = Some(match inter {
                None => unsat[idx].clone(),
                Some(prev) => intersect_sorted(&prev, &unsat[idx]),
            });
        }
        if inter.unwrap().is_empty() {
            chosen.remove(k);
        } else {
            k += 1;
        }
    }

    let mut wit: Vec<Pt> = Vec::new();
    for idx in chosen {
        wit = union_sorted(&wit, &unsat[idx]);
    }
    SolveRes::Fail(wit)
}

fn expand_core_to_5(u: SmallSet6, out: &mut HashSet<SmallSet6>) {
    if u.len() == 5 {
        let (cu, _) = canon_set_one(u);
        out.insert(cu);
        return;
    }
    let (min_x, max_x, min_y, max_y) = u.bbox();
    for x in (max_x - SPAN_LIMIT)..=(min_x + SPAN_LIMIT) {
        for y in (max_y - SPAN_LIMIT)..=(min_y + SPAN_LIMIT) {
            let p = Pt::new(x, y);
            if !u.contains(p) {
                let u_next = u.insert(p, 5).unwrap();
                assert!(u_next.span_ok());
                expand_core_to_5(u_next, out);
            }
        }
    }
}

/// Complete generation of all failing 5-Black positions F_5 (with W = empty, span <= 14).
/// Assumes R_5 has min support size >= 3 (asserted at runtime).
/// Any failing 5-stone X must fall into one of three exhaustive cases:
///   Case 1: X equals a size-5 support of R_5.
///   Case 2: X contains a size-4 support of R_5 (+ 1 arbitrary stone keeping span <= 14).
///   Case 3: X activates only size-3 clauses of R_5:
///     (3a) Single size-3 support A_1 whose common hit intersection I satisfies |I| <= 2 and A_1 U I <= X;
///     (3b) Two distinct size-3 supports A_1 != A_2 (must overlap in >= 1 point since 3+3-5 = 1).
fn build_f5(r5: &ClauseDb) -> (HashMap<SmallSet6, Vec<Pt>>, usize, usize) {
    let t0 = Instant::now();
    assert!(
        r5.min_sz >= 3,
        "Expected min support size in R_5 >= 3, got {}",
        r5.min_sz
    );

    let mut cand5: HashSet<SmallSet6> = HashSet::new();

    // Case 1 & Case 2 & collect size-3 canonical supports
    let mut sz3_canon: Vec<SmallSet6> = Vec::new();
    for (&canon_a, hits) in &r5.by_support {
        match canon_a.len() {
            5 => {
                cand5.insert(canon_a);
            }
            4 => {
                expand_core_to_5(canon_a, &mut cand5);
            }
            3 => {
                sz3_canon.push(canon_a);
                // Case 3a: single size-3 support with common hit intersection I of size <= 2
                if !hits.is_empty() {
                    let mut inter = hits[0].clone();
                    for h in &hits[1..] {
                        inter = intersect_sorted(&inter, h);
                    }
                    if inter.len() <= 2 {
                        let mut u = canon_a;
                        for &p in &inter {
                            u = u.insert(p, 5).unwrap();
                        }
                        if u.span_ok() {
                            expand_core_to_5(u, &mut cand5);
                        }
                    }
                }
            }
            other => panic!("Unexpected support size {} in R_5", other),
        }
    }

    // Case 3b: two distinct overlapping size-3 supports
    let mut all_sz3_rot: HashSet<SmallSet6> = HashSet::new();
    for &a in &sz3_canon {
        for r in 0..8u8 {
            let (ra, _) = a.apply_rot_and_norm(r);
            all_sz3_rot.insert(ra);
        }
    }
    let all_sz3_rot: Vec<SmallSet6> = all_sz3_rot.into_iter().collect();
    for &a1 in &sz3_canon {
        for &a2 in &all_sz3_rot {
            for &p1 in a1.as_slice() {
                for &p2 in a2.as_slice() {
                    let a2_sh = a2.shift_by(p1.sub(p2));
                    if a2_sh == a1 {
                        continue;
                    }
                    if let Some(u) = a1.union(a2_sh, 5) {
                        if u.span_ok() {
                            expand_core_to_5(u, &mut cand5);
                        }
                    }
                }
            }
        }
    }

    let checked_d4 = cand5.len();
    let checked_tr: usize = cand5.iter().map(|&c| 8 / aut_size_set(c)).sum();
    println!(
        "[F5] Generated {} candidate 5-stone classes (T+D4) / {} (T-only) in {:.2}s",
        checked_d4,
        checked_tr,
        t0.elapsed().as_secs_f64()
    );

    let mut f5: HashMap<SmallSet6, Vec<Pt>> = HashMap::new();
    for c in cand5 {
        if let SolveRes::Fail(wit) = eval_s5(r5, c, &[]) {
            f5.insert(c, wit);
        }
    }
    let fail_tr: usize = f5.keys().map(|&c| 8 / aut_size_set(c)).sum();
    println!(
        "[F5] Evaluated all candidates in {:.2}s total | FAIL(W=empty): {} (T+D4) / {} (T-only)",
        t0.elapsed().as_secs_f64(),
        f5.len(),
        fail_tr
    );
    (f5, checked_d4, checked_tr)
}

/// Complete threat table for level j: maps canon_parent (|X| = j) to ALL x not in X with X U {x} in F_{j+1}.
fn build_threats(f_next: &HashMap<SmallSet6, Vec<Pt>>) -> HashMap<SmallSet6, Vec<Pt>> {
    let mut threats: HashMap<SmallSet6, Vec<Pt>> = HashMap::new();
    for &canon_child in f_next.keys() {
        for &p in canon_child.as_slice() {
            let parent = canon_child.remove(p);
            let (canon_parent, all_xfs) = canon_set_all(parent);
            let entry = threats.entry(canon_parent).or_default();
            for xf in all_xfs {
                entry.push(xf.apply(p));
            }
        }
    }
    for v in threats.values_mut() {
        v.sort_unstable();
        v.dedup();
    }
    threats
}

struct Solver<'a> {
    r5: &'a ClauseDb,
    // f_sets[j] stores failing canon positions X (|X| = j) -> failure witness for (X, empty).
    // Populated bottom-up: 5, 4, 3, 2, 1.
    f_sets: Vec<HashMap<SmallSet6, Vec<Pt>>>,
    f_ready: [bool; 6],
    // threats[j] stores canon X (|X| = j) -> ALL legal Black x such that X U {x} in F_{j+1}.
    threats: Vec<HashMap<SmallSet6, Vec<Pt>>>,
    // Exact memoization tables for j = 1..=4, keyed by canonical (X, W) pair.
    memo: Vec<HashMap<(SmallSet6, Vec<Pt>), SolveRes>>,
    white_passes_first: bool,
}

impl<'a> Solver<'a> {
    fn new(r5: &'a ClauseDb, f5: HashMap<SmallSet6, Vec<Pt>>, white_passes_first: bool) -> Self {
        let mut f_sets: Vec<HashMap<SmallSet6, Vec<Pt>>> = (0..6).map(|_| HashMap::new()).collect();
        f_sets[5] = f5;
        let mut f_ready = [false; 6];
        f_ready[5] = true;
        Solver {
            r5,
            f_sets,
            f_ready,
            threats: (0..6).map(|_| HashMap::new()).collect(),
            memo: (0..6).map(|_| HashMap::new()).collect(),
            white_passes_first,
        }
    }

    /// Fast O(1) check if (x, w) is already immediately refuted by a stored F_j witness disjoint from w.
    fn instant_fail_check(&self, j: usize, x: SmallSet6, w: &[Pt]) -> Option<Vec<Pt>> {
        if !self.f_ready[j] {
            return None;
        }
        let (canon_x, all_xfs) = canon_set_all(x);
        let wit0 = self.f_sets[j].get(&canon_x)?;
        for xf in all_xfs {
            let w_mapped = transform_vec(w, xf);
            if is_disjoint_sorted(&w_mapped, wit0) {
                let wit = transform_vec(wit0, xf.inv());
                return Some(wit);
            }
        }
        None
    }

    fn find_refuting_threat(
        &mut self,
        j: usize,
        x: SmallSet6,
        w_cur: &[Pt],
        legal_threats: &[Pt],
    ) -> Option<(Pt, Vec<Pt>)> {
        // Pass 1: O(1) instant refutations using precomputed F_{j+1} witnesses
        for &bx in legal_threats {
            if contains_sorted(w_cur, bx) {
                continue;
            }
            let x_next = x.insert(bx, 5).unwrap();
            if let Some(wit) = self.instant_fail_check(j + 1, x_next, w_cur) {
                return Some((bx, wit));
            }
        }
        // Pass 2: Full exact solve on remaining threats
        for &bx in legal_threats {
            if contains_sorted(w_cur, bx) {
                continue;
            }
            let x_next = x.insert(bx, 5).unwrap();
            if let SolveRes::Fail(wit) = self.solve_s(j + 1, x_next, w_cur) {
                return Some((bx, wit));
            }
        }
        None
    }

    fn solve_s(&mut self, j: usize, x: SmallSet6, w: &[Pt]) -> SolveRes {
        if j == 5 {
            return eval_s5(self.r5, x, w);
        }

        // Fast check 1: Monotonicity & F_j witness shortcut (when F_j is already computed)
        if self.f_ready[j] {
            let (canon_x, all_xfs) = canon_set_all(x);
            match self.f_sets[j].get(&canon_x) {
                None => {
                    // S_j(x, empty) == TRUE => S_j(x, w) == TRUE by monotonicity
                    return SolveRes::Pass(None);
                }
                Some(wit0) => {
                    for xf in all_xfs {
                        let w_mapped = transform_vec(w, xf);
                        if is_disjoint_sorted(&w_mapped, wit0) {
                            let wit = transform_vec(wit0, xf.inv());
                            return SolveRes::Fail(wit);
                        }
                    }
                }
            }
        }

        // Fast check 2: Exact transposition table lookup
        let memo_key = if !w.is_empty() {
            let (cx, cw, _, xf_to_c) = canon_pair(x, w);
            if let Some(cached) = self.memo[j].get(&(cx, cw.clone())) {
                let xf_back = xf_to_c.inv();
                return match cached {
                    SolveRes::Pass(mv) => SolveRes::Pass(mv.map(|p| xf_back.apply(p))),
                    SolveRes::Fail(wit) => SolveRes::Fail(transform_vec(wit, xf_back)),
                };
            }
            Some((cx, cw, xf_to_c))
        } else {
            None
        };

        // Gather all legal Black moves bx with X U {bx} in F_{j+1}
        let (canon_x, xf_to_c) = canon_set_one(x);
        let legal_threats: Vec<Pt> = match self.threats[j].get(&canon_x) {
            None => {
                let res = SolveRes::Pass(None);
                if let Some((cx, cw, _)) = memo_key {
                    self.memo[j].insert((cx, cw), SolveRes::Pass(None));
                }
                return res;
            }
            Some(ct) => {
                let xf_back = xf_to_c.inv();
                let mut v: Vec<Pt> = ct
                    .iter()
                    .map(|&p| xf_back.apply(p))
                    .filter(|&p| !contains_sorted(w, p))
                    .collect();
                v.sort_unstable();
                v
            }
        };

        if legal_threats.is_empty() {
            if let Some((cx, cw, _)) = memo_key {
                self.memo[j].insert((cx, cw), SolveRes::Pass(None));
            }
            return SolveRes::Pass(None);
        }

        // Step 1: Test White passing (Y = empty)
        let first_refute = self.find_refuting_threat(j, x, w, &legal_threats);
        let (x0, c0) = match first_refute {
            None => {
                if let Some((cx, cw, _)) = memo_key {
                    self.memo[j].insert((cx, cw), SolveRes::Pass(None));
                }
                return SolveRes::Pass(None);
            }
            Some(pair) => pair,
        };

        if j == 1 && self.white_passes_first {
            let wit = insert_sorted(&c0, x0);
            return SolveRes::Fail(wit);
        }

        let mut t0_list: Vec<(Pt, Vec<Pt>)> = vec![(x0, c0.clone())];
        let mut cand_m: Vec<Pt> = insert_sorted(&c0, x0);

        // Quick O(1) tightening of cand_m using other instant-fail threats
        for &bx in &legal_threats {
            if bx == x0 || cand_m.is_empty() {
                continue;
            }
            let x_next = x.insert(bx, 5).unwrap();
            if let Some(wit) = self.instant_fail_check(j + 1, x_next, w) {
                let cover = insert_sorted(&wit, bx);
                let next_m = intersect_sorted(&cand_m, &cover);
                if next_m.len() < cand_m.len() {
                    cand_m = next_m;
                    t0_list.push((bx, wit));
                }
            }
        }

        // Step 2: Conflict-driven candidate loop
        // Compute rough centroid of x for move ordering
        let (mut sx, mut sy) = (0i32, 0i32);
        for &p in x.as_slice() {
            sx += p.x as i32;
            sy += p.y as i32;
        }
        let n_x = x.len() as i32;

        while !cand_m.is_empty() {
            // Heuristic: pick candidate y in cand_m that is a direct threat first, then closest to X
            let mut best_idx = 0usize;
            let mut best_score = (i32::MAX, i32::MAX);
            for (idx, &y) in cand_m.iter().enumerate() {
                let is_threat = if contains_sorted(&legal_threats, y) {
                    0
                } else {
                    1
                };
                let dist = (y.x as i32 * n_x - sx).abs() + (y.y as i32 * n_x - sy).abs();
                let score = (is_threat, dist);
                if score < best_score {
                    best_score = score;
                    best_idx = idx;
                }
            }
            let y = cand_m[best_idx];
            let w_next = insert_sorted(w, y);

            match self.find_refuting_threat(j, x, &w_next, &legal_threats) {
                None => {
                    // Winning White move found!
                    if let Some((cx, cw, xf_to_c)) = memo_key {
                        self.memo[j].insert((cx, cw), SolveRes::Pass(Some(xf_to_c.apply(y))));
                    }
                    return SolveRes::Pass(Some(y));
                }
                Some((xy, cy)) => {
                    let cover = insert_sorted(&cy, xy);
                    let prev_len = cand_m.len();
                    cand_m = intersect_sorted(&cand_m, &cover);
                    assert!(
                        cand_m.len() < prev_len,
                        "refutation must eliminate tested White move y"
                    );
                    t0_list.push((xy, cy));
                }
            }
        }

        // Step 3: cand_m is empty => FAIL with witness U_{(bx, c_bx)} ({bx} U c_bx)
        let mut parent_wit: Vec<Pt> = Vec::new();
        for (bx, c_bx) in t0_list {
            let cover = insert_sorted(&c_bx, bx);
            parent_wit = union_sorted(&parent_wit, &cover);
        }
        // Soundness self-check: witness must be disjoint from X and W
        for &q in &parent_wit {
            assert!(!x.contains(q) && !contains_sorted(w, q));
        }

        if let Some((cx, cw, xf_to_c)) = memo_key {
            self.memo[j].insert((cx, cw), SolveRes::Fail(transform_vec(&parent_wit, xf_to_c)));
        }
        SolveRes::Fail(parent_wit)
    }

    fn compute_level(&mut self, j: usize) -> (usize, usize, usize, usize, usize, usize) {
        let t0 = Instant::now();
        self.threats[j] = build_threats(&self.f_sets[j + 1]);

        let cand_all_d4 = self.threats[j].len();
        let cand_all_tr: usize = self.threats[j].keys().map(|&c| 8 / aut_size_set(c)).sum();

        let mut cands_ge2: Vec<SmallSet6> = self.threats[j]
            .iter()
            .filter(|(_, v)| v.len() >= 2)
            .map(|(&k, _)| k)
            .collect();
        cands_ge2.sort_unstable();

        let cand_ge2_d4 = cands_ge2.len();
        let cand_ge2_tr: usize = cands_ge2.iter().map(|&c| 8 / aut_size_set(c)).sum();

        for c in cands_ge2 {
            if let SolveRes::Fail(wit) = self.solve_s(j, c, &[]) {
                self.f_sets[j].insert(c, wit);
            }
        }
        self.f_ready[j] = true;

        let fail_d4 = self.f_sets[j].len();
        let fail_tr: usize = self.f_sets[j].keys().map(|&c| 8 / aut_size_set(c)).sum();

        println!(
            "[w_{}] finished in {:.2}s | cands(>=1 threat): {} (T+D4) / {} (T-only) | cands(>=2 threats): {} (T+D4) / {} (T-only) | FAIL(W=empty): {} (T+D4) / {} (T-only) | memo_entries: {}",
            j,
            t0.elapsed().as_secs_f64(),
            cand_all_d4,
            cand_all_tr,
            cand_ge2_d4,
            cand_ge2_tr,
            fail_d4,
            fail_tr,
            self.memo[j + 1].len()
        );

        (
            cand_all_d4,
            cand_all_tr,
            cand_ge2_d4,
            cand_ge2_tr,
            fail_d4,
            fail_tr,
        )
    }
}

/// Startup self-tests for group D4, transforms, and R_7 equivalence with Endgame Lemma.
fn self_test_geometry() {
    let test_pts = [
        Pt::new(0, 0),
        Pt::new(1, 0),
        Pt::new(2, -3),
        Pt::new(-4, 5),
    ];
    for r in 0..8u8 {
        for &p in &test_pts {
            assert_eq!(p.rot(r).rot(INV_D4[r as usize]), p);
            let xf = Xf {
                rot: r,
                shift: Pt::new(7, -11),
            };
            assert_eq!(xf.inv().apply(xf.apply(p)), p);
            assert_eq!(xf.apply(xf.inv().apply(p)), p);
        }
    }
}

/// Independent check: verify R_7 clauses match Endgame Lemma Conditions 1 & 2 directly on test boards.
fn self_test_r7(r7: &ClauseDb) {
    // Helper: direct Endgame Lemma check (Conditions 1 & 2) on (X, W)
    let direct_endgame_ok = |x: &[Pt], w: &[Pt]| -> bool {
        let mut x_set: HashSet<Pt> = x.iter().copied().collect();
        let w_set: HashSet<Pt> = w.iter().copied().collect();
        let _ = &mut x_set;
        let dirs = [(1i16, 0i16), (0, 1), (1, 1), (1, -1)];
        let mut empty_pairs: Vec<(Pt, Pt)> = Vec::new();
        // Enumerate all windows intersecting X
        let mut seen_win: HashSet<[Pt; 5]> = HashSet::new();
        for &p in x {
            for &(dx, dy) in &dirs {
                for off in -4..=0i16 {
                    let mut win = [Pt::origin(); 5];
                    for t in 0..5i16 {
                        win[t as usize] = Pt::new(p.x + dx * (off + t), p.y + dy * (off + t));
                    }
                    win.sort_unstable();
                    if !seen_win.insert(win) {
                        continue;
                    }
                    if win.iter().any(|q| w_set.contains(q)) {
                        continue; // not clean
                    }
                    let mut blacks = 0usize;
                    let mut empties = Vec::new();
                    for &q in &win {
                        if x_set.contains(&q) {
                            blacks += 1;
                        } else {
                            empties.push(q);
                        }
                    }
                    if blacks >= 4 {
                        return false; // Condition 1 violated
                    }
                    if blacks == 3 {
                        assert_eq!(empties.len(), 2);
                        empty_pairs.push((empties[0], empties[1]));
                    }
                }
            }
        }
        // Condition 2: any two empty pairs are equal or disjoint
        for i in 0..empty_pairs.len() {
            let (a1, b1) = empty_pairs[i];
            for j in (i + 1)..empty_pairs.len() {
                let (a2, b2) = empty_pairs[j];
                if (a1, b1) == (a2, b2) {
                    continue;
                }
                if a1 == a2 || a1 == b2 || b1 == a2 || b1 == b2 {
                    return false;
                }
            }
        }
        true
    };

    // Test several characteristic positions (open three, blocked three, broken four, intersecting threes)
    let cases: Vec<(Vec<Pt>, Vec<Pt>)> = vec![
        // Open three: fails
        (
            vec![Pt::new(0, 0), Pt::new(1, 0), Pt::new(2, 0)],
            vec![],
        ),
        // Open three blocked at (-1,0) and (4,0): clean window {0,1,2,3} not 5 cells; only {0,1,2,3,4} blocked -> OK!
        (
            vec![Pt::new(0, 0), Pt::new(1, 0), Pt::new(2, 0)],
            vec![Pt::new(-1, 0), Pt::new(4, 0)],
        ),
        // Open three blocked only at (-1,0): still has {0,1,2,3,4} clean (1 empty pair), OK!
        (
            vec![Pt::new(0, 0), Pt::new(1, 0), Pt::new(2, 0)],
            vec![Pt::new(-1, 0)],
        ),
        // Jump three X.XX: fails
        (
            vec![Pt::new(0, 0), Pt::new(2, 0), Pt::new(3, 0)],
            vec![],
        ),
        // Two orthogonal 3s sharing empty point (0,0): fails
        (
            vec![
                Pt::new(1, 0),
                Pt::new(2, 0),
                Pt::new(3, 0),
                Pt::new(0, 1),
                Pt::new(0, 2),
                Pt::new(0, 3),
            ],
            vec![Pt::new(4, 0), Pt::new(0, 4)],
        ),
        // Same, blocked at (0,0): OK!
        (
            vec![
                Pt::new(1, 0),
                Pt::new(2, 0),
                Pt::new(3, 0),
                Pt::new(0, 1),
                Pt::new(0, 2),
                Pt::new(0, 3),
            ],
            vec![Pt::new(4, 0), Pt::new(0, 4), Pt::new(0, 0)],
        ),
    ];

    for (x_vec, mut w_vec) in cases {
        w_vec.sort_unstable();
        let x_set = SmallSet6::from_slice(&x_vec);
        let r7_ok = r7.activated_unsat(x_set, &w_vec).is_empty();
        let dir_ok = direct_endgame_ok(&x_vec, &w_vec);
        assert_eq!(
            r7_ok, dir_ok,
            "R7 mismatch with direct Endgame Lemma on X={:?}, W={:?}",
            x_vec, w_vec
        );
    }
}

fn main() {
    let total_t0 = Instant::now();
    let args: Vec<String> = env::args().collect();
    let mut white_passes_first = false;
    for arg in &args[1..] {
        if arg == "--white-passes-first" {
            white_passes_first = true;
        } else {
            eprintln!("FAIL: unknown argument: {}", arg);
            process::exit(2);
        }
    }

    println!("===================================================================");
    println!(" 15x15 Freestyle Gomoku Lower Bound Verifier (N >= 19)");
    println!(
        " Mode: {}",
        if white_passes_first {
            "CONTROL (--white-passes-first: w_1 forced to PASS)"
        } else {
            "FULL PROOF"
        }
    );
    println!("===================================================================");

    self_test_geometry();

    // Step 1: Build R_7
    let t_r7 = Instant::now();
    let r7 = build_r7();
    self_test_r7(&r7);
    println!("\n[R7] built and self-tested in {:.3}s", t_r7.elapsed().as_secs_f64());
    r7.print_stats("R_7", 6);

    // Step 2: Backward induction R_7 -> R_6
    println!();
    let r6 = step_back(&r7, 6, "R7->R6");
    r6.print_stats("R_6", 6);

    // Step 3: Backward induction R_6 -> R_5
    println!();
    let r5 = step_back(&r6, 5, "R6->R5");
    r5.print_stats("R_5", 5);

    // Step 4: Generate all failing 5-Black positions F_5
    println!();
    let (f5, w5_checked_d4, w5_checked_tr) = build_f5(&r5);
    let w5_fail_d4 = f5.len();
    let w5_fail_tr: usize = f5.keys().map(|&c| 8 / aut_size_set(c)).sum();

    // Step 5: Bottom-up opening layers w_4, w_3, w_2
    let mut solver = Solver::new(&r5, f5, white_passes_first);
    let w4_stats = solver.compute_level(4);
    let w3_stats = solver.compute_level(3);
    let w2_stats = solver.compute_level(2);

    // Step 6: Root level w_1 with b_1 = (0, 0)
    let t_w1 = Instant::now();
    solver.threats[1] = build_threats(&solver.f_sets[2]);
    let b1 = SmallSet6::from_slice(&[Pt::origin()]);
    let res_w1 = solver.solve_s(1, b1, &[]);
    let (w1_fail_d4, w1_fail_tr) = match &res_w1 {
        SolveRes::Pass(_) => (0usize, 0usize),
        SolveRes::Fail(_) => (1usize, 1usize),
    };
    println!(
        "[w_1] finished in {:.2}s | result = {:?}",
        t_w1.elapsed().as_secs_f64(),
        match &res_w1 {
            SolveRes::Pass(mv) => format!("PASS({:?})", mv),
            SolveRes::Fail(w) => format!("FAIL(witness_size={})", w.len()),
        }
    );

    // Summary table for Section 8
    println!("\n=== Layer Summary (w_5 .. w_1) ===");
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "Ply",
        "Cand>=1(T+D4)",
        "Cand>=1(T-only)",
        "Checked(T+D4)",
        "Checked(T-only)",
        "Fail(T+D4)",
        "Fail(T-only)"
    );
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "w_5",
        w5_checked_d4,
        w5_checked_tr,
        w5_checked_d4,
        w5_checked_tr,
        w5_fail_d4,
        w5_fail_tr
    );
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "w_4",
        w4_stats.0, w4_stats.1, w4_stats.2, w4_stats.3, w4_stats.4, w4_stats.5
    );
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "w_3",
        w3_stats.0, w3_stats.1, w3_stats.2, w3_stats.3, w3_stats.4, w3_stats.5
    );
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "w_2",
        w2_stats.0, w2_stats.1, w2_stats.2, w2_stats.3, w2_stats.4, w2_stats.5
    );
    println!(
        "  {:>4} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14} | {:>14}",
        "w_1", 1, 1, 1, 1, w1_fail_d4, w1_fail_tr
    );

    // Output w_1 and w_2 strategy table for b_1 = (0, 0)
    match res_w1 {
        SolveRes::Pass(w1_mv) => {
            println!("\n=== Strategy for b_1 = (0, 0) ===");
            match w1_mv {
                None => println!("  Chosen w_1 = PASS"),
                Some(p) => println!("  Chosen w_1 = ({}, {})", p.x, p.y),
            }
            let w1_slice: Vec<Pt> = w1_mv.into_iter().collect();
            let b2_list: Vec<Pt> = solver.threats[1]
                .get(&b1)
                .cloned()
                .unwrap_or_default();
            println!(
                "  Black b_2 positions requiring w_1 help (total {}): ",
                b2_list.len()
            );
            for b2 in b2_list {
                if w1_mv == Some(b2) {
                    println!(
                        "    b_2 = ({:>3}, {:>3}) -> BLOCKED (occupied by w_1)",
                        b2.x, b2.y
                    );
                } else {
                    let x2 = b1.insert(b2, 5).unwrap();
                    match solver.solve_s(2, x2, &w1_slice) {
                        SolveRes::Pass(Some(w2)) => {
                            println!(
                                "    b_2 = ({:>3}, {:>3}) -> w_2 = ({:>3}, {:>3})",
                                b2.x, b2.y, w2.x, w2.y
                            );
                        }
                        SolveRes::Pass(None) => {
                            println!("    b_2 = ({:>3}, {:>3}) -> w_2 = PASS", b2.x, b2.y);
                        }
                        SolveRes::Fail(_) => {
                            println!(
                                "FAIL: internal consistency error: w_1 failed against b_2 = ({}, {})",
                                b2.x, b2.y
                            );
                            process::exit(1);
                        }
                    }
                }
            }
            println!("\nTotal elapsed time: {:.2}s", total_t0.elapsed().as_secs_f64());
            println!("PASS: N >= 19");
        }
        SolveRes::Fail(wit) => {
            let b2_list: Vec<Pt> = solver.threats[1]
                .get(&b1)
                .cloned()
                .unwrap_or_default();
            println!("\n=== Failure Details for b_1 = (0, 0) ===");
            println!(
                "  Number of failing b_2 moves when w_1 = PASS: {}",
                b2_list.len()
            );
            if !b2_list.is_empty() {
                println!(
                    "  Example refuting b_2: ({}, {}) (total {} failing b_2 moves, witness size {})",
                    b2_list[0].x,
                    b2_list[0].y,
                    b2_list.len(),
                    wit.len()
                );
            }
            println!("\nTotal elapsed time: {:.2}s", total_t0.elapsed().as_secs_f64());
            if white_passes_first {
                if let Some(ex) = b2_list.first() {
                    println!(
                        "FAIL: with --white-passes-first (w_1 = PASS), {} Black b_2 replies defeat White (e.g. b_2 = ({}, {}))",
                        b2_list.len(),
                        ex.x,
                        ex.y
                    );
                } else {
                    println!("FAIL: with --white-passes-first (w_1 = PASS), White failed");
                }
            } else {
                println!("FAIL: White has no winning strategy for b_1 = (0, 0)");
            }
            process::exit(1);
        }
    }
}
