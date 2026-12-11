use std::collections::HashMap;

use crate::board::{Board, Cells, Geometry, Position, BLACK, SIZE, WHITE};
use crate::format::{Certificate, Checked, Kind, Template, WhitePart};

// The board is restored on both success and failure. Each level samples F4 on its own X.
fn null_region(board: &mut Board<'_>, line: &[u8]) -> Option<Cells> {
    let (&stone, rest) = line.split_first()?;
    if board.position.occupied(stone)
        || board.fp(WHITE).any_except(stone)
        || board.fp(BLACK).contains(stone)
    {
        return None;
    }
    let mut region = board.f4(WHITE);
    region.insert(stone);
    board.toggle(BLACK, stone);
    let wins = board.fp(BLACK);
    let result = match (wins.iter().next(), board.fp(WHITE).any()) {
        (Some(first), false) if rest.is_empty() && wins.any_except(first) => {
            Some(region.union(wins))
        }
        (Some(forced), false) if !rest.is_empty() && !wins.any_except(forced) => {
            region.insert(forced);
            board.toggle(WHITE, forced);
            let continuation = null_region(board, rest);
            board.toggle(WHITE, forced);
            continuation.map(|later| region.union(later))
        }
        _ => None,
    };
    board.toggle(BLACK, stone);
    result
}

struct Depths {
    false_through: u8,
    true_from: u8,
}

struct Search {
    cap: u8,
    memo: HashMap<Position, Depths>,
}

#[derive(Clone, Copy)]
enum Rule {
    Imm,
    Null,
    Vcf,
    Def,
}

impl Search {
    fn vcf(&mut self, board: &mut Board<'_>, k: u8) -> bool {
        if k == 0 {
            return false;
        }
        if board.fp(BLACK).any() {
            return true;
        }
        if k == 1 {
            return false;
        }
        let key = board.position;
        if let Some(depths) = self.memo.get(&key) {
            if k >= depths.true_from {
                return true;
            }
            if k <= depths.false_through {
                return false;
            }
        }
        let white_wins = board.fp(WHITE);
        let candidates = if white_wins.any() {
            white_wins
        } else {
            board.f4(BLACK)
        };
        let won = candidates.iter().any(|p| {
            // By Lemma 5.1 the remaining white winning points survive a black move.
            if white_wins.any_except(p) {
                return false;
            }
            board.toggle(BLACK, p);
            let wins = board.fp(BLACK);
            let result = wins.iter().next().is_some_and(|f| {
                if wins.any_except(f) {
                    return true;
                }
                board.toggle(WHITE, f);
                let continuation = self.vcf(board, k - 1);
                board.toggle(WHITE, f);
                continuation
            });
            board.toggle(BLACK, p);
            result
        });
        // Eviction can only cause recomputation; there is no limit on expanded positions.
        if self.memo.len() >= 262_144 {
            self.memo.clear();
        }
        let depths = self.memo.entry(key).or_insert(Depths {
            false_through: 0,
            true_from: u8::MAX,
        });
        if won {
            depths.true_from = depths.true_from.min(k);
        } else {
            depths.false_through = depths.false_through.max(k);
        }
        won
    }

    fn cover(
        &mut self,
        board: &mut Board<'_>,
        w: u8,
        budget: i16,
        region: Option<Cells>,
        templates: &[Template],
    ) -> Option<Rule> {
        if budget >= 2 && board.fp(BLACK).any_except(w) {
            return Some(Rule::Imm);
        }
        if region.is_some_and(|r| !r.contains(w)) {
            return Some(Rule::Null);
        }
        let k = (budget / 2).min(i16::from(self.cap));
        if k < 2 && templates.is_empty() {
            return None;
        }
        board.toggle(WHITE, w);
        let rule = if k >= 2 && self.vcf(board, k as u8) {
            Some(Rule::Vcf)
        } else if templates.iter().any(|t| self.template(board, t, budget)) {
            Some(Rule::Def)
        } else {
            None
        };
        board.toggle(WHITE, w);
        rule
    }

    // X already includes this particular white reply. No template decisions or counts are reused.
    fn template(&mut self, board: &mut Board<'_>, t: &Template, budget: i16) -> bool {
        if budget < 2 || board.position.occupied(t.stone) {
            return false;
        }
        if board.fp(BLACK).contains(t.stone) {
            return true;
        }
        board.toggle(BLACK, t.stone);
        let result = self.template_replies(board, t, budget - 2);
        board.toggle(BLACK, t.stone);
        result
    }

    fn template_replies(&mut self, board: &mut Board<'_>, t: &Template, budget: i16) -> bool {
        let empty = board.position.empty();
        if board.fp(WHITE).any() || !empty.any() {
            return false;
        }
        let region = if t.line.is_empty() {
            None
        } else {
            let Some(r) = null_region(board, &t.line) else {
                return false;
            };
            if line_cost(&t.line) > budget {
                return false;
            }
            Some(r)
        };
        empty
            .iter()
            .all(|w| self.cover(board, w, budget, region, &t.children).is_some())
    }
}

fn line_cost(line: &[u8]) -> i16 {
    2 * line.len() as i16 + 2
}

#[derive(Default)]
pub struct Counts {
    pub b_move: u64,
    pub b_five: u64,
    pub b_vcf: u64,
    pub w_node: u64,
    pub refs: u64,
    pub symmetric: u64,
    pub revisits: u64,
    pub explicit: u64,
    pub imm: u64,
    pub null: u64,
    pub vcf: u64,
    pub def: u64,
}

struct Traversal<'a> {
    cert: &'a Certificate,
    geometry: &'a Geometry,
    seen: Vec<Option<Position>>,
    counts: Counts,
    search: Search,
}

impl Traversal<'_> {
    fn visit(&mut self, id: usize, symmetry: u8, actual: Position, budget: i16) -> Checked<()> {
        self.counts.refs += 1;
        self.counts.symmetric += u64::from(symmetry != 0);
        let local = actual.in_node_frame(symmetry);
        let previous = self.seen[id];
        if let Some(registered) = previous {
            if local != registered {
                return Err(("E_SYMPOS", "inconsistent position on incoming reference"));
            }
        } else {
            self.seen[id] = Some(local);
        }
        let node = &self.cert.nodes[id];
        if node.bound > budget {
            return Err(("E_BOUNDGT", "node exceeds this reference's budget"));
        }
        if previous.is_some() {
            self.counts.revisits += 1;
            return Ok(());
        }

        let black_turn = local.0[BLACK].len() == local.0[WHITE].len();
        let expects_black = !matches!(node.kind, Kind::White(_));
        if black_turn != expects_black {
            return Err(("E_SIDE", "node type disagrees with the side to play"));
        }
        let mut board = Board::new(self.geometry, local);
        match &node.kind {
            Kind::Move(p, part) => {
                if local.occupied(*p) {
                    return Err(("E_NOTEMPTY", "black move already occupied"));
                }
                if board.fp(BLACK).contains(*p) {
                    if !part.line.is_empty()
                        || !part.templates.is_empty()
                        || !part.replies.is_empty()
                    {
                        return Err(("E_EXTRA", "white part after a winning move"));
                    }
                    self.counts.b_five += 1;
                } else {
                    self.counts.b_move += 1;
                    board.toggle(BLACK, *p);
                    self.white_part(&mut board, part, node.bound - 1)?;
                }
            }
            Kind::Vcf => {
                self.counts.b_vcf += 1;
                let k = ((node.bound + 1) / 2).min(i16::from(self.cert.cap));
                if !self.search.vcf(&mut board, k as u8) {
                    return Err(("E_VCFFAIL", "no VCF at the specified depth"));
                }
            }
            Kind::White(part) => {
                self.counts.w_node += 1;
                self.white_part(&mut board, part, node.bound)?;
            }
        }
        Ok(())
    }

    fn white_part(&mut self, board: &mut Board<'_>, part: &WhitePart, budget: i16) -> Checked<()> {
        if !board.position.empty().any() {
            return Err(("E_FULL", "white has no empty cell"));
        }
        if board.fp(WHITE).any() {
            return Err(("E_WHITEFIVEPT", "white can win immediately"));
        }
        let region = if part.line.is_empty() {
            None
        } else {
            let r = null_region(board, &part.line).ok_or(("E_LINE", "invalid null line"))?;
            if line_cost(&part.line) > budget {
                return Err(("E_LINEBOUND", "null line exceeds the white budget"));
            }
            Some(r)
        };
        let mut explicit = part.replies.iter().copied().peekable();
        for w in 0..SIZE {
            let listed = explicit.next_if(|&(cell, _)| cell == w);
            if board.position.occupied(w) {
                if listed.is_some() {
                    return Err(("E_NOTEMPTY", "explicit white move already occupied"));
                }
                continue;
            }
            if let Some((_, reference)) = listed {
                self.counts.explicit += 1;
                let mut child = board.position;
                child.0[WHITE].insert(w);
                self.visit(
                    (reference / 8) as usize,
                    (reference % 8) as u8,
                    child,
                    budget - 1,
                )?;
            } else {
                match self.search.cover(board, w, budget, region, &part.templates) {
                    Some(Rule::Imm) => self.counts.imm += 1,
                    Some(Rule::Null) => self.counts.null += 1,
                    Some(Rule::Vcf) => self.counts.vcf += 1,
                    Some(Rule::Def) => self.counts.def += 1,
                    None => return Err(("E_UNDISCHARGED", "uncovered white reply")),
                }
            }
        }
        Ok(())
    }
}

pub fn verify(cert: &Certificate) -> Checked<Counts> {
    let mut root = Position::default();
    for (color, stones) in [(BLACK, &cert.black), (WHITE, &cert.white)] {
        for &cell in stones {
            if root.occupied(cell) {
                return Err(("E_ROOTPOS", "duplicate or overlapping stone"));
            }
            root.0[color].insert(cell);
        }
    }
    if cert.black.len() < cert.white.len() || cert.black.len() > cert.white.len() + 1 {
        return Err(("E_ROOTPOS", "invalid root stone counts"));
    }
    let g = Geometry::new();
    if Board::new(&g, root).has_five() {
        return Err(("E_ROOTPOS", "five in the root position"));
    }
    let mut walk = Traversal {
        cert,
        geometry: &g,
        seen: vec![None; cert.nodes.len()],
        counts: Counts::default(),
        search: Search {
            cap: cert.cap,
            memo: HashMap::new(),
        },
    };
    walk.visit(cert.root_id, cert.root_sym, root, i16::from(SIZE))?;
    if walk.seen.iter().any(Option::is_none) {
        return Err(("E_UNREACHABLE", "unreachable node in the table"));
    }
    Ok(walk.counts)
}
