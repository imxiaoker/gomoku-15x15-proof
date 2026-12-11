pub const SIZE: u8 = 225;
pub const BLACK: usize = 0;
pub const WHITE: usize = 1;
const WINDOWS: usize = 572;
const FIVE: u16 = 0b11111;

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Cells([u64; 4]);

impl Cells {
    pub fn contains(self, cell: u8) -> bool {
        self.0[usize::from(cell / 64)] & (1u64 << (cell % 64)) != 0
    }

    pub fn insert(&mut self, cell: u8) {
        self.0[usize::from(cell / 64)] |= 1u64 << (cell % 64);
    }

    fn remove(&mut self, cell: u8) {
        self.0[usize::from(cell / 64)] &= !(1u64 << (cell % 64));
    }

    fn toggle(&mut self, cell: u8) {
        self.0[usize::from(cell / 64)] ^= 1u64 << (cell % 64);
    }

    pub fn union(self, other: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] | other.0[i]))
    }

    pub fn any(self) -> bool {
        self.0.iter().any(|&word| word != 0)
    }

    pub fn any_except(mut self, cell: u8) -> bool {
        self.remove(cell);
        self.any()
    }

    pub fn len(self) -> u32 {
        self.0.into_iter().map(u64::count_ones).sum()
    }

    pub fn iter(self) -> impl Iterator<Item = u8> {
        self.0
            .into_iter()
            .enumerate()
            .flat_map(|(index, mut word)| {
                std::iter::from_fn(move || {
                    if word == 0 {
                        return None;
                    }
                    let bit = word.trailing_zeros() as u8;
                    word &= word - 1;
                    Some(index as u8 * 64 + bit)
                })
            })
    }
}

// These 450 meaningful bits are also the complete identity of a registered node or VCF position.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Position(pub [Cells; 2]);

impl Position {
    pub fn occupied(&self, cell: u8) -> bool {
        self.0[BLACK].contains(cell) || self.0[WHITE].contains(cell)
    }

    pub fn empty(&self) -> Cells {
        let used = self.0[BLACK].union(self.0[WHITE]);
        let mut words = used.0.map(|w| !w);
        words[3] &= (1u64 << (SIZE % 64)) - 1;
        Cells(words)
    }

    pub fn in_node_frame(self, symmetry: u8) -> Self {
        if symmetry == 0 {
            return self;
        }
        let mut local = Self::default();
        for (color, stones) in self.0.into_iter().enumerate() {
            for p in stones.iter() {
                let (r, c) = (p / 15, p % 15);
                // Parent to child: inverse of the encoded transform.
                let (a, b) = match symmetry {
                    1 => (14 - c, r),
                    2 => (14 - r, 14 - c),
                    3 => (c, 14 - r),
                    4 => (r, 14 - c),
                    5 => (14 - r, c),
                    6 => (c, r),
                    7 => (14 - c, 14 - r),
                    _ => unreachable!(),
                };
                local.0[color].insert(15 * a + b);
            }
        }
        local
    }
}

// Encoding of a window: five black bits in the low half, five white bits in the high half.
// A monochrome four witnesses FP at one hole; a monochrome three witnesses F4 at both holes.
#[derive(Clone, Copy, Default)]
struct Witness {
    category: usize,
    holes: u8,
}

pub struct Geometry {
    points: Vec<[u8; 5]>,
    incident: [Vec<(usize, u16)>; SIZE as usize],
    witness: [Witness; 1024],
}

impl Geometry {
    pub fn new() -> Self {
        let mut g = Self {
            points: Vec::with_capacity(WINDOWS),
            incident: std::array::from_fn(|_| Vec::new()),
            witness: [Witness::default(); 1024],
        };
        for r in 0i16..15 {
            for c in 0i16..15 {
                for (dr, dc) in [(0, 1), (1, 0), (1, 1), (1, -1)] {
                    if !(0..15).contains(&(r + 4 * dr)) || !(0..15).contains(&(c + 4 * dc)) {
                        continue;
                    }
                    let index = g.points.len();
                    g.points.push(std::array::from_fn(|slot| {
                        let i = slot as i16;
                        let p = ((r + i * dr) * 15 + c + i * dc) as u8;
                        g.incident[p as usize].push((index, 1 << slot));
                        p
                    }));
                }
            }
        }
        assert_eq!(g.points.len(), WINDOWS);
        for color in [BLACK, WHITE] {
            for stones in 0..=FIVE {
                let category = match stones.count_ones() {
                    4 => color,
                    3 => color + 2,
                    _ => continue,
                };
                g.witness[usize::from(stones) << (5 * color)] = Witness {
                    category,
                    holes: (FIVE ^ stones) as u8,
                };
            }
        }
        g
    }
}

struct Threats {
    members: Cells,
    count: [u8; SIZE as usize],
}

impl Threats {
    fn adjust(&mut self, window: &[u8; 5], mut holes: u8, add: bool) {
        while holes != 0 {
            let cell = window[holes.trailing_zeros() as usize];
            holes &= holes - 1;
            let count = &mut self.count[cell as usize];
            if add {
                if *count == 0 {
                    self.members.insert(cell);
                }
                *count += 1;
            } else {
                *count -= 1;
                if *count == 0 {
                    self.members.remove(cell);
                }
            }
        }
    }
}

pub struct Board<'a> {
    g: &'a Geometry,
    pub position: Position,
    masks: [u16; WINDOWS],
    threats: [Threats; 4],
}

impl<'a> Board<'a> {
    pub fn new(g: &'a Geometry, position: Position) -> Self {
        let mut board = Self {
            g,
            position,
            masks: [0; WINDOWS],
            threats: std::array::from_fn(|_| Threats {
                members: Cells::default(),
                count: [0; SIZE as usize],
            }),
        };
        for (color, stones) in position.0.iter().enumerate() {
            for cell in stones.iter() {
                for &(i, bit) in &g.incident[cell as usize] {
                    board.masks[i] |= bit << (5 * color);
                }
            }
        }
        for (i, &mask) in board.masks.iter().enumerate() {
            let w = g.witness[mask as usize];
            if w.holes != 0 {
                board.threats[w.category].adjust(&g.points[i], w.holes, true);
            }
        }
        board
    }

    pub fn has_five(&self) -> bool {
        self.masks
            .iter()
            .any(|&m| m & FIVE == FIVE || m >> 5 == FIVE)
    }

    pub fn fp(&self, color: usize) -> Cells {
        self.threats[color].members
    }

    pub fn f4(&self, color: usize) -> Cells {
        self.threats[2 + color].members
    }

    // Used in matching pairs for all speculative moves. Only incident windows change.
    pub fn toggle(&mut self, color: usize, cell: u8) {
        self.position.0[color].toggle(cell);
        for &(i, bit) in &self.g.incident[cell as usize] {
            let mask = &mut self.masks[i];
            let before = self.g.witness[*mask as usize];
            *mask ^= bit << (5 * color);
            let after = self.g.witness[*mask as usize];
            let points = &self.g.points[i];
            if before.holes != 0 {
                self.threats[before.category].adjust(points, before.holes, false);
            }
            if after.holes != 0 {
                self.threats[after.category].adjust(points, after.holes, true);
            }
        }
    }
}
