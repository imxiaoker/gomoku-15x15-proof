pub type Checked<T> = Result<T, (&'static str, &'static str)>;

pub struct Template {
    pub stone: u8,
    pub line: Vec<u8>,
    pub children: Vec<Template>,
}

pub struct WhitePart {
    pub line: Vec<u8>,
    pub templates: Vec<Template>,
    // Low three bits of each reference are the symmetry.
    pub replies: Vec<(u8, u32)>,
}

pub enum Kind {
    Move(u8, WhitePart),
    Vcf,
    White(WhitePart),
}

pub struct Node {
    pub bound: i16,
    pub kind: Kind,
}

pub struct Certificate {
    pub cap: u8,
    pub root_id: usize,
    pub root_sym: u8,
    pub black: Vec<u8>,
    pub white: Vec<u8>,
    pub nodes: Vec<Node>,
}

struct Reader<'a> {
    rest: &'a [u8],
}

impl Reader<'_> {
    fn take(&mut self, size: usize) -> Checked<&[u8]> {
        let (field, tail) = self
            .rest
            .split_at_checked(size)
            .ok_or(("E_TRUNCATED", "incomplete field at end of file"))?;
        self.rest = tail;
        Ok(field)
    }

    fn byte(&mut self) -> Checked<u8> {
        Ok(self.take(1)?[0])
    }

    fn word(&mut self) -> Checked<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    fn cell(&mut self) -> Checked<u8> {
        let cell = self.byte()?;
        if cell >= 225 {
            return Err(("E_CELL", "cell outside the board"));
        }
        Ok(cell)
    }

    fn cells(&mut self, count: u8) -> Checked<Vec<u8>> {
        (0..count).map(|_| self.cell()).collect()
    }

    fn line(&mut self) -> Checked<Vec<u8>> {
        let count = self.byte()?;
        if count > 32 {
            return Err(("E_LINELEN", "null line exceeds 32 moves"));
        }
        self.cells(count)
    }

    fn templates(&mut self, depth: u8) -> Checked<Vec<Template>> {
        let count = self.byte()?;
        if count > 4 {
            return Err(("E_DEFCOUNT", "too many templates in one list"));
        }
        if count != 0 && depth > 4 {
            return Err(("E_DEFDEPTH", "more than four template levels"));
        }
        (0..count)
            .map(|_| {
                Ok(Template {
                    stone: self.cell()?,
                    line: self.line()?,
                    children: self.templates(depth + 1)?,
                })
            })
            .collect()
    }

    fn varint(&mut self) -> Checked<u32> {
        let mut value = 0u64;
        for index in 0..5 {
            let b = self.byte()?;
            if index == 4 && b & 128 != 0 {
                return Err(("E_VARINT", "continuation on the fifth byte"));
            }
            value |= u64::from(b & 127) << (7 * index);
            if b & 128 == 0 {
                if index != 0 && b == 0 {
                    return Err(("E_VARINT", "nonminimal reference encoding"));
                }
                return u32::try_from(value).map_err(|_| ("E_VARINT", "reference exceeds 32 bits"));
            }
        }
        unreachable!()
    }

    fn white_part(&mut self, node_count: u32) -> Checked<WhitePart> {
        let line = self.line()?;
        let templates = self.templates(1)?;
        let count = self.byte()?;
        let mut replies = Vec::with_capacity(count.into());
        for _ in 0..count {
            let cell = self.cell()?;
            if replies
                .last()
                .is_some_and(|&(previous, _)| previous >= cell)
            {
                return Err(("E_ORDER", "explicit cells must strictly increase"));
            }
            let reference = self.varint()?;
            if reference / 8 >= node_count {
                return Err(("E_REF", "child node outside the node table"));
            }
            replies.push((cell, reference));
        }
        Ok(WhitePart {
            line,
            templates,
            replies,
        })
    }
}

pub fn parse(bytes: &[u8]) -> Checked<Certificate> {
    let mut r = Reader { rest: bytes };
    if r.take(4)? != b"GKPC" {
        return Err(("E_MAGIC", "invalid GKPC signature"));
    }
    if r.byte()? != 1 {
        return Err(("E_VERSION", "unsupported certificate version"));
    }
    if r.byte()? != 15 {
        return Err(("E_BOARD", "unsupported board size"));
    }
    if r.byte()? != 0 {
        return Err(("E_RULE", "unsupported rule set"));
    }
    let cap = r.byte()?;
    if cap > 12 {
        return Err(("E_VCFCAP", "VCF cap exceeds 12"));
    }
    let count = r.word()?;
    if count == 0 {
        return Err(("E_NODECOUNT", "empty node table"));
    }
    let root_id = r.word()?;
    if root_id >= count {
        return Err(("E_ROOTID", "root outside the node table"));
    }
    let root_sym = r.byte()?;
    if root_sym > 7 {
        return Err(("E_ROOTSYM", "unknown root symmetry"));
    }
    let nb = r.byte()?;
    let black = r.cells(nb)?;
    let nw = r.byte()?;
    let white = r.cells(nw)?;
    // Grow only as records are actually read. A truncated input may declare 2^32-1 nodes.
    let mut nodes = Vec::new();
    for _ in 0..count {
        let tag = r.byte()?;
        if !(1..=3).contains(&tag) {
            return Err(("E_TAG", "unknown node tag"));
        }
        let bound = r.byte()?;
        if !(1..=225).contains(&bound) {
            return Err(("E_BOUND", "bound outside 1 through 225"));
        }
        let kind = match tag {
            1 => Kind::Move(r.cell()?, r.white_part(count)?),
            2 => Kind::Vcf,
            3 => Kind::White(r.white_part(count)?),
            _ => unreachable!(),
        };
        nodes.push(Node {
            bound: bound.into(),
            kind,
        });
    }
    if !r.rest.is_empty() {
        return Err(("E_TRAILING", "bytes after the last node"));
    }
    Ok(Certificate {
        cap,
        root_id: root_id as usize,
        root_sym,
        black,
        white,
        nodes,
    })
}
