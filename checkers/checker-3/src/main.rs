mod board;
mod digest;
mod format;
mod proof;

use std::{
    env, fs,
    io::{self, Write},
    process::ExitCode,
};

fn report(bytes: &[u8], out: &mut impl Write) -> io::Result<u8> {
    writeln!(out, "sha256 {}", digest::sha256(bytes))?;
    writeln!(out, "bytes {}", bytes.len())?;
    out.flush()?;
    let result = format::parse(bytes).and_then(|cert| {
        let counts = proof::verify(&cert)?;
        Ok((cert, counts))
    });
    match result {
        Err((code, reason)) => {
            writeln!(out, "REJECT {code} {reason}")?;
            Ok(1)
        }
        Ok((cert, c)) => {
            let (nb, nw) = (cert.black.len(), cert.white.len());
            let side = if nb == nw { "black" } else { "white" };
            writeln!(
                out,
                "root side={side} black={nb} white={nw} vcf_cap={}",
                cert.cap
            )?;
            writeln!(
                out,
                "nodes {} b_move={} b_five={} b_vcf={} w_node={}",
                cert.nodes.len(),
                c.b_move,
                c.b_five,
                c.b_vcf,
                c.w_node
            )?;
            writeln!(
                out,
                "refs {} symmetric={} revisits={}",
                c.refs, c.symmetric, c.revisits
            )?;
            let replies = c.explicit + c.imm + c.null + c.vcf + c.def;
            writeln!(
                out,
                "replies {replies} explicit={} imm={} null={} vcf={} def={}",
                c.explicit, c.imm, c.null, c.vcf, c.def
            )?;
            writeln!(out, "ACCEPT root_bound={}", cert.nodes[cert.root_id].bound)?;
            Ok(0)
        }
    }
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let Some(path) = args.next().filter(|_| args.next().is_none()) else {
        eprintln!("usage: gkpc-check3 <certificate>");
        return ExitCode::from(2);
    };
    let Ok(bytes) = fs::read(path) else {
        eprintln!("cannot read certificate");
        return ExitCode::from(2);
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    match report(&bytes, &mut out).and_then(|code| out.flush().map(|_| code)) {
        Ok(code) => ExitCode::from(code),
        Err(_) => {
            eprintln!("cannot write result");
            ExitCode::from(2)
        }
    }
}
