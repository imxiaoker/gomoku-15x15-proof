# A checkable proof that Black wins 15×15 freestyle gomoku within 33 plies

This repository holds the certificates, checkers and records for the paper

> Peixu Yan, *A Machine-Checkable Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies*, 2026.

**Theorem.** In freestyle gomoku on the 15×15 board (five or more in a row wins, no forbidden moves, no opening restrictions), Black, moving first, can force a win within 33 plies against every defence, that is, with Black's 17th stone at the latest. Together with a computer-assisted proof that White can prevent a five within 17 plies, that is, with Black's first nine stones, the shortest forced win N satisfies 19 ≤ N ≤ 33. An explicit White strategy with a hand proof prevents a five within 11 plies, also on the infinite board.

The upper bound is given as a certificate in the GKPC v1.1 format: a proof graph, whose nodes may be reached more than once, in which every White reply is either answered explicitly or covered by one of four rules whose soundness is proved in the rules document. A certificate is accepted only if a checker verifies every step; the programs that found the certificate are not needed and not trusted.

## What is here

| Path | Contents |
|---|---|
| `certificates/classes/` | 35 class certificates, one for each class of White's first move, the reply to Black's H8 (151 MB in all) |
| `certificates/expected/` | the 7-line output of the checkers for each class certificate and for the empty-board certificate |
| `checkers/checker-c/` | checker in C (single file, standard library only) |
| `checkers/checker-py/` | checker in Python 3 (single file, standard library only) |
| `checkers/checker-3/` | checker in Rust (standard library only), with its own test certificates and predicted outcomes |
| `tools/verify.py` | checks the upper bound in one command (file hashes, class roots and coverage, the 35 class certificates and the empty-board certificate) and prints the verdict; the test corpus and the lower-bound programs are run separately (see [VERIFY.md](VERIFY.md)) |
| `tools/whole_board.py` | joins the 35 class certificates into the 157 MB empty-board certificate |
| `tools/class_roots.py` | prints the root position and SHA-256 of each class certificate, and with `--all` checks that the 35 classes cover all of White's first moves |
| `tools/gkpc_tool.py` | encoder and decoder for the format, used by `whole_board.py` |
| `docs/定理与引理.md` | rules document: definitions, discharge rules, lemmas and the soundness theorem (Chinese) |
| `docs/证书格式.md`, `docs/certificate-format.md` | certificate specification (Chinese original and English translation) |
| `docs/rule-map.md` | map from each definition and check of the rules document to the code that implements it in each checker, with line numbers; a reading aid, not part of the trusted base |
| `lower-bound/lb13.c` | exhaustive check of the White strategy for N ≥ 13 |
| `lower-bound/lb19/` | the three programs of the computer-assisted proof of N ≥ 19, in JavaScript and Rust (see `lower-bound/README.md`) |
| `tests/` | shared test corpus (1,301 certificates with expected outputs), the comparison harness, and `broken_checkers.py`, which shows that the corpus catches six deliberately broken copies of the Python checker |
| `records/` | results behind the paper's tables: checker times per class, the empty-board run, a run of `tools/verify.py`, the mutation test, CPU time of the search, changed Black moves, the runs of the lower-bound programs |
| `SHA256SUMS` | SHA-256 of every other file |

## Checking the proof

See [VERIFY.md](VERIFY.md). In short: `python3 tools/verify.py` checks the upper bound (it needs Python 3.8 or later and a Rust toolchain with Cargo, or a C compiler with `--checker c`); by hand, build any of the checkers, run it on the 35 class certificates and compare with `certificates/expected/`, then build the empty-board certificate with `tools/whole_board.py` and check that too, with the C or Rust checker. The checkers need no network access and no third-party libraries.

What has to be trusted for the upper bound is the rules document, the faithfulness of the checker you run, and your compiler and machine; for the lower bound N ≥ 19, the reduction in the paper and the programs that decide its finite statement. The search programs, the rv2 strategy tree that guided the search, and the assembly scripts are not trusted.

## The rv2 tree

The search was guided by the strategy tree published with rv2 (https://github.com/MaximRud/rv2). That tree is published without a licence and is not included here; it is not needed to check the proof. We used the file `gomoku.json` with SHA-256 `aaae32144f8445d12ac643e2d42ee7448b0dc671bf3997ef286b1eb185b08afe`.

## Versions

Version 2.0 lowers the bound from 35 to 33 plies. Seventeen class certificates were replaced; the other eighteen are the files of version 1.0, unchanged. The checkers and the certificate format are unchanged, and the rules document changed only in wording. Version 2.0 also raises the lower bound from 13 to 19 by a computer-assisted proof, with its programs in `lower-bound/lb19/`. New in this version are also `tools/verify.py`, the option `--all` of `tools/class_roots.py`, `docs/rule-map.md` and `tests/broken_checkers.py`. Version 1.0, which proves 13 ≤ N ≤ 35, remains available under the same concept DOI.

## Use of AI tools

The search programs, the checkers and their tests were written with the assistance of AI coding agents; the author fixed the rules and the checks that the checkers perform. The C and Python checkers were written with the assistance of one agent, and the Rust checker and its tests by an agent from a different developer, in a separate session that could see only the rules document and the certificate specification. The two JavaScript programs that decide the finite statement behind N ≥ 19 were written with the assistance of an AI coding agent; the Rust program that decides it independently was written by an AI model from a different developer, from a description of the argument and without access to the JavaScript programs. The author directed the work, checked the results reported here and takes responsibility for the entire content.

## Licences

Code (checkers, tools, the programs in `lower-bound/`, `tests/compare.py`, `tests/broken_checkers.py`) is released under the MIT licence ([LICENSE](LICENSE)). Certificates, expected outputs, records, test corpus and documents are released under CC BY 4.0 ([LICENSE-data.md](LICENSE-data.md)).

## Contact

Peixu Yan, School of Big Data, Jiangxi Institute of Fashion Technology, Nanchang, China. yan@xiaoker.cn
