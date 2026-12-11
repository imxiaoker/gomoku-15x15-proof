# A checkable proof that Black wins 15×15 freestyle gomoku within 35 plies

This repository holds the certificates, checkers and records for the paper

> Peixu Yan, *A Machine-Checkable Proof That Black Wins 15×15 Freestyle Gomoku Within 35 Plies*, 2026.

**Theorem.** In freestyle gomoku on the 15×15 board (five or more in a row wins, no forbidden moves, no opening restrictions), Black, moving first, can force a win within 35 plies against every defence, that is, with Black's 18th stone at the latest. Together with an explicit White strategy that prevents a five within 11 plies, the shortest forced win N satisfies 13 ≤ N ≤ 35.

The upper bound is given as a certificate in the GKPC v1.1 format: a proof tree in which every White reply is either answered explicitly or covered by one of four rules whose soundness is proved in the rules document. A certificate is accepted only if a checker verifies every step; the programs that found the certificate are not needed and not trusted.

## What is here

| Path | Contents |
|---|---|
| `certificates/classes/` | 35 class certificates, one for each class of White's first move, the reply to Black's H8 (149 MB in all) |
| `certificates/expected/` | the 7-line output of the checkers for each class certificate and for the empty-board certificate |
| `checkers/checker-c/` | checker in C (single file, standard library only) |
| `checkers/checker-py/` | checker in Python 3 (single file, standard library only) |
| `checkers/checker-3/` | checker in Rust (standard library only), with its own test certificates and predicted outcomes |
| `tools/whole_board.py` | joins the 35 class certificates into the 155 MB empty-board certificate |
| `tools/class_roots.py` | prints the root position and SHA-256 of each class certificate |
| `tools/gkpc_tool.py` | encoder and decoder for the format, used by `whole_board.py` |
| `docs/定理与引理.md` | rules document: definitions, discharge rules, lemmas and the soundness theorem (Chinese) |
| `docs/证书格式.md`, `docs/certificate-format.md` | certificate specification (Chinese original and English translation) |
| `lower-bound/lb13.c` | exhaustive check of the White strategy for N ≥ 13 |
| `tests/` | shared test corpus (1,301 certificates with expected outputs) and the comparison harness |
| `records/` | results behind the paper's tables: checker times per class, the empty-board run, the mutation test, CPU time of the search, changed Black moves |
| `SHA256SUMS` | SHA-256 of every file |

## Checking the proof

See [VERIFY.md](VERIFY.md). In short: build any of the checkers, run it on the 35 class certificates and compare with `certificates/expected/`, then build the empty-board certificate with `tools/whole_board.py` and check that too. The checkers need no network access and no third-party libraries.

What has to be trusted is the rules document, the faithfulness of the checker you run, and your compiler and machine. The search programs, the rv2 strategy tree that guided the search, and the assembly scripts are not trusted.

## The rv2 tree

The search was guided by the strategy tree published with rv2 (https://github.com/MaximRud/rv2). That tree is published without a licence and is not included here; it is not needed to check the proof. We used the file `gomoku.json` with SHA-256 `aaae32144f8445d12ac643e2d42ee7448b0dc671bf3997ef286b1eb185b08afe`.

## Use of AI tools

This work used AI coding agents. The checkers were developed under the author's direction, and the author fixed the rules and the checks they perform; their code, like that of the search programs and other tools, was written with the assistance of AI coding agents: the C and Python checkers by one agent, and the Rust checker by an agent from a different developer, in a separate session that could see only the rules document and the certificate specification. The author directed the work, checked the results reported here and takes responsibility for the entire content.

## Licences

Code (checkers, tools, `lower-bound/lb13.c`, `tests/compare.py`) is released under the MIT licence ([LICENSE](LICENSE)). Certificates, expected outputs, records, test corpus and documents are released under CC BY 4.0 ([LICENSE-data.md](LICENSE-data.md)).

## Contact

Peixu Yan, School of Big Data, Jiangxi Institute of Fashion Technology, Nanchang, China. yan@xiaoker.cn
