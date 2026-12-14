# A Formally Verified Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies

This archive contains the certificates, Lean proof, checkers, lower-bound programs and records for the paper by Peixu Yan, *A Formally Verified Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies* (2026).

**Theorem.** In freestyle gomoku on the 15×15 board (five or more in a row wins, no forbidden moves, no opening restrictions), Black, moving first, can force a win within 33 plies against every defence, that is, with Black's 17th stone at the latest.

On every board that is a subset of the infinite square lattice, including the 15×15 board and the lattice itself, White can play so that none of Black's first nine stones completes five, even if White's own fives do not count (Section 6). Black plays only on odd plies. Preventing a win through ply 17 therefore gives **N ≥ 19**, where N is the least number of plies within which Black can force a win. On the 15×15 board, **19 ≤ N ≤ 33**. The exact minimum remains open. Appendix D also gives a hand proof that White can prevent a five through ply 11.

Black opens at H8. The eight symmetries of the board divide White's 224 replies into 35 classes. Each class has a certificate in the GKPC v1.1 format that proves a win in at most 31 further plies. A certificate is a graph in which several lines of play may reach the same node. Every White reply is answered explicitly or covered by one of four rules.

## What is here

| Path | Contents |
|---|---|
| `certificates/classes/` | 35 class certificates, one for each class of White's first reply (151 MB in all) |
| `certificates/expected/` | Seven lines of checker output for each class certificate and for the empty-board certificate |
| [`lean/`](lean/README.md) | Lean 4 specification, checker, soundness proof, class proofs, main theorem, audits and offline reproduction script (Section 4) |
| `checkers/checker-c/` | C checker (one source file, standard library only) |
| `checkers/checker-py/` | Python 3 checker (one source file, standard library only) |
| `checkers/checker-3/` | Rust checker (standard library only), with its own test certificates and predicted outcomes |
| `tools/verify.py` | Checks file hashes, class roots and coverage, the 35 class certificates and the empty-board certificate with a conventional checker |
| `tools/whole_board.py` | Joins the 35 class certificates into the 157 MB empty-board certificate |
| `tools/class_roots.py` | Prints each class root and SHA-256. With `--all` it checks that the classes cover every first reply exactly once |
| `tools/gkpc_tool.py` | Encoder and decoder used by `whole_board.py` |
| [`docs/定理与引理.md`](docs/定理与引理.md) | Definitions, discharge rules, lemmas and soundness theorem (Chinese) |
| `docs/证书格式.md`, `docs/certificate-format.md` | Certificate specification in Chinese and English |
| [`docs/rule-map.md`](docs/rule-map.md) | Line references from the rules to the three conventional checkers |
| [`lower-bound/plane19/`](lower-bound/plane19/README.md) | Programs and sample outputs for N ≥ 19 on the infinite board (Section 6.4) |
| `lower-bound/lb19/` | Second computation of N ≥ 19 for the 15×15 board (Section 6.5) |
| `lower-bound/lb13.c` | Exhaustive check of the strategy for N ≥ 13 (Appendix D) |
| [`tests/`](tests/README.md) | Shared corpus of 1,301 certificates with expected outputs, a comparison script and tests of six deliberately broken checkers |
| [`records/`](records/README.md) | Class and empty-board runs, verification times, mutations, search CPU time, changed Black moves and lower-bound runs |
| [`records/plane19-verify/`](records/plane19-verify/) | Output and memory samples from the independent Rust verifier |
| [`records/katagomo-b24/`](records/katagomo-b24/README.md) | Single evaluations of the KataGomo network under different move limits, with script and raw data |
| `SHA256SUMS` | SHA-256 of every other file |

## Checking the proof

[VERIFY.md](VERIFY.md) gives both ways to check the upper bound. To reproduce the Lean proof on native Windows, follow [lean/README.md](lean/README.md). For a conventional check, run `python3 tools/verify.py` from the archive root with Python 3.8 or later, Cargo and a linker, or use `--checker c` with a C compiler. The test corpus and [lower-bound programs](lower-bound/README.md) run separately.

### What the proof depends on

The trusted base for the Lean proof of the upper bound has three layers (Section 4.3).

1. **Semantics.** Read the 53 lines of [`Spec.lean`](lean/Gomoku/Spec.lean) against the rules in Section 2. The specification must express the intended game and `Upper33` must mean `BW empty 33`.
2. **Logic.** Lean's kernel checks the proofs using the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
3. **Native computation.** Each of the 35 certificate evaluations by `native_decide` contributes one computation axiom. These results depend on the Lean compiler, its bundled C compiler and linker, the Lean runtime and native library primitives, and the hardware that ran them.

The alternative route uses the rules document and the conventional checkers in C, Python and Rust, without Lean (Section 4.5). It depends on the soundness argument, the implementation of the checker you run, its toolchain and the machine. All three checkers accepted the class certificates. C and Rust also checked the assembled empty-board certificate.

The lower bound N ≥ 19 depends on the mathematical reduction in Section 6 and the programs that decide the resulting finite statement. It has no Lean formalization. The search programs, the rv2 tree and the assembly scripts lie outside the trusted base.

## The rv2 tree

The search used the strategy tree published with [rv2](https://github.com/MaximRud/rv2). Its author published it without a licence. The archive omits the tree, and verification does not require it. The file `gomoku.json` used in the search had SHA-256 `aaae32144f8445d12ac643e2d42ee7448b0dc671bf3997ef286b1eb185b08afe`.

## Use of AI tools

The programs of this work, including the search programs, the checkers, the Lean formalization and the lower-bound programs, were written with the assistance of AI coding agents. AI tools were also used in reviewing an early version of the rules document and in translating the paper into Chinese. The author directed the work, fixed the rules and the checks, checked the results reported here and takes responsibility for the entire content.

## Licences

The [MIT licence](LICENSE) covers the code in `lean/`, `checkers/`, `tools/` and `lower-bound/`, as well as `tests/compare.py`, `tests/broken_checkers.py` and `records/katagomo-b24/run.py`. Certificates, expected outputs, records, test data and documents are released under [CC BY 4.0](LICENSE-data.md).

## Contact

Peixu Yan, School of Big Data, Jiangxi Institute of Fashion Technology, Nanchang, China. yan@xiaoker.cn
