# Lower bounds

The section numbers refer to Peixu Yan, *A Formally Verified Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies* (2026).

Let N be the least number of plies within which Black can force five in a row on the 15×15 board. The [Lean proof of N ≥ 19](../lean/README.md#lower-bound-and-joint-theorem) is in `lean/` (Section 6.6). It covers every subset of ℤ², the full plane and Maker–Breaker play. The programs here cross-check the computations in Sections 6.4 and 6.5. Within each group the programs share the same mathematical reduction, so agreement among them does not test that reduction. The Lean proof in Section 6.6 checks the reduction for the infinite board. The reduction in Section 6.5 has not been formalized. The Lean build uses none of these programs' output. Appendix D gives a hand proof of N ≥ 13.

## N ≥ 19 on the infinite board and its subsets

In the auxiliary game, White may pass and White's own fives do not count. Sections 6.1–6.3 reduce the question of stopping Black through the ninth black stone to a finite computation. The [plane19 programs](plane19/README.md) carry out and check this computation (Section 6.4). The argument applies to every subset of the infinite square lattice, including the 15×15 board.

## N ≥ 13 by exhaustive check of the hand proof (Appendix D)

The hand proof shows that White can prevent Black from making five within 11 plies (Black's first six stones). The program `lb13.c` checks this strategy exhaustively.

* Black's first stone ranges over 36 representatives up to symmetry. For the other points White uses the corresponding transformed strategy. Black's second to fourth stones range over all legal points. White follows the strategy at plies 2, 4, 6 and 8.
* After ply 8 the program decides whether Black can complete five within plies 9–11. Black must have a five point, or a move after which White has no five point and Black has at least two. This test agreed with brute-force search on all 269 × 36 sampled positions and the 62 positions won by Black in a control run.
* It also checks that every move of the strategy is legal and the claim of the paper that all candidate windows share the same three black stones.

Run these commands from this folder with an OpenMP compiler. Omit `-fopenmp` to run on one core.

```bash
gcc -std=gnu11 -O2 -fopenmp -o lb13 lb13.c
./lb13 0        # the strategy of the paper
./lb13 1        # White plays arbitrary stones at plies 4, 6 and 8 in this control
```

The run of `./lb13 0` takes about 100 seconds on four cores or 8 minutes on one. Expect the following output.

```
positions after ply 8: 388547172
Black wins by ply 11: 0
strategy violations: 0
```

For the control, `./lb13 1 35` (only Black's first stone at H8) reports 55,944 positions in which Black completes five by ply 11, which shows that the decision procedure finds wins. The program exits with status 1 whenever it finds a Black win or a strategy violation, so the control runs end with status 1.

## N ≥ 19 by a second computation on the 15×15 board

Section 6.5 of the paper proves that on the 15×15 board White can keep Black from completing five with any of its first nine stones, that is, up to ply 17, so N ≥ 19. White's moves 6 to 8 are replaced by finitely many requirements on the position after White's fifth move, and the first five moves are decided exhaustively. This computation is part of the second, unformalized proof in Section 6.5 and produces no certificate. The Lean proof does not use it. The three programs below need no input files or third-party packages. The second JavaScript program constructs smaller requirement families. Its agreement with the others concerns the counts of failing sets.

| File | Contents |
|---|---|
| `lb19/lb19_check.js` | the main program (JavaScript) |
| `lb19/lb19_crosscheck.js` | A second JavaScript construction of the requirements after White's sixth and fifth moves. It shares its opening code with the main program |
| `lb19/lb19_verify.rs` | an implementation in Rust, written from a description of the argument without access to the JavaScript programs (standard library only) |

In `lb19`, use a recent Node.js and a Rust compiler.

```bash
node lb19_check.js
node lb19_crosscheck.js
rustc -O lb19_verify.rs -o lb19_verify
./lb19_verify
./lb19_verify --white-passes-first
```

The final lines of `lb19_check.js` should match the extract below. The omitted lines give White's first and second moves for Black's first stone at (0,0).

```
W5 tested, retained, retained up to translation 266262 32228 255759
W4 parents and retained (D4 / translation) 22155 175262 1718 13072
W3 parents and retained (D4 / translation) 1047 8036 34 214
W2 parents and retained (D4 / translation) 12 34 2 4
...
W1 parents and retained (D4 / translation) 1 1 0 0
PASS: White can prevent Black from winning with nine stones. N >= 19.
```

“Retained” counts the sets of black stones for which White needs help from earlier white stones (the failing sets of Table 4), up to translation and the eight symmetries and up to translation only. Some versions of Node.js display zero coordinates as `-0`. That difference affects only the printed output.

`lb19_crosscheck.js` starts each record with the elapsed seconds. The last record contains `PASS: the alternate construction and all seven adjacent replies passed.` The line `also test doubling the exceptional move false` concerns an additional White move outside the proof.

`lb19_verify` ends with `PASS: N >= 19` and exit status 0. Its tables give the same numbers of requirements as the paper (2,460, 60,156 and 815,736 up to translation for the families after White's seventh, sixth and fifth moves) and the same numbers of failing sets at every level. With `--white-passes-first`, White must pass on the first move. The program then ends with a line starting `FAIL: with --white-passes-first` and exit status 1. This shows that the program can report a failure.

Each program took well under a minute on the machine described in [the run record](../records/lower-bound-19.json). The record gives running times and peak memory.
