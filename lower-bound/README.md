# Lower bounds

The paper proves two lower bounds on N, the least number of plies within which Black can force five in a row (Section 8). This folder holds the programs behind them.

## N ≥ 13: exhaustive check of the hand proof

The paper gives a White strategy and proves by hand that Black cannot make five within 11 plies (Black's first six stones) against it. `lb13.c` checks this exhaustively:

* Black's first stone ranges over 36 representatives up to symmetry (for the other points White uses the same strategy transformed); Black's second to fourth stones range over all legal points; White's stones at plies 2, 4, 6 and 8 follow the strategy of the paper.
* After ply 8 the program decides exactly whether Black can complete five within plies 9–11: Black has a five point, or Black has a move after which White has no five point and Black has at least two. This decision was compared with a brute-force search on 269 × 36 sampled positions (and 62 positions won by Black in the control run); all agreed.
* It also checks that every move of the strategy is legal and the claim of the paper that all candidate windows share the same three black stones.

From this folder (with a compiler that supports OpenMP; without `-fopenmp` the program runs on one core):

```bash
gcc -std=gnu11 -O2 -fopenmp -o lb13 lb13.c
./lb13 0        # the strategy of the paper
./lb13 1        # control: White plays arbitrary stones at plies 4, 6 and 8; Black wins appear
```

Expected output of `./lb13 0` (about 100 seconds on four cores, 8 minutes on one):

```
positions after ply 8: 388547172
Black wins by ply 11: 0
strategy violations: 0
```

For the control, `./lb13 1 35` (only Black's first stone at H8) reports 55,944 positions in which Black completes five by ply 11, which shows that the decision procedure finds wins. The program exits with status 1 whenever it finds a Black win or a strategy violation, so the control runs end with status 1.

## N ≥ 19: computer-assisted proof

Section 8.2 of the paper proves that on the 15×15 board White can keep Black from completing five with any of its first nine stones, that is, up to ply 17, so N ≥ 19. White's moves 6 to 8 are replaced by finitely many requirements on the position after White's fifth move, and the first five moves are decided exhaustively. The computation is part of the proof; there is no certificate. Three programs carry it out, none needs input, data files or third-party packages:

| File | Contents |
|---|---|
| `lb19/lb19_check.js` | the main program (JavaScript) |
| `lb19/lb19_crosscheck.js` | a second construction of the requirements after White's sixth and fifth moves (JavaScript); its code for the opening levels is that of the main program |
| `lb19/lb19_verify.rs` | an implementation in Rust, written from a description of the argument without access to the JavaScript programs (standard library only) |

From the folder `lb19`, with a recent Node.js and a Rust compiler:

```bash
node lb19_check.js
node lb19_crosscheck.js
rustc -O lb19_verify.rs -o lb19_verify
./lb19_verify
./lb19_verify --white-passes-first
```

`lb19_check.js` ends with these lines; the lines in between give White's first move and the second moves for Black's first stone at (0,0):

```
W5 tested, retained, retained up to translation 266262 32228 255759
W4 parents and retained (D4 / translation) 22155 175262 1718 13072
W3 parents and retained (D4 / translation) 1047 8036 34 214
W2 parents and retained (D4 / translation) 12 34 2 4
...
W1 parents and retained (D4 / translation) 1 1 0 0
PASS: White can prevent Black from winning with nine stones. N >= 19.
```

"Retained" counts the sets of black stones for which White needs help from earlier white stones (the failing sets of the paper, Table 2), up to translation and the eight symmetries and up to translation only. Some versions of Node.js print `-0` for a zero coordinate in the opening lines; this is only a difference in printing.

`lb19_crosscheck.js` prints each record with the elapsed seconds first; its last record contains `PASS: the alternate construction and all seven adjacent replies passed.` The line `also test doubling the exceptional move false` tests an additional alternative White move, not one the proof uses.

`lb19_verify` ends with `PASS: N >= 19` and exit status 0. Its tables give the same numbers of requirements as the paper (2,460, 60,156 and 815,736 up to translation for the families after White's seventh, sixth and fifth moves) and the same failing sets at every level. With `--white-passes-first`, White's first move is forced to be a pass; the program then ends with a line starting `FAIL: with --white-passes-first` and exit status 1, which shows that it can report a failure.

Running times and memory on one machine are in `records/lower-bound-19.json`; each program takes well under a minute.
