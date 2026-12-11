# Lower bound N ≥ 13: exhaustive check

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
