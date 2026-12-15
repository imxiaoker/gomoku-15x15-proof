# Records

These files document computations and experiments reported in Peixu Yan, *A Formally Verified Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies* (2026). The checkers run independently of these records. The Lean lower-bound records are in [`lean/LowerAudit/output/`](../lean/LowerAudit/output/README.md). The root `SHA256SUMS` lists every file here.

| Path | Contents |
|---|---|
| `class-checks.json` | Per-class certificate hash, size, nodes, root bound and verdict, with wall time, CPU time and peak memory for C and Rust and CPU time for Python |
| `empty-board.json` | Hash, size and root bound of the certificate built by `tools/whole_board.py`, the position of each class in it and the C and Rust runs |
| `mutation-test.json` | The edits, hashes, exit statuses and checker outputs for 630 mutations of nine kinds. Each kind includes 50 edits drawn from 46 leaf certificates (39 to 46 distinct ones) and 20 edits of N15 |
| `cpu-time.json` | Machine and search CPU time by class and stage, covering both the search that gave the bound 35 and the work to lower the class bounds of 33 to 31 |
| `changed-moves.json` | Positions and occurrences where the certificates choose a different Black move from the guiding tree, by class and in total |
| `lower-bound-19.json` | The three programs for N ≥ 19 on the 15×15 board (Section 6.5), with hashes, runtime or compiler, exit status, wall time, peak memory, JavaScript CPU time and main counts |
| [`plane19-verify/`](plane19-verify/) | Output (`run.out`) and Windows working-set samples (`mem.csv`) from the independent infinite-board verifier. See [the program notes](../lower-bound/plane19/README.md) for the checks and the memory counter |
| [`katagomo-b24/`](katagomo-b24/README.md) | Single forward passes of the KataGomo network on three positions, with raw values, policy probabilities and the Python script. These estimates play no part in the proof |
| `verify-run.json` | Elapsed time, CPU time and memory for a run of `tools/verify.py` with the Rust checker and four parallel jobs, including all processes |

In `mutation-test.json` each edited file is identified by its SHA-256 and the edit that produced it. The original of the N15 group is `certificates/classes/N15.gkpc`. An accepted mutant is a valid certificate for the root and bound that the checker reports. The paper gives the breakdown.
