# Records

Results behind the tables and figures of the paper. None of these files is needed by the checkers; like every file, they are listed in `SHA256SUMS`.

| File | Contents |
|---|---|
| `class-checks.json` | for each class: certificate hash, size, nodes, root bound, result, the wall-clock time, CPU time and peak memory of the C and Rust checkers on one machine, and the CPU time of the Python checker |
| `empty-board.json` | the empty-board certificate built by `tools/whole_board.py`: hash, size, root bound, the position of each class inside it, and the C and Rust runs |
| `mutation-test.json` | the mutation test: 630 edited certificates of nine kinds (per kind, 50 drawn from a pool of 46 leaf certificates, 39 to 46 distinct ones, and 20 of N15), each edit, the hash of the edited file, and the exit status and output of each checker |
| `cpu-time.json` | CPU time of the search, per class and stage, and the machine: the first search, which gave the bound 35, and the later search that lowered the classes with bound 33 to 31 |
| `changed-moves.json` | where the final certificates play a different Black move from the guiding strategy tree, per class and in total: the positions, and the occurrences at which a different move is chosen |
| `lower-bound-19.json` | the runs of the three programs for N ≥ 19 on one machine: program hashes, runtime or compiler, exit status, wall-clock time, peak memory, the CPU time of the JavaScript runs, and the main counts they print |
| `verify-run.json` | one run of `tools/verify.py` with the Rust checker and four parallel jobs: time, CPU time and memory of all its processes |

In `mutation-test.json` the edited files are identified by their SHA-256 and the edit that produced them; the original of the N15 group is `certificates/classes/N15.gkpc`. An accepted mutant is a valid certificate for the root and bound that the checker reports; see the paper for the breakdown.
