# Records

Results behind the tables and figures of the paper. None of these files is needed to check the proof.

| File | Contents |
|---|---|
| `class-checks.json` | for each class: certificate hash, size, nodes, root bound, result, and the time each checker took |
| `empty-board.json` | the empty-board certificate built by `tools/whole_board.py`: hash, size, root bound, the position of each class inside it, and the C and Rust runs |
| `mutation-test.json` | the mutation test: 630 edited certificates of nine kinds, each edit, the hash of the edited file, and the exit status and output of each checker |
| `cpu-time.json` | CPU time of the search, per class and stage, and the machine |
| `changed-moves.json` | where the final certificates play a different Black move from the guiding strategy tree, per class and in total |

In `mutation-test.json` the edited files are identified by their SHA-256 and the edit that produced them; the original of the N15 group is `certificates/classes/N15.gkpc`. An accepted mutant is a valid certificate for the root and bound that the checker reports; see the paper for the breakdown.
