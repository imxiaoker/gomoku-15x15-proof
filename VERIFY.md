# How to check the proof

Run the commands from the top of the repository in `bash` on Linux or macOS, or in Git Bash on Windows. They use `sha256sum` and `cmp`; where `sha256sum` is missing (as on some macOS systems), `shasum -a 256` does the same. Do not redirect checker output with `>` in Windows PowerShell 5.1: it re-encodes the output as UTF-16, and the comparison with the expected files then fails. Times are for one core of a recent desktop CPU.

## 0. File integrity

```bash
sha256sum -c SHA256SUMS
```

Every line should end in `OK`. The `.gitattributes` file turns off Git's line-ending conversion for every file and marks the certificates as binary, so a checkout keeps every file byte for byte; the expected outputs end lines in LF only.

## 1. Build a checker

Any one checker is enough to check the proof; running more than one guards against an error in a single implementation. Choose one and set `CHECK` to its command; the steps below use `$CHECK`.

C (single file; `-std=gnu11` is needed only by old versions of GCC):

```bash
gcc -std=gnu11 -O2 -o gkpc_check checkers/checker-c/gkpc_check.c
CHECK=./gkpc_check
```

Rust:

```bash
(cd checkers/checker-3 && cargo build --release --offline --locked)
CHECK=checkers/checker-3/target/release/gkpc-check3
```

Python 3 (tested with 3.12 and 3.13), no build step:

```bash
CHECK="python3 checkers/checker-py/gkpc_check.py"
```

Each checker prints seven lines on standard output for an accepted certificate, and exits with status 0 (accepted), 1 (rejected) or 2 (cannot read the file). The format of the output is in section 7 of `docs/certificate-format.md`.

## 2. Check the 35 class certificates

```bash
for f in certificates/classes/*.gkpc; do
  c=$(basename "$f" .gkpc)
  $CHECK "$f" > "out-$c.txt"
  cmp "out-$c.txt" "certificates/expected/$c.txt" && echo "$c ok"
done
```

All 35 should print `ok`: each output must be identical byte for byte to the expected one, whose last line is `ACCEPT root_bound=b` with b ≤ 33. Per class the Rust checker takes under 2 minutes, the C checker about 1–20 minutes and the Python checker 1–4 hours.

Then check what the certificates are about:

```bash
python3 tools/class_roots.py certificates/classes/*.gkpc
```

This prints one line per file and exits with status 0 only if every root is Black H8 plus one White stone, Black to move. The 35 White stones are the representatives of the 35 classes of White's first move, the reply to H8, under the eight symmetries of the board, which fix H8.

## 3. Build and check the empty-board certificate

```bash
python3 tools/whole_board.py empty-board.gkpc certificates/classes/*.gkpc
sha256sum empty-board.gkpc
```

The hash should be `dddbbb223fd884f803a05a79b10014fab9f1a04138f743f77731ff1617a1f9c9` (155,421,676 bytes). The script is not trusted. It writes one new root node, Black H8, whose explicit table sends each of White's 224 replies to the class certificate of its class, followed by the nodes of the 35 classes with their references renumbered; it refuses inputs that do not cover all 224 replies exactly once. Whether the result proves anything is decided by the checker:

```bash
$CHECK empty-board.gkpc > out-empty.txt
cmp out-empty.txt certificates/expected/empty-board.txt && echo ok
```

The Rust checker needs about 20 minutes and 5 GB of memory, the C checker about 1–1.5 hours. The Python checker is not practical on this file; use the C or Rust checker for this step.

An accepted certificate proves a win from its own root position. Line 3 of the output must therefore begin

```
root side=black black=0 white=0
```

that is, the root is the empty board with Black to move, and the last line must be `ACCEPT root_bound=35`. Together with the soundness theorem of the rules document this is the theorem N ≤ 35.

## 4. Test corpus (optional)

```bash
python3 tests/compare.py --set all -- $CHECK
```

This runs the checker on 1,301 certificates (1,051 generated cases and 250 certificates from real runs) and compares with the expected outputs; see `tests/README.md`.

## 5. Lower bound (optional)

With a compiler that supports OpenMP (without `-fopenmp` the program runs on one core):

```bash
gcc -std=gnu11 -O2 -fopenmp -o lb13 lower-bound/lb13.c
./lb13 0
```

The last three lines should read

```
positions after ply 8: 388547172
Black wins by ply 11: 0
strategy violations: 0
```

The run takes about 100 seconds on four cores and 8 minutes on one. `./lb13 1` is a control in which White plays without the strategy; it reports Black wins.
