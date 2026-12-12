# How to check the proof

Run the commands from the top of the repository in `bash` on Linux or macOS, or in Git Bash on Windows. They use `sha256sum` and `cmp`; where `sha256sum` is missing (as on some macOS systems), `shasum -a 256` does the same. Do not redirect checker output with `>` in Windows PowerShell 5.1: it re-encodes the output as UTF-16, and the comparison with the expected files then fails. Times are for one core of a recent desktop CPU.

## The upper bound in one command

```bash
python3 tools/verify.py
```

This builds the Rust checker if it is not built yet (with `--checker c` it compiles the C checker instead), then does steps 0 to 3 below: it checks `SHA256SUMS`, the roots of the class certificates and that they cover all of White's first moves, runs the checker on the 35 class certificates and compares each output with the expected one, builds the empty-board certificate, checks it, and prints the verdict read from the checker's own output. `--jobs 4` runs up to four checker processes at a time. With the Rust checker and `--jobs 4` the whole run, including building the checker, took 13 minutes in one run and 20 in another on an Intel Core Ultra 9 285H under Windows, with a peak of about 5.4 GB of memory committed by all its processes together in the first (`records/verify-run.json`); slower machines need proportionally more. It needs Python 3.8 or later and, for the default Rust checker, Cargo and a linker; with `--checker c` it needs a C compiler (`gcc` or `cc`) instead. With `--checker python` it stops after the class certificates, since the empty-board step is not practical with CPython. It works the same way on Windows (`python tools\verify.py`). It does not run the test corpus (step 4) or the lower-bound programs (step 5). The script implements none of the rules of the certificate and need not be trusted: besides running a checker and comparing outputs, it checks the file hashes and reads the roots of the class certificates. The steps below do the same by hand.

## 0. File integrity

```bash
sha256sum -c SHA256SUMS
```

Every line should end in `OK`. The `.gitattributes` file turns off Git's line-ending conversion for every file and marks the certificates as binary, so a checkout keeps every file byte for byte; the expected outputs end lines in LF only.

## 1. Build a checker

Any one checker is enough to check the upper bound, but the empty-board certificate of step 3 needs the C or Rust checker; running more than one guards against an error in a single implementation. Choose one and set `CHECK` to its command; the steps below use `$CHECK`.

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

All 35 should print `ok`: each output must be identical byte for byte to the expected one, whose last line is `ACCEPT root_bound=b` with b ≤ 31. Per class the Rust checker takes about 10–40 seconds, the C checker 1–4 minutes and the Python checker 1–3.5 hours on an Intel Core Ultra 9 285H; slower machines need proportionally more.

Then check what the certificates are about:

```bash
python3 tools/class_roots.py --all certificates/classes/*.gkpc
```

This prints one line per file and exits with status 0 only if every root is Black H8 plus one White stone, Black to move, and the 35 White stones cover all of White's first moves: the eight symmetries of the board fix H8, and the images of the 35 stones under them must cover each of the 224 empty cells, White's possible replies to H8, with no cell covered by two files. The last line says how many replies each class covers.

## 3. Build and check the empty-board certificate

```bash
python3 tools/whole_board.py empty-board.gkpc certificates/classes/*.gkpc
sha256sum empty-board.gkpc
```

The hash should be `69d4bb6a542f51789fbb139bf46636bbea988e53918635c5da15fcbd02836c0a` (157,296,171 bytes). The script is not trusted. It writes one new root node, Black H8, whose explicit table sends each of White's 224 replies to the class certificate of its class, followed by the nodes of the 35 classes with their references renumbered; it refuses inputs that do not cover all 224 replies exactly once. Whether the result proves anything is decided by the checker:

```bash
$CHECK empty-board.gkpc > out-empty.txt
cmp out-empty.txt certificates/expected/empty-board.txt && echo ok
```

The Rust checker needs about 10–20 minutes and 5 GB of memory (9 minutes on one performance core of an Intel Core Ultra 9 285H), the C checker about 1 hour and 1.1 GB. The Python checker is not practical on this file; use the C or Rust checker for this step.

An accepted certificate proves a win from its own root position. Line 3 of the output must therefore begin

```
root side=black black=0 white=0
```

that is, the root is the empty board with Black to move, and the last line must be `ACCEPT root_bound=33`. Together with the soundness theorem of the rules document this is the theorem N ≤ 33.

## 4. Test corpus (optional)

```bash
python3 tests/compare.py --set all -- $CHECK
```

This runs the checker on 1,301 certificates (1,051 generated cases and 250 certificates from real runs) and compares with the expected outputs; see `tests/README.md`.

`python3 tests/broken_checkers.py` runs six deliberately broken copies of the Python checker on the generated cases and checks that each is caught by at least one of them (a few minutes).

## 5. Lower bounds (optional)

These programs check the lower bounds of the paper, not the certificates; `tools/verify.py` does not run them. See `lower-bound/README.md` for details.

**N ≥ 13.** With a compiler that supports OpenMP (without `-fopenmp` the program runs on one core):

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

**N ≥ 19.** With a recent Node.js and a Rust compiler:

```bash
cd lower-bound/lb19
node lb19_check.js
node lb19_crosscheck.js
rustc -O lb19_verify.rs -o lb19_verify
./lb19_verify
```

The three programs end with `PASS: White can prevent Black from winning with nine stones. N >= 19.`, with a record containing `PASS: the alternate construction and all seven adjacent replies passed.`, and with `PASS: N >= 19`. Each takes well under a minute. `./lb19_verify --white-passes-first` is a control in which White's first move is a pass; it ends with a line starting `FAIL:` and exit status 1.
