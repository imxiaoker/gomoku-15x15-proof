# Black wins 15×15 freestyle Gomoku within 33 plies

[Upper.lean](Upper.lean) proves `theorem upper33 : Gomoku.Upper33`. In the
[frozen specification](Gomoku/Spec.lean), `Upper33` means `BW empty 33`.
Black opens at H8. The eight board symmetries group the 224 legal first
replies into 35 classes. Each class leaves Black a win in at most 31 more
plies. The winning move counts, so Black wins by the 17th black stone at
the latest. The exact minimum and the paper's lower bound are outside this
theorem.

Both players win with five or more in a row. There are no forbidden moves
or passes. A full board with no five is a draw. Check the 53 lines of
`Gomoku/Spec.lean` against these rules. Its SHA-256 is

```text
4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec
```

## Run from the unpacked data package

Use **native Windows**, PowerShell and **64-bit CPython**. Install the
Windows release of **Lean 4.36.0** with elan before going offline. The
tested versions were CPython 3.12.10 and elan 4.5.0. The toolchain includes
Lake, the C compiler and the linker. The scripts use only the Python
standard library and Lean's own libraries. There is no Mathlib dependency.
Git is optional.

If the pinned toolchain is missing, the one-time installation command
requires network access. Skip this command if it is already installed.

```powershell
elan toolchain install leanprover/lean4:v4.36.0
```

For a custom elan home, set `ELAN_HOME` to the directory containing
`toolchains`. The script runs the installed binaries directly, checks the
Windows release against commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and disables Lake cache downloads. A missing installation causes a local
error. No network access is needed for reproduction.

Keep `lean/` and `certificates/` together under the package root. Use a
short local path. Start PowerShell **in `lean/`** and run

```powershell
python tools/reproduce.py
```

This copies the source into a new sibling directory, prints its location
and runs the full build there. It leaves the unpacked files unchanged.
To choose another location, add `--out` followed by a **new** directory
outside the source tree. For a separately located package, add
`--source` followed by the directory **containing** `certificates/`.
Both paths are resolved before the build changes directories.

The script reads `../certificates/classes/<class>.gkpc` relative to the
original `lean/`. It checks all 35 files against
[certificates.sha256](certificates.sha256) before copying them to `data/`
in the build directory. It verifies the copied bytes again. These hashes
match the v2.0 certificates at commit
`39683877a6f0db329cc1e196b343fed2ea632c82`. The root release manifest,
checker outputs and a Git checkout are unnecessary. Preserve LF line
endings in the sources and manifest.

### Check the workflow with one class

```powershell
python tools/reproduce.py --flow-check
```

This uses the same fresh export, source scan, specification check, 35 input
checks and dependency build. It compiles just the N15 class and audits
both `Classes.N15.checked` and `Classes.N15.bound`. Each must have precisely
`propext`, `Classical.choice`, `Quot.sound` and
`Classes.N15.checked._native.native_decide.ax_1` as dependencies. The
last line on success is

```text
Flow check passed. All 35 inputs verified. Only N15 built and audited.
```

This check stops before the other 34 classes and `upper33`. Use a new
directory for a full run.

### Reproduce the full build step by step

From `lean/`, run the following commands one at a time. Continue only
after the previous command succeeds. The example keeps the new build
beside `lean/` so the default input path still works.

```powershell
python tools/reproduce.py --step export --out ../lean-work
Set-Location ../lean-work
python tools/reproduce.py --step base
python tools/reproduce.py --step classes --jobs 10
python tools/reproduce.py --step finish
```

| Step | Work done |
| --- | --- |
| `export` | Copy the local sources, fixtures, documentation and reference records. Exclude Git metadata, `.lake/`, staged data, previous runs and build products. Only `--git-archive` selects a Git export of committed HEAD. |
| `base` | Check the source and inputs, precompile dependencies and compile `ClassAudit.lean`. For a build elsewhere, pass `--source` here with the package root. |
| `classes` | Build every class from scratch and audit N15 and H9 separately. Historical measurements guide scheduling only. |
| `finish` | Check freshness, build `Upper`, audit the project, print the axioms and compare all 35 embedded constants byte for byte with the verified inputs. |

The scheduler caps concurrency at `--jobs` (1 to 10), leaves four logical
processors free and budgets half the initially available RAM for workers.
It needs at least five logical processors for the batch and headroom above
4 GiB of available RAM. It stops dispatch on a memory alert or a projected
class cost above 50 CPU hours. Reduce `--jobs` for a lighter load.
New logs, timing records and per-class results go to `measure/runs/` in
the build directory. A fresh directory matters because incremental builds
may miss changes to files read by the embedding code.

## What the result depends on

* The reader checks that `Spec.lean` expresses the intended game and bound.
  The Lean kernel checks the proofs. The three standard axioms are listed
  below.
* Only the 35 `native_decide` evaluations additionally rely on the Lean
  compiler, its bundled C compiler and linker, the Lean runtime, natively
  implemented standard-library primitives (including `@[extern]` and
  `@[implemented_by]`), and the hardware executing them. Each result enters
  the proof as a separate computation axiom.
* The checker reads the position, side to move and bound from the embedded
  bytes. The proof uses its soundness theorem and symmetry reduction.
  Filenames, hashes, search programs, conventional checkers and timing
  records play no logical role.

[AUDIT.md](AUDIT.md) gives the clean-build transcripts and a map from the
English v2.1 paper to the Lean declarations.

## Full-build measurements

These historical measurements come from the **stage 5 clean Windows
rebuild**, archived at `stage6-done`. The earlier workflow included a Git
export and certificate download. The figures have not been remeasured for
the offline workflow. The machine had an Intel Core Ultra 9 285H with
16 logical processors and ran up to ten class jobs concurrently.

| Quantity | Measured value | Record |
| --- | ---: | --- |
| Entire command, including preparation, audits and readback | 5,179.880 s wall time (1 h 26 min 20 s) | [Build](measure/stage5/clean/build.json) |
| CPU time summed over 35 class builds and their descendants | 42,918.391 s (11.922 CPU hours) | [Class builds](measure/stage5/clean/classes.json) |
| Largest single-process peak working set in those builds | 891,166,720 bytes (849.88 MiB, 891.2 MB) | [Class builds](measure/stage5/clean/classes.json) |
| Largest sampled sum of active worker and child process peaks | 11.48 GiB | [Scheduler](measure/stage5/clean/resources.json) |

The [stage 6 recheck](measure/stage6/readme.json) used existing artifacts.
Its five commands took 14.384 s in total and reproduced the clean audit
outputs after line-ending normalization. [Measurement notes](measure/README.md)
explain the counters.

## Expected output of the full run

A successful command exits with code zero. Look for these lines in the log.

```text
Project theorems checked: 786 (699 in Gomoku). Computation dependencies: 35.
upper33 OK. All 35 distinct literals agree with Gomoku.reps.
All 35 byte comparisons and dependency checks passed.
```

The complete `#print axioms upper33` output follows.

```text
'upper33' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Classes.H10.checked._native.native_decide.ax_1,
 Classes.H11.checked._native.native_decide.ax_1,
 Classes.H12.checked._native.native_decide.ax_1,
 Classes.H13.checked._native.native_decide.ax_1,
 Classes.H14.checked._native.native_decide.ax_1,
 Classes.H15.checked._native.native_decide.ax_1,
 Classes.H9.checked._native.native_decide.ax_1,
 Classes.I10.checked._native.native_decide.ax_1,
 Classes.I11.checked._native.native_decide.ax_1,
 Classes.I12.checked._native.native_decide.ax_1,
 Classes.I13.checked._native.native_decide.ax_1,
 Classes.I14.checked._native.native_decide.ax_1,
 Classes.I15.checked._native.native_decide.ax_1,
 Classes.I9.checked._native.native_decide.ax_1,
 Classes.J10.checked._native.native_decide.ax_1,
 Classes.J11.checked._native.native_decide.ax_1,
 Classes.J12.checked._native.native_decide.ax_1,
 Classes.J13.checked._native.native_decide.ax_1,
 Classes.J14.checked._native.native_decide.ax_1,
 Classes.J15.checked._native.native_decide.ax_1,
 Classes.K11.checked._native.native_decide.ax_1,
 Classes.K12.checked._native.native_decide.ax_1,
 Classes.K13.checked._native.native_decide.ax_1,
 Classes.K14.checked._native.native_decide.ax_1,
 Classes.K15.checked._native.native_decide.ax_1,
 Classes.L12.checked._native.native_decide.ax_1,
 Classes.L13.checked._native.native_decide.ax_1,
 Classes.L14.checked._native.native_decide.ax_1,
 Classes.L15.checked._native.native_decide.ax_1,
 Classes.M13.checked._native.native_decide.ax_1,
 Classes.M14.checked._native.native_decide.ax_1,
 Classes.M15.checked._native.native_decide.ax_1,
 Classes.N14.checked._native.native_decide.ax_1,
 Classes.N15.checked._native.native_decide.ax_1,
 Classes.O15.checked._native.native_decide.ax_1]
```
