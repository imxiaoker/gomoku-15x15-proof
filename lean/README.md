# Freestyle Gomoku in Lean 4 — 19 ≤ N ≤ 33 on the 15×15 board

[Upper.lean](Upper.lean) proves `theorem upper33 : Gomoku.Upper33`. In the
[frozen specification](Gomoku/Spec.lean), `Upper33` means `BW empty 33`.
Black opens at H8. The eight board symmetries group the 224 legal first
replies into 35 classes. Each class leaves Black a win in at most 31 more
plies. The winning move counts, so Black wins by the 17th black stone at
the latest. Here N is the least number of plies in which Black can force
a win from the empty 15×15 board. The exact value of N remains open.

Both players win with five or more in a row. There are no forbidden moves
or passes. A full board with no five is a draw. Check the 53 lines of
`Gomoku/Spec.lean` against these rules. Its SHA-256 is

```text
4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec
```

## Lower bound and joint theorem

White can keep Black from completing five with the first nine black stones
on **any subset of ℤ²**, including the whole plane. Even in Maker–Breaker
play White can do this without counting a white five as a win. Both players
must move when a vacant point exists. A full board with no winner is a draw.
The joint theorem concerns ordinary play on the 15×15 board. These results
give neither a Maker–Breaker upper bound on larger boards nor a lower bound
above 19.

Read both rule files. The SHA-256 digests refer to the distributed bytes.

| File | Lines | SHA-256 |
| --- | ---: | --- |
| [Gomoku/Spec.lean](Gomoku/Spec.lean) | 53 | `4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec` |
| [Lower19/BoardSpec.lean](Lower19/BoardSpec.lean) | 58 | `efa90b23aca5f091f14cfdd326e42fed8ec2483d2e297c1374d43502c53a4493` |

The first specification uses cells. The second takes a board predicate
`B : Int × Int → Prop` and finite disjoint stone sets. The map
`LB.cellPt (r, c) = (c, -r)` identifies the 15×15 board with
`[0,14] × [-14,0]`. [Square15](Lower19/Square15.lean) proves that the
two ordinary games agree for every ply budget.

The following types expand the abbreviations in
[Lower19Spec](Lower19/Lower19Spec.lean) and use `open Lower19`.

```lean
lower19       : ¬ Gomoku.BW Gomoku.empty 18
lower19_all   : ∀ d : Nat, d ≤ 18 → ¬ Gomoku.BW Gomoku.empty d
lower19_mb    : ∀ B, ¬ BWMB B (empty B) 18
lower19_board : ∀ B, ¬ BWB B (empty B) 18
lower19_plane : ¬ BWB (fun _ => True) (empty (fun _ => True)) 18
bounds19_33   : (∀ d : Nat, d ≤ 18 → ¬ Gomoku.BW Gomoku.empty d) ∧
                Gomoku.BW Gomoku.empty 33
Lower19.Square15.empty_iff (d : Nat) :
  BWB square15 (empty square15) d ↔ Gomoku.BW Gomoku.empty d
```

All seven use the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. Their additional dependencies are as follows.

| Theorems | Computation axioms |
| --- | --- |
| [lower19, lower19_all](Lower19/Result19.lean), [lower19_mb, lower19_board, lower19_plane](Lower19/BoardResult.lean) | Just `Lower19.checked._native.native_decide.ax_1` for `LB.check19 LB.table3 = true` |
| `Lower19.Square15.empty_iff` | None |
| [upper33](Upper.lean) | One for each of the 35 class certificates |
| [bounds19_33](Bounds19/Joint.lean) | All 36 distinct computation axioms |

The native evaluation took **436.5 seconds** (437 seconds in the paper).
The Lean process compiling `Lower19.Result19` reached a peak working set of
**1.73 GB** (1,731,735,552 bytes), with 1 GB = 10⁹ bytes. The measurements
used an Intel Core Ultra 9 285H with 64 GiB RAM, Windows 10 x64 and Lean
4.36.0. A full run also compiles dependencies and audits the proofs. The
native computation relies on the same compiler, runtime and hardware as
the upper-bound evaluations.

### Reproduce the lower bound

Use the installed toolchain described below. In PowerShell, start in
`lean/` and choose a **new** output directory outside the package.

```powershell
python -B tools/reproduce_lower.py --out ../../lower-build
```

This offline command copies the sources without certificates, runs
[the source scan](LowerAudit/scan.py), builds `+Lower19.Result19`,
`+Lower19.BoardResult` and `+Lower19.Square15` and runs
[Audit19](LowerAudit/Audit19.lean) and [AuditBoard](LowerAudit/AuditBoard.lean).
The lower bound uses one native evaluation. Logs and resource counters are
in `measure/runs/` under the output directory. Add `--replay` to run
`leanchecker --fresh -v Lower19.BoardResult` and
`leanchecker --fresh -v Lower19.Square15` separately. The second command
checks the equivalence of the two specifications on the 15×15 board.
See [the recorded audits and replay measurements](LowerAudit/output/README.md).

### Check the joint theorem

With the lower build above and a completed upper build (including
`Upper.olean` and `ClassAudit.olean`), run from `lean/`. Supply the upper
build root, which contains `.lake/`.

```powershell
python -B tools/reproduce_lower.py --out ../../lower-build --joint ../../upper-build --replay
```

This compiles [Joint](Bounds19/Joint.lean), runs
[AuditJoint](LowerAudit/AuditJoint.lean) and replays `Bounds19.Joint`
with `leanchecker --fresh`. It reuses both sets of computation results.

## Offline setup and upper-bound reproduction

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

For the upper bound, keep `lean/` and `certificates/` together under the
package root. Start in `lean/`. The first command after setting `$package`
copies just the upper project into a new directory so its own source scan
sees exactly the 35 class evaluations. The next command builds there.

```powershell
$package = (Resolve-Path ..).Path
python -B tools/reproduce_lower.py --prepare-upper --out ../../upper-build
Set-Location ../../upper-build
python -B tools/reproduce.py --step all --source $package
```

The build checks the 35 files in `certificates/classes/` against
[certificates.sha256](certificates.sha256), copies them to `data/` and
verifies the copied bytes again. Preserve LF line endings in sources and
manifests. The unpacked package stays unchanged.

### Check the workflow with one class

For a separate test, start in `lean/`.

```powershell
$package = (Resolve-Path ..).Path
python -B tools/reproduce_lower.py --prepare-upper --out ../../upper-test
Set-Location ../../upper-test
python -B tools/reproduce.py --step all --source $package --flow-check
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

From `lean/`, run the following commands one at a time in a fresh
directory. Continue only after the previous command succeeds.

```powershell
$package = (Resolve-Path ..).Path
python -B tools/reproduce_lower.py --prepare-upper --out ../../upper-build
Set-Location ../../upper-build
python -B tools/reproduce.py --step base --source $package
python -B tools/reproduce.py --step classes --jobs 10
python -B tools/reproduce.py --step finish
```

| Step | Work done |
| --- | --- |
| `--prepare-upper` | Export and scan the upper project. |
| `base` | Check the source and inputs, precompile dependencies and compile `ClassAudit.lean`. |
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

## What the upper bound depends on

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
English v2.2 paper to the Lean declarations.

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
