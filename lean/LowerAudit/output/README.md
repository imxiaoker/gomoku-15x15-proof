# Lower-bound and joint proof records

The measurements used an Intel Core Ultra 9 285H, Windows 10 x64, 64 GiB
of RAM and Lean 4.36.0. A working set is measured in bytes. The paper uses
1 GB = 10⁹ bytes. Wall time and process CPU time are in seconds.

## Reproducing the audits

Start in `lean/` with the installed toolchain. Choose a new lower build
directory and supply a complete upper build for the joint command. See
[the build instructions](../../README.md#lower-bound-and-joint-theorem).
Each command writes logs and counters under `measure/runs/` in the lower
build directory.

```powershell
python -B tools/reproduce_lower.py --out ../../lower-build --replay
python -B tools/reproduce_lower.py --out ../../lower-build --joint ../../upper-build --replay
```

The commands below identify the individual checks. Run them at the build
root with `LEAN_PATH` pointing to `LowerBuild/.lake/build/lib/lean` followed
by `.lake/build/lib/lean`. For the joint audit and replay, use the complete
upper build's library as the second directory. The reproduction script
sets these paths and creates the output directories.

| Record | Command and interpretation |
| --- | --- |
| [audit19.txt](audit19.txt) | `lean -o LowerBuild/.lake/build/lib/lean/LowerAudit/Audit19.olean LowerAudit/Audit19.lean` checks the exact lower computation statement, project dependencies and the axioms of `lower19` and `lower19_all`. |
| [board.txt](board.txt) | `lean LowerAudit/AuditBoard.lean` checks the arbitrary-board theorem statements, all declarations in the four board modules and the dependencies of the square-board equivalence. |
| [auditJoint.txt](auditJoint.txt) | After `lean -o LowerBuild/.lake/build/lib/lean/Bounds19/Joint.olean Bounds19/Joint.lean`, run `lean LowerAudit/AuditJoint.lean`. It checks the joint conclusion and the 36 distinct computation axioms, one for the defence and 35 for the upper bound. |
| [scan.txt](scan.txt) | `python -B LowerAudit/scan.py` on the 135-file source set for the 15×15 result and joint theorem. This count excludes the four board modules and `LowerAudit/AuditBoard.lean`. |
| [board-scan.txt](board-scan.txt) | `Get-FileHash Lower19/BoardSpec.lean -Algorithm SHA256` supplies the first digest. `python -B LowerAudit/scan.py` scans the full 140-file source set. Both scans find 36 native calls and check the same locked upper sources and entry files. |
| [fresh-board.txt](fresh-board.txt) | `leanchecker --fresh -v Lower19.BoardResult` replays the arbitrary-board results. |
| [fresh-square15.txt](fresh-square15.txt) | `leanchecker --fresh -v Lower19.Square15` separately replays the equivalence of the two rule specifications on the 15×15 square. |
| [fresh-joint.txt](fresh-joint.txt) | `leanchecker --fresh -v Bounds19.Joint` replays the joint proof using both sets of compiled modules. |
| [joint-upper.txt](joint-upper.txt) | `lean --run tools/ReadEmbedded.lean readback` exports the 35 certificate constants from the recorded upper build. The file gives the build provenance, the original output, the SHA-256 check against `certificates.sha256` and the byte comparison with the distributed certificates. |

Each fresh replay record includes the command, exit code, wall time, peak
working set and original output. Kernel replay checks proofs relative to
their axioms. It does not repeat the native evaluations.

## Resource measurements

[resources.json](resources.json) collects Windows process counters for
the commands above. The `checks` entries `audit19`, `auditJoint`, `joint` and
`replay*` refer to the corresponding audit, compilation and replay commands.
`upperAudit` measures `lean tools/AuditUpper.lean` with the upper library.
`sequentialTypeChecks` groups individual `lean -o` module compilations.
Each group reports elapsed time and the largest process peak working set.

```powershell
lake -d LowerBuild --no-cache -R build +Lower19.Result19
```

For this command `lakeResult19` covers Lake's elapsed time and
`leanResult19` measures the Lean process compiling `Lower19.Result19`.
Its peak working set was **1.73 GB** (1,731,735,552 bytes). The native
evaluation timed by Lean's `#time` took 436.5 seconds, rounded to 437
seconds in the paper. Process time includes additional compilation work.

## Optional cross-checks

[diagnostic.txt](diagnostic.txt) and [review.txt](review.txt) are for
reference only. Neither is part of the proof. Use a separate copy of
the sources for these optional runs. From its root, build both programs.

```powershell
lake -d LowerBuild --no-cache -R -Kprecompile=false build check19 review19
powershell.exe -NoProfile -File LowerBuild/measure.ps1
```

The second command runs `check19.exe` for `diagnostic.txt`. It prints the
requirement and record counts, the opening checks and process counters.

For the row comparison in `review.txt`, generate `js-out` with
`node plane19.cjs --dump` as described in the
[plane computation instructions](../../../lower-bound/plane19/README.md).
Make that reference directory available as `js-out` at the build root and
use a new destination `rows19`.

```powershell
powershell.exe -NoProfile -File LowerBuild/measure.ps1 -Program LowerBuild/.lake/build/bin/review19.exe -Arguments "rows19 js-out"
```

The program invokes `python -B LowerAudit/compare.py` for each table.
The log includes row comparisons, antichain and reverse checks, opening
counts and process counters. Node.js is needed only to generate the
optional reference rows.
