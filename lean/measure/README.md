# Reference records

These files predate the offline packaging change. The scripts write new
measurements under `runs/` in the fresh build directory.

* `class-regression.json` supplies the 35 relative CPU costs used to order
  and estimate the class jobs. `stage5/N15.json` and `stage5/H9.json`
  supply two sizing samples for a full run. None of the records can
  satisfy a proof obligation or skip a class build.
* `regression.json` summarizes the run of the Lean checker, as a program, on
  the 1,301 files of the test corpus of the conventional checkers: 598
  accepted and 703 rejected, with no difference from the expected verdicts.
* `stage5/clean/build.json` gives whole-command wall time and individual
  preparation and audit counters. `classes.json` in that directory gives
  each class build, the sum of class CPU times and the highest individual
  working set. `resources.json` records the scheduler's sampled maxima.
* [The clean transcripts](../AUDIT.md#clean-build-transcripts) include the
  source scan, theorem audits, separate entry points and readback.
  `stage5/clean/inputs.json` and `stage5/clean/embedded.json` preserve
  the v2.0 input and readback digests. The current script verifies
  [the local manifest](../certificates.sha256) independently.
* `stage6/readme.json` records the five rechecks on existing artifacts.
  Its paths are relative to the Lean project root. Each `sha256_lf`
  covers the corresponding output after conversion of CRLF to LF.

[The Windows job monitor](../tools/win_job.py) sums user and kernel CPU
time over a command and its descendants. It measures elapsed wall time
separately. `peak_ws_bytes` is the largest individual peak working set
observed. All 245 class-build processes in the clean run were measured.
Some short-lived dependency builders exited before memory sampling.
Adding process peaks can count shared pages more than once. The sampled
sum is useful for scheduling and is not a measure of unique physical RAM.
