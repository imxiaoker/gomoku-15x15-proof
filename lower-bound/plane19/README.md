# Stopping Black through the ninth stone on the infinite board

On the infinite square lattice White can prevent Black from completing five in a row with any of Black's first nine stones. In the auxiliary game Black moves first, White may pass and White's own fives do not count. The transfer in Section 6.1 of the paper gives the same protection on any subset of the lattice. In particular, Black cannot force five by ply 17 on the 15×15 board, so N ≥ 19.

The paper is Peixu Yan, *A Formally Verified Proof That Black Wins 15×15 Freestyle Gomoku Within 33 Plies* (2026). Sections 6.2 and 6.3 reduce the question to a finite computation. Section 6.4 describes the programs and their checks.

## Programs

| File | Role |
|---|---|
| `plane19.cpp` | Main program. It generates requirements from five-point windows, computes the records at each level and checks the entries of the opening table. |
| `plane19.cjs` | Cross-check adapted from [`lb19_check.js`](../lb19/lb19_check.js). It generates its own requirements, uses square symmetries and finds second White moves for the opening table. |
| `compare.cjs` | Sorts and compares the two sets of tables written with `--dump`, including a separate comparison of the first White replies. |
| `openings.cjs` | Checks the two lists of first replies and counts the resulting ordered opening pairs on the 15×15 board and their classes under the eight symmetries. |
| `plane19_verify.rs` | Independent Rust verifier written from a mathematical description without access to the author's programs. It uses the Rust standard library and reads no input files. |

The C++ and JavaScript programs share the reduction. Neither needs precomputed requirements. The Rust verifier reuses the requirement construction of an earlier 15×15 verifier with the size restriction removed. It computes the localization, openings and board counts independently.

## Build and run on Windows

Open PowerShell in `lower-bound/plane19/`. Put a C++17 compiler (`g++`), Node.js (`node`) and Rust (`rustc` with a linker) on `PATH`. For MSYS2 UCRT64, add the `ucrt64\bin` directory under your MSYS2 installation to the current session's `PATH`. The recorded C++ and JavaScript runs used GCC 16.1.0 and Node.js 24.22.3 on native Windows.

Use a fresh working directory each time. The two `--dump` runs write about 145 MB of text in all, under `cpp-out` and `js-out`. The comparison and opening checks read those directories. The commands below leave the working directory in the system's temporary folder and print its location.

```powershell
$src = (Get-Location).Path
$work = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ('plane19-' + [guid]::NewGuid().ToString('N')))
Write-Output $work.FullName
Push-Location -LiteralPath $work.FullName
try {
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic (Join-Path $src 'plane19.cpp') -o plane19.exe
    if ($LASTEXITCODE -ne 0) { throw 'C++ build failed' }
    .\plane19.exe --dump
    if ($LASTEXITCODE -ne 0) { throw 'C++ check failed' }
    node (Join-Path $src 'plane19.cjs') --dump
    if ($LASTEXITCODE -ne 0) { throw 'JavaScript check failed' }
    node (Join-Path $src 'compare.cjs')
    if ($LASTEXITCODE -ne 0) { throw 'Table comparison failed' }
    node (Join-Path $src 'openings.cjs')
    if ($LASTEXITCODE -ne 0) { throw 'Opening check failed' }
    rustc --edition 2021 -O (Join-Path $src 'plane19_verify.rs') -o plane19_verify.exe
    if ($LASTEXITCODE -ne 0) { throw 'Rust build failed' }
    .\plane19_verify.exe --threads 4
    if ($LASTEXITCODE -ne 0) { throw 'Independent check failed' }
} finally {
    Pop-Location
}
```

For the C++ or JavaScript verdict alone, omit `--dump` and skip the two scripts that read the tables. The Rust verifier can also run on its own.

## Expected output

| Sample | What to look for |
|---|---|
| [`output/cpp.txt`](output/cpp.txt) | Four representatives of White's first move, 30 adjacent second Black moves across the four representatives and `PASS: checked defense through the ninth black move` |
| [`output/js.txt`](output/js.txt) | No retained obstruction at level 1 and `PASS: no obstruction for a single black stone` |
| [`output/comparison.txt`](output/comparison.txt) | `MATCH: 926337 rows, exact comparison` and a separate match on 20 sufficient first replies |
| [`output/openings.txt`](output/openings.txt) | 104 Black openings in the outer two rings, 25,716 of 50,400 ordered pairs and 3,259 symmetry classes |

The 926,337 rows comprise 878,352 requirements in R7, R6 and R5 and 47,985 records at levels 5 to 2, up to translation. The comparison sorts each file in ASCII order, checks the rows individually and prints the SHA-256 of the sorted rows with an LF after each row. The programs generate candidates differently, so the numbers of candidates can differ. The comparison does not cover intermediate predicate values.

## Independent verification record

The [recorded run](../../records/plane19-verify/run.out) used native Windows, an Intel Core Ultra 9 285H and `--threads 4`. The SHA-256 of `plane19_verify.rs` was `6592a9a0ff45a47ac985765dc2b71c8f7f315d6c536ce9c174822886eff211ac`.

The program exited with status 0 after 39.9 s of wall time. All 27 checks passed and all 22 informational comparisons agreed. The peak working set was 701,956,096 bytes. The caller sampled the cumulative Windows process counter `PeakWorkingSetSize` every 30 s and read it once more at exit. See [`mem.csv`](../../records/plane19-verify/mem.csv) for the samples.

```text
27 checks, 0 failed
PASS: every check holds. White can keep Black from five with b1..b9 on the infinite board, so N_inf >= 19.
```

The section numbers in the verifier's comments and output refer to the Chinese mathematical description used to write it. That description is outside this archive. The corresponding places in the paper are as follows.

| Description | Paper | Subject |
|---|---|---|
| Section 2 | Section 6.2 | Requirements for White's sixth through eighth moves |
| Section 3 | Section 6.3 | Localization for White's first five moves |
| Section 4 | Table 2 in Section 6.4 | Sets evaluated and records by level |
| Section 5 | Table 3 in Section 6.4 | White's second move against an adjacent second Black stone |
| Section 7.2 | Board-count paragraph in Section 6.4 | Ordered opening pairs and symmetry classes on the 15×15 board |

The fingerprints labelled `lb21_verify` come from an earlier verifier for the 15×15 board in this project. That program is absent from this archive. The fingerprint comparisons are informational and cannot affect the verdict.

## What a PASS means, and what it does not

A PASS means that this implementation obtained the required family sizes, checked the hypothesis `2s > j` of the localization lemma at every level, found no two-stone record at level 3 and found exactly the four adjacent pairs up to translation at level 2. The 22 comparisons of counts are reported separately for information.

For each of the 20 first White replies, White has a second move after every legal adjacent second Black move (152 cases). The localization lemma covers every non-adjacent second move. The verifier also checks the 30 playable entries of Table 3, the pass control and the board counts. Given the lemmas in Sections 6.2 and 6.3, the resulting strategy prevents a black five through Black's ninth stone.

The program assumes the backward lemma, the localization lemma and the conversion of records into tests. A shared misreading of a definition could go undetected. The verdict makes no claim about the other first White replies, about play outside the auxiliary game or about the upper bound. Failure of the pass control to satisfy these defensive conditions does not establish a forced Black win.
