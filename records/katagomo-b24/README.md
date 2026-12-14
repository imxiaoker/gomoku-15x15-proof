# Move limits in 15×15 freestyle Gomoku

Each entry is an estimate from a single forward pass of the KataGomo network without search. These estimates cannot prove a forced win or determine the shortest winning line.

At P11 the network responded to `maxmoves` but did not recognize the Black win at a limit of 33 plies reported for this position (see P11 below). At 31 plies it estimated a 91.48% chance of White avoiding a loss and ranked H11, reported as White's only defence, first at 91.93%. Increasing the limit from 31 to 33 raised the Black win estimate from 8.52% to 23.18%. The no-result estimate was still 76.77%. H11 also ranked first without a limit, so the first choice alone cannot show whether the network used the limit.

On the empty board at 17 plies the no-result estimate was 96.86%. Increasing the limit from 31 to 33 raised the Black win estimate from 23.86% to 86.52%. After H8 M13, the estimate for Black at 25 plies was 95.55%.

## Positions and results

Black moves first and the players alternate. Columns A–O include I. Rows 1–15 run from bottom to top, so tensor row 0 corresponds to board row 15.

- **P11** follows `H8 I9 G9 I7 G10 I10 I8 G8 H9 F11 H10`. White is to move. According to separate computations of this project, which are not part of the paper or this archive, Black wins from P11 within a limit of 33 plies, and H11 is White's only move that avoids a loss within a limit of 31 plies. The archive does not prove these statements.
- **Empty** is the initial board with Black to move.
- **H8 M13** follows Black H8 and White M13. Black is to move.

`maxmoves` counts stones of both colours from the start of the game. A value of 0 removes the limit. Win, loss and no result are from the perspective of the player to move. Percentages are rounded independently. White's non-loss estimate is the sum of White's win and no-result estimates.

| Position | To move | maxmoves | Win % | Loss % | No result % | Top five policy moves | Top move % |
|---|---|---:|---:|---:|---:|---|---:|
| P11 | White | 0 | 0.59 | 97.49 | 1.92 | H11 H7 H12 F9 G12 | 52.81 |
| P11 | White | 29 | 0.05 | 2.13 | 97.82 | H11 H7 I12 G7 J11 | 90.89 |
| P11 | White | 31 | 0.05 | 8.52 | 91.43 | H11 H7 I12 G7 J11 | 91.93 |
| P11 | White | 33 | 0.05 | 23.18 | 76.77 | H11 H7 I12 G7 J11 | 91.45 |
| P11 | White | 35 | 0.05 | 43.86 | 56.09 | H11 H7 I12 G7 F7 | 89.16 |
| Empty | Black | 0 | 99.17 | 0.54 | 0.29 | H8 H7 H9 I8 G8 | 1.41 |
| Empty | Black | 17 | 2.47 | 0.67 | 96.86 | H10 I10 G10 F10 J10 | 0.97 |
| Empty | Black | 31 | 23.86 | 0.50 | 75.65 | H8 G8 H7 I8 H9 | 17.97 |
| Empty | Black | 33 | 86.52 | 0.13 | 13.35 | H8 G8 H7 I8 H9 | 19.96 |
| H8 M13 | Black | 0 | 98.97 | 0.83 | 0.20 | I7 G9 H9 I8 H7 | 1.50 |
| H8 M13 | Black | 25 | 95.55 | 0.11 | 4.34 | I9 G9 I7 G7 I8 | 5.17 |

The [raw data](results.csv) give the logits and probabilities for all three values, the probability of each of the five leading moves, the pass probability, the rank and probability of H11 at P11, and global features 30–37. Probabilities in the CSV range from 0 to 1.

## Inputs and checks

The script implements the subset `FREESTYLE`, `NOVC`, `firstPassWin=false` of the rules, using the [Gom2026 version mapping](https://github.com/hzyhhzy/KataGomo/blob/4f4b7dadc4292330cd0cc0e3bf17ef0c889c3748/cpp/neuralnet/modelversion.cpp#L38-L44) and [fillRowV101](https://github.com/hzyhhzy/KataGomo/blob/4f4b7dadc4292330cd0cc0e3bf17ef0c889c3748/cpp/neuralnet/nninputs.cpp#L681-L936). Plane 0 marks the board, planes 1 and 2 mark the stones of the player to move and the opponent, and plane 6 marks the previous move. Global feature 1 is set on nonempty boards. Draw utility is neutral and VCF inputs are disabled. The experiment uses no search, terminal override or symmetry averaging.

For a fixed position only global features 30–37 vary. All eight are 0 without a limit. With a limit M and n stones already played, let r = M − n. In order, features 30–37 are

```text
1, M/225, n/225, exp(−r/50), exp(−r/15), exp(−r/5), exp(−r/1.5), 2(r mod 2) − 1
```

Following the [ONNX output code](https://github.com/hzyhhzy/KataGomo/blob/4f4b7dadc4292330cd0cc0e3bf17ef0c889c3748/cpp/neuralnet/onnxbackend.cpp#L403-L430) and [value processing](https://github.com/hzyhhzy/KataGomo/blob/4f4b7dadc4292330cd0cc0e3bf17ef0c889c3748/cpp/neuralnet/nneval.cpp#L1560-L1642), the script applies softmax to `out_value[0]` and retains the perspective of the player to move. It masks occupied points in `out_policy[0,0]` and applies softmax at temperature 1. Pass participates in normalization. Only board points enter the top five. The [game rules](https://github.com/hzyhhzy/KataGomo/blob/4f4b7dadc4292330cd0cc0e3bf17ef0c889c3748/cpp/game/gamelogic.cpp#L305-L314) check for five on the final allowed move before declaring a draw at the limit.

The unlimited evaluations came first. On the empty board the 5×5 square centred on H8 held 33.79% of the policy mass and the top five moves lay in the central 3×3 square. At P11, empty points within two columns and two rows of at least one stone held 90.72% of the mass. H11 and H7 ranked first and second. Both checks passed before the runs with move limits.

## Reproduction

The archive does not include the network weights. Download `katagomo_b24c256h8tflrs.onnx` from [KataGomo release gomoku20261004](https://github.com/hzyhhzy/KataGomo/releases/tag/gomoku20261004) and keep it outside the archive. The script checks SHA-256 `92ec1e7cf101e41c128ec8b0093f6eec893ee5fa757730edeb619e5334c8147c` and the metadata `modelVersion=102`, `pos_len=15` and `has_mask=true`.

Two complete runs produced byte-identical CSV files on native Windows with Python 3.12.10, NumPy 2.5.3 and ONNX Runtime 1.30.0. On Windows the script sets its priority to BelowNormal and restricts itself to one logical processor. It uses only `CPUExecutionProvider` with one thread each for intra-op and inter-op execution.

With these dependencies installed, run the following in PowerShell from this directory. The new file goes to a temporary directory so the archived CSV stays intact.

```powershell
$weights = Read-Host 'Enter the path to the ONNX file outside the archive'
$csv = Join-Path ([IO.Path]::GetTempPath()) ('katagomo-' + [guid]::NewGuid().ToString('N') + '.csv')
python .\run.py $weights --output $csv
if ($LASTEXITCODE -ne 0) { throw 'Evaluation failed' }
Get-FileHash -Algorithm SHA256 -LiteralPath $csv, '.\results.csv'
```
