"""Single-position CPU evaluation, 15x15 FREESTYLE, NOVC, firstPassWin=false."""
import argparse
import csv
import ctypes
import hashlib
import math
import os
from pathlib import Path


def limit_cpu():
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
        os.environ[key] = "1"
    if os.name == "nt":
        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        proc = ctypes.c_void_p(-1)  # GetCurrentProcess pseudo-handle
        mask, system = ctypes.c_size_t(), ctypes.c_size_t()
        if not kernel.SetPriorityClass(proc, 0x4000):  # BELOW_NORMAL_PRIORITY_CLASS
            raise ctypes.WinError(ctypes.get_last_error())
        if not kernel.GetProcessAffinityMask(proc, ctypes.byref(mask), ctypes.byref(system)):
            raise ctypes.WinError(ctypes.get_last_error())
        core = ctypes.c_size_t(mask.value & -mask.value)
        if not kernel.SetProcessAffinityMask(proc, core):
            raise ctypes.WinError(ctypes.get_last_error())


if __name__ == "__main__":
    limit_cpu()  # Apply limits before importing numerical libraries.

import numpy as np
import onnxruntime as ort

SHA256 = "92ec1e7cf101e41c128ec8b0093f6eec893ee5fa757730edeb619e5334c8147c"
COLS = "ABCDEFGHIJKLMNO"
N = len(COLS)
AREA = N * N
CASES = {
    "P11": ("H8 I9 G9 I7 G10 I10 I8 G8 H9 F11 H10", (0, 29, 31, 33, 35)),
    "empty": ("", (0, 17, 31, 33)),
    "H8 M13": ("H8 M13", (0, 25)),
}


def index(point):
    x, y = COLS.index(point[0]), N - int(point[1:])
    if not 0 <= y < N:
        raise ValueError(point)
    return y * N + x


def coord(i):
    y, x = divmod(int(i), N)
    return COLS[x] + str(N - y)


def fill_row_v101(moves, cap):
    """Alternating from Black, no passes, history on, VCF off, neutral draw utility."""
    n = len(moves)
    if len(set(moves)) != n or (cap and cap <= n):
        raise ValueError("Expected distinct moves and an unfinished position")
    planes = np.zeros((22, AREA), dtype=np.float32)
    g = np.zeros(39, dtype=np.float32)
    planes[0] = 1
    for ply, point in enumerate(moves):
        planes[1 if ply % 2 == n % 2 else 2, point] = 1
    if moves:
        planes[6, moves[-1]] = 1
        g[1] = 1
    # All remaining non-cap features are zero under the fixed rules and inputs.
    if cap:
        left = cap - n
        g[30:33] = (1, cap / AREA, n / AREA)
        g[33:37] = [math.exp(-left / scale) for scale in (50, 15, 5, 1.5)]
        g[37] = 2 * (left % 2) - 1
    return {"input_spatial": planes.reshape(1, 22, N, N), "input_global": g[None, :]}


def open_session(path):
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != SHA256:
            raise ValueError("Unexpected SHA-256")
    opts = ort.SessionOptions()
    opts.intra_op_num_threads = opts.inter_op_num_threads = 1
    opts.execution_mode = ort.ExecutionMode.ORT_SEQUENTIAL
    opts.add_session_config_entry("session.intra_op.allow_spinning", "0")
    session = ort.InferenceSession(str(path), opts, providers=["CPUExecutionProvider"])
    meta = session.get_modelmeta().custom_metadata_map
    expected = {"modelVersion": "102", "pos_len": "15", "has_mask": "true"}
    if session.get_providers() != ["CPUExecutionProvider"] or not expected.items() <= meta.items():
        raise RuntimeError("Unexpected execution provider or metadata")
    return session


def softmax(x):
    x = x.astype(np.float64)
    weights = np.exp(x - x.max())
    return weights / weights.sum()


def evaluate(session, name, cap):
    moves = [index(p) for p in CASES[name][0].split()]
    feed = fill_row_v101(moves, cap)
    v, p = session.run(["out_value", "out_policy"], feed)
    if v.shape != (1, 3) or p.shape != (1, 4, AREA + 1):
        raise ValueError("Unexpected output shape")
    if not np.isfinite(v).all() or not np.isfinite(p[0, 0]).all():
        raise ValueError("Nonfinite output")
    win, loss, nr = softmax(v[0])
    logits = p[0, 0].copy()
    logits[moves] = -np.inf
    policy = softmax(logits)  # Include pass in the denominator, rank board points only.
    order = np.argsort(-logits[:AREA], kind="stable")
    row = dict(position=name, turn="BW"[len(moves) % 2], maxmoves=cap,
               win=win, loss=loss, no_result=nr, non_loss=win + nr,
               logit_win=v[0, 0], logit_loss=v[0, 1], logit_no_result=v[0, 2])
    for rank, i in enumerate(order[:5], 1):
        row[f"move{rank}"] = coord(i)
        row[f"prob{rank}"] = policy[i]
    row["pass_prob"] = policy[AREA]
    row["H11_rank"] = list(order).index(index("H11")) + 1 if name == "P11" else ""
    row["H11_prob"] = policy[index("H11")] if name == "P11" else ""
    row.update({f"g{i}": feed["input_global"][0, i] for i in range(30, 38)})
    print(name, cap, f"W/L/NR {win:.7%} {loss:.7%} {nr:.7%}",
          " ".join(f"{coord(i)} {policy[i]:.4%}" for i in order[:5]))
    return row, policy


def check_baseline(name, row, policy):
    anchors = [index(p) for p in CASES[name][0].split()] or [index("H8")]
    radius = 2

    def nearby(i):
        y, x = divmod(i, N)
        return any(max(abs(y - j // N), abs(x - j % N)) <= radius for j in anchors)

    mass = sum(policy[i] for i in range(AREA) if nearby(i))
    print(f"  {name} mass within {radius} intersections: {mass:.6%}")
    if name == "empty":
        ok = row["move1"] == "H8" and mass > 2 * 25 / AREA
    else:
        ok = mass > 0.5
    if not ok or not all(nearby(index(row[f"move{i}"])) for i in range(1, 6)):
        raise RuntimeError(f"Check encoding before continuing: {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("weights", type=Path)
    parser.add_argument("--output", type=Path, default=Path("results.csv"))
    args = parser.parse_args()
    session = open_session(args.weights)
    rows = {}
    for name in ("empty", "P11"):
        row, policy = evaluate(session, name, 0)
        check_baseline(name, row, policy)
        rows[name, 0] = row
    ordered = []
    for name, (_, caps) in CASES.items():
        for cap in caps:
            if (name, cap) not in rows:
                rows[name, cap], _ = evaluate(session, name, cap)
            ordered.append(rows[name, cap])
    with args.output.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=ordered[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(ordered)


if __name__ == "__main__":
    main()
