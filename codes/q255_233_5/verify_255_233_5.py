#!/usr/bin/env python3
"""Independent verifier for the binary stabilizer code [[255, 233, 5]]_2.

Python 3 standard library plus a C++20 compiler (g++ or c++). The C++ program
gf2_recert.cpp works purely over GF(2) with the symplectic form:
  * commutation of all 22 checks and exact GF(2) rank (k = 255 - 22 = 233),
  * exact direct-indexed syndrome ball of radius 2 (292,231 distinct 22-bit syndromes),
  * exhaustive check of every Pauli of weight 1..4 against the normalizer,
  * a weight-5 element of the normalizer outside the stabilizer (d <= 5).
The weight-5 witness is re-checked here in pure Python (commutes, not in rowspace).
Controls: Steane [[7,1,3]], Golay-derived [[23,1,7]], a planted false control
(check 0 dropped, must expose a low-weight logical) and a tamper control.

Usage: python3 verify_255_233_5.py
"""
import hashlib, json, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECT_BALL = 292231
EXPECT_BF = 74032875 + 13936981905  # weights 1..3 and weight 4 over all 255 qubits


def write_matrix(path, n, rows):
    with open(path, "w") as f:
        f.write(f"{n} {len(rows)}\n")
        for r in rows:
            f.write(" ".join(str((r >> c) & 1) for c in range(2 * n)) + "\n")


def witness_check(n, rows, items, want_wt=None):
    low = (1 << n) - 1
    vec = 0
    for q, p in items:
        if p in (0, 2):
            vec |= 1 << q
        if p in (1, 2):
            vec |= 1 << (n + q)
    wt = ((vec & low) | (vec >> n)).bit_count()
    vx, vz = vec & low, vec >> n
    comm = all((((vx & (r >> n)) ^ (vz & (r & low))).bit_count() & 1) == 0 for r in rows)
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if x.bit_length() == b.bit_length():
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    x = vec
    for b in basis:
        if x.bit_length() == b.bit_length():
            x ^= b
    in_s = x == 0
    ok = comm and not in_s and wt > 0 and (want_wt is None or wt == want_wt)
    return {"valid": bool(ok), "commutes": comm, "in_S": in_s, "weight": wt}


def run(binary, mat, d, mode, lo, hi):
    p = subprocess.run([str(binary), str(mat), str(d), mode, str(lo), str(hi)],
                       capture_output=True, text=True, timeout=900)
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-400:])
    return json.loads(p.stdout)


def steane():
    h = [0b1010101, 0b0110011, 0b0001111]
    return 7, h + [r << 7 for r in h]


def golay():
    g = 0x149F
    x = [g << s for s in range(11)]
    return 23, x + [r << 23 for r in x]


def main():
    cxx = shutil.which("g++") or shutil.which("c++")
    if not cxx:
        print("no C++ compiler"); return 3
    code = json.loads((HERE / "q255_233_5_code.json").read_text())
    n = code["n"]
    rows = [int(h, 16) for h in code["binary_rows_hex"]]
    wit = code["witness"]["paulis"]
    with tempfile.TemporaryDirectory() as td:
        td = Path(td)
        exe = td / "gf2_recert"
        subprocess.run([cxx, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(HERE / "gf2_recert.cpp"), "-o", str(exe)], check=True)
        ok = {}
        # true controls
        for name, (nn, rr), d, k, rk in (("steane_7_1_3", steane(), 3, 1, 6), ("golay_23_1_7", golay(), 7, 1, 22)):
            m = td / (name + ".txt"); write_matrix(m, nn, rr)
            c = run(exe, m, d, "full_and_wit", 0, nn)
            w = witness_check(nn, rr, c["wit_d"], d) if c["wit_d_found"] else {"valid": False}
            ok[name] = (c["comm_errors"] == 0 and c["rank"] == rk and c["k"] == k and c["ball_injective"]
                        and not c["low_logical_found"] and w["valid"])
        # planted false control: drop check 0 -> low-weight logical must appear
        m = td / "drop0.txt"; write_matrix(m, n, rows[1:])
        c = run(exe, m, 4, "bf_w123_and_w4_range", 0, 20)
        w = witness_check(n, rows[1:], c["low_wit"], c["low_logical_wt"]) if c["low_logical_found"] else {"valid": False}
        ok["false_drop_check_0"] = c["comm_errors"] == 0 and c["low_logical_found"] and 3 <= c["low_logical_wt"] <= 4 and w["valid"]
        # tamper controls
        bad = list(rows); bad[0] ^= 1
        m = td / "tamper.txt"; write_matrix(m, n, bad)
        ok["tamper_mutated_check_detected"] = run(exe, m, 3, "ball_and_wit", 0, n)["comm_errors"] > 0
        row0 = [[q, 2 if ((rows[0] >> q) & 1 and (rows[0] >> (n + q)) & 1) else (0 if (rows[0] >> q) & 1 else 1)]
                for q in range(n) if (rows[0] >> q) & 1 or (rows[0] >> (n + q)) & 1]
        ok["tamper_stabilizer_rejected_as_logical"] = not witness_check(n, rows, row0)["valid"]
        # the code itself
        m = td / "code.txt"; write_matrix(m, n, rows)
        c = run(exe, m, 5, "full_and_wit", 0, n)
        total = sum(s["checked"] for s in c["bf_steps"])
        wc = witness_check(n, rows, wit, 5)
        ok["code_255_233_5"] = (c["comm_errors"] == 0 and c["rank"] == 22 and c["k"] == 233
                                and c["ball_injective"] and c["ball_size"] == EXPECT_BALL
                                and not c["low_logical_found"] and total == EXPECT_BF
                                and all(s["in_cperp"] == 0 for s in c["bf_steps"])
                                and c["wit_d_found"] and wc["valid"])
        print(json.dumps({"ball_size": c["ball_size"], "brute_force_paulis_checked": total,
                          "witness": wc, "checks": ok}, indent=1))
    good = all(ok.values())
    print("VERDICT=" + ("PASS" if good else "FAIL"), "code=[[255, 233, 5]]_2")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
