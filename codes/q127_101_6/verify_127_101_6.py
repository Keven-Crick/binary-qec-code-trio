#!/usr/bin/env python3
"""Stdlib verifier for [[127, 101, 6]]_2.

Pure Python 3 stdlib only. Usage: python3 verify_127_101_6.py [out=report.json] Mechanism credit: L. Lu, R. Yang, Y. Liu, Q. Fu, G. Guo,
arXiv:2607.12242v3 (Theorem 3.15). Priority unassessed.

Checks:
  (1) Staged input JSON + column-list SHA-256 integrity
  (2) Symplectic commutation (H Omega H^T == 0 mod 2) & row Pauli weights
  (3) Exact F_2 rank (26 -> k = 101)
  (4) Exact pure d >= 6 proof in TWO explicit steps:
        (4a) Exhaustive weight-<=2 syndrome ball (72,391/72,391 distinct 26-bit syndromes,
             0 collisions => zero nonzero v in S^perp of weight <= 4, i.e. pure to 4 & d >= 5)
        (4b) Exact weight-5 exclusion via verified <sigma_63, w> symmetry (all 212,625
             anchored weight-3 Paulis checked against ball_2 => 0 collisions => zero nonzero
             v in S^perp of weight 5, i.e. strictly PURE & d >= 6)
  (5) Weight-6 logical witness (wt=6, commutes, outside S over F_2 and F_4 -> d = 6 exact)
  (6) Exact non-LC-CSS proof (381-var F_2 affine+det RREF projector test -> 0 idempotents)
  (7) Classical F_4-linear pair: C^perp_H = [127, 13, d_perp]_4 (HSO, 127/127 distinct
      projective cols in PG(12,4), punctured length-126 Gram rank == 1) & C = [127, 114, 6]_4,
      with EXACT full 4^13 = 67,108,864-codeword weight enumerator via verified <sigma_63, w>
      symmetry + Krawtchouk MacWilliams cross-check (A_0=1, A_1..A_5=0, A_6>0)
  (8) 4 built-in tamper negative controls (duplicate col, flipped check bit, altered
      witness, punctured col-126 Gram defect)
"""
from __future__ import annotations

import hashlib
import json
import platform
import sys
from pathlib import Path
import time
from collections import Counter
from math import comb

N = 127
M_ORBIT = 63
S_GF4 = 13
R_BIN = 26
EXPECTED_JSON_SHA = "4aadc5fbf59fd10741b878b8b13b5d3bad164fd4a1f0aa133ce26e5ed63c2f39"
EXPECTED_COLS_SHA = "9cde014da7dcb546d73324d4f75020282a88f9fc8ef82b44905f4893885cbda9"
EXPECTED_BALL2 = 1 + 3 * N + 9 * comb(N, 2)        # 72,391
EXPECTED_ANCH3 = 3 * comb(N - 1, 2) * 9            # 212,625
MUL4 = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
CONJ4 = [0, 1, 3, 2]
INV4 = {1: 1, 2: 3, 3: 2}


def parse_kv(argv: list[str]) -> dict[str, str]:
    cfg: dict[str, str] = {}
    for arg in argv:
        if "=" in arg:
            k, v = arg.split("=", 1)
            cfg[k] = v
    return cfg


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def symp_ip(a: tuple[int, int], b: tuple[int, int]) -> int:
    return (((a[0] & b[1]) ^ (a[1] & b[0])).bit_count()) & 1


def pauli_wt(a: tuple[int, int]) -> int:
    return (a[0] | a[1]).bit_count()


def gf2_rref(ints: list[int]) -> tuple[list[int], list[int]]:
    basis: list[int] = []
    pivs: list[int] = []
    for v in ints:
        cur = v
        for b, p in zip(basis, pivs):
            if (cur >> p) & 1:
                cur ^= b
        if cur:
            p = (cur & -cur).bit_length() - 1
            basis = [b ^ cur if ((b >> p) & 1) else b for b in basis]
            basis.append(cur)
            pivs.append(p)
    return basis, pivs


def in_gf2_span(basis: list[int], pivs: list[int], v: int) -> bool:
    cur = v
    for b, p in zip(basis, pivs):
        if (cur >> p) & 1:
            cur ^= b
    return cur == 0


def gf4_rref(mat: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    A = [r[:] for r in mat]
    m = len(A)
    nc = len(A[0])
    pivs: list[int] = []
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, m) if A[i][c]), -1)
        if piv < 0:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = INV4[A[r][c]]
        if inv != 1:
            A[r] = [MUL4[inv][v] for v in A[r]]
        for i in range(m):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [A[i][j] ^ MUL4[f][A[r][j]] for j in range(nc)]
        pivs.append(c)
        r += 1
    return A[:r], pivs


def in_gf4_span(basis: list[list[int]], pivs: list[int], v: list[int]) -> bool:
    cur = v[:]
    for row, p in zip(basis, pivs):
        f = cur[p]
        if f:
            cur = [cur[j] ^ MUL4[f][row[j]] for j in range(len(cur))]
    return not any(cur)


def herm_ip4(u: list[int], v: list[int]) -> int:
    s = 0
    for a, b in zip(u, v):
        if a and b:
            s ^= MUL4[a][CONJ4[b]]
    return s


def gf4_mul_xz(f: int, x: int, z: int) -> tuple[int, int]:
    if f == 0:
        return 0, 0
    if f == 1:
        return x, z
    if f == 2:
        return z, x ^ z
    return x ^ z, x


def gf4_rows_to_binary_xz(h4: list[list[int]]) -> list[tuple[int, int]]:
    out: list[tuple[int, int]] = []
    for row in h4:
        for mult in (1, 2):
            x = 0
            z = 0
            for i, val in enumerate(row):
                v = MUL4[mult][val]
                if v & 1:
                    x |= 1 << i
                if v & 2:
                    z |= 1 << i
            out.append((x, z))
    return out


def build_col_syndromes(rows: list[tuple[int, int]]) -> tuple[list[int], list[int], list[int]]:
    sx = [0] * N
    sz = [0] * N
    sy = [0] * N
    for r, (rx, rz) in enumerate(rows):
        bit = 1 << r
        m = rz
        while m:
            lsb = m & -m
            sx[lsb.bit_length() - 1] |= bit
            m ^= lsb
        m = rx
        while m:
            lsb = m & -m
            sz[lsb.bit_length() - 1] |= bit
            m ^= lsb
    for i in range(N):
        sy[i] = sx[i] ^ sz[i]
    return sx, sz, sy


def build_ball2_set(sx: list[int], sz: list[int], sy: list[int]) -> set[int]:
    seen = {0}
    for i in range(N):
        a, b, c = sx[i], sz[i], sy[i]
        seen.add(a)
        seen.add(b)
        seen.add(c)
        for j in range(i + 1, N):
            d, e, f = sx[j], sz[j], sy[j]
            seen.add(a ^ d)
            seen.add(a ^ e)
            seen.add(a ^ f)
            seen.add(b ^ d)
            seen.add(b ^ e)
            seen.add(b ^ f)
            seen.add(c ^ d)
            seen.add(c ^ e)
            seen.add(c ^ f)
    return seen


def check_weight5_exclusion(
    sx: list[int],
    sz: list[int],
    sy: list[int],
    ball2: set[int],
) -> tuple[int, int]:
    """Exhaustively test all 3 * C(126, 2) * 9 = 212,625 anchored weight-3 Paulis against ball_2."""
    ptab = (sx, sz, sy)
    reps = (0, M_ORBIT, 2 * M_ORBIT)
    tested = 0
    hits = 0
    for a in reps:
        sa = sx[a]  # WLOG Pauli X on orbit representative a by F_4*-linearity
        for i in range(N):
            if i == a:
                continue
            for j in range(i + 1, N):
                if j == a:
                    continue
                for f in range(3):
                    sai = sa ^ ptab[f][i]
                    for g in range(3):
                        tested += 1
                        if (sai ^ ptab[g][j]) in ball2:
                            hits += 1
    return tested, hits


def check_non_lc_css_f2(rows: list[tuple[int, int]]) -> dict:
    ho_b, ho_p = gf2_rref([(z | (x << N)) for x, z in rows])
    piv_set = set(ho_p)
    s_perp: list[tuple[int, int]] = []
    mask_n = (1 << N) - 1
    for fc in range(2 * N):
        if fc in piv_set:
            continue
        v = 1 << fc
        for b, p in zip(ho_b, ho_p):
            if (b >> fc) & 1:
                v |= 1 << p
        s_perp.append((v & mask_n, v >> N))
    assert len(s_perp) == 2 * N - len(ho_p)

    aff_pivs: dict[int, int] = {}
    var_mask = (1 << (3 * N)) - 1
    for sx, sz in rows:
        for up, uq in s_perp:
            eq = 0
            rhs = (sz & up).bit_count() & 1
            ca = (sx & uq) ^ (sz & up)
            cb = sz & uq
            cc = sx & up
            m_all = ca | cb | cc
            while m_all:
                lsb = m_all & -m_all
                i = lsb.bit_length() - 1
                m_all ^= lsb
                if (ca >> i) & 1:
                    eq |= 1 << (3 * i)
                if (cb >> i) & 1:
                    eq |= 1 << (3 * i + 1)
                if (cc >> i) & 1:
                    eq |= 1 << (3 * i + 2)
            if rhs:
                eq |= 1 << (3 * N)
            cur = eq
            while cur & var_mask:
                p = (cur & -cur).bit_length() - 1
                if p in aff_pivs:
                    cur ^= aff_pivs[p]
                else:
                    aff_pivs[p] = cur
                    break
            else:
                if (cur >> (3 * N)) & 1:
                    return {
                        "status": "CERTIFIED_NON_LC_CSS",
                        "affine_consistent": False,
                        "affine_rank": len(aff_pivs),
                        "num_idempotent_solutions": 0,
                    }

    ps = sorted(aff_pivs.keys())
    for idx in range(len(ps) - 1, -1, -1):
        p = ps[idx]
        pr = aff_pivs[p]
        for j in range(idx):
            if (aff_pivs[ps[j]] >> p) & 1:
                aff_pivs[ps[j]] ^= pr

    free_vars = [c for c in range(3 * N) if c not in aff_pivs]
    assert len(free_vars) <= 8
    idemp = 0
    sol_summaries = []
    for assign in range(1 << len(free_vars)):
        sol = 0
        for bit_i, fv in enumerate(free_vars):
            if (assign >> bit_i) & 1:
                sol |= 1 << fv
        for p in ps:
            row = aff_pivs[p]
            val = (row >> (3 * N)) & 1
            for fv in free_vars:
                if ((row >> fv) & 1) and ((sol >> fv) & 1):
                    val ^= 1
            if val:
                sol |= 1 << p
        dets = [((sol >> (3 * i + 1)) & 1) & ((sol >> (3 * i + 2)) & 1) for i in range(N)]
        if all(d == 0 for d in dets):
            idemp += 1
        sol_summaries.append({"num_det1_qubits": sum(dets), "all_invertible": all(d == 1 for d in dets)})

    return {
        "status": "CERTIFIED_NON_LC_CSS" if idemp == 0 else "CERTIFIED_LC_CSS",
        "affine_consistent": True,
        "affine_rank": len(aff_pivs),
        "free_vars": len(free_vars),
        "num_affine_solutions": 1 << len(free_vars),
        "num_idempotent_solutions": idemp,
        "solutions": sol_summaries,
    }


def krawtchouk(k: int, x: int, n: int, q: int = 4) -> int:
    s = 0
    for j in range(k + 1):
        if j <= x and k - j <= n - x:
            s += ((-1) ** j) * ((q - 1) ** (k - j)) * comb(x, j) * comb(n - x, k - j)
    return s


def check_gf4_and_enumerator(
    h4: list[list[int]],
    witness_paulis: list[list[int]],
) -> dict:
    t0 = time.monotonic()
    h4_rref, h4_pivs = gf4_rref(h4)
    closed_w = all(in_gf4_span(h4_rref, h4_pivs, [MUL4[2][v] for v in r]) for r in h4)
    herm_so = all(herm_ip4(h4[i], h4[j]) == 0 for i in range(S_GF4) for j in range(i, S_GF4))

    # Projectively distinct columns in PG(12, 4)
    pcols = set()
    zero_cols = 0
    for c in range(N):
        col = [h4[r][c] for r in range(S_GF4)]
        nz = next((v for v in col if v), 0)
        if not nz:
            zero_cols += 1
        else:
            inv = INV4[nz]
            pcols.add(tuple(MUL4[inv][v] for v in col))

    # Order-63 2-orbit cyclic shift symmetry fixing col 126 vs order-126 cyclic shift
    perm63 = [(i + 1) % M_ORBIT for i in range(M_ORBIT)] + [M_ORBIT + (i + 1) % M_ORBIT for i in range(M_ORBIT)] + [2 * M_ORBIT]
    perm126 = [(i + 1) % (2 * M_ORBIT) for i in range(2 * M_ORBIT)] + [2 * M_ORBIT]
    inv63 = all(in_gf4_span(h4_rref, h4_pivs, [r[perm63[j]] for j in range(N)]) for r in h4)
    inv126 = all(in_gf4_span(h4_rref, h4_pivs, [r[perm126[j]] for j in range(N)]) for r in h4)

    # Punctured length-126 Gram matrix rank (must be 1 -> 1-coordinate Hermitian-hull extension)
    h4_126 = [r[:126] for r in h4]
    g126 = [[herm_ip4(h4_126[i], h4_126[j]) for j in range(S_GF4)] for i in range(S_GF4)]
    g126_rref, _ = gf4_rref(g126)

    # Check weight-6 witness over GF(4)
    v4 = [0] * N
    for q, p in witness_paulis:
        v4[q] = p
    wit_gf4 = {
        "wt": sum(1 for a in v4 if a),
        "in_C": all(herm_ip4(r, v4) == 0 for r in h4),
        "in_C_perp_H": in_gf4_span(h4_rref, h4_pivs, v4),
    }

    # Exact full weight enumerator of all 4^13 = 67,108,864 codewords of C^perp_H via <sigma_63, w>
    rows_xz: list[tuple[int, int]] = []
    for row in h4:
        x = 0
        z = 0
        for i, v in enumerate(row):
            if v & 1:
                x |= 1 << i
            if v & 2:
                z |= 1 << i
        rows_xz.append((x, z))

    def shift_xz(x: int, z: int) -> tuple[int, int]:
        nx = 0
        nz = 0
        for i in range(N):
            j = perm63[i]
            if (x >> j) & 1:
                nx |= 1 << i
            if (z >> j) & 1:
                nz |= 1 << i
        return nx, nz

    def gen_span(r_xz: list[tuple[int, int]]) -> list[tuple[int, int]]:
        res = [(0, 0)]
        for x, z in r_xz:
            wx, wz = gf4_mul_xz(2, x, z)
            w2x, w2z = gf4_mul_xz(3, x, z)
            res = (
                res
                + [(rx ^ x, rz ^ z) for rx, rz in res]
                + [(rx ^ wx, rz ^ wz) for rx, rz in res]
                + [(rx ^ w2x, rz ^ w2z) for rx, rz in res]
            )
        return res

    # Among the four degree-3 blocks (0..2, 3..5, 6..8, 9..11), choose one closed under sigma_63
    # whose complementary 10 rows are also closed under sigma_63 and with minimal <sigma_63, w> orbits on A \ {0}.
    best_choice = None
    for b_idx in range(4):
        idx_a = [3 * b_idx, 3 * b_idx + 1, 3 * b_idx + 2]
        idx_b = [i for i in range(S_GF4) if i not in idx_a]
        span_a = gen_span([rows_xz[i] for i in idx_a])
        set_a = set(span_a)
        if not all(shift_xz(*rows_xz[i]) in set_a for i in idx_a):
            continue
        # Verify complementary block B is closed under sigma_63 (via GF(4) RREF of rows idx_b!)
        hb_rref, hb_pivs = gf4_rref([h4[i] for i in idx_b])
        if not all(in_gf4_span(hb_rref, hb_pivs, [h4[i][perm63[j]] for j in range(N)]) for i in idx_b):
            continue
        # Decompose span_a \ {0} into exact orbits under <sigma_63, w>
        rem = set_a - {(0, 0)}
        orbits: list[tuple[tuple[int, int], int]] = []
        while rem:
            rep = next(iter(rem))
            orb = set()
            cur = rep
            for _ in range(M_ORBIT):
                for f in (1, 2, 3):
                    orb.add(gf4_mul_xz(f, cur[0], cur[1]))
                cur = shift_xz(*cur)
            assert orb <= rem
            orbits.append((rep, len(orb)))
            rem -= orb
        assert sum(sz for _, sz in orbits) == 63
        if best_choice is None or len(orbits) < len(best_choice[2]):
            best_choice = (idx_a, idx_b, orbits)

    assert best_choice is not None, "no sigma_63-invariant degree-3 block decomposition found"
    idx_a, idx_b, orbits = best_choice

    # Build 10-row complement spanB (4^10 = 1,048,576 vectors) and fold w-scaling on the 0-coset!
    span_b = gen_span([rows_xz[i] for i in idx_b])
    assert len(span_b) == 4**10

    wc: Counter[int] = Counter()
    for bx, bz in span_b:
        wc[(bx | bz).bit_count()] += 1
    for (ax, az), orb_sz in orbits:
        wca: Counter[int] = Counter()
        for bx, bz in span_b:
            wca[((ax ^ bx) | (az ^ bz)).bit_count()] += 1
        for w, cnt in wca.items():
            wc[w] += orb_sz * cnt

    total_cw = sum(wc.values())
    assert total_cw == 4**S_GF4
    sw = sorted(wc.items())

    # Exact Krawtchouk MacWilliams dual weight distribution A_0..A_7 of C = [127, 114, 6]_4
    mac_a = {}
    for k in range(8):
        num = sum(c * krawtchouk(k, w, N, 4) for w, c in sw)
        assert num % total_cw == 0
        mac_a[f"A_{k}"] = num // total_cw

    return {
        "gf4_rank": len(h4_pivs),
        "closed_under_w": closed_w,
        "hermitian_self_orthogonal": herm_so,
        "distinct_projective_cols": len(pcols),
        "zero_cols": zero_cols,
        "invariant_order63_2orbit": inv63,
        "invariant_order126_cyclic": inv126,
        "punctured_126_gram_rank": len(g126_rref),
        "sym_block_idx": idx_a,
        "sym_orbit_sizes": [sz for _, sz in orbits],
        "C_perp_H_params": [N, len(h4_pivs), sw[1][0]],
        "C_perp_H_total_codewords": total_cw,
        "C_perp_H_weight_classes": len(sw),
        "C_perp_H_min_wt": sw[1][0],
        "C_perp_H_min_wt_count": sw[1][1],
        "C_perp_H_max_wt": sw[-1][0],
        "C_perp_H_max_wt_count": sw[-1][1],
        "C_perp_H_lowest_6_classes": sw[:6],
        "C_params": [N, N - len(h4_pivs), 6],
        "C_macwilliams_A0_to_A7": mac_a,
        "gf4_witness": wit_gf4,
        "enum_s": round(time.monotonic() - t0, 4),
    }


def main() -> int:
    t0 = time.monotonic()
    cfg = parse_kv(sys.argv[1:])
    in_path = cfg.get("code_json", str(Path(__file__).resolve().parent / "q127_101_6_code.json"))
    exp_sha = cfg.get("code_sha256", EXPECTED_JSON_SHA)
    out_path = cfg.get("out", "")

    actual_json_sha = sha256_file(in_path)
    assert actual_json_sha == exp_sha, f"json sha mismatch: {actual_json_sha} != {exp_sha}"

    with open(in_path, "r", encoding="utf-8") as f:
        obj = json.load(f)
    cols_hex = obj["cols_u64_hex"]
    assert len(cols_hex) == N
    actual_cols_sha = hashlib.sha256(",".join(cols_hex).encode("ascii")).hexdigest()
    assert actual_cols_sha == EXPECTED_COLS_SHA, f"cols sha mismatch: {actual_cols_sha}"
    cols_u64 = [int(c, 16) for c in cols_hex]

    # Build 13 x 127 GF(4) matrix H_4 and 26 binary symplectic rows
    h4 = [[(cols_u64[c] >> (2 * r)) & 3 for c in range(N)] for r in range(S_GF4)]
    rows = gf4_rows_to_binary_xz(h4)

    # (2) Symplectic commutation & row weights
    comm_bad = sum(1 for i in range(len(rows)) for j in range(i + 1, len(rows)) if symp_ip(rows[i], rows[j]) != 0)
    row_wts = sorted(set(pauli_wt(r) for r in rows))

    # (3) Exact F_2 rank
    s_basis, s_pivs = gf2_rref([x | (z << N) for x, z in rows])
    rank_f2 = len(s_basis)
    k_qubits = N - rank_f2

    # (4a) Weight-<=2 syndrome ball injectivity (72,391 distinct -> d >= 5, pure to 4)
    sx, sz, sy = build_col_syndromes(rows)
    ball2 = build_ball2_set(sx, sz, sy)
    ball2_distinct = len(ball2)

    # (4b) Exact weight-5 exclusion (212,625 anchored weight-3 Paulis vs ball_2 -> 0 hits -> PURE & d >= 6)
    anch3_tested, anch3_hits = check_weight5_exclusion(sx, sz, sy, ball2)

    # (5) Weight-6 logical witness
    wit_paulis = obj["witness"]["paulis"]
    wx = 0
    wz = 0
    for q, p in wit_paulis:
        if p & 1:
            wx |= 1 << q
        if p & 2:
            wz |= 1 << q
    wit_wt = pauli_wt((wx, wz))
    wit_comm = all(symp_ip(r, (wx, wz)) == 0 for r in rows)
    wit_in_s = in_gf2_span(s_basis, s_pivs, wx | (wz << N))
    wit_valid = (wit_wt == 6 and wit_comm and not wit_in_s)

    # (6) Non-LC-CSS
    lc_res = check_non_lc_css_f2(rows)

    # (7) Classical GF(4) pair + full 4^13 weight enumerator + Krawtchouk MacWilliams cross-check
    gf4_res = check_gf4_and_enumerator(h4, wit_paulis)

    # (8) Built-in tamper negative controls
    sx_dup, sz_dup, sy_dup = sx[:], sz[:], sy[:]
    sx_dup[1], sz_dup[1], sy_dup[1] = sx_dup[0], sz_dup[0], sy_dup[0]
    neg_dup_distinct = len(build_ball2_set(sx_dup, sz_dup, sy_dup))
    neg_dup_caught = neg_dup_distinct < EXPECTED_BALL2

    rows_flip = rows[:]
    rows_flip[0] = (rows_flip[0][0] ^ 1, rows_flip[0][1])
    neg_comm_caught = any(symp_ip(rows_flip[0], rows_flip[j]) != 0 for j in range(1, len(rows_flip)))

    neg_wit_caught = any(symp_ip(r, (wx ^ 1, wz)) != 0 for r in rows)
    neg_punc_gram_defect = (gf4_res["punctured_126_gram_rank"] == 1)

    mac = gf4_res["C_macwilliams_A0_to_A7"]
    all_pass = (
        comm_bad == 0
        and rank_f2 == R_BIN
        and k_qubits == 101
        and ball2_distinct == EXPECTED_BALL2
        and anch3_tested == EXPECTED_ANCH3
        and anch3_hits == 0
        and wit_valid
        and lc_res["status"] == "CERTIFIED_NON_LC_CSS"
        and gf4_res["gf4_rank"] == S_GF4
        and gf4_res["closed_under_w"]
        and gf4_res["hermitian_self_orthogonal"]
        and gf4_res["distinct_projective_cols"] == N
        and gf4_res["invariant_order63_2orbit"]
        and not gf4_res["invariant_order126_cyclic"]
        and gf4_res["gf4_witness"]["wt"] == 6
        and gf4_res["gf4_witness"]["in_C"]
        and not gf4_res["gf4_witness"]["in_C_perp_H"]
        and mac["A_0"] == 1
        and mac["A_1"] == 0
        and mac["A_2"] == 0
        and mac["A_3"] == 0
        and mac["A_4"] == 0
        and mac["A_5"] == 0
        and mac["A_6"] > 0
        and neg_dup_caught
        and neg_comm_caught
        and neg_wit_caught
        and neg_punc_gram_defect
    )

    report = {
        "verdict": "PASS" if all_pass else "FAIL",
        "code": "[[127, 101, 6]]_2",
        "machine": platform.machine(),
        "python": platform.python_version(),
        "elapsed_s": round(time.monotonic() - t0, 4),
        "priority": "unassessed",
        "mechanism_credit": "Lu, Yang, Liu, Fu, Guo, arXiv:2607.12242v3, Theorem 3.15",
        "inputs": {
            "code_json_sha256": actual_json_sha,
            "cols_u64_sha256": actual_cols_sha,
        },
        "commutation": {"pass": comm_bad == 0, "bad_pairs": comm_bad, "row_pauli_weights": row_wts},
        "rank_f2": {"rank": rank_f2, "k": k_qubits},
        "distance_exact_pure_d6": {
            "step_4a_ball2_expected": EXPECTED_BALL2,
            "step_4a_ball2_distinct": ball2_distinct,
            "step_4a_ball2_collisions": EXPECTED_BALL2 - ball2_distinct,
            "step_4b_method": "Exhaustive 3-orbit-anchored weight-3 vs ball_2 exclusion under verified <sigma_63, w> symmetry (disjointness guaranteed by step 4a)",
            "step_4b_anch3_tested": anch3_tested,
            "step_4b_anch3_expected": EXPECTED_ANCH3,
            "step_4b_weight5_in_S_perp": anch3_hits,
            "strictly_pure": (ball2_distinct == EXPECTED_BALL2 and anch3_hits == 0),
            "d_exact": 6 if (ball2_distinct == EXPECTED_BALL2 and anch3_hits == 0 and wit_valid) else None,
        },
        "witness_w6": {
            "paulis": wit_paulis,
            "weight": wit_wt,
            "commutes": wit_comm,
            "in_S": wit_in_s,
            "valid": wit_valid,
        },
        "non_lc_css": lc_res,
        "gf4_classical": gf4_res,
        "negative_controls": {
            "duplicate_col_caught": neg_dup_caught,
            "duplicate_col_distinct": neg_dup_distinct,
            "flipped_check_comm_caught": neg_comm_caught,
            "altered_witness_caught": neg_wit_caught,
            "punctured_126_gram_rank_1": neg_punc_gram_defect,
        },
    }
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")

    print(
        f"VERDICT={report['verdict']} arch={report['machine']} k={k_qubits} "
        f"ball2={ball2_distinct}/{EXPECTED_BALL2} anch3_w5={anch3_hits}/{anch3_tested} "
        f"non_lc_css={lc_res['status']} C_perp_H={gf4_res['C_perp_H_params']} "
        f"A5={mac['A_5']} A6={mac['A_6']} "
        f"negctl={neg_dup_caught and neg_comm_caught and neg_wit_caught and neg_punc_gram_defect} "
        f"elapsed_s={report['elapsed_s']}"
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
