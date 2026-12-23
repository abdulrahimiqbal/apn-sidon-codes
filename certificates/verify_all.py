#!/usr/bin/env python3
"""
Independent standard-library verifier for all explicit code certificates:
  - code287_gold_x3.json : [287, 270, 5]_2 (Gold x^3 core, quasi-perfect, covering radius 3)
  - code287_gs_f8.json   : [287, 270, 5]_2 (Grauman-Sobolev F_8 core, quasi-perfect, covering radius 3)
  - code1086_h5.json     : [1086, 1065, 5]_2 (Subfield infinite family S_5 at r=21)
"""
import json, os

def gf2_rank(cols):
    pivs = []
    for v in cols:
        x = v
        for p in pivs:
            x = min(x, x ^ p)
        if x:
            pivs.append(x)
            pivs.sort(reverse=True)
    return len(pivs)

def verify_cert(path, check_covering=False):
    d = json.load(open(path))
    cols = d["columns"]
    n, k, r = d["n"], d["k"], d["r"]
    assert len(cols) == n, f"len mismatch: {len(cols)} != {n}"
    col_set = set(cols)
    assert 0 not in col_set and len(col_set) == n, "zero or duplicate column"
    # Verify all pair sums distinct and disjoint from cols (=> d >= 5)
    pair_sums = set()
    for i in range(n):
        ci = cols[i]
        for j in range(i + 1, n):
            s = ci ^ cols[j]
            assert s not in col_set, f"weight-3 dependence at ({i},{j})"
            assert s not in pair_sums, f"weight-4 dependence at ({i},{j})"
            pair_sums.add(s)
    assert len(pair_sums) == n * (n - 1) // 2
    # Verify exact binary rank
    rk = gf2_rank(cols)
    assert rk == r and n - rk == k, f"rank mismatch: {rk} vs {r}"
    # Verify explicit weight-5 codeword witness (=> d = 5 exact)
    w = d["witness_zero_based"]
    assert len(w) == 5 and len(set(w)) == 5
    xor5 = 0
    for idx in w:
        xor5 ^= cols[idx]
    assert xor5 == 0, "weight-5 witness failed"
    extra = ""
    if check_covering:
        cov = bytearray(1 << r)
        cov[0] = 1
        for c in cols:
            cov[c] = 1
        for s in pair_sums:
            cov[s] = 1
        for s in pair_sums:
            for c in cols:
                cov[s ^ c] = 1
        uncov = sum(1 for v in cov if v == 0)
        assert uncov == 0, f"covering radius > 3 ({uncov} uncovered)"
        extra = ", covering_radius=3 (quasi-perfect)"
    print(f"[PASS] {d['name']}: [{n}, {k}, 5]_2 (r={rk}, pair_sums={len(pair_sums)}{extra})")

if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    verify_cert(os.path.join(here, "code287_gold_x3.json"), check_covering=True)
    verify_cert(os.path.join(here, "code287_gs_f8.json"), check_covering=True)
    verify_cert(os.path.join(here, "code1086_h5.json"), check_covering=False)
    print("ALL CERTIFICATES INDEPENDENTLY VERIFIED!")
