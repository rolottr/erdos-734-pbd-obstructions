#!/usr/bin/env python3
r"""Exact deterministic verifier for Erdős #734 finite witnesses.

Independently verifies (with exact integer arithmetic):
  1. MaxClass_3^4 (N = 81 = 3^4) non-abelian H_i S_i coarse-spectrum PBD ({3:27, 6:81, 9:54}).
  2. MaxClass_5^4 (N = 625 = 5^4) two non-subgroup H_i S_i exact partitions of G \ [G,G] (horiz & diff_lines).
  3. F_25 \rtimes C_3 (N = 75) zero-center Frobenius PBD ({3:25, 5:45, 6:150}).
  4. Z_5 (N = 25, B=4) all-quadratic & Z_7 (N = 49, B=6) nonuniform A-translated PBDs.
  5. Sidon RDF family [p-1, 3^{(p-1)/3}] in F_p^2 \ ({0}xF_p) for all primes p == 1 (mod 6) <= 103,
     plus exact p=7 [5,4,3,2,2] nonuniform Sidon RDF.
  6. Quadratic-cone flock binary-hole PBD on GF(16), m = 5 (N = 80, 517 blocks, flat {2:128, 3:128, 4:128, 5:128, 16:5}).
  7. Mixed paired-fiber + ordinary-row PBD on Z_5 x F_2^3 (N = 40, 72 blocks, zero vertical fibers, {2:4, 4:24, 5:16, 6:24, 8:4}).
  8. Semi-regular F_3^3 PBD with |H|=9 subgroup (N = 54, 222 blocks, {2:54, 3:54, 4:54, 5:27, 6:27, 9:6}).
  9. Heis(F_3) x C_3 order-81 non-abelian PBD (N = 81, 333 blocks, {3:162, 6:162, 9:9}).
"""
import argparse
import sys
from collections import Counter


def verify_pbd_blocks(n: int, blocks: list[tuple[int, ...]], label: str) -> Counter:
    """Exact verification of Finset.IsPairwiseBalancedDesign on Fin n."""
    seen_blocks = set()
    pair_counts = {}
    for blk in blocks:
        if len(blk) < 2 or len(blk) >= n:
            raise ValueError(f"VIOLATION: {label} invalid block size {len(blk)} for n={n}")
        if len(set(blk)) != len(blk):
            raise ValueError(f"VIOLATION: {label} duplicate point in block")
        if any(x < 0 or x >= n for x in blk):
            raise ValueError(f"VIOLATION: {label} point out of range")
        sb = tuple(sorted(blk))
        if sb in seen_blocks:
            raise ValueError(f"VIOLATION: {label} duplicate block {sb}")
        seen_blocks.add(sb)
        for i in range(len(sb)):
            u = sb[i]
            for j in range(i + 1, len(sb)):
                pair = (u, sb[j])
                pair_counts[pair] = pair_counts.get(pair, 0) + 1
                if pair_counts[pair] > 1:
                    raise ValueError(f"VIOLATION: {label} pair {pair} covered > 1 time")
    expected_pairs = n * (n - 1) // 2
    if len(pair_counts) != expected_pairs:
        raise ValueError(f"VIOLATION: {label} covered {len(pair_counts)} != {expected_pairs} pairs")
    return Counter(len(b) for b in seen_blocks)


def mc_mul(p: int, i: int, j: int) -> int:
    p2, p3 = p * p, p * p * p
    a1, b1, c1, t1 = i % p, (i // p) % p, (i // p2) % p, i // p3
    a2, b2, c2, t2 = j % p, (j // p) % p, (j // p2) % p, j // p3
    a, b, c = a2, b2, c2
    for _ in range(t1):
        a, b = (a + b) % p, (b + c) % p
    return ((a1 + a) % p) + p * ((b1 + b) % p) + p2 * ((c1 + c) % p) + p3 * ((t1 + t2) % p)


def check_maxclass_81(fault: str = "") -> dict:
    p, N = 3, 81
    base = [
        ([0, 4, 8], [72, 28, 1]),
        ([0, 32, 62], [12, 0, 25]),
        ([0, 10, 20], [2, 33]),
        ([0, 11, 19], [8, 34]),
        ([0, 16, 23], [56, 4]),
        ([0, 1, 2], [0]),
    ]
    if fault == "mc81_corrupt_rep":
        base[0] = ([0, 4, 8], [72, 28, 2])
    blocks = []
    for H, S in base:
        HS = {mc_mul(p, h, s) for h in H for s in S}
        if len(HS) != len(H) * len(S):
            raise ValueError("VIOLATION: mc81 H*S overlap")
        orb = {tuple(sorted(mc_mul(p, g, x) for x in HS)) for g in range(N)}
        blocks.extend(orb)
    hist = verify_pbd_blocks(N, blocks, "MaxClass_3^4")
    if dict(sorted(hist.items())) != {3: 27, 6: 81, 9: 54}:
        raise ValueError(f"VIOLATION: mc81 unexpected hist {dict(hist)}")
    return {"N": N, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def check_maxclass_625(fault: str = "") -> dict:
    p, N = 5, 625
    # Precompute multiplication table for p=5
    mul = [[mc_mul(p, i, j) for j in range(N)] for i in range(N)]
    inv = [0] * N
    for i in range(N):
        for j in range(N):
            if mul[i][j] == 0:
                inv[i] = j
                break
    sols = {
        "horiz_5^5": [
            ([0, 40, 55, 95, 110], [397, 142, 511, 250, 7]),
            ([0, 35, 70, 80, 115], [20, 139, 505, 382, 261]),
            ([0, 25, 50, 75, 100], [271, 506, 131, 375, 24]),
            ([0, 49, 68, 87, 106], [127, 251, 510, 18, 376]),
            ([0, 47, 69, 86, 108], [252, 500, 397, 132, 1]),
        ],
        "diff_lines_5^5": [
            ([0, 143, 259, 398, 510], [22, 37, 50, 91, 105]),
            ([0, 153, 306, 465, 606], [16, 45, 52, 82, 110]),
            ([0, 179, 363, 409, 589], [0, 49, 66, 86, 109]),
            ([0, 207, 275, 487, 561], [18, 27, 64, 99, 107]),
            ([0, 230, 331, 427, 542], [24, 47, 73, 97, 124]),
        ],
    }
    if fault == "mc625_corrupt":
        sols["diff_lines_5^5"][0] = ([0, 143, 259, 398, 510], [22, 37, 50, 91, 106])
    out = {}
    for name, base in sols.items():
        diffs = set()
        for H, S in base:
            HS = {mul[h][s] for h in H for s in S}
            if len(HS) != 25:
                raise ValueError(f"VIOLATION: {name} |HS|={len(HS)} != 25")
            # Confirm NOT a subgroup coset
            s0i = inv[S[0]]
            shifted = {mul[x][s0i] for x in HS}
            if all(mul[x][y] in shifted for x in shifted for y in shifted):
                raise ValueError(f"VIOLATION: {name} unexpectedly a subgroup coset")
            for s1 in S:
                s1i = inv[s1]
                for s2 in S:
                    for h in H:
                        d = mul[mul[s1i][h]][s2]
                        if d == 0:
                            continue
                        if d < 25:
                            raise ValueError(f"VIOLATION: {name} hit commutator [G,G] at {d}")
                        if d in diffs:
                            raise ValueError(f"VIOLATION: {name} duplicate difference {d}")
                        diffs.add(d)
        if len(diffs) != 600:
            raise ValueError(f"VIOLATION: {name} covered {len(diffs)} != 600")
        out[name] = {"N": N, "non_commutator_covered": len(diffs), "all_non_subgroup": True}
    return out


def check_frob_75(fault: str = "") -> dict:
    # G = F_25 \rtimes C_3, F_25 = F_5[t]/(t^2 - 2)
    def fadd(a, b): return (a % 5 + b % 5) % 5 + 5 * ((a // 5 + b // 5) % 5)
    def fmul(a, b):
        a0, a1, b0, b1 = a % 5, a // 5, b % 5, b // 5
        return (a0 * b0 + 2 * a1 * b1) % 5 + 5 * ((a0 * b1 + a1 * b0) % 5)
    alpha = 12
    pows = [1, alpha, fmul(alpha, alpha)]
    if fmul(pows[2], alpha) != 1:
        raise ValueError("VIOLATION: alpha^3 != 1 in F_25")

    def gmul(x, y):
        v1, t1 = x % 25, x // 25
        v2, t2 = y % 25, y // 25
        return fadd(v1, fmul(pows[t1], v2)) + 25 * ((t1 + t2) % 3)

    # 3 lines of size 5 (t=0) + 7 C_3-orbits from Vs
    lines = [[fmul(c, g) for c in range(5)] for g in pows]
    Vs = [[0, 5], [4, 6], [1, 9], [10, 20], [12, 23], [13, 22], [15]]
    if fault == "frob75_corrupt":
        Vs[0] = [0, 6]
    blocks = []
    for L in lines:
        orb = {tuple(sorted(gmul(g, x) for x in L)) for g in range(75)}
        blocks.extend(orb)
    for V in Vs:
        HS = {gmul(25 * t, v) for t in range(3) for v in V}
        orb = {tuple(sorted(gmul(g, x) for x in HS)) for g in range(75)}
        blocks.extend(orb)
    hist = verify_pbd_blocks(75, blocks, "F25_x_C3")
    if dict(sorted(hist.items())) != {3: 25, 5: 45, 6: 150}:
        raise ValueError(f"VIOLATION: frob75 unexpected hist {dict(hist)}")
    return {"N": 75, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def check_translated_pbds(fault: str = "") -> dict:
    # 1. q=5 all-quadratic B=4 witness (L=13, 2:4 3:4 4:4 5:1) -> N=25 PBD ({2:20, 3:20, 4:20, 5:10} with 5 cols)
    q5_templates = [
        (2, 0, [1, 2, 3, 4]), (2, 4, [0, 1, 2, 3, 4]), (1, 1, [0, 1, 3]), (0, 0, [0, 1]),
        (2, 1, [0, 1, 2, 4]), (1, 0, [1, 3]), (0, 1, [0, 3, 4]), (2, 3, [1, 2, 3, 4]),
        (0, 2, [0, 2, 3]), (2, 2, [0, 1, 2, 4]), (4, 1, [0, 2, 3]), (4, 2, [0, 4]), (0, 0, [3, 4]),
    ]
    if fault == "quad5_corrupt":
        q5_templates[0] = (2, 1, [1, 2, 3, 4])
    blocks25 = [tuple(x * 5 + y for y in range(5)) for x in range(5)]  # 5 columns
    for c, a, D in q5_templates:
        for b in range(5):
            blocks25.append(tuple(x * 5 + (c * x * x + a * x + b) % 5 for x in D))
    h25 = verify_pbd_blocks(25, blocks25, "Z5_quad_B4")

    # 2. q=7 nonuniform B=6 witness (L=14, 2:5 5:1 6:6 7:2) -> N=49 PBD ({2:35, 5:7, 6:42, 7:21})
    q7_rows = [
        [0, 0, 2, 3, 4, 0, 6], [0, 4, 3, 1, 0, 6, 1],
        [None, 0, 0, 2, 0, 4, 0], [0, None, 6, 5, 5, 5, 2], [0, 1, 5, 2, 6, None, 4],
        [0, 3, 4, None, 2, 4, 5], [0, 5, 1, 4, None, 3, 3], [0, 6, None, 6, 1, 2, 0],
        [0, None, 0, 0, 3, 1, None],
        [None, 0, None, None, None, 6, None], [None, 0, None, None, 1, None, None],
        [None, 0, None, 5, None, None, None], [None, 0, 5, None, None, None, None],
        [0, 2, None, None, None, None, None],
    ]
    blocks49 = [tuple(x * 7 + y for y in range(7)) for x in range(7)]
    for row in q7_rows:
        for b in range(7):
            blocks49.append(tuple(x * 7 + (h + b) % 7 for x, h in enumerate(row) if h is not None))
    h49 = verify_pbd_blocks(49, blocks49, "Z7_B6")
    return {"Z5_quad_B4": dict(sorted(h25.items())), "Z7_B6": dict(sorted(h49.items()))}


def check_sidon_rdfs(fault: str = "") -> dict:
    # 1. Infinite family [p-1, 3^{(p-1)/3}] for all primes p == 1 (mod 6) <= 103
    primes_1mod6 = [p for p in range(7, 104) if p % 6 == 1 and all(p % d for d in range(2, int(p**0.5) + 1))]
    for p in primes_1mod6:
        w = next(x for x in range(1, p) if (x * x - x + 1) % p == 0)
        sets = [[(x, (x * x) % p) for x in range(1, p)]]
        sub = set()
        cur = 1
        for _ in range(6):
            sub.add(cur)
            cur = (cur * w) % p
        seen = set()
        for c in range(1, p):
            if c in seen:
                continue
            for s in sub:
                seen.add((c * s) % p)
            sets.append([(0, 0), (c, (c * c) % p), ((c * w) % p, (-c * c * w * w) % p)])
            sets.append([(0, 0), (c, (-c * c) % p), ((c * w) % p, (c * c * w * w) % p)])
        if fault == "rdf_corrupt" and p == 7:
            sets[1][2] = (sets[1][2][0], (sets[1][2][1] + 1) % p)
        diffs = set()
        tot = 0
        for T in sets:
            for i in range(len(T)):
                for j in range(len(T)):
                    if i == j:
                        continue
                    dx = (T[i][0] - T[j][0]) % p
                    dy = (T[i][1] - T[j][1]) % p
                    if dx == 0:
                        raise ValueError(f"VIOLATION: RDF p={p} hit vertical axis")
                    diffs.add((dx, dy))
                    tot += 1
        if tot != p * (p - 1) or len(diffs) != p * (p - 1):
            raise ValueError(f"VIOLATION: RDF p={p} failed exact partition ({len(diffs)}/{p*(p-1)})")

    # 2. Exact p=7 [5, 4, 3, 2, 2] nonuniform RDF
    p7_sets = [
        [(0, 2), (1, 4), (2, 4), (3, 5), (4, 1)],
        [(0, 4), (1, 3), (2, 0), (4, 5)],
        [(0, 5), (4, 0), (5, 5)],
        [(2, 1), (4, 0)],
        [(0, 5), (3, 5)],
    ]
    diffs7 = set()
    tot7 = 0
    for T in p7_sets:
        for i in range(len(T)):
            for j in range(len(T)):
                if i == j:
                    continue
                dx = (T[i][0] - T[j][0]) % 7
                dy = (T[i][1] - T[j][1]) % 7
                if dx == 0:
                    raise ValueError("VIOLATION: p=7 [5,4,3,2,2] vertical axis")
                diffs7.add((dx, dy))
                tot7 += 1
    if tot7 != 42 or len(diffs7) != 42:
        raise ValueError("VIOLATION: p=7 [5,4,3,2,2] failed exact partition")
    return {"primes_verified": len(primes_1mod6), "max_prime": max(primes_1mod6), "p7_54322": True}


def check_flock_80(fault: str = "") -> dict:
    # Quadratic-cone flock binary-hole PBD on V = {0..4} x GF(16) (N = 80 points), GF(16) = F_2[t]/(t^4+t+1)
    q, m = 16, 5
    mul = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            r, aa, bb = 0, a, b
            for _ in range(4):
                if bb & 1:
                    r ^= aa
                aa <<= 1
                if aa & q:
                    aa ^= 0b10011
                bb >>= 1
            mul[a][b] = r
    U = [6, 9, 10, 13, 11]
    V = [4, 5, 3, 9, 12]
    W = [0, 4, 12, 8, 14]
    P = [0x8833, 0x4411, 0x2222, 0xCC22, 0x9900]
    if fault == "flock80_corrupt":
        W = [0, 4, 12, 8, 15]
    blocks = [tuple(x * q + y for y in range(q)) for x in range(m)]
    for b in range(q):
        Db = [x for x in range(m) if not ((P[x] >> b) & 1)]
        if len(Db) < 2:
            continue
        b2 = mul[b][b]
        for e in (0, 1):
            for t in range(q):
                blocks.append(tuple(x * q + (mul[b2][U[x]] ^ mul[b][V[x]] ^ (e * W[x]) ^ t) for x in Db))
    hist = verify_pbd_blocks(m * q, blocks, "Flock_GF16_m5")
    if dict(sorted(hist.items())) != {2: 128, 3: 128, 4: 128, 5: 128, 16: 5}:
        raise ValueError(f"VIOLATION: flock80 unexpected hist {dict(hist)}")
    return {"N": m * q, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def check_mixed_paired_40(fault: str = "") -> dict:
    # Mixed paired-fiber + ordinary-row PBD on V = Z_5 x F_2^3 (N = 40, zero vertical fibers!)
    q, m = 8, 5
    grp = {
        1: [3, 3, 2, 3, 2],
        2: [0, 1, 1, 1, 0],
        3: [0, 0, 3, 3, 0],
        4: [1, 0, 1, 1, 1],
        5: [0, 0, 0, 2, 2],
        6: [2, 0, 0, 2, 0],
        7: [2, 0, 2, 0, 0],
    }
    f = {
        1: [7, 3, 1, 7, 6],
        2: [3, 7, 2, 6, 2],
        3: [2, 0, 5, 7, 7],
        4: [4, 0, 0, 3, 4],
        5: [3, 5, 1, 7, 7],
        6: [2, 3, 3, 6, 6],
        7: [6, 3, 7, 4, 5],
    }
    ords = [
        ([0, 1, 2, 3, 4], [7, 0, 2, 2, 0]),
        ([0, 1, 2, 3, 4], [2, 2, 1, 4, 0]),
    ]
    if fault == "mixed40_corrupt":
        ords[0] = ([0, 1, 2, 3, 4], [6, 0, 2, 2, 0])
    blocks = []
    for b in range(1, q):
        groups = {}
        for x in range(m):
            groups.setdefault(grp[b][x], []).append(x)
        seen = set()
        cosets = []
        for c in range(q):
            if c not in seen:
                cosets.append((c, c ^ b))
                seen.add(c)
                seen.add(c ^ b)
        for S in groups.values():
            for c1, c2 in cosets:
                blocks.append(tuple(x * q + y for x in S for y in (c1 ^ f[b][x], c2 ^ f[b][x])))
    for S, g in ords:
        for c in range(q):
            blocks.append(tuple(x * q + (c ^ g[x]) for x in S))
    hist = verify_pbd_blocks(m * q, blocks, "MixedPaired_F2_3_m5")
    if dict(sorted(hist.items())) != {2: 4, 4: 24, 5: 16, 6: 24, 8: 4}:
        raise ValueError(f"VIOLATION: mixed40 unexpected hist {dict(hist)}")
    return {"N": m * q, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def check_semireg_54(fault: str = "") -> dict:
    # Semi-regular F_3^3 PBD on V = Z_2 x F_3^3 (N = 54, |H| = 9 subgroup {a0 = 0}, R = 8 templates)
    def gadd(u, v):
        return ((u % 3 + v % 3) % 3) + 3 * (((u // 3) % 3 + (v // 3) % 3) % 3) + 9 * ((u // 9 + v // 9) % 3)
    templates = [
        ([], [9, 10]),
        ([8], [20]),
        ([4], [12, 26]),
        ([13, 15], [20]),
        ([6, 14], [0, 26]),
        ([3, 23], [2, 3, 22]),
        ([5, 21, 25], [3]),
        ([1, 24, 26], [14, 19, 21]),
    ]
    if fault == "semireg54_corrupt":
        templates[7] = ([1, 24, 26], [14, 19, 22])
    blocks = []
    for x in range(2):
        for a0 in range(3):
            blocks.append(tuple(x * 27 + (a0 + 3 * a1 + 9 * a2) for a1 in range(3) for a2 in range(3)))
    for c0, c1 in templates:
        for g in range(27):
            blocks.append(tuple([gadd(u, g) for u in c0] + [27 + gadd(v, g) for v in c1]))
    hist = verify_pbd_blocks(54, blocks, "SemiReg_F3_3_m2")
    if dict(sorted(hist.items())) != {2: 54, 3: 54, 4: 54, 5: 27, 6: 27, 9: 6}:
        raise ValueError(f"VIOLATION: semireg54 unexpected hist {dict(hist)}")
    return {"N": 54, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def check_heis_cp_81(fault: str = "") -> dict:
    # Heis(F_3) x C_3 (order 81) exact PBD: Z(G) cosets (size 9) + 12 noncentral templates [2^6, 1^6] (c=3, e=6)
    def gmul(a, b):
        x1, y1, z1, w1 = a % 3, (a // 3) % 3, (a // 9) % 3, a // 27
        x2, y2, z2, w2 = b % 3, (b // 3) % 3, (b // 9) % 3, b // 27
        return ((x1 + x2) % 3) + 3 * ((y1 + y2) % 3) + 9 * ((z1 + z2 + x1 * y2) % 3) + 27 * ((w1 + w2) % 3)
    def enc(x, y, z, w):
        return x + 3 * y + 9 * z + 27 * w
    tmpls = [
        ((2, 2, 0, 0), [51, 75]), ((0, 1, 2, 1), [52, 53]), ((2, 0, 2, 1), [54, 39]),
        ((2, 2, 0, 1), [40, 64]), ((2, 1, 1, 0), [14, 8]),  ((0, 2, 1, 0), [27, 70]),
        ((1, 0, 2, 1), [70]),     ((2, 2, 2, 1), [63]),     ((0, 1, 2, 1), [30]),
        ((2, 0, 1, 1), [13]),     ((2, 1, 2, 1), [19]),     ((1, 2, 2, 1), [18]),
    ]
    if fault == "heiscp81_corrupt":
        tmpls[0] = ((2, 2, 0, 0), [51, 76])
    Z = [enc(0, 0, z, w) for z in range(3) for w in range(3)]
    blocks = list({tuple(sorted(gmul(g, x) for x in Z)) for g in range(81)})
    for hgen, S in tmpls:
        hg = enc(*hgen)
        H = [0, hg, gmul(hg, hg)]
        HS = {gmul(h, s) for h in H for s in S}
        if len(HS) != 3 * len(S):
            raise ValueError("VIOLATION: heiscp81 H*S overlap")
        blocks.extend({tuple(sorted(gmul(g, x) for x in HS)) for g in range(81)})
    hist = verify_pbd_blocks(81, blocks, "HeisF3_x_C3")
    if dict(sorted(hist.items())) != {3: 162, 6: 162, 9: 9}:
        raise ValueError(f"VIOLATION: heiscp81 unexpected hist {dict(hist)}")
    return {"N": 81, "blocks": len(blocks), "hist": dict(sorted(hist.items()))}


def run_all(fault: str = "") -> dict:
    return {
        "mc81": check_maxclass_81(fault),
        "mc625": check_maxclass_625(fault),
        "frob75": check_frob_75(fault),
        "translated": check_translated_pbds(fault),
        "sidon_rdfs": check_sidon_rdfs(fault),
        "flock80": check_flock_80(fault),
        "mixed40": check_mixed_paired_40(fault),
        "semireg54": check_semireg_54(fault),
        "heiscp81": check_heis_cp_81(fault),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true", help="Run negative-control planted fault tests + positive control.")
    args = ap.parse_args()
    if args.self_test:
        faults = ["mc81_corrupt_rep", "mc625_corrupt", "frob75_corrupt", "quad5_corrupt", "rdf_corrupt", "flock80_corrupt", "mixed40_corrupt", "semireg54_corrupt", "heiscp81_corrupt"]
        for f in faults:
            try:
                run_all(fault=f)
                print(f"SELF_TEST_FAILED: fault {f} was not caught!", file=sys.stderr)
                sys.exit(1)
            except ValueError as e:
                if "VIOLATION:" not in str(e):
                    print(f"SELF_TEST_FAILED: missing VIOLATION prefix for {f}: {e}", file=sys.stderr)
                    sys.exit(1)
                print(f"CAUGHT {f}: {e}")
        res = run_all(fault="")
        print("CONTROL_OK", res)
        sys.exit(0)
    try:
        res = run_all(fault="")
        print("ALL_VERIFIED_OK", res)
    except ValueError as e:
        print(str(e), file=sys.stderr)
        sys.exit(10)


if __name__ == "__main__":
    main()
