"""Small instances of the closed-set obstruction for Erdős 734."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import isqrt
import json
import sys

FACTOR = 6
SCALE = 2


def need(test, message):
    if not test:
        print("VIOLATION: " + message)
        raise SystemExit(10)


def designs(n):
    points = tuple(range(n))
    pairs = frozenset(combinations(points, 2))
    blocks = [(b, frozenset(combinations(b, 2)))
              for k in range(2, n) for b in combinations(points, k)]
    choices = {p: [(b, q) for b, q in blocks if p in q] for p in pairs}

    def extend(todo, prefix):
        if not todo:
            yield prefix
            return
        for b, q in choices[min(todo)]:
            if q <= todo:
                yield from extend(todo - q, prefix + (b,))

    yield from extend(pairs, ())


def plane(q):
    vertical = [tuple(q*x+y for y in range(q)) for x in range(q)]
    return vertical + [tuple(q*x+(a*x+b) % q for x in range(q))
                       for a in range(q) for b in range(q)]


def binary(d):
    return sorted({tuple(sorted((i-1, j-1, (i ^ j)-1)))
                   for i, j in combinations(range(1, 2**d), 2)})


def pair_map(points, blocks):
    lines = {}
    for block in blocks:
        need(len(block) == len(set(block)) and 2 <= len(block) < len(points)
             and set(block) <= points, "improper block")
        for p in combinations(sorted(block), 2):
            need(p not in lines, "repeated pair")
            lines[p] = frozenset(block)
    need(lines.keys() == set(combinations(sorted(points), 2)), "missing pair")
    return lines


def hull(seed, lines):
    out = set(seed)
    while True:
        enlarged = set(out)
        for p in combinations(sorted(out), 2):
            enlarged.update(lines[p])
        if out == enlarged:
            return frozenset(out)
        out = enlarged


def weights(points, blocks, t):
    w = dict.fromkeys(points, Fraction(0))
    for b in blocks:
        if len(b) <= t:
            for z in b:
                w[z] += Fraction(1, len(b))
    return w


def check_subspace(points, blocks, s, m, t, threshold=Fraction(1, 2)):
    a = max((b for b in blocks if set(b) <= s), key=len)
    w = weights(points, blocks, t)
    for z in s.difference(a):
        need(w[z] >= threshold, "off longest block weight below threshold")
    d = len(points-s)
    exterior = [len(b)-1 for b in blocks if len(s.intersection(b)) == 1]
    need(sum(exterior) == len(s)*d, "crossing flags")
    need(sum(r*(r-1) for r in exterior) <= d*(d-1), "exterior pairs")
    if len(s) >= d:
        need(len(s) <= m, "large closed set")
    else:
        for r in {1, isqrt(d), d, d+1}:
            need(len(s)*d*r <= m*r**3+d*d, "crossing bound")


def check_design(n, blocks, all_sets=False):
    points = frozenset(range(n))
    lines = pair_map(points, blocks)
    m = max(Counter(map(len, blocks)).values())
    proper = set(lines.values())
    bad = {p: set(b) for p, b in lines.items()}
    for tri in combinations(range(n), 3):
        s = hull(tri, lines)
        if len(s) < n:
            proper.add(s)
            for x, y, z in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                bad[tri[x], tri[y]].add(tri[z])
    if all_sets:
        for k in range(2, n):
            for seed in combinations(range(n), k):
                s = hull(seed, lines)
                if len(s) == k:
                    proper.add(s)
    k = max(map(len, proper))
    t = isqrt(SCALE*k-1)+1
    w = weights(points, blocks, t)
    heavy = {z for z in points if 2*w[z] >= 1}
    need(len(heavy) <= 2*m*t, "heavy budget")
    for s in proper:
        check_subspace(points, blocks, s, m, t)
    for p, zs in bad.items():
        outside = zs - lines[p]
        need(len(outside) <= FACTOR*m*t, "generation estimate")
        need(len(outside) <= 3*len(heavy), "heavy transfer")
        charges = set()
        for z in sorted(outside-heavy):
            for x in p:
                e = lines[tuple(sorted((x, z)))]
                if e-heavy == {z} and len(e) >= 3:
                    key = (x, min(e-{x, z}))
                    need(key not in charges and key[1] in heavy, "invalid charge")
                    charges.add(key)
                    break
            else:
                need(False, "no exceptional charge")
    return (len(proper), max(len(v) for v in bad.values()), m, t)


def fuzz():
    # Tight integer list for the crossing inequality, on either side of a cutoff.
    for scale in (1, 2, 7, 31, 100, 10000, 10**8):
        for r in (1, scale, scale+1, 2*scale+1):
            for k in (max(1, r-1), r, r+1, 3*r):
                m = scale**2
                first = m*k*(k+1)//2
                second = m*k*(k-1)*(k+1)//3
                need(r*first <= m*r**3+second, "prefix threshold")
        for offset in (-1, 0, 1):
            k = max(1, scale**2+offset)
            t = isqrt(SCALE*k-1)+1
            need((t-1)**2 < SCALE*k <= t*t, "ceiling threshold")


def self_test(control):
    points = frozenset(range(4))
    blocks = [(0, 1, 2), (0, 3), (1, 3), (2, 3)]
    pair_map(points, blocks)
    check_subspace(points, blocks, frozenset((0, 1, 2)), 3, 3)
    tri = [(0, 1), (1, 2), (0, 2)]
    check_subspace(points, tri + [(i, 3) for i in range(3)],
                   frozenset((0, 1, 2)), 6, 3,
                   Fraction(1, 2) if control else Fraction(2))
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        self_test("--control" in sys.argv)
        return
    counts = {}
    digest = sha256()
    for n in range(3, 7):
        total = 0
        for blocks in designs(n):
            stats = check_design(n, blocks, True)
            digest.update(json.dumps([n, blocks, stats], separators=(",", ":")).encode())
            total += 1
        counts[n] = total
    need(counts[3] == 1 and counts[4] == 5, "reference counts")
    print(json.dumps({"labelled": counts, "sha256": digest.hexdigest()}, sort_keys=True))
    for n, b in [(7, binary(3)), (15, binary(4)), (9, plane(3)), (25, plane(5)),
                 (25, [(i, 24) for i in range(24)] + [tuple(range(24))])]:
        number, worst, m, t = check_design(n, b)
        print(f"n={n} hulls={number} max_bad={worst} M={m} T={t} "
              f"max_bad/n={worst}/{n}={worst/n:.6f} outside_bound={FACTOR*m*t}")
    fuzz()
    print("PASS")


if __name__ == "__main__":
    main()
