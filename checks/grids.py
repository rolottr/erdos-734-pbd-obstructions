"""Finite tests of the subfamily degree and signed incidence inequalities."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import isqrt
import json
import sys

HIGH = 4
LOW = 2


def check(ok, label):
    if not ok:
        print("VIOLATION: " + label)
        raise SystemExit(10)


def partitions(n):
    edges = list(combinations(range(n), 2))
    choices = [[] for _ in edges]
    for k in range(2, n):
        for block in combinations(range(n), k):
            mask = sum(1 << edges.index(pair) for pair in combinations(block, 2))
            choices[(mask & -mask).bit_length()-1].append((mask, block))

    def visit(rest, used):
        if not rest:
            yield used
            return
        for mask, block in choices[(rest & -rest).bit_length()-1]:
            if mask & rest == mask:
                yield from visit(rest ^ mask, used + [block])

    yield from visit((1 << len(edges))-1, [])


def pencil(groups):
    n = 1+sum(groups)
    rays, start = [], 1
    for g in groups:
        rays.append([0]+list(range(start, start+g)))
        start += g
    within = {p for b in rays for p in combinations(b, 2)}
    return n, rays+[p for p in combinations(range(n), 2) if p not in within]


def degrees(n, blocks):
    r = [0]*n
    for b in blocks:
        for x in b:
            r[x] += 1
    return r


def check_high(n, blocks, a, factor=HIGH):
    c = Counter(p for b in blocks for p in combinations(sorted(b), 2))
    check(c == Counter(combinations(range(n), 2)), "pair count")
    r = degrees(n, blocks)
    high = {i for i in range(n) if r[i] > 2*a}
    check(len(high) < a, "too many exceptional points")
    cost = sum(Fraction(1, len(b)-1) for b in blocks)
    private = Fraction(0)
    for x in high:
        p = [b for b in blocks if high.intersection(b) == {x}]
        check(2*len(p) >= r[x], "few private blocks")
        c = sum(Fraction(1, len(b)-1) for b in p)
        check(len(p)**2 <= n*c, "reciprocal Cauchy bound")
        private += c
    hsq = sum(r[x]**2 for x in high)
    check(private <= cost, "overlap in private blocks")
    check(hsq <= factor*n*private, "exceptional degree square sum")
    return high, cost


def check_family(n, blocks, f, a, high, cost):
    d = degrees(n, f)
    low = [d[x] for x in range(n) if x not in high]
    vlow = len(low)*sum(t*t for t in low)-sum(low)**2
    check(vlow <= len(low)*LOW*a*len(f), "ordinary degree variance")
    err = n*sum(t*t for t in d)-sum(d)**2
    bound = LOW*a*len(f)+HIGH*n*cost
    check(0 <= err <= n*bound, "total subfamily variance")
    ordered = len(f)*(len(f)-1)+sum(d)-sum(t*t for t in d)
    direct = sum(1 for b in f for c in f if set(b).isdisjoint(c))
    check(ordered == direct, "disjoint pair count")
    check(n*ordered+err == n*(len(f)*(len(f)-1)+sum(d))-sum(d)**2,
          "disjoint discrepancy")
    return err


def signed(n, low, high):
    m = len(low)
    il, ih = sum(map(len, low)), sum(map(len, high))
    cross = sum(1 for b in low for c in high if set(b).isdisjoint(c))
    lhs = (ih-il)**2
    rhs = n*(ih+il-2*m+2*cross)
    check(lhs <= rhs, "signed incidence estimate")


def rectangles(n, blocks, planted=False):
    """Double centering uses n² as the common denominator."""
    d = degrees(n, blocks)
    sizes = {tuple(sorted(pair)): len(b) for b in blocks for pair in combinations(b, 2)}
    functions = [lambda x, y: 0, lambda x, y: 1, lambda x, y: int(x < y)]
    functions += [lambda x, y, t=t: int(sizes.get((min(x, y), max(x, y))) == t)
                  for t in sorted(set(map(len, blocks)))]
    for fn in functions:
        vals = [[fn(x, y) for y in range(n)] for x in range(n)]
        row = list(map(sum, vals))
        col = list(map(sum, zip(*vals)))
        total = sum(row)
        cent = [[n*n*vals[x][y] - n*(row[x]+col[y]) + total
                 for y in range(n)] for x in range(n)]
        if planted and total:
            cent[0][0] += 1
        check(all(sum(r) == 0 for r in cent), "row centering")
        check(all(sum(c) == 0 for c in zip(*cent)), "column centering")
        first = [[sum(cent[x][y] for x in u) for y in range(n)] for u in blocks]
        lhs = sum(sum(row[y] for y in w)**2 for row in first for w in blocks)
        rhs = sum((d[x]-1)*(d[y]-1)*cent[x][y]**2 for x in range(n) for y in range(n))
        check(lhs == rhs, "rectangle identity")
        check(rhs <= 4*n**4*sum(d)**2, "rectangle bound")


def scale_check(n, blocks, cap):
    check(len(blocks) >= n, "de Bruijn-Erdos")
    check(sum(len(b)*(len(b)-1) for b in blocks) == n*(n-1), "pair budget")
    # Take C = cap / sqrt(n), so both cutoffs below are rational.
    large = [b for b in blocks if 4*cap*(len(b)-1) >= n]
    check(2*len(large) > n, "too few macroscopic blocks")
    check(any(not set(u).isdisjoint(w) for u, w in combinations(large, 2)), "missing axes")
    for f in (blocks, large):
        inc = sum(map(len, f))
        for t in (Fraction(1, 2), Fraction(len(f), 2*cap), Fraction(n, 4*cap)):
            check(t*(len(f)-t*cap) <= inc, "incidence cutoff")
    # b <= (sqrt(n)+1)*cap+n, squared only when its left difference is positive.
    check(max(0, len(blocks)-cap-n)**2 <= n*cap**2, "block budget")


def check_design(n, blocks, exhaustive):
    m = len(blocks)
    a = isqrt(m-1)+1
    high, cost = check_high(n, blocks, a)
    rectangles(n, blocks)
    cap = max(Counter(map(len, blocks)).values())
    scale_check(n, blocks, cap)
    check(cost <= cap*sum(Fraction(1, j) for j in range(1, n)), "harmonic bound")
    ordered = sorted(blocks, key=len)
    if exhaustive:
        fs = (f for k in range(m+1) for f in combinations(blocks, k))
    else:
        fs = (blocks, ordered[:m//3], ordered[m//2:], [b for b in blocks if 0 in b])
    numf, nums = 0, 0
    worst = 0
    for f in fs:
        worst = max(worst, check_family(n, blocks, f, a, high, cost))
        numf += 1
    if exhaustive:
        for k in range(1, m//2+1):
            for f in combinations(blocks, k):
                rest = [b for b in blocks if b not in f]
                for g in combinations(rest, k):
                    signed(n, f, g)
                    nums += 1
    else:
        for k in {m//4, m//2}:
            signed(n, ordered[:k], ordered[-k:])
            nums += 1
    return numf, nums, worst, len(high)


def field_partition(m, planted=False):
    """Cosets of a two-size partition of the additive group of F_Q²."""
    q = 2**m
    poly = {3: 0b1011, 4: 0b10011}[m]

    def mul(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            x <<= 1
            if x >= q:
                x ^= poly
            y >>= 1
        return out

    def trace(x):
        t = 0
        for _ in range(m):
            t ^= x
            x = mul(x, x)
        check(t in (0, 1), "field trace")
        return t

    dirs = [set(range(q)), {q*x for x in range(q)}]
    dirs += [{q*x+mul(b, x) for x in range(q)} for b in range(q) if trace(b)]
    dirs += [{q*x+mul(a, mul(x, x)) for x in range(q) if not trace(mul(a, x))}
             for a in range(1, q)]
    if planted:
        dirs[-1].add(1)
    check(Counter(v for d in dirs for v in d if v) == Counter(range(1, q*q)),
          "difference partition")
    blocks = []
    for d in dirs:
        check(all((x ^ y) in d for x in d for y in d), "additive closure")
        rest = set(range(q*q))
        while rest:
            x = min(rest)
            b = {x ^ v for v in d}
            check(b <= rest, "overlap in cosets")
            rest -= b
            blocks.append(tuple(sorted(b)))
    check(Counter(map(len, blocks)) == {q: (q//2+2)*q, q//2: (q-1)*2*q}, "field sizes")
    return blocks


def profile(n, family, full, degree, local, inc, k, a0, cap):
    f = len(family)
    check(max(degree) <= k, "grid degree")
    errors = [n*(f-1-local[l]) - (inc-n)*len(l) for l in family]
    for l, e in zip(family, errors):
        check(e == sum(n*degree[x]-inc for x in l), "cell residual identity")
    energy = sum(x*x for x in errors)
    gram = sum((h-1)*(n*d-inc)**2 for h, d in zip(full, degree))
    check(energy <= gram <= 4*n*n*a0*a0*(f+k*k), "profile energy")
    if inc < n:
        return 0
    items = [(local[l], abs(e)) for l, e in zip(family, errors)]
    observed = set(local.values())
    gaps = {abs(x-y) for x in observed for y in observed} if n <= 17 else {0}
    total = sum(map(abs, errors))
    check(total**2 <= f*energy, "absolute error Cauchy")
    for w in gaps:
        close = charged = 0
        for x, e in items:
            count = 0
            for y, other in items:
                if abs(x-y) <= w:
                    close += 1
                    if other <= e:
                        count += 1
            check((inc-n)*count <= cap*(inc-n+2*w*n+4*e), "charge radius")
            charged += count
        check(close <= 2*charged, "pair charging with ties")
        check((inc-n)*close <= 2*cap*(f*(inc-n+2*w*n)+4*total), "collision bound")
    checked = 0
    counts = sorted(local.values())
    for s in range(cap+2, f+1):
        width = min(counts[i+s-1]-counts[i] for i in range(f-s+1))
        for r in range(1, (s-cap)//2+1):
            t = (s-2*r)//cap
            gap = (inc-n)*t-n*width
            if gap > 0:
                check(r*gap**2 <= 4*energy, "interval dispersion")
                checked += 1
    return checked


def pasch(n, blocks, planted=False, origin=False):
    """Enumerate both crossing lines and exterior witnesses for each ordered pair of axes."""
    by_pair = {frozenset(pair): frozenset(b) for b in blocks for pair in combinations(b, 2)}
    cap = max(Counter(map(len, blocks)).values())
    a0 = isqrt(len(blocks)-1)+1
    _, cost = check_high(n, blocks, a0)
    axes = successes = failures = intervals = 0
    full = degrees(n, blocks)
    choices = [frozenset(b) for b in blocks if not origin or 0 in b]
    for u in choices:
        for w in choices:
            if len(u & w) != 1:
                continue
            axes += 1
            g = {(y, z): by_pair[frozenset((y, z))] for y in u-w for z in w-u}
            family = set(g.values())
            f = (len(u)-1)*(len(w)-1)
            check(f == len(family), "coincident cells")
            local = dict.fromkeys(family, 0)
            hits = misses = 0
            for (y, z), l in g.items():
                for (yy, zz), r in g.items():
                    if y == yy or z == zz:
                        continue
                    if l.isdisjoint(r):
                        misses += 1
                        local[l] += 1
                    else:
                        hits += 1
                        check(len(l & r) == 1 and (l & r).isdisjoint(u | w), "sixth point")
            direct = sum(1 for l in family for r in family if l.isdisjoint(r))
            degree = degrees(n, family)
            external = [degree[x] for x in range(n) if x not in u | w]
            inc = sum(map(len, family))
            intervals += profile(n, family, full, degree, local, inc, max(len(u), len(w))-1, a0, cap)
            check(sum(external) == inc - 2*f, "interior incidence count")
            check(sum(d*(d-1) for d in external) == hits, "exterior count")
            check(misses == direct, "Veblen defect")
            den = f*(len(u)-2)*(len(w)-2)
            check(hits+misses == den, "eligible grid denominator")
            if planted:
                check(hits < den, "planted strict Pasch cap on a complete plane")
            err = n*(f*(f-1)+inc-direct)-inc**2
            check(0 <= err <= n*(LOW*a0*f + HIGH*n*cost), "Pasch discrepancy")
            for r in range(1, f//2+1):
                t = (f-2*r)//cap
                if t > 0:
                    check((r*t)**2 <= n*(inc-2*r+direct), "Pasch defect bound")
            successes += hits
            failures += misses
    if n == 17:
        check(intervals > 0, "missing positive profile gap")
        print(f"n=17 positive interval cases={intervals}")
    return axes, successes, failures


def binary_space(d):
    return sorted({tuple(sorted((i-1, j-1, (i ^ j)-1)))
                   for i, j in combinations(range(1, 2**d), 2)})


def self_test(control):
    if "--rectangle" in sys.argv:
        rectangles(7, binary_space(3), planted=not control)
    elif "--field" in sys.argv:
        field_partition(3, planted=not control)
    elif "--pasch" in sys.argv:
        pasch(7, binary_space(3), planted=not control)
    else:
        n, b = pencil([23, 1])
        check_high(n, b, 5, HIGH if control else Fraction(1, 2))
    print("CONTROL_OK")


def main():
    if "--self-test" in sys.argv:
        self_test("--control" in sys.argv)
        return
    digest = sha256()
    for n, expected in ((3, 1), (4, 5), (5, 31)):
        results = []
        for b in partitions(n):
            stats = check_design(n, b, True)
            pasch(n, b)
            results.append(stats)
            digest.update(json.dumps([n, b, stats], separators=(",", ":")).encode())
        check(len(results) == expected, "reference count")
        print(json.dumps({"n": n, "designs": len(results),
                          "families": sum(f for f, _, _, _ in results),
                          "signed": sum(s for _, s, _, _ in results)}, sort_keys=True))
    print(digest.hexdigest())
    binary = binary_space(4)
    for n, b in [pencil([23, 1]), pencil([1, 2, 3, 4, 5]), (15, binary)]:
        _, _, worst, exceptional = check_design(n, b, False)
        print(f"n={n} b={len(b)} exceptional={exceptional} "
              f"max_variance_sum={worst}/{n}={worst/n:.6f}")
    affine = [tuple(x*3+(a*x+b)%3 for x in range(3)) for a in range(3) for b in range(3)]
    affine += [tuple(x*3+y for y in range(3)) for x in range(3)]
    for n, b in [pencil([23, 1]), pencil([1, 2, 3, 4, 5]), (7, binary_space(3)),
                 (9, affine), (15, binary)]:
        axes, hits, misses = pasch(n, b)
        print(f"n={n} axes={axes} successes={hits} failures={misses}")
    mask = ["11111", "10110", "10011", "11100", "10011"]
    points = [(x, y) for x in range(5) for y in range(5) if mask[x][y] == "1"]
    plane = [tuple(i for i, (x, y) in enumerate(points) if (a*x+c)%5 == y)
             for a in range(5) for c in range(5)]
    plane += [tuple(i for i, (x, y) in enumerate(points) if x == c) for c in range(5)]
    check(len(points) == 17, "mask size")
    print("punctured affine", pasch(len(points), [b for b in plane if len(b) >= 2]))
    for m in (3, 4):
        b = field_partition(m)
        n = 2**(2*m)
        check_high(n, b, isqrt(len(b)-1)+1)
        scale_check(n, b, max(Counter(map(len, b)).values()))
        print(f"field m={m} n={n} hist={sorted(Counter(map(len, b)).items())}")
        if m == 3:
            print("origin grids", pasch(n, b, origin=True))
            extended = []
            inf = {}
            for block in b:
                if len(block) == 8:
                    direction = tuple(sorted(x ^ block[0] for x in block))
                    extended.append(block + (inf.setdefault(direction, n+len(inf)),))
                else:
                    extended.append(block)
            infinity = tuple(sorted(inf.values()))
            extended.append(infinity)
            check_high(n+len(inf), extended, isqrt(len(extended)-1)+1)
            rectangles(n+len(inf), extended)
            for u in extended[:-1]:
                if len(u) == 9:
                    f = [l for l in extended if (set(u)-set(infinity)).intersection(l)
                         and (set(infinity)-set(u)).intersection(l)]
                    check(len(f) == 8*(len(inf)-1) and all(len(l) == 9 for l in f),
                          "exceptional infinity axis")
            print("extended", n+len(inf), len(extended))
    for scale in [4, 16, 256, 65536, 10**8]:
        for offset in (-1, 0, 1):
            n = scale**2+offset
            a = isqrt(n-1)+1
            check((a-1)**2 < n <= a*a, "threshold rounding")
            if n-1 > 2*a:
                check((n-1)**2 <= HIGH*n*(n-1), "near-pencil asymptotics")
    for cap in (Fraction(1, 3), Fraction(2), Fraction(7, 2), Fraction(100)):
        for delta in (1/(4*cap), Fraction(1, 8), Fraction(1)):
            d = delta**4/(4*cap)
            q = max(1, 2/d)
            scale = 2*cap+1
            top = scale/delta
            f = (delta*q)**2
            s = delta**2*q/(2*cap)
            check(s*(f-s*cap*q) == d*q**3, "mean floor scaling")
            check(d*q-1 >= d*q/2, "positive eventual denominator")
            check((q+1)*cap*q+q*q <= scale*q*q, "block count scaling")
            if f <= scale*q*q:
                check(delta*q <= top*q, "grid scaling")
    print("PASS")


if __name__ == "__main__":
    main()
