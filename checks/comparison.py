#!/usr/bin/env python3
"""Finite checks for the three column families in the distance-count construction.

Run with Python 3.10+ and the standard library. The integer weights model the
unrounded comparison and balance weights, with one unit per name bit. Actual
small primes test the separate shift identities, not the asymptotic sizes of
the primes. Constant-weight words here realize the allowed overlap boundary
for m <= 6. These tests do not prove existence for arbitrary m or the rate.
"""

from fractions import Fraction
from itertools import combinations, count
from math import gcd, isqrt, prod


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def reject(reason, test, *args):
    try:
        test(*args)
    except ValueError as exc:
        if str(exc) == reason:
            return
        raise
    raise RuntimeError(f"negative control passed unexpectedly: {reason}")


def words(m):
    """Sparse rows, first A then B. Missing entries are zero."""
    t = 1 << m
    rows = []
    for u in range(2 * t):
        side, i = divmod(u, t)
        row = {}
        for j in range(m):
            bit = (i >> (m - 1 - j)) & 1
            prefix = i >> (m - j)
            row[j] = 1 + (prefix if bit == side else t + u)
        if side:
            for j in range(16 * m):
                # The first 4m-1 positions agree, then each column is injective.
                letter = 0 if j < 4 * m - 1 else (i + j) % 64
                row[m + 64 * j + letter] = 1
        for j in range(m + 1):
            if (u >> j) & 1:
                row[1025 * m + j] = 1
        rows.append(row)
    return rows


def support(a, b):
    return frozenset(j for j in a.keys() | b.keys() if a.get(j, 0) != b.get(j, 0))


def bands(m, rows):
    t = 1 << m
    degree = [0] * (2 * t)
    seen = [set() for _ in rows]
    for u, v in combinations(range(2 * t), 2):
        cols = support(rows[u], rows[v])
        comp = sum(j < m for j in cols)
        bal = sum(m <= j < 1025 * m for j in cols)
        if u < t <= v:
            k = v - t
            missing = set(range(m)) - cols
            target = {m - (u ^ k).bit_length()} if u < k else set()
            check(missing == target, "first difference")
            check(bal == 16 * m, "cross balance")
        # Scale the threshold gamma*S to 128m^2. U becomes 32m, V becomes 6m+1.
        weight = 32 * m * comp + (6 * m + 1) * bal + (len(cols) - comp - bal)
        gap = weight - 128 * m * m
        high = u >= t or (v >= t and u >= v - t)
        check((gap > 0) == high, "threshold")
        check(9 * (m + 1) * abs(gap) >= 128 * m * m, "margin")
        if u >= t:
            check(bal > 24 * m, "within-B separation")
        degree[u] += gap > 0
        degree[v] += gap > 0
        seen[u].add(cols)
        seen[v].add(cols)
    check(degree == [*range(1, t + 1), *range(2 * t - 1, t - 1, -1)], "degrees")
    check(all(len(s) == 2 * t - 1 for s in seen), "repeated modulus")
    return sum(map(len, seen)) // 2


def primes():
    for p in count(13, 2):
        if all(p % j for j in range(3, isqrt(p) + 1, 2)):
            yield p


def check_atoms():
    for p in (13, 17, 19, 23):
        allowed = {(x, y) for x in range(1, p) for y in range(1, p)
                   if (x*x + y*y) % p}
        for c in range(1, p):
            check({(c*x % p, c*y % p) for x, y in allowed} == allowed, "atom law")


def shifts(bad=None):
    rows = words(2)
    # All-zero columns never affect a difference and may be dropped.
    active = sorted(set().union(*rows))
    p = dict(zip(active, primes()))
    vectors = {j: (k, 2*k) for k, j in enumerate(active, 1)}
    if bad == "isotropic":
        vectors[0] = (1, 5)  # 1+25 is zero modulo 13.
    if bad == "zero":
        vectors[0] = (0, 1)
    points = []
    for row in rows:
        points.append(tuple(sum(Fraction(a * vectors[j][d], p[j])
                                for j, a in row.items()) % 1 for d in (0, 1)))
    tests = 0
    for u, v in combinations(range(len(rows)), 2):
        a, b = rows[u], rows[v]
        cols = support(a, b)
        q = prod(p[j] for j in cols)
        for dx, dy in ((0, 0), (7, -11), (-3, 5)):
            x = points[u][0] - points[v][0] + dx
            y = points[u][1] - points[v][1] + dy
            check(x.denominator == y.denominator == q, "coordinate denominator")
            z = (int(q*x), int(q*y))
            for j in cols:
                scale = (a.get(j, 0) - b.get(j, 0)) * (q // p[j])
                if bad == "sign":
                    scale = -scale
                check(all((z[d] - scale * vectors[j][d]) % p[j] == 0
                          for d in (0, 1)), "CRT residue")
            check(gcd(z[0]**2 + z[1]**2, q) == 1, "norm unit")
            check((x*x + y*y).denominator == q*q, "distance denominator")
            tests += 1
    return tests


def main():
    pairs = sum(bands(m, words(m)) for m in range(1, 7))
    check_atoms()
    cases = shifts()

    m, t = 2, 4
    rows = words(m)
    rows[t][0] = rows[0][0]
    reject("first difference", bands, m, rows)
    unnamed = [{j: x for j, x in row.items() if j < 1025 * m} for row in words(m)]
    reject("repeated modulus", bands, m, unnamed)
    rows = words(m)
    # Force B_1 to use the balance word of B_0, retaining its own name.
    rows[t + 1] = {j: x for j, x in rows[t + 1].items() if not m <= j < 1025 * m}
    rows[t + 1].update({j: x for j, x in rows[t].items() if m <= j < 1025 * m})
    reject("threshold", bands, m, rows)
    reject("norm unit", shifts, "isotropic")
    reject("coordinate denominator", shifts, "zero")
    reject("CRT residue", shifts, "sign")
    print(f"PASS m=1..6: {pairs} row pairs, {cases} rational differences, "
          "4 scalar-invariance tests, 6 negative controls rejected")


if __name__ == "__main__":
    main()
