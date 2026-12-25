# Sanity check for estimate (b), display (2):
#   sum_{z != w in [-X,X]^2, |z|^2=|w|^2, z = w mod q} 2^{-omega(|z|^2)}  <<  (X^2/q) (loglog X)^2
# omega counts distinct prime divisors = 1 mod 4.  Also: the unweighted pair count for comparison,
# and a direct check of the parametrisation 4|z|^2 = (a^2+v^2)(q^2 g^2 + j^2).
import numpy as np, math, sys, random

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

Xs = [int(a) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [100, 200, 400, 800, 1200]
qs = [1, 3, 5, 7, 15, 21, 35, 105]
Xmax = max(Xs)
Nmax = 2 * Xmax * Xmax
P = primes_upto(Nmax)
sp = P[P % 4 == 1]
om = np.zeros(Nmax + 1, dtype=np.int8)
for p in sp:
    om[p::p] += 1
wt = np.power(2.0, -om.astype(np.float64))

print("X     q    weighted/(X^2/q)   unweighted/(X^2/q)   weighted/((X^2/q)(loglogX)^2)")
for X in Xs:
    xs = np.arange(-X, X + 1)
    for q in qs:
        if q > X: continue
        x2 = (xs * xs).astype(np.int64)
        N = (x2[:, None] + x2[None, :])
        rx = (xs % q).astype(np.int64)
        R = (rx[:, None] * q + rx[None, :])
        key = (N * (q * q) + R).ravel()
        key = key[N.ravel() > 0]
        u, c = np.unique(key, return_counts=True)
        nrm = u // (q * q)
        pairs = (c * (c - 1)).astype(np.float64)
        Wsum = float(np.sum(pairs * wt[nrm]))
        Usum = float(np.sum(pairs))
        base = X * X / q
        print(f"{X:5d} {q:4d}   {Wsum/base:10.4f}         {Usum/base:10.4f}          {Wsum/(base*math.log(math.log(X))**2):10.4f}")

# parametrisation check on random pairs
random.seed(1)
ok = 0
for _ in range(20000):
    q = random.choice([1, 3, 5, 15, 21])
    X = 300
    z = (random.randint(-X, X), random.randint(-X, X))
    # random w with same norm and same residue: search small
    n = z[0]**2 + z[1]**2
    found = None
    r = int(math.isqrt(n))
    for x in range(-r, r + 1):
        y2 = n - x*x
        y = math.isqrt(y2)
        for yy in {y, -y}:
            if yy*yy == y2 and (x, yy) != z and (x - z[0]) % q == 0 and (yy - z[1]) % q == 0:
                found = (x, yy); break
        if found: break
    if not found: continue
    w = found
    dx, dy = (z[0]-w[0])//q, (z[1]-w[1])//q
    g = math.gcd(dx, dy); a, v = dx//g, dy//g
    sx, sy = z[0]+w[0], z[1]+w[1]
    # z+w = j(-v,a)
    j = sy // a if a != 0 else -sx // v
    assert (sx, sy) == (-j*v, j*a), (z, w)
    assert 4*n == (a*a+v*v)*(q*q*g*g + j*j)
    ok += 1
print("parametrisation verified on", ok, "random same-norm congruent pairs")
