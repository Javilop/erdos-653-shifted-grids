# Sanity checks for estimate (a): concentration of omega(|z|^2) over split primes.
import numpy as np, math, sys

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

# 1. Mertens for split primes: sum_{p<=z, p=1 mod 4} 2/p - loglog z -> constant
P = primes_upto(10**7)
sp = P[P % 4 == 1]
cs = np.cumsum(2.0 / sp)
print("== Mertens split primes: sum 2/p - loglog z")
for z in [10**3, 10**4, 10**5, 10**6, 10**7]:
    i = np.searchsorted(sp, z, side='right') - 1
    print(f"  z=1e{int(round(math.log10(z)))}: {cs[i] - math.log(math.log(z)):+.5f}")

# 2. Independent model bound E Z^{2k} <= (2k)! e^k (mu/k)^k <= (32 k mu)^k for k <= mu.
#    Use many Bernoullis with small means summing to mu (worst case ~ Poisson).
print("== Independent model: log10 of E Z^{2k} vs Chernoff (2k)! e^k (mu/k)^k vs (32 k mu)^k")
from mpmath import mp, mpf, factorial, e as E, log10
mp.dps = 50
def centered_moments_poisson_binomial(lams, kmax):
    # exact distribution of sum of independent Bernoullis via DP (truncate far tail)
    nmax = int(sum(lams) * 6 + 60)
    dist = np.zeros(nmax + 1); dist[0] = 1.0
    for lam in lams:
        dist[1:] = dist[1:] * (1 - lam) + dist[:-1] * lam
        dist[0] *= (1 - lam)
    mu = sum(lams)
    vals = np.arange(nmax + 1) - mu
    return mu, [float(np.sum(dist * vals**(2*k))) for k in range(1, kmax + 1)]
for mu_target in [10, 40, 120]:
    lams = [2.0 / p for p in sp[:200000] if 2.0 / p < 0.5]
    # take enough split primes to reach mu_target (rescale by repeating the list of small means)
    acc, L = 0.0, []
    while acc < mu_target:
        for lam in lams:
            L.append(lam); acc += lam
            if acc >= mu_target: break
    mu, mom = centered_moments_poisson_binomial(L, min(int(mu_target), 25))
    for k in [1, 2, 5, 10, 25]:
        if k > mu or k > len(mom): continue
        ch = factorial(2*k) * E**k * (mpf(mu)/k)**k
        b32 = (32 * k * mpf(mu))**k
        print(f"  mu={mu:7.2f} k={k:3d}: model {math.log10(mom[k-1]):8.3f}  chernoff {float(log10(ch)):8.3f}  (32kmu)^k {float(log10(b32)):8.3f}")

# 3. Base of the tail: 128 k mu / Delta0^2 with k=400h, Delta0=S/(64h), mu<=S, h^3/S -> 1e-12
base = 128*400*64**2*1e-12
print("== tail base limit 128*400*64^2*1e-12 =", base,
      " -> (base)^k with k=400h is exp(-%.0f h); with the paper's bound base < 1e-3 it is exp(-%.0f h)"
      % (-400*math.log(base), 400*math.log(1e3)))

# 4. Empirical distribution of omega(|z|^2) on the box [-X,X]^2 (all split primes),
#    and box moments of the truncated centred sum vs the independent model.
X = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
Nmax = 2 * X * X
om = np.zeros(Nmax + 1, dtype=np.int16)
for p in sp[sp <= Nmax]:
    om[p::p] += 1
xs = np.arange(-X, X + 1)
x2 = (xs * xs).astype(np.int64)
norms = (x2[:, None] + x2[None, :]).ravel()
norms = norms[norms > 0]
w = om[norms].astype(np.float64)
print(f"== Box X={X}: {norms.size} nonzero vectors; mean omega={w.mean():.4f}, var={w.var():.4f}, loglogX={math.log(math.log(X)):.4f}")
# independent-model mean over all split p <= 2X^2: sum (2p-1)/p^2
lam_all = np.array([(2.0*p - 1)/p**2 for p in sp[sp <= Nmax]])
print(f"   model mean sum lambda_p (p<=2X^2) = {lam_all.sum():.4f}, model var = {(lam_all*(1-lam_all)).sum():.4f}")
for t in [1, 2, 3, 4, 5]:
    print(f"   P(|omega-mean|>={t}) = {np.mean(np.abs(w - w.mean()) >= t):.5f}")
# truncated sum over split primes <= Yt (small set) : box centred moments vs model
for Yt in [13, 30, 60]:
    ps = [int(p) for p in sp if p <= Yt]
    lam = [(2.0*p - 1)/p**2 for p in ps]
    cnt = np.zeros(norms.size)
    for p in ps:
        cnt += (norms % p == 0)
    mu = sum(lam)
    c = cnt - mu
    _, mod = centered_moments_poisson_binomial(lam, 3)
    box = [float(np.mean(c**(2*k))) for k in (1, 2, 3)]
    print(f"   primes<= {Yt} {ps}: box moments {['%.5f'%v for v in box]}  model {['%.5f'%v for v in mod]}")
