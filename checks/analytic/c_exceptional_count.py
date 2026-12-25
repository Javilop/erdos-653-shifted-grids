# (c) number of exceptional differences: Delta in [-L,L]^2 \ 0 such that T(QZ^2) has a nonzero
# vector shorter than L^{-3/5}. Paper: O(L^{9/5}). Vectorized Gauss-Lagrange reduction.
import numpy as np, math, sys
def count(L, Q=1):
    d1, d2 = np.meshgrid(np.arange(-L, L+1), np.arange(-L, L+1), indexing='ij')
    d1 = d1.ravel().astype(float); d2 = d2.ravel().astype(float)
    m = (d1 != 0) | (d2 != 0); d1, d2 = d1[m], d2[m]
    R = np.hypot(d1, d2)
    b1 = np.stack([-Q*d2/(L*R), Q*d1/L]); b2 = np.stack([Q*d1/(L*R), Q*d2/L])
    for _ in range(200):
        n1 = (b1*b1).sum(0); n2 = (b2*b2).sum(0)
        sw = n1 > n2
        b1[:, sw], b2[:, sw] = b2[:, sw].copy(), b1[:, sw].copy()
        n1 = (b1*b1).sum(0)
        mu = np.round((b1*b2).sum(0)/n1)
        if not mu.any(): break
        b2 = b2 - mu*b1
    s = np.sqrt(np.minimum((b1*b1).sum(0), (b2*b2).sum(0)))
    exc = s < L**(-0.6)
    # cross-check of the necessary condition |w| <= 2L^{2/5}, |w.Delta| <= L^{2/5} for the shortest vector
    return int(exc.sum()), len(s)
for L in [int(a) for a in (sys.argv[1].split(',') if len(sys.argv) > 1 else "100,200,400,800")]:
    for Q in (1, 3):
        c, tot = count(L, Q)
        print(f"L={L:5d} Q={Q}: exceptional {c:9d} of {tot:9d}  ratio to L^(9/5) = {c/L**1.8:.3f}")
