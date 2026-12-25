# (c): check of (8): I(eps) = int_{[-1,1]^2} (1-|w1|)(1-|w2|) p_w(0) dw, where p_w is the density of
# a w1 + b w2, a~U[0,eps], b~U[1,1+eps].  Closed form claimed here: E_{a,b} int f_{a,b}^2
# = ln(1+eps)/eps - eps/(6(1+eps)), with f_{a,b} the density of aU+bV.  Also checks F_Delta properties.
import numpy as np, math
rng = np.random.default_rng(3)
def pw0(w1, w2, eps):
    # density at 0 of a w1 + b w2: need a w1 = -b w2. overlap of intervals w1*[0,eps] and -w2*[1,1+eps]
    lo1, hi1 = np.minimum(0, eps*w1), np.maximum(0, eps*w1)
    lo2, hi2 = np.minimum(-w2, -(1+eps)*w2), np.maximum(-w2, -(1+eps)*w2)
    ov = np.clip(np.minimum(hi1, hi2) - np.maximum(lo1, lo2), 0, None)
    return ov / (eps*eps*np.abs(w1*w2) + 1e-300)
for eps in [0.05, 0.1, 0.2, 0.5]:
    n = 4_000_000
    w1 = rng.uniform(0, 1, n) - rng.uniform(0, 1, n)       # density (1-|w|) on [-1,1]
    w2 = rng.uniform(0, 1, n) - rng.uniform(0, 1, n)
    vals = pw0(w1, w2, eps)
    I = vals.mean(); se = vals.std()/math.sqrt(n)
    cf = math.log(1+eps)/eps - eps/(6*(1+eps))
    print(f"eps={eps}: Monte Carlo I = {I:.4f} ± {se:.4f}   closed form {cf:.4f}   (<= 1)")
# F_Delta(t) = E (1-|t+W|/K)_+, W = sum of two differences of uniforms on {0..D-1}
for D, K in [(40, 6), (100, 9)]:
    p1 = np.convolve(np.ones(D)/D, np.ones(D)/D)           # one difference (shifted)
    p2 = np.convolve(p1, p1)
    for name, p in [('one diff', p1), ('two diffs', p2)]:
        off = (len(p) - 1)//2
        ts = np.arange(-4*D, 4*D + 1)
        F = np.array([sum(p[i]*max(0, 1-abs(t + i - off)/K) for i in range(len(p))) for t in ts])
        print(f"D={D} K={K} {name}: sum_t F = {F.sum():.6f} (K={K}), max F = {F.max():.5f} vs K/D={K/D:.5f}, "
              f"max|dF| = {np.abs(np.diff(F)).max():.6f} vs K/D^2={K/D**2:.6f}, support within [-3D,3D]: {np.all(F[np.abs(ts)>3*D]==0)}")
