# Estimate (c), Section 3.2 of the paper: lattice slopes versus continuous slopes, one difference at a time.
#   lattice average:    E_{A in QZ∩[0,eL], B in QZ∩[L,(1+e)L]} F(A*D1 + B*D2 + d)
#   continuous average: the same with A, B continuous uniform (trapezoid law of A*D1 + B*D2).
# For nonexceptional Delta the gap is compared with K*eta/(e^2 L R), where eta is the diameter of a
# reduced cell of T(QZ^2) (bound (7) with e^-2; the paper states e^-4). For every Delta the larger of
# the two averages is compared with the universal bound (K/(e^2 L))(1/R + Q/L).
# Usage: python3 c_lattice_vs_continuous.py [L] [Q]      (needs NumPy)
import math
import sys

import numpy as np

rng = np.random.default_rng(653)
L = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
Q = int(sys.argv[2]) if len(sys.argv) > 2 else 1
e = 0.05
D = int(e * L)
K = max(1, int(math.sqrt(math.log(L))))

p1 = np.convolve(np.ones(D), np.ones(D)) / D**2   # one dither difference, support -(D-1)..(D-1)
p2 = np.convolve(p1, p1)                            # two dither differences


def kernel(p):
    off = (len(p) - 1) // 2
    tent = np.maximum(0, 1 - np.abs(np.arange(-K, K + 1)) / K)
    return np.convolve(p, tent), off + K            # F(t) at integer t, array offset


F1, O1 = kernel(p1)
F2, O2 = kernel(p2)


def F_of(Delta):
    return (F1, O1) if (Delta[0] == 0 or Delta[1] == 0) else (F2, O2)


As = np.arange(0, int(e * L) + 1, Q)
Bs = np.arange(((L + Q - 1) // Q) * Q, int((1 + e) * L) + 1, Q)


def lattice_avg(Delta, d):
    F, o = F_of(Delta)
    idx = (As[:, None] * Delta[0] + Bs[None, :] * Delta[1] + d).ravel() + o
    ok = (idx >= 0) & (idx < len(F))
    return F[idx[ok]].sum() / idx.size


def cont_avg(Delta, d, sub=16):
    F, o = F_of(Delta)
    ts = (np.arange(-o * sub, (len(F) - o) * sub) + 0.5) / sub   # fine grid on the support of F
    Fi = np.interp(ts, np.arange(-o, len(F) - o), F)              # F is linear between integers
    a0, a1 = sorted((0.0, e * L * Delta[0]))
    b0, b1 = sorted((L * Delta[1], (1 + e) * L * Delta[1]))
    la, lb = a1 - a0, b1 - b0
    x = ts - d
    if la == 0:
        dens = ((x >= a0 + b0) & (x <= a0 + b1)) / lb
    elif lb == 0:
        dens = ((x >= a0 + b0) & (x <= a1 + b0)) / la
    else:
        dens = np.clip(np.minimum(a1, x - b0) - np.maximum(a0, x - b1), 0, None) / (la * lb)
    return (Fi * dens).sum() / sub


def reduced_cell(Delta):
    R = math.hypot(*Delta)
    T = np.array([[-Delta[1] / (L * R), Delta[0] / (L * R)], [Delta[0] / L, Delta[1] / L]])
    b1, b2 = T @ np.array([Q, 0.0]), T @ np.array([0.0, Q])
    while True:                                                    # Gauss-Lagrange reduction
        if b1 @ b1 > b2 @ b2:
            b1, b2 = b2, b1
        mu = round((b1 @ b2) / (b1 @ b1))
        if mu == 0:
            break
        b2 = b2 - mu * b1
    return math.sqrt(b1 @ b1), math.sqrt(b1 @ b1) + math.sqrt(b2 @ b2)


# Differences that can share a bin lie in the cone D2/D1 in [-e, 0]; others have probability 0.
cands = []
for _ in range(150):
    D1 = int(rng.integers(1, L)) * int(rng.choice([-1, 1]))
    cands.append((D1, -int(round(rng.uniform(0, 1.05 * e) * D1))))
cands += [tuple(int(c) for c in rng.integers(-40, 41, 2)) for _ in range(30)]
cands += [(0, 1), (1, 0), (0, 7), (5, 0), (1, 1), (3, -2), (0, L - 1), (L - 1, 0), (2, L // 3), (L // 2, 1)]

print(f"L={L} e={e} Q={Q} D={D} K={K}: {len(As)}x{len(Bs)} lattice slopes")
worst_ne = worst_u = 0.0
n_exc, rel = 0, []
for Delta in cands:
    if Delta == (0, 0):
        continue
    R = math.hypot(*Delta)
    d = int(rng.integers(-3, 4))
    lat, con = lattice_avg(Delta, d), cont_avg(Delta, d)
    s, eta = reduced_cell(Delta)
    worst_u = max(worst_u, max(lat, con) / ((K / (e * e * L)) * (1 / R + Q / L)))
    if s < L ** (-0.6):
        n_exc += 1
    else:
        worst_ne = max(worst_ne, abs(lat - con) / (K * eta / (e * e * L * R)))
        if con > 0:
            rel.append(abs(lat - con) / con)
print(f"nonexceptional: max |lattice - continuous| / (K eta/(e^2 L R)) = {worst_ne:.3g}")
print(f"all Delta: max probability / ((K/(e^2 L))(1/R + Q/L)) = {worst_u:.3g}")
print(f"exceptional among sampled: {n_exc}; nonexceptional with nonzero probability: {len(rel)}, "
      f"median relative gap {np.median(rel):.2e}, max {max(rel):.2e}")
