# Independent closed form of (8) by a change of variables, compared with ln(1+e)/e - e/(6(1+e)).
# I(e) = int_{[-1,1]^2} (1-|w1|)(1-|w2|) p_w(0) dw, p_w density of a w1 + b w2, a~U[0,e], b~U[1,1+e].
# p_w(0) != 0 only if w1 w2 < 0. By w -> -w symmetry, I = 2 * (w1>0, w2<0 part). Put |w2| = r w1:
# p_w(0) = ov(r)/(e^2 r w1), ov(r) = |[0,e] ∩ [r,(1+e)r]|, dw2 = w1 dr, and int_0^1 (1-w1)(1-r w1) dw1 = 1/2 - r/6.
import sympy as sp
e, r = sp.symbols('e r', positive=True)
I = 2/e**2 * (sp.integrate(e*(sp.Rational(1,2) - r/6), (r, 0, e/(1+e)))
              + sp.integrate((e/r - 1)*(sp.Rational(1,2) - r/6), (r, e/(1+e), e)))
target = sp.log(1+e)/e - e/(6*(1+e))
print("difference simplifies to:", sp.simplify(sp.expand_log(I - target, force=True)))
for ev in [sp.Rational(1,10), sp.Rational(1,20), sp.Rational(1,100)]:
    print(f"e={ev}: I={sp.N(I.subs(e,ev),15)}  closed form={sp.N(target.subs(e,ev),15)}  1-2e/3={sp.N(1-2*ev/3,15)}")
print("series:", sp.series(target, e, 0, 3))
# brute-force quadrature of the original 2-D integral as a third check
import numpy as np
def pw0(w1, w2, ev):
    lo1, hi1 = np.minimum(0, ev*w1), np.maximum(0, ev*w1)
    lo2, hi2 = np.minimum(-w2, -(1+ev)*w2), np.maximum(-w2, -(1+ev)*w2)
    ov = np.clip(np.minimum(hi1, hi2) - np.maximum(lo1, lo2), 0, None)
    with np.errstate(divide='ignore', invalid='ignore'):
        return np.where(w1*w2 != 0, ov/(ev*ev*np.abs(w1*w2)), 0.0)
ev = 0.1
# integrate in (w1, r) coordinates numerically on a fine grid (midpoint rule), w1 in (0,1), r in (0, e)
n1, nr = 2000, 4000
w1 = (np.arange(n1)+0.5)/n1
rr = (np.arange(nr)+0.5)/nr*ev
W1, R = np.meshgrid(w1, rr, indexing='ij')
W2 = -R*W1
val = (1-W1)*(1-np.abs(W2))*pw0(W1, W2, ev)*W1   # Jacobian dw2 = w1 dr
print(f"midpoint quadrature at e=0.1: {2*val.sum()/n1*(ev/nr):.6f}")
