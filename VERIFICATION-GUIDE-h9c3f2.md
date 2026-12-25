# Verification guide for the analytic estimates (EPAD submission h9c3f2)

This guide is for a referee who wants to check the three steps that the
[EPAD review of h9c3f2](https://erdosproblemaday.com/submission/h9c3f2) read but did not
re-derive. Those steps are display (1) for the moment bound, display (2) for the weighted pair
count at large moduli, and display (6) for the smoothing inequality.

Line numbers refer to `paper.tex` at commit `b4ae861`. **The paper is unchanged.** This guide adds:

- a complete line-by-line derivation of each step, with explicit constants (§§0–3);
- a list of harmless slips in the text (§4);
- a Lean 4 file with the pointwise, finite and algebraic lemmas, `formal/AnalyticLemmas.lean`. It has 22 theorems, no `sorry`, and only the standard axioms;
- six numerical scripts in `checks/analytic/` (§5).

## Summary

- **All three estimates hold as stated.** No step needs a new idea.
- **Estimate (c) holds with room to spare.** Bound (7) holds with ε^{−2} in place of ε^{−4}. The main term (8) equals ln(1+ε)/ε − ε/(6(1+ε)) = 1 − 2ε/3 + O(ε²). So E Σ S_j(S_j − 1) ≤ (1 − 2ε/3 + O(ε²))MK.
- **Scope.** Theorem 1 is a rate for a question already answered qualitatively (see the README). The asymptotic assembly below is a written proof. Lean covers the elementary steps listed in §5.

## 0. Standing notation and four elementary tools

**Parameters (l.79–91).**
- h = m + 1 ~ 10^{−4}(log log n)^{1/3}, b = 2^h, ε = b^{−2} = 4^{−h}, M = L², S = log log L, γ = log 2. Hence h³/S → 10^{−12}.
- Every fixed power of b and of ε^{−1} is (log L)^{o(1)}.
- q is odd and squarefree, with q ≤ e^{100S} = (log L)^{100} and Σ_{p|q} 1/p ≤ 1. Put X = Lq. Then log X = log L + O(log log L), so log log X = S + o(1) uniformly in q.
- ω(a) is the number of distinct primes p ≡ 1 (mod 4) ("split primes") dividing a.

**T1 (Mertens for split primes).** Σ_{p ≤ z, p ≡ 1 (4)} 1/p = ½ log log z + O(1) for z ≥ 2.
- This is Mertens' theorem in the progression 1 mod 4 (Mertens 1874; see Montgomery–Vaughan, *Multiplicative Number Theory I*, Cor. 4.12, or K. S. Williams, *Mertens' theorem for arithmetic progressions*, J. Number Theory 6 (1974)).
- l.123 sketches the standard proof from L(1, χ₄) = π/4 ≠ 0 and Chebyshev's bound.
- Numerically the constant in Σ 2/p − log log z is −0.5735, stable up to z = 10⁷ (`checks/analytic/a_moments.py`).

**T2 (counting in residue classes).** Let f: ℤ^r → ℝ be periodic modulo d in each coordinate. Let B = Π_i [s_i, s_i + N_i) ∩ ℤ with every N_i ≥ d. Each interval meets each class modulo d in n_i(c) ∈ [N_i/d − 1, N_i/d + 1] points. So avg_B f = Σ_c f(c) Π_i n_i(c_i)/N_i, and:
- **(relative form)** if f ≥ 0, then avg_B f / avg_{(ℤ/d)^r} f ∈ [Π(1 − d/N_i), Π(1 + d/N_i)];
- **(absolute form)** if |f| ≤ 1, then |avg_B f − avg_{(ℤ/d)^r} f| ≤ Π(1 + d/N_i) − 1 ≤ e^{rd/min N_i} − 1.

**T3 (weighted Bonferroni and the coin device).** Lean (`formal/AnalyticLemmas.lean`): `bonferroni`, `coin`, `weight_le_bonferroni`. For 0 ≤ x ≤ 1, every n, and every even m:
- (1 − x)^n ≤ Σ_{j≤m} C(n,j)(−x)^j, and the inequality is reversed for odd m;
- consequently, for any finite set 𝒫 of split primes, every N ≠ 0 and every even m: 2^{−ω(N)} ≤ Π_{p∈𝒫}(1 − ½·1[p|N]) ≤ Σ_{S⊆𝒫, |S|≤m} (−½)^{|S|} Π_{p∈S} 1[p|N];
- the middle product is ≥ 0 at every N, including N = 0 (`coin_nonneg`).

**T4 (local density at a split prime).** Lean: `split_density`. For a prime p ≡ 1 (mod 4), x² + y² ≡ 0 (mod p) has exactly 2p − 1 solutions in (ℤ/p)². So λ_p := (2p − 1)/p² is the density of p | x² + y².

---

## 1. Estimate (a): concentration of ω(|z|²) (l.117–161)

**Claim.** Put Δ₀ = S/(64h). For all large n, uniformly in admissible q, all but at most 3(2X+1)²e^{−400h} nonzero z ∈ [−X,X]² ∩ ℤ² satisfy |ω(|z|²) − S| ≤ Δ₀.

The paper only needs O(X²e^{−390h}).

**Proof.**

1. **Choices.** Take k = 400h and Y = X^{1/(10k)}. Let ω_Y(z) = Σ_{p≤Y split} I_p(z), where I_p(z) = 1[p | |z|²], and put μ = Σ_{p≤Y split} λ_p.
   - By T1, μ = Σ 2/p + O(Σ 1/p²) = log log Y + O(1) = S − log(10k) + O(1).
   - In particular k ≤ μ ≤ S for large n, because k ≍ S^{1/3} and log(10k) → ∞. This is the condition u ≤ 1 used in step 4, which the paper does not state.

2. **Truncation.** If 0 < |z|² ≤ 2X², then |z|² has at most log(2X²)/log Y ≤ 21k prime factors above Y. So |ω(|z|²) − S| ≤ |ω_Y(z) − μ| + 21k + log(10k) + C₁.
   - Since S ≥ 10^{11}h³ for large n, 21k + log(10k) + C₁ ≤ S/(128h) = Δ₀/2.
   - Hence every exception has |ω_Y(z) − μ| ≥ Δ₀/2.

3. **The box equals the independent model up to 2X^{−3/5}.**
   - Expand (ω_Y − μ)^{2k} = Σ over (p₁, …, p_{2k}) of Π_i (I_{p_i} − λ_{p_i}). There are at most π(Y)^{2k} ≤ Y^{2k} = X^{1/5} tuples.
   - Each summand f has |f| ≤ 1 and is periodic modulo d = the product of the distinct primes in the tuple, with d ≤ X^{1/5}.
   - T2 (absolute form, r = 2, N = 2X+1) gives |avg_box f − avg_{(ℤ/d)²} f| ≤ 2X^{−4/5}.
   - By CRT, the events {p | x² + y²} for the distinct p | d are independent on (ℤ/d)², with probabilities λ_p (T4). So avg_{(ℤ/d)²} f = E Π_i(ξ_{p_i} − λ_{p_i}), with independent ξ_p ~ Bernoulli(λ_p); a repeated prime reuses the same ξ_p.
   - Summing: E_box(ω_Y − μ)^{2k} = E Z^{2k} + θ·2X^{−3/5}, where |θ| ≤ 1 and Z = Σ_p(ξ_p − λ_p). The zero vector may be included here.

4. **Moment of the model.** Take u = √(k/μ) ∈ (0, 1].
   - For each p, E e^{±u(ξ_p − λ_p)} ≤ e^{λ_p u²} (Lean, `formal/AnalyticLemmas.lean`: `bernoulli_mgf`). By independence, E e^{±uZ} ≤ e^{μu²}.
   - Since y^{2k}/(2k)! ≤ e^{y} + e^{−y} (Lean: `even_pow_div_factorial_le`), we get u^{2k} E Z^{2k} ≤ (2k)!(E e^{uZ} + E e^{−uZ}) ≤ 2(2k)! e^{μu²}.
   - Hence E Z^{2k} ≤ 2(2k)! e^k (μ/k)^k ≤ (32kμ)^k (Lean: `moment_constant`; in fact (24kμ)^k).

5. **Markov.** Since Δ₀ ≥ 2, the proportion of box points with |ω_Y − μ| ≥ Δ₀/2 is at most

   [(32kμ)^k + 2X^{−3/5}]·(4/Δ₀²)^k ≤ (128kμ/Δ₀²)^k + 2X^{−3/5}.

   - The base is 128kμ/Δ₀² = 2^{23}·25·h³μ/S² ≤ 2.1·10^8·h³/S → 2.097·10^{−4}.
   - Lean (`tail_base`): if h³ ≤ 2·10^{−12}S and μ ≤ S, the base is ≤ e^{−1}. So the first term is ≤ e^{−400h}. With the limiting base it is in fact e^{−3388h}.
   - X^{−3/5} ≤ L^{−3/5} ≤ e^{−400h}, since h = O((log log L)^{1/3}).
   - Multiplying by (2X+1)² gives the claim. ∎

**Uniformity in q.** λ_p and μ do not depend on q, and X enters only through log log X = S + o(1).

**Use in Lemma 1 (recalled; this step was checked in the EPAD review).** In the random box B_r each z has probability ≤ 2/q². So the expected number of exceptions in B_r is ≤ (2/q²)·3(2X+1)²e^{−400h} ≪ Me^{−400h}.

---

## 2. Estimate (b): the weighted equal-norm pair count (l.185–228)

**Claim (2).** With an absolute implied constant, uniformly in admissible q:

  Σ_{z≠w ∈ [−X,X]², |z|=|w|, z≡w (q)} 2^{−ω(|z|²)} ≪ (X²/q)(log log X)².

### 2.1 Parametrisation (l.200–208)

Let z ≠ w with z ≡ w (mod q) and |z| = |w|.
- Write z − w = q·c with c ∈ ℤ² \ {0}, g = gcd(c) ≥ 1 and (a,v) = c/g, which is primitive.
- |z|² = |w|² ⇔ (z − w)·(z + w) = 0 (Lean: `eq_norm_iff_orth`).
- So z + w is orthogonal to the primitive vector (a,v), hence z + w = j(−v, a) for some j ∈ ℤ (Lean: `orth_primitive`).
- Then 4|z|² = (a² + v²)(q²g² + j²) (Lean: `param_norm`), and (z,w) is determined by (a,v,g,j) (Lean: `param_injective`).
- Since 2 is not split, ω(|z|²) = ω(4|z|²) = ω((a²+v²)(q²g²+j²)).

**Ranges.** |z − w| ≤ 2√2X and |z + w| ≤ 2√2X. On the dyadic range T ≤ |(a,v)| < 2T (T = 2^i ≥ 1) this gives:
- |a|, |v| < 2T;
- 1 ≤ g ≤ 2√2X/(qT);
- |j| ≤ 2√2X/T;
- T ≤ 2√2X/q, so the range is empty for T > 4X/q.

Let 𝔅_T be the box of integer 4-tuples (a, v, g, j) defined by these ranges. It has at most (4T+1)²(4X/(qT))(8X/T + 1) ≤ 900X²/q points. For an upper bound we sum a nonnegative majorant of the weight over all of 𝔅_T, ignoring primitivity and the reconstruction conditions.

### 2.2 The sieve bound (3)

Put D = min(T, X/(qT)), and let m₀ be the least even integer ≥ 20 log log X.

**Claim (3).** avg_{𝔅_T} W ≤ C·m₀/(1 + log⁺D), where W is the majorant below.

**Case D ≤ 2^{2m₀}.** Use W ≤ 1. Then 1 ≤ 3m₀/(1 + log⁺ D), since 1 + log⁺D ≤ 1 + 2m₀ log 2 ≤ 3m₀.

**Case D > 2^{2m₀}.** Put Y = D^{1/(2m₀)} > 2 and 𝒫 = {split p ≤ Y, p ∤ q}. Write I_p = 1[p | (a²+v²)(q²g²+j²)].

1. **Majorant.** By T3, at every point of 𝔅_T (including those where the product vanishes):

   W := Π_{p∈𝒫}(1 − I_p/2) ≥ 2^{−ω} at genuine pairs, and W ≤ Σ_{S⊆𝒫, |S|≤m₀} (−½)^{|S|} Π_{p∈S} I_p.

   Averaging this pointwise inequality over 𝔅_T gives

   avg W ≤ Σ_{|S|≤m₀} (−½)^{|S|} avg_{𝔅_T}(Π_{p∈S} I_p).

2. **Local densities.**
   - For p ∤ q, the map (g, j) ↦ (qg, j) is a bijection of (ℤ/p)². So by T4, I_p has density ρ_p = 1 − (1 − λ_p)² on (ℤ/p)⁴. Since λ_p ≤ 2/p, we have 4/p − 4/p² ≤ ρ_p ≤ 4/p.
   - By CRT, the average of Π_{p∈S}I_p over (ℤ/d_S)⁴, where d_S = Π_{p∈S} p, is Π_{p∈S}ρ_p.

3. **Relative error, class by class.** This is the step l.220 compresses.
   - For |S| ≤ m₀ we have d_S ≤ Y^{m₀} = D^{1/2}.
   - Every side of 𝔅_T has at least D points: 4T+1 ≥ D for a and v; ⌊2√2X/(qT)⌋ ≥ D for g; 2⌊2√2X/T⌋+1 ≥ D for j.
   - Π_{p∈S}I_p ≥ 0, so T2 in **relative** form gives avg_{𝔅_T}(Π_{p∈S}I_p) = Π_{p∈S}ρ_p·(1 + θ_S·15D^{−1/2}), with |θ_S| ≤ 1.
   - An absolute error O(d_S/D) would not suffice, since Π ρ_p can be as small as about 4^{|S|}/d_S.

4. **Assembly.**

   avg W ≤ Σ_{|S|≤m₀}(−½)^{|S|}Πρ_p + 15D^{−1/2} Σ_{|S|≤m₀} 2^{−|S|}Πρ_p ≤ Π_{p∈𝒫}(1 − ρ_p/2) + Σ_{j>m₀} σ^j/j! + 15D^{−1/2}e^{σ},

   where σ = Σ_{p∈𝒫} ρ_p/2.
   - **First term.** Σ_{p∈𝒫} ρ_p/2 ≥ Σ_{split p≤Y} 2/p − Σ_{p|q} 2/p − O(1) ≥ log log Y − O(1), by T1 and Σ_{p|q} 1/p ≤ 1. So Π_{p∈𝒫}(1 − ρ_p/2) ≤ exp(−Σ ρ_p/2) ≤ C/log Y = 2Cm₀/log D. Dropping the primes p | q is allowed: removing factors ≤ 1 from the product only increases it, so W stays a majorant.
   - **Second term.** σ ≤ Σ_{split p ≤ X} 2/p ≤ log log X + C ≤ m₀/7 for large X. So each term with j > m₀ has 7σ ≤ j, and σ^j/j! ≤ 2^{−j} (Lean: `pow_div_factorial_le`). The tail is ≤ 2^{−m₀} ≤ (log X)^{−13} ≤ 1/log X ≤ m₀/log D.
   - **Third term.** e^{σ} ≤ C log Y, so 15D^{−1/2}e^{σ} ≤ C'D^{−1/2}log D ≤ C''/log D.

   Together: avg W ≤ C m₀/(1 + log⁺D). ∎(3)

### 2.3 Dyadic summation

Σ_pairs 2^{−ω} ≤ Σ_T |𝔅_T|·avg W ≤ 900(X²/q)·C m₀ Σ_{T=2^i ≤ 4X/q} 1/(1 + log⁺ D_T).

- With λ = log₂(X/q) = log₂ L we have log D_T ≥ min(i, λ − i)·log 2. So the last sum is ≤ 2Σ_{k=0}^{λ} 1/(1 + k log 2) + 3 ≪ log λ ≪ log log X.
- Since m₀ ≪ log log X, this gives (2). ∎

### 2.4 How (2) gives the large regime of Lemma 1 (recalled; checked in the EPAD review)

- |B_r| − N_r ≤ #(exceptional vectors in B_r) + #(ordered pairs z ≠ w of nonexceptional vectors in B_r with |z| = |w|).
- On nonexceptional norms, 1 ≤ 2^{−ω}·e^{γ(S+Δ₀)}. Each z lies in B_r with probability ≤ 2/q², and X² = Mq². So the expected pair count is ≤ (2/q²)e^{γ(S+Δ₀)}·C(X²/q)(S+1)² = 2CM(S+1)²e^{γ(S+Δ₀)}/q.
- If log q ≥ γS + γS/(9h), this is ≤ 2CM(S+1)²exp(−γ(1/9 − 1/64)S/h) = M·exp(−0.0662·S/h + O(log S)).
- Since S/h ≍ 10^{12}h², this is o(Me^{−400h}).

---

## 3. Estimate (c): smoothing of bin occupancies (l.335–453)

**Claim (6).** E Σ_j S_j(S_j − 1) ≤ (1 + O(ε²))MK, for arbitrary deterministic errors with |e_i| ≤ Me^{−300h}.

The expectation is over:
- A, B, uniform on the multiples of Q in [0, εL] and [L, (1+ε)L];
- the dithers, of width D = ⌊εL⌋;
- the bin offset, with bins of K = ⌊√log L⌋ integers.

### 3.1 One pair (l.350–356)

Σ_j S_j(S_j − 1) is the number of ordered pairs of distinct grid points that share a bin. Fix a pair, with Δ = (u − u', v − v') ≠ 0, R = |Δ|, and error difference d, |d| ≤ 2Me^{−300h}.

- **Bin offset.** For an integer gap t, the two scores share a bin unless a boundary falls among the |t| integers between them. This has probability (1 − |t|/K)₊.
- **Dithers.** The score gap is t = AΔ₁ + BΔ₂ + d − W'. Here W' is a sum of one independent difference of two uniforms on {0, …, D−1}, if Δ₁ = 0 or Δ₂ = 0, or of two such differences otherwise. W' is symmetric, so the pair probability is F_Δ(AΔ₁ + BΔ₂ + d), with F_Δ(t) = E(1 − |t + W|/K)₊.

**Kernel facts.**
1. ∫F_Δ = K, by Fubini.
2. supp F_Δ ⊂ [−3D, 3D] for large L, since |W| ≤ 2D and K < D.
3. sup F_Δ ≤ K/D. The pmf of W is ≤ 1/D (Lean: `diff_pmf_bounds`; convolution with a probability preserves the bound). The integer translates of the tent sum to K, since K is an integer and the tent is linear between integers.
4. Lip F_Δ ≤ K/D². F_Δ is linear between consecutive integers, and F_Δ(t+1) − F_Δ(t) = Σ_w [P(W = w−1) − P(W = w)]·tent(t+w). Consecutive pmf values differ by ≤ 1/D² (Lean: `diff_pmf_bounds`; preserved by convolution).

`checks/analytic/c_kernel_and_main_term_mc.py` checks all four facts numerically.

### 3.2 Lattice slopes → continuous slopes (l.358–411)

Fix Δ. Let 𝒯(A,B) = ((−Δ₂A + Δ₁B)/(LR), (Δ₁A + Δ₂B)/L). Then:
- |det 𝒯| = R/L²;
- the slope rectangle 𝓡 = [0, εL] × [L, (1+ε)L] maps to a parallelogram 𝓟 of area ε²R and horizontal width ≤ √2·ε;
- QZ² maps to a lattice Λ of covolume v₀ = Q²R/L²;
- the integrand is f(x,y) = F_Δ(Ly + d), with sup f ≤ K/D ≤ 2K/(εL) and Lip f ≤ LK/D² ≤ 4K/(ε²L);
- f vanishes outside the horizontal band {|Ly + d| ≤ 3D}, of height ≤ 6ε.

The lattice average is (1/N)Σ_{Λ∩𝓟} f, where N = #(QZ² ∩ 𝓡) = (ε²R/v₀)(1 + θQ/(εL))², |θ| ≤ 1. The continuous average is (1/(ε²R))∫_𝓟 f.

**Nonexceptional Δ.** Suppose the shortest nonzero vector of Λ has length s ≥ L^{−3/5}.
- **Reduced cell.** Take a reduced basis b₁, b₂ with |b₁| = s and |proj_{b₁} b₂| ≤ s/2. The height of b₂ over b₁ is v₀/s, and |b₂| ≥ s forces s² ≤ (2/√3)v₀.
- So the fundamental cell has diameter η' ≤ |b₁| + |b₂| ≤ 4v₀/s ≤ 4v₀L^{3/5} ≤ 6Q²L^{−2/5} =: η, using R ≤ √2L.
- **Tiling.** Tile the plane by translates C_p = p + 𝒞. Only cells within η of 𝓟 ∩ band contribute. They lie in a box of area ≤ (√2ε + 2η)(6ε + 2η) ≤ 10ε², so there are at most 10ε²/v₀ of them.
- **Lipschitz error.** Σ_p |f(p)v₀ − ∫_{C_p} f| ≤ (10ε²/v₀)·v₀·Lip f·η ≤ 40Kη/L.
- **Boundary error.** ∪_{p∈Λ∩𝓟}C_p differs from 𝓟 only within η of ∂𝓟. Inside the relevant box, ∂𝓟 has length ≤ 28ε, so this costs ≤ sup f·60εη ≤ 120Kη/L.
- **Normalisation.** The ratio N/(ε²R/v₀) lies in [(1 − Q/(εL))², (1 + Q/(εL))²]. The continuous average is ≤ sup f·(√2ε·6ε)/(ε²R) ≤ 17K/(εLR), so normalising costs O(KQ/(ε²L²R)).
- **Result.** For nonexceptional Δ:

  |lattice average − continuous average| ≤ C·Kη/(ε²LR).   (7′)

  This is (7) with ε^{−2} instead of the paper's ε^{−4}.

**Exceptional Δ: how many.** Suppose 𝒯(Qw) has length < L^{−3/5} for some w ∈ ℤ² \ {0}.
- Both coordinates are small: |w·Δ| < L^{2/5}/Q and |w^⊥·Δ| < RL^{2/5}/Q.
- Since the two quantities w·Δ and w^⊥·Δ form a vector of length R|w|, this gives |w| < (1 + 1/R)L^{2/5} ≤ 2L^{2/5}.
- For fixed w, with |w₁| ≥ |w₂|, there are ≤ (2L+1)(2√2L^{2/5}/|w| + 1) such Δ ∈ [−L,L]².
- Summing over the disk |w| ≤ 2L^{2/5}: #exceptional ≤ C(L·L^{4/5} + L·L^{2/5}·L^{2/5}) = O(L^{9/5}).
- `checks/analytic/c_exceptional_count.py`: the count divided by L^{9/5} is 5.7–6.1 for Q = 1 and 0.60–0.74 for Q = 3, for L = 100, …, 1600.

**Universal bound, for every Δ (lattice or continuous).** Say |Δ₂| ≥ |Δ₁|, so |Δ₂| ≥ R/√2. The other case is symmetric, with A in place of B.
- For fixed A, F_Δ ≠ 0 forces B into an interval of length ≤ 6D/|Δ₂| ≤ 6√2εL/R. That interval contains ≤ 6√2εL/(QR) + 1 of the ≥ εL/Q − 1 admissible values of B.
- So, once εL/Q ≥ 2, the probability is ≤ 2 sup F·(6√2/R + Q/(εL)) ≤ 34(K/(ε²L))(1/R + Q/L).
- The paper says "an interval of length O(L/R)". Length O(εL/R) is true, and either suffices.
- `checks/analytic/c_lattice_vs_continuous.py`: the largest observed ratio to this bound is 0.50 (Q = 1) and 0.75 (Q = 3).

**Total replacement error.** Each Δ occurs for at most M pairs.
- **Exceptional Δ.** Any s distinct nonzero integer vectors have Σ 1/|Δ| ≤ C√s. With s = O(L^{9/5}) this gives ≤ M·34(K/(ε²L))(CL^{9/10} + Q·CL^{9/5}/L) = O(MKε^{−2}(L^{−1/10} + QL^{−1/5})).
- **Nonexceptional Δ.** These contribute ≤ M·C(Kη/(ε²L))Σ_{0<|Δ|≤√2L} 1/|Δ| = O(MKε^{−2}Q²L^{−2/5}).
- Q ≤ (log L)^{100} and ε^{−1} = (log L)^{o(1)}, so the total is o(ε²MK).
- `checks/analytic/c_lattice_vs_continuous.py` (L = 20000, ε = 0.05): for the nonexceptional Δ in the relevant cone, |lattice − continuous| is ≤ 0.38 (Q = 1) and 0.53 (Q = 3) times Kη'/(ε²LR).

### 3.3 Continuous average (l.413–448)

Write a = A/L ~ U[0, ε], b′ = B/L ~ U[1, 1+ε] and w = Δ/L. Let p_w be the density of aw₁ + b′w₂. Then AΔ₁ + BΔ₂ = M(aw₁ + b′w₂).
- So the pair probability is (1/M)∫F_Δ(z)p_w((z − d)/M)dz.
- Difference Δ occurs N(Δ) = M(1−|w₁|)(1−|w₂|) times.
- Bound: p_w ≤ 1/(ε max|w_i|), since aw₁ + b′w₂ is the sum of two independent uniforms and the longer one has length ε·max|w_i|.

Each pair contributes ≤ (1/(MK))·(1/M)·K·‖p_w‖_∞ = 1/(M²ε|w|_∞) to the normalised sum (1/(MK))Σ_pairs.

**Strips.** Let δ = ε⁶ and ρ = ε³.
- **Disk.** Pairs with |w| ≤ ρ contribute ≤ (√2/ε)(1/M)Σ_{0<|Δ|≤ρL} L/|Δ| ≤ 2π√2·ρ/ε + O(1/(εL)).
- **Strips outside the disk.** Pairs with min|w_i| ≤ δ + 1/L and |w| > ρ contribute ≤ (√2/(ερ))·(1/M)·#{Δ in the strips} ≤ (√2/(ερ))(8(δ + 1/L) + O(1/L)).
- Total O(ε²). The integral (8) has a nonnegative integrand, so omitting the strips there is free.

**Off the strips** (|w₁|, |w₂| ≥ δ + 1/L, signs fixed):
- p_w(x) = |w₁[0,ε] ∩ (x − w₂[1,1+ε])|/(ε²|w₁w₂|). The overlap is 1-Lipschitz in x and (1+ε)-Lipschitz in each w_i. It is at most ε·min(|w₁|,|w₂|), which controls the derivative of the denominator.
- So Lip_x p_w ≤ ε^{−2}δ^{−2} and Lip_w p_w ≤ 3ε^{−2}δ^{−2}. With the factor (1−|w₁|)(1−|w₂|), the Lipschitz constant in w is ≤ 5ε^{−2}δ^{−2}.
- **Replace the argument by 0.** |z − d|/M ≤ 3ε/L + 2e^{−300h} on the support of F, and ∫F = K. Over all ≤ M² pairs this costs ≤ ε^{−2}δ^{−2}(3ε/L + 2e^{−300h}).
- **Riemann sum at mesh 1/L.** This costs ≤ C·5ε^{−2}δ^{−2}/L, plus O(sup/L) from boundary cells. The 1/L enlargement of the strips absorbs the boundary cells.
- Both costs are O(ε^{−14}(e^{−300h} + 1/L)) = o(ε²), since ε^{−16}e^{−300h} = e^{(32 ln 2 − 300)h} → 0.

### 3.4 Main term (8) (l.449–453)

**Claim.** I(ε) := ∫_{[−1,1]²}(1−|w₁|)(1−|w₂|)p_w(0)dw ≤ 1. In fact I(ε) = ln(1+ε)/ε − ε/(6(1+ε)) = 1 − 2ε/3 + O(ε²).

**Proof of the inequality.**
- (U − U′, V − V′) has density (1−|w₁|)(1−|w₂|), for independent uniforms on [0,1].
- For fixed (a, b′), aU + b′V has density f_{a,b′} ≤ 1/b′ ≤ 1. So P(|Y − Y′| ≤ t) ≤ 2t·‖f‖_∞ ≤ 2t for independent copies Y, Y′ (discrete analogue in Lean: `collision_le`).
- Average over (a, b′), divide by 2t and let t ↓ 0.
- Conditioning in the other order, the limit is I(ε). Dominated convergence applies with the integrable bound 1/(ε max|w_i|) on [−1,1]².

**Closed form, two independent derivations.**
1. Via the collision probability. The density f_{a,b′} is a trapezoid, so ∫f² = 1/b′ − a/(3b′²) (Lean: `trapezoid_sq_integral`, `trapezoid_le_one`). Averaging over a ~ U[0,ε] and b′ ~ U[1,1+ε] uses ∫_1^{1+ε}db/b = ln(1+ε) and ∫_1^{1+ε}db/b² = ε/(1+ε) (Lean: `avg_inv`, `avg_inv_sq`, `closed_form_8`).
2. Directly. p_w(0) ≠ 0 only when w₁w₂ < 0 and |w₂| < ε|w₁|. Substitute |w₂| = r·w₁ and integrate out w₁: I = (2/ε²)∫_0^ε (ov(r)/r)(½ − r/6)dr, where ov(r) = |[0,ε] ∩ [r, (1+ε)r]|. SymPy simplifies the difference from route 1 to 0.

A midpoint quadrature of the original double integral gives 0.937950 at ε = 0.1, and the closed form gives 0.937950283 (`checks/analytic/c_main_term_exact.py`).

### 3.5 Conclusion of (6)

E Σ_j S_j(S_j−1) = Σ_pairs E_{lattice}F_Δ(…). Combining the steps above:
- replacing lattice slopes by continuous ones costs o(ε²MK) (§3.2);
- the strips cost O(ε²)MK (§3.3);
- the remaining pairs give ≤ MK(I(ε) + o(ε²)) (§3.3, §3.4).

So E Σ S_j(S_j−1) ≤ MK(1 − 2ε/3 + O(ε²)) ≤ (1 + O(ε²))MK. ∎

---

## 4. Corrections to the text (all harmless)

1. l.147–149: the choice u = √(k/μ) needs u ≤ 1, i.e. k ≤ μ. This holds because k ≍ S^{1/3} and μ ~ S.
2. l.154: "O(k) prime factors above Y" can be made explicit: ≤ 21k.
3. l.220: "times 1 + O(D^{−1/2})" must be read as a **relative** error, counted class by class (T2, relative form). An absolute error would not suffice.
4. l.365, 379: the areas called "bounded" are O(ε) and O(ε²). Using this gives (7) with ε^{−2} in place of ε^{−4}.
5. l.399–401: the interval has length O(εL/R), stronger than the stated O(L/R).
6. l.356: the remark that the integer translates of the kernel sum to K is used only for sup F ≤ K/D. ∫F = K is Fubini.
7. l.161: the tail base tends to 2.097·10^{−4}. The paper's "< 10^{−3}" is correct.

None of these changes a statement of the paper.

---

## 5. Reproduction

### Lean

The proof file `formal/AnalyticLemmas.lean` is written for Lean 4.36.0 and Mathlib `v4.36.0` (commit `fc4f59e`). `formal/lakefile.toml` and `formal/lake-manifest.json` pin these versions.

```bash
cd formal
lake exe cache get
lake build
```

**How it was checked here.** We compiled the file with `lean -DwarningAsError=true` against a prebuilt Mathlib olean tree at the same commit. We then ran `#print axioms` on all 22 theorems: each lists only `propext`, `Classical.choice` and `Quot.sound`. A fresh kernel replay, `leanchecker --fresh`, which rechecks the module and all its imports from an empty environment, also passed.

**Trust scan.** A search finds none of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.

**Not checked here.** `lake build` itself was not run in our environment.

| Lean name | Used in |
|---|---|
| `bonferroni`, `subset_sum_eq_P`, `coin`, `coin_nonneg`, `weight_le_coin`, `weight_le_bonferroni` | T3; (b) §2.2 step 1 |
| `split_density` | T4; (a) step 3; (b) step 2 |
| `param_norm`, `eq_norm_iff_orth`, `orth_primitive`, `param_injective` | (b) §2.1 |
| `even_pow_div_factorial_le`, `bernoulli_mgf`, `moment_constant` | (a) step 4 |
| `tail_base` | (a) step 5 |
| `pow_div_factorial_le` | (b) §2.2 step 4 |
| `diff_pmf_bounds` | (c) kernel facts 3–4 |
| `collision_le`, `trapezoid_sq_integral`, `trapezoid_le_one`, `avg_inv`, `avg_inv_sq`, `closed_form_8` | (c) §3.4 |

**Not formalized.** These steps are proved in writing above:

- Mertens' theorem for split primes (T1, classical);
- the counting lemma T2;
- the lattice geometry of §3.2;
- the Lipschitz and Riemann-sum estimates of §3.3;
- the limit step of §3.4.

### Numerical checks

The scripts need NumPy, plus SymPy and mpmath. They are not run by `checks/verify.sh`, which uses only the standard library. Run each one from `checks/analytic/` with Python 3.10 or later.

| Script | What it shows |
|---|---|
| `a_moments.py` | The split-prime Mertens constant is about −0.5735 up to 10⁷. For the independent model, exact centred moments < Chernoff bound < (32kμ)^k. On [−1500,1500]², box moments of truncated sums match the CRT model to four digits. |
| `b_pair_count.py` | For X ≤ 1200 and q ∈ {1, 3, …, 105}, LHS(2)/(X²/q) stays bounded, at about 15.1 for q = 1. The unweighted count grows like log X. The parametrisation of §2.1 holds on random pairs. |
| `c_kernel_and_main_term_mc.py` | The four kernel facts of §3.1. A Monte Carlo value of (8). |
| `c_main_term_exact.py` | The two closed forms of (8) agree symbolically. Quadrature at ε = 0.1 gives 0.937950. |
| `c_lattice_vs_continuous.py 20000 1` and `... 20000 3` | Bound (7′) ratio ≤ 0.53. Universal-bound ratio ≤ 0.75. |
| `c_exceptional_count.py` | The number of exceptional differences divided by L^{9/5} is stable for L = 100, …, 1600: about 6 for Q = 1 and about 0.74 for Q = 3. |

All of these are consistency checks at computable sizes. The proof is the written argument.

## 6. Limits

- **No statement of the paper changes.** The slips in §4 are harmless.
- **Not machine-checked.** The asymptotic glue (T1, T2, §3.2 geometry, §3.3 Riemann sums, §3.4 limit) is written, not formal.
- **No independent human peer review** of this guide is claimed.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
