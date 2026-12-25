/-
Erdős #653 (paper.tex, commit b4ae861): machine-checked elementary lemmas behind the three
analytic estimates (a) display (1), (b) display (2) and (c) display (6). These are the
pointwise, finite and algebraic steps; the asymptotic assembly is written out in
VERIFICATION-GUIDE-h9c3f2.md. No `sorry`, no added axioms.
-/
import Mathlib

open Finset

namespace Erdos653Analytic

open Finset


/-- Truncated binomial expansion of `(1 - x)^n` at depth `m`. -/
noncomputable def P (m n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range (m + 1), (n.choose j : ℝ) * (-x) ^ j

lemma P_zero_left (n : ℕ) (x : ℝ) : P 0 n x = 1 := by simp [P]

lemma P_zero_right (m : ℕ) (x : ℝ) : P m 0 x = 1 := by
  simp only [P]
  rw [sum_range_succ']
  simp

/-- Pascal recursion for the truncated sums. -/
lemma P_succ (m n : ℕ) (x : ℝ) : P (m + 1) (n + 1) x = P (m + 1) n x - x * P m n x := by
  simp only [P]
  rw [sum_range_succ' (fun j => ((n + 1).choose j : ℝ) * (-x) ^ j),
    sum_range_succ' (fun j => (n.choose j : ℝ) * (-x) ^ j)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    mul_sum]
  have : ∀ i ∈ range (m + 1), (n.choose i : ℝ) * (-x) ^ (i + 1) = -(x * ((n.choose i : ℝ) * (-x) ^ i)) := by
    intro i _; ring
  rw [sum_congr rfl this, sum_neg_distrib]
  ring

/-- Weighted Bonferroni inequalities: for `0 ≤ x ≤ 1`, even truncations of the binomial
expansion of `(1-x)^n` are upper bounds and odd truncations are lower bounds. -/
theorem bonferroni (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∀ n m : ℕ, (Even m → (1 - x) ^ n ≤ P m n x) ∧ (Odd m → P m n x ≤ (1 - x) ^ n) := by
  intro n
  induction n with
  | zero => intro m; simp [P_zero_right]
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      rw [P_zero_left]
      exact pow_le_one₀ (by linarith) (by linarith)
    | succ m =>
      rw [P_succ]
      obtain ⟨ihE1, ihO1⟩ := ih (m + 1)
      obtain ⟨ihE0, ihO0⟩ := ih m
      have hpow : (1 - x) ^ (n + 1) = (1 - x) ^ n - x * (1 - x) ^ n := by ring
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hmo : Odd m := by
          rcases Nat.even_or_odd m with h | h
          · exact absurd he (by simpa [Nat.even_add_one] using h)
          · exact h
        have a := ihE1 he
        have b := ihO0 hmo
        rw [hpow]; nlinarith
      · have hme : Even m := by
          rcases Nat.even_or_odd m with h | h
          · exact h
          · exact absurd ho (by simpa [Nat.odd_add_one, Nat.not_odd_iff_even] using h)
        have a := ihO1 ho
        have b := ihE0 hme
        rw [hpow]; nlinarith

/-- The truncated sum over subsets of a finite set `T` of size at most `m`,
weighted by `(-x)^{|S|}`, equals `P m |T| x`. -/
lemma subset_sum_eq_P {α : Type*} (T : Finset α) (m : ℕ) (x : ℝ) :
    ∑ S ∈ T.powerset with S.card ≤ m, (-x) ^ S.card = P m T.card x := by
  rw [sum_filter]
  rw [sum_powerset_apply_card (fun k => if k ≤ m then (-x) ^ k else 0)]
  simp only [P, nsmul_eq_mul]
  set N := T.card
  set g : ℕ → ℝ := fun k => ((N.choose k : ℕ) : ℝ) * (if k ≤ m then (-x) ^ k else 0) with hg
  have e1 : ∑ k ∈ range (N + 1), g k = ∑ k ∈ range (N + 1 + (m + 1)), g k := by
    rw [Finset.sum_range_add g (N + 1) (m + 1)]
    have : ∀ k ∈ range (m + 1), g (N + 1 + k) = 0 := by
      intro k _
      simp only [hg]
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [sum_congr rfl this]; simp
  have e2 : ∑ k ∈ range (m + 1), ((N.choose k : ℕ) : ℝ) * (-x) ^ k
      = ∑ k ∈ range (m + 1 + (N + 1)), g k := by
    rw [Finset.sum_range_add g (m + 1) (N + 1)]
    have h1 : ∀ k ∈ range (m + 1), ((N.choose k : ℕ) : ℝ) * (-x) ^ k = g k := by
      intro k hk; rw [mem_range] at hk; simp only [hg]; split_ifs with hkm
      · rfl
      · omega
    have h2 : ∀ k ∈ range (N + 1), g (m + 1 + k) = 0 := by
      intro k _; simp only [hg]; split_ifs with hkm
      · omega
      · simp
    rw [sum_congr rfl h1, sum_congr rfl h2]; simp
  have e3 : ∑ k ∈ range (N + 1), ((N.choose k : ℕ) : ℝ) * (if k ≤ m then (-x) ^ k else 0)
      = ∑ k ∈ range (N + 1), g k := rfl
  rw [e3, e1, e2, add_comm (N + 1) (m + 1)]

/-- Coin trick with Bonferroni truncation, pointwise form.
For a finite set `Ps` and a predicate `I` (here: "p divides the norm"),
`∏_{p ∈ Ps} (1 - x·1[I p]) ≤ ∑_{S ⊆ Ps, |S| ≤ m} (-x)^{|S|} ∏_{p ∈ S} 1[I p]` for even `m`. -/
theorem coin {α : Type*} (Ps : Finset α) (I : α → Prop) [DecidablePred I] (m : ℕ) (hm : Even m)
    (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∏ p ∈ Ps, (1 - x * (if I p then 1 else 0))
      ≤ ∑ S ∈ Ps.powerset with S.card ≤ m, (-x) ^ S.card * ∏ p ∈ S, (if I p then (1 : ℝ) else 0) := by
  classical
  set T := Ps.filter I with hT
  have lhs : ∏ p ∈ Ps, (1 - x * (if I p then 1 else 0)) = (1 - x) ^ T.card := by
    have : ∀ p ∈ Ps, (1 - x * (if I p then (1:ℝ) else 0)) = if I p then (1 - x) else 1 := by
      intro p _; split_ifs <;> ring
    rw [prod_congr rfl this, prod_ite]; simp [hT]
  have rhs : ∑ S ∈ Ps.powerset with S.card ≤ m, (-x) ^ S.card * ∏ p ∈ S, (if I p then (1 : ℝ) else 0)
      = ∑ S ∈ T.powerset with S.card ≤ m, (-x) ^ S.card := by
    have hprod : ∀ S ∈ Ps.powerset.filter (fun S => S.card ≤ m),
        (-x) ^ S.card * ∏ p ∈ S, (if I p then (1 : ℝ) else 0) = if S ⊆ T then (-x) ^ S.card else 0 := by
      intro S hS
      rw [mem_filter, mem_powerset] at hS
      by_cases hST : S ⊆ T
      · simp only [hST, ↓reduceIte]
        have : ∀ p ∈ S, (if I p then (1 : ℝ) else 0) = 1 := by
          intro p hp; have := hST hp; rw [hT, mem_filter] at this; simp [this.2]
        rw [prod_congr rfl this]; simp
      · simp only [hST, ↓reduceIte]
        obtain ⟨p, hpS, hpT⟩ := not_subset.mp hST
        have hnI : ¬ I p := by
          intro hI; exact hpT (by rw [hT, mem_filter]; exact ⟨hS.1 hpS, hI⟩)
        rw [prod_eq_zero hpS (by simp [hnI])]; simp
    rw [sum_congr rfl hprod, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, mem_powerset, hT]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨h3.trans (filter_subset _ _), h2⟩, h3⟩
  rw [lhs, rhs, subset_sum_eq_P]
  exact (bonferroni x h0 h1 T.card m).1 hm

/-- The product weight is nonnegative, so it may be used at every point of an enlarged box. -/
theorem coin_nonneg {α : Type*} (Ps : Finset α) (I : α → Prop) [DecidablePred I] (x : ℝ)
    (h1 : x ≤ 1) : 0 ≤ ∏ p ∈ Ps, (1 - x * (if I p then 1 else 0)) := by
  apply prod_nonneg; intro p _; split_ifs <;> linarith

/-- Number of distinct prime factors congruent to 1 mod 4. -/
def omega1 (N : ℕ) : ℕ := (N.primeFactors.filter (fun p => p % 4 = 1)).card

/-- `2^{-ω(N)}` is at most the coin product over any finite set of split primes. -/
theorem weight_le_coin (N : ℕ) (hN : N ≠ 0) (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ p % 4 = 1) :
    (1 / 2 : ℝ) ^ omega1 N ≤ ∏ p ∈ Ps, (1 - (1 / 2) * (if p ∣ N then 1 else 0)) := by
  classical
  have : ∀ p ∈ Ps, (1 - (1/2 : ℝ) * (if p ∣ N then (1:ℝ) else 0)) = if p ∣ N then (1/2) else 1 := by
    intro p _; split_ifs <;> ring
  rw [prod_congr rfl this, prod_ite]
  simp only [prod_const, one_pow, mul_one]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  apply card_le_card
  intro p hp
  rw [mem_filter] at hp ⊢
  obtain ⟨hpr, h4⟩ := hPs p hp.1
  exact ⟨Nat.mem_primeFactors.mpr ⟨hpr, hp.2, hN⟩, h4⟩

/-- Combined pointwise inequality used for (2): for every even `m`,
`2^{-ω(N)} ≤ ∑_{S ⊆ Ps, |S| ≤ m} (-1/2)^{|S|} ∏_{p∈S} 1[p ∣ N]`. -/
theorem weight_le_bonferroni (N : ℕ) (hN : N ≠ 0) (Ps : Finset ℕ)
    (hPs : ∀ p ∈ Ps, p.Prime ∧ p % 4 = 1) (m : ℕ) (hm : Even m) :
    (1 / 2 : ℝ) ^ omega1 N
      ≤ ∑ S ∈ Ps.powerset with S.card ≤ m, (-(1/2 : ℝ)) ^ S.card * ∏ p ∈ S, (if p ∣ N then (1 : ℝ) else 0) :=
  (weight_le_coin N hN Ps hPs).trans (coin Ps (fun p => p ∣ N) m hm (1/2) (by norm_num) (by norm_num))

/-! ## (b) The parametrisation of equal-norm pairs -/

/-- If `z - w = q g (a, v)` and `z + w = j (-v, a)` then `4|z|^2 = (a^2+v^2)(q^2 g^2 + j^2)`
(and automatically `|z| = |w|`). -/
theorem param_norm (z1 z2 w1 w2 q g a v j : ℤ)
    (h1 : z1 - w1 = q * g * a) (h2 : z2 - w2 = q * g * v)
    (h3 : z1 + w1 = -(j * v)) (h4 : z2 + w2 = j * a) :
    4 * (z1 ^ 2 + z2 ^ 2) = (a ^ 2 + v ^ 2) * (q ^ 2 * g ^ 2 + j ^ 2) ∧
      z1 ^ 2 + z2 ^ 2 = w1 ^ 2 + w2 ^ 2 := by
  have hz1 : 2 * z1 = q * g * a - j * v := by linarith
  have hz2 : 2 * z2 = q * g * v + j * a := by linarith
  have hw1 : 2 * w1 = -(q * g * a) - j * v := by linarith
  have hw2 : 2 * w2 = j * a - q * g * v := by linarith
  constructor
  · have : 4 * (z1 ^ 2 + z2 ^ 2) = (2 * z1) ^ 2 + (2 * z2) ^ 2 := by ring
    rw [this, hz1, hz2]; ring
  · have e : 4 * (z1 ^ 2 + z2 ^ 2) = 4 * (w1 ^ 2 + w2 ^ 2) := by
      have a1 : 4 * (z1 ^ 2 + z2 ^ 2) = (2 * z1) ^ 2 + (2 * z2) ^ 2 := by ring
      have a2 : 4 * (w1 ^ 2 + w2 ^ 2) = (2 * w1) ^ 2 + (2 * w2) ^ 2 := by ring
      rw [a1, a2, hz1, hz2, hw1, hw2]; ring
    linarith

/-- Equal norms iff `z - w ⟂ z + w`. -/
theorem eq_norm_iff_orth (z1 z2 w1 w2 : ℤ) :
    z1 ^ 2 + z2 ^ 2 = w1 ^ 2 + w2 ^ 2 ↔ (z1 - w1) * (z1 + w1) + (z2 - w2) * (z2 + w2) = 0 := by
  constructor <;> intro h <;> linarith [h]

/-- An integer vector orthogonal to a primitive vector `(a, v)` is a multiple of `(-v, a)`. -/
theorem orth_primitive (a v x y : ℤ) (hc : IsCoprime a v) (h : a * x + v * y = 0) :
    ∃ j : ℤ, x = -(j * v) ∧ y = j * a := by
  by_cases ha : a = 0
  · subst ha
    have hu : IsUnit v := isCoprime_zero_left.mp hc
    rcases Int.isUnit_iff.mp hu with hv | hv
    · subst hv; exact ⟨-x, by ring, by simp at h; simp [h]⟩
    · subst hv; exact ⟨x, by ring, by simp at h; omega⟩
  · have hy : a ∣ y := by
      apply hc.dvd_of_dvd_mul_left
      exact ⟨-x, by linarith⟩
    obtain ⟨j, hj⟩ := hy
    refine ⟨j, ?_, by rw [hj]; ring⟩
    have : a * (x + j * v) = 0 := by rw [hj] at h; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ha
    · linarith

/-- Injectivity: `(z, w)` is recovered from `(q, g, a, v, j)`. -/
theorem param_injective (q g a v j : ℤ) (z1 z2 w1 w2 z1' z2' w1' w2' : ℤ)
    (h1 : z1 - w1 = q * g * a) (h2 : z2 - w2 = q * g * v) (h3 : z1 + w1 = -(j * v)) (h4 : z2 + w2 = j * a)
    (h1' : z1' - w1' = q * g * a) (h2' : z2' - w2' = q * g * v) (h3' : z1' + w1' = -(j * v))
    (h4' : z2' + w2' = j * a) : z1 = z1' ∧ z2 = z2' ∧ w1 = w1' ∧ w2 = w2' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## (a) Moment and exponential-moment inequalities -/

/-- `y^{2k}/(2k)! ≤ e^y + e^{-y}` for every real `y`. -/
theorem even_pow_div_factorial_le (y : ℝ) (k : ℕ) :
    y ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp y + Real.exp (-y) := by
  have hy : y ^ (2 * k) = |y| ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  rw [hy]
  have h := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) (2 * k)
  rcases abs_cases y with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h ⊢; linarith [Real.exp_pos (-y)]
  · rw [h1] at h ⊢; linarith [Real.exp_pos y]

/-- Centred Bernoulli exponential moment: for `0 ≤ λ ≤ 1` and `|u| ≤ 1`,
`E e^{u(ξ-λ)} = (1 - λ + λ e^u) e^{-λu} ≤ e^{λ u^2}`. -/
theorem bernoulli_mgf (l u : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hu : |u| ≤ 1) :
    (1 - l + l * Real.exp u) * Real.exp (-(l * u)) ≤ Real.exp (l * u ^ 2) := by
  have h1 : 1 - l + l * Real.exp u ≤ Real.exp (l * (Real.exp u - 1)) := by
    have := Real.add_one_le_exp (l * (Real.exp u - 1)); linarith
  have h2 : Real.exp u - 1 - u ≤ u ^ 2 := le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hu)
  have hpos : 0 ≤ 1 - l + l * Real.exp u := by nlinarith [Real.exp_pos u]
  calc (1 - l + l * Real.exp u) * Real.exp (-(l * u))
      ≤ Real.exp (l * (Real.exp u - 1)) * Real.exp (-(l * u)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (l * (Real.exp u - 1 - u)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (l * u ^ 2) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hl0)

/-- The constant in the moment bound: `2 (2k)! e^k (μ/k)^k ≤ (32 k μ)^k` for `k ≥ 1`, `μ ≥ 0`. -/
theorem moment_constant (k : ℕ) (hk : 1 ≤ k) (μ : ℝ) (hμ : 0 ≤ μ) :
    2 * ((2 * k).factorial : ℝ) * Real.exp 1 ^ k * (μ / k) ^ k ≤ (32 * k * μ) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : ((2 * k).factorial : ℝ) ≤ (2 * k : ℝ) ^ (2 * k) := by
    exact_mod_cast Nat.factorial_le_pow (2 * k)
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hepos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have key : (2 * k : ℝ) ^ (2 * k) * (μ / k) ^ k = (4 * k * μ) ^ k := by
    rw [pow_mul, ← mul_pow]; congr 1; field_simp; ring
  calc 2 * ((2 * k).factorial : ℝ) * Real.exp 1 ^ k * (μ / k) ^ k
      ≤ 2 * (2 * k : ℝ) ^ (2 * k) * 3 ^ k * (μ / k) ^ k := by
        gcongr
    _ = 2 * 3 ^ k * (4 * k * μ) ^ k := by rw [← key]; ring
    _ ≤ 2 ^ k * 3 ^ k * (4 * k * μ) ^ k := by gcongr
    _ = (24 * k * μ) ^ k := by rw [← mul_pow, ← mul_pow]; ring_nf
    _ ≤ (32 * k * μ) ^ k := by gcongr; norm_num

/-- Markov step for the tail base: with `k = 400 h`, `Δ₀ = S/(64 h)`, `μ ≤ S` and
`h^3 ≤ 2·10^{-12} S`, the base `4·32 k μ / Δ₀^2` is at most `e^{-1}`, so the exceptional
proportion `(base)^k ≤ e^{-400h} ≤ e^{-390h}`. -/
theorem tail_base (h S μ : ℝ) (hh : 0 < h) (hS : 0 < S) (hμ0 : 0 ≤ μ) (hμ : μ ≤ S)
    (h3 : h ^ 3 ≤ 2e-12 * S) :
    4 * 32 * (400 * h) * μ / (S / (64 * h)) ^ 2 ≤ Real.exp (-1) := by
  have he : (0.36 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have eq : 4 * 32 * (400 * h) * μ / (S / (64 * h)) ^ 2 = 209715200 * h ^ 3 * μ / S ^ 2 := by
    field_simp; ring
  rw [eq]
  have : 209715200 * h ^ 3 * μ / S ^ 2 ≤ 0.36 := by
    rw [div_le_iff₀ (by positivity)]
    have : 209715200 * h ^ 3 * μ ≤ 209715200 * (2e-12 * S) * S := by
      apply mul_le_mul _ hμ hμ0 (by positivity)
      linarith
    nlinarith
  linarith

/-! ## (b) Tail of the exponential series after Bonferroni truncation -/

/-- `σ^j / j! ≤ (e σ / j)^j`; with `σ ≤ j/7` each term is at most `(e/7)^j ≤ 2^{-j}`. -/
theorem pow_div_factorial_le (σ : ℝ) (hσ : 0 ≤ σ) (j : ℕ) (hj : 1 ≤ j) (hσj : 7 * σ ≤ j) :
    σ ^ j / (j.factorial : ℝ) ≤ (1 / 2) ^ j := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  -- j^j / j! ≤ e^j
  have hjj : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp j :=
    Real.pow_div_factorial_le_exp j hjpos.le j
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have he : Real.exp (j : ℝ) ≤ 3 ^ j := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) j
  have hσ' : σ ^ j ≤ ((j : ℝ) / 7) ^ j := pow_le_pow_left₀ hσ (by linarith) j
  calc σ ^ j / (j.factorial : ℝ) ≤ ((j : ℝ) / 7) ^ j / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_right hσ' hfac.le
    _ = ((j : ℝ) ^ j / (j.factorial : ℝ)) * (1 / 7) ^ j := by
        simp only [div_pow, one_pow]; ring
    _ ≤ 3 ^ j * (1 / 7) ^ j := by gcongr; exact hjj.trans he
    _ = (3 / 7) ^ j := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j

/-! ## (a) Local density at a split prime -/

/-- For a prime `p ≡ 1 mod 4`, the congruence `x^2 + y^2 ≡ 0 (mod p)` has exactly `2p - 1`
solutions in `(ℤ/p)^2`. -/
theorem split_density (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => z.1 ^ 2 + z.2 ^ 2 = 0)).card
      = 2 * p - 1 := by
  classical
  obtain ⟨i, hi⟩ : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  -- hi : -1 = i * i
  have hp2 : p ≠ 2 := by intro h; subst h; norm_num at h4
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hi0 : i ≠ 0 := by intro h; rw [h] at hi; simp at hi
  -- the solution set is the union of the lines x = i y and x = -i y
  have hset : (Finset.univ.filter (fun z : ZMod p × ZMod p => z.1 ^ 2 + z.2 ^ 2 = 0)) =
      (Finset.univ.image (fun y : ZMod p => (i * y, y))) ∪
        (Finset.univ.image (fun y : ZMod p => (-(i * y), y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro h
      have : (x - i * y) * (x + i * y) = 0 := by
        have : (x - i * y) * (x + i * y) = x ^ 2 - (i * i) * y ^ 2 := by ring
        rw [this, ← hi]; linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; exact ⟨y, by linear_combination -h', rfl⟩
      · right; exact ⟨y, by linear_combination -h', rfl⟩
    · rintro (⟨y', h1, h2⟩ | ⟨y', h1, h2⟩)
      · subst h2; subst h1
        have : (i * y') ^ 2 + y' ^ 2 = (i * i + 1) * y' ^ 2 := by ring
        rw [this, ← hi]; ring
      · subst h2; subst h1
        have : (-(i * y')) ^ 2 + y' ^ 2 = (i * i + 1) * y' ^ 2 := by ring
        rw [this, ← hi]; ring
  have hinter : (Finset.univ.image (fun y : ZMod p => (i * y, y))) ∩
      (Finset.univ.image (fun y : ZMod p => (-(i * y), y))) = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y1, h1, e1⟩, ⟨y2, h3, e2⟩⟩
      have e : y2 = y1 := e2.trans e1.symm
      rw [e] at h3
      have : (2 * i) * y1 = 0 := by linear_combination h1 - h3
      have hy : y1 = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero h2 hi0)
        · exact h
      refine ⟨?_, ?_⟩
      · rw [← h1, hy, mul_zero]
      · rw [← e1, hy]
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨0, by simp, rfl⟩, ⟨0, by simp, rfl⟩⟩
  have hinj1 : Function.Injective (fun y : ZMod p => (i * y, y)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact h.2
  have hinj2 : Function.Injective (fun y : ZMod p => (-(i * y), y)) := by
    intro a b h; simp only [Prod.mk.injEq] at h; exact h.2
  have hc := Finset.card_union_add_card_inter (Finset.univ.image (fun y : ZMod p => (i * y, y)))
    (Finset.univ.image (fun y : ZMod p => (-(i * y), y)))
  rw [hinter, Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_singleton, Finset.card_univ, ZMod.card] at hc
  rw [hset]
  omega

open intervalIntegral

/-! ## (c) Kernel facts and the main term (8) -/

/-- The pmf of one difference of two independent uniforms on `{0,…,D-1}` is `(D-|w|)/D^2`;
it is at most `1/D`, and consecutive values differ by at most `1/D^2`. -/
theorem diff_pmf_bounds (D : ℕ) (hD : 1 ≤ D) (w : ℤ) :
    (max ((D : ℝ) - |(w : ℝ)|) 0) / (D : ℝ) ^ 2 ≤ 1 / D ∧
      |max ((D : ℝ) - |(w : ℝ)|) 0 - max ((D : ℝ) - |((w - 1 : ℤ) : ℝ)|) 0| / (D : ℝ) ^ 2
        ≤ 1 / (D : ℝ) ^ 2 := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  constructor
  · rw [div_le_div_iff₀ (by positivity) hDpos]
    have : max ((D : ℝ) - |(w : ℝ)|) 0 ≤ D := max_le (by linarith [abs_nonneg (w : ℝ)]) hDpos.le
    nlinarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    have key : |(|(w : ℝ)| - |(w : ℝ) - 1|)| ≤ 1 := by
      have := abs_abs_sub_abs_le_abs_sub (w : ℝ) ((w : ℝ) - 1)
      simpa using this
    rcases abs_le.mp key with ⟨k1, k2⟩
    rw [abs_le]
    constructor <;>
    · simp only [max_def]; split_ifs <;> linarith [abs_nonneg (w : ℝ), abs_nonneg ((w : ℝ) - 1)]

/-- Collision bound, discrete form: `∑ f(x)^2 ≤ (max f) ∑ f` for nonnegative `f`. -/
theorem collision_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (hM : ∀ i ∈ s, f i ≤ M) : ∑ i ∈ s, f i ^ 2 ≤ M * ∑ i ∈ s, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have := h0 i hi; have := hM i hi
  nlinarith

/-- The square integral of the trapezoidal density of `aU + bV` (`0 < a ≤ b`), assembled from
its three pieces: two ramps of width `a` and height `1/b`, and a plateau of length `b - a`. -/
theorem trapezoid_sq_integral (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    2 * (∫ t in (0 : ℝ)..a, (t / (a * b)) ^ 2) + (b - a) * (1 / b) ^ 2 = 1 / b - a / (3 * b ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have : ∫ t in (0 : ℝ)..a, (t / (a * b)) ^ 2 = a / (3 * b ^ 2) := by
    have e : (fun t : ℝ => (t / (a * b)) ^ 2) = fun t => (1 / (a * b) ^ 2) * t ^ 2 := by
      funext t; field_simp
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    ring
  rw [this]
  field_simp
  ring

/-- `1/b - a/(3b^2) ≤ 1` for `b ≥ 1`, `a ≥ 0`: the collision probability is at most one. -/
theorem trapezoid_le_one (a b : ℝ) (ha : 0 ≤ a) (hb : 1 ≤ b) : 1 / b - a / (3 * b ^ 2) ≤ 1 := by
  have h1 : 1 / b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb
  have h2 : 0 ≤ a / (3 * b ^ 2) := by positivity
  linarith

/-- Averages over `b ∈ [1, 1+ε]` used in the closed form of (8). -/
theorem avg_inv (ε : ℝ) (hε : 0 < ε) :
    (∫ b in (1 : ℝ)..(1 + ε), 1 / b) = Real.log (1 + ε) := by
  rw [integral_one_div]
  · simp
  · intro h
    rw [Set.mem_uIcc] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

theorem avg_inv_sq (ε : ℝ) (hε : 0 < ε) :
    (∫ b in (1 : ℝ)..(1 + ε), 1 / b ^ 2) = ε / (1 + ε) := by
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (1 + ε), HasDerivAt (fun b : ℝ => -(1 / b)) (1 / x ^ 2) x := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    have hx0 : x ≠ 0 := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> intro h <;> linarith
    have := (hasDerivAt_inv hx0).neg
    simp only [one_div]
    convert this using 1
    simp
  have hint : IntervalIntegrable (fun b : ℝ => 1 / b ^ 2) MeasureTheory.volume 1 (1 + ε) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro x hx
    rw [Set.mem_uIcc] at hx
    have : 0 < x := by rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    positivity
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp
  ring

/-- Closed form of (8): `E_{a,b}[1/b - a/(3 b^2)]` with `a ~ U[0,ε]`, `b ~ U[1,1+ε]`, i.e.
`(1/ε) log(1+ε) - (ε/2)·(1/(3ε))·(ε/(1+ε)) = log(1+ε)/ε - ε/(6(1+ε))`. -/
theorem closed_form_8 (ε : ℝ) (hε : 0 < ε) :
    (1 / ε) * (∫ b in (1 : ℝ)..(1 + ε), 1 / b)
      - (ε / 2) / 3 * ((1 / ε) * ∫ b in (1 : ℝ)..(1 + ε), 1 / b ^ 2)
      = Real.log (1 + ε) / ε - ε / (6 * (1 + ε)) := by
  rw [avg_inv ε hε, avg_inv_sq ε hε]
  field_simp
  ring

end Erdos653Analytic
