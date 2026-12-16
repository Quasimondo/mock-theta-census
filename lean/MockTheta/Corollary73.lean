module

public import MockTheta.Theorem221
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v210: Corollary 73, Theorem 221 inserted into Theorems 195 and 197

With `J(n) = ⌊ρ/t_n⌋` and `V = Cl₂(π/3)`:
(a) `OE(n) = M_{J(n)}(n) + (−1)ⁿW*(n) + O(e^{0.994√n})`;
(b) for every `J′ ≥ 1`, `OE(n) = M_{J(n)}(n) + (−1)ⁿW_{J′}(n) + O(n^{−3/4−J′/2}e^{√(Vn)})`;
(c) `OE(n) = M_{J(n)}(n) + (−1)ⁿC₀n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`.

Theorems 195 (v189) and 197 (v190) are taken as hypotheses (`Hyp195`, `Hyp197`), with `OE` the
coefficients of `𝒪` and `W*(n)` the arc integral at `q = −1`, both defined here. Theorem 221
replaces `M*(n)` by `M_{J(n)}(n)` with an error `O(n^{3/2}e^{c₁√n})`; `c₁ < 0.994` and `c₁ < √V`
come from `1 ≤ V ≤ 1.025` (`MockTheta/Clausen.lean`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### The constants -/

lemma A0_lt : A0 < 0.4935 := by
  rw [A0]; nlinarith [Real.pi_lt_d4, Real.pi_pos]

lemma sqrtV_ge : 1 ≤ √Vcl := Real.one_le_sqrt.2 Vcl_ge

lemma sqrtV_le : √Vcl ≤ 1.0125 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Vcl_le]⟩

/-- `c₁ = √V/2 + A₀/√V < 0.994`. -/
lemma c1_lt : √Vcl / 2 + A0 / √Vcl < 0.994 := by
  have h1 := sqrtV_ge
  have h2 := sqrtV_le
  have hs : 0 < √Vcl := by linarith
  have hA := A0_lt
  rw [div_add_div _ _ (by norm_num) hs.ne', div_lt_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- `c₁ < √V`. -/
lemma c1_lt_sqrtV : √Vcl / 2 + A0 / √Vcl < √Vcl := by
  have h1 := sqrtV_ge
  have hs : 0 < √Vcl := by linarith
  have hA := A0_lt
  have : A0 / √Vcl ≤ A0 := div_le_self (by rw [A0]; positivity) h1
  linarith

/-! ### Absorbing powers -/

lemma rpow_le_exp_sqrt {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x ^ a ≤ C * Real.exp (δ * √x) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * a)
  refine ⟨k.factorial / δ ^ k, by positivity, fun x hx ↦ ?_⟩
  have h1 : x ^ a ≤ x ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ ((k : ℝ) / 2) = √x ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
  have h3 := Real.pow_div_factorial_le_exp (x := δ * √x) (by positivity) k
  rw [div_le_iff₀ (by positivity), mul_pow] at h3
  have hδk : 0 < δ ^ k := by positivity
  calc x ^ a ≤ √x ^ k := h1.trans h2.le
    _ = (δ ^ k * √x ^ k) / δ ^ k := by field_simp
    _ ≤ (Real.exp (δ * √x) * k.factorial) / δ ^ k := by gcongr
    _ = k.factorial / δ ^ k * Real.exp (δ * √x) := by ring

/-! ### The objects of Theorems 195 and 197 -/

/-- `𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)`. -/
def Ominus (τ : ℂ) : ℂ := (1 + I) / 2 * V189.gc I τ + (1 - I) / 2 * V189.gc (-I) τ

/-- `W*(n)`: the integral of `𝒪(−e^{−τ})e^{nτ}/(2πi)` along the segment from `t_n(1 − iλ)` to
`t_n(1 + iλ)`, the arc of `|q| = e^{−t_n}` within the angle `λt_n` of `q = −1`. -/
def Wstar (V n : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ σ in (-lamB)..lamB, Ominus ((tn V n : ℂ) * (1 + σ * I)) *
    cexp (n * ((tn V n : ℂ) * (1 + σ * I))) * ((tn V n : ℂ) * I)

/-- `C₀ = (V/(6π²))^{1/4}`. -/
def C0 : ℝ := (Vcl / (6 * π ^ 2)) ^ (1 / 4 : ℝ)

/-- The parity term of Theorem 195: `C₀n^{−3/4}e^{√(Vn)}cos(√(Vn) + 3π/8)`. -/
def W0 (n : ℝ) : ℝ :=
  C0 * n ^ (-(3 / 4) : ℝ) * Real.exp (√(Vcl * n)) * Real.cos (√(Vcl * n) + 3 * π / 8)

/-- `W_J(n) = Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} b_jB_j(A₁, n)]`, `A₁ = iV/2`. -/
def WJ (b : ℕ → ℂ) (J : ℕ) (n : ℝ) : ℝ :=
  ((1 + I) * ((√(2 / √3) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, b j * Bj (I * (Vcl / 2 : ℝ)) n j).re

/-- `OE(n)` are the coefficients of `𝒪(q) = Σ OE(n)qⁿ`: `g₁(τ) = 𝒪(e^{−τ})`. -/
def IsOE (OE : ℕ → ℝ) : Prop :=
  ∀ τ : ℂ, 0 < τ.re → HasSum (fun n : ℕ ↦ (OE n : ℂ) * cexp (-(n : ℂ) * τ)) (V189.gc 1 τ)

/-- The statements of Theorem 195 of v189 (and of its proof) for a sequence `OE`. -/
structure Hyp195 (OE : ℕ → ℝ) : Prop where
  isOE : IsOE OE
  rem : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(OE n : ℂ) - Mstar Vcl n - (-1) ^ n * Wstar Vcl n‖ ≤ C * Real.exp (0.912 * √(n : ℝ))
  main : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (W0 n : ℂ)‖ ≤
      C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n))

/-- The statement of Theorem 197 of v190 for a sequence `OE` and coefficients `b`. -/
structure Hyp197 (OE : ℕ → ℝ) (b : ℕ → ℂ) : Prop where
  isOE : IsOE OE
  ord : ∀ J : ℕ, 1 ≤ J → ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    ‖(OE n : ℂ) - Mstar Vcl n - (-1) ^ n * (WJ b J n : ℂ)‖ ≤
      C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n))

/-! ### Replacing `M*` by `M_{J(n)}` -/

lemma transfer {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {OE : ℕ → ℝ} {X : ℕ → ℂ}
    {p c : ℝ} (hc : √Vcl / 2 + A0 / √Vcl < c)
    (h : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - Mstar Vcl n - X n‖ ≤ C * (n : ℝ) ^ p * Real.exp (c * √(n : ℝ))) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - MJn (Jn Vcl n) n - X n‖ ≤ C * (n : ℝ) ^ p * Real.exp (c * √(n : ℝ)) := by
  obtain ⟨C1, N1, h1⟩ := h
  obtain ⟨C2, N2, h2⟩ := theorem221 hu hb (V := Vcl) (by linarith [Vcl_ge])
  set c1 := √Vcl / 2 + A0 / √Vcl
  obtain ⟨Ca, hCa, ha⟩ := rpow_le_exp_sqrt (sub_pos.2 hc) (3 / 2 - p)
  refine ⟨|C1| + |C2| * Ca, max (max N1 N2) 1, fun n hn ↦ ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 := h1 n hn1
  have e2 := h2 n hn2
  have hsplit : (OE n : ℂ) - MJn (Jn Vcl n) n - X n =
      ((OE n : ℂ) - Mstar Vcl n - X n) + (Mstar Vcl n - MJn (Jn Vcl n) n) := by ring
  have hP : 0 < (n : ℝ) ^ p * Real.exp (c * √(n : ℝ)) := by positivity
  have hb2 : (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (c1 * √(n : ℝ)) ≤
      Ca * ((n : ℝ) ^ p * Real.exp (c * √(n : ℝ))) := by
    have := ha n hn3
    have hsplit2 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 - p) * (n : ℝ) ^ p := by
      rw [← Real.rpow_add hn0]; ring_nf
    have hexp : Real.exp (c * √(n : ℝ)) =
        Real.exp ((c - c1) * √(n : ℝ)) * Real.exp (c1 * √(n : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit2, hexp]
    have hq : 0 ≤ (n : ℝ) ^ p * Real.exp (c1 * √(n : ℝ)) := by positivity
    calc (n : ℝ) ^ (3 / 2 - p) * (n : ℝ) ^ p * Real.exp (c1 * √(n : ℝ)) =
        (n : ℝ) ^ (3 / 2 - p) * ((n : ℝ) ^ p * Real.exp (c1 * √(n : ℝ))) := by ring
      _ ≤ Ca * Real.exp ((c - c1) * √(n : ℝ)) * ((n : ℝ) ^ p * Real.exp (c1 * √(n : ℝ))) :=
        mul_le_mul_of_nonneg_right this hq
      _ = _ := by ring
  rw [hsplit]
  calc ‖((OE n : ℂ) - Mstar Vcl n - X n) + (Mstar Vcl n - MJn (Jn Vcl n) n)‖ ≤
      ‖(OE n : ℂ) - Mstar Vcl n - X n‖ + ‖Mstar Vcl n - MJn (Jn Vcl n) n‖ := norm_add_le _ _
    _ ≤ |C1| * ((n : ℝ) ^ p * Real.exp (c * √(n : ℝ))) +
        |C2| * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.exp (c1 * √(n : ℝ))) := by
      refine add_le_add (e1.trans ?_) (e2.trans ?_)
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hP.le
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C1| * ((n : ℝ) ^ p * Real.exp (c * √(n : ℝ))) +
        |C2| * (Ca * ((n : ℝ) ^ p * Real.exp (c * √(n : ℝ)))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
    _ = (|C1| + |C2| * Ca) * (n : ℝ) ^ p * Real.exp (c * √(n : ℝ)) := by ring

lemma exp_sqrtV (n : ℕ) : Real.exp (√(Vcl * n)) = Real.exp (√Vcl * √(n : ℝ)) := by
  rw [Real.sqrt_mul (by linarith [Vcl_ge])]

/-! ### Corollary 73 -/

/-- **Corollary 73 (a)** of v210: `OE(n) = M_{J(n)}(n) + (−1)ⁿW*(n) + O(e^{0.994√n})`.

[formalises: v210 Corollary 73 (a)]

Scope: given Lemmas P240 and P241 (b) (`Hyp240`, `Hyp241b`, as in Theorem 221) and the statement of
Theorem 195 of v189 (`Hyp195`: `OE` the coefficients of `𝒪`, and
`OE(n) = M*(n) + (−1)ⁿW*(n) + O(e^{0.912√n})`), which are not formalised. `V = Cl₂(π/3)` is
defined as the Clausen series and `1 ≤ V ≤ 1.025` is proved, which gives `c₁ < 0.994`. -/
theorem corollary73_a {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {OE : ℕ → ℝ}
    (h : Hyp195 OE) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * Wstar Vcl n‖ ≤
        C * Real.exp (0.994 * √(n : ℝ)) := by
  obtain ⟨C, N, hr⟩ := h.rem
  obtain ⟨C', N', h'⟩ := transfer (X := fun n ↦ (-1) ^ n * Wstar Vcl n) (p := 0) hu hb c1_lt
    ⟨|C|, N, fun n hn ↦ by
      refine (hr n hn).trans ?_
      rw [Real.rpow_zero, mul_one]
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_
      gcongr
      norm_num⟩
  exact ⟨C', N', fun n hn ↦ by simpa using h' n hn⟩

/-- **Corollary 73 (b)** of v210: for every `J′ ≥ 1`,
`OE(n) = M_{J(n)}(n) + (−1)ⁿRe[(1 + i)(2/√3)^{1/2}Σ_{j<J′} b_jB_j(A₁, n)]
  + O(n^{−3/4−J′/2}e^{√(Vn)})`.

[formalises: v210 Corollary 73 (b)]

Scope: given Lemmas P240 and P241 (b) and the statement of Theorem 197 of v190 (`Hyp197`, with
`OE` the coefficients of `𝒪`), which are not formalised; the coefficients `b_j` of Lemma P192 (a)
of v190 are not defined in Lean and enter as the sequence `b` of that hypothesis. `B_j(A, n)` is the
circle integral `(1/2πi)∮e^{A/τ+nτ}τ^j dτ`; its Bessel form is not formalised. -/
theorem corollary73_b {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {OE : ℕ → ℝ} {b : ℕ → ℂ}
    (h : Hyp197 OE b) (J : ℕ) (hJ : 1 ≤ J) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (WJ b J n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 4) - J / 2 : ℝ) * Real.exp (√(Vcl * n)) := by
  obtain ⟨C, N, hr⟩ := h.ord J hJ
  obtain ⟨C', N', h'⟩ := transfer (X := fun n ↦ (-1) ^ n * (WJ b J n : ℂ))
    (p := -(3 / 4) - J / 2) hu hb c1_lt_sqrtV
    ⟨C, N, fun n hn ↦ by rw [← exp_sqrtV]; exact hr n hn⟩
  exact ⟨C', N', fun n hn ↦ by rw [exp_sqrtV]; exact h' n hn⟩

/-- **Corollary 73 (c)** of v210:
`OE(n) = M_{J(n)}(n) + (−1)ⁿ(V/(6π²))^{1/4}n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + O(n^{−1/2})]`.

[formalises: v210 Corollary 73 (c)]

Scope: given Lemmas P240 and P241 (b) and the statement of Theorem 195 of v189 (`Hyp195`), which
are not formalised; the error `O(n^{−1/2})` in the bracket is written as `O(n^{−5/4}e^{√(Vn)})`
outside it. -/
theorem corollary73_c {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {OE : ℕ → ℝ}
    (h : Hyp195 OE) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖(OE n : ℂ) - MJn (Jn Vcl n) n - (-1) ^ n * (W0 n : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.exp (√(Vcl * n)) := by
  obtain ⟨C, N, hr⟩ := h.main
  obtain ⟨C', N', h'⟩ := transfer (X := fun n ↦ (-1) ^ n * (W0 n : ℂ))
    (p := -(5 / 4)) hu hb c1_lt_sqrtV
    ⟨C, N, fun n hn ↦ by rw [← exp_sqrtV]; exact hr n hn⟩
  exact ⟨C', N', fun n hn ↦ by rw [exp_sqrtV]; exact h' n hn⟩

end MockTheta.V210
