module

public import MockTheta.Theorem221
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
come from `1 ≤ V ≤ 1.025`, proved from the Clausen series in blocks of six terms.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### `V = Cl₂(π/3)` and the bounds `1 ≤ V ≤ 1.05` -/

/-- The terms `sin(kπ/3)/k²`, `k ≥ 1`. -/
def clT (k : ℕ) : ℝ := Real.sin (((k : ℝ) + 1) * π / 3) / ((k : ℝ) + 1) ^ 2

/-- `V = Cl₂(π/3) = Σ_{k≥1} sin(kπ/3)/k²`. -/
def Vcl : ℝ := ∑' k : ℕ, clT k

lemma summable_clT : Summable clT := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) ?_ fun k ↦ ?_
  · exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · rw [clT, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- `g(m) = 1/(6m+1)² + 1/(6m+2)² − 1/(6m+4)² − 1/(6m+5)²`. -/
def gB (m : ℕ) : ℝ := 1 / (6 * (m : ℝ) + 1) ^ 2 + 1 / (6 * (m : ℝ) + 2) ^ 2 -
  1 / (6 * (m : ℝ) + 4) ^ 2 - 1 / (6 * (m : ℝ) + 5) ^ 2

lemma clT_block (m : ℕ) : ∑ r ∈ Finset.range 6, clT (6 * m + r) = √3 / 2 * gB m := by
  have hs : ∀ r : ℕ, Real.sin ((((6 * m + r : ℕ) : ℝ) + 1) * π / 3) =
      Real.sin (((r : ℝ) + 1) * π / 3) := fun r ↦ by
    rw [show (((6 * m + r : ℕ) : ℝ) + 1) * π / 3 = ((r : ℝ) + 1) * π / 3 + m * (2 * π) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi]
  simp only [clT, hs, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h1 : Real.sin (((0 : ℕ) + 1 : ℝ) * π / 3) = √3 / 2 := by
    rw [show (((0 : ℕ) : ℝ) + 1) * π / 3 = π / 3 by push_cast; ring, Real.sin_pi_div_three]
  have h2 : Real.sin ((((1 : ℕ) : ℝ) + 1) * π / 3) = √3 / 2 := by
    rw [show (((1 : ℕ) : ℝ) + 1) * π / 3 = π - π / 3 by push_cast; ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h3 : Real.sin ((((2 : ℕ) : ℝ) + 1) * π / 3) = 0 := by
    rw [show (((2 : ℕ) : ℝ) + 1) * π / 3 = π by push_cast; ring, Real.sin_pi]
  have h4 : Real.sin ((((3 : ℕ) : ℝ) + 1) * π / 3) = -(√3 / 2) := by
    rw [show (((3 : ℕ) : ℝ) + 1) * π / 3 = π / 3 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have h5 : Real.sin ((((4 : ℕ) : ℝ) + 1) * π / 3) = -(√3 / 2) := by
    rw [show (((4 : ℕ) : ℝ) + 1) * π / 3 = 2 * π - π / 3 by push_cast; ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three]
  have h6 : Real.sin ((((5 : ℕ) : ℝ) + 1) * π / 3) = 0 := by
    rw [show (((5 : ℕ) : ℝ) + 1) * π / 3 = 2 * π by push_cast; ring, Real.sin_two_pi]
  rw [h1, h2, h3, h4, h5, h6, gB]
  push_cast
  ring

lemma gB_nonneg (m : ℕ) : 0 ≤ gB m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a : 1 / (6 * (m : ℝ) + 4) ^ 2 ≤ 1 / (6 * (m : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have b : 1 / (6 * (m : ℝ) + 5) ^ 2 ≤ 1 / (6 * (m : ℝ) + 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [gB]; linarith

lemma diff_sq_le {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (k : ℝ) (hk : 0 ≤ k) :
    1 / (x + a) ^ 2 - 1 / (x + a + k) ^ 2 ≤ k * (2 * (x + a) + k) / x ^ 4 := by
  have h1 : 1 / (x + a) ^ 2 - 1 / (x + a + k) ^ 2 =
      k * (2 * (x + a) + k) / ((x + a) ^ 2 * (x + a + k) ^ 2) := by
    field_simp; ring
  rw [h1]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h2 : x ^ 2 ≤ (x + a) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  have h3 : x ^ 2 ≤ (x + a + k) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
    _ ≤ (x + a) ^ 2 * (x + a + k) ^ 2 := mul_le_mul h2 h3 (by positivity) (by positivity)

lemma gB_le {m : ℕ} (hm : 1 ≤ m) : gB m ≤ 1 / (12 * (m : ℝ) ^ 3) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set x := 6 * (m : ℝ)
  have hx : 0 < x := by positivity
  have e1 := diff_sq_le hx (a := 1) (by norm_num) 3 (by norm_num)
  have e2 := diff_sq_le hx (a := 2) (by norm_num) 3 (by norm_num)
  have hg : gB m = (1 / (x + 1) ^ 2 - 1 / (x + 1 + 3) ^ 2) + (1 / (x + 2) ^ 2 -
      1 / (x + 2 + 3) ^ 2) := by
    rw [gB]; simp only [x]; ring_nf
  rw [hg]
  have hsum : 3 * (2 * (x + 1) + 3) / x ^ 4 + 3 * (2 * (x + 2) + 3) / x ^ 4 ≤
      1 / (12 * (m : ℝ) ^ 3) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [x]
    nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 3, pow_pos (show (0 : ℝ) < m by linarith) 4]
  linarith

lemma Vcl_tendsto : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, √3 / 2 * gB m) atTop (𝓝 Vcl) := by
  have h := summable_clT.hasSum.tendsto_sum_nat
  have h6 : Tendsto (fun M : ℕ ↦ 6 * M) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  refine (h.comp h6).congr fun M ↦ ?_
  simp only [Function.comp_apply]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 6 * (M + 1) = 6 * M + 6 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ M,
      clT_block]

lemma Vcl_ge : 1 ≤ Vcl := by
  refine ge_of_tendsto Vcl_tendsto (eventually_atTop.2 ⟨2, fun M hM ↦ ?_⟩)
  have h2 : ∑ m ∈ Finset.range 2, √3 / 2 * gB m ≤ ∑ m ∈ Finset.range M, √3 / 2 * gB m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hM) fun m _ _ ↦
      mul_nonneg (by positivity) (gB_nonneg m)
  refine le_trans ?_ h2
  have hs3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gB]
  norm_num
  nlinarith

lemma Vcl_le : Vcl ≤ 1.025 := by
  have hq : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 3), gB m ≤
      gB 0 + gB 1 + gB 2 + 1 / 72 - 1 / (36 * ((k : ℝ) + 2)) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ]; norm_num
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by ring, Finset.sum_range_succ]
      have hg := gB_le (m := k + 3) (by omega)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ht : 1 / (12 * (((k + 3 : ℕ) : ℝ)) ^ 3) ≤
          1 / (36 * ((k : ℝ) + 2)) - 1 / (36 * (((k + 1 : ℕ) : ℝ) + 2)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [pow_pos (show (0 : ℝ) < k + 3 by linarith) 2]
      linarith
  refine le_of_tendsto Vcl_tendsto (eventually_atTop.2 ⟨3, fun M hM ↦ ?_⟩)
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
  rw [← Finset.mul_sum]
  have h := hq k
  have hk : 0 ≤ 1 / (36 * ((k : ℝ) + 2)) := by positivity
  have hs3 : √3 ≤ 1.73206 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hval : gB 0 + gB 1 + gB 2 + 1 / 72 ≤ 1.18282 := by simp only [gB]; norm_num
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (k + 3), gB m :=
    Finset.sum_nonneg fun m _ ↦ gB_nonneg m
  calc √3 / 2 * ∑ m ∈ Finset.range (k + 3), gB m ≤ 1.73206 / 2 * 1.18282 := by
        gcongr; linarith
    _ ≤ 1.025 := by norm_num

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
