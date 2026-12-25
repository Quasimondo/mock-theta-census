module

public import MockTheta.G3BoundaryHyp
import Mathlib.Tactic

/-!
# The blocks beyond the main range (v242 §3, Step 3)

On the boundary `X₀^m = ω`, `ω² − ω + 1 = 0`, the block products satisfy
`‖P_r − ρ(rT)‖ ≤ C₁ t e^{−rmBt}` with `ρ(w) = 1 − e^{−w} + e^{−2w}`, so
`e^{−C} e^{−s²T/2} ≤ ‖Π_s‖ ≤ e^{C} Π_{r<s} ρ(rT)`; the partial factors of `F` stay away from `0`
(`‖1 − zρ‖ ≥ |Im z|` for `‖z‖ = 1` and real `ρ`). Hence the `F`-blocks are `O(e^{−s²T/2})` and
the `G`-blocks `O(e^{−TS(S+1)/4} e^{−smBt})` beyond `S`.
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.G3

variable {m B : ℕ} {Q₀ X₀ : ℂ} {A : ℤ}

/-- `P_r(t)` against `p̃(Y) = (1 − X₀^m Y^m)(1 − X₀^{−m} Y^m)`, `Y = e^{−rmBt}` (the estimate
inside `g3_P_close`). -/
lemma g3_P_diff (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htD : (|(A : ℝ)| + m * B) * t ≤ 1) (r : ℕ) :
    ‖g3_P Q₀ X₀ A B m r t - (1 - X₀ ^ m * ((Real.exp (-(r * m * B * t)) ^ m : ℝ) : ℂ)) *
        (1 - (X₀ ^ m)⁻¹ * ((Real.exp (-(r * m * B * t)) ^ m : ℝ) : ℂ))‖ ≤
      16 ^ m * m * (12 * (|(A : ℝ)| + m * B)) * t * Real.exp (-(r * m * B * t)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  set Y := Real.exp (-(r * m * B * t)) with hYdef
  have hY0 : 0 ≤ Y := (Real.exp_pos _).le
  have hY1 : Y ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ r * m * B * t := by positivity
    linarith)
  set D := |(A : ℝ)| + m * B
  -- the factors
  set x : ℕ → ℂ := fun i ↦
    (1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) *
      (1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ))
  set y : ℕ → ℂ := fun i ↦ (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) * (1 - X₀ * Q₀ ^ i * (Y : ℂ))
  have hP : g3_P Q₀ X₀ A B m r t = ∏ i ∈ range m, x i := by
    rw [g3_P, qPochhammer, qPochhammer, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [(g3_factors (A := A) (B := B) hq hX0 t r i).1,
      (g3_factors (A := A) (B := B) hq hX0 t r i).2]
  have hp : ∏ i ∈ range m, y i =
      (1 - X₀ ^ m * ((Y ^ m : ℝ) : ℂ)) * (1 - (X₀ ^ m)⁻¹ * ((Y ^ m : ℝ) : ℂ)) := by
    have e1 := g3_poch_root hm hq (X₀⁻¹ * Q₀ * Y)
    have e2 := g3_poch_root hm hq (X₀ * Y)
    rw [qPochhammer] at e1 e2
    simp only [y, prod_mul_distrib]
    rw [show ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) =
        ∏ i ∈ range m, (1 - X₀⁻¹ * Q₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring,
      show ∏ i ∈ range m, (1 - X₀ * Q₀ ^ i * (Y : ℂ)) =
        ∏ i ∈ range m, (1 - X₀ * Y * Q₀ ^ i) from prod_congr rfl fun i _ ↦ by ring, e1, e2,
      mul_pow, mul_pow, mul_pow, hq.pow_eq_one, inv_pow]
    push_cast; ring
  have hwm : ‖X₀ ^ m‖ = 1 := by rw [norm_pow, hX, one_pow]
  have hdiff : ‖∏ i ∈ range m, x i - ∏ i ∈ range m, y i‖ ≤ 16 ^ m * m * (12 * D) * t * Y := by
    have hb : ∀ i ∈ range m, |(A - (i + 1) * B) * t| ≤ D * t ∧ |-((A + i * B) * t)| ≤ D * t :=
      fun i hi ↦ by
        have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
        have hB0 : (0 : ℝ) ≤ B := by positivity
        have h1 : ((i : ℝ) + 1) * B ≤ m * B := mul_le_mul_of_nonneg_right hi' hB0
        have h2 : (i : ℝ) * B ≤ m * B := mul_le_mul_of_nonneg_right (by linarith) hB0
        have h3 : (0 : ℝ) ≤ i * B := by positivity
        have hA1 := neg_abs_le (A : ℝ)
        have hA2 := le_abs_self (A : ℝ)
        rw [abs_mul, abs_of_nonneg ht0, abs_neg, abs_mul, abs_of_nonneg ht0]
        exact ⟨mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) ht0,
          mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) ht0⟩
    have hw1 : ∀ i, ‖X₀⁻¹ * Q₀ ^ (i + 1)‖ = 1 := fun i ↦ by
      rw [norm_mul, norm_inv, norm_pow, hX, hQ1]; simp
    have hw2 : ∀ i, ‖X₀ * Q₀ ^ i‖ = 1 := fun i ↦ by rw [norm_mul, norm_pow, hX, hQ1]; simp
    have hDt : D * t ≤ 1 := htD
    have hfac := fun i (hi : i ∈ range m) ↦
      (g3_factor_close (hw1 i) ((hb i hi).1.trans hDt) hY0 hY1)
    have hfac2 := fun i (hi : i ∈ range m) ↦
      (g3_factor_close (hw2 i) ((hb i hi).2.trans hDt) hY0 hY1)
    calc _ ≤ 16 ^ (range m).card * ∑ i ∈ range m, ‖x i - y i‖ := by
          refine g3_prod_sub_le _ _ _ (by norm_num) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
          · simp only [x, norm_mul]
            nlinarith [(hfac i hi).1, (hfac2 i hi).1, norm_nonneg
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ))]
          · simp only [y, norm_mul]
            nlinarith [(hfac i hi).2.1, (hfac2 i hi).2.1, norm_nonneg
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))]
      _ ≤ 16 ^ m * ∑ _i ∈ range m, 12 * D * t * Y := by
          rw [card_range]
          gcongr with i hi
          obtain ⟨a1, a2, a3⟩ := hfac i hi
          obtain ⟨b1, b2, b3⟩ := hfac2 i hi
          have e : x i - y i =
              ((1 - X₀⁻¹ * Q₀ ^ (i + 1) * ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) -
                (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))) *
                (1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) +
              (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)) *
                ((1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) -
                  (1 - X₀ * Q₀ ^ i * (Y : ℂ))) := by simp only [x, y]; ring
          rw [e]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have h1 := (hb i hi).1
          have h2 := (hb i hi).2
          have := norm_nonneg (1 - X₀ * Q₀ ^ i *
            ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ))
          have := norm_nonneg ((1 - X₀⁻¹ * Q₀ ^ (i + 1) *
            ((Y * Real.exp ((A - (i + 1) * B) * t) : ℝ) : ℂ)) -
                (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ)))
          have := norm_nonneg (1 - X₀⁻¹ * Q₀ ^ (i + 1) * (Y : ℂ))
          have := norm_nonneg ((1 - X₀ * Q₀ ^ i * ((Y * Real.exp (-((A + i * B) * t)) : ℝ) : ℂ)) -
                  (1 - X₀ * Q₀ ^ i * (Y : ℂ)))
          nlinarith [mul_le_mul a3 b1 (norm_nonneg _) (by positivity),
            mul_le_mul a2 b3 (norm_nonneg _) (by norm_num), mul_le_mul_of_nonneg_right h1 hY0,
            mul_le_mul_of_nonneg_right h2 hY0]
      _ = 16 ^ m * m * (12 * D) * t * Y := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [hP, ← hp]
  exact hdiff


lemma g3_rhoB_le_one {w : ℝ} (hw : 0 ≤ w) : g3_rhoB w ≤ 1 := by
  have hy : Real.exp (-(2 * w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [g3_rhoB, hy]
  have h2 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [Real.exp_pos (-w)]

/-- The constant `C₁` of `g3_P_close`. -/
def g3_C1 (m : ℕ) (A : ℤ) (B : ℕ) : ℝ := 16 ^ m * m * (12 * (|(A : ℝ)| + m * B))

lemma g3_C1_nonneg : 0 ≤ g3_C1 m A B := by unfold g3_C1; positivity

/-- On the boundary: `‖P_r(t) − ρ(rT)‖ ≤ C₁ t e^{−rmBt}`, `T = m²Bt`. -/
lemma g3_P_rho (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (htD : (|(A : ℝ)| + m * B) * t ≤ 1) (r : ℕ) :
    ‖g3_P Q₀ X₀ A B m r t - ((g3_rhoB (r * (m ^ 2 * B * t)) : ℝ) : ℂ)‖ ≤
      g3_C1 m A B * t * Real.exp (-(r * m * B * t)) := by
  have h := g3_P_diff (A := A) (B := B) hm hq hX ht0 htD r
  set Z := Real.exp (-(r * m * B * t)) ^ m
  have hZ : Z = Real.exp (-(r * (m ^ 2 * B * t))) := by
    simp only [Z]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hZ2 : Real.exp (-(2 * (r * (m ^ 2 * B * t)))) = Z ^ 2 := by
    rw [hZ, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp : (1 - X₀ ^ m * (Z : ℂ)) * (1 - (X₀ ^ m)⁻¹ * (Z : ℂ)) =
      ((g3_rhoB (r * (m ^ 2 * B * t)) : ℝ) : ℂ) := by
    rw [g3_ω_inv hω, g3_rhoB, hZ2, ← hZ]; push_cast
    linear_combination (-(Z : ℂ) ^ 2) * hω
  rw [hp] at h
  exact h

lemma g3_one_sub_ge_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  -- `e^{−2x} ≤ 1 − x` on `[0, 1/2]` by convexity
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (by linarith : 0 ≤ 1 - 2 * x)
    (by linarith : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hc
  nlinarith

/-- Upper and lower bounds for `‖Π_{r<s} P_r(t)‖` on the boundary. -/
lemma g3_prod_bounds (hm : 0 < m) (hB : 0 < B) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (htD : (|(A : ℝ)| + m * B) * t ≤ 1) (htC : g3_C1 m A B * t ≤ 1 / 4) (s : ℕ) :
    Real.exp (-(6 * g3_C1 m A B)) * ∏ r ∈ range s, g3_rhoB (r * (m ^ 2 * B * t)) ≤
        ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖ ∧
      ‖∏ r ∈ range s, g3_P Q₀ X₀ A B m r t‖ ≤
        Real.exp (3 * g3_C1 m A B) * ∏ r ∈ range s, g3_rhoB (r * (m ^ 2 * B * t)) := by
  set C₁ := g3_C1 m A B
  have hC1 : 0 ≤ C₁ := g3_C1_nonneg
  set ρ : ℕ → ℝ := fun r ↦ g3_rhoB (r * (m ^ 2 * B * t))
  set e : ℕ → ℝ := fun r ↦ C₁ * t * Real.exp (-(r * m * B * t))
  have hρ : ∀ r, 3 / 4 ≤ ρ r := fun r ↦ (g3_rhoB_ge (by positivity)).2
  have he0 : ∀ r, 0 ≤ e r := fun r ↦ by positivity
  have he1 : ∀ r, e r ≤ C₁ * t := fun r ↦ mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ r * m * B * t := by positivity
                               linarith))
  have hmB : (0 : ℝ) < m * B := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  have hmB1 : (1 : ℝ) ≤ m * B := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith
  have hsum : ∑ r ∈ range s, e r ≤ 2 * C₁ := by
    have h := g3_sum_Y_le hmB ht0 s
    have e' : ∑ r ∈ range s, e r = C₁ * t * ∑ r ∈ range s, Real.exp (-(r * (m * B) * t)) := by
      rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_; simp only [e]; ring_nf
    rw [e']
    have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C₁ * t)
    have h3 : C₁ * t * (1 + 1 / (m * B * t)) = C₁ * t + C₁ / (m * B) := by
      field_simp
    have h4 : C₁ / (m * B) ≤ C₁ := div_le_self hC1 hmB1
    nlinarith
  have hP := fun r ↦ g3_P_rho (A := A) (B := B) hm hq hX hω ht0.le htD r
  rw [norm_prod]
  constructor
  · have hr : ∀ r ∈ range s, ρ r * Real.exp (-(8 / 3 * e r)) ≤ ‖g3_P Q₀ X₀ A B m r t‖ :=
      fun r _ ↦ by
        have h1 := norm_sub_norm_le ((g3_rhoB (r * (m ^ 2 * B * t)) : ℝ) : ℂ)
          (g3_P Q₀ X₀ A B m r t)
        rw [norm_sub_rev] at h1
        rw [norm_real, Real.norm_of_nonneg (by linarith [hρ r])] at h1
        have h2 := hP r
        have hx : 4 / 3 * e r ≤ 1 / 2 := by linarith [he1 r]
        have h3 := g3_one_sub_ge_exp (by linarith [he0 r]) hx
        have h4 : e r ≤ ρ r * (4 / 3 * e r) := by nlinarith [hρ r, he0 r]
        calc ρ r * Real.exp (-(8 / 3 * e r)) = ρ r * Real.exp (-(2 * (4 / 3 * e r))) := by
              ring_nf
          _ ≤ ρ r * (1 - 4 / 3 * e r) :=
              mul_le_mul_of_nonneg_left h3 (by linarith [hρ r])
          _ ≤ _ := by simp only [ρ, e] at *; nlinarith
    have hprod := Finset.prod_le_prod₀ (fun r _ ↦ mul_nonneg (by linarith [hρ r])
      (Real.exp_pos _).le) hr
    rw [prod_mul_distrib, ← Real.exp_sum] at hprod
    have hexp : Real.exp (-(6 * C₁)) ≤ Real.exp (∑ r ∈ range s, -(8 / 3 * e r)) := by
      apply Real.exp_le_exp.2
      rw [sum_neg_distrib, ← mul_sum]
      nlinarith
    have hρ0 : 0 ≤ ∏ r ∈ range s, ρ r := prod_nonneg fun r _ ↦ by linarith [hρ r]
    calc _ = Real.exp (-(6 * C₁)) * ∏ r ∈ range s, ρ r := rfl
      _ ≤ (∏ r ∈ range s, ρ r) * Real.exp (∑ r ∈ range s, -(8 / 3 * e r)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hexp hρ0
      _ ≤ _ := hprod
  · have hr : ∀ r ∈ range s, ‖g3_P Q₀ X₀ A B m r t‖ ≤ ρ r * Real.exp (4 / 3 * e r) :=
      fun r _ ↦ by
        have h1 := norm_le_insert' (g3_P Q₀ X₀ A B m r t)
          ((g3_rhoB (r * (m ^ 2 * B * t)) : ℝ) : ℂ)
        rw [norm_real, Real.norm_of_nonneg (by linarith [hρ r])] at h1
        have h2 := hP r
        have h3 := Real.add_one_le_exp (4 / 3 * e r)
        have h4 : e r ≤ ρ r * (4 / 3 * e r) := by nlinarith [hρ r, he0 r]
        calc _ ≤ ρ r + e r := by simp only [ρ, e] at *; linarith
          _ ≤ ρ r * (4 / 3 * e r + 1) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith [hρ r])
    have hprod := Finset.prod_le_prod₀ (fun r _ ↦ norm_nonneg _) hr
    rw [prod_mul_distrib, ← Real.exp_sum] at hprod
    have hexp : Real.exp (∑ r ∈ range s, 4 / 3 * e r) ≤ Real.exp (3 * C₁) := by
      apply Real.exp_le_exp.2
      rw [← mul_sum]
      nlinarith
    have hρ0 : 0 ≤ ∏ r ∈ range s, ρ r := prod_nonneg fun r _ ↦ by linarith [hρ r]
    calc _ ≤ _ := hprod
      _ ≤ (∏ r ∈ range s, ρ r) * Real.exp (3 * C₁) := mul_le_mul_of_nonneg_left hexp hρ0
      _ = _ := by rw [mul_comm]

/-! ### Single terms -/

/-- The `j`-th summand of `F`. -/
def g3_FFj (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B j : ℕ) (p : ℝ × ℝ) : ℂ :=
  Q₀ ^ (j * (j + 1)) * g3_E2 (2 * j + 1) (j * (j + 1) * B) p /
    ((∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i p) * ∏ i ∈ range (j + 1), g3_f2 Q₀ X₀ A B i p)

/-- The `j`-th summand of `G`. -/
def g3_GGj (m : ℕ) (Q₀ X₀ : ℂ) (A : ℤ) (B j : ℕ) (p : ℝ × ℝ) : ℂ :=
  X₀⁻¹ ^ 2 * g3_E2 0 (-(2 * A)) p * ((∏ i ∈ range j, g3_f2 Q₀ X₀ A B i p) *
    (∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i p) * Q₀ ^ (j + 1) * g3_E2 1 ((j + 1) * B) p)

lemma g3_FF_eq_sum (p : ℝ × ℝ) : g3_FF m Q₀ X₀ A B p = ∑ j ∈ range m, g3_FFj m Q₀ X₀ A B j p :=
  rfl

lemma g3_GG_eq_sum (p : ℝ × ℝ) : g3_GG m Q₀ X₀ A B p = ∑ j ∈ range m, g3_GGj m Q₀ X₀ A B j p := by
  rw [g3_GG, mul_sum]; rfl

/-- One term of `g₃` in the `s`-th block. -/
lemma g3_fwd_term_blk (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s j : ℕ) :
    g3_Qt Q₀ B t ^ ((s * m + j + 1) * (s * m + j)) /
      ((g3_Xt X₀ A t; g3_Qt Q₀ B t)_(s * m + j + 1) *
        (g3_Qt Q₀ B t / g3_Xt X₀ A t; g3_Qt Q₀ B t)_(s * m + j + 1)) =
      ((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
        (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t)⁻¹ * g3_FFj m Q₀ X₀ A B j (s * m * B * t, t) := by
  rw [g3_FFj]
  have b1 := g3_poch_blocks (g3_Xt X₀ A t) (g3_Qt Q₀ B t) m s (j + 1)
  have b2 := g3_poch_blocks (g3_Qt Q₀ B t / g3_Xt X₀ A t) (g3_Qt Q₀ B t) m s (j + 1)
  rw [show s * m + j + 1 = s * m + (j + 1) by ring] at *
  rw [b1, b2, g3_poch_f1 hq hX, g3_poch_f2 hq hX, g3_Qt_pow]
  rw [show s * m + (j + 1) = s * m + j + 1 by ring] at *
  rw [(g3_Q0_pow_block hq s j).1, g3_E2_eq]
  have hP : ∀ r, g3_P Q₀ X₀ A B m r t =
      (g3_Qt Q₀ B t / g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m *
        (g3_Xt X₀ A t * g3_Qt Q₀ B t ^ (r * m); g3_Qt Q₀ B t)_m := fun r ↦ rfl
  simp only [hP, prod_mul_distrib]
  have he : ((Real.exp (-(((s * m + j + 1) * (s * m + j) : ℕ) * B * t)) : ℝ) : ℂ) =
      ((Real.exp (-(s ^ 2 * (m ^ 2 * B * t))) : ℝ) : ℂ) *
        ((Real.exp (-((2 * j + 1) * (s * m * B * t, t).1 + j * (j + 1) * B * (s * m * B * t,
          t).2)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add]; congr 2; push_cast; ring
  rw [he]
  simp only [div_eq_mul_inv, mul_inv]
  push_cast
  ring

/-- One term of `X^{−2} g̃` in the `s`-th block. -/
lemma g3_tail_term (hq : IsPrimitiveRoot Q₀ m) (hX : X₀ ≠ 0) (t : ℝ) (s j : ℕ) :
    (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_u Q₀ X₀ A B (s * m + j) t =
      (∏ r ∈ range s, g3_P Q₀ X₀ A B m r t) * g3_GGj m Q₀ X₀ A B j (s * m * B * t, t) := by
  rw [g3_u_block, g3_GGj]
  rw [g3_poch_f1 hq hX, g3_poch_f2 hq hX, g3_Qt_pow]
  have hj : Q₀ ^ (s * m + j + 1) *
      ((Real.exp (-(((s * m + j + 1 : ℕ) : ℝ) * B * t)) : ℝ) : ℂ) =
      Q₀ ^ (j + 1) * g3_E2 1 ((j + 1) * B) (s * m * B * t, t) := by
    rw [(g3_Q0_pow_block hq s j).2, g3_E2_eq]; congr 3; push_cast; ring
  have hXi : (g3_Xt X₀ A t)⁻¹ ^ 2 = X₀⁻¹ ^ 2 * g3_E2 0 (-(2 * A)) (s * m * B * t, t) := by
    rw [g3_Xt, g3_E2_eq, mul_inv, mul_pow, ← ofReal_inv, ← ofReal_pow, ← Real.exp_neg,
      ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  rw [hXi, hj]
  ring

/-! ### Bounds for the single terms -/

/-- `‖1 − zρ‖ ≥ |Im z|` for `‖z‖ = 1` and real `ρ`. -/
lemma g3_one_sub_real_ge {z : ℂ} (hz : ‖z‖ = 1) (ρ : ℝ) : |z.im| ≤ ‖1 - z * (ρ : ℂ)‖ := by
  have hzc : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have e : ‖1 - z * (ρ : ℂ)‖ = ‖(starRingEnd ℂ) z - (ρ : ℂ)‖ := by
    have : (starRingEnd ℂ) z - (ρ : ℂ) = (starRingEnd ℂ) z * (1 - z * (ρ : ℂ)) := by
      rw [mul_sub, mul_one, ← mul_assoc, hzc, one_mul]
    rw [this, norm_mul, Complex.norm_conj, hz, one_mul]
  rw [e]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp

lemma g3_im_ne_zero {z ω : ℂ} {m : ℕ} (hω : ω ^ 2 - ω + 1 = 0) (hz : z ^ m = ω) : z.im ≠ 0 := by
  intro h
  have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [h])
  rw [hz', ← ofReal_pow] at hz
  rw [← hz] at hω
  have : ((z.re ^ m) ^ 2 - z.re ^ m + 1 : ℝ) = 0 := by exact_mod_cast hω
  nlinarith [sq_nonneg (z.re ^ m - 1 / 2)]

lemma g3_E2_norm (a c : ℝ) (p : ℝ × ℝ) : ‖g3_E2 a c p‖ = Real.exp (-(a * p.1 + c * p.2)) := by
  rw [g3_E2_eq, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The positive constant bounding the partial products of `F` from below. -/
def g3_cF (m : ℕ) (Q₀ X₀ : ℂ) : ℝ :=
  ∏ i ∈ range m, (|(X₀ * Q₀ ^ i).im| * |(X₀⁻¹ * Q₀ ^ (i + 1)).im|)

lemma g3_cF_pos (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) :
    0 < g3_cF m Q₀ X₀ := by
  have hX0 : X₀ ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hω; norm_num at hω
  have hω' : (1 - X₀ ^ m) ^ 2 - (1 - X₀ ^ m) + 1 = 0 := by linear_combination hω
  refine prod_pos fun i _ ↦ mul_pos (abs_pos.2 (g3_im_ne_zero (m := m) hω ?_))
    (abs_pos.2 (g3_im_ne_zero (m := m) hω' ?_))
  · rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  · rw [mul_pow, ← pow_mul, mul_comm (i + 1) m, pow_mul, hq.pow_eq_one, one_pow, mul_one,
      inv_pow, g3_ω_inv hω]

lemma g3_cF_le (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1) {j : ℕ} (hj : j < m)
    (p : ℝ × ℝ) : g3_cF m Q₀ X₀ ≤
      ‖(∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i p) * ∏ i ∈ range (j + 1), g3_f2 Q₀ X₀ A B i p‖ := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hz : ∀ i, ‖X₀ * Q₀ ^ i‖ = 1 := fun i ↦ by rw [norm_mul, norm_pow, hX, hQ1]; simp
  have hw : ∀ i, ‖X₀⁻¹ * Q₀ ^ (i + 1)‖ = 1 := fun i ↦ by
    rw [norm_mul, norm_inv, norm_pow, hX, hQ1]; simp
  have hc : ∀ i, 0 ≤ |(X₀ * Q₀ ^ i).im| * |(X₀⁻¹ * Q₀ ^ (i + 1)).im| ∧
      |(X₀ * Q₀ ^ i).im| * |(X₀⁻¹ * Q₀ ^ (i + 1)).im| ≤ 1 := fun i ↦
    ⟨by positivity, by
      have h1 := (Complex.abs_im_le_norm (X₀ * Q₀ ^ i)).trans (hz i).le
      have h2 := (Complex.abs_im_le_norm (X₀⁻¹ * Q₀ ^ (i + 1))).trans (hw i).le
      nlinarith [abs_nonneg (X₀ * Q₀ ^ i).im, abs_nonneg (X₀⁻¹ * Q₀ ^ (i + 1)).im]⟩
  calc g3_cF m Q₀ X₀ ≤ ∏ i ∈ range (j + 1), (|(X₀ * Q₀ ^ i).im| * |(X₀⁻¹ * Q₀ ^ (i + 1)).im|) := by
        rw [g3_cF, ← prod_range_mul_prod_Ico _ (show j + 1 ≤ m by omega)]
        exact mul_le_of_le_one_right (prod_nonneg fun i _ ↦ (hc i).1)
          (prod_le_one₀ (fun i _ ↦ (hc i).1) fun i _ ↦ (hc i).2)
    _ ≤ ∏ i ∈ range (j + 1), (‖g3_f1 Q₀ X₀ A B i p‖ * ‖g3_f2 Q₀ X₀ A B i p‖) := by
        refine prod_le_prod₀ (fun i _ ↦ (hc i).1) fun i _ ↦ ?_
        rw [g3_f1, g3_f2, g3_E2_eq, g3_E2_eq]
        exact mul_le_mul (g3_one_sub_real_ge (hz i) _) (g3_one_sub_real_ge (hw i) _)
          (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [norm_mul, norm_prod, norm_prod, prod_mul_distrib]

lemma g3_FFj_bound (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    (hω : (X₀ ^ m) ^ 2 - X₀ ^ m + 1 = 0) {j : ℕ} (hj : j < m) {η t : ℝ} (hη : 0 ≤ η)
    (ht : 0 ≤ t) : ‖g3_FFj m Q₀ X₀ A B j (η, t)‖ ≤ 1 / g3_cF m Q₀ X₀ := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hc := g3_cF_pos hm hq hω
  rw [g3_FFj, norm_div, norm_mul, norm_pow, hQ1, one_pow, one_mul, g3_E2_norm]
  have a1 : (0 : ℝ) ≤ (2 * j + 1) * η := by positivity
  have a2 : (0 : ℝ) ≤ j * (j + 1) * B * t := by positivity
  have h1 : Real.exp (-((2 * j + 1) * (η, t).1 + j * (j + 1) * B * (η, t).2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by dsimp only; linarith)
  exact div_le_div₀ zero_le_one h1 hc (g3_cF_le (A := A) (B := B) hm hq hX hj _)

lemma g3_f_le_four {z : ℂ} (hz : ‖z‖ = 1) {c η t : ℝ} (hη : 0 ≤ η) (hct : -1 ≤ c * t) :
    ‖1 - z * g3_E2 1 c (η, t)‖ ≤ 4 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, hz, one_mul, g3_E2_norm]
  have : Real.exp (-(1 * (η, t).1 + c * (η, t).2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.2 (by dsimp only; linarith)
  linarith [Real.exp_one_lt_d9]

lemma g3_GGj_bound (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1) {j : ℕ}
    (hj : j < m) {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) (htD : (|(A : ℝ)| + m * B) * t ≤ 1) :
    ‖g3_GGj m Q₀ X₀ A B j (η, t)‖ ≤ 8 * 4 ^ (2 * m) * Real.exp (-η) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hA : |(A : ℝ)| * t ≤ 1 := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m * B) ht]
  have hA1 := neg_abs_le (A : ℝ)
  have hA2 := le_abs_self (A : ℝ)
  have hf1 : ∀ i, ‖g3_f1 Q₀ X₀ A B i (η, t)‖ ≤ 4 := fun i ↦ by
    refine g3_f_le_four (by rw [norm_mul, norm_pow, hX, hQ1]; simp) hη ?_
    have : (0 : ℝ) ≤ i * B * t := by positivity
    nlinarith
  have hf2 : ∀ i, ‖g3_f2 Q₀ X₀ A B i (η, t)‖ ≤ 4 := fun i ↦ by
    refine g3_f_le_four (by rw [norm_mul, norm_inv, norm_pow, hX, hQ1]; simp) hη ?_
    have : (0 : ℝ) ≤ (i + 1) * B * t := by positivity
    nlinarith
  have hp1 : ‖∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i (η, t)‖ ≤ 4 ^ m := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hf1 i).trans ?_
    rw [prod_const, card_range]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : ‖∏ i ∈ range j, g3_f2 Q₀ X₀ A B i (η, t)‖ ≤ 4 ^ m := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hf2 i).trans ?_
    rw [prod_const, card_range]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 : ‖g3_E2 0 (-(2 * A)) (η, t)‖ ≤ 8 := by
    rw [g3_E2_norm]
    have : Real.exp (-(0 * (η, t).1 + -(2 * (A : ℝ)) * (η, t).2)) ≤ Real.exp 2 :=
      Real.exp_le_exp.2 (by dsimp only; nlinarith)
    have h2 : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hE1 : ‖g3_E2 1 ((j + 1) * B) (η, t)‖ ≤ Real.exp (-η) := by
    rw [g3_E2_norm]
    have : (0 : ℝ) ≤ (j + 1) * B * t := by positivity
    exact Real.exp_le_exp.2 (by dsimp only; linarith)
  rw [g3_GGj, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, hX,
    norm_pow, hQ1]
  simp only [inv_one, one_pow, one_mul, mul_one]
  have h4 : (4 : ℝ) ^ (2 * m) = 4 ^ m * 4 ^ m := by rw [two_mul, pow_add]
  rw [h4]
  have := norm_nonneg (∏ i ∈ range j, g3_f2 Q₀ X₀ A B i (η, t))
  have := norm_nonneg (∏ i ∈ range (j + 1), g3_f1 Q₀ X₀ A B i (η, t))
  have := norm_nonneg (g3_E2 0 (-(2 * A)) (η, t))
  have := norm_nonneg (g3_E2 1 ((j + 1) * B) (η, t))
  calc _ ≤ 8 * (4 ^ m * 4 ^ m * Real.exp (-η)) := by gcongr
    _ = _ := by ring

lemma g3_sum_range_id_real (S : ℕ) : ∑ r ∈ range (S + 1), (r : ℝ) = S * (S + 1) / 2 := by
  induction S with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Π_{r<s} ρ(rT) ≤ e^{−TS(S+1)/4}` for `s ≥ S + 1` and `ST ≤ 1/4`. -/
lemma g3_rho_prod_tail {T : ℝ} (hT : 0 < T) {S s : ℕ} (hS : S * T ≤ 1 / 4) (hs : S + 1 ≤ s) :
    ∏ r ∈ range s, g3_rhoB (r * T) ≤ Real.exp (-(T * S * (S + 1) / 4)) := by
  have hρ0 : ∀ r : ℕ, 0 ≤ g3_rhoB (r * T) := fun r ↦
    le_trans (by norm_num) (g3_rhoB_ge (by positivity)).2
  rw [← prod_range_mul_prod_Ico _ hs]
  have h2 : ∏ r ∈ Ico (S + 1) s, g3_rhoB (r * T) ≤ 1 :=
    prod_le_one₀ (fun r _ ↦ hρ0 r) fun r _ ↦ g3_rhoB_le_one (by positivity)
  have h1 : ∏ r ∈ range (S + 1), g3_rhoB (r * T) ≤ ∏ r ∈ range (S + 1), Real.exp (-(r * T / 2)) :=
    prod_le_prod₀ (fun r _ ↦ hρ0 r) fun r hr ↦ by
      have hr' : (r : ℝ) ≤ S := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hr)
      have := g3_rhoB_le (w := r * T) (by positivity) (by nlinarith)
      rwa [show r * T / 2 = (r * T) / 2 by ring]
  rw [← Real.exp_sum] at h1
  have hsum : ∑ r ∈ range (S + 1), -((r : ℝ) * T / 2) = -(T * S * (S + 1) / 4) := by
    rw [sum_neg_distrib, ← sum_div, ← sum_mul]
    rw [g3_sum_range_id_real]; ring
  rw [hsum] at h1
  calc _ ≤ Real.exp (-(T * S * (S + 1) / 4)) * 1 :=
        mul_le_mul h1 h2 (prod_nonneg fun r _ ↦ hρ0 r) (Real.exp_pos _).le
    _ = _ := mul_one _

end MockTheta.G3
