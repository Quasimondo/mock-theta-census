module

public import MockTheta.N63D1
public import MockTheta.N53T284B
import Mathlib.Tactic

/-!
# v255 Corollary 116 from the estimate `|ρ₂| ≤ C₀/X`

Notation of v255 §1, §3 and `N53T284B.lean`: `X` odd, `x = 1/X`, `a = c/X`, `Π = n53_Pi a X`,
`T_dec = n53_Tdec a X`, `E₀ = iPe^{−πia}z^X I(a/b)` (`n63_d_E0 a X`), `φ = (1 + √5)/2`.

* `n63_d_layer_of`: if `|‖E₀‖ − |Π|·T_dec| ≤ (C₀/X)·|Π|·T_dec` for all odd `X ≥ X₁` and
  `0 < a < 1` (v255 Theorem 284 (2) for `ρ₂`), then `|E₀/Π| = φ^{1−2c} + O(1/X)` uniformly in
  `0 < c ≤ C` (with `n63_d_Tdec_layer`); `n63_d_layer_one_of`: the same at `a = 1 − c/X` with
  `φ^{−1−2c}` (the second claim of v263 Corollary 131);
* `n63_d_cmp_of`: the comparisons of Corollary 116 for fixed `c`: `2|E₀| > |Π|` for large `X` if
  `2φ^{1−2c} > 1` (that is `c < (1 + log_φ 2)/2`), `2|E₀| < |Π|` if `2φ^{1−2c} < 1`, and the same
  for `|E₀|` against `|Π|` with `c < ½`, `c > ½`.
-/

@[expose] public section

open Complex Filter
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N53

/-- `E₀ = iPe^{−πia}z^X I(a/b)` at `x = 1/X` (v255 §1). -/
def n63_d_E0 (a : ℝ) (X : ℕ) : ℂ :=
  I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
    n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))

/-- The hypothesis "`|ρ₂| ≤ C₀/X`" of Corollary 116 for odd `X ≥ X₁`. -/
def n63_d_rho2 (C₀ : ℝ) (X₁ : ℕ) : Prop :=
  ∀ X : ℕ, Odd X → X₁ ≤ X → ∀ a : ℝ, 0 < a → a < 1 →
    |‖n63_d_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X| ≤ C₀ / X * (‖n53_Pi a X‖ * n53_Tdec a X)

/-- `|E₀/Π| = φ^{1−2c} + O(1/X)` uniformly for `0 < c ≤ C`, given `|ρ₂| ≤ C₀/X`. -/
theorem n63_d_layer_of {C₀ : ℝ} {X₁ : ℕ} (hC₀ : 0 ≤ C₀) (h : n63_d_rho2 C₀ X₁) {C : ℝ}
    (hC : 0 < C) :
    ∃ K : ℝ, ∃ X₀ : ℕ, ∀ c : ℝ, 0 < c → c ≤ C → ∀ X : ℕ, Odd X → X₀ ≤ X →
      |‖n63_d_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)| ≤ K / X := by
  obtain ⟨K₁, hK₁⟩ := n63_d_Tdec_layer hC
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  -- a bound for `T_dec` in the layer
  set B : ℝ := φ + |K₁|
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  refine ⟨|K₁| + C₀ * B, max X₁ N, fun c hc hcC X hXo hX ↦ ?_⟩
  have hXN : N ≤ X := (le_max_right _ _).trans hX
  have hXR : C + 1 < (X : ℝ) := hN.trans_le (by exact_mod_cast hXN)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hcX : c < X := by linarith
  have ha0 : 0 < c / X := div_pos hc hX0
  have ha1 : c / X < 1 := (div_lt_one hX0).2 hcX
  have hPm := n53_Pi_ne ha0 ha1 hX0
  have hPn : 0 < ‖n53_Pi (c / X) X‖ := norm_pos_iff.2 hPm
  have hT := hK₁ c X hc hcC hX1 hcX
  have hTd0 : 0 ≤ n53_Tdec (c / X) X := by unfold n53_Tdec; positivity
  have hP1 : φ ^ (1 - 2 * c) ≤ φ := by
    calc φ ^ (1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
      _ = φ := Real.rpow_one φ
  have hTB : n53_Tdec (c / X) X ≤ B := by
    have h1 := (abs_le.1 hT).2
    have h2 : K₁ / X ≤ |K₁| := by
      calc K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
        _ ≤ |K₁| := div_le_self (abs_nonneg _) hX1
    linarith
  have hr := h X hXo ((le_max_left _ _).trans hX) (c / X) ha0 ha1
  -- divide by `|Π|`
  have hr' : |‖n63_d_E0 (c / X) X / n53_Pi (c / X) X‖ - n53_Tdec (c / X) X| ≤
      C₀ / X * n53_Tdec (c / X) X := by
    rw [norm_div]
    have e : ‖n63_d_E0 (c / X) X‖ / ‖n53_Pi (c / X) X‖ - n53_Tdec (c / X) X =
        (‖n63_d_E0 (c / X) X‖ - ‖n53_Pi (c / X) X‖ * n53_Tdec (c / X) X) /
          ‖n53_Pi (c / X) X‖ := by field_simp
    rw [e, abs_div, abs_of_pos hPn, div_le_iff₀ hPn]
    calc _ ≤ C₀ / X * (‖n53_Pi (c / X) X‖ * n53_Tdec (c / X) X) := hr
      _ = _ := by ring
  have hK1X : K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
  have hCB : C₀ / X * n53_Tdec (c / X) X ≤ C₀ * B / X := by
    rw [div_mul_eq_mul_div, mul_comm C₀ B, mul_comm C₀ (n53_Tdec _ _)]
    gcongr
  calc |‖n63_d_E0 (c / X) X / n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)|
      ≤ |‖n63_d_E0 (c / X) X / n53_Pi (c / X) X‖ - n53_Tdec (c / X) X| +
          |n53_Tdec (c / X) X - φ ^ (1 - 2 * c)| := abs_sub_le _ _ _
    _ ≤ C₀ * B / X + |K₁| / X := by linarith
    _ = (|K₁| + C₀ * B) / X := by ring

/-- The other side: `|E₀/Π| = φ^{−1−2c} + O(1/X)` at `a = 1 − c/X`, uniformly for `0 < c ≤ C`,
given `|ρ₂| ≤ C₀/X`. -/
theorem n63_d_layer_one_of {C₀ : ℝ} {X₁ : ℕ} (hC₀ : 0 ≤ C₀) (h : n63_d_rho2 C₀ X₁) {C : ℝ}
    (hC : 0 < C) :
    ∃ K : ℝ, ∃ X₀ : ℕ, ∀ c : ℝ, 0 < c → c ≤ C → ∀ X : ℕ, Odd X → X₀ ≤ X →
      |‖n63_d_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)| ≤ K / X := by
  obtain ⟨K₁, hK₁⟩ := n63_d_Tdec_layer_one hC
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := Real.one_lt_goldenRatio
  -- a bound for `T_dec` in the layer
  set B : ℝ := φ + |K₁|
  obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
  refine ⟨|K₁| + C₀ * B, max X₁ N, fun c hc hcC X hXo hX ↦ ?_⟩
  have hXN : N ≤ X := (le_max_right _ _).trans hX
  have hXR : C + 1 < (X : ℝ) := hN.trans_le (by exact_mod_cast hXN)
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hcX : c < X := by linarith
  have ha0' : 0 < c / X := div_pos hc hX0
  have ha1' : c / X < 1 := (div_lt_one hX0).2 hcX
  have ha0 : 0 < 1 - c / X := by linarith
  have ha1 : 1 - c / X < 1 := by linarith
  have hPm := n53_Pi_ne ha0 ha1 hX0
  have hPn : 0 < ‖n53_Pi (1 - c / X) X‖ := norm_pos_iff.2 hPm
  have hT := hK₁ c X hc hcC hX1 hcX
  have hTd0 : 0 ≤ n53_Tdec (1 - c / X) X := by unfold n53_Tdec; positivity
  have hP1 : φ ^ (-1 - 2 * c) ≤ φ := by
    calc φ ^ (-1 - 2 * c) ≤ φ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hφ1.le (by linarith)
      _ = φ := Real.rpow_one φ
  have hTB : n53_Tdec (1 - c / X) X ≤ B := by
    have h1 := (abs_le.1 hT).2
    have h2 : K₁ / X ≤ |K₁| := by
      calc K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
        _ ≤ |K₁| := div_le_self (abs_nonneg _) hX1
    linarith
  have hr := h X hXo ((le_max_left _ _).trans hX) (1 - c / X) ha0 ha1
  -- divide by `|Π|`
  have hr' : |‖n63_d_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - n53_Tdec (1 - c / X) X| ≤
      C₀ / X * n53_Tdec (1 - c / X) X := by
    rw [norm_div]
    have e : ‖n63_d_E0 (1 - c / X) X‖ / ‖n53_Pi (1 - c / X) X‖ - n53_Tdec (1 - c / X) X =
        (‖n63_d_E0 (1 - c / X) X‖ - ‖n53_Pi (1 - c / X) X‖ * n53_Tdec (1 - c / X) X) /
          ‖n53_Pi (1 - c / X) X‖ := by
      rw [eq_div_iff hPn.ne', sub_mul, div_mul_cancel₀ _ hPn.ne']; ring
    rw [e, abs_div, abs_of_pos hPn, div_le_iff₀ hPn]
    calc _ ≤ C₀ / X * (‖n53_Pi (1 - c / X) X‖ * n53_Tdec (1 - c / X) X) := hr
      _ = _ := by ring
  have hK1X : K₁ / X ≤ |K₁| / X := by gcongr; exact le_abs_self K₁
  have hCB : C₀ / X * n53_Tdec (1 - c / X) X ≤ C₀ * B / X := by
    rw [div_mul_eq_mul_div, mul_comm C₀ B, mul_comm C₀ (n53_Tdec _ _)]
    gcongr
  calc |‖n63_d_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - φ ^ (-1 - 2 * c)|
      ≤ |‖n63_d_E0 (1 - c / X) X / n53_Pi (1 - c / X) X‖ - n53_Tdec (1 - c / X) X| +
          |n53_Tdec (1 - c / X) X - φ ^ (-1 - 2 * c)| := abs_sub_le _ _ _
    _ ≤ C₀ * B / X + |K₁| / X := by linarith
    _ = (|K₁| + C₀ * B) / X := by ring

/-- The comparisons of Corollary 116 for fixed `c > 0`: with `m ∈ {1, 2}`, if `m·φ^{1−2c} > 1`
then `m|E₀| > |Π|` for all large odd `X`, and if `m·φ^{1−2c} < 1` then `m|E₀| < |Π|`. -/
theorem n63_d_cmp_of {C₀ : ℝ} {X₁ : ℕ} (hC₀ : 0 ≤ C₀) (h : n63_d_rho2 C₀ X₁) {c : ℝ}
    (hc : 0 < c) (m : ℝ) :
    (1 < m * φ ^ (1 - 2 * c) → ∀ᶠ X : ℕ in atTop, Odd X →
      ‖n53_Pi (c / X) X‖ < m * ‖n63_d_E0 (c / X) X‖) ∧
    (m * φ ^ (1 - 2 * c) < 1 → 0 ≤ m → ∀ᶠ X : ℕ in atTop, Odd X →
      m * ‖n63_d_E0 (c / X) X‖ < ‖n53_Pi (c / X) X‖) := by
  obtain ⟨K, X₀, hK⟩ := n63_d_layer_of hC₀ h (C := c) hc
  -- `K/X → 0`
  have hKX : Tendsto (fun X : ℕ ↦ |K| / (X : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hφp : 0 < φ ^ (1 - 2 * c) := Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have key : ∀ X : ℕ, Odd X → X₀ ≤ X → 0 < X → ‖n53_Pi (c / X) X‖ ≠ 0 →
      |‖n63_d_E0 (c / X) X‖ / ‖n53_Pi (c / X) X‖ - φ ^ (1 - 2 * c)| ≤ |K| / X := by
    intro X hXo hX _ _
    have := hK c hc le_rfl X hXo hX
    rw [norm_div] at this
    exact this.trans (by gcongr; exact le_abs_self K)
  have hPne : ∀ᶠ X : ℕ in atTop, ‖n53_Pi (c / X) X‖ ≠ 0 ∧ 0 < X ∧ X₀ ≤ X := by
    obtain ⟨N, hN⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop (max (max N 1) X₀)] with X hX
    have hXN : (N : ℝ) ≤ X := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hX)
    have hX1 : 1 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
    have hcX : c < X := hN.trans_le hXN
    refine ⟨norm_ne_zero_iff.2 (n53_Pi_ne (div_pos hc hX0) ((div_lt_one hX0).2 hcX) hX0),
      hX1, (le_max_right _ _).trans hX⟩
  constructor
  · intro hm
    have hm0 : 0 < m := by
      by_contra hneg
      have hneg : m ≤ 0 := not_lt.1 hneg
      nlinarith
    have hε : 0 < (m * φ ^ (1 - 2 * c) - 1) / m := div_pos (by linarith) hm0
    filter_upwards [hPne, hKX.eventually (gt_mem_nhds hε)] with X ⟨hP, hX0, hXX⟩ hsmall hXo
    have hb := key X hXo hXX hX0 hP
    have hPp : 0 < ‖n53_Pi (c / X) X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP)
    have hlow : φ ^ (1 - 2 * c) - |K| / X ≤ ‖n63_d_E0 (c / X) X‖ / ‖n53_Pi (c / X) X‖ := by
      linarith [(abs_le.1 hb).1]
    rw [le_div_iff₀ hPp] at hlow
    have : m * (φ ^ (1 - 2 * c) - |K| / X) > 1 := by
      rw [lt_div_iff₀ hm0] at hsmall
      nlinarith
    nlinarith
  · intro hm hm0
    have hε : 0 < (1 - m * φ ^ (1 - 2 * c)) / (m + 1) := div_pos (by linarith) (by linarith)
    filter_upwards [hPne, hKX.eventually (gt_mem_nhds hε)] with X ⟨hP, hX0, hXX⟩ hsmall hXo
    have hb := key X hXo hXX hX0 hP
    have hPp : 0 < ‖n53_Pi (c / X) X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP)
    have hup : ‖n63_d_E0 (c / X) X‖ / ‖n53_Pi (c / X) X‖ ≤ φ ^ (1 - 2 * c) + |K| / X := by
      linarith [(abs_le.1 hb).2]
    rw [div_le_iff₀ hPp] at hup
    have h1 : m * (|K| / X) < 1 - m * φ ^ (1 - 2 * c) := by
      rw [lt_div_iff₀ (by linarith)] at hsmall
      have hK0 : 0 ≤ |K| / X := by positivity
      nlinarith
    have h2 : m * ‖n63_d_E0 (c / X) X‖ ≤ m * ((φ ^ (1 - 2 * c) + |K| / X) *
        ‖n53_Pi (c / X) X‖) := by gcongr
    have h3 : (m * φ ^ (1 - 2 * c) + m * (|K| / X)) * ‖n53_Pi (c / X) X‖ <
        1 * ‖n53_Pi (c / X) X‖ := by gcongr; linarith
    nlinarith

end MockTheta.N63
