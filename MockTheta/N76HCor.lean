module

public import MockTheta.N76HZ1
public import MockTheta.N76DC133
import Mathlib.Tactic

/-!
# v267 Corollary 134, v268 Corollary 135, v269 Corollary 136, v270 Corollary 137 (ii)

Notation of v265 Corollary 132: `F = n21_F q z` with `z = e^{2πia}`,
`G = −i·P·e^{−πia}·I((a−1)/b)`, `K = i·P·e^{−πia}·I(a/b)` (both with the line of angle
`δ = π/18`), `p·T = n21_p x·e^{πi(2a−1)/x}`. The growing term is written
`T_g = n76_h_Tg a W₀ x = −i·P·e^{−πia}·n67_u_M a W₀ x`, the form of `G` with `I((a−1)/b)` replaced
by its main term (the closed form `T_grow` of v267 is not derived). `K` is kept as in Corollary
132; the text's `K = T_ker·(1 + O(t))` is v26 Theorem 7′ (`n76_cor132_K`, for fixed `a`).

The generic steps: `n76_h_cor_two` (part (2) of Corollary 132 with a theorem of the form of
`n76_h_thm299` inserted), `n76_h_cor_one` (the same with part (1)).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67

/-- `T_g = −i·P·e^{−πia}·n67_u_M a W x`, the growing term with `I((a−1)/b)` replaced by its main
term. -/
def n76_h_Tg (a : ℝ) (W x : ℂ) : ℂ := -(I * n33_P x * cexp (-(π * I * a)) * n67_u_M a W x)

/-- Absorbing a relative error and a small factor into one: `G(1 + δ₁) = T(1 + η)`. -/
lemma n76_h_absorb {G T δ₁ : ℂ} {u v : ℝ} (hu : 0 ≤ u) (hG : ‖G - T‖ ≤ u * ‖T‖)
    (hv : ‖δ₁‖ ≤ v) (hv2 : v ≤ 2) : ∃ η : ℂ, G * (1 + δ₁) = T * (1 + η) ∧ ‖η‖ ≤ 3 * u + v := by
  have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
  by_cases hT : T = 0
  · have : G = 0 := by
      rw [hT, sub_zero, norm_zero, mul_zero] at hG; exact norm_le_zero_iff.1 hG
    exact ⟨0, by simp [this, hT], by simp; positivity⟩
  · set ξ := (G - T) / T
    have hξ : ‖ξ‖ ≤ u := by
      simp only [ξ]; rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hT)]; exact hG
    refine ⟨ξ + δ₁ + ξ * δ₁, ?_, ?_⟩
    · simp only [ξ]; field_simp; ring
    · calc ‖ξ + δ₁ + ξ * δ₁‖ ≤ ‖ξ‖ + ‖δ₁‖ + ‖ξ‖ * ‖δ₁‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul]; gcongr; exact norm_add_le _ _
        _ ≤ u + v + u * 2 := by gcongr; exact hv.trans hv2
        _ ≤ 3 * u + v := by linarith

/-- `e^{−π sin(arg x)/|x|} ≤ |x|/(π·sin(min(ε₀, 1)))` for `ε₀ ≤ arg x ≤ 60°`. -/
lemma n76_h_exp_lin {ε₀ : ℝ} (hε₀ : 0 < ε₀) {x : ℂ} (hx0 : x ≠ 0) (h0 : ε₀ ≤ arg x)
    (h1 : arg x ≤ π / 3) {κ : ℝ} (hκ : 1 ≤ κ) :
    Real.exp (-(κ * π * Real.sin (arg x) / ‖x‖)) ≤ ‖x‖ / (π * Real.sin (min ε₀ 1)) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hs1 : 0 < Real.sin (min ε₀ 1) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos)
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
  have hs : Real.sin (min ε₀ 1) ≤ Real.sin (arg x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [lt_min hε₀ one_pos]) (by linarith)
      ((min_le_left _ _).trans h0)
  set y := κ * π * Real.sin (arg x) / ‖x‖
  have hy : π * Real.sin (min ε₀ 1) / ‖x‖ ≤ y := by
    simp only [y]
    apply div_le_div_of_nonneg_right _ hn.le
    have h1 := mul_le_mul_of_nonneg_left hs hpi.le
    have : 0 ≤ π * Real.sin (arg x) := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := arg x) (by linarith) (by linarith)
      positivity
    nlinarith
  have hy0 : 0 < π * Real.sin (min ε₀ 1) / ‖x‖ := by positivity
  have he : Real.exp (-y) ≤ 1 / y := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  refine he.trans ?_
  calc 1 / y ≤ 1 / (π * Real.sin (min ε₀ 1) / ‖x‖) := one_div_le_one_div_of_le hy0 hy
    _ = _ := by field_simp

/-- **Part (2) of Corollary 132 with the growing term inserted**, on a compact set `S` of pairs
`(a, arg x)`, given a theorem `I((a−1)/b) = n67_u_M a W₀ x·(1 + O(|x|))` on `S`. -/
theorem n76_h_cor_two {ε₀ C₀ x₀ : ℝ} (hε₀ : 0 < ε₀) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hSa : ∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      p.2 < Real.arctan (p.1 / n45_gamma)) (hx₀ : 0 < x₀)
    (hT : ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₂, x₂, hC₂, hx₂, h2⟩ := n76_cor132_two hε₀ hS hSa
  set s₁ := Real.sin (min ε₀ 1)
  have hs1 : 0 < s₁ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos)
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
  refine ⟨max (3 * |C₀| + 2 / (π * s₁)) C₂, min x₀ x₂, lt_min hx₀ hx₂,
    fun a x haS hx0 hxx ↦ ?_⟩
  obtain ⟨-, -, hε0, hε1, -⟩ := hSa _ haS
  obtain ⟨δ₁, δ₂, R, heq, hδ₁, hδ₂, -, hR⟩ := h2 a x haS hx0 (hxx.trans (min_le_right _ _))
  have hT' := hT a x haS hx0 (hxx.trans (min_le_left _ _))
  set c := I * n33_P x * cexp (-(π * I * a))
  have hG : ‖-(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - n76_h_Tg a (n46_W a) x‖ ≤
      (|C₀| * ‖x‖) * ‖n76_h_Tg a (n46_W a) x‖ := by
    simp only [n76_h_Tg]
    rw [show -(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - -(c * n67_u_M a (n46_W a) x) =
      -(c * (n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x)) by ring,
      norm_neg, norm_neg, norm_mul c, norm_mul c]
    have := le_abs_self C₀
    calc ‖c‖ * ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        ‖c‖ * (C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) := by gcongr
      _ ≤ ‖c‖ * (|C₀| * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) := by gcongr
      _ = _ := by ring
  have hv2 : 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 2 := by
    have : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ Real.sin (arg x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have := norm_nonneg x
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith
    linarith
  obtain ⟨η, hη, hηb⟩ := n76_h_absorb (by positivity) hG hδ₁ hv2
  have hlin := n76_h_exp_lin hε₀ hx0 hε0 hε1 (κ := 1) le_rfl
  rw [one_mul] at hlin
  refine ⟨η, δ₂, R, ?_, ?_, hδ₂, hR.trans ?_⟩
  · rw [heq, hη]
  · calc ‖η‖ ≤ 3 * (|C₀| * ‖x‖) + 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) := hηb
      _ ≤ 3 * (|C₀| * ‖x‖) + 2 * (‖x‖ / (π * s₁)) := by gcongr
      _ = (3 * |C₀| + 2 / (π * s₁)) * ‖x‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- **Part (1) of Corollary 132 with the growing term inserted**, on a compact set `S`. -/
theorem n76_h_cor_one {ε₀ C₀ x₀ : ℝ} (hε₀ : 0 < ε₀) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hSa : ∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ ε₀ ≤ p.2 ∧ p.2 ≤ π / 3 ∧
      Real.arctan (p.1 / n45_gamma) < min (p.2 + π / 4) (17 * π / 36)) (hx₀ : 0 < x₀)
    (hT : ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₀ →
      ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₂, x₂, hC₂, hx₂, h2⟩ := n76_cor132_one hε₀ hS hSa
  set s₁ := Real.sin (min ε₀ 1)
  have hs1 : 0 < s₁ :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hε₀ one_pos)
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
  refine ⟨max (3 * |C₀| + 2 / (π * s₁)) C₂, min x₀ x₂, lt_min hx₀ hx₂,
    fun a x haS hx0 hxx ↦ ?_⟩
  obtain ⟨-, -, hε0, hε1, -⟩ := hSa _ haS
  obtain ⟨δ₁, δ₃, R, heq, hδ₁, hδ₃, hR⟩ := h2 a x haS hx0 (hxx.trans (min_le_right _ _))
  have hT' := hT a x haS hx0 (hxx.trans (min_le_left _ _))
  set c := I * n33_P x * cexp (-(π * I * a))
  have hG : ‖-(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - n76_h_Tg a (n46_W a) x‖ ≤
      (|C₀| * ‖x‖) * ‖n76_h_Tg a (n46_W a) x‖ := by
    simp only [n76_h_Tg]
    rw [show -(c * n29_FI (π / 18) x ((a - 1) / z9_b x)) - -(c * n67_u_M a (n46_W a) x) =
      -(c * (n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x)) by ring,
      norm_neg, norm_neg, norm_mul c, norm_mul c]
    have := le_abs_self C₀
    calc ‖c‖ * ‖n29_FI (π / 18) x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        ‖c‖ * (C₀ * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) := by gcongr
      _ ≤ ‖c‖ * (|C₀| * ‖x‖ * ‖n67_u_M a (n46_W a) x‖) := by gcongr
      _ = _ := by ring
  have hv2 : 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 2 := by
    have : Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ Real.sin (arg x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have := norm_nonneg x
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith
    linarith
  obtain ⟨η, hη, hηb⟩ := n76_h_absorb (by positivity) hG hδ₁ hv2
  have hlin := n76_h_exp_lin hε₀ hx0 hε0 hε1 (κ := 1) le_rfl
  rw [one_mul] at hlin
  refine ⟨η, δ₃, R, ?_, ?_, hδ₃, hR.trans ?_⟩
  · rw [heq, hη]
  · calc ‖η‖ ≤ 3 * (|C₀| * ‖x‖) + 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) := hηb
      _ ≤ 3 * (|C₀| * ‖x‖) + 2 * (‖x‖ / (π * s₁)) := by gcongr
      _ = (3 * |C₀| + 2 / (π * s₁)) * ‖x‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end MockTheta.N76
