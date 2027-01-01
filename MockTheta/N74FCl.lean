module

public import MockTheta.N74FL1
public import MockTheta.N49F
import Mathlib.Tactic

/-!
# The phase `V` on the imaginary axis and a quadratic bound for `Cl₂` (Step 5 of v120 Thm 123)

* `n74_f_V_axis`: `V(iη) = π²/12 − i·Cl₂(π + η)` for `−π ≤ η ≤ π`;
* `n74_f_Cl2_quad`: `Cl₂(θ) − Cl₂(π/3) ≤ −(θ − π/3)²/320` on `[0, 5π/3]` (the text has the
  constant `0.0413`; a smaller constant is enough here).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N49

/-- `V(iη) = π²/12 − i·Cl₂(π + η)` for `|η| ≤ π`. -/
lemma n74_f_V_axis {η : ℝ} (h0 : -π ≤ η) (h1 : η ≤ π) :
    n74_f_V ((η : ℂ) * I) = (π : ℂ) ^ 2 / 12 - Cl2 (π + η) * I := by
  have hpi := Real.pi_pos
  have he : -cexp ((η : ℂ) * I) = cexp (((π + η : ℝ) : ℂ) * I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hn : ‖cexp (((π + η : ℝ) : ℂ) * I)‖ ≤ 1 := by rw [Complex.norm_exp_ofReal_mul_I]
  rw [n74_f_V, he, n49_Li2c_eq_Li2_disc hn, Li2_exp, Cc2_eq (by linarith) (by linarith)]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma n74_f_sin_gap {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ π / 12) {c : ℝ} (hc : 0 ≤ c)
    (hc1 : c ≤ π / 3) : (4 / π) * u ≤ 2 * (2 * Real.sin u * Real.cos c) := by
  have hpi := Real.pi_pos
  have hs := Real.mul_le_sin h0 (by linarith)
  have hcos : 1 / 2 ≤ Real.cos c := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hc (by linarith) hc1
  have hsu : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have : 2 / π * u * (1 / 2) ≤ Real.sin u * Real.cos c :=
    mul_le_mul hs hcos (by norm_num) hsu
  have e : (4 / π) * u = 4 * (2 / π * u * (1 / 2)) := by ring
  rw [e]; linarith

/-- On `[0, π/3]`: `Cl₂(θ) + (θ − π/3)²/20` is monotone. -/
lemma n74_f_Cl2_quad_left {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 3) :
    Cl2 θ - Cl2 (π / 3) ≤ -((θ - π / 3) ^ 2 / 20) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun y ↦ Cl2 y + (y - π / 3) ^ 2 / 20
  have hmono : MonotoneOn g (Icc 0 (π / 3)) := by
    have hd : ∀ y ∈ Ioo 0 (π / 3), HasDerivAt g
        (-Real.log (2 * Real.sin (y / 2)) + 2 * (y - π / 3) / 20) y := fun y hy ↦ by
      have h1 := hasDerivAt_Cl2 hy.1 (by linarith [hy.2])
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - π / 3) ^ 2 / 20) (2 * (y - π / 3) / 20) y :=
        (((hasDerivAt_id y).sub_const (π / 3)).pow 2 |>.div_const 20).congr_deriv
          (by simp)
      exact h1.add h2
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (continuous_Cl2.continuousOn.add (by fun_prop)) (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;>
      rw [interior_Icc] at hy
    · exact (hd y hy).differentiableAt.differentiableWithinAt
    · rw [(hd y hy).deriv]
      have hsin := two_sin_half_pos hy.1 (by linarith [hy.2])
      have hgap := n74_f_sin_gap (u := (π / 6 - y / 2) / 2) (c := (π / 6 + y / 2) / 2)
        (by linarith [hy.2]) (by linarith [hy.1]) (by linarith [hy.1]) (by linarith [hy.2])
      have hss := Real.sin_sub_sin (π / 6) (y / 2)
      rw [Real.sin_pi_div_six] at hss
      have hlog := Real.log_le_sub_one_of_pos hsin
      have e : (4 / π) * ((π / 6 - y / 2) / 2) = (π / 3 - y) / π := by field_simp; ring
      rw [e] at hgap
      have hy2 := hy.2
      have hd' : (π / 3 - y) / π ≥ (π / 3 - y) / 4 := by
        apply div_le_div_of_nonneg_left (by linarith [hy.2]) hpi (by linarith [Real.pi_lt_four])
      nlinarith
  have := hmono ⟨h0, h1⟩ ⟨by linarith, le_rfl⟩ h1
  simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at this
  linarith

/-- On `[π/3, 2π/3]`: `Cl₂(θ) + (θ − π/3)²/20` is antitone. -/
lemma n74_f_Cl2_quad_mid {θ : ℝ} (h0 : π / 3 ≤ θ) (h1 : θ ≤ 2 * π / 3) :
    Cl2 θ - Cl2 (π / 3) ≤ -((θ - π / 3) ^ 2 / 20) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun y ↦ Cl2 y + (y - π / 3) ^ 2 / 20
  have hanti : AntitoneOn g (Icc (π / 3) (2 * π / 3)) := by
    have hd : ∀ y ∈ Ioo (π / 3) (2 * π / 3), HasDerivAt g
        (-Real.log (2 * Real.sin (y / 2)) + 2 * (y - π / 3) / 20) y := fun y hy ↦ by
      have h1 := hasDerivAt_Cl2 (x := y) (by linarith [hy.1]) (by linarith [hy.2])
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - π / 3) ^ 2 / 20) (2 * (y - π / 3) / 20) y :=
        (((hasDerivAt_id y).sub_const (π / 3)).pow 2 |>.div_const 20).congr_deriv
          (by simp)
      exact h1.add h2
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_Cl2.continuousOn.add (by fun_prop)) (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;>
      rw [interior_Icc] at hy
    · exact (hd y hy).differentiableAt.differentiableWithinAt
    · rw [(hd y hy).deriv]
      have hgap := n74_f_sin_gap (u := (y / 2 - π / 6) / 2) (c := (y / 2 + π / 6) / 2)
        (by linarith [hy.1]) (by linarith [hy.2]) (by linarith [hy.1]) (by linarith [hy.2])
      have hss := Real.sin_sub_sin (y / 2) (π / 6)
      rw [Real.sin_pi_div_six] at hss
      have e : (4 / π) * ((y / 2 - π / 6) / 2) = (y - π / 3) / π := by field_simp; ring
      rw [e] at hgap
      set z := (y - π / 3) / π with hz
      have hz0 : 0 ≤ z := div_nonneg (by linarith [hy.1]) hpi.le
      have hz1 : z ≤ 1 / 3 := by
        rw [hz, div_le_iff₀ hpi]; linarith [hy.2]
      have h2s : 1 + z ≤ 2 * Real.sin (y / 2) := by linarith
      have hlog1 : Real.log (1 + z) ≤ Real.log (2 * Real.sin (y / 2)) :=
        Real.log_le_log (by linarith) h2s
      have hlog2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + z by linarith)
      have hinv : 1 - (1 + z)⁻¹ ≥ 3 / 4 * z := by
        rw [ge_iff_le, ← sub_nonneg]
        have : 1 - (1 + z)⁻¹ - 3 / 4 * z = z * (1 - 3 * z) / (4 * (1 + z)) := by
          field_simp; ring
        rw [this]; apply div_nonneg (mul_nonneg hz0 (by linarith)) (by linarith)
      have hzz : 2 * (y - π / 3) / 20 ≤ 3 / 4 * z := by
        rw [hz]
        have hy1 := hy.1
        have : (y - π / 3) / π ≥ (y - π / 3) / 4 :=
          div_le_div_of_nonneg_left (by linarith [hy.1]) hpi (by linarith [Real.pi_lt_four])
        linarith
      linarith
  have := hanti ⟨le_rfl, by linarith⟩ ⟨h0, h1⟩ h0
  simp only [g, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at this
  linarith

lemma n74_f_half_le_sin {z : ℝ} (h0 : π / 6 ≤ z) (h1 : z ≤ 5 * π / 6) : 1 / 2 ≤ Real.sin z := by
  have hpi := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  rcases le_total z (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h0
  · rw [← Real.sin_pi_sub z]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

lemma n74_f_Cl2_antitone_right : AntitoneOn Cl2 (Icc (2 * π / 3) (5 * π / 3)) := by
  have hpi := Real.pi_pos
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_Cl2.continuousOn
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;> rw [interior_Icc] at hy
  · exact (hasDerivAt_Cl2 (by linarith [hy.1]) (by linarith [hy.2])).differentiableAt
      |>.differentiableWithinAt
  · rw [(hasDerivAt_Cl2 (by linarith [hy.1]) (by linarith [hy.2])).deriv, neg_nonpos]
    apply Real.log_nonneg
    have := n74_f_half_le_sin (z := y / 2) (by linarith [hy.1]) (by linarith [hy.2])
    linarith

/-- **`Cl₂(θ) − Cl₂(π/3) ≤ −(θ − π/3)²/320` on `[0, 5π/3]`.** -/
theorem n74_f_Cl2_quad {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 * π / 3) :
    Cl2 θ - Cl2 (π / 3) ≤ -((θ - π / 3) ^ 2 / 320) := by
  have hpi := Real.pi_pos
  rcases le_total θ (π / 3) with h | h
  · have := n74_f_Cl2_quad_left h0 h; nlinarith [sq_nonneg (θ - π / 3)]
  rcases le_total θ (2 * π / 3) with h' | h'
  · have := n74_f_Cl2_quad_mid h h'; nlinarith [sq_nonneg (θ - π / 3)]
  have hm := n74_f_Cl2_quad_mid (θ := 2 * π / 3) (by linarith) le_rfl
  have ha : Cl2 θ ≤ Cl2 (2 * π / 3) :=
    n74_f_Cl2_antitone_right ⟨le_rfl, by linarith⟩ ⟨h', h1⟩ h'
  have hsq : (θ - π / 3) ^ 2 ≤ 16 * (2 * π / 3 - π / 3) ^ 2 := by nlinarith
  nlinarith

end MockTheta.N74
