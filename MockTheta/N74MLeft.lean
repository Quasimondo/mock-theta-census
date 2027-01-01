module

public import MockTheta.N74FT1L
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the left half-lines of the contours, uniformly in `c`

Notation of `MockTheta.N74FL1` and `MockTheta.N74FT1L`: `x = |x|(a + ib)`, `0.89 ≤ a`, `0 ≤ b`,
`φ(r) = Re((V(w* + r) − V(w*))·(b + ia))` (`n74_f_phiL`), `w* = 2πi/3`.

* `n74_m_phiL_left`: on `r ≤ 0`, `φ(r) ≤ 0.04 + 0.2·r + 0.3·min(r + 1, 0)`; so the factor
  `|e^{cw}| = e^{|c||r|} ≤ e^{0.2|r|/|t|}` for `−0.2/|t| ≤ c ≤ 0` raises the height of the left
  half-line by at most `0.04/|t|` (v121: `0.0371·cos ε`);
* `n74_m_L1_T1c`: (L1) on the contour `L″` of Theorem 123 including the factor
  `e^{0.2·|Re v|}` on its left half-line (which lies `2·Cl₂·a` below the saddle);
* `n74_m_expabs`, `n74_m_expmin`: `∫ e^{−k|s|} = 2/k` and
  `∫ e^{−k·min(s², |s|)} ≤ √(π/k) + 2/k`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N47 MockTheta.N49

/-- **The left half-line**: `φ(r) ≤ 0.04 + 0.2·r + 0.3·min(r + 1, 0)` for `r ≤ 0`. -/
theorem n74_m_phiL_left {a b r : ℝ} (ha : 0.89 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    n74_f_phiL a b r ≤ 0.04 + 0.2 * r + 0.3 * min (r + 1) 0 := by
  have hd := n74_f_hasDerivAt_phiL a b
  have hleft : ∀ q, -1 ≤ q → q ≤ 0 → n74_f_phiL a b q ≤ -(q ^ 2 / 4) := fun q hq1 hq0 ↦ by
    have := n74_f_sub_le_of_deriv (p := q) (q := 0) hq0 (φ := fun s ↦ -(s ^ 2 / 4))
      (φ' := fun s ↦ -(s / 2))
      (fun s _ ↦ by convert ((hasDerivAt_pow 2 s).div_const 4).neg using 1; push_cast; ring)
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n74_f_dphiL_left ha hb hs.2.le (r := s)
        rw [min_eq_left (by linarith [hs.1])] at this
        linarith)
    rw [n74_f_phiL_zero] at this
    linarith
  rcases le_or_gt (-1) r with h1 | h1
  · have := hleft r h1 hr
    rw [min_eq_right (by linarith)]
    nlinarith [sq_nonneg (r / 2 + 0.2)]
  · have h2 := hleft (-1) le_rfl (by norm_num)
    have := n74_f_sub_le_of_deriv (p := r) (q := -1) h1.le (φ := fun s ↦ s / 2)
      (φ' := fun _ ↦ 1 / 2)
      (fun s _ ↦ (hasDerivAt_id' s).div_const 2)
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n74_f_dphiL_left ha hb (by linarith [hs.2]) (r := s)
        rw [min_eq_right (by linarith [hs.2])] at this
        linarith)
    rw [min_eq_left (by linarith)]
    norm_num at h2
    linarith

/-- (L1) on `L″` with the factor `e^{0.2·|Re v|}` on the left half-line. -/
theorem n74_m_L1_T1c {x : ℂ} (hx0 : x ≠ 0) (ha : 0.89 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ x.re / ‖x‖ / 2)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc1 x s - n74_f_V (-n74_f_ws)) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re +
      0.2 * max (-(s + 4 * π / 3)) 0 ≤ -(1 / 400 * min (s ^ 2) |s|) := by
  by_cases h1 : s ≤ -(4 * π / 3)
  · have hpi := Real.pi_pos
    have hpi3 := Real.pi_lt_d2
    have hpi3' := Real.pi_gt_three
    have hCl := n74_d_Cl2_ge
    rw [n74_f_t_ratio hx0]
    set a := x.re / ‖x‖
    set b := x.im / ‖x‖
    simp only [n74_f_Vc1, h1, ↓reduceIte, min_eq_left h1]
    set r := s + 4 * π / 3 with hr
    have hr0 : r ≤ 0 := by linarith
    have hL := n74_m_phiL_left ha hb hr0
    simp only [n74_f_phiL] at hL
    have e : n74_f_V (n74_f_ws + (r : ℂ)) - n74_f_V (-n74_f_ws) =
        (n74_f_V (n74_f_ws + r) - n74_f_V n74_f_ws) + 2 * Cl2 (π / 3) * I := by
      rw [n74_f_V_ws, n74_f_V_vm]; ring
    rw [e, add_mul, add_re]
    have h2 : ((2 * Cl2 (π / 3) * I) * ((b : ℂ) + (a : ℂ) * I)).re = -(2 * Cl2 (π / 3) * a) := by
      simp
    rw [h2, max_eq_left (by linarith)]
    have hs : |s| = -s := abs_of_neg (by linarith)
    have hm : min (s ^ 2) |s| ≤ -s := by rw [hs]; exact min_le_right _ _
    have hprod : 1.78 ≤ 2 * Cl2 (π / 3) * a := by nlinarith
    have hmin : min (r + 1) 0 ≤ r + 1 := min_le_left _ _
    have hmin0 : min (r + 1) 0 ≤ 0 := min_le_right _ _
    rcases le_or_gt (-1) r with h3 | h3
    · nlinarith
    · nlinarith
  · rw [max_eq_right (by linarith)]
    have := n74_f_L1_T1 hx0 ha hb hba hab s
    linarith

/-- `∫ e^{−k|s|} ds = 2/k`. -/
theorem n74_m_expabs {k : ℝ} (hk : 0 < k) :
    Integrable (fun s : ℝ ↦ Real.exp (-(k * |s|))) ∧
      ∫ s : ℝ, Real.exp (-(k * |s|)) = 2 / k := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(k * |s|))) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hk 0).congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    simp only [mem_Iic] at hs
    rw [abs_of_nonpos hs]; ring_nf
  have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(k * |s|))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hk) 0).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioi
    simp only [mem_Ioi] at hs
    rw [abs_of_pos hs]; ring_nf
  have hI : Integrable (fun s : ℝ ↦ Real.exp (-(k * |s|))) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact h1.union h2
  refine ⟨hI, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hI.integrableOn hI.integrableOn (b := 0)]
  have e1 : ∫ s in Iic (0 : ℝ), Real.exp (-(k * |s|)) = ∫ s in Iic (0 : ℝ), Real.exp (k * s) := by
    refine setIntegral_congr_fun measurableSet_Iic (fun s hs ↦ ?_)
    simp only [mem_Iic] at hs
    rw [abs_of_nonpos hs]; ring_nf
  have e2 : ∫ s in Ioi (0 : ℝ), Real.exp (-(k * |s|)) =
      ∫ s in Ioi (0 : ℝ), Real.exp (-k * s) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ ?_)
    simp only [mem_Ioi] at hs
    rw [abs_of_pos hs]; ring_nf
  rw [e1, e2, integral_exp_mul_Iic hk, integral_exp_mul_Ioi (neg_lt_zero.2 hk)]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

/-- `e^{−k·min(s², |s|)}` is integrable with integral at most `√(π/k) + 2/k`. -/
theorem n74_m_expmin {k : ℝ} (hk : 0 < k) :
    Integrable (fun s : ℝ ↦ Real.exp (-(k * min (s ^ 2) |s|))) ∧
      ∫ s : ℝ, Real.exp (-(k * min (s ^ 2) |s|)) ≤ √(π / k) + 2 / k := by
  obtain ⟨hA, hA'⟩ := n74_m_expabs hk
  have hG := integrable_exp_neg_mul_sq hk
  have hpt : ∀ s : ℝ, Real.exp (-(k * min (s ^ 2) |s|)) ≤
      Real.exp (-k * s ^ 2) + Real.exp (-(k * |s|)) := by
    intro s
    have h1 := Real.exp_pos (-k * s ^ 2)
    have h2 := Real.exp_pos (-(k * |s|))
    rcases min_choice (s ^ 2) |s| with h | h <;> rw [h]
    · rw [show -(k * s ^ 2) = -k * s ^ 2 by ring]; linarith
    · linarith
  have hm : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-(k * min (s ^ 2) |s|))) volume :=
    (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  have hI : Integrable (fun s : ℝ ↦ Real.exp (-(k * min (s ^ 2) |s|))) :=
    (hG.add hA).mono' hm (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt s)
  refine ⟨hI, ?_⟩
  calc ∫ s : ℝ, Real.exp (-(k * min (s ^ 2) |s|))
      ≤ ∫ s : ℝ, (Real.exp (-k * s ^ 2) + Real.exp (-(k * |s|))) :=
        integral_mono hI (hG.add hA) hpt
    _ = √(π / k) + 2 / k := by rw [integral_add hG hA, integral_gaussian, hA']

end MockTheta.N74
