module

public import MockTheta.N74MLeft
public import MockTheta.N77L9T1
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii) for `0 < arg x ≤ arctan(4/5)`: the left half-lines, `−0.3/|t| ≤ c ≤ 0`

Notation of `MockTheta.N74FL1`: `x = |x|(a + ib)`, `0.78 ≤ a`, `0 ≤ b`,
`φ(r) = Re((V(w* + r) − V(w*))·(b + ia))` (`n74_f_phiL`).

* `n77_l9_phiL_lin`: on `r ≤ 0`, `φ(r) ≤ 9/40 + (9/20)·r` (from `φ′ ≥ (9/20)·min(|r|, 1)`,
  `n77_l9_dphiL_left`); so the factor `e^{|c||r|} ≤ e^{0.3|r|/|t|}` raises the height of the
  left half-line by at most `(9/40)/|t|` and leaves the decay `e^{−0.15|r|/|t|}`;
* `n77_l9_L1_T1c`: (L1) on the contour `L″` of Theorem 123 including the factor
  `e^{0.3·|Re v|}` on its left half-line, constant `1/420`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N74

/-- **The left half-line**: `φ(r) ≤ 9/40 + (9/20)·r` for `r ≤ 0`, `a ≥ 0.78`. -/
theorem n77_l9_phiL_lin {a b r : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    n74_f_phiL a b r ≤ 9 / 40 + 9 / 20 * r := by
  have hd := n74_f_hasDerivAt_phiL a b
  have hleft : ∀ q, -1 ≤ q → q ≤ 0 → n74_f_phiL a b q ≤ -(9 / 40 * q ^ 2) := fun q hq1 hq0 ↦ by
    have h := n77_l9_phiL_left ha hb hq0
    have : min (q ^ 2) |q| = q ^ 2 := by
      rw [abs_of_nonpos hq0]; exact min_eq_left (by nlinarith)
    rw [this] at h; exact h
  rcases le_or_gt (-1) r with h1 | h1
  · have := hleft r h1 hr
    nlinarith [sq_nonneg (r + 1)]
  · have h2 := hleft (-1) le_rfl (by norm_num)
    have := n74_f_sub_le_of_deriv (p := r) (q := -1) h1.le (φ := fun s ↦ 9 / 20 * s)
      (φ' := fun _ ↦ 9 / 20)
      (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul (9 / 20 : ℝ))
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n77_l9_dphiL_left ha hb (by linarith [hs.2]) (r := s)
        rw [min_eq_right (by linarith [hs.2])] at this
        linarith)
    norm_num at h2
    linarith

/-- (L1) on `L″` with the factor `e^{0.3·|Re v|}` on the left half-line, `tan(arg x) ≤ 4/5`. -/
theorem n77_l9_L1_T1c {x : ℂ} (hx0 : x ≠ 0) (ha : 0.78 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ 4 * (x.re / ‖x‖) / 5)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc1 x s - n74_f_V (-n74_f_ws)) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re +
      0.3 * max (-(s + 4 * π / 3)) 0 ≤ -(1 / 420 * min (s ^ 2) |s|) := by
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
    have hL := n77_l9_phiL_lin ha hb hr0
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
    have hprod : 1.56 ≤ 2 * Cl2 (π / 3) * a := by nlinarith
    nlinarith
  · rw [max_eq_right (by linarith)]
    have := n77_l9_L1_T1 hx0 ha hb hba hab s
    linarith

end MockTheta.N77
