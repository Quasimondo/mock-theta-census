module

public import MockTheta.N54SThm
import Mathlib.Tactic

/-!
# The decaying state integral with the factor `e^{κw}` at complex `x`: the contour shift

For `Im x > 0` in the sector `|x| ≤ ¼`, `|x| ≤ 2 Re x`, with `b = √x`, `0 ≤ κ ≤ 1`, `a ≥ 0`:

* `n62_d_F_kappa`: `F(x, (κx + a)/b, w) = e^{κw}·F(x, a/b, w)` for the integrand
  `F = N54.n54_s_F` of the state integral, that is, `u = κb + a/b` adds the factor `e^{κw}`;
* `n62_d_shift`: for `max(−π, −2πa) ≤ η ≤ 0` (`η > −π`) and every admissible
  `0 < δ < π/2 − |arg b|`, `I(κb + a/b) = (1/(2πb))·∫_ℝ F(s + iη) ds`, absolutely convergent.

This is `N54.n54_s_shift` with the extra factor; the proof is the same (independence of `δ`,
the line `δ = arg b` is the real `w`-axis, the strip move `integral_line_eq_strip`), with the
Gaussian bound `n54_s_bound` multiplied by `|e^{κw}| ≤ e^{|Re w|}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N51 MockTheta.N54 QSeries.Analytic

/-- `u = (κx + a)/b = κb + a/b` adds the factor `e^{κw}` to the integrand. -/
lemma n62_d_F_kappa {x : ℂ} (hx : 0 < x.re) (a κ : ℂ) (w : ℂ) :
    n54_s_F x ((κ * x + a) / z9_b x) w = cexp (κ * w) * n54_s_F x (a / z9_b x) w := by
  unfold n54_s_F
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  generalize z9_b x = b at hb hb2 ⊢
  subst hb2
  field_simp
  ring

lemma n62_d_norm_exp_kappa {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (w : ℂ) :
    ‖cexp ((κ : ℂ) * w)‖ ≤ Real.exp |w.re| := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : ((κ : ℂ) * w).re = κ * w.re := by simp
  rw [this]
  calc κ * w.re ≤ κ * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hκ0
    _ ≤ |w.re| := by nlinarith [abs_nonneg w.re]

/-- **The contour shift** for `Im x > 0` with the factor `e^{κw}`:
`I(κb + a/b) = (1/(2πb))·∫ F(s + iη) ds`. -/
theorem n62_d_shift {x : ℂ} (hxi : 0 < x.im) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {a κ : ℝ} (ha : 0 ≤ a) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {η : ℝ} (hη0 : η ≤ 0)
    (hη1 : -(2 * π * a) ≤ η) (hηπ : -π < η)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    Integrable (fun s : ℝ ↦ n54_s_F x ((κ * x + a) / z9_b x) (s + η * I)) ∧
    n29_FI δ x ((κ * x + a) / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x ((κ * x + a) / z9_b x) (s + η * I) := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbe' : z9_b x * cexp (-(arg (z9_b x) * I)) = ‖z9_b x‖ := by
    have h := norm_mul_exp_arg_mul_I (z9_b x)
    have : z9_b x * cexp (-(arg (z9_b x) * I)) =
        ‖z9_b x‖ * (cexp (arg (z9_b x) * I) * cexp (-(arg (z9_b x) * I))) := by
      rw [← mul_assoc, h]
    rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set u : ℂ := ((κ : ℂ) * x + a) / z9_b x with hu
  set b := z9_b x with hbdef
  have hb0 : b ≠ 0 := z9_b_ne_zero hxi
  set β := arg b with hβdef
  have hβx : β = arg x / 2 := n54_s_arg_b hx0
  have hβ0 : 0 < β := (z9_arg_b hxi).1
  have hargx : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hxr)
  have hβ' : β < π / 2 - |β| := by
    rw [abs_of_pos hβ0, hβx]; rw [abs_lt] at hargx; linarith
  set e : ℂ := cexp (-(β * I)) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set ρ := ‖b‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb0
  have hbe : b * e = ρ := hbe'
  have h1 : n29_FI δ x u = n29_FI β x u := (n33_indep hslit hδ hδ' hβ0 hβ' u).1
  have h2 : n29_FI β x u = ∫ r : ℝ, n21_g x u (r * e) * e := by
    simp only [n29_FI, if_pos hxi, n21_I, e]
  set F := n54_s_F x u with hF
  have hpt : ∀ r : ℝ, (((2 * π * ρ * r : ℝ)) : ℂ) / (2 * π * b) = r * e := by
    intro r
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    rw [div_eq_iff (by simp [hpi0, hb0])]; push_cast; rw [← hbe]; ring
  have h3 : ∫ r : ℝ, n21_g x u (r * e) * e = ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e := by
    refine integral_congr_ae ?_
    filter_upwards [n29_ae_N_ne_zero hxi he0] with r hr
    simp only [hF, n54_s_F, hpt, n21_g, n34_e_iPhi_upper hxi hr, div_eq_mul_inv, ← hbdef]
  have h4 : ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e =
      e * (2 * π * ρ : ℝ)⁻¹ * ∫ s : ℝ, F s := by
    rw [integral_mul_const, Measure.integral_comp_mul_left (fun s : ℝ ↦ F s),
      abs_of_pos (by positivity), Complex.real_smul]
    push_cast; ring
  set C : ℝ := Real.exp (63 * π) * Real.exp (3 * π ^ 2 * ‖x‖ / (2 * π * ‖x‖ ^ 2))
  set κ' : ℝ := x.im / (4 * π * ‖x‖ ^ 2)
  set L : ℝ := a * x.re / ‖x‖ ^ 2 + 1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hκ' : 0 < κ' := by positivity
  obtain ⟨-, hi1, hstrip⟩ := integral_line_eq_strip (f := F) (g := 0) (e := 1) (w := -I)
    (T := -η) (C := C) (κ := κ') (L := L) (R₀ := 0) (by linarith) hκ'
    (fun r t ht ↦ by
      refine n54_s_F_diff hxr u ?_
      simp only [zero_add, add_im, mul_im, ofReal_re, ofReal_im, one_re, one_im, neg_re, neg_im,
        I_re, I_im]
      rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2])
    (fun r _ t ht ↦ by
      set w : ℂ := 0 + r * 1 + t * -I with hw
      have hwre : w.re = r := by simp [hw]
      have hwim : w.im = -t := by simp [hw]
      have hw1 : |w.im| < π := by rw [hwim, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      rw [hF, hu, n62_d_F_kappa hxr, n54_s_F_strip hxr hcx a hw1, norm_mul]
      have hB := n54_s_bound hx0 hx hcone hxi.le ha (w := w) (by rw [hwim]; linarith [ht.1])
        (by rw [hwim]; linarith [ht.2]) (by rw [hwim]; linarith [ht.2])
      have hK := n62_d_norm_exp_kappa hκ0 hκ1 w
      refine (mul_le_mul hK hB (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [hwre]
      have hX : |r| + (-(x.im * r ^ 2 / 2) + 2 * π * a * x.re * |r| + 3 * π ^ 2 * ‖x‖) /
          (2 * π * ‖x‖ ^ 2) = 3 * π ^ 2 * ‖x‖ / (2 * π * ‖x‖ ^ 2) + (-(κ' * r ^ 2) + L * |r|) := by
        simp only [κ', L]; field_simp; ring
      rw [← mul_assoc, mul_comm (Real.exp |r|), mul_assoc, ← Real.exp_add, hX, Real.exp_add]
      simp only [C]; ring)
  refine ⟨hi1.congr (Eventually.of_forall fun s ↦ ?_), ?_⟩
  · simp only [mul_one]; congr 1; push_cast; ring
  rw [h1, h2, h3, h4]
  have e1 : ∫ s : ℝ, F s = ∫ r : ℝ, F (0 + r * 1) * 1 := by simp
  have e2 : ∫ r : ℝ, F (0 + ((-η : ℝ) : ℂ) * -I + r * 1) * 1 = ∫ s : ℝ, F (s + η * I) := by
    congr 1; funext s; rw [mul_one]; congr 1; push_cast; ring
  rw [e1, hstrip, e2]
  congr 1
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  push_cast; rw [← hbe]; field_simp

end MockTheta.N62
