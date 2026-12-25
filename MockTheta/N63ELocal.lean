module

public import MockTheta.N63ELine
public import MockTheta.N53VLi2
import Mathlib.Tactic

/-!
# The integrand near `w = 0`: Taylor expansion of `G₀` and Lemma B (ii)

Real `0 < x ≤ ¼`, `t = −2πix`, `G(w) = −w²/2 + Li₂(−e^w)` (`n63_e_G`, principal `Li₂ = Li2c`),
`f_m = N53.n53_p345_f x m`.

* `n63_e_log_sub`: `|log(1 + e^z) − log 2| ≤ 2|z|` for `|z| ≤ ½`;
* `n63_e_taylor`: `|G(w) + π²/12 + log 2·w| ≤ 3|w|²` for `|w| ≤ ½` (`G(0) = Li₂(−1) = −π²/12`,
  `G′(w) = −w − log(1 + e^w)`, `G′(0) = −log 2`);
* `n63_e_local`: v19 Lemma B (ii) for `f_m`: there is `C` with
  `|2πb·f_m(w) − e^{mw/x}·e^{G(w)/t}| ≤ C·x·|e^{mw/x}·e^{G(w)/t}|` for `|w| ≤ ½`, uniformly in
  `x` and `m`.
-/

@[expose] public section

open Complex Set Metric QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N53

/-- `G(w) = −w²/2 + Li₂(−e^w)`. -/
def n63_e_G (w : ℂ) : ℂ := -(w ^ 2 / 2) + Li2c (-cexp w)

lemma n63_e_re_one_add_exp {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 ≤ (1 + cexp z).re := by
  have hpi := Real.pi_gt_three
  have him : |z.im| ≤ 1 / 2 := (Complex.abs_im_le_norm z).trans hz
  rw [Complex.add_re, Complex.one_re, Complex.exp_re]
  have : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [neg_abs_le z.im]) (by linarith [le_abs_self z.im])
  have := mul_nonneg (Real.exp_pos z.re).le this
  linarith

lemma n63_e_slit {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : 1 + cexp z ∈ slitPlane :=
  Or.inl (by linarith [n63_e_re_one_add_exp hz])

lemma n63_e_exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log two_pos

lemma n63_e_log_two : Complex.log 2 = (Real.log 2 : ℂ) := by
  rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- `|log(1 + e^z) − log 2| ≤ 2|z|` for `|z| ≤ ½`. -/
lemma n63_e_log_sub {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + cexp z) - Real.log 2‖ ≤ 2 * ‖z‖ := by
  have hd : ∀ y ∈ closedBall (0 : ℂ) (1 / 2), HasDerivWithinAt (fun y ↦ Complex.log (1 + cexp y))
      (cexp y / (1 + cexp y)) (closedBall (0 : ℂ) (1 / 2)) y := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    exact (((Complex.hasDerivAt_exp y).const_add 1).clog (n63_e_slit hy)).hasDerivWithinAt
  have hb : ∀ y ∈ closedBall (0 : ℂ) (1 / 2), ‖cexp y / (1 + cexp y)‖ ≤ 2 := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    have h1 : 1 ≤ ‖1 + cexp y‖ := (n63_e_re_one_add_exp hy).trans (Complex.re_le_norm _)
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc ‖cexp y‖ = Real.exp y.re := Complex.norm_exp y
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 ((Complex.re_le_norm y).trans hy)
      _ ≤ 2 := n63_e_exp_half_le
      _ ≤ 2 * ‖1 + cexp y‖ := by linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_closedBall 0 _)
    (mem_closedBall_self (by norm_num)) (by rwa [mem_closedBall, dist_zero_right])
  simp only [Complex.exp_zero, sub_zero] at h
  rw [show (1 : ℂ) + 1 = 2 by norm_num, n63_e_log_two] at h
  exact h

/-- **Taylor at `0`**: `|G(w) + π²/12 + log 2·w| ≤ 3|w|²` for `|w| ≤ ½`. -/
theorem n63_e_taylor {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖n63_e_G w + (π : ℂ) ^ 2 / 12 + Real.log 2 * w‖ ≤ 3 * ‖w‖ ^ 2 := by
  set h : ℂ → ℂ := fun z ↦ n63_e_G z + (π : ℂ) ^ 2 / 12 + Real.log 2 * z with hh
  have hd : ∀ y ∈ closedBall (0 : ℂ) ‖w‖, HasDerivWithinAt h
      (-y + -Complex.log (1 + cexp y) + Real.log 2) (closedBall (0 : ℂ) ‖w‖) y := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    have hy2 : ‖y‖ ≤ 1 / 2 := hy.trans hw
    have h1 : HasDerivAt (fun z : ℂ ↦ -(z ^ 2 / 2)) (-y) y := by
      have := ((hasDerivAt_pow 2 y).div_const 2).neg
      convert this using 1; push_cast; ring
    have h2 := n53_vl_hasDerivAt_Li2exp (n63_e_slit hy2)
    have h3 : HasDerivAt (fun z : ℂ ↦ (Real.log 2 : ℂ) * z) (Real.log 2) y := by
      simpa using (hasDerivAt_id y).const_mul (Real.log 2 : ℂ)
    exact (((h1.add h2).add_const ((π : ℂ) ^ 2 / 12)).add h3).hasDerivWithinAt
  have hb : ∀ y ∈ closedBall (0 : ℂ) ‖w‖, ‖-y + -Complex.log (1 + cexp y) + Real.log 2‖ ≤
      3 * ‖w‖ := by
    intro y hy
    rw [mem_closedBall, dist_zero_right] at hy
    have h2 := n63_e_log_sub (hy.trans hw)
    calc ‖-y + -Complex.log (1 + cexp y) + Real.log 2‖ =
        ‖-y + -(Complex.log (1 + cexp y) - Real.log 2)‖ := by ring_nf
      _ ≤ ‖-y‖ + ‖-(Complex.log (1 + cexp y) - Real.log 2)‖ := norm_add_le _ _
      _ ≤ 3 * ‖w‖ := by rw [norm_neg, norm_neg]; linarith
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_closedBall 0 _)
    (mem_closedBall_self (norm_nonneg w)) (by rw [mem_closedBall, dist_zero_right])
  have h0 : h 0 = 0 := by
    simp only [hh, n63_e_G, Complex.exp_zero, n46_Li2c_neg_one]
    push_cast; ring
  rw [h0, sub_zero, sub_zero] at hm
  calc ‖h w‖ ≤ 3 * ‖w‖ * ‖w‖ := hm
    _ = 3 * ‖w‖ ^ 2 := by ring

/-- **v19 Lemma B (ii) for `f_m`**: `|2πb·f_m(w) − e^{mw/x}e^{G(w)/t}| ≤ C·x·|e^{mw/x}e^{G(w)/t}|`
for `|w| ≤ ½`, uniformly in `0 < x ≤ ¼` and real `m`. -/
theorem n63_e_local : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → ∀ m : ℝ, ∀ w : ℂ,
    ‖w‖ ≤ 1 / 2 →
    ‖((2 * π * Real.sqrt x : ℝ) : ℂ) * n53_p345_f x m w -
        cexp (((m / x : ℝ) : ℂ) * w) * cexp (n63_e_G w / (-2 * π * I * x))‖ ≤
      C * x * ‖cexp (((m / x : ℝ) : ℂ) * w) * cexp (n63_e_G w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone (ε := π / 2) (by positivity)
  refine ⟨2 * π * C, by positivity, fun x hx hx4 m w hw ↦ ?_⟩
  obtain ⟨hx0, hxn, hcone, hxr, -⟩ := n63_e_xfacts hx hx4
  have hs := Real.sqrt_pos.2 hx
  have him : |w.im| ≤ π - π / 2 := by
    have := (Complex.abs_im_le_norm w).trans hw; linarith [Real.pi_gt_three]
  have hB1 := hB x hx0 hxn hcone w him
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hb : ((2 * π * Real.sqrt x : ℝ) : ℂ) * (2 * π * z9_b x)⁻¹ = 1 := by
    rw [n29_b_real hx]; push_cast
    have : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  rw [n53_p345_f_strip hx (by linarith) m (by linarith : |w.im| < π), ← mul_assoc, hb, one_mul]
  set t : ℂ := -2 * π * I * x
  set A : ℂ := cexp (((m / x : ℝ) : ℂ) * w) * cexp ((-(w ^ 2 / 2)) / t)
  have e1 : cexp ((-(w ^ 2 / 2) - 2 * π * I * m * w) / t - fadInt x w (1 / 2)) =
      A * cexp (-fadInt x w (1 / 2)) := by
    simp only [A, ← Complex.exp_add]
    congr 1
    simp only [t]
    push_cast
    field_simp
    ring_nf
  have e2 : cexp (((m / x : ℝ) : ℂ) * w) * cexp (n63_e_G w / t) =
      A * cexp (Li2c (-cexp w) / t) := by
    simp only [A, n63_e_G, ← Complex.exp_add]
    congr 1 <;> ring
  rw [e1, e2, ← mul_sub, norm_mul A, norm_mul A]
  have hnt : ‖t‖ = 2 * π * x := by
    simp only [t]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg hx.le,
      Complex.norm_ofNat]
    ring
  rw [hnt] at hB1
  calc ‖A‖ * ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / t)‖ ≤
      ‖A‖ * (C * (2 * π * x) * ‖cexp (Li2c (-cexp w) / t)‖) :=
        mul_le_mul_of_nonneg_left hB1 (norm_nonneg _)
    _ = 2 * π * C * x * (‖A‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by ring

end MockTheta.N63
