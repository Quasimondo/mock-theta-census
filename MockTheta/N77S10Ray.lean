module

public import MockTheta.N77S10Env
public import MockTheta.N75MP172c
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# v281 Theorem 320 (1): the exponent on the right leg

On the ray `w = w₊ + s·e^{iπ/3}`, `s ≥ 0`, `w₊ = 2πi/3` (`n77_s10_wr s`), the exponent of the
integrand right of the poles is `f(s) = Re V₊(w)`, `V₊(w) = π²/6 + w²/4 + Li₂(−e^{−w})`
(`n77_s10_f`, `n77_s10_f_eq`). We show `f(s) ≤ π²/12` and `f(s) ≤ π²/12 − (s − 6/5)/20` for
`s ≥ 6/5` (`n77_s10_f_le`): `f(0) = π²/12`, `f′(0) = 0`, `f″ ≤ 0` on `[0, 6/5]` (there
`Im(−e^{−w}) ≥ 0`), and `f′ ≤ −1/20` for `s ≥ 6/5` (from `|arg(1 + u)| ≤ (π/2)|u|`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 QSeries.Analytic

/-- `e^{iπ/3}`. -/
def n77_s10_e3 : ℂ := 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I

/-- The right leg `w₊ + s·e^{iπ/3}`. -/
def n77_s10_wr (s : ℝ) : ℂ := n77_s10_wp + (s : ℂ) * n77_s10_e3

/-- `V₊(w) = π²/6 − V(−w) = π²/6 + w²/4 + Li₂(−e^{−w})`. -/
def n77_s10_Vp (w : ℂ) : ℂ := (π : ℂ) ^ 2 / 6 - n77_s10_V (-w)

/-- `f(s) = Re V₊(w₊ + s·e^{iπ/3})`. -/
def n77_s10_f (s : ℝ) : ℝ := (n77_s10_Vp (n77_s10_wp + (s : ℂ) * n77_s10_e3)).re

/-- `f′(s) = Re(e^{iπ/3}(w/2 + log(1 + e^{−w})))`. -/
def n77_s10_fd (s : ℝ) : ℝ :=
  (n77_s10_e3 * ((n77_s10_wp + (s : ℂ) * n77_s10_e3) / 2 +
    Complex.log (1 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3))))).re

/-- `f″(s) = Re(e^{2iπ/3}(1/2 − e^{−w}/(1 + e^{−w})))`. -/
def n77_s10_fdd (s : ℝ) : ℝ :=
  (n77_s10_e3 * (n77_s10_e3 / 2 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)) * -n77_s10_e3 /
    (1 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3))))).re

lemma n77_s10_sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma n77_s10_re_pi : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
  rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]

lemma n77_s10_cos23 : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma n77_s10_sin23 : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma n77_s10_e3_sq : n77_s10_e3 ^ 2 = -(1 / 2) + ((√3 / 2 : ℝ) : ℂ) * I := by
  have h := n77_s10_sqrt3_sq
  rw [n77_s10_e3]
  apply Complex.ext <;> simp [sq] <;> nlinarith [h]

lemma n77_s10_wr_re (s : ℝ) : (n77_s10_wr s).re = s / 2 := by
  simp [n77_s10_wr, n77_s10_wp, n77_s10_e3]; ring

lemma n77_s10_wr_im (s : ℝ) : (n77_s10_wr s).im = 2 * π / 3 + s * (√3 / 2) := by
  simp [n77_s10_wr, n77_s10_wp, n77_s10_e3]

lemma n77_s10_wr_im_ge {s : ℝ} (hs : 0 ≤ s) : 2 * π / 3 ≤ (n77_s10_wr s).im := by
  rw [n77_s10_wr_im]; have := Real.sqrt_nonneg 3; nlinarith

lemma n77_s10_norm_exp_neg_wr (s : ℝ) : ‖cexp (-n77_s10_wr s)‖ = Real.exp (-(s / 2)) := by
  rw [Complex.norm_exp, neg_re, n77_s10_wr_re]

lemma n77_s10_one_add_re_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (1 + cexp (-n77_s10_wr s)).re := by
  rw [add_re, one_re, Complex.exp_re, neg_re, neg_im, n77_s10_wr_re, n77_s10_wr_im, Real.cos_neg]
  rcases hs.lt_or_eq with hs | hs
  · have h1 : Real.exp (-(s / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := Real.neg_one_le_cos (2 * π / 3 + s * (√3 / 2))
    have h3 := Real.exp_pos (-(s / 2))
    nlinarith
  · rw [← hs]; simp [n77_s10_cos23]; norm_num

lemma n77_s10_slit {s : ℝ} (hs : 0 ≤ s) : 1 + cexp (-n77_s10_wr s) ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl (n77_s10_one_add_re_pos hs))

lemma n77_s10_mem_Uslit_wr {s : ℝ} (hs : 0 ≤ s) : -cexp (-n77_s10_wr s) ∈ Uslit := by
  change 1 - -cexp (-n77_s10_wr s) ∈ slitPlane
  rw [sub_neg_eq_add]; exact n77_s10_slit hs

lemma n77_s10_ne_one {s : ℝ} (hs : 0 ≤ s) : -cexp (-n77_s10_wr s) ≠ 1 := by
  intro h
  have := n77_s10_one_add_re_pos hs
  rw [show 1 + cexp (-n77_s10_wr s) = 1 - -cexp (-n77_s10_wr s) by ring, h] at this
  simp at this

/-- The exponent of `n77_s10_F_right` is `f(s)`. -/
lemma n77_s10_f_eq {s : ℝ} (hs : 0 ≤ s) :
    π ^ 2 / 6 + ((n77_s10_wr s) ^ 2).re / 4 + (li2 (-cexp (-n77_s10_wr s))).re =
      n77_s10_f s := by
  have hn : ‖-cexp (-n77_s10_wr s)‖ ≤ 1 := by
    rw [norm_neg, n77_s10_norm_exp_neg_wr]; exact Real.exp_le_one_iff.2 (by linarith)
  rw [n77_s10_f, ← n77_s10_wr, n77_s10_Vp, n77_s10_V, Li2c_eq_Li2 hn (n77_s10_ne_one hs)]
  rw [show V210.Li2 = li2 from rfl]
  rw [sub_re, n77_s10_re_pi, show (-n77_s10_wr s) ^ 2 = n77_s10_wr s ^ 2 by ring]
  simp only [sub_re, neg_re, div_ofNat_re]
  ring

lemma n77_s10_hasDerivAt_f {s : ℝ} (hs : 0 ≤ s) : HasDerivAt n77_s10_f (n77_s10_fd s) s := by
  have hU := n77_s10_mem_Uslit_wr hs
  rw [n77_s10_wr, neg_add_rev] at hU
  have hV := n77_s10_hasDerivAt_V (w := -(n77_s10_wp + (s : ℂ) * n77_s10_e3))
    (by rw [neg_add_rev]; exact hU)
  have hg : HasDerivAt (fun z : ℂ ↦ -(n77_s10_wp + z * n77_s10_e3)) (-n77_s10_e3) (s : ℂ) := by
    have := (((hasDerivAt_id (s : ℂ)).mul_const n77_s10_e3).const_add n77_s10_wp).neg
    simp only [id, one_mul] at this
    exact this
  have hE : HasDerivAt (fun z : ℂ ↦ n77_s10_Vp (n77_s10_wp + z * n77_s10_e3))
      (n77_s10_e3 * ((n77_s10_wp + (s : ℂ) * n77_s10_e3) / 2 +
        Complex.log (1 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3))))) (s : ℂ) := by
    have h := (hV.comp (s : ℂ) hg).const_sub ((π : ℂ) ^ 2 / 6)
    refine h.congr_deriv ?_
    ring
  exact hE.real_of_complex

lemma n77_s10_hasDerivAt_fd {s : ℝ} (hs : 0 ≤ s) : HasDerivAt n77_s10_fd (n77_s10_fdd s) s := by
  have hslit := n77_s10_slit hs
  rw [n77_s10_wr] at hslit
  have hin : HasDerivAt (fun z : ℂ ↦ 1 + cexp (-(n77_s10_wp + z * n77_s10_e3)))
      (cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)) * -n77_s10_e3) (s : ℂ) := by
    have h1 := ((hasDerivAt_id (s : ℂ)).mul_const n77_s10_e3).const_add n77_s10_wp
    have h2 := (h1.neg.cexp).const_add 1
    refine h2.congr_deriv ?_
    simp
  have hD : HasDerivAt (fun z : ℂ ↦ n77_s10_e3 * ((n77_s10_wp + z * n77_s10_e3) / 2 +
      Complex.log (1 + cexp (-(n77_s10_wp + z * n77_s10_e3)))))
      (n77_s10_e3 * (n77_s10_e3 / 2 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)) *
        -n77_s10_e3 / (1 + cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3))))) (s : ℂ) := by
    have h1 := ((((hasDerivAt_id (s : ℂ)).mul_const n77_s10_e3).const_add n77_s10_wp).div_const
      2).add (hin.clog hslit)
    refine (h1.const_mul n77_s10_e3).congr_deriv ?_
    simp
  exact hD.real_of_complex

/-- `f″ ≤ 0` on `[0, 6/5]`. -/
lemma n77_s10_fdd_nonpos {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 6 / 5) : n77_s10_fdd s ≤ 0 := by
  set u := cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)) with hu
  have hpos : 0 < (1 + u).re := by
    have := n77_s10_one_add_re_pos hs; rwa [n77_s10_wr] at this
  have h1u : (1 + u) ≠ 0 := fun h ↦ by rw [h, zero_re] at hpos; exact lt_irrefl _ hpos
  have hρ : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have h := n77_s10_norm_exp_neg_wr s
    rw [n77_s10_wr] at h
    rw [← hu] at h
    have h2 : ‖u‖ ≤ 1 := by rw [h]; exact Real.exp_le_one_iff.2 (by linarith)
    have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    nlinarith [norm_nonneg u]
  have hY : u.im ≤ 0 := by
    rw [hu, Complex.exp_im]
    have him := n77_s10_wr_im s
    rw [n77_s10_wr] at him
    rw [neg_im, him, Real.sin_neg]
    have h3 : √3 < 1.7321 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpi := Real.pi_gt_d2
    have : 0 ≤ Real.sin (2 * π / 3 + s * (√3 / 2)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have := Real.sqrt_nonneg 3; nlinarith
      · nlinarith [Real.sqrt_nonneg 3]
    have := Real.exp_pos (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)).re
    nlinarith
  have e : n77_s10_fdd s = (n77_s10_e3 ^ 2 * (1 - u) / (2 * (1 + u))).re := by
    rw [n77_s10_fdd, ← hu]; congr 1; field_simp; ring
  rw [e, n77_s10_e3_sq, div_re]
  have hsq := n77_s10_sqrt3_sq
  have h3 := Real.sqrt_nonneg 3
  have hN : 0 ≤ normSq (2 * (1 + u)) := normSq_nonneg _
  simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, sub_re, sub_im, one_re, one_im,
    ofReal_re, ofReal_im, I_re, I_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat]
  have key : ((-(1 / 2) * (1 - u.re) - √3 / 2 * (0 - u.im)) * (2 * (1 + u.re)) +
      (-(1 / 2) * (0 - u.im) + √3 / 2 * (1 - u.re)) * (2 * u.im)) ≤ 0 := by
    nlinarith [mul_nonneg h3 (neg_nonneg.2 hY)]
  have e2 : ∀ A B : ℝ, A / normSq (2 * (1 + u)) + B / normSq (2 * (1 + u)) =
      (A + B) / normSq (2 * (1 + u)) := fun A B ↦ by ring
  rw [e2]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hN
  ring_nf; ring_nf at key; linarith

lemma n77_s10_exp_neg_wp : 1 + cexp (-n77_s10_wp) = cexp (((-(π / 3)) : ℝ) * I) := by
  have h : -n77_s10_wp = ((-(2 * π / 3) : ℝ) : ℂ) * I := by rw [n77_s10_wp]; push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, n77_s10_cos23,
    n77_s10_sin23, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n77_s10_fd_zero : n77_s10_fd 0 = 0 := by
  rw [n77_s10_fd]
  simp only [ofReal_zero, zero_mul, add_zero]
  rw [n77_s10_exp_neg_wp, Complex.log_exp]
  · rw [n77_s10_wp]; push_cast; ring_nf; simp
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

/-- `|arg(1 + u)| ≤ (π/2)|u|` for `|u| < 1`. -/
lemma n77_s10_abs_arg_le {u : ℂ} (hu : ‖u‖ < 1) : |arg (1 + u)| ≤ π / 2 * ‖u‖ := by
  have hre : 0 < (1 + u).re := by
    have := neg_le_of_abs_le (abs_re_le_norm u); simp; linarith
  have h1 := Complex.abs_arg_le_pi_div_two_iff.2 hre.le
  have hn : 0 < ‖1 + u‖ := norm_pos_iff.2 fun h ↦ by rw [h, zero_re] at hre; linarith
  have hsin : |Real.sin (arg (1 + u))| ≤ ‖u‖ := by
    rw [Complex.sin_arg, abs_div, abs_norm, div_le_iff₀ hn]
    have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    have h3 : ‖1 + u‖ ^ 2 = (1 + u.re) ^ 2 + u.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp; ring
    have h4 : |(1 + u).im| ^ 2 ≤ (‖u‖ * ‖1 + u‖) ^ 2 := by
      rw [sq_abs, mul_pow, h2, h3]; simp
      nlinarith [sq_nonneg (u.re + u.re ^ 2 + u.im ^ 2)]
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h4
  have hpi := Real.pi_pos
  rcases le_total 0 (arg (1 + u)) with h | h
  · rw [abs_of_nonneg h] at h1 ⊢
    have := Real.mul_le_sin h h1
    rw [abs_of_nonneg (by linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 / π) h])] at hsin
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
    nlinarith
  · rw [abs_of_nonpos h] at h1 ⊢
    have := Real.mul_le_sin (neg_nonneg.2 h) h1
    rw [Real.sin_neg] at this
    rw [abs_of_nonpos (by linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 / π) (neg_nonneg.2 h)])]
      at hsin
    rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
    nlinarith

lemma n77_s10_exp_neg_three_fifths : Real.exp (-(3 / 5)) ≤ 3 / 5 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- `f′ ≤ −1/20` for `s ≥ 6/5`. -/
lemma n77_s10_fd_le {s : ℝ} (hs : 6 / 5 ≤ s) : n77_s10_fd s ≤ -(1 / 20) := by
  set u := cexp (-(n77_s10_wp + (s : ℂ) * n77_s10_e3)) with hu
  have hun : ‖u‖ = Real.exp (-(s / 2)) := by
    have := n77_s10_norm_exp_neg_wr s; rwa [n77_s10_wr] at this
  have hρ : ‖u‖ ≤ 3 / 5 := by
    rw [hun]; exact (Real.exp_le_exp.2 (by linarith)).trans n77_s10_exp_neg_three_fifths
  have hlog : Real.log ‖1 + u‖ ≤ ‖u‖ := by
    have hn : 0 < ‖1 + u‖ := norm_pos_iff.2 fun h ↦ by
      have := norm_sub_norm_le (1 : ℂ) (-u)
      rw [sub_neg_eq_add, h, norm_neg, norm_one, norm_zero] at this; linarith
    have := Real.log_le_sub_one_of_pos hn
    have := norm_add_le (1 : ℂ) u
    rw [norm_one] at this; linarith
  have harg := n77_s10_abs_arg_le (u := u) (by linarith)
  have e : n77_s10_fd s = -(s / 4) - π * √3 / 6 + Real.log ‖1 + u‖ / 2 -
      √3 / 2 * arg (1 + u) := by
    rw [n77_s10_fd, ← hu]
    simp only [n77_s10_e3, n77_s10_wp, mul_re, mul_im, add_re, add_im, div_ofNat_re,
      div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, Complex.log_re,
      Complex.log_im, re_ofNat, im_ofNat]
    have := n77_s10_sqrt3_sq
    ring_nf
    nlinarith [this]
  rw [e]
  have hpi := Real.pi_gt_three
  have h3 : (1.7 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h3' := Real.sqrt_nonneg 3
  have hA : -(√3 / 2 * arg (1 + u)) ≤ √3 / 2 * (π / 2 * ‖u‖) := by
    have := neg_abs_le (arg (1 + u)); nlinarith
  have hpu : π * √3 * ‖u‖ ≤ π * √3 * (3 / 5) := by
    have := mul_pos (by linarith : (0:ℝ) < π) (by linarith : (0:ℝ) < √3)
    nlinarith
  nlinarith [mul_pos (by linarith : (0:ℝ) < π) (by linarith : (0:ℝ) < √3)]

lemma n77_s10_Vm_wp : (n77_s10_V (-n77_s10_wp)).re = π ^ 2 / 12 := by
  have h : -cexp (-n77_s10_wp) = cexp (((π / 3 : ℝ) : ℂ) * I) := by
    have h' : -n77_s10_wp = ((-(2 * π / 3) : ℝ) : ℂ) * I := by rw [n77_s10_wp]; push_cast; ring
    rw [h', Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, n77_s10_cos23, n77_s10_sin23,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hn : ‖cexp (((π / 3 : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 : cexp (((π / 3 : ℝ) : ℂ) * I) ≠ 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three]
    intro e
    have := congrArg Complex.re e
    simp at this
  rw [n77_s10_V, h, Li2c_eq_Li2 hn.le h1, Li2_exp,
    Cc2_eq (by positivity) (by linarith [Real.pi_pos])]
  simp only [n77_s10_wp, sub_re, neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  have : ((-(2 * π * I / 3) : ℂ) ^ 2 / 4).re = -(π ^ 2 / 9) := by
    have e : (-(2 * π * I / 3) : ℂ) ^ 2 / 4 = ((-(π ^ 2 / 9) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [e, ofReal_re]
  rw [this]
  ring

lemma n77_s10_f_zero : n77_s10_f 0 = π ^ 2 / 12 := by
  simp only [n77_s10_f, n77_s10_Vp, ofReal_zero, zero_mul, add_zero]
  rw [sub_re, n77_s10_Vm_wp]
  rw [n77_s10_re_pi]
  ring

/-- **The right-leg exponent**: `f(s) ≤ π²/12`, and `f(s) ≤ π²/12 − (s − 6/5)/20` for
`s ≥ 6/5`. -/
theorem n77_s10_f_le {s : ℝ} (hs : 0 ≤ s) :
    n77_s10_f s ≤ π ^ 2 / 12 ∧ (6 / 5 ≤ s → n77_s10_f s ≤ π ^ 2 / 12 - (s - 6 / 5) / 20) := by
  have hcf : ContinuousOn n77_s10_f (Ici 0) := fun y hy ↦
    (n77_s10_hasDerivAt_f hy).continuousAt.continuousWithinAt
  have hcfd : ContinuousOn n77_s10_fd (Ici 0) := fun y hy ↦
    (n77_s10_hasDerivAt_fd hy).continuousAt.continuousWithinAt
  -- `f′` decreases on `[0, 6/5]`
  have hanti_fd : AntitoneOn n77_s10_fd (Icc 0 (6 / 5)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcfd.mono Icc_subset_Ici_self) ?_ ?_
    · rw [interior_Icc]; exact fun y hy ↦
        (n77_s10_hasDerivAt_fd hy.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro y hy
      rw [(n77_s10_hasDerivAt_fd hy.1.le).deriv]
      exact n77_s10_fdd_nonpos hy.1.le hy.2.le
  have hfd_nonpos : ∀ y ∈ Icc (0 : ℝ) (6 / 5), n77_s10_fd y ≤ 0 := fun y hy ↦ by
    have := hanti_fd ⟨le_rfl, by norm_num⟩ hy hy.1
    rwa [n77_s10_fd_zero] at this
  have hanti_f : AntitoneOn n77_s10_f (Icc 0 (6 / 5)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcf.mono Icc_subset_Ici_self) ?_ ?_
    · rw [interior_Icc]; exact fun y hy ↦
        (n77_s10_hasDerivAt_f hy.1.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro y hy
      rw [(n77_s10_hasDerivAt_f hy.1.le).deriv]
      exact hfd_nonpos y ⟨hy.1.le, hy.2.le⟩
  have hf65 : n77_s10_f (6 / 5) ≤ π ^ 2 / 12 := by
    have := hanti_f ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rwa [n77_s10_f_zero] at this
  -- `f(s) + (s − 6/5)/20` decreases on `[6/5, ∞)`
  have hanti_g : AntitoneOn (fun y ↦ n77_s10_f y + (y - 6 / 5) / 20) (Ici (6 / 5)) := by
    have hd : ∀ y, 6 / 5 ≤ y → HasDerivAt (fun y ↦ n77_s10_f y + (y - 6 / 5) / 20)
        (n77_s10_fd y + 1 / 20) y := fun y hy ↦
      (n77_s10_hasDerivAt_f (by linarith)).add (((hasDerivAt_id y).sub_const _).div_const 20)
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
    · rw [interior_Ici]; exact fun y hy ↦ (hd y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro y hy
      rw [(hd y (le_of_lt hy)).deriv]
      have := n77_s10_fd_le (le_of_lt hy); linarith
  have hlarge : 6 / 5 ≤ s → n77_s10_f s ≤ π ^ 2 / 12 - (s - 6 / 5) / 20 := fun h ↦ by
    have := hanti_g (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
    simp only [sub_self, zero_div, add_zero] at this
    linarith
  refine ⟨?_, hlarge⟩
  rcases le_total s (6 / 5) with h | h
  · have := hanti_f ⟨le_rfl, by norm_num⟩ ⟨hs, h⟩ hs
    rwa [n77_s10_f_zero] at this
  · have := hlarge h; linarith

end MockTheta.N77
