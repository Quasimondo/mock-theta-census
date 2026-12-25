module

public import MockTheta.Z10U
import Mathlib.Tactic

/-!
# v231 Lemma P302 (a): the saddle of `V_α`

`V_α(X) = 2πiαX + U(X)` (`z10_V`). For real `α` with `|α| < ½` and `w` with
`w² + w = e^{−2πiα}`, `|w| < 1`, and `X* = −log w = s* + iy*`:

* `|w||1 + w| = 1`, `|w| ≥ ½`, `Re(1 + 2w) > 0`, `Re w > −|w|/2` (`z10_w_facts`);
* `0 < s* ≤ log 2`, `|y*| < 2π/3`, `cos y* > −½`, and `αy* ≥ 0` (`y*` has the sign of `α`)
  (`z10_Xs_facts`); the sign of `Im w` comes from `(1 + 2w)² = 1 + 4e^{−2πiα}`;
* `V_α′(X*) = 2πiα + U′(X*) = 0` (`z10_U1_Xs`: the logarithms `log w + log(1 + w)` add up to
  `−2πiα`, not `−2πiα ± 2πi`) and `V_α″(X*) = U″(X*) = −(1 + 2w)/(1 + w)` (`z10_U2_Xs`).

At `α = ½` the point `X* = 2πi/3` is a critical point as well (`z10_U1_half`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.Z10

open MockTheta.V189 MockTheta.Z8

/-- `V_α(X) = 2πiαX + U(X)`. -/
def z10_V (α : ℝ) (X : ℂ) : ℂ := 2 * π * I * α * X + z8_U X

lemma z10_V_re (α : ℝ) (X : ℂ) : (z10_V α X).re = (z8_U X).re - 2 * π * α * X.im := by
  simp [z10_V]; ring

lemma z10_norm_exp_alpha (α : ℝ) : ‖cexp (-(2 * π * I * α))‖ = 1 := by
  rw [show -(2 * π * I * (α : ℂ)) = ((-(2 * π * α)) : ℝ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Facts on the root `w`. -/
theorem z10_w_facts {α : ℝ} {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) :
    w ≠ 0 ∧ ‖w‖ * ‖1 + w‖ = 1 ∧ 1 / 2 ≤ ‖w‖ ∧ 1 < ‖1 + w‖ ∧ 0 < (1 + 2 * w).re ∧
      -(‖w‖ / 2) < w.re := by
  have hn : ‖w‖ * ‖1 + w‖ = 1 := by
    rw [← norm_mul, show w * (1 + w) = w ^ 2 + w by ring, hw, z10_norm_exp_alpha]
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_mul] at hn; exact zero_ne_one hn
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 : 1 < ‖1 + w‖ := by
    by_contra h; replace h := not_lt.1 h
    have : ‖w‖ * ‖1 + w‖ < 1 := by
      calc ‖w‖ * ‖1 + w‖ ≤ ‖w‖ * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hw1
    linarith
  have hsq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h2 : 1 < ‖1 + w‖ ^ 2 := by nlinarith
  refine ⟨hw0, hn, ?_, h1, ?_, ?_⟩
  · by_contra h; replace h := not_le.1 h
    have : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by rw [norm_one])
    nlinarith
  · have : ‖w‖ ^ 2 < 1 := by nlinarith
    simp; nlinarith
  · nlinarith

/-- `cos 2π/3 = −½`. -/
lemma z10_cos_two_pi_div_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- `|θ| < 2π/3` for `θ ∈ (−π, π]` with `cos θ > −½`. -/
lemma z10_abs_lt_of_cos {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) (hc : -(1 / 2) < Real.cos θ) :
    |θ| < 2 * π / 3 := by
  by_contra h; replace h := not_lt.1 h
  have : Real.cos |θ| ≤ Real.cos (2 * π / 3) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (abs_le.2 ⟨by linarith, h2⟩) h
  rw [Real.cos_abs, z10_cos_two_pi_div_three] at this
  linarith

/-- `arg z ≤ 0` for `Im z ≤ 0` when `z` is not a non-positive real. -/
lemma z10_arg_nonpos {z : ℂ} (him : z.im ≤ 0) (hre : z.im = 0 → 0 < z.re) : arg z ≤ 0 := by
  rcases him.lt_or_eq with h | h
  · exact (arg_neg_iff.2 h).le
  · exact (arg_eq_zero_iff.2 ⟨(hre h).le, h⟩).le

/-- `(1 + 2 Re w)·Im w = −sin 2πα`, from `(1 + 2w)² = 1 + 4e^{−2πiα}`. -/
lemma z10_im_w_eq {α : ℝ} {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) :
    (1 + 2 * w.re) * w.im = -Real.sin (2 * π * α) := by
  have hsq : (1 + 2 * w) ^ 2 = 1 + 4 * cexp (-(2 * π * I * α)) := by
    rw [← hw]; ring
  have him := congrArg Complex.im hsq
  have e : (cexp (-(2 * π * I * α))).im = -Real.sin (2 * π * α) := by
    rw [show -(2 * π * I * (α : ℂ)) = ((-(2 * π * α)) : ℝ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have e2 : ((1 + 2 * w) ^ 2).im = 4 * ((1 + 2 * w.re) * w.im) := by
    simp [sq]; ring
  have e3 : (1 + 4 * cexp (-(2 * π * I * α))).im = 4 * (cexp (-(2 * π * I * α))).im := by
    simp
  rw [e2, e3, e] at him
  linarith

lemma z10_re_pos_of_im {α : ℝ} {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) (h : w.im = 0) : 0 < w.re := by
  obtain ⟨-, -, -, -, -, hre⟩ := z10_w_facts hw hw1
  have : ‖w‖ = |w.re| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, h]; simp [Real.sqrt_sq_eq_abs]
  rw [this] at hre
  by_contra hc; replace hc := not_lt.1 hc
  rw [abs_of_nonpos hc] at hre; linarith

/-- The signs: for `0 ≤ α < ½`, `arg w ≤ 0` and `arg(1 + w) ≤ 0`; for `−½ < α ≤ 0`, both
are `≥ 0`. -/
lemma z10_arg_signs {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    (0 ≤ α → arg w ≤ 0 ∧ arg (1 + w) ≤ 0) ∧ (α ≤ 0 → 0 ≤ arg w ∧ 0 ≤ arg (1 + w)) := by
  obtain ⟨-, -, -, -, hre2, -⟩ := z10_w_facts hw hw1
  have hre2' : 0 < 1 + 2 * w.re := by simpa using hre2
  have key := z10_im_w_eq hw
  have hπ := Real.pi_pos
  have hre1 : 0 < (1 + w).re := by
    simp only [add_re, one_re]
    have h1 := (z10_w_facts hw hw1).2.2.1
    have h2 := (z10_w_facts hw hw1).2.2.2.2.2
    linarith
  constructor
  · intro h0
    have hs : 0 ≤ Real.sin (2 * π * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [abs_lt.1 hα])
    have him : w.im ≤ 0 := by
      by_contra h; replace h := not_le.1 h
      nlinarith [mul_pos hre2' h]
    exact ⟨z10_arg_nonpos him (z10_re_pos_of_im hw hw1),
      z10_arg_nonpos (by simpa using him) fun _ ↦ hre1⟩
  · intro h0
    have hs : Real.sin (2 * π * α) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith) (by nlinarith [abs_lt.1 hα])
    have him : 0 ≤ w.im := by
      by_contra h; replace h := not_le.1 h
      nlinarith [mul_neg_of_pos_of_neg hre2' h]
    exact ⟨arg_nonneg_iff.2 him, arg_nonneg_iff.2 (by simpa using him)⟩

/-- `X* = −log w`. -/
def z10_Xs (w : ℂ) : ℂ := -Complex.log w

/-- Facts on the saddle `X* = s* + iy*`. -/
theorem z10_Xs_facts {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    0 < (z10_Xs w).re ∧ (z10_Xs w).re ≤ Real.log 2 ∧ |(z10_Xs w).im| < 2 * π / 3 ∧
      -(1 / 2) < Real.cos (z10_Xs w).im ∧ 0 ≤ α * (z10_Xs w).im ∧ cexp (-z10_Xs w) = w := by
  obtain ⟨hw0, hn, hh, -, -, hre⟩ := z10_w_facts hw hw1
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hre' : (z10_Xs w).re = -Real.log ‖w‖ := by simp [z10_Xs, Complex.log_re]
  have him' : (z10_Xs w).im = -arg w := by simp [z10_Xs, Complex.log_im]
  have hcos : -(1 / 2) < Real.cos (arg w) := by
    rw [Complex.cos_arg hw0, lt_div_iff₀ hp]; linarith
  obtain ⟨hs1, hs2⟩ := z10_arg_signs hα hw hw1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hre', neg_pos]; exact Real.log_neg hp hw1
  · have h1 : Real.log (1 / 2) ≤ Real.log ‖w‖ := Real.log_le_log (by norm_num) hh
    rw [one_div, Real.log_inv] at h1
    rw [hre']; linarith
  · rw [him', abs_neg]; exact z10_abs_lt_of_cos (neg_pi_lt_arg w) (arg_le_pi w) hcos
  · rw [him', Real.cos_neg]; exact hcos
  · rw [him']
    rcases le_total 0 α with h0 | h0
    · nlinarith [(hs1 h0).1]
    · nlinarith [(hs2 h0).1]
  · rw [z10_Xs, neg_neg, Complex.exp_log hw0]

/-- **The saddle equation** `V_α′(X*) = 0`: `U′(X*) = −2πiα`. -/
theorem z10_U1_Xs {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    z8_U1 (z10_Xs w) = -(2 * π * I * α) := by
  obtain ⟨hw0, -, -, h1, -, -⟩ := z10_w_facts hw hw1
  obtain ⟨-, -, hy, -, -, he⟩ := z10_Xs_facts hα hw hw1
  have h1w : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
  have hre1 : 0 < (1 + w).re := by
    simp only [add_re, one_re]
    have h1 := (z10_w_facts hw hw1).2.2.1
    have h2 := (z10_w_facts hw hw1).2.2.2.2.2
    linarith
  rw [z8_U1, he, z10_Xs, neg_neg]
  have hexp : cexp (Complex.log w + Complex.log (1 + w)) = cexp (-(2 * π * I * α)) := by
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log h1w, ← hw]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have him : arg w + arg (1 + w) = -(2 * π * α) + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa [Complex.log_im] using this
  have harg1 : |arg (1 + w)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre1)
  have harg : |arg w| < 2 * π / 3 := by
    simpa [z10_Xs, Complex.log_im] using hy
  obtain ⟨hs1, hs2⟩ := z10_arg_signs hα hw hw1
  have hπ := Real.pi_pos
  have h3 := abs_lt.1 hα
  have h4 := abs_lt.1 harg
  have h5 := abs_lt.1 harg1
  have hb : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
    rcases le_total 0 α with h0 | h0
    · obtain ⟨a1, a2⟩ := hs1 h0
      constructor <;> nlinarith
    · obtain ⟨a1, a2⟩ := hs2 h0
      constructor <;> nlinarith
  have hn0 : n = 0 := by
    have b1 : (-1 : ℤ) < n := by exact_mod_cast hb.1
    have b2 : n < 1 := by exact_mod_cast hb.2
    omega
  rw [hn, hn0]; simp

/-- `V_α″(X*) = U″(X*) = −(1 + 2w)/(1 + w)`. -/
theorem z10_U2_Xs {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    z8_U2 (z10_Xs w) = -((1 + 2 * w) / (1 + w)) := by
  obtain ⟨-, -, -, h1, -, -⟩ := z10_w_facts hw hw1
  have h1w : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
  rw [z8_U2, (z10_Xs_facts hα hw hw1).2.2.2.2.2]
  field_simp; ring

/-- At `α = ½`: `U′(2πi/3) = −πi`, so `X* = 2πi/3` is a critical point of `V_{1/2}`. -/
theorem z10_U1_half : z8_U1 (((2 * π / 3 : ℝ) : ℂ) * I) = -(2 * π * I * ((1 / 2 : ℝ) : ℂ)) := by
  have he : cexp (-(((2 * π / 3 : ℝ) : ℂ) * I)) = cexp (((-(2 * π / 3)) : ℝ) * I) := by
    push_cast; ring_nf
  have h1 : 1 + cexp (-(((2 * π / 3 : ℝ) : ℂ) * I)) = cexp (((-(π / 3)) : ℝ) * I) := by
    rw [he, Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, z10_cos_two_pi_div_three,
      Real.cos_pi_div_three, Real.sin_pi_div_three,
      show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast; ring
  rw [z8_U1, h1, Complex.log_exp (by push_cast; simp; linarith [Real.pi_pos])
    (by push_cast; simp; linarith [Real.pi_pos])]
  push_cast; ring

end MockTheta.Z10
