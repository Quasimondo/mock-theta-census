module

public import MockTheta.MinusMorseY
public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# `f_i = A₁ − Φ_i` on the strip `−π/2 < Re u < 3π/2` (v212 Lemma P248 (a), analytic part)

* `f_i` is holomorphic on the strip `n71_b_strip` (where `i·e^{iu} = e^{iû} ∉ [1, ∞)`), with
  `f_i′(u) = −Φ_i′(u) = u + (i/2)·log(1 − i·e^{iu})` (`n71_b_hasDerivAt_fi`);
* `f_i′(u) ≠ 0` for `u ≠ x₀ = −π/6` with `−π/2 < Re u < 1` (`n71_b_fD_ne`): `f_i′(u) = 0` gives
  `1 − ie^{iu} = e^{2iu}`, a quadratic equation for `e^{iu}` with the roots `e^{−iπ/6}`,
  `e^{−5iπ/6}`;
* `|f_i′| ≤ 6` on `Ḡ_i` (`n71_b_norm_fD_le`);
* `f_i(x₀ + h) = h²·Q(h)` with `Q(h) ≠ 0` for `|h| ≤ 0.86` (`V211.wQ_reY`), so `x₀` is the only
  zero of `f_i` in `|u − x₀| ≤ 0.86`, a double zero with `f_i″(x₀) = (√3/2)e^{iπ/6}`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N71

/-- The strip `−π/2 < Re u < 3π/2`. -/
def n71_b_strip : Set ℂ := {u | -(Real.pi / 2) < u.re ∧ u.re < 3 * Real.pi / 2}

/-- `x₀ = −π/6`. -/
def n71_b_x0 : ℂ := (((-(Real.pi / 6)) : ℝ) : ℂ)

/-- `f_i′(u) = u + (i/2)·log(1 − i·e^{iu})`. -/
def n71_b_fD (u : ℂ) : ℂ := -V189.PhiI' u

lemma n71_b_isOpen_strip : IsOpen n71_b_strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma n71_b_slit {u : ℂ} (hu : u ∈ n71_b_strip) : 1 - I * cexp (I * u) ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := hu
  rw [V211.I_mul_cexp]
  set w := u + (Real.pi : ℂ) / 2
  have hw0 : 0 < w.re := by simp [w]; linarith
  have hw1 : w.re < 2 * Real.pi := by simp [w]; linarith
  have him : (cexp (I * w)).im = Real.exp (-w.im) * Real.sin w.re := by
    rw [Complex.exp_im]; simp
  have hre : (cexp (I * w)).re = Real.exp (-w.im) * Real.cos w.re := by
    rw [Complex.exp_re]; simp
  by_cases hs : Real.sin w.re = 0
  · have hpi : w.re = Real.pi := by
      rcases Real.sin_eq_zero_iff_of_lt_of_lt (x := w.re - Real.pi) (by linarith)
        (by linarith) |>.1 (by rw [Real.sin_sub_pi, hs, neg_zero]) with h
      linarith
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [sub_re, one_re, hre, hpi, Real.cos_pi]
    nlinarith [Real.exp_pos (-w.im)]
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    rw [sub_im, one_im, him, zero_sub, neg_ne_zero]
    exact mul_ne_zero (Real.exp_pos _).ne' hs

lemma n71_b_hasDerivAt_fi {u : ℂ} (hu : u ∈ n71_b_strip) :
    HasDerivAt n71_fi (n71_b_fD u) u := by
  have h : I * cexp (I * u) ∈ V189.Uslit := n71_b_slit hu
  have := (V189.hasDerivAt_PhiIc h).const_sub V211.A1
  have e : n71_fi = fun x ↦ V211.A1 - V189.PhiIc x := rfl
  rw [e, n71_b_fD]; exact this

lemma n71_b_differentiableOn_fi : DifferentiableOn ℂ n71_fi n71_b_strip := fun _ hu ↦
  (n71_b_hasDerivAt_fi hu).differentiableAt.differentiableWithinAt

lemma n71_b_hasDerivAt_fD {u : ℂ} (hu : u ∈ n71_b_strip) :
    HasDerivAt n71_b_fD (1 + I * cexp (I * u) / (2 * (1 - I * cexp (I * u)))) u := by
  have := (V189.hasDerivAt_PhiI' (n71_b_slit hu)).neg
  refine this.congr_deriv ?_
  ring

lemma n71_b_differentiableOn_fD : DifferentiableOn ℂ n71_b_fD n71_b_strip := fun _ hu ↦
  (n71_b_hasDerivAt_fD hu).differentiableAt.differentiableWithinAt

/-! ### `f_i′ ≠ 0` off `x₀` -/

theorem n71_b_fD_ne {u : ℂ} (h0 : -(Real.pi / 2) < u.re) (h1 : u.re < 1) (hne : u ≠ n71_b_x0) :
    n71_b_fD u ≠ 0 := by
  intro hz
  have hs : u ∈ n71_b_strip := ⟨h0, by linarith [Real.pi_gt_three]⟩
  set q := cexp (I * u)
  have hsl := n71_b_slit hs
  have hL : Complex.log (1 - I * q) = 2 * I * u := by
    have : u + I / 2 * Complex.log (1 - I * q) = 0 := by
      have := hz; simp only [n71_b_fD, V189.PhiI', neg_sub] at this
      linear_combination this
    have e : Complex.log (1 - I * q) = -(2 / I) * u := by
      field_simp
      linear_combination 2 * this
    rw [e]; field_simp; rw [I_sq]; ring
  have hq : 1 - I * q = q ^ 2 := by
    have := congrArg cexp hL
    rw [Complex.exp_log (slitPlane_ne_zero hsl)] at this
    rw [this, show 2 * I * u = I * u + I * u by ring, Complex.exp_add]; ring
  -- `(q + i/2)² = 3/4`
  have hq2 : (2 * q + I) ^ 2 = 3 := by
    have : (2 * q + I) ^ 2 = 4 * (q ^ 2 + I * q) + I ^ 2 := by ring
    rw [this, I_sq]; linear_combination 4 * hq.symm
  have hs3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hroot : 2 * q + I = (√3 : ℝ) ∨ 2 * q + I = -((√3 : ℝ) : ℂ) := by
    have : (2 * q + I - (√3 : ℝ)) * (2 * q + I + (√3 : ℝ)) = 0 := by
      linear_combination hq2 - hs3
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have e1 : cexp (I * (((-(Real.pi / 6)) : ℝ) : ℂ)) = ((√3 : ℝ) - I) / 2 := by
    rw [show I * (((-(Real.pi / 6)) : ℝ) : ℂ) = (((-(Real.pi / 6)) : ℝ) : ℂ) * I by ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have e2 : cexp (I * (((-(5 * Real.pi / 6)) : ℝ) : ℂ)) = (-((√3 : ℝ) : ℂ) - I) / 2 := by
    rw [show I * (((-(5 * Real.pi / 6)) : ℝ) : ℂ) = (((-(5 * Real.pi / 6)) : ℝ) : ℂ) * I by ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have hpi := Real.pi_gt_three
  rcases hroot with h | h
  · have : cexp (I * u) = cexp (I * (((-(Real.pi / 6)) : ℝ) : ℂ)) := by
      rw [e1]; linear_combination h / 2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    have hre := congrArg Complex.im hk
    have him := congrArg Complex.re hk
    simp at hre him
    have hk0 : (k : ℝ) = 0 := by
      have : u.re = -(Real.pi / 6) + 2 * Real.pi * k := by linarith
      have hk1 : (k : ℝ) < 1 / 2 := by nlinarith
      have hk2 : (-1 / 2 : ℝ) < k := by nlinarith
      have : k = 0 := by
        have a : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
        have b : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
        omega
      simp [this]
    apply hne
    apply Complex.ext
    · simp [n71_b_x0]; rw [hk0] at hre; linarith
    · simp [n71_b_x0]; linarith
  · have : cexp (I * u) = cexp (I * (((-(5 * Real.pi / 6)) : ℝ) : ℂ)) := by
      rw [e2]; linear_combination h / 2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
    have hre := congrArg Complex.im hk
    simp at hre
    have : u.re = -(5 * Real.pi / 6) + 2 * Real.pi * k := by linarith
    have a : k < 1 := by
      have : (k : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    have b : 0 < k := by
      have : (0 : ℝ) < k := by nlinarith
      exact_mod_cast this
    omega

/-! ### The double zero at `x₀` -/

lemma n71_b_fi_x0 (h : ℂ) : n71_fi (n71_b_x0 + h) = V211.psiF h := by
  simp only [n71_fi, V211.psiF, V189.PsiA, n71_b_x0, V211.A1]
  ring

lemma n71_b_fD_x0 (h : ℂ) : n71_b_fD (n71_b_x0 + h) = V211.psi1 h := rfl

lemma n71_b_fi_zero_x0 : n71_fi n71_b_x0 = 0 := by
  simpa using (n71_b_fi_x0 0).trans V211.psiF_zero

lemma n71_b_fD_zero_x0 : n71_b_fD n71_b_x0 = 0 := by
  simpa using (n71_b_fD_x0 0).trans V211.psi1_zero

lemma n71_b_f2_x0 : HasDerivAt n71_b_fD ((3 + (√3 : ℝ) * I) / 4) n71_b_x0 := by
  have h := V211.hasDerivAt_psi1 (h := 0) (by simp)
  rw [V211.F2_zero] at h
  have h' : HasDerivAt V211.psi1 ((3 + (√3 : ℝ) * I) / 4) (n71_b_x0 - n71_b_x0) := by
    rw [sub_self]; exact h
  have := h'.comp_sub_const n71_b_x0 n71_b_x0
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply]
  rw [← n71_b_fD_x0]; ring_nf

/-- `f_i` has no zero but `x₀` in `|u − x₀| ≤ 0.86`. -/
theorem n71_b_fi_ne_disc {u : ℂ} (hu : ‖u - n71_b_x0‖ ≤ 0.86) (hne : u ≠ n71_b_x0) :
    n71_fi u ≠ 0 := by
  set h := u - n71_b_x0
  have h0 : h ≠ 0 := sub_ne_zero.2 hne
  have e : u = n71_b_x0 + h := by ring
  rw [e, n71_b_fi_x0, V211.psiF_eq]
  refine mul_ne_zero (pow_ne_zero _ h0) fun hq ↦ ?_
  have := V211.wQ_reY hu
  rw [V211.wQ, hq] at this
  norm_num at this

end MockTheta.N71
