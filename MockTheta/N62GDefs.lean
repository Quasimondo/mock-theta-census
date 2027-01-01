module

public import MockTheta.N51GrowThm6
public import MockTheta.N51GrowMain
public import MockTheta.N51GrowContour
public import QSeries.Analytic.RayShiftNonneg
import Mathlib.Tactic

/-!
# v19 Theorem 6 (growing half) at complex `x`: the contour `Γ = Γ₁ ∪ Γ₂ ∪ Γ₃` of v19 §5

Notation of v19 §5 (`a′ = −½`): `V = N51.n51_gV (1/2)`, `V(w) = −w²/2 + iπw + Li₂(−e^w)`, the
saddle `w₀ = 2πi/3`.

* `n62_g_d = −e^{−iπ/6} = −√3/2 + i/2` (`n62_g_d_exp`: `iπ − ρe^{−iπ/6} = iπ + ρd`);
* `n62_g_gam s`: the contour `Γ` parametrised by `s ∈ ℝ` with the saddle at `s = 0`:
  `Γ₁`: `iπ + (−π/3 − s)·d` for `s ≤ −π/3` (the ray `w = iπ − ρe^{−iπ/6}`, `ρ = −π/3 − s`);
  `Γ₂`: `i(2π/3 − s)` on `[−π/3, 2π/3]`; `Γ₃`: `s − 2π/3` for `s ≥ 2π/3`;
  `n62_g_dgam s`: its derivative `−d, −i, 1`;
* `n62_g_split`: the integral along `Γ` as `−∫_{Γ₁ reversed} + segInt f (iπ) 0 + ∫_{ℝ₊}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

noncomputable section

namespace MockTheta.N62

open MockTheta.V189 MockTheta.N51 QSeries.Analytic

/-- `d = −e^{−iπ/6} = −√3/2 + i/2`, the direction of `Γ₁` away from `iπ`. -/
def n62_g_d : ℂ := ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) + (1 / 2 : ℂ) * I

/-- The contour `Γ₁ ∪ Γ₂ ∪ Γ₃` of v19 §5, saddle `2πi/3` at `s = 0`. -/
def n62_g_gam (s : ℝ) : ℂ :=
  if s ≤ -(π / 3) then π * I + ((-(π / 3) - s : ℝ) : ℂ) * n62_g_d
  else if s ≤ 2 * π / 3 then ((2 * π / 3 - s : ℝ) : ℂ) * I
  else ((s - 2 * π / 3 : ℝ) : ℂ)

/-- The derivative of `n62_g_gam` (piecewise constant). -/
def n62_g_dgam (s : ℝ) : ℂ :=
  if s ≤ -(π / 3) then -n62_g_d else if s ≤ 2 * π / 3 then -I else 1

lemma n62_g_d_re : n62_g_d.re = -(Real.sqrt 3 / 2) := by simp [n62_g_d]

lemma n62_g_d_im : n62_g_d.im = 1 / 2 := by simp [n62_g_d]

lemma n62_g_d_norm : ‖n62_g_d‖ = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.norm_def, Real.sqrt_eq_one, normSq_apply, n62_g_d_re, n62_g_d_im]
  nlinarith

lemma n62_g_d_exp (ρ : ℝ) :
    (π : ℂ) * I - ρ * cexp (-((π / 6 : ℝ) * I)) = π * I + ρ * n62_g_d := by
  rw [show -(((π / 6 : ℝ) : ℂ) * I) = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_six, Real.sin_pi_div_six, n62_g_d]
  push_cast; ring

/-! ### The three pieces -/

lemma n62_g_gam_G1 {s : ℝ} (h : s ≤ -(π / 3)) :
    n62_g_gam s = π * I + ((-(π / 3) - s : ℝ) : ℂ) * n62_g_d ∧ n62_g_dgam s = -n62_g_d := by
  simp only [n62_g_gam, n62_g_dgam, h, ite_true, and_self]

lemma n62_g_gam_G2 {s : ℝ} (h1 : -(π / 3) < s) (h2 : s ≤ 2 * π / 3) :
    n62_g_gam s = ((2 * π / 3 - s : ℝ) : ℂ) * I ∧ n62_g_dgam s = -I := by
  simp only [n62_g_gam, n62_g_dgam, not_le.2 h1, h2, ite_true, ite_false, and_self]

lemma n62_g_gam_G3 {s : ℝ} (h : 2 * π / 3 < s) :
    n62_g_gam s = ((s - 2 * π / 3 : ℝ) : ℂ) ∧ n62_g_dgam s = 1 := by
  have hpi := Real.pi_pos
  have h' : ¬ s ≤ -(π / 3) := by linarith
  simp only [n62_g_gam, n62_g_dgam, h', not_le.2 h, ite_false, and_self]

/-- Near the saddle: `γ(s) = w₀ − is`, `γ′(s) = −i` for `|s| ≤ π/6`, `w₀ = Log e^{2πi/3}`. -/
lemma n62_g_gam_near {s : ℝ} (hs : |s| ≤ π / 6) :
    n62_g_gam s = Complex.log (cexp (2 * π * I / 3)) - I * s ∧ n62_g_dgam s = -I := by
  have hpi := Real.pi_pos
  rw [abs_le] at hs
  obtain ⟨e1, e2⟩ := n62_g_gam_G2 (s := s) (by linarith) (by linarith)
  refine ⟨?_, e2⟩
  rw [e1, n51_gm_half_log]; push_cast; ring

/-! ### Continuity, measurability, position -/

lemma n62_g_gam_cont : Continuous n62_g_gam := by
  have hpi := Real.pi_pos
  unfold n62_g_gam
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const ?_) continuous_id continuous_const ?_
  all_goals
    intro s hs; rw [hs]
    (try split_ifs) <;> first | (exfalso; linarith) | (push_cast; ring_nf)

lemma n62_g_dgam_meas : Measurable n62_g_dgam := by
  unfold n62_g_dgam
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

lemma n62_g_dgam_norm (s : ℝ) : ‖n62_g_dgam s‖ = 1 := by
  unfold n62_g_dgam
  split_ifs <;> simp [n62_g_d_norm]

lemma n62_g_gam_im (s : ℝ) : 0 ≤ (n62_g_gam s).im := by
  have hpi := Real.pi_pos
  rcases le_or_gt s (-(π / 3)) with h | h
  · rw [(n62_g_gam_G1 h).1]
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      n62_g_d_im, n62_g_d_re, zero_mul]
    nlinarith
  rcases le_or_gt s (2 * π / 3) with h' | h'
  · rw [(n62_g_gam_G2 h h').1]; simp; linarith
  · rw [(n62_g_gam_G3 h').1]; simp

lemma n62_g_gam_re (s : ℝ) : (n62_g_gam s).re ≤ |s| := by
  have hpi := Real.pi_pos
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases le_or_gt s (-(π / 3)) with h | h
  · rw [(n62_g_gam_G1 h).1]
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
      n62_g_d_re, n62_g_d_im, zero_add, mul_one]
    nlinarith [abs_nonneg s]
  rcases le_or_gt s (2 * π / 3) with h' | h'
  · rw [(n62_g_gam_G2 h h').1]; simp
  · rw [(n62_g_gam_G3 h').1]; simp; linarith [le_abs_self s]

/-- Points of `Γ₁ ∪ Γ₂` have `Re w ≤ 0`. -/
lemma n62_g_gam_re_nonpos {s : ℝ} (h : s ≤ 2 * π / 3) : (n62_g_gam s).re ≤ 0 := by
  have hpi := Real.pi_pos
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases le_or_gt s (-(π / 3)) with h1 | h1
  · rw [(n62_g_gam_G1 h1).1]
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
      n62_g_d_re, n62_g_d_im, zero_add, mul_one]
    nlinarith
  · rw [(n62_g_gam_G2 h1 h).1]; simp

/-! ### The contour integral split into its pieces -/

/-- **The integral along `Γ`** as `−∫₀^∞ f(iπ + rd)d dr + segInt f (iπ) 0 + ∫₀^∞ f(r) dr`, for
`f` continuous on the closed upper half-plane with integrable rays. -/
theorem n62_g_split {f : ℂ → ℂ} (hc : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt f w)
    (h1 : IntegrableOn (fun r : ℝ ↦ f (π * I + r * n62_g_d) * n62_g_d) (Ioi 0))
    (h3 : IntegrableOn (fun r : ℝ ↦ f (0 + r * 1) * 1) (Ioi 0)) :
    Integrable (fun s : ℝ ↦ f (n62_g_gam s) * n62_g_dgam s) ∧
    ∫ s : ℝ, f (n62_g_gam s) * n62_g_dgam s =
      -(∫ r in Ioi (0 : ℝ), f (π * I + r * n62_g_d) * n62_g_d) + segInt f (π * I) 0 +
        ∫ r in Ioi (0 : ℝ), f (0 + r * 1) * 1 := by
  have hpi := Real.pi_pos
  set H : ℝ → ℂ := fun s ↦ f (n62_g_gam s) * n62_g_dgam s with hH
  set s₁ := -(π / 3) with hs₁
  set s₂ := 2 * π / 3 with hs₂
  have b1 : ∀ s, s ≤ s₁ → H s = f (π * I + ((s₁ - s : ℝ) : ℂ) * n62_g_d) * (-n62_g_d) :=
    fun s h ↦ by simp only [hH, (n62_g_gam_G1 h).1, (n62_g_gam_G1 h).2]; rfl
  have b2 : ∀ s, s₁ < s → s ≤ s₂ → H s = f (((s₂ - s : ℝ) : ℂ) * I) * (-I) := fun s h h' ↦ by
    simp only [hH, (n62_g_gam_G2 h h').1, (n62_g_gam_G2 h h').2]; rfl
  have b3 : ∀ s, s₂ < s → H s = f (((s - s₂ : ℝ) : ℂ)) := fun s h ↦ by
    simp only [hH, (n62_g_gam_G3 h).1, (n62_g_gam_G3 h).2, mul_one]; rfl
  -- the ray `Γ₁`
  have eL : ∀ r : ℝ, f (π * I + ((s₁ - (s₁ - r) : ℝ) : ℂ) * n62_g_d) * (-n62_g_d) =
      -(f (π * I + r * n62_g_d) * n62_g_d) := fun r ↦ by
    rw [show s₁ - (s₁ - r) = r by ring]; ring
  have iL : IntegrableOn H (Iic s₁) := by
    have : IntegrableOn (fun s : ℝ ↦ f (π * I + ((s₁ - s : ℝ) : ℂ) * n62_g_d) * (-n62_g_d))
        (Iic s₁) := by
      refine integrableOn_Iic_of_comp_sub ?_
      simp only [eL]; exact h1.neg
    exact this.congr_fun (fun s hs ↦ (b1 s hs).symm) measurableSet_Iic
  have jL : ∫ s in Iic s₁, H s = -∫ r in Ioi (0 : ℝ), f (π * I + r * n62_g_d) * n62_g_d := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun s hs ↦ b1 s hs),
      setIntegral_Iic_eq_comp_sub, ← integral_neg]
    simp only [eL]
  -- the ray `Γ₃`
  have eR : ∀ r : ℝ, f (((s₂ + r - s₂ : ℝ) : ℂ)) = f (0 + r * 1) * 1 := fun r ↦ by
    rw [show s₂ + r - s₂ = r by ring]; simp
  have iR : IntegrableOn H (Ioi s₂) := by
    have : IntegrableOn (fun s : ℝ ↦ f (((s - s₂ : ℝ) : ℂ))) (Ioi s₂) := by
      refine integrableOn_Ioi_of_comp_add ?_
      simp only [eR]; exact h3
    exact this.congr_fun (fun s hs ↦ (b3 s hs).symm) measurableSet_Ioi
  have jR : ∫ s in Ioi s₂, H s = ∫ r in Ioi (0 : ℝ), f (0 + r * 1) * 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ b3 s hs),
      setIntegral_Ioi_eq_comp_add]
    simp only [eR]
  -- the segment `Γ₂`
  have hk : ∀ s ∈ Icc s₁ s₂, ContinuousAt (fun s : ℝ ↦ f (((s₂ - s : ℝ) : ℂ) * I) * (-I)) s :=
    fun s hs ↦ (ContinuousAt.comp (f := fun s : ℝ ↦ ((s₂ - s : ℝ) : ℂ) * I)
      (hc _ (by simp; linarith [hs.2])) (by fun_prop)).mul continuousAt_const
  have hae : ∀ᵐ s ∂volume, s ∈ Ι s₁ s₂ → H s = f (((s₂ - s : ℝ) : ℂ) * I) * (-I) :=
    Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le (by linarith)] at hs; exact b2 s hs.1 hs.2
  have hki : IntervalIntegrable (fun s : ℝ ↦ f (((s₂ - s : ℝ) : ℂ) * I) * (-I)) volume s₁ s₂ := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ (hk s ?_).continuousWithinAt
    rwa [uIcc_of_le (by linarith)] at hs
  have I2 : IntervalIntegrable H volume s₁ s₂ := by
    refine hki.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le (by linarith)] at hs; exact (b2 s hs.1 hs.2).symm
  have J2 : ∫ s in s₁..s₂, H s = segInt f (π * I) 0 := by
    rw [intervalIntegral.integral_congr_ae hae, show s₂ = s₁ + π by simp only [s₁, s₂]; ring,
      n51_gc_piece (f := f) (a := π * I) (e := -I) _ fun σ ↦ ?_]
    · rw [show (π * I + (π : ℂ) * (-I)) = 0 by ring]
    · rw [show s₁ + π - (s₁ + σ) = π - σ by ring]; push_cast; ring_nf
  have h12 : s₁ ≤ s₂ := by simp only [s₁, s₂]; linarith
  have iM : IntegrableOn H (Ioi s₁) := by
    rw [← Ioc_union_Ioi_eq_Ioi h12]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).1 I2).union iR
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := s₁)]; exact iL.union iM
  · rw [← intervalIntegral.integral_Iic_add_Ioi iL iM,
      ← intervalIntegral.integral_interval_add_Ioi' I2 iR, jL, J2, jR]
    ring

end MockTheta.N62
