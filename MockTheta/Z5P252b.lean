module

public import MockTheta.Z5P252a
import Mathlib.Tactic

/-!
# v213 Lemma P252 for general `A`, `B`, part 2: the summand off the real axis

As `MockTheta/LemmaP252b.lean` for general `A ≥ 0`, `B`: `Re Ψ(x + iy) ≤ Ψ(x) + C_a·y²`,
`C_a = A/2 + ½e^{−a}/(1 − e^{−a})`, holomorphy of `F` on `Re μ > 0`, and Cauchy's estimate for the
derivatives of `z ↦ F(hz, h)` on circles of radius `h^{−1/2}` (now inside `Re μ ≤ 2μ*`, where
`|e^{−Bμ}| ≤ e^{2|B|μ*}`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.Z5.P252

open MockTheta.V190 MockTheta.V213
open MockTheta.V213.P252 (norm_cexp_neg_lt re_Li2_ge slit_one_sub differentiableAt_Li2_exp
  ratio_le iteratedDeriv_ofReal)

variable (P : Prm)

/-- `Re Ψ(x + iy) ≤ Ψ(x) + Ay²/2 + (y²/2)·e^{−x}/(1 − e^{−x})`. -/
lemma re_PsiQ_le {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (PsiQ P (x + y * I)).re ≤
      PsiR P x + P.A * y ^ 2 / 2 + y ^ 2 / 2 * (Real.exp (-x) / (1 - Real.exp (-x))) := by
  have h := re_Li2_ge hx y
  have e : (PsiQ P (x + y * I)).re = x * ls P - P.A * (x ^ 2 - y ^ 2) / 2 + π ^ 2 / 6 -
      (V210.Li2 (cexp (-(x + y * I)))).re := by
    simp only [PsiQ, sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, div_re, pow_two,
      add_im, mul_im]
    norm_num
    ring
  rw [e, PsiR_eq]
  linarith

/-! ### Holomorphy -/

lemma differentiableAt_PsiQ {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (PsiQ P) z := by
  have := differentiableAt_Li2_exp hz
  unfold PsiQ; fun_prop

lemma differentiableAt_Gq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (Gq P h) z := by
  have hx := norm_cexp_neg_lt hz
  have h1 : DifferentiableAt ℂ (fun z ↦ Complex.log (1 - cexp (-z))) z :=
    (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - cexp (-z)) z).clog (slit_one_sub hx)
  have hτ : 0 < ((h : ℂ) / 2).re := by rw [Complex.div_ofNat_re, ofReal_re]; positivity
  have h2 : DifferentiableAt ℂ (fun z ↦ V210.logPoch (cexp (-z)) (h / 2)) z := by
    have := (V210.differentiableOn_logPoch hτ).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa using hx))
    exact this.comp (f := fun z : ℂ ↦ cexp (-z)) z (by fun_prop)
  have h3 := differentiableAt_Li2_exp hz
  unfold Gq
  fun_prop

lemma differentiableAt_Fq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (Fq P h) z := by
  have := differentiableAt_PsiQ P hz
  have := differentiableAt_Gq P hh hz
  unfold Fq; fun_prop

/-- `z ↦ F(hz, h)`, the summand as a function of `m`. -/
def Fh (h : ℝ) (z : ℂ) : ℂ := Fq P h (h * z)

lemma differentiableOn_Fh {h : ℝ} (hh : 0 < h) :
    DifferentiableOn ℂ (Fh P h) {z | 0 < z.re} := fun z hz ↦ by
  have hz' : 0 < ((h : ℂ) * z).re := by
    rw [re_ofReal_mul]; exact mul_pos hh hz
  exact ((differentiableAt_Fq P hh hz').comp z (by fun_prop)).differentiableWithinAt

/-! ### Bounds off the axis -/

/-- The constant `A/2 + ½·e^{−a}/(1 − e^{−a})`. -/
def Ca (a : ℝ) : ℝ := P.A / 2 + 1 / 2 * (Real.exp (-a) / (1 - Real.exp (-a)))

lemma Ca_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ Ca P a := by
  have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold Ca
  have : 0 ≤ Real.exp (-a) / (1 - Real.exp (-a)) := div_nonneg (Real.exp_pos _).le (by linarith)
  have := P.hA
  positivity

lemma re_PsiQ_le' {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a ≤ z.re) :
    (PsiQ P z).re ≤ Pst P + z.im ^ 2 * Ca P a := by
  have h := re_PsiQ_le P (lt_of_lt_of_le ha hz) z.im
  rw [Complex.re_add_im] at h
  have h1 := PsiR_le_Pst P (show 0 ≤ z.re by linarith)
  have h2 := ratio_le ha hz
  have h3 : z.im ^ 2 / 2 * (Real.exp (-z.re) / (1 - Real.exp (-z.re))) ≤
      z.im ^ 2 / 2 * (Real.exp (-a) / (1 - Real.exp (-a))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold Ca
  nlinarith

lemma norm_Fq_le_complex {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a) {z : ℂ} (hz : a ≤ z.re) (hz2 : z.re ≤ 2 * mu P)
    (hy : z.im ^ 2 ≤ h) :
    ‖Fq P h z‖ ≤ CG P a * Real.exp (Ca P a) * Real.exp (Pst P / h) := by
  have hR : (h / (2 * π)) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]) (by norm_num)
  have hre : (PsiQ P z / h).re ≤ Pst P / h + Ca P a := by
    rw [Complex.div_ofReal_re, div_le_iff₀ hh]
    have := re_PsiQ_le' P ha hz
    have : z.im ^ 2 * Ca P a ≤ h * Ca P a := mul_le_mul_of_nonneg_right hy (Ca_nonneg P ha)
    have e : (Pst P / h + Ca P a) * h = Pst P + h * Ca P a := by field_simp
    linarith
  rw [Fq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp]
  calc (h / (2 * π)) ^ (1 / 2 : ℝ) * Real.exp (PsiQ P z / h).re * ‖Gq P h z‖
      ≤ 1 * Real.exp (Pst P / h + Ca P a) * CG P a := by
        gcongr
        exact norm_Gq_le P hh hh1 ha hha hz hz2
    _ = _ := by rw [Real.exp_add]; ring

/-! ### Cauchy's estimate -/

/-- The constant of the bound of `F(hz)` on the circles. -/
def KF (a : ℝ) : ℝ := CG P (a / 2) * Real.exp (Ca P (a / 2))

lemma KF_pos (a : ℝ) : 0 < KF P a := mul_pos (CG_pos _ _) (Real.exp_pos _)

/-- **Cauchy's estimate** on the circle of radius `h^{−1/2}`:
`|∂^n F(hx)| ≤ n!·K·e^{Ψ*/h}·h^{n/2}` for `a ≥ 2√h`, `a ≤ hx`, `hx + √h ≤ 2μ*`. -/
lemma norm_iteratedDeriv_Fh_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {a : ℝ} (ha : 0 < a) (hsa : 2 * √h ≤ a) {x : ℝ} (hx : a ≤ h * x)
    (hxb : h * x + √h ≤ 2 * mu P) (n : ℕ) :
    ‖iteratedDeriv n (Fh P h) x‖ ≤ n.factorial * (KF P a * Real.exp (Pst P / h)) * √h ^ n := by
  set s := √h with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hh
  have hss : s * s = h := Real.mul_self_sqrt hh.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1 |>.trans_eq' rfl
  set R := s⁻¹
  have hR : 0 < R := inv_pos.2 hs0
  have hhR : h * R = s := by rw [← hss, mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
  have hre : ∀ z ∈ Metric.closedBall (x : ℂ) R, a - s ≤ h * z.re ∧ h * z.re ≤ h * x + s :=
    fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - x)
    rw [sub_re, ofReal_re] at h1
    have : x - R ≤ z.re := by linarith [neg_abs_le (z.re - x)]
    have : z.re ≤ x + R := by linarith [le_abs_self (z.re - x)]
    constructor <;> nlinarith
  have hdiff : DiffContOnCl ℂ (Fh P h) (Metric.ball (x : ℂ) R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    refine (differentiableOn_Fh P hh).mono fun z hz ↦ ?_
    have := (hre z hz).1
    have : 0 < h * z.re := by linarith
    exact pos_of_mul_pos_right this hh.le
  have hC : ∀ z ∈ Metric.sphere (x : ℂ) R, ‖Fh P h z‖ ≤ KF P a * Real.exp (Pst P / h) := by
    intro z hz
    have hz' := hre z (Metric.sphere_subset_closedBall hz)
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have him : |z.im| ≤ R := by
      have := Complex.abs_im_le_norm (z - x)
      rwa [sub_im, ofReal_im, sub_zero, hz] at this
    rw [Fh, KF, mul_assoc]
    refine (norm_Fq_le_complex (a := a / 2) P hh hh1 (by linarith) ?_ ?_ ?_ ?_).trans_eq
      (by ring)
    · nlinarith
    · rw [re_ofReal_mul]; linarith [hz'.1]
    · rw [re_ofReal_mul]; linarith [hz'.2]
    · rw [im_ofReal_mul, mul_pow]
      have : z.im ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      calc h ^ 2 * z.im ^ 2 ≤ h ^ 2 * R ^ 2 := by gcongr
        _ = h := by rw [← mul_pow, hhR, sq, hss]
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff hC
  refine this.trans_eq ?_
  rw [inv_pow, div_inv_eq_mul]

end MockTheta.Z5.P252
