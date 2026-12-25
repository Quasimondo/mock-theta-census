module

public import MockTheta.LemmaP252a
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 2: the summand off the real axis

Bounds for `F(μ, h) = (h/2π)^{1/2}·e^{Ψ(μ)/h}·𝒢(μ, h)` for complex `μ` with `Re μ ≥ a > 0`:
`Re Ψ(x + iy) ≤ Ψ(x) + C_a·y²` (from `cos θ ≥ 1 − θ²/2` in the series of `Li₂`), and `F` is
holomorphic on `Re μ > 0`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213.P251

variable {w0 : ℝ}

/-! ### `Re Ψ` off the real axis -/

lemma norm_cexp_neg_lt {μ : ℂ} (hμ : 0 < μ.re) : ‖cexp (-μ)‖ < 1 := by
  rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)

/-- `Re Li₂(e^{−x−iy}) ≥ Li₂(e^{−x}) − (y²/2)·e^{−x}/(1 − e^{−x})`. -/
lemma re_Li2_ge {x : ℝ} (hx : 0 < x) (y : ℝ) :
    V189.Li2R (Real.exp (-x)) - y ^ 2 / 2 * (Real.exp (-x) / (1 - Real.exp (-x))) ≤
      (V210.Li2 (cexp (-(x + y * I)))).re := by
  set u := Real.exp (-x)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hz : ‖cexp (-(x + y * I))‖ < 1 := norm_cexp_neg_lt (by simpa using hx)
  have h1 := ((V210.summable_Li2 hz).hasSum.mapL Complex.reCLM)
  have h2 := (summable_Li2R hu0.le hu1.le).hasSum
  have h3 : HasSum (fun n : ℕ ↦ u ^ (n + 1)) (u / (1 - u)) := by
    have := (hasSum_geometric_of_lt_one hu0.le hu1).mul_left u
    convert this using 1
    · funext n; ring
    · field_simp
  have hterm : ∀ n : ℕ, u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - y ^ 2 / 2 * u ^ (n + 1) ≤
      Complex.reCLM (cexp (-(x + y * I)) ^ (n + 1) / ((n : ℂ) + 1) ^ 2) := fun n ↦ by
    have e1 : cexp (-(x + y * I)) ^ (n + 1) =
        cexp ((-(((n : ℝ) + 1) * x) : ℝ) + ((-(((n : ℝ) + 1) * y)) : ℝ) * I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : ((n : ℂ) + 1) ^ 2 = (((n : ℝ) + 1) ^ 2 : ℝ) := by push_cast; ring
    rw [Complex.reCLM_apply, e1, e2, Complex.div_ofReal_re, Complex.exp_re]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have hc := Real.one_sub_sq_div_two_le_cos (x := -(((n : ℝ) + 1) * y))
    have he : Real.exp (-(((n : ℝ) + 1) * x)) = u ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [he]
    have hn : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [le_div_iff₀ hn]
    have hup : 0 < u ^ (n + 1) := by positivity
    have : u ^ (n + 1) * (1 - (-(((n : ℝ) + 1) * y)) ^ 2 / 2) ≤
        u ^ (n + 1) * Real.cos (-(((n : ℝ) + 1) * y)) := mul_le_mul_of_nonneg_left hc hup.le
    have e3 : (u ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - y ^ 2 / 2 * u ^ (n + 1)) * ((n : ℝ) + 1) ^ 2 =
        u ^ (n + 1) - y ^ 2 / 2 * u ^ (n + 1) * ((n : ℝ) + 1) ^ 2 := by field_simp
    rw [e3]
    have e4 : u ^ (n + 1) * (1 - (-(((n : ℝ) + 1) * y)) ^ 2 / 2) =
        u ^ (n + 1) - y ^ 2 / 2 * u ^ (n + 1) * ((n : ℝ) + 1) ^ 2 := by ring
    linarith
  have := hasSum_le hterm (h2.sub (h3.mul_left (y ^ 2 / 2))) h1
  rw [← V189.Li2R_eq_tsum] at this
  simpa [V210.Li2] using this

/-- `Re Ψ(x + iy) ≤ Ψ(x) + y²/4 + (y²/2)·e^{−x}/(1 − e^{−x})`. -/
lemma re_PsiQ_le {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (PsiQ w0 (x + y * I)).re ≤
      PsiR w0 x + y ^ 2 / 4 + y ^ 2 / 2 * (Real.exp (-x) / (1 - Real.exp (-x))) := by
  have h := re_Li2_ge hx y
  have e : (PsiQ w0 (x + y * I)).re = x * ls w0 - (x ^ 2 - y ^ 2) / 4 + π ^ 2 / 6 -
      (V210.Li2 (cexp (-(x + y * I)))).re := by
    simp only [PsiQ, sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, div_re, pow_two,
      add_im, mul_im]
    norm_num
    ring
  rw [e, PsiR]
  linarith

/-! ### Holomorphy -/

lemma slit_one_sub {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ∈ slitPlane := by
  left
  have := Complex.re_le_norm x
  simp only [sub_re, one_re]; linarith

lemma differentiableAt_Li2_exp {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun z ↦ V210.Li2 (cexp (-z))) z :=
  (V189.hasDerivAt_Li2_series (norm_cexp_neg_lt hz)).differentiableAt.comp
    (f := fun z : ℂ ↦ cexp (-z)) z (by fun_prop)

lemma differentiableAt_PsiQ {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (PsiQ w0) z := by
  have := differentiableAt_Li2_exp hz
  unfold PsiQ; fun_prop

lemma differentiableAt_Gq {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (Gq h) z := by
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
    DifferentiableAt ℂ (Fq w0 h) z := by
  have := differentiableAt_PsiQ (w0 := w0) hz
  have := differentiableAt_Gq hh hz
  unfold Fq; fun_prop

/-- `z ↦ F(hz, h)`, the summand as a function of `m`. -/
def Fh (w0 h : ℝ) (z : ℂ) : ℂ := Fq w0 h (h * z)

lemma differentiableOn_Fh {h : ℝ} (hh : 0 < h) :
    DifferentiableOn ℂ (Fh w0 h) {z | 0 < z.re} := fun z hz ↦ by
  have hz' : 0 < ((h : ℂ) * z).re := by
    rw [re_ofReal_mul]; exact mul_pos hh hz
  exact ((differentiableAt_Fq hh hz').comp z (by fun_prop)).differentiableWithinAt

/-! ### Bounds off the axis -/

/-- `Ψ* = Ψ(μ*)`. -/
def Pst (w0 : ℝ) : ℝ := PsiR w0 (μs w0)

lemma PsiR_le_Pst (hw : 0 < w0) (hw1 : w0 < 1) {x : ℝ} (hx : 0 < x) : PsiR w0 x ≤ Pst w0 := by
  have := PsiR_le hw hw1 (v := x - μs w0) (by linarith)
  rw [add_sub_cancel] at this
  unfold Pst; nlinarith [sq_nonneg (x - μs w0)]

/-- The constant `1/4 + ½·e^{−a}/(1 − e^{−a})`. -/
def Ca (a : ℝ) : ℝ := 1 / 4 + 1 / 2 * (Real.exp (-a) / (1 - Real.exp (-a)))

lemma Ca_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ Ca a := by
  have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold Ca
  have : 0 ≤ Real.exp (-a) / (1 - Real.exp (-a)) := div_nonneg (Real.exp_pos _).le (by linarith)
  positivity

lemma ratio_le {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
  have h1 : Real.exp (-x) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h0 := Real.exp_pos (-x)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma re_PsiQ_le' (hw : 0 < w0) (hw1 : w0 < 1) {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : a ≤ z.re) :
    (PsiQ w0 z).re ≤ Pst w0 + z.im ^ 2 * Ca a := by
  have h := re_PsiQ_le (w0 := w0) (lt_of_lt_of_le ha hz) z.im
  rw [Complex.re_add_im] at h
  have h1 := PsiR_le_Pst hw hw1 (lt_of_lt_of_le ha hz)
  have h2 := ratio_le ha hz
  have h3 : z.im ^ 2 / 2 * (Real.exp (-z.re) / (1 - Real.exp (-z.re))) ≤
      z.im ^ 2 / 2 * (Real.exp (-a) / (1 - Real.exp (-a))) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold Ca
  nlinarith

lemma norm_Fq_le_complex (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {a : ℝ} (ha : 0 < a) (hha : h ≤ 4 * a) {z : ℂ} (hz : a ≤ z.re) (hy : z.im ^ 2 ≤ h) :
    ‖Fq w0 h z‖ ≤ CG a * Real.exp (Ca a) * Real.exp (Pst w0 / h) := by
  have hR : (h / (2 * π)) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]) (by norm_num)
  have hre : (PsiQ w0 z / h).re ≤ Pst w0 / h + Ca a := by
    rw [Complex.div_ofReal_re, div_le_iff₀ hh]
    have := re_PsiQ_le' hw hw1 ha hz
    have : z.im ^ 2 * Ca a ≤ h * Ca a := mul_le_mul_of_nonneg_right hy (Ca_nonneg ha)
    have e : (Pst w0 / h + Ca a) * h = Pst w0 + h * Ca a := by field_simp
    linarith
  rw [Fq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp]
  calc (h / (2 * π)) ^ (1 / 2 : ℝ) * Real.exp (PsiQ w0 z / h).re * ‖Gq h z‖
      ≤ 1 * Real.exp (Pst w0 / h + Ca a) * CG a := by
        gcongr
        exact norm_Gq_le hh hh1 ha hha hz
    _ = _ := by rw [Real.exp_add]; ring

/-! ### Derivatives: real versus complex, and Cauchy's estimate -/

lemma iteratedDeriv_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (n : ℕ) : ∀ x : ℝ, (x : ℂ) ∈ U →
      iteratedDeriv n (fun t : ℝ ↦ f t) x = iteratedDeriv n f x := by
  have ha : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hV : IsOpen {t : ℝ | (t : ℂ) ∈ U} := hU.preimage continuous_ofReal
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hev : iteratedDeriv n (fun t : ℝ ↦ f t) =ᶠ[𝓝 x] fun t ↦ iteratedDeriv n f t :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun t ht ↦ ih t ht
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hd : DifferentiableAt ℂ (iteratedDeriv n f) x := by
      rw [iteratedDeriv_eq_iterate]; exact ((ha.iterated_deriv n) x hx).differentiableAt
    exact hd.hasDerivAt.comp_ofReal.deriv

/-- The constant of the bound of `F(hz)` on the circles. -/
def KF (a : ℝ) : ℝ := CG (a / 2) * Real.exp (Ca (a / 2))

lemma KF_pos (a : ℝ) : 0 < KF a := mul_pos (CG_pos _) (Real.exp_pos _)

/-- **Cauchy's estimate** on the circle of radius `h^{−1/2}`:
`|∂^n F(hx)| ≤ n!·K·e^{Ψ*/h}·h^{n/2}` for `hx ≥ a ≥ 2√h`. -/
lemma norm_iteratedDeriv_Fh_le (hw : 0 < w0) (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {a : ℝ} (ha : 0 < a) (hsa : 2 * √h ≤ a) {x : ℝ} (hx : a ≤ h * x) (n : ℕ) :
    ‖iteratedDeriv n (Fh w0 h) x‖ ≤ n.factorial * (KF a * Real.exp (Pst w0 / h)) * √h ^ n := by
  set s := √h with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 hh
  have hss : s * s = h := Real.mul_self_sqrt hh.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1 |>.trans_eq' rfl
  set R := s⁻¹
  have hR : 0 < R := inv_pos.2 hs0
  have hhR : h * R = s := by rw [← hss, mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
  have hre : ∀ z ∈ Metric.closedBall (x : ℂ) R, a - s ≤ h * z.re := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - x)
    rw [sub_re, ofReal_re] at h1
    have : x - R ≤ z.re := by linarith [neg_abs_le (z.re - x)]
    nlinarith
  have hdiff : DiffContOnCl ℂ (Fh w0 h) (Metric.ball (x : ℂ) R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    refine (differentiableOn_Fh hh).mono fun z hz ↦ ?_
    have := hre z hz
    have : 0 < h * z.re := by linarith
    exact pos_of_mul_pos_right this hh.le
  have hC : ∀ z ∈ Metric.sphere (x : ℂ) R, ‖Fh w0 h z‖ ≤ KF a * Real.exp (Pst w0 / h) := by
    intro z hz
    have hz' := hre z (Metric.sphere_subset_closedBall hz)
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have him : |z.im| ≤ R := by
      have := Complex.abs_im_le_norm (z - x)
      rwa [sub_im, ofReal_im, sub_zero, hz] at this
    rw [Fh, KF, mul_assoc]
    refine (norm_Fq_le_complex (a := a / 2) hw hw1 hh hh1 (by linarith) ?_ ?_ ?_).trans_eq (by ring)
    · nlinarith
    · rw [re_ofReal_mul]; linarith
    · rw [im_ofReal_mul, mul_pow]
      have : z.im ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      calc h ^ 2 * z.im ^ 2 ≤ h ^ 2 * R ^ 2 := by gcongr
        _ = h := by rw [← mul_pow, hhR, sq, hss]
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff hC
  refine this.trans_eq ?_
  rw [inv_pow, div_inv_eq_mul]

end MockTheta.V213.P252
