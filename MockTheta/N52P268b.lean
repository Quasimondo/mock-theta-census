module

public import MockTheta.N52P268a
public import MockTheta.Clausen
public import QSeries.Analytic.ConvExp
public import QSeries.Analytic.ParamHolo
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# v218 Lemma P268 (b): the dual factor, and the whole Lemma P268

On the strip `D_φ` between the lines `e^{iφ}ℝ` and `2π + e^{iφ}ℝ` the line `û + e^{iφ}ℝ` keeps a
positive distance from `2πℤ`, so `ρ̂(e^{iû}, re^{iφ})` is continuous and bounded in `r`
(Lemma P268 (c)) and holomorphic in `û`. The convolution exponential along the ray is that of the
rotated kernel `e^{iφ}ρ̂(e^{iû}, e^{iφ}s)` (`n52_rot_convExp_eq`), so
`𝔅_φ = exp(∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂ ds)` on `D_φ` (`QSeries.Analytic.laplace_convExp`), and `𝔅_φ`
is holomorphic there (a parametric integral, `QSeries.Analytic.ParamHolo`). For `Im û > 0`
Lemma P268 (a) with `K = {k ≤ 0}` (`n52_rot_main`, `k₀ = 0`) and Lemma P238 (a) of v210 give
`(z̃₀; p)_∞ = (z; Q)_∞(1 − z)^{−1/2}e^{Li₂(z)/(2τ)}𝔅_φ(û)`, `p = e^{−2π²/τ}`, `Q = e^{−2τ}`; both
sides are holomorphic on the convex set `D_φ`, so the identity theorem extends it to `D_φ`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N52

open MockTheta.V210 MockTheta.N48

/-! ### `ρ̂` on a line that avoids `2πℤ` -/

lemma n52_rot_good_line {ℓ φ : ℝ} {u : ℂ} (hL : n48_fLine ℓ φ u) (n : ℕ) (r : ℝ) :
    n52_rot_good ℓ u n ((r : ℂ) * cexp (φ * I)) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have := hL (n52_rot_ar n * r) k
    rw [n52_rot_a_eq]; convert this using 4; push_cast; ring
  · have := hL (-(n52_rot_ar n * r)) k
    rw [n52_rot_a_eq]; convert this using 4; push_cast; ring

/-- `gy` is continuous at points away from `2πℤ`. -/
lemma n52_rot_gy_contAt {ℓ : ℝ} (hℓ : 0 < ℓ) {ζ : ℂ} (h : ∀ k : ℤ, ℓ ≤ ‖ζ - 2 * π * k‖) :
    DifferentiableAt ℂ gy ζ :=
  (hasDerivAt_gy (n52_rot_one_sub_ne hℓ h)).differentiableAt

lemma n52_rot_term_contAt {ℓ : ℝ} (hℓ : 0 < ℓ) {u s : ℂ} {n : ℕ}
    (h : n52_rot_good ℓ u n s) : ContinuousAt (fun s ↦ rhoTerm (cexp (I * u)) s n) s := by
  have e : (fun s ↦ rhoTerm (cexp (I * u)) s n) = fun s ↦ 1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) *
      (gy (u + n52_rot_a n * s) + gy (u + -n52_rot_a n * s)) := by
    funext s; rw [rhoTerm_eq]; rfl
  rw [e]
  have c1 : ContinuousAt (fun s ↦ gy (u + n52_rot_a n * s)) s :=
    (n52_rot_gy_contAt hℓ h.1).continuousAt.comp (f := fun s ↦ u + n52_rot_a n * s)
      (by fun_prop)
  have c2 : ContinuousAt (fun s ↦ gy (u + -n52_rot_a n * s)) s :=
    (n52_rot_gy_contAt hℓ h.2).continuousAt.comp (f := fun s ↦ u + -n52_rot_a n * s)
      (by fun_prop)
  exact continuousAt_const.mul (c1.add c2)

lemma n52_rot_summable_B {ℓ : ℝ} : Summable fun n : ℕ ↦ n52_rot_B ℓ n := by
  have := summable_inv_sq.mul_left ((1 + 1 / n48_fm ℓ) / π ^ 2)
  refine this.congr fun n ↦ ?_
  simp only [n52_rot_B]; field_simp

/-- `r ↦ ρ̂(e^{iû}, re^{iφ})` is continuous on `ℝ` when the line `û + e^{iφ}ℝ` avoids `2πℤ`. -/
lemma n52_rot_cont_line {ℓ φ : ℝ} (hℓ : 0 < ℓ) {u : ℂ} (hL : n48_fLine ℓ φ u) :
    Continuous fun r : ℝ ↦ rhoHat (cexp (I * u)) ((r : ℂ) * cexp (φ * I)) := by
  refine continuous_tsum (u := fun n ↦ n52_rot_B ℓ n) (fun n ↦ ?_) n52_rot_summable_B
    fun n r ↦ n52_rot_term_le hℓ (n52_rot_good_line hL n r)
  refine continuous_iff_continuousAt.2 fun r ↦ ?_
  exact (n52_rot_term_contAt hℓ (n52_rot_good_line hL n r)).comp
    (f := fun r : ℝ ↦ (r : ℂ) * cexp (φ * I)) (by fun_prop)

/-! ### The convolution exponential along the ray -/

/-- The rotated kernel `e·ρ̂(e^{iû}, es)`. -/
def n52_rot_Kr (e : ℂ) (p : ℂ × ℂ) : ℂ := e * rhoP (p.1, e * p.2)

lemma n52_rot_convPow_eq (e : ℂ) (n : ℕ) (u s : ℂ) :
    QSeries.Analytic.convPow (n52_rot_Kr e) n (u, s) = e * convP n (u, e * s) := by
  induction n generalizing s with
  | zero => simp [QSeries.Analytic.convPow, n52_rot_Kr, convP_zero]
  | succ n ih =>
    rw [convP_succ]
    simp only [QSeries.Analytic.convPow, QSeries.Analytic.segConv,
      QSeries.Analytic.segConvIntegrand, V210.segConv, convG, ih, n52_rot_Kr]
    have h : ∀ t : ℝ, e * rhoP (u, e * ((t : ℂ) * s)) * (e * convP n (u, e * ((1 - (t : ℂ)) * s)))
        = (e * e) * (rhoP (u, (t : ℂ) * (e * s)) * convP n (u, (1 - (t : ℂ)) * (e * s))) := by
      intro t
      rw [show e * ((t : ℂ) * s) = (t : ℂ) * (e * s) by ring,
        show e * ((1 - (t : ℂ)) * s) = (1 - (t : ℂ)) * (e * s) by ring]
      ring
    simp_rw [h, intervalIntegral.integral_const_mul]
    ring

lemma n52_rot_convExp_eq (e : ℂ) (u s : ℂ) :
    QSeries.Analytic.convExp (n52_rot_Kr e) (u, s) = e * Econv (u, e * s) := by
  simp only [QSeries.Analytic.convExp, Econv, n52_rot_convPow_eq]
  rw [← tsum_mul_left]
  congr 1; funext n; ring

/-- `𝔅_φ = exp(∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂ ds)` when the line `û + e^{iφ}ℝ` avoids `2πℤ`
(Lemma P239 (b) of v210 along the ray). -/
theorem n52_rot_B_eq_exp {ρ φ ℓ : ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ) {u : ℂ}
    (hL : n48_fLine ℓ φ u) :
    n48_fB (ρ * cexp (φ * I)) φ u = cexp (n52_rot_Lray (ρ * cexp (φ * I)) φ u) := by
  set e := cexp (φ * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set ξ : ℂ := ((1 / ρ : ℝ) : ℂ) with hξ
  have hξre : 0 < ξ.re := by rw [hξ, ofReal_re]; positivity
  have hexp : ∀ r : ℝ, cexp (-((r : ℂ) * e) / (ρ * e)) = cexp (-ξ * r) := fun r ↦ by
    congr 1; rw [hξ]; push_cast; field_simp
  have hK : ∀ x : ℝ, n52_rot_Kr e (u, (x : ℂ)) =
      e * rhoHat (cexp (I * u)) ((x : ℂ) * cexp (φ * I)) := fun x ↦ by
    change e * rhoHat (cexp (I * u)) (e * x) = _
    rw [mul_comm e (x : ℂ)]
  have hcont : Continuous fun x : ℝ ↦ n52_rot_Kr e (u, (x : ℂ)) := by
    simp_rw [hK]
    exact continuous_const.mul (n52_rot_cont_line hℓ hL)
  have hbd : ∀ x : ℝ, ‖n52_rot_Kr e (u, (x : ℂ))‖ ≤ n48_fcl ℓ := fun x ↦ by
    rw [hK, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact n48_frho_le hℓ hL x
  have hlap := QSeries.Analytic.laplace_convExp hcont hbd hξre
  rw [n48_fB]
  have e1 : ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / (ρ * e)) * Econv (u, (r : ℂ) * e) * e =
      ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * QSeries.Analytic.convExp (n52_rot_Kr e) (u, (x : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [n52_rot_convExp_eq, hexp, mul_comm e (r : ℂ)]
    ring
  have e2 : ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * n52_rot_Kr e (u, (x : ℂ)) =
      n52_rot_Lray (ρ * e) φ u := by
    rw [n52_rot_Lray]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [hK, ← hexp]
    ring
  rw [e1, hlap, e2]
  ring

/-! ### Holomorphy in `û` -/

/-- `U_ℓ = {û : sin φ·A(û) > ℓ, sin φ·(2π − A(û)) > ℓ}`, an open subset of the strip `D_φ`. -/
def n52_rot_U (φ ℓ : ℝ) : Set ℂ :=
  {u | ℓ < Real.sin φ * n52_rot_A φ u ∧ ℓ < Real.sin φ * (2 * π - n52_rot_A φ u)}

lemma n52_rot_continuous_A (φ : ℝ) : Continuous (n52_rot_A φ) := by
  unfold n52_rot_A; fun_prop

lemma n52_rot_isOpen_U (φ ℓ : ℝ) : IsOpen (n52_rot_U φ ℓ) := by
  have h := n52_rot_continuous_A φ
  exact (isOpen_lt continuous_const (continuous_const.mul h)).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_const.sub h)))

lemma n52_rot_line_of_U {φ ℓ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} (hu : u ∈ n52_rot_U φ ℓ) :
    n48_fLine ℓ φ u := by
  intro x k
  have hpi := Real.pi_pos
  have h := n52_rot_dist hs (u + x * cexp (φ * I)) k
  have hA : n52_rot_A φ (u + x * cexp (φ * I)) = n52_rot_A φ u := by
    have := n52_rot_A_add hs.ne' u 0 x
    simpa using this
  rw [hA] at h
  refine le_trans ?_ h
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have h1 : n52_rot_A φ u ≤ |n52_rot_A φ u - 2 * π * k| := by
      refine le_trans ?_ (le_abs_self _); nlinarith
    nlinarith [hu.1]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 2 * π - n52_rot_A φ u ≤ |n52_rot_A φ u - 2 * π * k| := by
      refine le_trans ?_ (neg_le_abs _); nlinarith
    nlinarith [hu.2]

/-- The Laplace integral along the ray is holomorphic in `û` on `U_ℓ`. -/
theorem n52_rot_Lray_diff {ρ φ ℓ : ℝ} (hρ : 0 < ρ) (hs : 0 < Real.sin φ) (hℓ : 0 < ℓ) :
    DifferentiableOn ℂ (n52_rot_Lray (ρ * cexp (φ * I)) φ) (n52_rot_U φ ℓ) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set e := cexp (φ * I) with he
  set U := n52_rot_U φ ℓ
  have hU := n52_rot_isOpen_U φ ℓ
  set g : ℂ → ℝ → ℂ := fun u r ↦ cexp (-((r : ℂ) * e) / τ) * rhoHat (cexp (I * u)) (r * e) * e
  set F : ℂ → ℝ → ℂ := fun u r ↦ (Ioi (0 : ℝ)).indicator (g u) r
  have hrho : ∀ r : ℝ, DifferentiableOn ℂ (fun u ↦ rhoHat (cexp (I * u)) ((r : ℂ) * e)) U := by
    intro r
    refine differentiableOn_tsum_of_summable_norm (u := fun n ↦ n52_rot_B ℓ n)
      n52_rot_summable_B (fun n ↦ ?_) hU fun n u hu ↦
        n52_rot_term_le hℓ (n52_rot_good_line (n52_rot_line_of_U hs hu) n r)
    intro u hu
    have hg := n52_rot_good_line (n52_rot_line_of_U hs hu) n r
    have e1 : (fun u ↦ rhoTerm (cexp (I * u)) ((r : ℂ) * e) n) = fun u ↦
        1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) * (gy (u + n52_rot_a n * ((r : ℂ) * e)) +
          gy (u + -n52_rot_a n * ((r : ℂ) * e))) := by
      funext u; rw [rhoTerm_eq]; rfl
    rw [e1]
    have d1 : DifferentiableAt ℂ (fun u ↦ gy (u + n52_rot_a n * ((r : ℂ) * e))) u :=
      (n52_rot_gy_contAt hℓ hg.1).comp (f := fun u ↦ u + n52_rot_a n * ((r : ℂ) * e)) u
        (by fun_prop)
    have d2 : DifferentiableAt ℂ (fun u ↦ gy (u + -n52_rot_a n * ((r : ℂ) * e))) u :=
      (n52_rot_gy_contAt hℓ hg.2).comp (f := fun u ↦ u + -n52_rot_a n * ((r : ℂ) * e)) u
        (by fun_prop)
    exact ((differentiableAt_const _).mul (d1.add d2)).differentiableWithinAt
  have hd : ∀ r : ℝ, DifferentiableOn ℂ (fun u ↦ F u r) U := by
    intro r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have e1 : (fun u ↦ F u r) = fun u ↦ g u r := funext fun u ↦ indicator_of_mem hr _
      rw [e1]
      exact (differentiableOn_const _).mul (hrho r) |>.mul (differentiableOn_const _)
    · have e1 : (fun u ↦ F u r) = fun _ ↦ 0 := funext fun u ↦ indicator_of_notMem hr _
      rw [e1]; exact differentiableOn_const _
  have hnexp : ∀ r : ℝ, ‖cexp (-((r : ℂ) * e) / τ)‖ = Real.exp (-(1 / ρ * r)) := fun r ↦ by
    rw [show ((r : ℂ) * e) = ((0 : ℝ) : ℂ) + r * e by simp, hτ, n52_rot_norm_exp hρ]
    congr 1; ring
  have hmeas : ∀ u ∈ U, AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) := by
    intro u hu
    have hc : Continuous (g u) := by
      have := n52_rot_cont_line hℓ (n52_rot_line_of_U hs hu)
      exact ((by fun_prop : Continuous fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ)).mul this).mul
        continuous_const
    exact hc.aestronglyMeasurable.indicator measurableSet_Ioi
  have hb : ∀ u ∈ U, ∃ r > 0, ∃ G : ℝ → ℝ, Integrable G (volume.restrict (Ioi 0)) ∧
      ∀ y ∈ ball u r, ∀ t, ‖F y t‖ ≤ G t := by
    intro u hu
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU u hu
    refine ⟨ε, hε, fun t ↦ n48_fcl ℓ * (t ^ 0 * Real.exp (-(1 / ρ) * t)),
      (integrableOn_pow_exp 0 (by positivity)).const_mul _, fun y hy t ↦ ?_⟩
    have hc0 : 0 ≤ n48_fcl ℓ := (n48_fP268_c hℓ).1
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [F, indicator_of_mem ht, g]
      rw [norm_mul, norm_mul, hnexp, he, Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero,
        one_mul, mul_comm, neg_mul]
      exact mul_le_mul_of_nonneg_right
        (n48_frho_le hℓ (n52_rot_line_of_U hs (hεU hy)) t) (Real.exp_pos _).le
    · simp only [F, indicator_of_notMem ht, norm_zero]
      positivity
  have hdiff := QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex hU hmeas
    hd hb
  refine hdiff.congr fun u _ ↦ ?_
  rw [n52_rot_Lray]
  exact (setIntegral_congr_fun measurableSet_Ioi fun r (hr : r ∈ Ioi (0 : ℝ)) ↦
    indicator_of_mem hr (g u)).symm

/-! ### The strip `D_φ` -/

/-- `D_φ = {û : 0 < Re û < 2π, Im(ûe^{−iφ}) < 0 < Im((û − 2π)e^{−iφ})}`. -/
def n52_rot_Dphi (φ : ℝ) : Set ℂ :=
  {u | 0 < u.re ∧ u.re < 2 * π ∧ (u * cexp (-(φ * I))).im < 0 ∧
    0 < ((u - 2 * π) * cexp (-(φ * I))).im}

lemma n52_rot_im_rot {φ : ℝ} (hs : Real.sin φ ≠ 0) (u : ℂ) :
    (u * cexp (-(φ * I))).im = -(Real.sin φ * n52_rot_A φ u) := by
  rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    n52_rot_A]
  field_simp; ring

lemma n52_rot_Dphi_eq {φ : ℝ} (hs : 0 < Real.sin φ) : n52_rot_Dphi φ =
    {u | 0 < u.re ∧ u.re < 2 * π ∧ 0 < n52_rot_A φ u ∧ n52_rot_A φ u < 2 * π} := by
  ext u
  have h2 : (u - 2 * π) = u - 2 * π * ((1 : ℤ) : ℂ) := by push_cast; ring
  simp only [n52_rot_Dphi, mem_ofPred_eq, n52_rot_im_rot hs.ne', h2, n52_rot_A_sub_int]
  push_cast
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, by nlinarith, by nlinarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, b, by nlinarith, by nlinarith⟩

lemma n52_rot_isLinear_A (φ : ℝ) : IsLinearMap ℝ (n52_rot_A φ) :=
  ⟨fun x y ↦ by simp only [n52_rot_A, add_re, add_im]; ring,
    fun c x ↦ by simp only [n52_rot_A, smul_re, smul_im, smul_eq_mul]; ring⟩

lemma n52_rot_Dphi_open_convex {φ : ℝ} (hs : 0 < Real.sin φ) :
    IsOpen (n52_rot_Dphi φ) ∧ Convex ℝ (n52_rot_Dphi φ) := by
  rw [n52_rot_Dphi_eq hs]
  have hA := n52_rot_continuous_A φ
  have e : {u : ℂ | 0 < u.re ∧ u.re < 2 * π ∧ 0 < n52_rot_A φ u ∧ n52_rot_A φ u < 2 * π} =
      {u : ℂ | 0 < u.re} ∩ {u | u.re < 2 * π} ∩ {u | 0 < n52_rot_A φ u} ∩
        {u | n52_rot_A φ u < 2 * π} := by
    ext u; simp [and_assoc]
  rw [e]
  refine ⟨?_, ?_⟩
  · exact (((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt continuous_const hA)).inter
      (isOpen_lt hA continuous_const)
  · exact (((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear _)).inter
      (convex_halfSpace_gt (n52_rot_isLinear_A φ) 0)).inter
      (convex_halfSpace_lt (n52_rot_isLinear_A φ) _)

lemma n52_rot_U_of_Dphi {φ : ℝ} (hs : 0 < Real.sin φ) {u : ℂ} (hu : u ∈ n52_rot_Dphi φ) :
    ∃ ℓ > 0, u ∈ n52_rot_U φ ℓ := by
  rw [n52_rot_Dphi_eq hs] at hu
  obtain ⟨-, -, h1, h2⟩ := hu
  refine ⟨min (Real.sin φ * n52_rot_A φ u) (Real.sin φ * (2 * π - n52_rot_A φ u)) / 2, ?_,
    ?_, ?_⟩
  · have : 0 < 2 * π - n52_rot_A φ u := by linarith
    positivity
  · have := min_le_left (Real.sin φ * n52_rot_A φ u) (Real.sin φ * (2 * π - n52_rot_A φ u))
    have : 0 < Real.sin φ * n52_rot_A φ u := by positivity
    linarith
  · have := min_le_right (Real.sin φ * n52_rot_A φ u) (Real.sin φ * (2 * π - n52_rot_A φ u))
    have : 0 < Real.sin φ * (2 * π - n52_rot_A φ u) := mul_pos hs (by linarith)
    linarith

/-- `1 − e^{iû}` is in the slit plane for `0 < Re û < 2π`. -/
lemma n52_rot_slit {u : ℂ} (h0 : 0 < u.re) (h2 : u.re < 2 * π) :
    1 - cexp (I * u) ∈ slitPlane := by
  have hpi := Real.pi_pos
  rw [mem_slitPlane_iff]
  have hre : (1 - cexp (I * u)).re = 1 - Real.exp (-u.im) * Real.cos u.re := by
    simp [Complex.exp_re]
  have him : (1 - cexp (I * u)).im = -(Real.exp (-u.im) * Real.sin u.re) := by
    simp [Complex.exp_im]
  rcases lt_trichotomy u.re π with h | h | h
  · right; rw [him]
    have := Real.sin_pos_of_pos_of_lt_pi h0 h
    have := Real.exp_pos (-u.im)
    exact neg_ne_zero.2 (by positivity)
  · left; rw [hre, h, Real.cos_pi]
    have := Real.exp_pos (-u.im)
    linarith
  · right; rw [him]
    have h3 : Real.sin u.re < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := u.re - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have := Real.exp_pos (-u.im)
    exact neg_ne_zero.2 (mul_neg_of_pos_of_neg this h3).ne

/-- `𝔅_φ` is holomorphic on `D_φ`. -/
theorem n52_rot_B_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hs : 0 < Real.sin φ) :
    DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) φ) (n52_rot_Dphi φ) := by
  intro u hu
  obtain ⟨ℓ, hℓ, huU⟩ := n52_rot_U_of_Dphi hs hu
  have hU := n52_rot_isOpen_U φ ℓ
  have hd := (n52_rot_Lray_diff hρ hs hℓ).differentiableAt (hU.mem_nhds huU)
  have heq : (fun v ↦ cexp (n52_rot_Lray (ρ * cexp (φ * I)) φ v)) =ᶠ[𝓝 u]
      n48_fB (ρ * cexp (φ * I)) φ := by
    filter_upwards [hU.mem_nhds huU] with v hv
    exact (n52_rot_B_eq_exp hρ hℓ (n52_rot_line_of_U hs hv)).symm
  exact (hd.cexp.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-! ### Lemma P268 (b) -/

/-- The right side `(z; Q)_∞(1 − z)^{−1/2}e^{Li₂(z)/(2τ)}𝔅_φ(û)`. -/
def n52_rot_rhs (τ : ℂ) (φ : ℝ) (u : ℂ) : ℂ :=
  qPochhammerInf (cexp (I * u)) (cexp (-2 * τ)) * (1 - cexp (I * u)) ^ (-1 / 2 : ℂ) *
    cexp (MockTheta.V189.Li2c (cexp (I * u)) / (2 * τ)) * n48_fB τ φ u

lemma n52_rot_tau_re {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) :
    0 < ((ρ : ℂ) * cexp (φ * I)).re := by
  rw [show (ρ : ℂ) * cexp (φ * I) = ((ρ * Real.cos φ : ℝ) : ℂ) +
    ((ρ * Real.sin φ : ℝ) : ℂ) * I by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_mul,
    add_zero]
  positivity

/-- The formula for `Im û > 0`. -/
lemma n52_rot_formula_upper {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : u ∈ n52_rot_Dphi φ) (him : 0 < u.im) :
    qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) u 0) (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I))))
      = n52_rot_rhs (ρ * cexp (φ * I)) φ u := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hτre : 0 < τ.re := n52_rot_tau_re hρ (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩)
  have hD := hu
  rw [n52_rot_Dphi_eq hs] at hD
  obtain ⟨-, -, hA1, hA2⟩ := hD
  have hb1 : 0 < n52_rot_A φ u - 2 * π * ((0 : ℤ) : ℝ) := by simpa using hA1
  have hb2 : n52_rot_A φ u - 2 * π * ((0 : ℤ) : ℝ) < 2 * π := by simpa using hA2
  obtain ⟨hw, hp, hsum⟩ := n52_rot_main hρ hφ0 hφ1 him hb1 hb2
  set w := n52_rot_zt τ u 0
  set p := cexp (-(2 * π ^ 2) / τ)
  set z := cexp (I * u) with hz_def
  have hz : ‖z‖ < 1 := by
    rw [hz_def, norm_cexp_I_mul]
    calc Real.exp (-u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hz1 : 1 - z ≠ 0 := fun h ↦ by
    have := congrArg norm (sub_eq_zero.1 h); rw [norm_one] at this; linarith
  -- the dual product
  have hwp : ∀ j : ℕ, 1 - w * p ^ j ≠ 0 := fun j h ↦ by
    have h1 : ‖w * p ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖w‖ * ‖p‖ ^ j ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp.le) (norm_nonneg _)
        _ < 1 := by linarith
    rw [show w * p ^ j = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hP1 : HasProd (fun j : ℕ ↦ 1 - w * p ^ j)
      (cexp (n52_rot_Lray τ φ u - n52_rot_Lreal τ u)) := by
    have := hsum.cexp
    refine this.congr_fun ?_
    intro j
    simp only [Function.comp]
    rw [Complex.exp_log (hwp j)]
  have hdual := (QSeries.Analytic.hasProd_qPochhammerInf (q := p) w hp).unique hP1
  -- the product `(z; Q)_∞`
  have hQ := norm_q_lt hτre
  have hpoch := (QSeries.Analytic.hasProd_qPochhammerInf (q := cexp (-2 * τ)) z hQ).unique
    (hasProd_poch hz hτre)
  have hlog := logPoch_eq hz hτre
  -- `𝔅_φ`
  obtain ⟨ℓ, hℓ, huU⟩ := n52_rot_U_of_Dphi hs hu
  have hB := n52_rot_B_eq_exp hρ hℓ (n52_rot_line_of_U hs huU)
  have hLi : MockTheta.V189.Li2c z = Li2 z := MockTheta.V189.Li2c_eq_Li2 hz.le (fun h ↦ by
    rw [h, norm_one] at hz; exact lt_irrefl _ hz)
  rw [n52_rot_rhs, ← hz_def, hdual, hpoch, hlog, hLi, hB, cpow_def_of_ne_zero hz1,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [n52_rot_Lreal]
  ring

lemma n52_rot_rhs_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    DifferentiableOn ℂ (n52_rot_rhs (ρ * cexp (φ * I)) φ) (n52_rot_Dphi φ) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hQ := norm_q_lt (n52_rot_tau_re hρ hc)
  obtain ⟨hDo, -⟩ := n52_rot_Dphi_open_convex hs
  intro u hu
  have h0 : 0 < u.re := hu.1
  have h2 : u.re < 2 * π := hu.2.1
  have d1 : DifferentiableAt ℂ (fun u ↦ qPochhammerInf (cexp (I * u))
      (cexp (-2 * ((ρ : ℂ) * cexp (φ * I))))) u :=
    DifferentiableAt.comp (g := fun a ↦ qPochhammerInf a (cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))))
      u ((QSeries.Analytic.differentiable_qPochhammerInf hQ) (cexp (I * u)))
      (by fun_prop : DifferentiableAt ℂ (fun u ↦ cexp (I * u)) u)
  have d2 : DifferentiableAt ℂ (fun u ↦ (1 - cexp (I * u)) ^ (-1 / 2 : ℂ)) u :=
    DifferentiableAt.cpow (f := fun u ↦ 1 - cexp (I * u)) (by fun_prop)
      (differentiableAt_const _) (n52_rot_slit h0 h2)
  have hmem : cexp (I * u) ∈ MockTheta.V189.Uslit := n52_rot_slit h0 h2
  have d3 : DifferentiableAt ℂ (fun u ↦ cexp (MockTheta.V189.Li2c (cexp (I * u)) /
      (2 * ((ρ : ℂ) * cexp (φ * I))))) u :=
    (((MockTheta.V189.hasDerivAt_Li2c hmem).differentiableAt.comp u
      (by fun_prop : DifferentiableAt ℂ (fun u ↦ cexp (I * u)) u)).div_const _).cexp
  have d4 : DifferentiableAt ℂ (n48_fB (ρ * cexp (φ * I)) φ) u :=
    (n52_rot_B_diff hρ hs u hu).differentiableAt (hDo.mem_nhds hu)
  exact (((d1.mul d2).mul d3).mul d4).differentiableWithinAt

/-- **Lemma P268 (b)** of v218: the dual factor on `D_φ`.

[formalises: v218 Lemma P268 (b)]

Scope: `τ = ρe^{iφ}` with `ρ > 0`, `0 < φ < π/2`, `z = e^{iû}`, `Q = e^{−2τ}` (as in v210),
`z̃_k = e^{−π(û − 2πk)/τ}` (`n52_rot_zt`), `D_φ` as in the text (`n52_rot_Dphi`). `𝔅_φ = n48_fB`
(the Bochner integral over `r > 0` of `e^{−re^{iφ}/τ}E(û, re^{iφ})e^{iφ}`, `E = V210.Econv`);
"analytic" is complex-differentiable on the open set `D_φ`. The dual product `Π_{k≤0}(1 − z̃_k)`
is `(z̃₀; p)_∞` with `p = e^{−2π²/τ}` (first conjunct: the product over `k = −j`, `j ≥ 0`,
converges to it), and `(z; Q)_∞` is `qPochhammerInf` (RogersRamanujan), the infinite product for
every `z` (for `|z| < 1` it is `e^{−logPoch}` of Lemma P238 (a) of v210). `Li₂` is the principal
branch on `ℂ ∖ [1, ∞)` (`V189.Li2c`), `(1 − z)^{−1/2}` the principal power. The formula is stated
in the product form `(z̃₀; p)_∞ = (z; Q)_∞(1 − z)^{−1/2}e^{Li₂(z)/(2τ)}𝔅_φ(û)`, which holds on all
of `D_φ` (also at the zeros of `(z; Q)_∞`, where both sides vanish); the text's quotient form is
the last conjunct, where `(z; Q)_∞ ≠ 0`. -/
theorem n52_rot_P268_b {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) φ) (n52_rot_Dphi φ) ∧
    ∀ u ∈ n52_rot_Dphi φ,
      HasProd (fun j : ℕ ↦ 1 - n52_rot_zt (ρ * cexp (φ * I)) u (-j))
        (qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) u 0)
          (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I))))) ∧
      qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) u 0)
          (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
        qPochhammerInf (cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) *
          (1 - cexp (I * u)) ^ (-1 / 2 : ℂ) *
          cexp (MockTheta.V189.Li2c (cexp (I * u)) / (2 * (ρ * cexp (φ * I)))) *
          n48_fB (ρ * cexp (φ * I)) φ u ∧
      (qPochhammerInf (cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
        qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) u 0)
            (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) /
          qPochhammerInf (cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) =
        (1 - cexp (I * u)) ^ (-1 / 2 : ℂ) *
          cexp (MockTheta.V189.Li2c (cexp (I * u)) / (2 * (ρ * cexp (φ * I)))) *
          n48_fB (ρ * cexp (φ * I)) φ u) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hp : ‖p‖ < 1 := n52_rot_norm_p hρ hc
  obtain ⟨hDo, hDc⟩ := n52_rot_Dphi_open_convex hs
  -- the identity theorem
  set L : ℂ → ℂ := fun u ↦ qPochhammerInf (n52_rot_zt τ u 0) p with hL
  have hLd : DifferentiableOn ℂ L (n52_rot_Dphi φ) := by
    have : Differentiable ℂ fun u ↦ n52_rot_zt τ u 0 := by unfold n52_rot_zt; fun_prop
    exact ((QSeries.Analytic.differentiable_qPochhammerInf hp).comp this).differentiableOn
  set u₀ : ℂ := 0 + ((π / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * cexp (φ * I) with hu₀
  have hu₀D : u₀ ∈ n52_rot_Dphi φ := by
    rw [n52_rot_Dphi_eq hs]
    have hA : n52_rot_A φ u₀ = π / 2 := by
      rw [hu₀, n52_rot_A_add hs.ne']; simp [n52_rot_A]
    have hre : u₀.re = π / 2 + Real.cos φ := by
      simp [hu₀, exp_ofReal_mul_I_re]
    have hc1 := Real.cos_le_one φ
    have := Real.pi_gt_three
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hre]; rw [hre]; rw [hA]; rw [hA]] <;> nlinarith
  have hu₀im : 0 < u₀.im := by simp [hu₀, exp_ofReal_mul_I_im, hs]
  have hev : L =ᶠ[𝓝 u₀] n52_rot_rhs τ φ := by
    have hopen : IsOpen (n52_rot_Dphi φ ∩ {u | 0 < u.im}) :=
      hDo.inter (isOpen_lt continuous_const continuous_im)
    filter_upwards [hopen.mem_nhds ⟨hu₀D, hu₀im⟩] with u hu
    exact n52_rot_formula_upper hρ hφ0 hφ1 hu.1 hu.2
  have heq := (hLd.analyticOnNhd hDo).eqOn_of_preconnected_of_eventuallyEq
    ((n52_rot_rhs_diff hρ hφ0 hφ1).analyticOnNhd hDo) hDc.isPreconnected hu₀D hev
  refine ⟨n52_rot_B_diff hρ hs, fun u hu ↦ ⟨?_, ?_, fun h0 ↦ ?_⟩⟩
  · refine (QSeries.Analytic.hasProd_qPochhammerInf _ hp).congr_fun fun j ↦ ?_
    have := n52_rot_zt_sub τ u 0 j
    simp only [zero_sub] at this
    rw [this]
  · exact heq hu
  · have h := heq hu
    simp only [hL, n52_rot_rhs] at h
    have h0' : qPochhammerInf (cexp (I * u)) (cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))) ≠ 0 := h0
    rw [h, mul_assoc, mul_assoc, mul_div_cancel_left₀ _ h0']
    ring

/-- **Lemma P268** of v218: parts (a), (b) and (c).

[formalises: v218 Lemma P268]

Scope: as in `n52_rot_P268_a` (rotation of the Laplace integral across the poles,
`τ = ρe^{iφ}`, `Im û > 0`), `n52_rot_P268_b` (the dual factor on `D_φ`, in product form, with the
quotient form where `(z; Q)_∞ ≠ 0`) and `MockTheta.N48.n48_fP268_c` (the bounds on a line that
avoids `2πℤ`). -/
theorem n52_rot_P268_whole :
    type_of% @n52_rot_P268_a ∧ type_of% @n52_rot_P268_b ∧ type_of% @n48_fP268_c :=
  ⟨@n52_rot_P268_a, @n52_rot_P268_b, @n48_fP268_c⟩

end MockTheta.N52
