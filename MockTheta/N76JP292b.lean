module

public import MockTheta.N76JP292a
public import MockTheta.N76GP293Ball
import Mathlib.Tactic

/-!
# v228 Lemma P292 (b): the product formula on the strip `S^θ` for a turned ray

For `τ` with `Re τ > 0`, a direction `0 < θ < π/2` with `a_θ = Re(e^{iθ}/τ) > 0`, and
`S^θ = {û : 0 < A_θ(û) < 2π}` (`n76_Sphi θ`, `A_θ = n52_rot_A θ`):

* `𝔅_θ = exp(∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ ds)` where the line `û + e^{iθ}ℝ` avoids `2πℤ`
  (`n76_jb_B_eq_exp`, Lemma P239 (b) of v210 along the ray, as `MockTheta.N52.n52_rot_B_eq_exp`),
  and `𝔅_θ` is holomorphic on `S^θ` (`n76_jb_B_diff`);
* for `û ∈ S^θ`, `0 < Re û < 2π`, `Im û > 0`: `K_θ = {k ≤ 0}`, and Lemma P292 (a)
  (`n76_jr_main` with `k₀ = 0`) with Lemma P238 (a) gives the product formula
  (`n76_jb_formula_upper`);
* the identity theorem on the convex set `S^θ` with the continuations `n69_f_L`, `n76_sq` of
  Lemma P289 (b) (holomorphic on every strip `S^θ`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189

/-- `𝔅_θ = exp(∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ ds)` when the line `û + e^{iθ}ℝ` avoids `2πℤ` and
`Re(e^{iθ}/τ) > 0`. -/
theorem n76_jb_B_eq_exp {τ : ℂ} {θ ℓ : ℝ} (hae : 0 < (cexp (θ * I) / τ).re) (hℓ : 0 < ℓ)
    {u : ℂ} (hL : n48_fLine ℓ θ u) :
    n48_fB τ θ u = cexp (n52_rot_Lray τ θ u) := by
  set e := cexp (θ * I) with he
  set ξ : ℂ := e / τ with hξ
  have hexp : ∀ r : ℝ, cexp (-((r : ℂ) * e) / τ) = cexp (-ξ * r) := fun r ↦ by
    congr 1; rw [hξ]; ring
  have hK : ∀ x : ℝ, n52_rot_Kr e (u, (x : ℂ)) =
      e * rhoHat (cexp (I * u)) ((x : ℂ) * cexp (θ * I)) := fun x ↦ by
    change e * rhoHat (cexp (I * u)) (e * x) = _
    rw [mul_comm e (x : ℂ)]
  have hcont : Continuous fun x : ℝ ↦ n52_rot_Kr e (u, (x : ℂ)) := by
    simp_rw [hK]
    exact continuous_const.mul (n52_rot_cont_line hℓ hL)
  have hbd : ∀ x : ℝ, ‖n52_rot_Kr e (u, (x : ℂ))‖ ≤ n48_fcl ℓ := fun x ↦ by
    rw [hK, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact n48_frho_le hℓ hL x
  have hlap := QSeries.Analytic.laplace_convExp hcont hbd hae
  rw [n48_fB]
  have e1 : ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / τ) * Econv (u, (r : ℂ) * e) * e =
      ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * QSeries.Analytic.convExp (n52_rot_Kr e) (u, (x : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [n52_rot_convExp_eq, hexp, mul_comm e (r : ℂ)]
    ring
  have e2 : ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * n52_rot_Kr e (u, (x : ℂ)) =
      n52_rot_Lray τ θ u := by
    rw [n52_rot_Lray]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [hK, ← hexp]
    ring
  rw [e1, hlap, e2]
  ring

/-- The Laplace integral along the ray of direction `θ` is holomorphic in `û` on `U_ℓ`. -/
theorem n76_jb_Lray_diff {τ : ℂ} {θ ℓ : ℝ} (hae : 0 < (cexp (θ * I) / τ).re)
    (hs : 0 < Real.sin θ) (hℓ : 0 < ℓ) :
    DifferentiableOn ℂ (n52_rot_Lray τ θ) (n52_rot_U θ ℓ) := by
  set e := cexp (θ * I) with he
  set ae := (e / τ).re with hae_def
  set U := n52_rot_U θ ℓ
  have hU := n52_rot_isOpen_U θ ℓ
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
  have hnexp : ∀ r : ℝ, ‖cexp (-((r : ℂ) * e) / τ)‖ = Real.exp (-(ae * r)) := fun r ↦ by
    rw [show ((r : ℂ) * e) = ((0 : ℝ) : ℂ) + r * e by simp, n76_jr_norm_exp]
    congr 1; simp only [zero_mul, zero_add, hae_def]; ring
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
    refine ⟨ε, hε, fun t ↦ n48_fcl ℓ * (t ^ 0 * Real.exp (-ae * t)),
      (integrableOn_pow_exp 0 hae).const_mul _, fun y hy t ↦ ?_⟩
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

/-- `𝔅_θ` is holomorphic on the strip `S^θ`. -/
theorem n76_jb_B_diff {τ : ℂ} {θ : ℝ} (hae : 0 < (cexp (θ * I) / τ).re)
    (hs : 0 < Real.sin θ) : DifferentiableOn ℂ (n48_fB τ θ) (n76_Sphi θ) := by
  intro u hu
  obtain ⟨ℓ, hℓ, huU⟩ := n76_U_of_S hs hu
  have hU := n52_rot_isOpen_U θ ℓ
  have hd := (n76_jb_Lray_diff hae hs hℓ).differentiableAt (hU.mem_nhds huU)
  have heq : (fun v ↦ cexp (n52_rot_Lray τ θ v)) =ᶠ[𝓝 u] n48_fB τ θ := by
    filter_upwards [hU.mem_nhds huU] with v hv
    exact (n76_jb_B_eq_exp hae hℓ (n52_rot_line_of_U hs hv)).symm
  exact (hd.cexp.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- The product formula for `û ∈ D_θ`, `Im û > 0` (principal values). -/
lemma n76_jb_formula_upper {τ : ℂ} {θ : ℝ} (hτ : 0 < τ.re) (hs : 0 < Real.sin θ)
    (hae : 0 < (cexp (θ * I) / τ).re) {u : ℂ} (hu : u ∈ n52_rot_Dphi θ) (him : 0 < u.im) :
    qPochhammerInf (n52_rot_zt τ u 0) (cexp (-(2 * π ^ 2) / τ)) =
      qPochhammerInf (cexp (I * u)) (cexp (-2 * τ)) * (1 - cexp (I * u)) ^ (-1 / 2 : ℂ) *
        cexp (Li2c (cexp (I * u)) / (2 * τ)) * n48_fB τ θ u := by
  have hpi := Real.pi_pos
  have ha1 := n76_re_inv_pos hτ
  have hD := hu
  rw [n52_rot_Dphi_eq hs] at hD
  obtain ⟨-, -, hA1, hA2⟩ := hD
  have hb1 : 0 < n52_rot_A θ u - 2 * π * ((0 : ℤ) : ℝ) := by simpa using hA1
  have hb2 : n52_rot_A θ u - 2 * π * ((0 : ℤ) : ℝ) < 2 * π := by simpa using hA2
  obtain ⟨hw, hp, hsum⟩ := n76_jr_main hs ha1 hae him hb1 hb2
  set w := n52_rot_zt τ u 0
  set p := cexp (-(2 * π ^ 2) / τ)
  set z := cexp (I * u) with hz_def
  have hz : ‖z‖ < 1 := by
    rw [hz_def, norm_cexp_I_mul]
    calc Real.exp (-u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hz1 : 1 - z ≠ 0 := fun h ↦ by
    have := congrArg norm (sub_eq_zero.1 h); rw [norm_one] at this; linarith
  have hwp : ∀ j : ℕ, 1 - w * p ^ j ≠ 0 := fun j h ↦ by
    have h1 : ‖w * p ^ j‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖w‖ * ‖p‖ ^ j ≤ ‖w‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp.le) (norm_nonneg _)
        _ < 1 := by linarith
    rw [show w * p ^ j = 1 by linear_combination -h, norm_one] at h1
    exact lt_irrefl _ h1
  have hP1 : HasProd (fun j : ℕ ↦ 1 - w * p ^ j)
      (cexp (n52_rot_Lray τ θ u - n52_rot_Lreal τ u)) := by
    have := hsum.cexp
    refine this.congr_fun ?_
    intro j
    simp only [Function.comp]
    rw [Complex.exp_log (hwp j)]
  have hdual := (QSeries.Analytic.hasProd_qPochhammerInf (q := p) w hp).unique hP1
  have hQ := norm_q_lt hτ
  have hpoch := (QSeries.Analytic.hasProd_qPochhammerInf (q := cexp (-2 * τ)) z hQ).unique
    (hasProd_poch hz hτ)
  have hlog := logPoch_eq hz hτ
  obtain ⟨ℓ, hℓ, huU⟩ := n52_rot_U_of_Dphi hs hu
  have hB := n76_jb_B_eq_exp hae hℓ (n52_rot_line_of_U hs huU)
  have hLi : Li2c z = Li2 z := Li2c_eq_Li2 hz.le (fun h ↦ by
    rw [h, norm_one] at hz; exact lt_irrefl _ hz)
  rw [hdual, hpoch, hlog, hLi, hB, cpow_def_of_ne_zero hz1,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [n52_rot_Lreal]
  ring

/-- Lemma P292 (b) of v228, generic form (any `τ` with `Re τ > 0`, `0 < θ < π/2`,
`Re(e^{iθ}/τ) > 0`). -/
theorem n76_jb_P292b_gen {τ : ℂ} {θ : ℝ} (hτ : 0 < τ.re) (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (hae : 0 < (cexp (θ * I) / τ).re) :
    DifferentiableOn ℂ (n48_fB τ θ) (n76_Sphi θ) ∧
    (∀ w ∈ n76_Sphi θ,
      qPochhammerInf (n52_rot_zt τ w 0) (cexp (-(2 * π ^ 2) / τ)) =
        qPochhammerInf (cexp (I * w)) (cexp (-2 * τ)) * n76_sq w *
          cexp (n69_f_L w / (2 * τ)) * n48_fB τ θ w) ∧
    (∀ u : ℂ, u + π / 2 ∈ n76_Sphi θ →
      qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ)) ≠ 0 →
      n76_M τ u = cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB τ θ (u + π / 2) *
        cexp (n76_gp_Phi u / τ)) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hτ0 : τ ≠ 0 := n76_tau_ne hτ
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hp : ‖p‖ < 1 := n76_jr_norm_p (n76_re_inv_pos hτ)
  have hQ : ‖cexp (-2 * τ)‖ < 1 := norm_Q_lt hτ
  obtain ⟨hSo, hSc⟩ := n76_S_open_convex (φ := θ)
  have hB := n76_jb_B_diff hae hs
  have hDW := n76_D_sub_W hs
  set L : ℂ → ℂ := fun w ↦ qPochhammerInf (n52_rot_zt τ w 0) p with hL
  set R : ℂ → ℂ := fun w ↦ qPochhammerInf (cexp (I * w)) (cexp (-2 * τ)) * n76_sq w *
    cexp (n69_f_L w / (2 * τ)) * n48_fB τ θ w with hR
  have hLd : DifferentiableOn ℂ L (n76_Sphi θ) := by
    have : Differentiable ℂ fun w ↦ n52_rot_zt τ w 0 := by unfold n52_rot_zt; fun_prop
    exact ((QSeries.Analytic.differentiable_qPochhammerInf hp).comp this).differentiableOn
  have hRd : DifferentiableOn ℂ R (n76_Sphi θ) := by
    have h1 : Differentiable ℂ fun w ↦ qPochhammerInf (cexp (I * w)) (cexp (-2 * τ)) :=
      (QSeries.Analytic.differentiable_qPochhammerInf hQ).comp (by fun_prop)
    exact ((h1.differentiableOn.mul n76_sq_diff).mul
      ((n76_L_diff.div_const _).cexp)).mul hB
  obtain ⟨hDo, -⟩ := n52_rot_Dphi_open_convex hs
  set u₀ : ℂ := 0 + ((π / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * cexp (θ * I) with hu₀
  have hu₀D : u₀ ∈ n52_rot_Dphi θ := by
    rw [n52_rot_Dphi_eq hs]
    have hA : n52_rot_A θ u₀ = π / 2 := by
      rw [hu₀, n52_rot_A_add hs.ne']; simp [n52_rot_A]
    have hre : u₀.re = π / 2 + Real.cos θ := by
      simp [hu₀, exp_ofReal_mul_I_re]
    have hc1 := Real.cos_le_one θ
    have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
    have := Real.pi_gt_three
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hre]; rw [hre]; rw [hA]; rw [hA]] <;> nlinarith
  have hu₀im : 0 < u₀.im := by simp [hu₀, exp_ofReal_mul_I_im, hs]
  have hev : L =ᶠ[𝓝 u₀] R := by
    have hopen : IsOpen (n52_rot_Dphi θ ∩ {u | 0 < u.im}) :=
      hDo.inter (isOpen_lt continuous_const continuous_im)
    filter_upwards [hopen.mem_nhds ⟨hu₀D, hu₀im⟩] with w hw
    have h := n76_jb_formula_upper hτ hs hae hw.1 hw.2
    simp only [hL, hR]
    rw [h, ← n76_L_eq_W (hDW hw.1), ← n76_sq_eq_W (hDW hw.1)]
  have heq := (hLd.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hSo) hSc.isPreconnected (n76_D_sub_S hs hu₀D) hev
  refine ⟨hB, fun w hw ↦ heq hw, fun u hu hP ↦ ?_⟩
  have h := heq hu
  simp only [hL, hR] at h
  have hzt : n76_zt τ u = n52_rot_zt τ (u + π / 2) 0 := by
    simp only [n76_zt, n52_rot_zt]; push_cast; ring_nf
  have hP' : qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ)) ≠ 0 := by
    rwa [← n76_I_exp]
  simp only [n76_M, n76_ic]
  rw [n76_I_exp, hzt, show n76_p2 τ = p from rfl, h]
  have hexp : cexp (-u ^ 2 / (2 * τ)) * cexp (n69_f_L (u + π / 2) / (2 * τ)) =
      cexp (n76_gp_Phi u / τ) := by
    rw [← Complex.exp_add, n76_gp_Phi]
    congr 1; field_simp
  calc _ = (cexp (-u ^ 2 / (2 * τ)) * cexp (n69_f_L (u + π / 2) / (2 * τ))) *
        (cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB τ θ (u + π / 2)) *
        (qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ)) /
          qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ))) := by ring
    _ = _ := by rw [div_self hP', mul_one, hexp]; ring

/-- **Lemma P292 (b)** of v228: for `τ = ρe^{iφ}`, `0 < θ ≤ φ < π/2`, `𝔅_θ` is analytic on
`S^θ`; with the continuations of `Li₂(e^{iû})` and `(1 − e^{iû})^{−1/2}` from `(0, 2π)` to `S^θ`
(principal values for `Im û ≥ 0`, the inversion formulas for `Im û < 0`):
`(z̃₀; p²)_∞ = (z; Q)_∞(1 − z)^{−1/2}e^{Li₂(z)/(2τ)}𝔅_θ(û)` on `S^θ`, and
`𝔐(u) = e^{iu/2}(1 − z)^{−1/2}𝔅_θ(û)e^{Φ(u)/τ}` for `û ∈ S^θ`.

Scope: `S^θ = n76_Sphi θ`, `𝔅_θ = n48_fB τ θ`, `z̃₀ = n52_rot_zt τ û 0`, `p² = e^{−2π²/τ}`,
`Q = e^{−2τ}`; the continuations are `n69_f_L` and `n76_sq` of Lemma P289 (b) of v227 (their
holomorphy on `S^θ` and the formulas for `Im û ≥ 0` and `Im û < 0` are in `n76_P289b` for every
direction); `Φ = n76_gp_Phi`. The product formula is stated multiplied out (no condition); the
formula for `𝔐 = n76_M τ` (a quotient in Lean) where `(z; Q)_∞ ≠ 0`. Only `cos φ > 0` and
`cos(φ − θ) > 0` are used.

[formalises: v228 Lemma P292 (b)] -/
theorem n76_jb_P292b {ρ φ θ : ℝ} (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθφ : θ ≤ φ) (hφ1 : φ < π / 2) :
    DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) θ) (n76_Sphi θ) ∧
    DifferentiableOn ℂ n69_f_L (n76_Sphi θ) ∧ DifferentiableOn ℂ n76_sq (n76_Sphi θ) ∧
    (∀ w ∈ n76_Sphi θ, 0 ≤ w.im →
      n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)) ∧
    (∀ w : ℂ, w.im < 0 →
      n69_f_L w = -Li2c (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2 ∧
      n76_sq w = cexp (-(I * (w - π)) / 2) * (1 - cexp (-(I * w))) ^ (-1 / 2 : ℂ)) ∧
    (∀ w ∈ n76_Sphi θ,
      qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) w 0)
          (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
        qPochhammerInf (cexp (I * w)) (cexp (-2 * (ρ * cexp (φ * I)))) * n76_sq w *
          cexp (n69_f_L w / (2 * (ρ * cexp (φ * I)))) * n48_fB (ρ * cexp (φ * I)) θ w) ∧
    (∀ u : ℂ, u + π / 2 ∈ n76_Sphi θ →
      qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      n76_M (ρ * cexp (φ * I)) u = cexp (I * u / 2) * n76_sq (u + π / 2) *
        n48_fB (ρ * cexp (φ * I)) θ (u + π / 2) *
        cexp (n76_gp_Phi u / (ρ * cexp (φ * I)))) := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := lt_of_lt_of_le hθ0 hθφ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hτ : 0 < ((ρ : ℂ) * cexp (φ * I)).re := n52_rot_tau_re hρ hc
  have hae : 0 < (cexp (θ * I) / (ρ * cexp (φ * I))).re := by
    rw [n76_re_exp_div hρ]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) hρ
  obtain ⟨h1, h2, h3⟩ := n76_jb_P292b_gen hτ hθ0 (by linarith) hae
  refine ⟨h1, n76_L_diff, n76_sq_diff, fun w hw h ↦ ?_, fun w h ↦ ?_, h2, h3⟩
  · rcases h.lt_or_eq with h' | h'
    · refine ⟨(n69_f_eq1 (Or.inl h) (n69_f_mem_of_im_pos h')).1, by simp [n76_sq, h, n76_sqA]⟩
    · have hW := n76_S_real hw h'.symm
      exact ⟨n76_L_eq_W hW, n76_sq_eq_W hW⟩
  · exact ⟨(n69_f_eq2 h).1, by simp [n76_sq, not_le.2 h, n76_sqB]⟩

end MockTheta.N76
