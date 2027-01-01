module

public import MockTheta.N76JP292b
public import MockTheta.N76EP292
public import QSeries.Analytic.ConvExpLaplaceInt
public import QSeries.Analytic.ParamHolo
import Mathlib.Tactic

/-!
# v290 Lemma P412 (1): the strip Borel–Laplace factor `𝔅_θ` for every `θ ∈ (0, π)`

Notation: `S^θ = n76_Sphi θ` (the strip `0 < A_θ(û) < 2π`, `A_θ = n52_rot_A θ` the oblique
coordinate), `ℋ_θ = {τ : Re(e^{iθ}/τ) > 0}` (`n77_af1_H`), `𝔅_θ = n48_fB τ θ`,
`ℓ = sin θ·min(A_θ(û), 2π − A_θ(û))` (`n77_af1_ell`, the distance of the line `û + e^{iθ}ℝ`
from `2πℤ`).

* `n77_af1_line`: the line `û + e^{iθ}ℝ` keeps the distance `ℓ` from `2πℤ` (`n52_rot_dist`);
* the bound is Lemma P292 (c) (`n76_P292c`), `𝔅_θ = exp(∫ e^{−s/τ}ρ̂)` is `n76_jb_B_eq_exp`;
* absolute convergence: `QSeries.Analytic.integrableOn_laplace_convExp`;
* holomorphy on `ℋ_θ × S^θ` (jointly): the parametric integral `∫ e^{−re^{iθ}/τ}ρ̂ dr` with the
  integrable bound `c_ℓe^{−ar/2}` near each point (`differentiableOn_integral_of_locally_bounded`
  on `ℂ × ℂ`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N76

/-- `ℋ_θ = {τ : Re(e^{iθ}/τ) > 0}` (`τ = 0` is excluded since `e^{iθ}/0 = 0`). -/
def n77_af1_H (θ : ℝ) : Set ℂ := {τ | 0 < (cexp (θ * I) / τ).re}

/-- `ℓ = sin θ·min(A_θ(û), 2π − A_θ(û))`, the distance of `û + e^{iθ}ℝ` from `2πℤ`. -/
def n77_af1_ell (θ : ℝ) (w : ℂ) : ℝ :=
  Real.sin θ * min (n52_rot_A θ w) (2 * π - n52_rot_A θ w)

lemma n77_af1_min_le {A : ℝ} (h0 : 0 < A) (h1 : A < 2 * π) (k : ℤ) :
    min A (2 * π - A) ≤ |A - 2 * π * k| := by
  have hpi := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    refine (min_le_left _ _).trans ?_
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonpos (by nlinarith)]; nlinarith

lemma n77_af1_ne_zero_of_H {θ : ℝ} {τ : ℂ} (h : τ ∈ n77_af1_H θ) : τ ≠ 0 := by
  rintro rfl; simp [n77_af1_H] at h

lemma n77_af1_isOpen_H (θ : ℝ) : IsOpen (n77_af1_H θ) := by
  have e : n77_af1_H θ = ({0}ᶜ : Set ℂ) ∩ (fun τ ↦ (cexp (θ * I) / τ).re) ⁻¹' Ioi 0 := by
    ext τ; constructor
    · intro h; exact ⟨n77_af1_ne_zero_of_H h, h⟩
    · intro h; exact h.2
  rw [e]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_compl_singleton isOpen_Ioi
  exact (continuous_re.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun τ hτ ↦ mem_compl_singleton_iff.1 hτ))

/-- The line `û + e^{iθ}ℝ` keeps the distance `ℓ = n77_af1_ell θ û > 0` from `2πℤ`. -/
lemma n77_af1_line {θ : ℝ} (hs : 0 < Real.sin θ) {w : ℂ} (hw : w ∈ n76_Sphi θ) :
    0 < n77_af1_ell θ w ∧ n48_fLine (n77_af1_ell θ w) θ w := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨mul_pos hs (lt_min h1 (by linarith)), fun x k ↦ ?_⟩
  have h := n52_rot_dist hs (w + x * cexp (θ * I)) k
  have hA : n52_rot_A θ (w + x * cexp (θ * I)) = n52_rot_A θ w := by
    have := n52_rot_A_add hs.ne' w 0 x
    simpa using this
  rw [hA] at h
  exact (mul_le_mul_of_nonneg_left (n77_af1_min_le h1 h2 k) hs.le).trans h

/-- `𝔅_θ = exp(∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ ds)` written with `n52_rot_Lray`. -/
lemma n77_af1_B_eq {θ : ℝ} (hs : 0 < Real.sin θ) {τ : ℂ} (hτ : τ ∈ n77_af1_H θ) {w : ℂ}
    (hw : w ∈ n76_Sphi θ) : n48_fB τ θ w = cexp (n52_rot_Lray τ θ w) :=
  n76_jb_B_eq_exp hτ (n77_af1_line hs hw).1 (n77_af1_line hs hw).2

/-- Joint holomorphy of `(τ, û) ↦ ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂(e^{iû}, s) ds` on `ℋ_θ × U_ℓ`. -/
lemma n77_af1_Lray_diff2 {θ ℓ : ℝ} (hs : 0 < Real.sin θ) (hℓ : 0 < ℓ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n52_rot_Lray p.1 θ p.2)
      (n77_af1_H θ ×ˢ n52_rot_U θ ℓ) := by
  set e := cexp (θ * I) with he
  set U := n77_af1_H θ ×ˢ n52_rot_U θ ℓ
  have hU : IsOpen U := (n77_af1_isOpen_H θ).prod (n52_rot_isOpen_U θ ℓ)
  set g : ℂ × ℂ → ℝ → ℂ := fun p r ↦
    cexp (-((r : ℂ) * e) / p.1) * rhoHat (cexp (I * p.2)) (r * e) * e
  set F : ℂ × ℂ → ℝ → ℂ := fun p r ↦ (Ioi (0 : ℝ)).indicator (g p) r
  have hrho : ∀ r : ℝ, DifferentiableOn ℂ (fun u ↦ rhoHat (cexp (I * u)) ((r : ℂ) * e))
      (n52_rot_U θ ℓ) := by
    intro r
    refine differentiableOn_tsum_of_summable_norm (u := fun n ↦ n52_rot_B ℓ n)
      n52_rot_summable_B (fun n ↦ ?_) (n52_rot_isOpen_U θ ℓ) fun n u hu ↦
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
  have hd : ∀ r : ℝ, DifferentiableOn ℂ (fun p ↦ F p r) U := by
    intro r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have e1 : (fun p ↦ F p r) = fun p ↦ g p r := funext fun p ↦ indicator_of_mem hr _
      rw [e1]
      intro p hp
      have h1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ cexp (-((r : ℂ) * e) / p.1)) p := by
        have hne : p.1 ≠ 0 := n77_af1_ne_zero_of_H hp.1
        have hf : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.1) p := differentiableAt_fst
        have e2 : (fun p : ℂ × ℂ ↦ cexp (-((r : ℂ) * e) / p.1)) =
            fun p : ℂ × ℂ ↦ cexp (-((r : ℂ) * e) * (p.1)⁻¹) := by
          funext p; rw [div_eq_mul_inv]
        rw [e2]
        exact ((differentiableAt_const _).mul (hf.inv hne)).cexp
      have h2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ rhoHat (cexp (I * p.2)) ((r : ℂ) * e)) p :=
        ((hrho r).differentiableAt ((n52_rot_isOpen_U θ ℓ).mem_nhds hp.2)).comp p
          differentiableAt_snd
      exact ((h1.mul h2).mul (differentiableAt_const _)).differentiableWithinAt
    · have e1 : (fun p ↦ F p r) = fun _ ↦ 0 := funext fun p ↦ indicator_of_notMem hr _
      rw [e1]; exact differentiableOn_const _
  have hnexp : ∀ (τ : ℂ) (r : ℝ), ‖cexp (-((r : ℂ) * e) / τ)‖ =
      Real.exp (-((e / τ).re * r)) := fun τ r ↦ by
    rw [norm_exp]; congr 1
    rw [show -((r : ℂ) * e) / τ = -((r : ℂ) * (e / τ)) by ring, neg_re, re_ofReal_mul]; ring
  have hmeas : ∀ p ∈ U, AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) := by
    intro p hp
    have hc : Continuous (g p) := by
      have := n52_rot_cont_line hℓ (n52_rot_line_of_U hs hp.2)
      exact ((by fun_prop : Continuous fun r : ℝ ↦ cexp (-((r : ℂ) * e) / p.1)).mul this).mul
        continuous_const
    exact hc.aestronglyMeasurable.indicator measurableSet_Ioi
  have hb : ∀ p ∈ U, ∃ r > 0, ∃ G : ℝ → ℝ, Integrable G (volume.restrict (Ioi 0)) ∧
      ∀ y ∈ ball p r, ∀ t, ‖F y t‖ ≤ G t := by
    intro p hp
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU p hp
    set a0 := (e / p.1).re with ha0
    have ha0p : 0 < a0 := hp.1
    have hcont : ContinuousAt (fun τ : ℂ ↦ (e / τ).re) p.1 :=
      continuous_re.continuousAt.comp
        (continuousAt_const.div continuousAt_id (n77_af1_ne_zero_of_H hp.1))
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (a0 / 2) (by positivity)
    refine ⟨min ε δ, lt_min hε hδ, fun t ↦ n48_fcl ℓ * (t ^ 0 * Real.exp (-(a0 / 2) * t)),
      (integrableOn_pow_exp 0 (by positivity : (0 : ℝ) < a0 / 2)).const_mul _,
      fun y hy t ↦ ?_⟩
    have hyU : y ∈ U := hεU (ball_subset_ball (min_le_left _ _) hy)
    have hya : a0 / 2 ≤ (e / y.1).re := by
      have hy1 : dist y.1 p.1 < δ :=
        (show dist y.1 p.1 ≤ dist y p by rw [Prod.dist_eq]; exact le_max_left _ _).trans_lt
          ((mem_ball.1 hy).trans_le (min_le_right _ _))
      have := hδc hy1
      rw [Real.dist_eq] at this
      linarith [neg_abs_le ((e / y.1).re - a0)]
    have hc0 : 0 ≤ n48_fcl ℓ := (n48_fP268_c hℓ).1
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      simp only [F, indicator_of_mem ht, g]
      rw [norm_mul, norm_mul, hnexp, he, Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero,
        one_mul]
      calc Real.exp (-((cexp (θ * I) / y.1).re * t)) *
            ‖rhoHat (cexp (I * y.2)) (t * cexp (θ * I))‖
          ≤ Real.exp (-(a0 / 2) * t) * n48_fcl ℓ := by
            refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) ?_ (norm_nonneg _)
              (Real.exp_pos _).le
            exact n48_frho_le hℓ (n52_rot_line_of_U hs hyU.2) t
        _ = _ := by ring
    · simp only [F, indicator_of_notMem ht, norm_zero]
      positivity
  have hdiff := QSeries.Analytic.differentiableOn_integral_of_locally_bounded hU hmeas hd hb
  refine hdiff.congr fun p _ ↦ ?_
  rw [n52_rot_Lray]
  exact (setIntegral_congr_fun measurableSet_Ioi fun r (hr : r ∈ Ioi (0 : ℝ)) ↦
    indicator_of_mem hr (g p)).symm

/-- `𝔅_θ` is jointly holomorphic on `ℋ_θ × S^θ`. -/
lemma n77_af1_B_diff2 {θ : ℝ} (hs : 0 < Real.sin θ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n48_fB p.1 θ p.2) (n77_af1_H θ ×ˢ n76_Sphi θ) := by
  intro p hp
  obtain ⟨ℓ, hℓ, hpU⟩ := n76_U_of_S hs hp.2
  have hO : IsOpen (n77_af1_H θ ×ˢ n52_rot_U θ ℓ) :=
    (n77_af1_isOpen_H θ).prod (n52_rot_isOpen_U θ ℓ)
  have hpO : p ∈ n77_af1_H θ ×ˢ n52_rot_U θ ℓ := ⟨hp.1, hpU⟩
  have hd := ((n77_af1_Lray_diff2 hs hℓ).differentiableAt (hO.mem_nhds hpO)).cexp
  have heq : (fun q : ℂ × ℂ ↦ cexp (n52_rot_Lray q.1 θ q.2)) =ᶠ[𝓝 p]
      fun q : ℂ × ℂ ↦ n48_fB q.1 θ q.2 := by
    filter_upwards [hO.mem_nhds hpO] with q hq
    exact (n76_jb_B_eq_exp hq.1 hℓ (n52_rot_line_of_U hs hq.2)).symm
  exact (hd.congr_of_eventuallyEq heq.symm).differentiableWithinAt

/-- Absolute convergence of the integral defining `𝔅_θ`. -/
lemma n77_af1_B_int {θ ℓ : ℝ} (hℓ : 0 < ℓ) {τ : ℂ} (hτ : τ ∈ n77_af1_H θ) {w : ℂ}
    (hL : n48_fLine ℓ θ w) :
    IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
      Econv (w, r * cexp (θ * I)) * cexp (θ * I)) (Ioi 0) := by
  set e := cexp (θ * I) with he
  have hK : ∀ x : ℝ, n52_rot_Kr e (w, (x : ℂ)) =
      e * rhoHat (cexp (I * w)) ((x : ℂ) * cexp (θ * I)) := fun x ↦ by
    change e * rhoHat (cexp (I * w)) (e * x) = _
    rw [mul_comm e (x : ℂ)]
  have hcont : Continuous fun x : ℝ ↦ n52_rot_Kr e (w, (x : ℂ)) := by
    simp_rw [hK]
    exact continuous_const.mul (n52_rot_cont_line hℓ hL)
  have hbd : ∀ x : ℝ, ‖n52_rot_Kr e (w, (x : ℂ))‖ ≤ n48_fcl ℓ := fun x ↦ by
    rw [hK, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact n48_frho_le hℓ hL x
  have h := QSeries.Analytic.integrableOn_laplace_convExp hcont hbd (ξ := e / τ) hτ
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [n52_rot_convExp_eq, mul_comm e (r : ℂ)]
  have : -(e / τ) * (r : ℂ) = -((r : ℂ) * e) / τ := by ring
  rw [this]; ring

/-- **Lemma P412 (1)** of v290: for `θ ∈ (0, π)`, `û ∈ S^θ` and `τ ∈ ℋ_θ`, with
`ℓ = dist(û + e^{iθ}ℝ, 2πℤ) > 0` and `a = Re(e^{iθ}/τ)`: the integral
`𝔅_θ(û; τ) = 1 + ∫₀^{∞e^{iθ}} e^{−s/τ}E(û, s) ds` converges absolutely, equals
`exp(∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂(e^{iû}, s) ds)`, satisfies `|𝔅_θ − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a}`, and is
jointly holomorphic on `ℋ_θ × S^θ`.

Scope: `S^θ = n76_Sphi θ`, `ℋ_θ = n77_af1_H θ`, `𝔅_θ = n48_fB τ θ` (the ray integral
`∫_{r>0} e^{−re^{iθ}/τ}E(û, re^{iθ})e^{iθ} dr`), `E = Econv`, `ρ̂ = rhoHat`, `c_ℓ = n48_fcl ℓ`
(Lemma P268 (c) of v218); `ℓ = n77_af1_ell θ û = sin θ·min(A_θ(û), 2π − A_θ(û))`, which is the
text's `min(−Im(ûe^{−iθ}), Im((û − 2π)e^{−iθ}))`.

[formalises: v290 Lemma P412 (1)] -/
theorem n77_af1_P412_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    (∀ w ∈ n76_Sphi θ, 0 < n77_af1_ell θ w ∧ n48_fLine (n77_af1_ell θ w) θ w) ∧
    (∀ τ ∈ n77_af1_H θ, ∀ w ∈ n76_Sphi θ,
      IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
        Econv (w, r * cexp (θ * I)) * cexp (θ * I)) (Ioi 0) ∧
      n48_fB τ θ w = cexp (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
        rhoHat (cexp (I * w)) (r * cexp (θ * I)) * cexp (θ * I)) ∧
      ‖n48_fB τ θ w - 1‖ ≤ 2 * n48_fcl (n77_af1_ell θ w) / (cexp (θ * I) / τ).re *
        Real.exp (2 * n48_fcl (n77_af1_ell θ w) / (cexp (θ * I) / τ).re)) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n48_fB p.1 θ p.2) (n77_af1_H θ ×ˢ n76_Sphi θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  refine ⟨fun w hw ↦ n77_af1_line hs hw, fun τ hτ w hw ↦ ?_, n77_af1_B_diff2 hs⟩
  obtain ⟨hℓ, hL⟩ := n77_af1_line hs hw
  exact ⟨n77_af1_B_int hℓ hτ hL, n77_af1_B_eq hs hτ hw, (n76_P292c hℓ hτ hL).2⟩

end MockTheta.N77
