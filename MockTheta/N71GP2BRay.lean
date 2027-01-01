module

public import MockTheta.N71GP2BLeft
public import MockTheta.N71CC
public import MockTheta.N71C3E
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 3: the ray `Γ_R`

On `Γ_R = {p + r·e^{iπ/6} : r ≥ 0}` (`p = n71_c_p`, `e^{iπ/6} = n71_c_w6`):

* `Im u ≥ 0.30`, so `|1 − i·e^{i(u + is)}| ≥ 1 − e^{−0.3} ≥ 1/4` and the bound (★★) off the real
  line (`n71_gp2b_PtU`) applies;
* `g ≥ γ + 0.03` by Lemma P269 (c) and (e3) (`n71_c_ray_prop`, `n71_c3_e3_arg`);
* `g ≥ 0.2·r²` for `r ≥ 14` (`n71_c_far`: `f = (r²/2)e^{iπ/3} + O(0.075·r²/2)`);
* `|u| ≤ 0.479 + r`.

Hence `n71_gp2b_ray`: the integral over `Γ_R + it/2` converges and is
`O(t^{−1}·|e^{A₁/τ}|·e^{−γ/|τ|})`.
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- `𝔦 = V211.FI τ` is continuous at every `u` with `Im u > 0` (`Re τ > 0`). -/
lemma n71_gp2b_contAt_FI {τ u : ℂ} (hτ : 0 < τ.re) (hu : 0 < u.im) :
    ContinuousAt (V211.FI τ) u := by
  have hev : (fun z ↦ cexp (I * z / 2) * cexp (-z ^ 2 / (2 * τ)) *
      cexp (V210.logPoch (cexp (I * (z + π / 2))) τ)) =ᶠ[nhds u] V211.FI τ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hu] with z hz
    exact (V211.SaddleData.FI_eq_exp hτ hz).symm
  refine ContinuousAt.congr ?_ hev
  have hz : cexp (I * (u + π / 2)) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact V210.norm_exp_Iu_lt (by simpa using hu)
  have hP : ContinuousAt (fun z ↦ V210.logPoch z τ) (cexp (I * (u + π / 2))) :=
    ((V210.differentiableOn_logPoch hτ _ hz).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).continuousAt
  have hc : ContinuousAt (fun z : ℂ ↦ V210.logPoch (cexp (I * (z + π / 2))) τ) u :=
    hP.comp (f := fun z : ℂ ↦ cexp (I * (z + π / 2))) (by fun_prop)
  exact ((by fun_prop : ContinuousAt (fun z : ℂ ↦ cexp (I * z / 2) *
    cexp (-z ^ 2 / (2 * τ))) u)).mul hc.cexp

lemma n71_gp2b_ray_im (r : ℝ) : (n71_c_p + r * n71_c_w6).im = 0.304340200999 + r / 2 := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, n71_c_w6_im]
  simp only [n71_c_p]; ring

lemma n71_gp2b_ray_norm (r : ℝ) (hr : 0 ≤ r) : ‖n71_c_p + r * n71_c_w6‖ ≤ 0.479 + r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, n71_c_norm_w6, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  linarith [n71_c_norm_p]

/-- `e^{−0.3} ≤ 3/4`. -/
lemma n71_gp2b_exp_neg03 : Real.exp (-0.3) ≤ 3 / 4 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 0.3) (by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The condition of `n71_gp_PtU` on `Γ_R`. -/
lemma n71_gp2b_ray_cond {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∀ s ∈ Icc (0 : ℝ) (t / 2),
      1 / 4 ≤ ‖1 - I * cexp (I * (n71_c_p + r * n71_c_w6 + (s : ℂ) * I))‖ := by
  intro s hs
  set z := n71_c_p + r * n71_c_w6 + (s : ℂ) * I
  have hz : 0.3 ≤ z.im := by
    have : z.im = (n71_c_p + r * n71_c_w6).im + s := by simp [z]
    rw [this, n71_gp2b_ray_im]; linarith [hs.1]
  have hn : ‖I * cexp (I * z)‖ ≤ 3 / 4 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    exact (Real.exp_le_exp.2 (by linarith)).trans n71_gp2b_exp_neg03
  have := norm_sub_norm_le (1 : ℂ) (I * cexp (I * z))
  rw [norm_one] at this; linarith

/-- `g ≥ γ + 0.03` on `Γ_R` (Lemma P269 (c) and (e3)). -/
lemma n71_gp2b_ray_g_ge {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {r : ℝ} (hr : 0 ≤ r) :
    n71_gam σ + 0.03 ≤ n71_gp_g σ (n71_c_p + r * n71_c_w6) := by
  obtain ⟨h1, h2, h3⟩ := n71_c_ray_prop hr
  exact n71_c3_e3_arg ⟨hσ0, hσ1⟩ h1 (by convert h2 using 1; ring) (by convert h3 using 1; ring)

/-- `g ≥ 0.2·r²` on `Γ_R` for `r ≥ 14`. -/
lemma n71_gp2b_ray_g_far {σ : ℝ} (hσ0 : 0.4 ≤ σ) {r : ℝ} (hr : 14 ≤ r) :
    0.2 * r ^ 2 ≤ n71_gp_g σ (n71_c_p + r * n71_c_w6) := by
  have hf := n71_c_far hr
  set F := n71_fi (n71_c_p + r * n71_c_w6)
  set W : ℂ := (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I)
  have hWre : W.re = r ^ 2 / 4 := by
    rw [show W = ((r ^ 2 / 4 : ℝ) : ℂ) + ((r ^ 2 / 2 * (√3 / 2) : ℝ) : ℂ) * I by
      simp only [W]; push_cast; ring]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]; ring
  have hWim : W.im = r ^ 2 / 2 * (√3 / 2) := by
    rw [show W = ((r ^ 2 / 4 : ℝ) : ℂ) + ((r ^ 2 / 2 * (√3 / 2) : ℝ) : ℂ) * I by
      simp only [W]; push_cast; ring]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]; ring
  have hre := Complex.abs_re_le_norm (F - W)
  have him := Complex.abs_im_le_norm (F - W)
  rw [sub_re] at hre; rw [sub_im] at him
  have hs3 : 1.7 ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hR : 0.2125 * r ^ 2 ≤ F.re := by
    have := (abs_le.1 hre).1; rw [hWre] at this; linarith
  have hI : 0.2125 * r ^ 2 ≤ F.im := by
    have := (abs_le.1 him).1; rw [hWim] at this; nlinarith
  rw [n71_gp_g_eq]
  set m := √(1 + σ ^ 2) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm1 : m ≤ 1 + σ := by rw [hm, Real.sqrt_le_left (by linarith)]; nlinarith
  have e1 : 1 / m * (0.2125 * r ^ 2) ≤ 1 / m * F.re :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  have e2 : σ / m * (0.2125 * r ^ 2) ≤ σ / m * F.im :=
    mul_le_mul_of_nonneg_left hI (div_nonneg (by linarith) hm0.le)
  have e3 : 0.2125 * r ^ 2 ≤ 1 / m * (0.2125 * r ^ 2) + σ / m * (0.2125 * r ^ 2) := by
    have h1 : 1 ≤ (1 + σ) / m := by rw [le_div_iff₀ hm0]; linarith
    have h2 : 0 ≤ 0.2125 * r ^ 2 := by positivity
    calc 0.2125 * r ^ 2 ≤ (1 + σ) / m * (0.2125 * r ^ 2) := le_mul_of_one_le_left h2 h1
      _ = _ := by ring
  linarith

/-- The exponent bound on `Γ_R`. -/
lemma n71_gp2b_ray_expo {σ T r : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) (hT : 0 < T) (hT1 : T ≤ 4.5)
    (hr : 0 ≤ r) :
    -(n71_gp_g σ (n71_c_p + r * n71_c_w6) / T) + ‖n71_c_p + r * n71_c_w6‖ / 2 ≤
      -(n71_gam σ / T) + 13 - 1 / 45 * r ^ 2 := by
  set g := n71_gp_g σ (n71_c_p + r * n71_c_w6)
  set γ := n71_gam σ
  have hγ := n71_c3_gam_le ⟨hσ0, hσ1⟩
  have hg1 := n71_gp2b_ray_g_ge hσ0 hσ1 hr
  have hg2 : 0.2 * r ^ 2 - 40 ≤ g - γ := by
    rcases le_total 14 r with h | h
    · have := n71_gp2b_ray_g_far hσ0 h; linarith
    · nlinarith
  have hn := n71_gp2b_ray_norm r hr
  have h1 : (g - γ) / 4.5 ≤ (g - γ) / T :=
    div_le_div_of_nonneg_left (by linarith) hT hT1
  have h2 : -(g / T) = -(γ / T) - (g - γ) / T := by ring
  rw [h2]
  have h3 : r / 2 ≤ r ^ 2 / 45 + 3 := by nlinarith [sq_nonneg (r - 45 / 4)]
  norm_num at h1 hg2 ⊢
  linarith

/-- Scope: `τ = t(1 + iσ)`, `𝔦 = V211.FI`, `Γ_R = {p + r·e^{iπ/6}}` with `p = n71_c_p`, the
power `t^{−1}`: `r ↦ 𝔦(p + re^{iπ/6} + it/2)·e^{iπ/6}` is integrable on `(0, ∞)` and its
integral is at most `C·t^{−1}·|e^{A₁/τ}|·e^{−γ/|τ|}` (`0 < t ≤ 1/2`, `0.4 ≤ σ ≤ 8`); the ray
part of step 3 of the proof of Lemma P270. -/
theorem n71_gp2b_ray : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.4 ≤ σ → σ ≤ 8 →
    IntegrableOn (fun r : ℝ ↦ V211.FI (n71_tau t σ)
      (n71_c_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6) (Ioi 0) ∧
    ‖∫ r in Ioi (0 : ℝ), V211.FI (n71_tau t σ)
      (n71_c_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6‖ ≤
      C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) := by
  obtain ⟨C0, hC0⟩ := n71_gp2b_PtU
  set C1 := max C0 0
  have hC1 : 0 ≤ C1 := le_max_right _ _
  refine ⟨C1 * Real.exp 13 * √(π / (1 / 45)), 1, fun t σ ht ht1 hσ0 hσ1 ↦ ?_⟩
  obtain ⟨hT0, hT1⟩ := n71_gp2b_norm_tau ht ht1 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  set A := ‖cexp (V211.A1 / n71_tau t σ)‖
  have hA : 0 ≤ A := norm_nonneg _
  set B := C1 / t ^ 1 * A * Real.exp (-(n71_gam σ / T)) * Real.exp 13
  have hB : 0 ≤ B := by positivity
  set G : ℝ → ℝ := fun r ↦ B * Real.exp (-(1 / 45) * r ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by norm_num)).const_mul B
  set F : ℝ → ℂ := fun r ↦ V211.FI (n71_tau t σ)
      (n71_c_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6
  have hbd : ∀ r ∈ Ioi (0 : ℝ), ‖F r‖ ≤ G r := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    set u := n71_c_p + r * n71_c_w6
    have hu : 0 ≤ u.im := by rw [n71_gp2b_ray_im]; linarith
    have h := hC0 t σ u ht ht1 hσ0 hσ1 hu (n71_gp2b_ray_cond hr0 t)
    simp only [F]
    rw [norm_mul, n71_c_norm_w6, mul_one]
    refine h.trans ?_
    have he := n71_gp2b_ray_expo hσ0 hσ1 hT0 hT1 hr0
    have hE : Real.exp (-(n71_gp_g σ u / T)) * Real.exp (‖u‖ / 2) ≤
        Real.exp (-(n71_gam σ / T)) * Real.exp 13 * Real.exp (-(1 / 45) * r ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hC : C0 / t ≤ C1 / t ^ 1 := by
      rw [pow_one]; exact div_le_div_of_nonneg_right (le_max_left _ _) ht.le
    calc C0 / t * A * Real.exp (-(n71_gp_g σ u / T)) * Real.exp (‖u‖ / 2)
        = C0 / t * A * (Real.exp (-(n71_gp_g σ u / T)) * Real.exp (‖u‖ / 2)) := by ring
      _ ≤ C1 / t ^ 1 * A * (Real.exp (-(n71_gam σ / T)) * Real.exp 13 *
          Real.exp (-(1 / 45) * r ^ 2)) := by
          gcongr
      _ = G r := by simp only [G, B]; ring
  have hcont : ContinuousOn F (Ioi 0) := by
    intro r hr
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    have him : 0 < (n71_c_p + r * n71_c_w6 + ((t / 2 : ℝ) : ℂ) * I).im := by
      have : (n71_c_p + r * n71_c_w6 + ((t / 2 : ℝ) : ℂ) * I).im =
          (n71_c_p + r * n71_c_w6).im + t / 2 := by simp
      rw [this, n71_gp2b_ray_im]; linarith
    have hτ : 0 < (n71_tau t σ).re := by rw [n71_gp2b_tau_re]; exact ht
    have h1 := (n71_gp2b_contAt_FI hτ him).comp
      (f := fun r : ℝ ↦ n71_c_p + r * n71_c_w6 + ((t / 2 : ℝ) : ℂ) * I) (by fun_prop)
    exact (h1.mul continuousAt_const).continuousWithinAt
  have hint : IntegrableOn F (Ioi 0) :=
    Integrable.mono' hG.integrableOn (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hbd))
  refine ⟨hint, ?_⟩
  have h1 := norm_integral_le_of_norm_le hG.integrableOn
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hbd))
  have h2 : ∫ x in Ioi (0 : ℝ), G x ≤ ∫ x, G x :=
    setIntegral_le_integral hG (ae_of_all _ fun x ↦ by positivity)
  have h3 : ∫ x, G x = B * √(π / (1 / 45)) := by
    simp only [G]; rw [integral_const_mul, integral_gaussian]
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [h3]; simp only [B]; ring

end MockTheta.N71
