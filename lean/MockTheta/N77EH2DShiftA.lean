module

public import MockTheta.N71GP2DFI
public import MockTheta.N77EHReal
public import MockTheta.N71CC
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 1: integrability on the line and on `Γ_R`, the vertical piece

For fixed `τ = t(1 + iσ)`, `0 < t ≤ 1/2`, `σ ≥ 0`, with the crude bound of `N71GP2DFI`:

* the integrand on the line `Im u = t/2` is integrable (`n77_e_hgp2d_line_int`);
* the integrand on `Γ_R + it/2 = {p + re^{iπ/6} + it/2 : r ≥ 0}` is integrable
  (`n77_e_hgp2d_ray_int`): there `x² − y² + 2σxy ≥ r²/4 − 0.72`;
* the integral over the vertical segment from `X + it/2` to `q_R + it/2`, `q_R = p + Re^{iπ/6}`,
  `X = Re q_R`, tends to `0` as `R → ∞` (`n77_e_hgp2d_vert_tendsto`).
-/

@[expose] public section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- The constant `B(τ)/(1 − e^{−t/2})` of the crude bound. -/
def n77_e_hgp2d_C (t σ : ℝ) : ℝ := n71_gp2d_B (n71_tau t σ) / (1 - Real.exp (-(t / 2)))

lemma n77_e_hgp2d_C_nonneg {t : ℝ} (ht : 0 < t) (σ : ℝ) : 0 ≤ n77_e_hgp2d_C t σ := by
  have := Real.exp_lt_one_iff.2 (show -(t / 2) < 0 by linarith)
  exact div_nonneg (n71_gp2d_B_pos _).le (by linarith)

/-- The crude bound with a lower bound `A` of `x² − y² + 2σxy`. -/
lemma n77_e_hgp2d_FI_le_A {t σ : ℝ} (ht : 0 < t) {u : ℂ} (hu : t / 2 ≤ u.im) {A : ℝ}
    (hA : A ≤ u.re ^ 2 - u.im ^ 2 + 2 * σ * u.re * u.im) :
    ‖V211.FI (n71_tau t σ) u‖ ≤
      n77_e_hgp2d_C t σ * Real.exp (-(A / (2 * (t * (1 + σ ^ 2))))) := by
  refine (n71_gp2d_FI_le_tau ht (by positivity) hu).trans ?_
  have hC := n77_e_hgp2d_C_nonneg ht σ
  rw [n77_e_hgp2d_C] at hC ⊢
  gcongr

/-- `𝔦` along a path is continuous where the path stays in the upper half-plane. -/
lemma n77_e_hgp2d_contOn_path {τ : ℂ} (hτ : 0 < τ.re) {g : ℝ → ℂ} (hg : Continuous g) {S : Set ℝ}
    (hS : ∀ r ∈ S, 0 < (g r).im) : ContinuousOn (fun r ↦ V211.FI τ (g r)) S := fun r hr ↦
  ((n71_gp2d_contAt_FI hτ (hS r hr)).comp hg.continuousAt).continuousWithinAt

/-- The integrand on the line `Im u = t/2` is integrable. -/
lemma n77_e_hgp2d_line_int {t σ : ℝ} (ht : 0 < t) :
    Integrable (fun v : ℝ ↦ V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)) := by
  set T := t * (1 + σ ^ 2) with hTdef
  set L := t / 2 with hLdef
  have hT : 0 < T := by positivity
  have hb : 0 < 1 / (4 * T) := by positivity
  refine ((integrable_exp_neg_mul_sq hb).const_mul
    (n77_e_hgp2d_C t σ * Real.exp ((L ^ 2 + 2 * σ ^ 2 * L ^ 2) / (2 * T)))).mono' ?_
    (ae_of_all _ fun v ↦ ?_)
  · exact (V211.SaddleData.continuous_FI_line (n71_gp2d_tau_re ht σ)
      (by positivity : (0 : ℝ) < t / 2)).aestronglyMeasurable
  · have hre : ((v : ℂ) + (L : ℂ) * I).re = v := by simp
    have him : ((v : ℂ) + (L : ℂ) * I).im = L := by simp
    refine (n77_e_hgp2d_FI_le_A ht (by rw [him]) (A := v ^ 2 / 2 - (L ^ 2 + 2 * σ ^ 2 * L ^ 2))
      (by rw [hre, him]; nlinarith [sq_nonneg (v + 2 * σ * L)])).trans (le_of_eq ?_)
    rw [mul_assoc (n77_e_hgp2d_C t σ), ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- `Re e^{iπ/6} = √3/2`. -/
lemma n77_e_hgp2d_w6_re : n71_c_w6.re = √3 / 2 := by
  rw [n71_c_w6, exp_ofReal_mul_I_re, Real.cos_pi_div_six]

/-- The quadratic lower bound on `Γ_R` and on the vertical pieces. -/
lemma n77_e_hgp2d_quad {σ x y r : ℝ} (hσ : 0 ≤ σ) (hr : 0 ≤ r) (hx : r * (√3 / 2) ≤ x)
    (hy0 : 0 ≤ y) (hy : y ≤ r / 2 + 0.6) :
    r ^ 2 / 4 - 0.72 ≤ x ^ 2 - y ^ 2 + 2 * σ * x * y := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hx0 : 0 ≤ r * (√3 / 2) := by positivity
  have hx2 : 3 * r ^ 2 / 4 ≤ x ^ 2 := by
    have := mul_le_mul hx hx hx0 (hx0.trans hx)
    nlinarith
  have hy2 : y ^ 2 ≤ (r / 2 + 0.6) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  have hxy : 0 ≤ 2 * σ * x * y := by
    have := hx0.trans hx; positivity
  nlinarith [sq_nonneg (r / 2 - 0.6)]

lemma n77_e_hgp2d_ray_re (r L : ℝ) :
    (n76_kk_p + r * n71_c_w6 + (L : ℂ) * I).re = 0.475371213849 + r * (√3 / 2) := by
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_zero,
    mul_one, n77_e_hgp2d_w6_re, n71_c_w6_im]
  simp [n76_kk_p]; norm_num

lemma n77_e_hgp2d_ray_im (r L : ℝ) :
    (n76_kk_p + r * n71_c_w6 + (L : ℂ) * I).im = 0.347123554234 + r / 2 + L := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im,
    mul_one, n71_c_w6_im, mul_zero]
  simp [n76_kk_p]; norm_num; ring

/-- The integrand on `Γ_R + it/2` is integrable on `r > 0`. -/
lemma n77_e_hgp2d_ray_int {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : 0 ≤ σ) :
    IntegrableOn (fun r : ℝ ↦ V211.FI (n71_tau t σ)
      (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I) * n71_c_w6) (Ioi 0) := by
  set T := t * (1 + σ ^ 2) with hTdef
  have hT : 0 < T := by positivity
  have hb : 0 < 1 / (8 * T) := by positivity
  have hcont : ContinuousOn (fun r : ℝ ↦ V211.FI (n71_tau t σ)
      (n76_kk_p + r * n71_c_w6 + (t / 2 : ℝ) * I)) (Ioi 0) :=
    n77_e_hgp2d_contOn_path (n71_gp2d_tau_re ht σ) (by fun_prop) fun r hr ↦ by
      rw [n77_e_hgp2d_ray_im]; have : 0 < r := hr; linarith
  refine Integrable.mono' (((integrable_exp_neg_mul_sq hb).integrableOn).const_mul
    (n77_e_hgp2d_C t σ * Real.exp (0.72 / (2 * T))))
    ((hcont.mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr ↦ ?_))
  have hr : 0 < r := hr
  rw [norm_mul, n71_c_norm_w6, mul_one]
  refine (n77_e_hgp2d_FI_le_A ht (A := r ^ 2 / 4 - 0.72) (by rw [n77_e_hgp2d_ray_im]; linarith)
    (n77_e_hgp2d_quad hσ hr.le (by rw [n77_e_hgp2d_ray_re]; linarith)
      (by rw [n77_e_hgp2d_ray_im]; linarith) (by rw [n77_e_hgp2d_ray_im]; linarith))).trans
    (le_of_eq ?_)
  rw [mul_assoc (n77_e_hgp2d_C t σ), ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The bound on the vertical piece from `X + it/2` to `q_R + it/2`. -/
lemma n77_e_hgp2d_vert_le {t σ R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : 0 ≤ σ) (hR : 0 ≤ R) :
    ‖∫ s in (0 : ℝ)..(n76_kk_p + R * n71_c_w6).im, V211.FI (n71_tau t σ)
        (((n76_kk_p + R * n71_c_w6).re : ℂ) + (t / 2 : ℝ) * I + (s : ℂ) * I) * I‖ ≤
      n77_e_hgp2d_C t σ * Real.exp (-((R ^ 2 / 4 - 0.72) / (2 * (t * (1 + σ ^ 2))))) *
        |(n76_kk_p + R * n71_c_w6).im - 0| := by
  have hre : (n76_kk_p + R * n71_c_w6).re = 0.475371213849 + R * (√3 / 2) := by
    simpa using n77_e_hgp2d_ray_re R 0
  have him : (n76_kk_p + R * n71_c_w6).im = 0.347123554234 + R / 2 := by
    simpa using n77_e_hgp2d_ray_im R 0
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [uIoc_of_le (by rw [him]; linarith)] at hs
  obtain ⟨hs0, hs1⟩ := hs
  rw [norm_mul, Complex.norm_I, mul_one]
  set u : ℂ := ((n76_kk_p + R * n71_c_w6).re : ℂ) + (t / 2 : ℝ) * I + (s : ℂ) * I
  have hure : u.re = 0.475371213849 + R * (√3 / 2) := by simp [u, hre]
  have huim : u.im = t / 2 + s := by simp [u]
  exact n77_e_hgp2d_FI_le_A ht (by rw [huim]; linarith)
    (n77_e_hgp2d_quad hσ hR (by rw [hure]; linarith) (by rw [huim]; linarith)
      (by rw [huim]; rw [him] at hs1; linarith))

/-- `(c + R/2)·e^{−aR²} → 0` as `R → ∞` (`a > 0`). -/
lemma n77_e_hgp2d_tendsto_aux {a c : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ (c + R / 2) * Real.exp (-(a * R ^ 2))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  simp only [Real.rpow_one, Real.rpow_zero, one_mul] at h1 h0
  have hlim : Tendsto (fun R : ℝ ↦ |c| * Real.exp (-a * R) + 1 / 2 * (R * Real.exp (-a * R)))
      atTop (𝓝 0) := by
    have := (h0.const_mul |c|).add (h1.const_mul (1 / 2))
    rwa [mul_zero, mul_zero, add_zero] at this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have he : Real.exp (-(a * R ^ 2)) ≤ Real.exp (-a * R) := by
    apply Real.exp_le_exp.2
    have : a * R ≤ a * R ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ ha.le; nlinarith
    linarith
  have hE := Real.exp_pos (-(a * R ^ 2))
  have hc : |c + R / 2| ≤ |c| + R / 2 :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ R / 2)])
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hE]
  calc |c + R / 2| * Real.exp (-(a * R ^ 2)) ≤ (|c| + R / 2) * Real.exp (-a * R) :=
        mul_le_mul hc he hE.le (by positivity)
    _ = _ := by ring

/-- The vertical piece tends to `0` as `R = n → ∞`. -/
lemma n77_e_hgp2d_vert_tendsto {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : 0 ≤ σ) :
    Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(n76_kk_p + (n : ℝ) * n71_c_w6).im,
      V211.FI (n71_tau t σ)
        (((n76_kk_p + (n : ℝ) * n71_c_w6).re : ℂ) + (t / 2 : ℝ) * I + (s : ℂ) * I) * I)
      atTop (𝓝 0) := by
  set T := t * (1 + σ ^ 2)
  have hT : 0 < T := by positivity
  have ha : 0 < 1 / (8 * T) := by positivity
  have hlim := ((n77_e_hgp2d_tendsto_aux (c := 0.347123554234) ha).const_mul
    (n77_e_hgp2d_C t σ * Real.exp (0.72 / (2 * T)))).comp tendsto_natCast_atTop_atTop
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  have hR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (n77_e_hgp2d_vert_le ht ht1 hσ hR).trans (le_of_eq ?_)
  have him : (n76_kk_p + (n : ℝ) * n71_c_w6).im = 0.347123554234 + n / 2 := by
    simpa using n77_e_hgp2d_ray_im (n : ℝ) 0
  rw [him, sub_zero, abs_of_nonneg (by positivity)]
  simp only [Function.comp]
  have e : -(((n : ℝ) ^ 2 / 4 - 0.72) / (2 * T)) = 0.72 / (2 * T) + -(1 / (8 * T) * n ^ 2) := by
    field_simp; ring
  rw [e, Real.exp_add]
  ring

end MockTheta.N77
