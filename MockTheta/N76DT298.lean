module

public import MockTheta.N76DCore
public import MockTheta.N63EThm
import Mathlib.Tactic

/-!
# v265 Theorem 298: the kernel term at an angle

Notation of v265 §0: `x = |x|e^{iε}`, `0 ≤ ε ≤ 60°`, `b = √x`, `t = −2πix`, `z = e^{2πia}`,
`γ = log 2/(2π)`, `P = N33.n33_P x` (`= n21_P x` for `Im x > 0`), `I(u) = n29_FI (π/18) x u`,
`J(u) = n29_FJ (π/18) x u` (the integrals of v12 along `e^{−iπ/18}ℝ` in `y`; they do not depend
on the admissible direction, `N33.n33_indep`), `0 < θ ≤ 45°`, `θ_s = θ + ε ≤ 85°`.

* `n76_core`: `|∫ D_m(r)·e_s dr − π/sin(π(m − iγ))| ≤ K|x|` (from `n76_D_bound` and the logistic
  integral `QSeries.Analytic.integral_logistic_line`);
* `n76_P_div`: `P·x/(2πb·e^{πi/(24x)}) = e^{t/6}/(2√2π)`;
* `n76_thm298` (tagged): v265 Theorem 298 (a), (b).
-/

@[expose] public section

open Complex Set MeasureTheory Filter QSeries.Analytic QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N46
  MockTheta.N49 MockTheta.N54 MockTheta.N63

/-- **The endpoint asymptotics** on `ℓ_θ` at complex `x`, uniformly in `x`, `θ` and `m`. -/
theorem n76_core {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → 0 ≤ arg x → arg x ≤ π / 3 →
      ∀ θ : ℝ, 0 < θ → θ ≤ π / 4 → θ + arg x ≤ 17 * π / 36 → ∀ m : ℝ,
      η₀ ≤ m * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x) →
      η₀ ≤ (1 - m) * Real.cos (θ + arg x) + n45_gamma * Real.sin (θ + arg x) →
      ‖(∫ r : ℝ, n76_D x θ m r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))) -
          π / Complex.sin (π * ((m : ℂ) - n45_gamma * I))‖ ≤ K * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK, hD⟩ := n76_D_bound hη₀
  set η := n76_eta η₀
  have hη : 0 < η := n76_eta_pos hη₀
  have hη4 : 0 < η / 4 := by positivity
  refine ⟨K * (2 / (η / 4)), by positivity, ?_⟩
  intro x hx0 hx4 harg0 harg θ hθ0 hθ hs m hL hR
  have hθs0 : 0 < θ + arg x := by linarith
  have hθs1 : θ + arg x < π / 2 := by linarith
  have hc : 0 < Real.cos (θ + arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθs1⟩
  have hsn : 0 < Real.sin (θ + arg x) := Real.sin_pos_of_pos_of_lt_pi hθs0 (by linarith)
  set es := cexp (-(((θ + arg x : ℝ) : ℂ) * I))
  set μ : ℂ := (m : ℂ) - n45_gamma * I with hμ
  have hμre : μ.re = m := by simp [μ]
  have hμim : μ.im = -n45_gamma := by simp [μ]
  have he : 0 < es.re := by rw [n63_e_u_re]; exact hc
  have h1 : 0 < (μ * es).re := by
    rw [n63_e_re_mu_e, hμre, hμim]; nlinarith
  have h2 : ((μ - 1) * es).re < 0 := by
    rw [n63_e_re_mu_e, Complex.sub_re, Complex.sub_im, hμre, hμim]
    simp only [Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  obtain ⟨hli, hlv⟩ := integral_logistic_line he h1 h2
  have hbound : ∀ r : ℝ, ‖n76_D x θ m r * es - logisticKer μ ((r : ℂ) * es) * es‖ ≤
      K * ‖x‖ * Real.exp (-(η / 4 * |r|)) := fun r ↦ by
    rw [← sub_mul, norm_mul, n63_e_norm_e, mul_one]
    exact hD x hx0 hx4 harg0 harg θ hθ0 hθ hs m hL hR r
  have hcont : Continuous fun r : ℝ ↦ n76_D x θ m r * es :=
    (n76_D_cont hx0 hx4 harg0 harg hθ0 hθs1 m).mul continuous_const
  have hdiff : Integrable fun r : ℝ ↦ n76_D x θ m r * es - logisticKer μ ((r : ℂ) * es) * es :=
    ((integrable_exp_neg_mul_abs hη4).const_mul (K * ‖x‖)).mono'
      (hcont.aestronglyMeasurable.sub hli.aestronglyMeasurable)
      (Eventually.of_forall hbound)
  have hDi : Integrable fun r : ℝ ↦ n76_D x θ m r * es := by
    refine (hdiff.add hli).congr (Eventually.of_forall fun r ↦ ?_)
    simp
  have hrep : (∫ r : ℝ, n76_D x θ m r * es) - π / Complex.sin (π * μ) =
      ∫ r : ℝ, (n76_D x θ m r * es - logisticKer μ ((r : ℂ) * es) * es) := by
    rw [integral_sub hDi hli, hlv]
  rw [hrep]
  calc ‖∫ r : ℝ, (n76_D x θ m r * es - logisticKer μ ((r : ℂ) * es) * es)‖ ≤
      ∫ r : ℝ, K * ‖x‖ * Real.exp (-(η / 4 * |r|)) :=
        norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hη4).const_mul _)
          (Eventually.of_forall hbound)
    _ = K * (2 / (η / 4)) * ‖x‖ := by
        rw [integral_const_mul, integral_exp_neg_mul_abs hη4]; ring

/-- `P·x/(2πb·e^{πi/(24x)}) = e^{t/6}/(2√2π)`, `e^{t/6} = q^{−1/6} = qOf(−x/6)`. -/
lemma n76_P_div {x : ℂ} (hxr : 0 < x.re) :
    n33_P x * x / (2 * π * z9_b x * cexp (π * I / (24 * x))) =
      qOf (-x / 6) / (2 * (√2 : ℝ) * π) := by
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hx0 := n29_ne_zero_of_re hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < √2).ne'
  have e : qOf (1 / (48 * x)) = cexp (π * I / (24 * x)) := by
    unfold qOf; congr 1; field_simp; ring
  rw [n33_P, e]
  have hc := Complex.exp_ne_zero (π * I / (24 * x))
  generalize qOf (-x / 6) = Q
  generalize cexp (π * I / (24 * x)) = C at hc ⊢
  generalize z9_b x = B at hb hb2 ⊢
  subst hb2
  field_simp

/-- `|e^{t/6} − 1| ≤ 3|x|` and `|e^{t/6}| ≤ 2` for `|x| ≤ ¼`. -/
lemma n76_q_bounds {x : ℂ} (hx4 : ‖x‖ ≤ 1 / 4) :
    ‖qOf (-x / 6) - 1‖ ≤ 3 * ‖x‖ ∧ ‖qOf (-x / 6)‖ ≤ 2 := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d4
  have hz : ‖2 * π * I * (-x / 6)‖ = π / 3 * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, norm_div, norm_neg,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat, Complex.norm_ofNat]; ring
  have hz1 : ‖2 * π * I * (-x / 6)‖ ≤ 1 := by rw [hz]; nlinarith [norm_nonneg x]
  unfold qOf
  constructor
  · refine (Complex.norm_exp_sub_one_le hz1).trans ?_
    rw [hz]; nlinarith [norm_nonneg x]
  · have := Complex.norm_exp_sub_one_le hz1
    have h3 := norm_le_norm_add_norm_sub' (cexp (2 * π * I * (-x / 6))) 1
    rw [norm_one] at h3
    nlinarith [norm_nonneg x]

/-- The final step: `|i e^{−πia}/(2√2π)·(qY − S)|` with `|Y − S| ≤ K|x|`. -/
lemma n76_final {x : ℂ} (hx4 : ‖x‖ ≤ 1 / 4) (a : ℝ) {K : ℝ} (hK : 0 ≤ K) {Y : ℂ}
    (hY : ‖Y - π / Complex.sin (π * ((a : ℂ) - n45_gamma * I))‖ ≤ K * ‖x‖) :
    ‖I * cexp (-(π * I * a)) * (qOf (-x / 6) / (2 * (√2 : ℝ) * π)) * Y -
        1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ (K + 4 * π) * ‖x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hS, hval⟩ := n63_e_S a
  set S := (π : ℂ) / Complex.sin (π * ((a : ℂ) - n45_gamma * I))
  obtain ⟨hq1, hq⟩ := n76_q_bounds hx4
  set q := qOf (-x / 6)
  have hs2 : (0 : ℝ) < 2 * √2 * π := by positivity
  have hn : ‖I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π)‖ = 1 / (2 * √2 * π) := by
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_exp]
    simp only [neg_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      neg_zero, Real.exp_zero, one_mul]
    rw [show (2 * (√2 : ℝ) * π : ℂ) = ((2 * √2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hs2.le]
  have e : I * cexp (-(π * I * a)) * (q / (2 * (√2 : ℝ) * π)) * Y -
      1 / (1 - 2 * cexp (2 * π * I * a)) =
      I * cexp (-(π * I * a)) / (2 * (√2 : ℝ) * π) * (q * (Y - S) + (q - 1) * S) := by
    rw [← hval]; ring
  rw [e, norm_mul, hn]
  have h1 : ‖q * (Y - S) + (q - 1) * S‖ ≤ 2 * (K * ‖x‖) + 3 * ‖x‖ * (2 * √2 * π) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul hq hY (norm_nonneg _) (by norm_num)
    · exact mul_le_mul hq1 hS (norm_nonneg _) (by positivity)
  calc 1 / (2 * √2 * π) * ‖q * (Y - S) + (q - 1) * S‖ ≤
      1 / (2 * √2 * π) * (2 * (K * ‖x‖) + 3 * ‖x‖ * (2 * √2 * π)) := by gcongr
    _ = K / (√2 * π) * ‖x‖ + 3 * ‖x‖ := by field_simp
    _ ≤ (K + 4 * π) * ‖x‖ := by
        have h2 : (1 : ℝ) ≤ √2 * π := by
          have : (1 : ℝ) ≤ √2 := by
            rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [Real.pi_gt_three]
        have h3 : K / (√2 * π) ≤ K := div_le_self hK h2
        have hx := norm_nonneg x
        nlinarith [Real.pi_gt_three]

/-- `P·|x|·∫ f_m(|x|re)·k(re_s)·e dr = e^{t/6}/(2√2π)·∫ D_m(r)·e_s dr`. -/
lemma n76_PJ {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (θ m : ℝ) :
    n33_P x * (‖x‖ * ∫ r : ℝ, n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
        (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ * cexp (-((θ : ℂ) * I))) =
      qOf (-x / 6) / (2 * (√2 : ℝ) * π) *
        ∫ r : ℝ, n76_D x θ m r * cexp (-(((θ + arg x : ℝ) : ℂ) * I)) := by
  have hb := n29_b_ne hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hc := Complex.exp_ne_zero (π * I / (24 * x))
  have hB : 2 * π * z9_b x * cexp (π * I / (24 * x)) ≠ 0 := by simp [hb, hpi, hc]
  set g : ℝ → ℂ := fun r ↦ n76_dF x m (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
    (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ with hg
  have hD : ∀ r, n76_D x θ m r = (2 * π * z9_b x * cexp (π * I / (24 * x))) * g r := fun r ↦ by
    simp only [n76_D, hg]; ring
  have hdir := n76_dir_x hx0 θ
  rw [integral_mul_const, integral_mul_const, funext hD, integral_const_mul, ← n76_P_div hxr]
  have hx : ((‖x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) = x * cexp (-(((θ + arg x : ℝ) : ℂ) * I)) := by
    rw [← hdir]; field_simp
  calc n33_P x * (((‖x‖ : ℝ) : ℂ) * ((∫ r, g r) * cexp (-((θ : ℂ) * I)))) =
      n33_P x * (∫ r, g r) * (((‖x‖ : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) := by ring
    _ = _ := by rw [hx]; field_simp

/-- **v265 Theorem 298.** Let `η₀ > 0`. There are `C` and `x₀ > 0` such that for all
`0 ≤ ε ≤ 60°`, `0 < θ ≤ 45°` with `θ_s = θ + ε ≤ 85°`, all `0 < |x| ≤ x₀` with `arg x = ε`, and all
`0 < a ≤ 1`: (a) if `γ sin θ_s − a cos θ_s ≥ η₀` and `(1 + a) cos θ_s − γ sin θ_s ≥ η₀`, then
`|i·P·e^{−πia}·(J(a/b) − I(a/b)) − 1/(1 − 2z)| ≤ C|x|`; (b) if `a cos θ_s − γ sin θ_s ≥ η₀` and
`γ sin θ_s ≥ η₀`, then `|i·P·e^{−πia}·J(a/b) − 1/(1 − 2z)| ≤ C|x|`.

Scope: `x₀ = ¼`; `P = N33.n33_P x`, `I(u) = n29_FI (π/18) x u`, `J(u) = n29_FJ (π/18) x u` (the
integrals over the line `Λ₀` of v12), `γ = n45_gamma`, `z = e^{2πia}`. The turn to `ℓ_θ` uses the
independence of the line (`N33.n33_indep`) instead of the arcs of the text; Lemma P359 is
`n76_lemmaP359`, Lemma P360 is `N46.n46_lemmaP360`, v19 Lemma B (ii) is `N49.n49_lemmaB_ii_cone`.
[formalises: v265 Theorem 298] -/
theorem n76_thm298 {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₀ → 0 ≤ arg x → arg x ≤ π / 3 →
      ∀ θ : ℝ, 0 < θ → θ ≤ π / 4 → θ + arg x ≤ 17 * π / 36 → ∀ a : ℝ, 0 < a → a ≤ 1 →
      (η₀ ≤ n45_gamma * Real.sin (θ + arg x) - a * Real.cos (θ + arg x) →
        η₀ ≤ (1 + a) * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x) →
        ‖I * n33_P x * cexp (-(π * I * a)) *
            (n29_FJ (π / 18) x (a / z9_b x) - n29_FI (π / 18) x (a / z9_b x)) -
          1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C * ‖x‖) ∧
      (η₀ ≤ a * Real.cos (θ + arg x) - n45_gamma * Real.sin (θ + arg x) →
        η₀ ≤ n45_gamma * Real.sin (θ + arg x) →
        ‖I * n33_P x * cexp (-(π * I * a)) * n29_FJ (π / 18) x (a / z9_b x) -
          1 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C * ‖x‖) := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK, hcore⟩ := n76_core hη₀
  refine ⟨K + 4 * π, 1 / 4, by positivity, by norm_num, ?_⟩
  intro x hx0 hx4 harg0 harg θ hθ0 hθ hs a ha0 ha1
  obtain ⟨-, hxr, -, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  have hθs1 : θ + arg x < π / 2 := by linarith
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbarg : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
  have hind := n33_indep hslit (δ₁ := π / 18) (δ₂ := θ + arg x / 2) (by positivity)
    (by rw [hbarg]; linarith) (by linarith) (by rw [hbarg]; linarith) (a / z9_b x)
  have hcs : 0 ≤ Real.cos (θ + arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  constructor
  · intro h1 h2
    rw [hind.1, hind.2, n76_JmI_line hx0 hx4 harg0 harg hθ0 hθs1 a]
    have hc := hcore x hx0 hx4 harg0 harg θ hθ0 hθ hs (a + 1) (by push_cast; linarith)
      (by push_cast; linarith)
    set Y' := ∫ r : ℝ, n76_D x θ (a + 1) r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))
    have hsin : Complex.sin (π * (((a + 1 : ℝ) : ℂ) - n45_gamma * I)) =
        -Complex.sin (π * ((a : ℂ) - n45_gamma * I)) := by
      rw [← Complex.sin_add_pi]; congr 1; push_cast; ring
    have hY : ‖-Y' - π / Complex.sin (π * ((a : ℂ) - n45_gamma * I))‖ ≤ K * ‖x‖ := by
      rw [hsin, div_neg] at hc
      rw [← norm_neg]; convert hc using 2; ring
    have e : I * n33_P x * cexp (-(π * I * a)) *
        -(‖x‖ * ∫ r : ℝ, n76_dF x (a + 1) (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
          (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ * cexp (-((θ : ℂ) * I))) =
        I * cexp (-(π * I * a)) * (qOf (-x / 6) / (2 * (√2 : ℝ) * π)) * -Y' := by
      have := n76_PJ hx0 hxr θ (a + 1)
      linear_combination (-(I * cexp (-(π * I * a)))) * this
    rw [e]
    exact n76_final hx4 a hK.le hY
  · intro h1 h2
    rw [hind.2, n76_FJ_line hx0 hx4 harg0 harg]
    have hc := hcore x hx0 hx4 harg0 harg θ hθ0 hθ hs a h1 (by nlinarith)
    have e : I * n33_P x * cexp (-(π * I * a)) *
        (‖x‖ * ∫ r : ℝ, n76_dF x a (((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) *
          (1 + cexp (r * cexp (-(((θ + arg x : ℝ) : ℂ) * I))))⁻¹ * cexp (-((θ : ℂ) * I))) =
        I * cexp (-(π * I * a)) * (qOf (-x / 6) / (2 * (√2 : ℝ) * π)) *
          ∫ r : ℝ, n76_D x θ a r * cexp (-(((θ + arg x : ℝ) : ℂ) * I)) := by
      have := n76_PJ hx0 hxr θ a
      linear_combination (I * cexp (-(π * I * a))) * this
    rw [e]
    exact n76_final hx4 a hK.le hc

end MockTheta.N76
