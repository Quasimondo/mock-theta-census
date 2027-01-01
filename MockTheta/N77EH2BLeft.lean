module

public import MockTheta.N77EH2BPt
public import MockTheta.MinusLaplaceB
public import MockTheta.N71C3Core
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 3: integrability on `ℝ + it/2` and the left tail

* `n77_e_hgp2b_g_real_ge`: `g(x) ≥ x²/112 − 0.11` on the real line (`Re f(x) ≥ (3/8)(x + π/6)²`
  by Lemma P187 (a), `Im f(x) = V/2 − Cl₂(x̂)/2 ≥ 0`, `1 ≤ m ≤ 9`);
* `n77_e_hgp2b_integrable`: `v ↦ 𝔦(v + it/2)` is integrable on `ℝ` (continuity, `n77_e_hgp2b_PtR`
  and the Gaussian decay of `e^{−g/|τ|}`);
* `n77_e_hgp2b_left`: if `g ≥ γ` on `(−∞, a]`, then
  `|∫_{−∞}^a 𝔦(v + it/2) dv| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−γ/|τ|}` (with
  `e^{−g/|τ|} ≤ e^{−γ/|τ|}e^{−(g − γ)/10.5}` since `|τ| ≤ 21t ≤ 10.5`).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

open MockTheta.V189

/-- `|τ| ≤ 21t ≤ 10.5` for `0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`, and `|τ| ≥ t > 0`. -/
lemma n77_e_hgp2b_norm_tau {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ0 : 0.35 ≤ σ)
    (hσ1 : σ ≤ 20) : 0 < ‖n71_tau t σ‖ ∧ ‖n71_tau t σ‖ ≤ 10.5 := by
  have hre := n77_e_hgp2b_tau_re t σ
  have him : (n71_tau t σ).im = t * σ := by simp [n71_tau]
  refine ⟨lt_of_lt_of_le ht (by have := Complex.re_le_norm (n71_tau t σ); rwa [hre] at this), ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him, abs_of_pos ht, abs_of_nonneg (by nlinarith)]
  nlinarith

/-- `g(x) ≥ x²/112 − 0.11` on the real line, `0.35 ≤ σ ≤ 20`. -/
lemma n77_e_hgp2b_g_real_ge {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) (x : ℝ) :
    x ^ 2 / 112 - 0.11 ≤ n71_gp_g σ x := by
  rw [n71_gp_g_eq]
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im_all x
  have hP := (lemmaP187_a).1 x
  have hCl := abs_le.1 (abs_Cl2_le (x + π / 2))
  rw [← V210.Vcl_eq] at hCl
  have hpi := Real.pi_lt_d4
  have hpi' := Real.pi_gt_d4
  set m := √(1 + σ ^ 2) with hm
  have hm1 : 1 ≤ m := by rw [hm, Real.one_le_sqrt]; nlinarith
  have hm9 : m ≤ 21 := by rw [hm, Real.sqrt_le_left (by norm_num)]; nlinarith
  have hR : 3 / 16 * x ^ 2 - 0.11 ≤ (n71_fi x).re := by
    rw [hre]; nlinarith [sq_nonneg (x + π / 3)]
  have hI : 0 ≤ (n71_fi x).im := by rw [him]; linarith [hCl.2]
  have hk0 : 0 < 1 / m := by positivity
  have hk1 : 1 / m ≤ 1 := by rw [div_le_one (by linarith)]; exact hm1
  have hk9 : 1 / 21 ≤ 1 / m := one_div_le_one_div_of_le (by linarith) hm9
  have h1 : 1 / m * (3 / 16 * x ^ 2 - 0.11) ≤ 1 / m * (n71_fi x).re :=
    mul_le_mul_of_nonneg_left hR hk0.le
  have h2 : 0 ≤ σ / m * (n71_fi x).im := mul_nonneg (div_nonneg (by linarith) (by linarith)) hI
  have h3 : 1 / 21 * (3 / 16 * x ^ 2) ≤ 1 / m * (3 / 16 * x ^ 2) :=
    mul_le_mul_of_nonneg_right hk9 (by positivity)
  nlinarith

/-- The exponent bound used for integrability. -/
lemma n77_e_hgp2b_expo1 {T g x : ℝ} (hT : 0 < T) (hT1 : T ≤ 10.5) (hg : x ^ 2 / 112 - 0.11 ≤ g) :
    -(g / T) + |x| / 2 ≤ 0.11 / T + 147 - 1 / 2352 * x ^ 2 := by
  have h1 : -(g / T) ≤ 0.11 / T - x ^ 2 / 112 / T := by
    rw [← sub_div, neg_le, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  have h2 : x ^ 2 / 1176 ≤ x ^ 2 / 112 / T := by
    rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg x]
  have h3 : |x| / 2 ≤ x ^ 2 / 2352 + 147 := by
    have := sq_nonneg (|x| - 588)
    rw [sub_sq, sq_abs] at this
    nlinarith
  linarith

/-- The exponent bound used for the left tail (`γ ≤ g`, `γ ≤ 1`). -/
lemma n77_e_hgp2b_expo2 {T g x γ : ℝ} (hT : 0 < T) (hT1 : T ≤ 10.5) (hg : x ^ 2 / 112 - 0.11 ≤ g)
    (hγ1 : γ ≤ 1) (hgγ : γ ≤ g) :
    -(g / T) + |x| / 2 ≤ -(γ / T) + 148 - 1 / 2352 * x ^ 2 := by
  have h1 : (g - γ) / 10.5 ≤ (g - γ) / T :=
    div_le_div_of_nonneg_left (by linarith) hT hT1
  have h2 : -(g / T) = -(γ / T) - (g - γ) / T := by ring
  have h3 := n77_e_hgp2b_expo1 (T := 10.5) (by norm_num) le_rfl hg
  rw [h2]
  have : -(g / 10.5) = -((g - γ) / 10.5) - γ / 10.5 := by ring
  norm_num at h1 h3 this ⊢
  linarith

/-- `𝔦(v + it/2)` is bounded by a Gaussian in `v` (with a constant `C1 ≥ 0` from `PtR`). -/
lemma n77_e_hgp2b_line_gauss : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ t σ x : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ →
    σ ≤ 20 → ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ ≤
      C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        Real.exp (-(n71_gp_g σ x / ‖n71_tau t σ‖) + |x| / 2) := by
  obtain ⟨C0, hC0⟩ := n77_e_hgp2b_PtR
  refine ⟨max C0 0, le_max_right _ _, fun t σ x ht ht2 hσ0 hσ1 ↦ ?_⟩
  refine (hC0 t σ x ht ht2 hσ0 hσ1).trans ?_
  rw [Real.exp_add, ← mul_assoc]
  gcongr
  exact le_max_left _ _

/-- Scope: `τ = t(1 + iσ)`, `𝔦 = V211.FI`, `0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`: the integrand of
Lemma P184 on the line `ℝ + it/2` is integrable. -/
theorem n77_e_hgp2b_integrable {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ0 : 0.35 ≤ σ)
    (hσ1 : σ ≤ 20) :
    Integrable (fun v : ℝ ↦ V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)) := by
  obtain ⟨C1, hC1, hC⟩ := n77_e_hgp2b_line_gauss
  obtain ⟨hT0, hT1⟩ := n77_e_hgp2b_norm_tau ht ht1 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  set B := C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (0.11 / T + 147)
  have hB : 0 ≤ B := by positivity
  have hcont : Continuous fun v : ℝ ↦ V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I) :=
    V211.SaddleData.continuous_FI_line (by rw [n77_e_hgp2b_tau_re]; exact ht) (by positivity)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 1 / 2352) (by norm_num)).const_mul B)
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  refine (hC t σ x ht ht1 hσ0 hσ1).trans ?_
  have he := n77_e_hgp2b_expo1 hT0 hT1 (n77_e_hgp2b_g_real_ge hσ0 hσ1 x)
  have hE : Real.exp (-(n71_gp_g σ x / T) + |x| / 2) ≤
      Real.exp (0.11 / T + 147) * Real.exp (-(1 / 2352) * x ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hA := norm_nonneg (cexp (V211.A1 / n71_tau t σ))
  calc C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n71_gp_g σ x / T) + |x| / 2)
      ≤ C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
        (Real.exp (0.11 / T + 147) * Real.exp (-(1 / 2352) * x ^ 2)) := by gcongr
    _ = _ := by simp only [B]; ring

/-- Scope: `τ = t(1 + iσ)`, `𝔦 = V211.FI`, `g = n71_gp_g`, the power `t^{−2}`: for `a ≤ 0` with
`g ≥ γ(σ)` on `(−∞, a]`, `|∫_{−∞}^a 𝔦(v + it/2) dv| ≤ C·t^{−2}·|e^{A₁/τ}|·e^{−γ/|τ|}`
(`0 < t ≤ 1/2`, `0.35 ≤ σ ≤ 20`); the left tail of step 3 of the proof of Lemma P286. -/
theorem n77_e_hgp2b_left : ∃ C : ℝ, ∃ k : ℕ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ →
    σ ≤ 20 → a ≤ 0 → (∀ x : ℝ, x ≤ a → n76_ss_gam σ ≤ n71_gp_g σ x) →
    ‖∫ v in Iic a, V211.FI (n71_tau t σ) ((v : ℂ) + (t / 2 : ℝ) * I)‖ ≤
      C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) := by
  obtain ⟨C1, hC1, hC⟩ := n77_e_hgp2b_line_gauss
  refine ⟨C1 * Real.exp 148 * √(π / (1 / 2352)), 2, fun t σ a ht ht1 hσ0 hσ1 _ ha ↦ ?_⟩
  obtain ⟨hT0, hT1⟩ := n77_e_hgp2b_norm_tau ht ht1 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  have hγ1 : n76_ss_gam σ ≤ 1 := (n77_e_hgam_le hσ0 hσ1).trans (by norm_num)
  set B := C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (-(n76_ss_gam σ / T)) *
    Real.exp 148
  have hB : 0 ≤ B := by positivity
  set G : ℝ → ℝ := fun x ↦ B * Real.exp (-(1 / 2352) * x ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq (by norm_num)).const_mul B
  have hbd : ∀ x ∈ Iic a, ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ ≤ G x := by
    intro x hx
    refine (hC t σ x ht ht1 hσ0 hσ1).trans ?_
    have he := n77_e_hgp2b_expo2 hT0 hT1 (n77_e_hgp2b_g_real_ge hσ0 hσ1 x) hγ1 (ha x hx)
    have hE : Real.exp (-(n71_gp_g σ x / T) + |x| / 2) ≤
        Real.exp (-(n76_ss_gam σ / T)) * Real.exp 148 * Real.exp (-(1 / 2352) * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hA := norm_nonneg (cexp (V211.A1 / n71_tau t σ))
    calc C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (-(n71_gp_g σ x / T) + |x| / 2)
        ≤ C1 / t ^ 2 * ‖cexp (V211.A1 / n71_tau t σ)‖ *
          (Real.exp (-(n76_ss_gam σ / T)) * Real.exp 148 * Real.exp (-(1 / 2352) * x ^ 2)) := by
          gcongr
      _ = G x := by simp only [G, B]; ring
  have h1 := norm_integral_le_of_norm_le hG.integrableOn
    ((ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ hbd))
  have h2 : ∫ x in Iic a, G x ≤ ∫ x, G x :=
    setIntegral_le_integral hG (ae_of_all _ fun x ↦ by positivity)
  have h3 : ∫ x, G x = B * √(π / (1 / 2352)) := by
    simp only [G]; rw [integral_const_mul, integral_gaussian]
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [h3]; simp only [B]; ring

end MockTheta.N77
