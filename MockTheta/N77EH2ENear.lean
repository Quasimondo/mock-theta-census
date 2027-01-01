module

public import MockTheta.N77EH2BRay
public import MockTheta.N77EH2CModel
public import MockTheta.N77EH2ALam
public import MockTheta.N77EHPaths
public import MockTheta.N71EP270s4
public import MockTheta.N71C3E5
public import MockTheta.N71CV
public import MockTheta.N77EH2CPoly
public import MockTheta.N77EH2AXm
import Mathlib.Tactic

/-!
# v225, Lemma P286, steps 3 and 4: `Λ_R` beyond `P⁺` and the near part `N`

For `τ = t(1 + iσ)`, `φ = arctan σ`, `T = |τ|`, `0.35 ≤ σ ≤ 20`:

* `n77_e_hgp2e_cond`: for `x₀ ≤ Re u ≤ 0.55`, `Im u ≥ 0`, `s ≥ 0`: `|1 − i·e^{i(u + is)}| ≥ 1/2`
  (the real part is `1 + e^{−Im u − s}sin(Re u) ≥ 1/2`), so the bound (★★) off the real line
  (`n77_e_hgp2b_PtU`) applies on `Λ_R`;
* `n77_e_hgp2e_far`: the part of `Λ_R + it/2` beyond `P⁺` (`y⁺ ≤ y ≤ y*`, where
  `g = (y/y⁺)²γ ≥ γ`) is `O(t^{−1}|e^{A₁/τ}|e^{−γ/T})` (step 3);
* `n77_e_hgp2e_near_real`, `n77_e_hgp2e_near_lam`: on `[a, x₀] + it/2` (`x_♭ ≤ a`) and on
  `Λ_R[x₀, P⁺] + it/2` the difference `𝔦 − 𝔐` integrates to `O(t^{−k}|e^{A₁/τ}|e^{−γ/T})`
  (step 4: `|𝔦 − 𝔐| ≤ 2e²|𝔦||z̃₀|`, `|z̃₀| = e^{−π·Re(û′e^{−iφ})/T}`, with (e5) on the real part
  and `g ≥ 0`, (e4) on `Λ_R`).
-/

@[expose] public section

open Complex Set Metric MeasureTheory
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-- `|1 − i·e^{i(u + is)}| ≥ 1/2` for `−π/6 ≤ Re u ≤ 0.75`, `Im u ≥ 0`, `s ≥ 0`. -/
lemma n77_e_hgp2e_cond {u : ℂ} (h1 : -(π / 6) ≤ u.re) (h2 : u.re ≤ 0.75) (h3 : 0 ≤ u.im)
    {s : ℝ} (hs : 0 ≤ s) : 1 / 2 ≤ ‖1 - I * cexp (I * (u + (s : ℂ) * I))‖ := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hre : (1 - I * cexp (I * (u + (s : ℂ) * I))).re =
      1 + Real.exp (-(u.im + s)) * Real.sin u.re := by
    simp [Complex.exp_re, Complex.exp_im, mul_re, mul_im]
  have hsin : -(1 / 2) ≤ Real.sin u.re := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(π / 6)) (y := u.re) (by linarith)
      (by linarith) h1
    rwa [Real.sin_neg, Real.sin_pi_div_six] at this
  have he : Real.exp (-(u.im + s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-(u.im + s))
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [hre]; nlinarith

/-- The points of `Λ_R`: `u(y·e^{iθ*/2}) ∈ G″`, `Im ≥ 0`, `Re ≥ x₀`. -/
lemma n77_e_hgp2e_lam_pt {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ n77_e_ys) :
    M.u (y * n77_e_eh) ∈ n76_kk_Gpp ∧ 0 ≤ (M.u (y * n77_e_eh)).im ∧
      -(π / 6) ≤ (M.u (y * n77_e_eh)).re ∧ ‖M.u (y * n77_e_eh)‖ ≤ 3 := by
  have hG := (n77_e_hgp_f_lam hρ M hy0 hy).2.1
  have hL := n77_e_hgp2a_LamR hρ M
  have h2 : 0 ≤ (M.u (y * n77_e_eh)).im ∧ -(π / 6) ≤ (M.u (y * n77_e_eh)).re := by
    rcases hy0.eq_or_lt with h | h
    · subst h; simp [M.zero]
    · have := hL.2 y ⟨h, hy⟩
      exact ⟨this.1.le, this.2.le⟩
  refine ⟨hG, h2.1, h2.2, ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have a1 : |(M.u (y * n77_e_eh)).re| ≤ 1.54 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |(M.u (y * n77_e_eh)).im| ≤ 1.2 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im (M.u (y * n77_e_eh))]

/-- `g` on `Λ_R`: `g(u(y·e^{iθ*/2})) = (y/y⁺)²·γ`. -/
lemma n77_e_hgp2e_g_lam {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {σ : ℝ} (hσ0 : 0.35 ≤ σ)
    (hσ1 : σ ≤ 20) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ n77_e_ys) :
    n71_gp_g σ (M.u (y * n77_e_eh)) = y ^ 2 / n77_e_yp σ ^ 2 * n76_ss_gam σ := by
  obtain ⟨-, hXre, -, -, -, hyp0, -, hXeq⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  have hf := (n77_e_hgp_f_lam hρ M hy0 hy).2.2
  have hyp2 : n77_e_yp σ ^ 2 ≠ 0 := by positivity
  rw [n71_gp_g, hf, ← hXre, ← hXeq]
  have e : ∀ r : ℝ, (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (((r ^ 2 / 2 : ℝ) : ℂ) *
      cexp (n76_ss_th * I))).re =
      r ^ 2 / 2 * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * cexp (n76_ss_th * I)).re := by
    intro r
    rw [mul_left_comm, re_ofReal_mul]
  rw [e, e]
  field_simp

/-- `|e^{−2π²/τ}| ≤ 1/2` for `0 < t ≤ 1/1000`, `σ ≤ 20`. -/
lemma n77_e_hgp2e_p_le {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    ‖cexp (-(2 * π ^ 2) / n71_tau t σ)‖ ≤ 1 / 2 := by
  have hp := Real.pi_gt_three
  rw [Complex.norm_exp]
  have hre : (-(2 * (π : ℂ) ^ 2) / n71_tau t σ).re = -(2 * π ^ 2) / (t * (1 + σ ^ 2)) := by
    rw [Complex.div_re]
    have h1 : (-(2 * (π : ℂ) ^ 2)).re = -(2 * π ^ 2) := by
      rw [show (-(2 * (π : ℂ) ^ 2)) = ((-(2 * π ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    have h2 : (-(2 * (π : ℂ) ^ 2)).im = 0 := by
      rw [show (-(2 * (π : ℂ) ^ 2)) = ((-(2 * π ^ 2) : ℝ) : ℂ) by push_cast; ring, ofReal_im]
    have h3 : (n71_tau t σ).re = t := by simp [n71_tau]
    have h4 : Complex.normSq (n71_tau t σ) = t ^ 2 * (1 + σ ^ 2) := by
      rw [Complex.normSq_apply]; simp [n71_tau]; ring
    rw [h1, h2, h3, h4, zero_mul, zero_div, add_zero]
    have : t ≠ 0 := ht.ne'
    field_simp
  rw [hre]
  refine le_trans (Real.exp_le_exp.2 (?_ : _ ≤ (-1 : ℝ))) Real.exp_neg_one_lt_half.le
  have hd : 0 < t * (1 + σ ^ 2) := by positivity
  have hd1 : t * (1 + σ ^ 2) ≤ 2 * π ^ 2 := by nlinarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hd]
  linarith

/-- `Re(we^{−iφ}) = (Re w + σ·Im w)/m`, `φ = arctan σ`, `m = (1 + σ²)^{1/2}`. -/
lemma n77_e_hgp2e_re_rot (σ : ℝ) (w : ℂ) :
    (w * cexp (-((Real.arctan σ : ℝ) * I))).re =
      1 / √(1 + σ ^ 2) * w.re + σ / √(1 + σ ^ 2) * w.im := by
  rw [show -((Real.arctan σ : ℂ) * I) = ((-Real.arctan σ : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
    Real.cos_arctan, Real.sin_arctan]
  ring

/-- `y* ≤ 0.979` (`|Ξ*| ≤ 0.4701`). -/
lemma n77_e_hgp2e_ys_le : n77_e_ys ≤ 0.979 :=
  n77_e_hgp2c_sqrt_le (by linarith [n77_e_hgp_Xi_norm.2])

/-- `|u′(y·e^{iθ*/2})| ≤ D` for `0 ≤ y ≤ y*`. -/
lemma n77_e_hgp2e_deriv_lam {D : ℝ} {ρ : ℝ} (M : n77_e_MorseInv ρ)
    (hD : ∀ s ∈ closedBall (0 : ℂ) 0.979, ‖deriv M.u s‖ ≤ D) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ n77_e_ys) : ‖deriv M.u (y * n77_e_eh)‖ ≤ D := by
  refine hD _ (mem_closedBall_zero_iff.2 ?_)
  rw [norm_mul, n77_e_hgp2a_eh_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0]
  exact hy.trans n77_e_hgp2e_ys_le

/-- Scope: `τ = t(1 + iσ)`, `Λ_R : y ↦ u(y·e^{iθ*/2})` for a Morse coordinate with
`ρ ≥ 0.482`; the part of `Λ_R + it/2` beyond `P⁺` (`y⁺ ≤ y ≤ y*`) is
`O(t^{−1}|e^{A₁/τ}|e^{−γ/|τ|})`: the `Λ_R` part of step 3 of the proof of Lemma P286. -/
theorem n77_e_hgp2e_far {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → 0.35 ≤ σ → σ ≤ 20 →
      ‖∫ y in (n77_e_yp σ)..n77_e_ys, V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) := by
  obtain ⟨C0, hC0⟩ := n77_e_hgp2b_PtU
  obtain ⟨-, D, hD0, hD⟩ := n77_e_hgp2c_deriv_le hρ M
  set C1 := max C0 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  refine ⟨C1 * Real.exp (3 / 2) * D, 1, fun t σ ht ht2 hσ0 hσ1 ↦ ?_⟩
  obtain ⟨-, -, -, -, -, hyp0, hyps, -⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  obtain ⟨hT0, -⟩ := n77_e_hgp2b_norm_tau ht ht2 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  set A := ‖cexp (V211.A1 / n71_tau t σ)‖
  set γ := n76_ss_gam σ
  have hγ := n77_e_hgam_pos σ
  set B := C1 * Real.exp (3 / 2) * D / t ^ 1 * A * Real.exp (-(γ / T)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ y ∈ Ι (n77_e_yp σ) n77_e_ys, ‖V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
      (t / 2 : ℝ) * I) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤ B := by
    intro y hy
    rw [uIoc_of_le hyps] at hy
    have hy0 : 0 ≤ y := hyp0.le.trans hy.1.le
    obtain ⟨hG, him, hre, hn⟩ := n77_e_hgp2e_lam_pt hρ M hy0 hy.2
    set u := M.u (y * n77_e_eh)
    have hcond : ∀ s ∈ Icc (0 : ℝ) (t / 2), 1 / 4 ≤ ‖1 - I * cexp (I * (u + (s : ℂ) * I))‖ :=
      fun s hs ↦ le_trans (by norm_num) (n77_e_hgp2e_cond hre (by linarith [hG.2.1]) him hs.1)
    have h := hC0 t σ u ht ht2 hσ0 hσ1 him hcond
    have hg : γ ≤ n71_gp_g σ u := by
      rw [n77_e_hgp2e_g_lam hρ M hσ0 hσ1 hy0 hy.2]
      have h1 : 1 ≤ y ^ 2 / n77_e_yp σ ^ 2 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hyp0.le hy.1.le 2
      nlinarith
    have hd := n77_e_hgp2e_deriv_lam M hD hy0 hy.2
    have e1 : C0 / t ≤ C1 / t ^ 1 := by
      rw [pow_one]; exact div_le_div_of_nonneg_right (le_max_left _ _) ht.le
    have e2 : Real.exp (-(n71_gp_g σ u / T)) ≤ Real.exp (-(γ / T)) :=
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hg hT0.le))
    have e3 : Real.exp (‖u‖ / 2) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
    rw [norm_mul, norm_mul, n77_e_hgp2a_eh_norm, mul_one]
    calc ‖V211.FI (n71_tau t σ) (u + (t / 2 : ℝ) * I)‖ * ‖deriv M.u (y * n77_e_eh)‖
        ≤ (C0 / t * A * Real.exp (-(n71_gp_g σ u / T)) * Real.exp (‖u‖ / 2)) * D :=
          mul_le_mul h hd (norm_nonneg _) ((norm_nonneg _).trans h)
      _ ≤ (C1 / t ^ 1 * A * Real.exp (-(γ / T)) * Real.exp (3 / 2)) * D := by gcongr
      _ = B := by rw [hB]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
  rw [abs_of_nonneg (by linarith)]
  have hl : n77_e_ys - n77_e_yp σ ≤ 1 := by linarith [n77_e_hgp2e_ys_le]
  calc B * (n77_e_ys - n77_e_yp σ) ≤ B * 1 := mul_le_mul_of_nonneg_left hl hB0
    _ = _ := by rw [hB]; ring

/-- `|z̃₀| = e^{−π·Re((u + π/2)e^{−iφ})/T}`, `p` and the rewriting `τ = Te^{iφ}`: the estimate
`|𝔦 − 𝔐| ≤ 2e²|𝔦|·e^{−π·Re(ûe^{−iφ})/T}` of step 4 at `u` with `Im u > 0`, `û ∈ D_φ`,
`Re(ûe^{−iφ}) ≥ 0`. -/
lemma n77_e_hgp2e_sub_model {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 1000) (hσ0 : 0.35 ≤ σ)
    (hσ1 : σ ≤ 20) {u : ℂ} (hu : 0 < u.im)
    (hD : u + π / 2 ∈ N52.n52_rot_Dphi (Real.arctan σ))
    (hR : 0 ≤ ((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).re) :
    ‖V211.FI (n71_tau t σ) u - n71_e_model (n71_tau t σ) (Real.arctan σ) u‖ ≤
      2 * Real.exp 2 * ‖V211.FI (n71_tau t σ) u‖ *
        Real.exp (-(π * ((u + π / 2) * cexp (-((Real.arctan σ : ℝ) * I))).re /
          ‖n71_tau t σ‖)) := by
  have hT0 : 0 < ‖n71_tau t σ‖ := n77_e_hgp2c_norm_tau_pos ht σ
  obtain ⟨hφ0, hφ1⟩ := n77_e_harctan_bounds hσ0
  have hτ := n71_gp_tau_eq ht σ
  have hz := n71_e_norm_zt0 ‖n71_tau t σ‖ (Real.arctan σ) (u + π / 2)
  have hz1 : ‖N52.n52_rot_zt ((‖n71_tau t σ‖ : ℂ) * cexp ((Real.arctan σ : ℝ) * I))
      (u + π / 2) 0‖ ≤ 1 := by
    rw [hz, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (mul_nonneg Real.pi_pos.le hR) hT0.le
  have hp : ‖cexp (-(2 * π ^ 2) / ((‖n71_tau t σ‖ : ℂ) * cexp ((Real.arctan σ : ℝ) * I)))‖ ≤
      1 / 2 := by rw [← hτ]; exact n77_e_hgp2e_p_le ht ht1 hσ0 hσ1
  have h := n71_e_FI_sub_model hT0 hφ0 hφ1 hu hD hz1 hp
  rw [hz, ← hτ] at h
  exact h

/-- Scope: `τ = t(1 + iσ)`, `Λ_R : y ↦ u(y·e^{iθ*/2})` for a Morse coordinate with
`ρ ≥ 0.482`, `0 < t ≤ 1/1000`, assuming `û ∈ D_φ` on `Λ_R[x₀, P⁺] + it/2`; there
`∫ (𝔦 − 𝔐) = O(t^{−1}|e^{A₁/τ}|e^{−γ/|τ|})`: the `Λ_R` part of step 4 of the proof of
Lemma P286 (with `g ≥ 0` and (e4)). -/
theorem n77_e_hgp2e_near_lam {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 →
      n77_e_yp σ ≤ n77_e_ys →
      (∀ y ∈ Icc (0 : ℝ) (n77_e_yp σ), M.u (y * n77_e_eh) + (t / 2 : ℝ) * I + π / 2 ∈
        N52.n52_rot_Dphi (Real.arctan σ)) →
      ‖∫ y in (0 : ℝ)..(n77_e_yp σ), (V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I) - n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * n77_e_eh) +
          (t / 2 : ℝ) * I)) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) := by
  obtain ⟨C0, hC0⟩ := n77_e_hgp2b_PtU
  obtain ⟨-, D, hD0, hD⟩ := n77_e_hgp2c_deriv_le hρ M
  set C1 := max C0 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  refine ⟨2 * Real.exp 2 * C1 * Real.exp (3 / 2) * D, 1,
    fun t σ ht ht0 hσ0 hσ1 hyps hDL ↦ ?_⟩
  have ht2 : t ≤ 1 / 2 := ht0.trans (by norm_num)
  obtain ⟨-, -, -, -, -, hyp0, -, -⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  obtain ⟨hT0, -⟩ := n77_e_hgp2b_norm_tau ht ht2 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  set A := ‖cexp (V211.A1 / n71_tau t σ)‖
  set γ := n76_ss_gam σ
  have hγ := n77_e_hgam_pos σ
  have he4 := n77_e_e4 hσ0 hσ1
  rw [Real.cos_arctan] at he4
  set m := √(1 + σ ^ 2) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hp := Real.pi_gt_three
  set B := 2 * Real.exp 2 * C1 * Real.exp (3 / 2) * D / t ^ 1 * A * Real.exp (-(γ / T))
    with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ y ∈ Ι (0 : ℝ) (n77_e_yp σ), ‖(V211.FI (n71_tau t σ) (M.u (y * n77_e_eh) +
      (t / 2 : ℝ) * I) - n71_e_model (n71_tau t σ) (Real.arctan σ) (M.u (y * n77_e_eh) +
      (t / 2 : ℝ) * I)) * deriv M.u (y * n77_e_eh) * n77_e_eh‖ ≤ B := by
    intro y hy
    rw [uIoc_of_le hyp0.le] at hy
    have hy0 : 0 ≤ y := hy.1.le
    have hy1 : y ≤ n77_e_ys := hy.2.trans hyps
    obtain ⟨hG, him, hre, hn⟩ := n77_e_hgp2e_lam_pt hρ M hy0 hy1
    set u := M.u (y * n77_e_eh)
    have hcond : ∀ s ∈ Icc (0 : ℝ) (t / 2), 1 / 4 ≤ ‖1 - I * cexp (I * (u + (s : ℂ) * I))‖ :=
      fun s hs ↦ le_trans (by norm_num) (n77_e_hgp2e_cond hre (by linarith [hG.2.1]) him hs.1)
    have h := hC0 t σ u ht ht2 hσ0 hσ1 him hcond
    have hg : 0 ≤ n71_gp_g σ u := by
      rw [n77_e_hgp2e_g_lam hρ M hσ0 hσ1 hy0 hy1]; positivity
    set R := ((u + ((t / 2 : ℝ) : ℂ) * I + π / 2) *
      cexp (-((Real.arctan σ : ℝ) * I))).re with hRdef
    have hR : π / 3 / m ≤ R := by
      rw [hRdef, n77_e_hgp2e_re_rot, ← hm]
      have e1 : (u + ((t / 2 : ℝ) : ℂ) * I + π / 2).re = u.re + π / 2 := by simp
      have e2 : (u + ((t / 2 : ℝ) : ℂ) * I + π / 2).im = u.im + t / 2 := by simp
      rw [e1, e2]
      have h1 : π / 3 / m ≤ 1 / m * (u.re + π / 2) := by
        rw [div_eq_mul_one_div, mul_comm]; gcongr; linarith
      have h2 : 0 ≤ σ / m * (u.im + t / 2) :=
        mul_nonneg (div_nonneg (by linarith) hm0.le) (by linarith)
      linarith
    have hR0 : 0 ≤ R := le_trans (by positivity) hR
    have hu' : 0 < (u + ((t / 2 : ℝ) : ℂ) * I).im := by simp; linarith
    have hsub := n77_e_hgp2e_sub_model ht ht0 hσ0 hσ1 hu' (hDL y ⟨hy0, hy.2⟩) hR0
    have hd := n77_e_hgp2e_deriv_lam M hD hy0 hy1
    have e1 : C0 / t ≤ C1 / t ^ 1 := by
      rw [pow_one]; exact div_le_div_of_nonneg_right (le_max_left _ _) ht.le
    have e2 : Real.exp (-(n71_gp_g σ u / T)) * Real.exp (-(π * R / T)) ≤
        Real.exp (-(γ / T)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : γ ≤ n71_gp_g σ u + π * R := by
        have : π * (π / 3 / m) = π ^ 2 / 3 * (1 / m) := by ring
        nlinarith
      rw [← neg_add, neg_le_neg_iff, ← add_div]
      exact div_le_div_of_nonneg_right this hT0.le
    have e3 : Real.exp (‖u‖ / 2) ≤ Real.exp (3 / 2) := Real.exp_le_exp.2 (by linarith)
    rw [norm_mul, norm_mul, n77_e_hgp2a_eh_norm, mul_one]
    calc ‖V211.FI (n71_tau t σ) (u + (t / 2 : ℝ) * I) -
          n71_e_model (n71_tau t σ) (Real.arctan σ) (u + (t / 2 : ℝ) * I)‖ *
          ‖deriv M.u (y * n77_e_eh)‖
        ≤ (2 * Real.exp 2 * ‖V211.FI (n71_tau t σ) (u + (t / 2 : ℝ) * I)‖ *
            Real.exp (-(π * R / T))) * D :=
          mul_le_mul hsub hd (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.exp 2 * (C0 / t * A * Real.exp (-(n71_gp_g σ u / T)) *
            Real.exp (‖u‖ / 2)) * Real.exp (-(π * R / T))) * D := by gcongr
      _ = 2 * Real.exp 2 * (C0 / t) * A * (Real.exp (-(n71_gp_g σ u / T)) *
            Real.exp (-(π * R / T))) * Real.exp (‖u‖ / 2) * D := by ring
      _ ≤ 2 * Real.exp 2 * (C1 / t ^ 1) * A * Real.exp (-(γ / T)) * Real.exp (3 / 2) * D := by
          gcongr
      _ = B := by rw [hB]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
  rw [sub_zero, abs_of_nonneg hyp0.le]
  have hl : n77_e_yp σ ≤ 1 := by linarith [n77_e_hgp2e_ys_le]
  calc B * n77_e_yp σ ≤ B * 1 := mul_le_mul_of_nonneg_left hl hB0
    _ = _ := by rw [hB]; ring

/-- Scope: `τ = t(1 + iσ)`, `0 < t ≤ 1/1000`, `x_♭ ≤ a ≤ x₀`, assuming `û ∈ D_φ` on
`[a, x₀] + it/2`; there `∫ (𝔦 − 𝔐) = O(t^{−2}|e^{A₁/τ}|e^{−γ/|τ|})`: the real part of step 4
of the proof of Lemma P286 (with (e5), `n77_e_e5`). -/
theorem n77_e_hgp2e_near_real :
    ∃ C : ℝ, ∃ k : ℕ, ∀ t σ a : ℝ, 0 < t → t ≤ 1 / 1000 → 0.35 ≤ σ → σ ≤ 20 →
      n77_e_xb ≤ a → a ≤ n71_gp_x0 →
      (∀ x ∈ Icc a n71_gp_x0, (x : ℂ) + (t / 2 : ℝ) * I + π / 2 ∈
        N52.n52_rot_Dphi (Real.arctan σ)) →
      ‖∫ x in a..n71_gp_x0, (V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I) -
          n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I))‖ ≤
        C / t ^ k * ‖cexp (V211.A1 / n71_tau t σ)‖ *
          Real.exp (-(n76_ss_gam σ / ‖n71_tau t σ‖)) := by
  obtain ⟨C0, hC0⟩ := n77_e_hgp2b_PtR
  set C1 := max C0 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  refine ⟨2 * Real.exp 2 * C1 * Real.exp 1, 2, fun t σ a ht ht0 hσ0 hσ1 ha1 ha2 hDR ↦ ?_⟩
  have ht2 : t ≤ 1 / 2 := ht0.trans (by norm_num)
  obtain ⟨hT0, -⟩ := n77_e_hgp2b_norm_tau ht ht2 hσ0 hσ1
  set T := ‖n71_tau t σ‖
  set A := ‖cexp (V211.A1 / n71_tau t σ)‖
  set γ := n76_ss_gam σ
  set m := √(1 + σ ^ 2) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  rw [n77_e_xb] at ha1
  rw [n71_gp_x0] at ha2 hDR ⊢
  set B := 2 * Real.exp 2 * C1 * Real.exp 1 / t ^ 2 * A * Real.exp (-(γ / T)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ x ∈ Ι a (-(π / 6)), ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I) -
      n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ ≤ B := by
    intro x hx
    rw [uIoc_of_le ha2] at hx
    have h := hC0 t σ x ht ht2 hσ0 hσ1
    have he5 := n77_e_e5 hσ0 hσ1 (x := x) (by linarith [hx.1, Real.pi_gt_d2]) (by linarith [hx.2])
    rw [Real.cos_arctan, ← hm, n76_ss_rot] at he5
    set R := (((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I + π / 2) *
      cexp (-((Real.arctan σ : ℝ) * I))).re with hRdef
    have hR : (x + π / 2) * (1 / m) ≤ R := by
      rw [hRdef, n77_e_hgp2e_re_rot, ← hm]
      have e1 : ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I + π / 2).re = x + π / 2 := by simp
      have e2 : ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I + π / 2).im = t / 2 := by simp
      rw [e1, e2]
      have h2 : 0 ≤ σ / m * (t / 2) := mul_nonneg (div_nonneg (by linarith) hm0.le) (by linarith)
      linarith
    have hR0 : 0 ≤ R := le_trans (mul_nonneg (by linarith [hx.1]) (by positivity)) hR
    have hu' : 0 < ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I).im := by simp; linarith
    have hsub := n77_e_hgp2e_sub_model ht ht0 hσ0 hσ1 hu' (hDR x ⟨hx.1.le, hx.2⟩) hR0
    have e1 : C0 / t ^ 2 ≤ C1 / t ^ 2 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    have e2 : Real.exp (-(n71_gp_g σ x / T)) * Real.exp (-(π * R / T)) ≤
        Real.exp (-(γ / T)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : γ ≤ n71_gp_g σ x + π * R := by
        have h3 : π * ((x + π / 2) * (1 / m)) ≤ π * R := mul_le_mul_of_nonneg_left hR Real.pi_pos.le
        rw [n71_gp_g]; nlinarith
      rw [← neg_add, neg_le_neg_iff, ← add_div]
      exact div_le_div_of_nonneg_right this hT0.le
    have e3 : Real.exp (|x| / 2) ≤ Real.exp 1 := by
      refine Real.exp_le_exp.2 ?_
      rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]
    calc ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I) -
          n71_e_model (n71_tau t σ) (Real.arctan σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖
        ≤ 2 * Real.exp 2 * ‖V211.FI (n71_tau t σ) ((x : ℂ) + (t / 2 : ℝ) * I)‖ *
            Real.exp (-(π * R / T)) := hsub
      _ ≤ 2 * Real.exp 2 * (C0 / t ^ 2 * A * Real.exp (-(n71_gp_g σ x / T)) *
            Real.exp (|x| / 2)) * Real.exp (-(π * R / T)) := by gcongr
      _ = 2 * Real.exp 2 * (C0 / t ^ 2) * A * (Real.exp (-(n71_gp_g σ x / T)) *
            Real.exp (-(π * R / T))) * Real.exp (|x| / 2) := by ring
      _ ≤ 2 * Real.exp 2 * (C1 / t ^ 2) * A * Real.exp (-(γ / T)) * Real.exp 1 := by gcongr
      _ = B := by rw [hB]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
  rw [abs_of_nonneg (by linarith)]
  have hl : -(π / 6) - a ≤ 1 := by linarith
  calc B * (-(π / 6) - a) ≤ B * 1 := mul_le_mul_of_nonneg_left hl hB0
    _ = _ := by rw [hB]; ring

end MockTheta.N77
