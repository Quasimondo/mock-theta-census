module

public import MockTheta.N77P9C5
import Mathlib.Tactic

/-!
# v279 Corollary 147

* `n77_p9_cor147_3a`, `n77_p9_cor147_3b`: part (3) for `a ∈ (0, 1)` and for `a = 1`;
* `n77_p9_cor147`: the whole corollary (parts (1), (2), (3)).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N76 QSeries.Analytic QSeries.Modular

lemma n77_p9_sum_one (z : ℂ) (x : ℂ) :
    ∑ k ∈ Finset.range 1, n77_m9_c k z * n62_s_t x ^ k = n77_m9_c 0 z := by
  simp

lemma n77_p9_lin0 (C : ℝ) : Tendsto (fun r : ℝ ↦ C * r) (𝓝[>] 0) (𝓝 0) := by
  simpa using n77_p9_tendsto_id0.const_mul C

lemma n77_p9_uB (ε : ℝ) :
    Tendsto (fun r : ℝ ↦ Real.exp (π * (r * Real.sin ε) / 3)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun r : ℝ ↦ Real.exp (π * (r * Real.sin ε) / 3)) (𝓝 0)
      (𝓝 (Real.exp (π * (0 * Real.sin ε) / 3))) := by
    apply Continuous.tendsto; fun_prop
  simpa using h.mono_left nhdsWithin_le_nhds

/-- The growing exponent on the ray is `r_g`. -/
lemma n77_p9_gA_eq {a ε : ℝ} :
    Real.sin ε * (n77_p9_ZG a (n46_W a)).re - Real.cos ε * (n77_p9_ZG a (n46_W a)).im =
      n77_p9_rg a ε := by
  rw [n77_p9_ZG_eq]
  unfold n77_p9_rg n77_p9_Rg n53_Vol
  have : Complex.log (n46_W a) = n53_w0 a := rfl
  rw [this]
  simp only [add_re, add_im]
  have h1 : ((π : ℂ) ^ 2 / 12).re = π ^ 2 / 12 := by
    rw [show (π : ℂ) ^ 2 / 12 = ((π ^ 2 / 12 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have h2 : ((π : ℂ) ^ 2 / 12).im = 0 := by
    rw [show (π : ℂ) ^ 2 / 12 = ((π ^ 2 / 12 : ℝ) : ℂ) by push_cast; ring, ofReal_im]
  rw [h1, h2]; ring

lemma n77_p9_pG_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < n77_p9_pG (n46_W a) := by
  have hW := norm_pos_iff.2 (n46_W_ne ha0 ha1)
  have h1 : 0 < ‖1 + n46_W a‖ := by
    have := n46_norm_W_mul a
    by_contra h; push Not at h
    have : ‖1 + n46_W a‖ = 0 := le_antisymm h (norm_nonneg _)
    nlinarith
  have h2 : 0 < ‖1 + 2 * n46_W a‖ :=
    lt_of_lt_of_le (by positivity) (n46_lemmaP342_1b.1 a).1
  unfold n77_p9_pG
  have := Real.sqrt_pos.2 hW
  have := Real.sqrt_pos.2 (show 0 < 2 * ‖1 + 2 * n46_W a‖ by positivity)
  positivity

lemma n77_p9_pK_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < n77_p9_pK a := by
  have hW := norm_pos_iff.2 (n46_W_ne ha0 ha1)
  have h2 : 0 < ‖1 + 2 * n46_W a‖ :=
    lt_of_lt_of_le (by positivity) (n46_lemmaP342_1b.1 a).1
  unfold n77_p9_pK
  have := Real.sqrt_pos.2 (show 0 < ‖n46_W a‖ / ‖1 + 2 * n46_W a‖ by positivity)
  positivity

/-- `R` is `O(|t|)` hence `→ 0`. -/
lemma n77_p9_R_to0 {R : ℝ → ℂ} {A B ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (h : ∀ r, 0 < r → r ≤ x₀ →
      ‖R r‖ ≤ A * (1 : ℕ)! * (B * ‖n62_s_t (n77_p9_ray ε r)‖) ^ 1) :
    Tendsto R (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (n77_p9_lin0 (A * B * (2 * π)))
  filter_upwards [Ioo_mem_nhdsGT hx₀] with r hr
  have := h r hr.1 hr.2.le
  rw [n62_s_norm_t, (n77_p9_ray_facts hε0 hε1 hr.1).2.1] at this
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one] at this
  linarith

/-- `η = O(|x|)` hence `→ 0`. -/
lemma n77_p9_eta_to0 {η : ℝ → ℂ} {C : ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (h : ∀ r, 0 < r → r ≤ x₀ → ‖η r‖ ≤ C * r) : Tendsto η (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (n77_p9_lin0 C)
  filter_upwards [Ioo_mem_nhdsGT hx₀] with r hr
  exact h r hr.1 hr.2.le

/-- **v279 Corollary 147 (3) for `0 < a < 1`.** -/
theorem n77_p9_cor147_3a {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε)
    (hε1 : ε < π / 2) :
    Tendsto (fun r : ℝ ↦ 2 * π * r *
        Real.log ‖n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a))‖) (𝓝[>] 0)
      (𝓝 (max (max (n77_p9_rg a ε) (n77_p9_rk a ε)) 0)) := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, -, -, -, -, hdis, -⟩ := n77_p9_thm313_3
  have hdisj := hdis a ε ha0 ha1 hε0 hε1
  obtain ⟨hc0e, hc0⟩ := n77_p9_c0 a
  have hA : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r)‖ =
      n77_p9_pG (n46_W a) / Real.sqrt r * Real.exp (n77_p9_rg a ε / (2 * π * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [n77_p9_Tgrow_norm hε0 hε1 hr (n46_W_ne ha0 ha1), n77_p9_gA_eq]
  have hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖n77_mm_Tker a (n77_p9_ray ε r)‖ =
      Real.exp (π * (r * Real.sin ε) / 3) * n77_p9_pK a / Real.sqrt r *
        Real.exp (n77_p9_rk a ε / (2 * π * r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact n77_p9_Tker_norm ha0 ha1 hε0 hε1 hr
  have hpA := n77_p9_pG_pos ha0 ha1
  have hpB := n77_p9_pK_pos ha0 ha1
  have huB := n77_p9_uB ε
  rcases le_or_gt a (16 / 100) with h16 | h16
  · obtain ⟨C, A', B', x₀, hx₀, H⟩ := n77_p9_cor147_1 (a0 := a) ha0 hε0 le_rfl hε1
    have H' : ∀ r : ℝ, ∃ η δ R : ℂ, 0 < r → r ≤ x₀ →
        n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) +
          n77_mm_Tker a (n77_p9_ray ε r) * (1 + δ) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * r ∧ ‖δ‖ ≤ C * r ∧
        ‖R‖ ≤ A' * (1 : ℕ)! * (B' * ‖n62_s_t (n77_p9_ray ε r)‖) ^ 1 := by
      intro r
      by_cases hr : 0 < r ∧ r ≤ x₀
      · obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0 hε1 hr.1
        obtain ⟨η, δ, R, hF, hη, hδ, hR⟩ := H a ⟨le_rfl, h16⟩ (n77_p9_ray ε r) hx0 harg.ge
          harg.le (by rw [hn]; exact hr.2) 1
        rw [n77_p9_sum_one, hc0e] at hF
        rw [hn] at hη hδ
        exact ⟨η, δ, R, fun _ _ ↦ ⟨hF, hη, hδ, hR⟩⟩
      · exact ⟨0, 0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hr⟩
    choose η δ R hH using H'
    have hδ0 := n77_p9_eta_to0 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.2.1
    refine n77_p9_lim_main (B := fun r ↦ n77_mm_Tker a (n77_p9_ray ε r))
      (E := fun r ↦ n77_mm_Tker a (n77_p9_ray ε r) * (1 + δ r)) hc0 hpA hpB hdisj ?_
      (n77_p9_eta_to0 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.1)
      (n77_p9_R_to0 hε0 hε1 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.2.2) hA hB huB ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx₀] with r hr
      exact (hH r hr.1 hr.2.le).1
    · filter_upwards [hδ0.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with r hr
      rw [norm_mul, mul_comm 2]
      gcongr
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · intro _
      refine squeeze_zero_norm (fun r ↦ ?_) (by simpa using hδ0.norm)
      rcases eq_or_ne (n77_mm_Tker a (n77_p9_ray ε r)) 0 with h0 | h0
      · simp [h0]
      · rw [show (n77_mm_Tker a (n77_p9_ray ε r) * (1 + δ r) - n77_mm_Tker a (n77_p9_ray ε r)) /
          n77_mm_Tker a (n77_p9_ray ε r) = δ r by field_simp; ring]
  · have hRk : n77_p9_Rk a < 0 :=
      (n77_p9_Rk_strictAntiOn ⟨by norm_num, by norm_num⟩ ⟨ha0, ha1⟩
        (by linarith : (11 / 100 : ℝ) < a)).trans n77_p9_Rk011
    have hrk : n77_p9_rk a ε < 0 := by
      have hV := (n53_vv_Vol_pos ha0 ha1).le
      have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε1.le⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      unfold n77_p9_rk
      nlinarith [mul_nonneg hc hV, mul_neg_of_pos_of_neg hs hRk]
    obtain ⟨C, A', B', x₀, hx₀, H⟩ := n77_p9_cor147_2 ha0 ha1 hRk hε0 le_rfl hε1
    have hW : n77_p9_W0 a = n46_W a := by simp [n77_p9_W0, ha1]
    have H' : ∀ r : ℝ, ∃ η R : ℂ, 0 < r → r ≤ x₀ →
        n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a)) =
          n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) + 0 +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * r ∧
        ‖R‖ ≤ A' * (1 : ℕ)! * (B' * ‖n62_s_t (n77_p9_ray ε r)‖) ^ 1 := by
      intro r
      by_cases hr : 0 < r ∧ r ≤ x₀
      · obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0 hε1 hr.1
        obtain ⟨η, R, hF, hη, hR⟩ := H a ⟨le_rfl, ha1.le⟩ (n77_p9_ray ε r) hx0 harg.ge
          harg.le (by rw [hn]; exact hr.2) 1
        rw [n77_p9_sum_one, hc0e, hW] at hF
        rw [hn] at hη
        exact ⟨η, R, fun _ _ ↦ ⟨by rw [hF, add_zero], hη, hR⟩⟩
      · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hr⟩
    choose η R hH using H'
    refine n77_p9_lim_main (B := fun r ↦ n77_mm_Tker a (n77_p9_ray ε r))
      (E := fun _ ↦ 0) hc0 hpA hpB hdisj ?_
      (n77_p9_eta_to0 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.1)
      (n77_p9_R_to0 hε0 hε1 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.2) hA hB huB ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hx₀] with r hr
      exact (hH r hr.1 hr.2.le).1
    · exact Eventually.of_forall fun r ↦ by simp
    · intro h; exact absurd h (not_le.2 hrk)

/-- **v279 Corollary 147 (3) at `z = 1`**: the limit is `sin ε·π²/60`. -/
theorem n77_p9_cor147_3b {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < π / 2) :
    Tendsto (fun r : ℝ ↦ 2 * π * r *
        Real.log ‖n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * (1 : ℝ)))‖) (𝓝[>] 0)
      (𝓝 (Real.sin ε * (π ^ 2 / 60))) := by
  have hpi := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  obtain ⟨hc0e, hc0⟩ := n77_p9_c0 1
  have hRk : n77_p9_Rk (1 / 2) < 0 := by
    rw [n77_p9_Rk_half]; have := pow_pos hpi 2; linarith
  obtain ⟨C, A', B', x₀, hx₀, H⟩ := n77_p9_cor147_2 (a1 := 1 / 2) (by norm_num) (by norm_num) hRk
    hε0 le_rfl hε1
  set W := n77_p9_W0 1
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hWe : W = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := n77_p9_W0_one
  have hW0 : W ≠ 0 := by rw [hWe, Complex.ofReal_ne_zero]; exact (inv_pos.2 hφ).ne'
  have hpA : 0 < n77_p9_pG W := by
    unfold n77_p9_pG
    rw [hWe]
    have e1 : 1 + ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((1 + Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : 1 + 2 * ((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
        ((1 + 2 * Real.goldenRatio⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, Complex.norm_real, Complex.norm_real, Complex.norm_real]
    have hi : 0 < Real.goldenRatio⁻¹ := inv_pos.2 hφ
    have := Real.sqrt_pos.2 (show 0 < ‖Real.goldenRatio⁻¹‖ by
      rw [Real.norm_of_nonneg hi.le]; exact hi)
    have := Real.sqrt_pos.2 (show 0 < 2 * ‖1 + 2 * Real.goldenRatio⁻¹‖ by
      rw [Real.norm_of_nonneg (by positivity)]; positivity)
    have : 0 < ‖1 + Real.goldenRatio⁻¹‖ := by rw [Real.norm_of_nonneg (by positivity)]; positivity
    positivity
  have hgA : Real.sin ε * (n77_p9_ZG 1 W).re - Real.cos ε * (n77_p9_ZG 1 W).im =
      Real.sin ε * (π ^ 2 / 60) := by
    rw [n77_p9_V_one, ofReal_re, ofReal_im]; ring
  have H' : ∀ r : ℝ, ∃ η R : ℂ, 0 < r → r ≤ x₀ →
      n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * (1 : ℝ))) =
        n77_kk_Tgrow 1 W (n77_p9_ray ε r) * (1 + η) + 0 +
        1 / (1 - 2 * cexp (2 * π * I * (1 : ℝ))) + R ∧
      ‖η‖ ≤ C * r ∧
      ‖R‖ ≤ A' * (1 : ℕ)! * (B' * ‖n62_s_t (n77_p9_ray ε r)‖) ^ 1 := by
    intro r
    by_cases hr : 0 < r ∧ r ≤ x₀
    · obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0 hε1 hr.1
      obtain ⟨η, R, hF, hη, hR⟩ := H 1 ⟨by norm_num, le_rfl⟩ (n77_p9_ray ε r) hx0 harg.ge
        harg.le (by rw [hn]; exact hr.2) 1
      rw [n77_p9_sum_one, hc0e] at hF
      rw [hn] at hη
      exact ⟨η, R, fun _ _ ↦ ⟨by rw [hF, add_zero], hη, hR⟩⟩
    · exact ⟨0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hr⟩
  choose η R hH using H'
  have hmax : max (max (Real.sin ε * (π ^ 2 / 60)) (-1)) 0 = Real.sin ε * (π ^ 2 / 60) := by
    have : 0 < Real.sin ε * (π ^ 2 / 60) := by positivity
    rw [max_eq_left (show (-1 : ℝ) ≤ Real.sin ε * (π ^ 2 / 60) by linarith),
      max_eq_left this.le]
  rw [← hmax]
  refine n77_p9_lim_main (gA := Real.sin ε * (π ^ 2 / 60)) (gB := -1)
    (A := fun r ↦ n77_kk_Tgrow 1 W (n77_p9_ray ε r)) (η := η) (R := R)
    (B := fun r ↦ ((1 / Real.sqrt r * Real.exp (-1 / (2 * π * r)) : ℝ) : ℂ))
    (uB := fun _ ↦ 1) (pB := 1)
    (E := fun _ ↦ 0) hc0 hpA one_pos (by intro h; linarith [h.2]) ?_
    (n77_p9_eta_to0 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.1)
    (n77_p9_R_to0 hε0 hε1 hx₀ fun r h1 h2 ↦ (hH r h1 h2).2.2) ?_ ?_ tendsto_const_nhds
    (Eventually.of_forall fun r ↦ by simp) (fun h ↦ by norm_num at h)
  · filter_upwards [Ioo_mem_nhdsGT hx₀] with r hr
    exact (hH r hr.1 hr.2.le).1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [n77_p9_Tgrow_norm hε0 hε1 hr hW0, hgA]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring

/-- **v279 Corollary 147.** (1) Uniformly on `[a₀, 0.16] × [ε₀, ε_max]` and for all `K ≥ 0`,
`F(z; e^{2πix}) = T_grow(1 + O(|x|)) + T_ker(1 + O(|x|)) + Σ_{k<K} c_k(z) tᵏ + O(K!(B|t|)ᴷ)`.
(2) The root `a_c` of `R_k` satisfies `a_c < 0.11`, and for every `a₁ > a_c`, uniformly on
`[a₁, 1] × [ε₀, ε_max]` (up to `z = 1`), `F = T_grow(1 + O(|x|)) + Σ_{k<K} c_k tᵏ +
O(K!(B|t|)ᴷ)`. (3) `2π|x|·log|F(e^{2πia}; e^{2πix})| → max(r_g, r_k, 0)` at every
`(a, ε) ∈ (0, 1] × (0°, 90°)`.

Scope: `F = n21_F (qOf x) (cexp (2πia))`, `T_grow = n77_kk_Tgrow a (W₀ a) x` with
`W₀ = n77_p9_W0` (`n46_W a` for `a < 1`, `φ⁻¹` at `a = 1`), `T_ker = n77_mm_Tker a x`,
`c_k = n77_m9_c k`, `t = n62_s_t x`; "uniformly" means for `0 < |x| ≤ x₀`, with constants
depending on `a₀` (resp. `a₁`), `ε₀`, `ε_max`. In (3) the limit is taken along each ray
`x = r e^{iε}`, `r → 0⁺` (`ε` fixed, as in the text); at `a = 1` the value is stated as
`sin ε·π²/60`, which is `max(r_g, r_k, 0)` there (`Vol(1) = 0`, `V(w₀(1)) = −π²/15`,
`n77_p9_V_one`). The bound `a_c < 0.11` replaces the numerical value `a_c ≈ 0.107366`.
[formalises: v279 Corollary 147] -/
theorem n77_p9_cor147 :
    (∀ a0 ε0 εm : ℝ, 0 < a0 → 0 < ε0 → ε0 ≤ εm → εm < π / 2 →
      ∃ C A B x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc a0 (16 / 100), ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
        arg x ≤ εm → ‖x‖ ≤ x₀ → ∀ K : ℕ, ∃ η δ R : ℂ,
          n21_F (qOf x) (cexp (2 * π * I * a)) = n77_kk_Tgrow a (n46_W a) x * (1 + η) +
            n77_mm_Tker a x * (1 + δ) +
            ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k + R ∧
          ‖η‖ ≤ C * ‖x‖ ∧ ‖δ‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K) ∧
    (∃ ac : ℝ, 0 < ac ∧ ac < 11 / 100 ∧ n77_p9_Rk ac = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, n77_p9_Rk a = 0 → a = ac) ∧
      ∀ a1 ε0 εm : ℝ, ac < a1 → a1 < 1 → 0 < ε0 → ε0 ≤ εm → εm < π / 2 →
        ∃ C A B x₀ : ℝ, 0 < x₀ ∧ ∀ a ∈ Icc a1 1, ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
          arg x ≤ εm → ‖x‖ ≤ x₀ → ∀ K : ℕ, ∃ η R : ℂ,
            n21_F (qOf x) (cexp (2 * π * I * a)) = n77_kk_Tgrow a (n77_p9_W0 a) x * (1 + η) +
              ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k + R ∧
            ‖η‖ ≤ C * ‖x‖ ∧ ‖R‖ ≤ A * K ! * (B * ‖n62_s_t x‖) ^ K) ∧
    (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε < π / 2 →
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a))‖) (𝓝[>] 0)
        (𝓝 (max (max (n77_p9_rg a ε) (n77_p9_rk a ε)) 0))) ∧
    (∀ ε : ℝ, 0 < ε → ε < π / 2 →
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * (1 : ℝ)))‖) (𝓝[>] 0)
        (𝓝 (Real.sin ε * (π ^ 2 / 60)))) := by
  refine ⟨fun a0 ε0 εm ha0 hε0 hε0m hεm ↦ n77_p9_cor147_1 ha0 hε0 hε0m hεm, ?_,
    fun a ε ha0 ha1 hε0 hε1 ↦ n77_p9_cor147_3a ha0 ha1 hε0 hε1,
    fun ε hε0 hε1 ↦ n77_p9_cor147_3b hε0 hε1⟩
  obtain ⟨ac, hac0, hac1, hacr, hacu, -⟩ := n77_p9_thm313_3
  have hlt : ac < 11 / 100 := by
    by_contra h
    push Not at h
    have := n77_p9_Rk_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨hac0, by linarith⟩ h
    have := n77_p9_Rk011
    linarith
  refine ⟨ac, hac0, hlt, hacr, hacu, fun a1 ε0 εm h1 h2 hε0 hε0m hεm ↦ ?_⟩
  have hR : n77_p9_Rk a1 < 0 := by
    have := n77_p9_Rk_strictAntiOn ⟨hac0, by linarith⟩ ⟨by linarith, h2⟩ h1
    linarith
  exact n77_p9_cor147_2 (by linarith) h2 hR hε0 hε0m hεm

end MockTheta.N77
