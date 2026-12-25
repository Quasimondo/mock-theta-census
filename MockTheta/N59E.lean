module

public import MockTheta.N59D
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2) for `0 ≤ θ < π`: assembly

Notation of `N59A.lean`–`N59D.lean`. By Lemma P349 (`n53_h_decomp`) with `Γ₀ = Γ(Im κ₊)`,

  `H = i·V₀(τ) + B(τ) + (paths Γ_±)`,

where `V₀` is the vertical part of `Γ₀` up to `Im κ₊` and `B` the horizontal ray through `κ₊`.

* `n59_Q_lim`: the two paths `Γ_±` tend to `iA₊ + iA₋` (`0 ≤ θ ≤ π`, from `N53H286C.lean`);
* `n59_V0_lim` (`0 < θ ≤ π`): `V₀ → A₀`; `n59_V0_bdd` (`θ = 0`): `V₀` is bounded;
* `n59_fS_norm`: `e^{−C}(π/(|b|t))^{1/2}e^{σ(θ)/t} ≤ |𝔖| ≤ e^C(π/(|b|t))^{1/2}e^{σ(θ)/t}`;
  `n59_fS_atTop`: `|𝔖| → ∞` if `σ(θ) > 0`;
* `n59_h286_2_nonneg`: **Theorem 286 (2)** for `0 ≤ θ < π`: there are `ε₁, ε₂ → 0` with
  `H = 1/(1 − 2e^{iθ}) + 𝔖·(1 + ε₁) + ε₂` eventually.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-- The limit `iA₊ + iA₋` of the paths `Γ_±` (v257 §5). -/
def n59_Apm (θ : ℝ) : ℂ :=
  I * (∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I)) *
      -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)) +
    I * (∫ y in Ioi (0 : ℝ), n53_h_phi θ y)

/-- The limit `A₀ = ∫_0^∞ e^{L(−½ + iy)} dy` of the vertical part of `Γ₀` (for `θ > 0`). -/
def n59_A0 (θ : ℝ) : ℂ := ∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I))

/-- The vertical part `V₀(τ) = ∫_0^{Im κ₊} f(−½ + iy) dy` of `Γ₀`. -/
def n59_V0 (θ : ℝ) (c τ : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..(n50_p347_up θ / τ).im, n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)

/-- The paths `Γ_±`. -/
def n59_Q (θ : ℝ) (c τ : ℂ) : ℂ :=
  n50_p349_path (fun κ ↦ n50_p348_f θ c τ κ * n50_p349_kp κ) (π / 3 / ‖τ‖) +
    n50_p349_path (fun κ ↦ n50_p348_f θ c τ κ * n50_p349_km κ) (-(π / 3 / ‖τ‖))

/-- The paths `Γ_±` tend to `iA₊ + iA₋`, for `0 ≤ θ ≤ π`. -/
theorem n59_Q_lim {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    Tendsto (fun τ ↦ n59_Q θ c τ) (𝓝[n53_h_T K] 0) (𝓝 (n59_Apm θ)) := by
  have h := (((n53_h_Vp hK c h0 hπ).const_mul I).add (n53_h_Bp hK c h0 hπ)).add
    (((n53_h_Vm hK c h0 hπ).const_mul I).add (n53_h_Bm hK c h0 hπ))
  simp only [add_zero] at h
  refine h.congr fun τ ↦ ?_
  simp only [n59_Q, n50_p349_path]
  rw [n53_h_vert_neg (n50_p348_f θ c τ)]

/-- `H = i·V₀ + B + Q` for `τ` small in `𝒯_K`, `0 ≤ θ < π`. -/
lemma n59_H_split {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
      n53_h_H θ c τ = I * n59_V0 θ c τ + n59_B θ c τ + n59_Q θ c τ := by
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], hπ.le⟩
  filter_upwards [n53_h_decomp hK hθ c, n59_ev_height (K := K) h0 hπ] with τ hd hh
  rw [hd _ hh, n59_Q, n59_V0, n59_B, n50_p349_path]
  ring

/-- `f` is continuous on the vertical segment `κ = −½ + iy`, `|y| ≤ 1.2/t`; so it is interval
integrable there. -/
lemma n59_ii {K : ℝ} (hK : 0 ≤ K) (θ : ℝ) (c : ℂ) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ a b : ℝ, |a| ≤ 1.2 / ‖τ‖ → |b| ≤ 1.2 / ‖τ‖ →
      IntervalIntegrable (fun y : ℝ ↦ n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I))
        volume a b := by
  filter_upwards [n53_h_ev_cont hK θ c] with τ hc a b ha hb
  refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
  refine (ContinuousAt.comp (g := n50_p348_f θ c τ) (hc _ (by simp) ?_)
    (by fun_prop)).continuousWithinAt
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [Set.mem_uIcc] at hy
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [abs_le] at ha hb ⊢; constructor <;> linarith

/-- Eventually `|Im κ₊| ≤ 1.2/t` and `v*/t ≤ 1.2/t`. -/
lemma n59_ev_h12 {K : ℝ} {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), |(n50_p347_up θ / τ).im| ≤ 1.2 / ‖τ‖ ∧
      |(n50_p347_up θ).im / ‖τ‖| ≤ 1.2 / ‖τ‖ := by
  obtain ⟨-, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ.le
  filter_upwards [n59_ev_height (K := K) h0 hπ, n53_h_ev_T K] with τ hh hT
  have ht := n53_h_norm_pos hT
  have h3 : π / 3 / ‖τ‖ ≤ 1.2 / ‖τ‖ :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) ht.le
  refine ⟨hh.trans h3, ?_⟩
  rw [abs_div, abs_of_pos ht, abs_of_nonneg (by linarith)]
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) ht.le

/-- **The vertical part of `Γ₀`** tends to `A₀`, for `0 < θ < π`. -/
theorem n59_V0_lim {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    Tendsto (fun τ ↦ n59_V0 θ c τ) (𝓝[n53_h_T K] 0) (𝓝 (n59_A0 θ)) := by
  obtain ⟨-, hv0, hv2, hv3⟩ := n50_p347_up_bounds h0.le hπ.le
  set vs := (n50_p347_up θ).im
  obtain ⟨C, hC⟩ := n59_V0_gap hK c h0.le hπ.le
  have hgap : Tendsto (fun τ ↦ ∫ y in vs / ‖τ‖..(n50_p347_up θ / τ).im,
      n50_p348_f θ c τ (((-1 / 2 : ℝ) : ℂ) + y * I)) (𝓝[n53_h_T K] 0) (𝓝 0) := by
    have ha : 0 < θ ^ 2 / 16 := by positivity
    have hl := ((n53_h_lim_exp0 ha).comp (n53_h_tendsto_norm K)).const_mul (Real.exp C)
    rw [mul_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hC, n53_h_ev_T K] with τ h hT
    have ht := n53_h_norm_pos hT
    refine h.trans ?_
    simp only [Function.comp_apply]
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (3 / 2 * vs ^ 2 - θ * vs) / ‖τ‖ ≤ -(θ ^ 2 / 16 / ‖τ‖) := by
      rw [← neg_div, div_le_div_iff_of_pos_right ht]; nlinarith
    linarith
  have h := (n53_h_V0 hK c h0 hπ.le).add hgap
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [n59_ii hK θ c, n59_ev_h12 (K := K) h0.le hπ] with τ hii ⟨h1, h2⟩
  rw [n59_V0, intervalIntegral.integral_add_adjacent_intervals
    (hii 0 _ (by rw [abs_zero]; exact (abs_nonneg _).trans h2) h2) (hii _ _ h2 h1)]

/-- **The vertical part of `Γ₀`** is bounded for `θ = 0`. -/
theorem n59_V0_bdd {K : ℝ} (hK : 0 ≤ K) (c : ℂ) :
    ∃ M : ℝ, ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖n59_V0 0 c τ‖ ≤ M := by
  obtain ⟨C, hC⟩ := n59_V0_gap hK c le_rfl Real.pi_pos.le
  have hv : (n50_p347_up 0).im = 0 := by
    obtain ⟨-, hv0, hv2, -⟩ := n50_p347_up_bounds le_rfl Real.pi_pos.le
    linarith
  refine ⟨Real.exp C, ?_⟩
  filter_upwards [hC] with τ h
  rw [hv] at h
  simpa [n59_V0] using h

/-! ### The size of `𝔖` -/

/-- `|Re(S_θ(u₊)/τ) − σ(θ)/t| ≤ 2K|S_θ(u₊)|` on `𝒯_K`. -/
lemma n59_reS_near {K : ℝ} {τ : ℂ} (hT : τ ∈ n53_h_T K) (θ : ℝ) :
    |(n50_p348_S θ (n50_p347_up θ) / τ).re - n50_p347_sigma θ / ‖τ‖| ≤
      2 * K * ‖n50_p348_S θ (n50_p347_up θ)‖ := by
  have ht := n53_h_norm_pos hT
  set S := n50_p348_S θ (n50_p347_up θ)
  have e : S / τ = (S + S * ((‖τ‖ : ℂ) / τ - 1)) / ‖τ‖ := by
    have hτ0 := n53_h_T_ne hT
    have hT0 : ((‖τ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    field_simp; ring
  rw [e, div_ofReal_re, add_re, show n50_p347_sigma θ = S.re from rfl, add_div, add_sub_cancel_left,
    abs_div, abs_of_pos ht, div_le_iff₀ ht]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have := n59_ratio hT
  calc ‖S‖ * ‖(‖τ‖ : ℂ) / τ - 1‖ ≤ ‖S‖ * (2 * K * ‖τ‖) := by gcongr
    _ = _ := by ring

/-- **The size of `𝔖`**: `|𝔖| = (π/(|b|t))^{1/2}·e^{σ(θ)/t}·e^{O(1)}` on `𝒯_K`, `0 ≤ θ ≤ π`. -/
theorem n59_fS_norm {K : ℝ} (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ∃ C : ℝ, ∀ τ ∈ n53_h_T K,
      Real.exp (-C) * Real.sqrt (π / (‖n59_b θ‖ * ‖τ‖)) * Real.exp (n50_p347_sigma θ / ‖τ‖) ≤
        ‖n59_fS θ c τ‖ ∧
      ‖n59_fS θ c τ‖ ≤
        Real.exp C * Real.sqrt (π / (‖n59_b θ‖ * ‖τ‖)) * Real.exp (n50_p347_sigma θ / ‖τ‖) := by
  have hpi := Real.pi_pos
  set C := 2 * K * ‖n50_p348_S θ (n50_p347_up θ)‖ + ‖c * n50_p347_up θ‖ with hC
  refine ⟨C, fun τ hT ↦ ?_⟩
  have h1 := n59_reS_near hT θ
  have h2 : |(c * n50_p347_up θ).re| ≤ ‖c * n50_p347_up θ‖ := abs_re_le_norm _
  have hn : ‖n59_fS θ c τ‖ = Real.sqrt (π / (‖n59_b θ‖ * ‖τ‖)) *
      Real.exp ((n50_p348_S θ (n50_p347_up θ) / τ).re - (c * n50_p347_up θ).re) := by
    rw [n59_fS_eq h0 hπ, norm_mul, lm_norm_sqrt, n59_norm_N, sub_re, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hpi.le]
  rw [hn]
  have hs : 0 ≤ Real.sqrt (π / (‖n59_b θ‖ * ‖τ‖)) := Real.sqrt_nonneg _
  rw [abs_le] at h1 h2
  constructor
  · rw [mul_comm (Real.exp (-C)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  · rw [mul_comm (Real.exp C), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs
    rw [← Real.exp_add, Real.exp_le_exp]; linarith

/-- `|𝔖| → ∞` if `σ(θ) > 0`, `0 ≤ θ ≤ π`. -/
theorem n59_fS_atTop {K : ℝ} (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (hσ : 0 < n50_p347_sigma θ) :
    Tendsto (fun τ ↦ ‖n59_fS θ c τ‖) (𝓝[n53_h_T K] 0) atTop := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := n59_fS_norm (K := K) c h0 hπ
  have hb : 0 < ‖n59_b θ‖ := norm_pos_iff.2 (n59_b_ne h0 hπ)
  have hl := (Real.tendsto_exp_atTop.comp (n53_h_tendsto_inv K hσ)).const_mul_atTop
    (by positivity : 0 < Real.exp (-C) * Real.sqrt (π / ‖n59_b θ‖))
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [n53_h_ev_T K, n53_h_ev_small K one_pos] with τ hT h1
  have ht := n53_h_norm_pos hT
  refine le_trans ?_ (hC τ hT).1
  simp only [Function.comp_apply]
  gcongr
  nlinarith

/-! ### Theorem 286 (2) for `0 ≤ θ < π` -/

/-- **Theorem 286 (2)** for `0 ≤ θ < π`. -/
theorem n59_h286_2_nonneg {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    ∃ ε₁ ε₂ : ℂ → ℂ, Tendsto ε₁ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      Tendsto ε₂ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        n53_h_H θ c τ = 1 / (1 - 2 * cexp (θ * I)) + n59_fS θ c τ * (1 + ε₁ τ) + ε₂ τ := by
  have hpi := Real.pi_pos
  have hS0 : ∀ τ : ℂ, τ ≠ 0 → n59_fS θ c τ ≠ 0 := fun τ hτ ↦ by
    rw [n59_fS_eq h0 hπ.le]
    exact mul_ne_zero (n59_cpow_half_ne (div_ne_zero (ofReal_ne_zero.2 hpi.ne')
      (mul_ne_zero (n59_b_ne h0 hπ.le) hτ))) (n59_N_ne θ c τ)
  set G : ℂ := 1 / (1 - 2 * cexp (θ * I)) with hG
  have hB := n59_B_lim hK c h0 hπ
  rcases eq_or_lt_of_le h0 with h | hθ
  · -- `θ = 0`: `V₀` is `O(1)`, `|𝔖| → ∞`
    subst h
    obtain ⟨M, hM⟩ := n59_V0_bdd hK c
    have hσ : 0 < n50_p347_sigma 0 := by rw [n50_p347_sigma_zero]; positivity
    have hinf := n59_fS_atTop (K := K) c le_rfl hpi.le hσ
    have hQ := n59_Q_lim hK c le_rfl hpi.le
    have hrest : Tendsto (fun τ ↦ (I * n59_V0 0 c τ + n59_Q 0 c τ - G) / n59_fS 0 c τ)
        (𝓝[n53_h_T K] 0) (𝓝 0) := by
      have hQb : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖n59_Q 0 c τ‖ ≤ ‖n59_Apm 0‖ + 1 := by
        filter_upwards [hQ.norm.eventually (gt_mem_nhds (lt_add_one ‖n59_Apm 0‖))] with τ h
        exact h.le
      have hlim : Tendsto (fun τ ↦ (M + (‖n59_Apm 0‖ + 1) + ‖G‖) / ‖n59_fS 0 c τ‖)
          (𝓝[n53_h_T K] 0) (𝓝 0) := hinf.const_div_atTop _
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [hM, hQb] with τ h1 h2
      rw [norm_div]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      linarith
    refine ⟨fun τ ↦ (n53_h_H 0 c τ - G) / n59_fS 0 c τ - 1, fun _ ↦ 0, ?_, tendsto_const_nhds,
      ?_⟩
    · have h := (hB.add hrest)
      rw [add_zero] at h
      have h' := h.sub_const 1
      rw [sub_self] at h'
      refine h'.congr' ?_
      filter_upwards [n59_H_split hK c le_rfl hpi] with τ hs
      rw [hs, ← add_div]
      congr 2
      ring
    · filter_upwards [n53_h_ev_T K] with τ hT
      simp only [add_zero, add_sub_cancel]
      rw [mul_div_cancel₀ _ (hS0 τ (n53_h_T_ne hT))]
      ring
  · -- `0 < θ < π`: `V₀ → A₀` and (5.1)
    have hV := n59_V0_lim hK c hθ hπ
    have hQ := n59_Q_lim hK c hθ.le hπ.le
    have hend := n53_h_endpoint hθ (by linarith)
    refine ⟨fun τ ↦ n59_B θ c τ / n59_fS θ c τ - 1,
      fun τ ↦ n53_h_H θ c τ - G - n59_B θ c τ, ?_, ?_, ?_⟩
    · have h := hB.sub_const 1; rwa [sub_self] at h
    · have h := ((hV.const_mul I).add hQ).sub_const G
      have e : I * n59_A0 θ + n59_Apm θ - G = 0 := by
        rw [hG, ← hend, n59_A0, n59_Apm]; ring
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [n59_H_split hK c h0 hπ] with τ hs
      rw [hs]; ring
    · filter_upwards [n53_h_ev_T K] with τ hT
      simp only [add_sub_cancel]
      rw [mul_div_cancel₀ _ (hS0 τ (n53_h_T_ne hT))]
      ring

end MockTheta.N59
