module

public import QSeries.Analytic.DilationVanish
import Mathlib.Tactic

/-!
# `c·F(qd) = F(d)` on `ℂ ∖ {0}` has only the solution `0` when `c ∉ q^ℤ`

For `q, c ∈ ℂ` with `0 < ‖q‖ < 1` and `c ≠ qⁿ` for all `n ∈ ℤ`: a function `F` holomorphic on
`ℂ ∖ {0}` with `c·F(qd) = F(d)` for all `d ≠ 0` vanishes (`eq_zero_of_mul_dilation_eq_of_ne_zpow`).
This extends `eq_zero_of_mul_dilation_eq` (`‖q‖ < ‖c‖ < 1`): multiplication by `dᵐ` replaces `c`
by `c·q^{−m}`, which moves `‖c‖` into `(‖q‖, 1]`; the case `‖c‖ = 1`, `c ≠ 1`, is Liouville's
theorem for the bounded function `F`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Set Function

variable {q c : ℂ} {F : ℂ → ℂ}

/-- The case `‖c‖ = 1`, `c ≠ 1`: a holomorphic `F` on `ℂ ∖ {0}` with `c·F(qd) = F(d)` is `0`. -/
theorem eq_zero_of_mul_dilation_eq_of_norm_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hc : ‖c‖ = 1)
    (hc1 : c ≠ 1) (hF : DifferentiableOn ℂ F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → c * F (q * d) = F d) : ∀ d : ℂ, d ≠ 0 → F d = 0 := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_on_annulus hF.continuousOn hr 1
  have hbd : ∀ d : ℂ, d ≠ 0 → ‖F d‖ ≤ M := fun d hd ↦ by
    obtain ⟨n, h1, h2⟩ := exists_zpow_mul_mem_annulus hq0 hq hd
    rw [← zpow_mul_dilation_eq hq0 hc0 hfe n hd, norm_mul, norm_zpow, hc, one_zpow, one_mul]
    refine hM _ ?_ ?_
    · rw [norm_mul, norm_zpow]; exact h1.le
    · rw [norm_mul, norm_zpow]; exact h2
  set Gh : ℂ → ℂ := update F 0 (limUnder (𝓝[≠] 0) F) with hGh
  have hball : DifferentiableOn ℂ Gh (Metric.ball 0 1) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 one_pos)
      (hF.mono fun d hd ↦ hd.2) ⟨M, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hbd d hd.2
  have hne : ∀ d : ℂ, d ≠ 0 → Gh d = F d := fun d hd ↦ update_of_ne hd _ _
  have hdiff : Differentiable ℂ Gh := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · exact (hball 0 (Metric.mem_ball_self one_pos)).differentiableAt
        (Metric.ball_mem_nhds 0 one_pos)
    · refine (hF.differentiableAt (isOpen_compl_singleton.mem_nhds hd)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hd] with x hx using hne x hx
  have hG0 : ‖Gh 0‖ ≤ M := by
    have hqk : Tendsto (fun k : ℕ ↦ q ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun k : ℕ ↦ Gh (q ^ (k + 1))) atTop (𝓝 (Gh 0)) :=
      (hdiff.continuous.tendsto 0).comp hqk
    refine le_of_tendsto h1.norm (Eventually.of_forall fun k ↦ ?_)
    rw [hne _ (pow_ne_zero _ hq0)]
    exact hbd _ (pow_ne_zero _ hq0)
  have hbdd : Bornology.IsBounded (range Gh) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨d, rfl⟩
    rcases eq_or_ne d 0 with rfl | hd
    · exact hG0
    · rw [hne d hd]; exact hbd d hd
  have hconst : ∀ d : ℂ, Gh d = Gh 1 := fun d ↦ hdiff.apply_eq_apply_of_bounded hbdd d 1
  have h1 : F 1 = 0 := by
    have e1 := hfe 1 one_ne_zero
    rw [mul_one, ← hne q hq0, hconst q, hne 1 one_ne_zero] at e1
    have : (c - 1) * F 1 = 0 := by linear_combination e1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc1)
  intro d hd
  rw [← hne d hd, hconst d, hne 1 one_ne_zero, h1]

/-- **`c·F(qd) = F(d)` with `c ∉ q^ℤ`**: a function `F` holomorphic on `ℂ ∖ {0}` with
`c·F(qd) = F(d)` for all `d ≠ 0`, where `0 < ‖q‖ < 1` and `c ≠ qⁿ` for all `n ∈ ℤ`, vanishes
on `ℂ ∖ {0}`. -/
theorem eq_zero_of_mul_dilation_eq_of_ne_zpow (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hcq : ∀ n : ℤ, c ≠ q ^ n) (hF : DifferentiableOn ℂ F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → c * F (q * d) = F d) : ∀ d : ℂ, d ≠ 0 → F d = 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · intro d hd; rw [← hfe d hd, zero_mul]
  obtain ⟨n, h1, h2⟩ := exists_zpow_mul_mem_annulus hq0 hq hc0
  set G : ℂ → ℂ := fun d ↦ d ^ (-n) * F d with hG
  have hGd : DifferentiableOn ℂ G {0}ᶜ :=
    ((differentiableOn_id.zpow (Or.inl fun d hd ↦ hd)).mul hF)
  have hGfe : ∀ d : ℂ, d ≠ 0 → (q ^ n * c) * G (q * d) = G d := fun d hd ↦ by
    simp only [hG]
    rw [← hfe d hd, mul_zpow, zpow_neg q]
    have : q ^ n ≠ 0 := zpow_ne_zero n hq0
    field_simp
  have hG0 : ∀ d : ℂ, d ≠ 0 → G d = 0 := by
    rw [← norm_zpow, ← norm_mul] at h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · exact eq_zero_of_mul_dilation_eq hq0 h1 h2 hGd hGfe
    · refine eq_zero_of_mul_dilation_eq_of_norm_one hq0 hq h2 ?_ hGd hGfe
      intro h
      refine hcq (-n) ?_
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_right h
  intro d hd
  have := hG0 d hd
  simp only [hG] at this
  exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ hd)

end QSeries.Analytic
