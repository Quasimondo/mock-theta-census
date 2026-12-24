module

public import QSeries.Analytic.QDifferenceVanish
import Mathlib.Tactic

/-!
# A first-order `q`-difference equation without holomorphic solutions on `ℂ ∖ {0}`

For `q, c ∈ ℂ` with `0 < ‖q‖ < ‖c‖ < 1`: a function `F` holomorphic on `ℂ ∖ {0}` with

`c·F(qd) = F(d)` for all `d ≠ 0`

is `0` (`eq_zero_of_mul_dilation_eq`). For the Laurent coefficients of `F` the equation is
`a_k·(c·q^k − 1) = 0`, and `c·q^k ≠ 1` because `|q| < |c| < 1`. Mathlib has no Laurent expansion
on `ℂ ∖ {0}`; the proof here is a growth argument: with `M` a bound of `F` on `‖q‖ ≤ ‖d‖ ≤ 1`,
`F(d) = cⁿF(qⁿd)` gives `‖F(d)‖ ≤ ‖c‖^N·M` for `‖d‖ ≥ ‖q‖^{−N}` and `‖d·F(d)‖ ≤ M` for
`0 < ‖d‖ ≤ 1`. So `d·F(d)` extends to an entire function vanishing at `0`, `F` extends to an
entire function that tends to `0` at infinity, and it is `0` by Liouville's theorem.

Use: Kronecker's formula `Σ_r xʳ/(1 − yqʳ) = (q; q)∞³·j(xy)/(j(x)·j(y))`
(`QSeries.AppellLerch.hasSum_kronecker`), where the difference of the two sides, divided by a
theta function, satisfies this equation with `c = x`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Set Function

variable {q c : ℂ} {F : ℂ → ℂ}

/-- `cⁿ·F(qⁿd) = F(d)` for every `n ∈ ℤ`, if `c·F(qd) = F(d)`. -/
theorem zpow_mul_dilation_eq (hq0 : q ≠ 0) (hc0 : c ≠ 0)
    (hfe : ∀ d : ℂ, d ≠ 0 → c * F (q * d) = F d) (n : ℤ) {d : ℂ} (hd : d ≠ 0) :
    c ^ n * F (q ^ n * d) = F d := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := hfe _ (mul_ne_zero (zpow_ne_zero (n : ℤ) hq0) hd)
    rw [zpow_add_one₀ hc0, zpow_add_one₀ hq0, mul_assoc (c ^ (n : ℤ)),
      show q ^ (n : ℤ) * q * d = q * (q ^ (n : ℤ) * d) by ring, h1, ih]
  | pred n ih =>
    have h1 := hfe _ (mul_ne_zero (zpow_ne_zero (-(n : ℤ) - 1) hq0) hd)
    rw [← mul_assoc, ← zpow_one_add₀ hq0, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by ring] at h1
    rw [← h1, ← mul_assoc, ← zpow_add_one₀ hc0, sub_add_cancel]
    exact ih

/-- Every `d ≠ 0` is moved into the annulus `‖q‖ < ‖·‖ ≤ 1` by a power of `q`. -/
theorem exists_zpow_mul_mem_annulus (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {d : ℂ} (hd : d ≠ 0) :
    ∃ n : ℤ, ‖q‖ < ‖q‖ ^ n * ‖d‖ ∧ ‖q‖ ^ n * ‖d‖ ≤ 1 := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr hd) (one_lt_inv₀ hr |>.mpr hq)
  rw [inv_zpow] at h1 h2
  have hp : 0 < ‖q‖ ^ n := zpow_pos hr n
  have hp1 : 0 < ‖q‖ ^ (n + 1) := zpow_pos hr (n + 1)
  refine ⟨n + 1, ?_, ?_⟩
  · have h3 := mul_lt_mul_of_pos_left h1 hp
    rw [mul_inv_cancel₀ hp.ne'] at h3
    rw [zpow_add_one₀ hr.ne']
    nlinarith
  · have h3 := mul_le_mul_of_nonneg_left h2 hp1.le
    rwa [mul_inv_cancel₀ hp1.ne'] at h3

/-- **A first-order `q`-difference equation without solutions on `ℂ ∖ {0}`**: a function `F`
holomorphic on `ℂ ∖ {0}` with `c·F(qd) = F(d)` for all `d ≠ 0`, where `0 < ‖q‖ < ‖c‖ < 1`,
vanishes on `ℂ ∖ {0}`. -/
theorem eq_zero_of_mul_dilation_eq (hq0 : q ≠ 0) (hqc : ‖q‖ < ‖c‖) (hc : ‖c‖ < 1)
    (hF : DifferentiableOn ℂ F {0}ᶜ) (hfe : ∀ d : ℂ, d ≠ 0 → c * F (q * d) = F d) :
    ∀ d : ℂ, d ≠ 0 → F d = 0 := by
  have hr : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hq1 : ‖q‖ < 1 := hqc.trans hc
  have hcn : 0 < ‖c‖ := hr.trans hqc
  have hc0 : c ≠ 0 := norm_pos_iff.mp hcn
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_on_annulus hF.continuousOn hr 1
  -- the value at `d` through the value in the annulus
  have hval : ∀ d : ℂ, d ≠ 0 → ∃ n : ℤ, ‖q‖ < ‖q‖ ^ n * ‖d‖ ∧ ‖q‖ ^ n * ‖d‖ ≤ 1 ∧
      ‖F d‖ ≤ ‖c‖ ^ n * M := fun d hd ↦ by
    obtain ⟨n, h1, h2⟩ := exists_zpow_mul_mem_annulus hq0 hq1 hd
    refine ⟨n, h1, h2, ?_⟩
    rw [← zpow_mul_dilation_eq hq0 hc0 hfe n hd, norm_mul, norm_zpow]
    refine mul_le_mul_of_nonneg_left (hM _ ?_ ?_) (zpow_nonneg hcn.le n)
    · rw [norm_mul, norm_zpow]; exact h1.le
    · rw [norm_mul, norm_zpow]; exact h2
  -- `F` is bounded by `M` on `‖d‖ ≥ 1`
  have hout : ∀ d : ℂ, 1 ≤ ‖d‖ → ‖F d‖ ≤ M := fun d hd ↦ by
    have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨n, -, h2, h3⟩ := hval d hd0
    have hn : 0 ≤ n := by
      by_contra hneg
      have : 1 < ‖q‖ ^ n := one_lt_zpow_of_neg₀ hr hq1 (by omega)
      nlinarith
    refine h3.trans (mul_le_of_le_one_left hM0 ?_)
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [zpow_natCast]
    exact pow_le_one₀ hcn.le hc.le
  -- `d·F(d)` is bounded by `M` on `0 < ‖d‖ ≤ 1`
  have hin : ∀ d : ℂ, d ≠ 0 → ‖d‖ ≤ 1 → ‖d * F d‖ ≤ M := fun d hd0 hd ↦ by
    obtain ⟨n, h1, h2, h3⟩ := hval d hd0
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hn : n ≤ 0 := by
      by_contra hpos
      have h4 : ‖q‖ ^ n ≤ ‖q‖ ^ (1 : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ hr hq1.le (by omega)
      rw [zpow_one] at h4
      nlinarith [zpow_pos hr n]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [zpow_neg, zpow_natCast] at h2 h3
    have hqk : 0 < ‖q‖ ^ k := pow_pos hr k
    have hck : 0 < ‖c‖ ^ k := pow_pos hcn k
    have h5 : ‖d‖ ≤ ‖q‖ ^ k := by
      have h7 := mul_le_mul_of_nonneg_left h2 hqk.le
      rwa [← mul_assoc, mul_inv_cancel₀ hqk.ne', one_mul, mul_one] at h7
    have h6 : ‖q‖ ^ k ≤ ‖c‖ ^ k := pow_le_pow_left₀ hr.le hqc.le k
    rw [norm_mul]
    calc ‖d‖ * ‖F d‖ ≤ ‖c‖ ^ k * ((‖c‖ ^ k)⁻¹ * M) :=
          mul_le_mul (h5.trans h6) h3 (norm_nonneg _) hck.le
      _ = M := by field_simp
  -- `d·F(d)` extends to an entire function
  set G : ℂ → ℂ := fun d ↦ d * F d with hGdef
  have hG : DifferentiableOn ℂ G {0}ᶜ := differentiableOn_id.mul hF
  set Gh : ℂ → ℂ := update G 0 (limUnder (𝓝[≠] 0) G) with hGh
  have hball : DifferentiableOn ℂ Gh (Metric.ball 0 1) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 one_pos)
      (hG.mono fun d hd ↦ hd.2) ⟨M, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hin d hd.2 (by simpa using (Metric.mem_ball.mp hd.1).le)
  have hne : ∀ d : ℂ, d ≠ 0 → Gh d = G d := fun d hd ↦ update_of_ne hd _ _
  have hdiff : Differentiable ℂ Gh := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · exact (hball 0 (Metric.mem_ball_self one_pos)).differentiableAt
        (Metric.ball_mem_nhds 0 one_pos)
    · refine (hG.differentiableAt (isOpen_compl_singleton.mem_nhds hd)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hd] with x hx using hne x hx
  -- its value at `0` is `0`
  have hG0 : Gh 0 = 0 := by
    have hqk : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1
    have h1 : Tendsto (fun k : ℕ ↦ Gh (q ^ k)) atTop (𝓝 (Gh 0)) :=
      (hdiff.continuous.tendsto 0).comp hqk
    have hqc' : ‖q / c‖ < 1 := by
      rw [norm_div, div_lt_one hcn]; exact hqc
    have h2 : Tendsto (fun k : ℕ ↦ (q / c) ^ k * F 1) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqc').mul_const (F 1)
    refine tendsto_nhds_unique h1 (h2.congr fun k ↦ ?_)
    have h3 := zpow_mul_dilation_eq hq0 hc0 hfe (k : ℤ) (one_ne_zero (α := ℂ))
    rw [mul_one, zpow_natCast, zpow_natCast] at h3
    rw [hne _ (pow_ne_zero k hq0), hGdef, ← h3, div_pow]
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc0
    field_simp
  -- `F` extends to an entire function
  have hFd : Differentiable ℂ (dslope Gh 0) := fun d ↦
    ((Complex.differentiableOn_dslope (s := univ) univ_mem).mpr hdiff.differentiableOn d
      (mem_univ d)).differentiableAt univ_mem
  have hFe : ∀ d : ℂ, d ≠ 0 → dslope Gh 0 d = F d := fun d hd ↦ by
    rw [dslope_of_ne _ hd, slope_def_field, hG0, hne d hd, hGdef, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hd]
  -- which tends to `0` at infinity
  have htend : Tendsto (dslope Gh 0) (cocompact ℂ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h1 : Tendsto (fun N : ℕ ↦ ‖c‖ ^ N * M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hcn.le hc).mul_const M
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
      (max (‖q‖ ^ N)⁻¹ 1)] with d hd
    have hd1 : 1 ≤ ‖d‖ := (le_max_right _ _).trans hd
    have hd0 : d ≠ 0 := norm_pos_iff.mp (by linarith)
    have hqN : 0 < ‖q‖ ^ N := pow_pos hr N
    have h2 : 1 ≤ ‖q ^ (N : ℤ) * d‖ := by
      rw [norm_mul, norm_zpow, zpow_natCast]
      have h4 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hd) hqN.le
      rwa [mul_inv_cancel₀ hqN.ne'] at h4
    have h3 := zpow_mul_dilation_eq hq0 hc0 hfe (N : ℤ) hd0
    rw [dist_zero_right, hFe d hd0, ← h3, norm_mul, norm_zpow, zpow_natCast]
    exact (mul_le_mul_of_nonneg_left (hout _ h2) (pow_nonneg hcn.le N)).trans_lt hN
  intro d hd
  have h0 := hFd.apply_eq_of_tendsto_cocompact d htend
  rwa [hFe d hd] at h0

end QSeries.Analytic
