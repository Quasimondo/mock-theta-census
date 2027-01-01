module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-!
# A `q`-difference equation whose only holomorphic solution on `ℂ ∖ {0}` is `0`

For `q, α, β ∈ ℂ` with `0 < ‖q‖ < 1` and `β ≠ 0`: a function `F` holomorphic on `ℂ ∖ {0}` with

`d²·F(d) = α·F(qd) + β·F(q²d)` for all `d ≠ 0`

is `0` (`eq_zero_of_sq_mul_eq_qDilations`). For the Laurent coefficients of `F` the equation is
`c_k = q^{k+2}·(α + β·q^{k+2})·c_{k+2}`, so a nonzero coefficient forces `|c_{k+2j}|` to grow
faster than any geometric sequence as `j → ∞`. Mathlib has no Laurent expansion on `ℂ ∖ {0}`,
and the proof here is a growth argument for the same equation, with `t = ‖q‖`:

* outwards, `|F(d)| ≤ |d|⁻²·(|α|·|F(qd)| + |β|·|F(q²d)|)`: `F` is bounded on `|d| ≥ R`
  (`qDiffVanish_out_bdd`) and then `|d|^{2j}·|F(d)|` is bounded on `|d| ≥ R_j` for every `j`
  (`qDiffVanish_out_decay`);
* inwards, `F(q²d) = β⁻¹·(d²F(d) − αF(qd))`: with `t^N·(1 + |α|) ≤ |β|` the function
  `G(d) = d^N·F(d)` is bounded on `0 < |d| ≤ 1` (`qDiffVanish_in_bdd`);
* so `G` extends to an entire function that tends to `0` at infinity, and it is `0` by
  Liouville's theorem.

`eq_zero_of_sq_mul_eq_qDilations_of_removable` is the version for a function with removable
singularities on `ℂ ∖ {0}` that satisfies the equation generically.

Use: an equation `L u = 0` of second order in `z ↦ z/Q` for a family `u = D(d, ·)` that is
`q`-periodic in a second variable `d` becomes this equation along the curves `d²z = const`
(`Q = q²`; Lemma P66 of `docs/addendum-v90.md`).

Not covered: `β = 0` (the statement holds, by the Laurent coefficients; the inward step of the
proof here divides by `β`), other powers of `d` on the left, more than two dilations.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Set Function

variable {q α β : ℂ} {F : ℂ → ℂ}


/-- A function continuous on `ℂ ∖ {0}` is bounded on the annulus `a ≤ |d| ≤ b`, `a > 0`. -/
theorem exists_norm_le_on_annulus (hF : ContinuousOn F {0}ᶜ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℂ, a ≤ ‖d‖ → ‖d‖ ≤ b → ‖F d‖ ≤ M := by
  have hK : IsCompact {d : ℂ | a ≤ ‖d‖ ∧ ‖d‖ ≤ b} := by
    have e : {d : ℂ | a ≤ ‖d‖ ∧ ‖d‖ ≤ b} = Metric.closedBall 0 b ∩ {d | a ≤ ‖d‖} := by
      ext d; simp [and_comm]
    rw [e]
    exact (isCompact_closedBall 0 b).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono fun d hd ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    have := hd.1
    rw [norm_zero] at this
    linarith)
  exact ⟨max M 0, le_max_right _ _, fun d h1 h2 ↦ (hM d ⟨h1, h2⟩).trans (le_max_left _ _)⟩

/-- Outwards: `F` is bounded on `|d| ≥ R`. -/
theorem qDiffVanish_out_bdd (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hF : ContinuousOn F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → d ^ 2 * F d = α * F (q * d) + β * F (q ^ 2 * d)) :
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ ∀ d : ℂ, R ≤ ‖d‖ → ‖F d‖ ≤ M := by
  have ht0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set t := ‖q‖ with ht
  set R₀ : ℝ := 1 + ‖α‖ + ‖β‖ with hR₀
  have hR1 : 1 ≤ R₀ := by rw [hR₀]; linarith [norm_nonneg α, norm_nonneg β]
  have hR2 : ‖α‖ + ‖β‖ ≤ R₀ ^ 2 := by nlinarith [norm_nonneg α, norm_nonneg β]
  have hR0 : 0 < R₀ := by linarith
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_on_annulus hF (a := t ^ 2 * R₀) (by positivity) R₀
  refine ⟨t ^ 2 * R₀, M, by positivity, hM0, ?_⟩
  have key : ∀ n : ℕ, ∀ d : ℂ, t ^ 2 * R₀ ≤ ‖d‖ → ‖d‖ ≤ R₀ * t⁻¹ ^ n → ‖F d‖ ≤ M := by
    intro n
    induction n with
    | zero => intro d h1 h2; exact hM d h1 (by simpa using h2)
    | succ n ih =>
      intro d h1 h2
      rcases le_or_gt ‖d‖ R₀ with h3 | h3
      · exact hM d h1 h3
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [norm_zero] at h3
        linarith
      have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have e1 : ‖q * d‖ = t * ‖d‖ := norm_mul _ _
      have e2 : ‖q ^ 2 * d‖ = t ^ 2 * ‖d‖ := by rw [norm_mul, norm_pow]
      have h4 : t * ‖d‖ ≤ R₀ * t⁻¹ ^ n := by
        have : t * ‖d‖ ≤ t * (R₀ * t⁻¹ ^ (n + 1)) := by gcongr
        rw [pow_succ] at this
        calc t * ‖d‖ ≤ t * (R₀ * (t⁻¹ ^ n * t⁻¹)) := this
          _ = R₀ * t⁻¹ ^ n := by field_simp
      have h5 : t ^ 2 * R₀ ≤ t * ‖d‖ := by nlinarith
      have h6 : t ^ 2 * ‖d‖ ≤ t * ‖d‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hdp.le
      have h7 : t ^ 2 * R₀ ≤ t ^ 2 * ‖d‖ := by nlinarith
      have b1 := ih (q * d) (by rw [e1]; exact h5) (by rw [e1]; exact h4)
      have b2 := ih (q ^ 2 * d) (by rw [e2]; exact h7) (by rw [e2]; exact h6.trans h4)
      have h8 : ‖d‖ ^ 2 * ‖F d‖ ≤ (‖α‖ + ‖β‖) * M := by
        have := congrArg norm (hfe d hd0)
        rw [norm_mul, norm_pow] at this
        rw [this]
        calc ‖α * F (q * d) + β * F (q ^ 2 * d)‖
            ≤ ‖α‖ * ‖F (q * d)‖ + ‖β‖ * ‖F (q ^ 2 * d)‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
          _ ≤ ‖α‖ * M + ‖β‖ * M := by gcongr
          _ = (‖α‖ + ‖β‖) * M := by ring
      have h9 : ‖d‖ ^ 2 * ‖F d‖ ≤ ‖d‖ ^ 2 * M := by
        refine h8.trans ?_
        gcongr
        exact hR2.trans (by gcongr)
      exact le_of_mul_le_mul_left h9 (by positivity)
  intro d hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖d‖ / R₀) ((one_lt_inv₀ ht0).mpr hq)
  refine key n d hd ?_
  rw [div_lt_iff₀ hR0] at hn
  linarith

/-- Outwards: `|d|^{2j}·|F(d)|` is bounded on `|d| ≥ R_j`, for every `j`. -/
theorem qDiffVanish_out_decay (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hF : ContinuousOn F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → d ^ 2 * F d = α * F (q * d) + β * F (q ^ 2 * d)) (j : ℕ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ d : ℂ, R ≤ ‖d‖ → ‖d‖ ^ (2 * j) * ‖F d‖ ≤ C := by
  have ht0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set t := ‖q‖ with ht
  induction j with
  | zero =>
    obtain ⟨R, M, hR, hM0, hM⟩ := qDiffVanish_out_bdd hq0 hq hF hfe
    exact ⟨R, M, hR, hM0, fun d hd ↦ by simpa using hM d hd⟩
  | succ j ih =>
    obtain ⟨R, C, hR, hC0, hC⟩ := ih
    refine ⟨R / t ^ 2, (‖α‖ * t⁻¹ ^ (2 * j) + ‖β‖ * (t⁻¹ ^ 2) ^ (2 * j)) * C, by positivity,
      by positivity, fun d hd ↦ ?_⟩
    rw [div_le_iff₀ (by positivity)] at hd
    have hdp : 0 < ‖d‖ := by
      by_contra h
      have : ‖d‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg d)
      rw [this] at hd
      linarith
    have hd0 : d ≠ 0 := norm_pos_iff.mp hdp
    have e1 : ‖q * d‖ = t * ‖d‖ := norm_mul _ _
    have e2 : ‖q ^ 2 * d‖ = t ^ 2 * ‖d‖ := by rw [norm_mul, norm_pow]
    have b1 := hC (q * d) (by rw [e1]; nlinarith)
    have b2 := hC (q ^ 2 * d) (by rw [e2]; linarith)
    have c1 : ‖d‖ ^ (2 * j) * ‖F (q * d)‖ ≤ t⁻¹ ^ (2 * j) * C := by
      have : ‖d‖ ^ (2 * j) * ‖F (q * d)‖ =
          t⁻¹ ^ (2 * j) * (‖q * d‖ ^ (2 * j) * ‖F (q * d)‖) := by
        rw [e1, mul_pow, inv_pow]; field_simp
      rw [this]; gcongr
    have c2 : ‖d‖ ^ (2 * j) * ‖F (q ^ 2 * d)‖ ≤ (t⁻¹ ^ 2) ^ (2 * j) * C := by
      have : ‖d‖ ^ (2 * j) * ‖F (q ^ 2 * d)‖ =
          (t⁻¹ ^ 2) ^ (2 * j) * (‖q ^ 2 * d‖ ^ (2 * j) * ‖F (q ^ 2 * d)‖) := by
        rw [e2, mul_pow, inv_pow, inv_pow]; field_simp
      rw [this]; gcongr
    have h := congrArg norm (hfe d hd0)
    rw [norm_mul, norm_pow] at h
    calc ‖d‖ ^ (2 * (j + 1)) * ‖F d‖ = ‖d‖ ^ (2 * j) * (‖d‖ ^ 2 * ‖F d‖) := by ring
      _ = ‖d‖ ^ (2 * j) * ‖α * F (q * d) + β * F (q ^ 2 * d)‖ := by rw [h]
      _ ≤ ‖d‖ ^ (2 * j) * (‖α‖ * ‖F (q * d)‖ + ‖β‖ * ‖F (q ^ 2 * d)‖) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ = ‖α‖ * (‖d‖ ^ (2 * j) * ‖F (q * d)‖) + ‖β‖ * (‖d‖ ^ (2 * j) * ‖F (q ^ 2 * d)‖) := by
          ring
      _ ≤ ‖α‖ * (t⁻¹ ^ (2 * j) * C) + ‖β‖ * ((t⁻¹ ^ 2) ^ (2 * j) * C) := by gcongr
      _ = (‖α‖ * t⁻¹ ^ (2 * j) + ‖β‖ * (t⁻¹ ^ 2) ^ (2 * j)) * C := by ring

/-- Inwards: `d^N·F(d)` is bounded on `0 < |d| ≤ 1` for a suitable `N`. -/
theorem qDiffVanish_in_bdd (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hβ : β ≠ 0) (hF : ContinuousOn F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → d ^ 2 * F d = α * F (q * d) + β * F (q ^ 2 * d)) :
    ∃ N : ℕ, ∃ M : ℝ, ∀ d : ℂ, d ≠ 0 → ‖d‖ ≤ 1 → ‖d ^ N * F d‖ ≤ M := by
  have ht0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set t := ‖q‖ with ht
  have hβ0 : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hα1 : 0 < 1 + ‖α‖ := by linarith [norm_nonneg α]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hβ0 hα1) hq
  rw [lt_div_iff₀ hα1] at hN
  have hG : ContinuousOn (fun d : ℂ ↦ d ^ N * F d) {0}ᶜ := (continuousOn_pow N).mul hF
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_on_annulus hG (a := t ^ 2) (by positivity) 1
  refine ⟨N, M, ?_⟩
  have step : ∀ e : ℂ, e ≠ 0 → ‖e‖ ≤ 1 → ‖e ^ N * F e‖ ≤ M → ‖(q * e) ^ N * F (q * e)‖ ≤ M →
      ‖(q ^ 2 * e) ^ N * F (q ^ 2 * e)‖ ≤ M := by
    intro e he0 he1 b1 b2
    have h := hfe e he0
    have e3 : β * ((q ^ 2 * e) ^ N * F (q ^ 2 * e)) =
        q ^ (2 * N) * e ^ 2 * (e ^ N * F e) - α * q ^ N * ((q * e) ^ N * F (q * e)) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      linear_combination (-(q ^ (2 * N) * e ^ N)) * h
    have h1 : ‖β‖ * ‖(q ^ 2 * e) ^ N * F (q ^ 2 * e)‖ ≤ ‖β‖ * M := by
      rw [← norm_mul, e3]
      calc ‖q ^ (2 * N) * e ^ 2 * (e ^ N * F e) - α * q ^ N * ((q * e) ^ N * F (q * e))‖
          ≤ t ^ (2 * N) * ‖e‖ ^ 2 * ‖e ^ N * F e‖ + ‖α‖ * t ^ N * ‖(q * e) ^ N * F (q * e)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul (α * q ^ N), norm_mul α, norm_pow, norm_pow,
              norm_pow]
        _ ≤ t ^ N * 1 * M + ‖α‖ * t ^ N * M := by
            have a1 : t ^ (2 * N) ≤ t ^ N := pow_le_pow_of_le_one ht0.le hq.le (by omega)
            have a2 : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg e) he1
            have a3 : t ^ (2 * N) * ‖e‖ ^ 2 ≤ t ^ N * 1 :=
              mul_le_mul a1 a2 (by positivity) (by positivity)
            exact add_le_add (mul_le_mul a3 b1 (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left b2 (by positivity))
        _ = t ^ N * (1 + ‖α‖) * M := by ring
        _ ≤ ‖β‖ * M := by gcongr
    exact le_of_mul_le_mul_left h1 hβ0
  have key : ∀ n : ℕ, ∀ d : ℂ, t ^ (n + 2) ≤ ‖d‖ → ‖d‖ ≤ 1 → ‖d ^ N * F d‖ ≤ M := by
    intro n
    induction n with
    | zero => intro d h1 h2; exact hM d (by simpa using h1) h2
    | succ n ih =>
      intro d h1 h2
      rcases le_or_gt (t ^ (n + 2)) ‖d‖ with h3 | h3
      · exact ih d h3 h2
      have hd : d = q ^ 2 * (d / q ^ 2) := by field_simp
      have he : ‖d / q ^ 2‖ = ‖d‖ / t ^ 2 := by rw [norm_div, norm_pow]
      have tn1 : t ^ n ≤ 1 := pow_le_one₀ ht0.le hq.le
      have he1 : t ^ (n + 1) ≤ ‖d / q ^ 2‖ := by
        rw [he, le_div_iff₀ (by positivity)]
        calc t ^ (n + 1) * t ^ 2 = t ^ (n + 1 + 2) := by ring
          _ ≤ ‖d‖ := h1
      have he2 : ‖d / q ^ 2‖ ≤ t ^ n := by
        rw [he, div_le_iff₀ (by positivity)]
        calc ‖d‖ ≤ t ^ (n + 2) := h3.le
          _ = t ^ n * t ^ 2 := by ring
      have he0 : d / q ^ 2 ≠ 0 := by
        rw [← norm_pos_iff]
        exact lt_of_lt_of_le (by positivity) he1
      have e1 : ‖q * (d / q ^ 2)‖ = t * ‖d / q ^ 2‖ := norm_mul _ _
      rw [hd]
      refine step _ he0 (he2.trans tn1) (ih _ ?_ (he2.trans tn1)) (ih _ ?_ ?_)
      · calc t ^ (n + 2) = t ^ (n + 1) * t := by ring
          _ ≤ t ^ (n + 1) * 1 := by gcongr
          _ = t ^ (n + 1) := mul_one _
          _ ≤ _ := he1
      · rw [e1]
        calc t ^ (n + 2) = t * t ^ (n + 1) := by ring
          _ ≤ t * ‖d / q ^ 2‖ := by gcongr
      · rw [e1]
        nlinarith [norm_nonneg (d / q ^ 2)]
  intro d hd0 hd1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hd0) hq
  refine key n d ?_ hd1
  calc t ^ (n + 2) = t ^ n * t ^ 2 := by ring
    _ ≤ t ^ n * 1 := by gcongr; exact pow_le_one₀ ht0.le hq.le
    _ = t ^ n := mul_one _
    _ ≤ ‖d‖ := hn.le

/-- **A `q`-difference equation without solutions on `ℂ ∖ {0}`**: a function `F` holomorphic
on `ℂ ∖ {0}` with `d²·F(d) = α·F(qd) + β·F(q²d)` for all `d ≠ 0`, where `0 < ‖q‖ < 1` and
`β ≠ 0`, vanishes on `ℂ ∖ {0}`. -/
theorem eq_zero_of_sq_mul_eq_qDilations (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hβ : β ≠ 0)
    (hF : DifferentiableOn ℂ F {0}ᶜ)
    (hfe : ∀ d : ℂ, d ≠ 0 → d ^ 2 * F d = α * F (q * d) + β * F (q ^ 2 * d)) :
    ∀ d : ℂ, d ≠ 0 → F d = 0 := by
  obtain ⟨N, M, hM⟩ := qDiffVanish_in_bdd hq0 hq hβ hF.continuousOn hfe
  obtain ⟨R, C, hR, hC0, hC⟩ := qDiffVanish_out_decay hq0 hq hF.continuousOn hfe (N + 1)
  set G : ℂ → ℂ := fun d ↦ d ^ N * F d with hGdef
  have hG : DifferentiableOn ℂ G {0}ᶜ := (differentiableOn_pow N).mul hF
  set Gh : ℂ → ℂ := update G 0 (limUnder (𝓝[≠] 0) G) with hGh
  have hball : DifferentiableOn ℂ Gh (Metric.ball 0 1) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 one_pos)
      (hG.mono fun d hd ↦ hd.2) ⟨M, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hM d hd.2 (by simpa using (Metric.mem_ball.mp hd.1).le)
  have hne : ∀ d : ℂ, d ≠ 0 → Gh d = G d := fun d hd ↦ update_of_ne hd _ _
  have hdiff : Differentiable ℂ Gh := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · exact (hball 0 (Metric.mem_ball_self one_pos)).differentiableAt
        (Metric.ball_mem_nhds 0 one_pos)
    · refine (hG.differentiableAt (isOpen_compl_singleton.mem_nhds hd)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hd] with x hx using hne x hx
  have htend : Tendsto Gh (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun d : ℂ ↦ C * ‖d‖⁻¹) ?_ ?_
    · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max R 1)] with d hd
      have hd1 : 1 ≤ ‖d‖ := (le_max_right _ _).trans hd
      have hd0 : d ≠ 0 := by
        rw [← norm_pos_iff]; linarith
      have h1 := hC d ((le_max_left _ _).trans hd)
      rw [hne d hd0, hGdef, norm_mul, norm_pow]
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
      calc ‖d‖ ^ N * ‖F d‖ * ‖d‖ ≤ ‖d‖ ^ N * ‖F d‖ * ‖d‖ ^ (N + 2) := by
            gcongr
            exact le_self_pow₀ hd1 (by omega)
        _ = ‖d‖ ^ (2 * (N + 1)) * ‖F d‖ := by ring
        _ ≤ C := h1
    · have := (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul C
      simpa using this
  intro d hd
  have h0 := hdiff.apply_eq_of_tendsto_cocompact d htend
  rw [hne d hd, hGdef] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N hd)

/-! ### Removable singularities -/

/-- **The same for removable singularities**: let `F` agree near every `d₀ ≠ 0`, off `d₀`, with
a function analytic at `d₀`, and let `d²·F(d) = α·F(qd) + β·F(q²d)` hold near every `d₀ ≠ 0`,
off `d₀` (`0 < ‖q‖ < 1`, `β ≠ 0`). Then `F(d₀) = 0` at every `d₀ ≠ 0` where `F` is continuous.
(`F̂(d) = lim_{x → d, x ≠ d} F(x)` is holomorphic on `ℂ ∖ {0}`, satisfies the equation
everywhere, and `eq_zero_of_sq_mul_eq_qDilations` applies.) -/
theorem eq_zero_of_sq_mul_eq_qDilations_of_removable (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hβ : β ≠ 0)
    (hF : ∀ d₀ : ℂ, d₀ ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g d₀ ∧ F =ᶠ[𝓝[≠] d₀] g)
    (hfe : ∀ d₀ : ℂ, d₀ ≠ 0 →
      ∀ᶠ d in 𝓝[≠] d₀, d ^ 2 * F d = α * F (q * d) + β * F (q ^ 2 * d)) :
    ∀ d₀ : ℂ, d₀ ≠ 0 → ContinuousAt F d₀ → F d₀ = 0 := by
  set Fh : ℂ → ℂ := fun d ↦ limUnder (𝓝[≠] d) F with hFh
  have hloc : ∀ (d₀ : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g d₀ → F =ᶠ[𝓝[≠] d₀] g →
      Fh =ᶠ[𝓝 d₀] g := by
    intro d₀ g hg hFg
    have h1 : ∀ᶠ x in 𝓝 d₀, x ≠ d₀ → F x = g x := eventually_nhdsWithin_iff.mp hFg
    filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr h1] with d₁ ha hb
    have h2 : F =ᶠ[𝓝[≠] d₁] g := by
      rcases eq_or_ne d₁ d₀ with rfl | hne
      · exact hFg
      · have : ∀ᶠ x in 𝓝 d₁, F x = g x := by
          filter_upwards [hb, eventually_ne_nhds hne] with x hx hx' using hx hx'
        exact this.filter_mono nhdsWithin_le_nhds
    have h3 : Tendsto F (𝓝[≠] d₁) (𝓝 (g d₁)) :=
      (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h2.symm
    exact h3.limUnder_eq
  have hFhF : ∀ d₀ : ℂ, d₀ ≠ 0 → Fh =ᶠ[𝓝[≠] d₀] F := by
    intro d₀ hd₀
    obtain ⟨g, hg, hFg⟩ := hF d₀ hd₀
    exact ((hloc d₀ g hg hFg).filter_mono nhdsWithin_le_nhds).trans hFg.symm
  have hFhA : ∀ d₀ : ℂ, d₀ ≠ 0 → AnalyticAt ℂ Fh d₀ := by
    intro d₀ hd₀
    obtain ⟨g, hg, hFg⟩ := hF d₀ hd₀
    exact hg.congr (hloc d₀ g hg hFg).symm
  have hdiff : DifferentiableOn ℂ Fh {0}ᶜ := fun d hd ↦
    (hFhA d hd).differentiableAt.differentiableWithinAt
  have hmul : ∀ c : ℂ, c ≠ 0 → ∀ d₀ : ℂ, d₀ ≠ 0 →
      ∀ᶠ d in 𝓝[≠] d₀, Fh (c * d) = F (c * d) := by
    intro c hc d₀ hd₀
    have ht : Tendsto (fun d : ℂ ↦ c * d) (𝓝[≠] d₀) (𝓝[≠] (c * d₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_mul c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun d hd ↦ by simpa [hc] using hd)
    exact ht.eventually (hFhF (c * d₀) (mul_ne_zero hc hd₀))
  have hfe' : ∀ d : ℂ, d ≠ 0 → d ^ 2 * Fh d = α * Fh (q * d) + β * Fh (q ^ 2 * d) := by
    intro d₀ hd₀
    have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    have hev : (fun d : ℂ ↦ d ^ 2 * Fh d) =ᶠ[𝓝[≠] d₀]
        fun d ↦ α * Fh (q * d) + β * Fh (q ^ 2 * d) := by
      filter_upwards [hfe d₀ hd₀, hFhF d₀ hd₀, hmul q hq0 d₀ hd₀, hmul (q ^ 2) hq2 d₀ hd₀]
        with d h1 h2 h3 h4
      rw [h2, h3, h4, h1]
    have c0 := (hFhA d₀ hd₀).continuousAt
    have c1 : ContinuousAt (fun d : ℂ ↦ Fh (q * d)) d₀ :=
      ContinuousAt.comp (f := fun d : ℂ ↦ q * d)
        (hFhA (q * d₀) (mul_ne_zero hq0 hd₀)).continuousAt (continuous_const_mul q).continuousAt
    have c2 : ContinuousAt (fun d : ℂ ↦ Fh (q ^ 2 * d)) d₀ :=
      ContinuousAt.comp (f := fun d : ℂ ↦ q ^ 2 * d)
        (hFhA (q ^ 2 * d₀) (mul_ne_zero hq2 hd₀)).continuousAt
        (continuous_const_mul (q ^ 2)).continuousAt
    have l1 : Tendsto (fun d : ℂ ↦ d ^ 2 * Fh d) (𝓝[≠] d₀) (𝓝 (d₀ ^ 2 * Fh d₀)) :=
      ((continuous_pow 2).continuousAt.mul c0).tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun d : ℂ ↦ α * Fh (q * d) + β * Fh (q ^ 2 * d)) (𝓝[≠] d₀)
        (𝓝 (α * Fh (q * d₀) + β * Fh (q ^ 2 * d₀))) :=
      ((continuousAt_const.mul c1).add (continuousAt_const.mul c2)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique (l1.congr' hev) l2
  intro d₀ hd₀ hc
  have h := eq_zero_of_sq_mul_eq_qDilations hq0 hq hβ hdiff hfe' d₀ hd₀
  have e : Fh d₀ = F d₀ := (hc.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  rw [← e, h]

end QSeries.Analytic
