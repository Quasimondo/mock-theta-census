module

public import MockTheta.N76JP292b
public import MockTheta.N71E2Meas
public import QSeries.Analytic.LaplaceMonomial
public import QSeries.Analytic.ParamHolo
import Mathlib.Tactic

/-!
# v228 Lemma P292 (d): the expansion of `𝔅_θ` in powers of `τ` near `û = π/3`

`E_k(û)` (`n76_jd_Ek`) are the Taylor coefficients at `s = 0` of `s ↦ E(û, s)`, defined by the
Cauchy integral over `|s| = 3/2` (`cauchyPowerSeries`). For `|û − π/3| ≤ 0.54` and `|s| ≤ 3/2`
the point `(û, s)` lies in `Ω` (`π·dist(û, 2πℤ) ≥ π(π/3 − 0.54) > 1.59`), so:

* `E(û, s) = Σ_k E_k(û)s^k` for `|s| < 3/2` (`n76_jd_series`), `|E_k(û)| ≤ M(2/3)^k` with one
  constant `M` (`n76_jd_coef`), hence `|E(û, s) − Σ_{k<N} E_k(û)s^k| ≤ 3M|s|^N` for `|s| ≤ 1`
  (`n76_jd_rem`);
* the `E_k` are holomorphic on `|û − π/3| < 0.54` (`n76_jd_Ek_diff`, a parametric integral);
* on the ray `s = re^{iθ}`, `r ≥ 1`, Lemma P292 (c) bounds `E`; `∫₀^{∞e^{iθ}} e^{−s/τ}s^k ds =
  k!τ^{k+1}` (`QSeries.Analytic.integral_pow_mul_cexp_neg_Ioi`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52

/-- `E_k(û)`: the `k`-th Taylor coefficient of `s ↦ E(û, s)` at `0` (Cauchy integral over
`|s| = 3/2`). -/
def n76_jd_Ek (k : ℕ) (w : ℂ) : ℂ :=
  cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2) k (fun _ ↦ 1)

lemma n76_jd_mem {w s : ℂ} (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54)
    (hs : s ∈ closedBall (0 : ℂ) (3 / 2)) : (w, s) ∈ Omega := by
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_closedBall, dist_zero_right] at hs
  have hp := Real.pi_gt_d2
  have hp4 := Real.pi_lt_d2
  have n3 : ‖(((π / 3 : ℝ)) : ℂ)‖ = π / 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hup : ‖w‖ ≤ π := by
    have := norm_le_norm_add_norm_sub' w ((π / 3 : ℝ) : ℂ)
    rw [n3] at this; linarith
  have hlo : π / 3 - 0.54 ≤ ‖w‖ := by
    have := norm_sub_norm_le ((π / 3 : ℝ) : ℂ) w
    rw [n3, norm_sub_rev] at this; linarith
  change ‖s‖ < π * infDist w S2pi
  rw [infDist_S2pi hup]
  nlinarith

lemma n76_jd_isCompact :
    IsCompact (closedBall ((π / 3 : ℝ) : ℂ) 0.54 ×ˢ closedBall (0 : ℂ) (3 / 2)) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- One bound for `E` on `|û − π/3| ≤ 0.54`, `|s| ≤ 3/2`. -/
lemma n76_jd_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M := by
  obtain ⟨M, hM⟩ := n76_jd_isCompact.exists_bound_of_continuousOn
    (lemmaP239_a.1.continuousOn.mono fun p hp ↦ n76_jd_mem hp.1 hp.2)
  refine ⟨max M 0, le_max_right _ _, fun w hw s hs ↦ (hM (w, s) ⟨hw, hs⟩).trans
    (le_max_left _ _)⟩

lemma n76_jd_diffS {w : ℂ} (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54) :
    DifferentiableOn ℂ (fun s ↦ Econv (w, s)) (closedBall 0 (3 / 2)) :=
  lemmaP239_a.1.comp (by fun_prop : Differentiable ℂ fun s : ℂ ↦ (w, s)).differentiableOn
    fun _ hs ↦ n76_jd_mem hw hs

lemma n76_jd_R : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num

lemma n76_jd_hasFPS {w : ℂ} (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54) :
    HasFPowerSeriesOnBall (fun s ↦ Econv (w, s))
      (cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2)) 0 (3 / 2 : ℝ≥0) := by
  have h := (n76_jd_diffS hw).hasFPowerSeriesOnBall (R := (3 / 2 : ℝ≥0)) (by norm_num)
  rwa [n76_jd_R] at h

lemma n76_jd_apply (w s : ℂ) (n : ℕ) :
    cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2) n (fun _ ↦ s) = s ^ n * n76_jd_Ek n w := by
  have h := (cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2) n).map_smul_univ
    (fun _ ↦ s) (fun _ ↦ (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, n76_jd_Ek]

/-- `E(û, s) = Σ_k E_k(û)s^k` for `|s| < 3/2`. -/
lemma n76_jd_series {w : ℂ} (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54) {s : ℂ}
    (hs : ‖s‖ < 3 / 2) : HasSum (fun n ↦ s ^ n * n76_jd_Ek n w) (Econv (w, s)) := by
  have h := (n76_jd_hasFPS hw).hasSum (y := s) (by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    simpa using hs)
  simp only [zero_add, n76_jd_apply] at h
  exact h

lemma n76_jd_coef {M : ℝ} (hM : ∀ w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54) (n : ℕ) :
    ‖n76_jd_Ek n w‖ ≤ M * (2 / 3) ^ n := by
  have hpi := Real.pi_pos
  have h1 : ‖n76_jd_Ek n w‖ ≤ ‖cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2) n‖ := by
    have := (cauchyPowerSeries (fun s ↦ Econv (w, s)) 0 (3 / 2) n).le_opNorm (fun _ ↦ 1)
    simpa only [n76_jd_Ek, norm_one, Finset.prod_const_one, mul_one] using this
  refine h1.trans ((norm_cauchyPowerSeries_le _ _ _ n).trans ?_)
  have hint : ∫ θ : ℝ in 0..2 * π, ‖Econv (w, circleMap 0 (3 / 2) θ)‖ ≤ M * (2 * π) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun θ ↦ ‖Econv (w, circleMap 0 (3 / 2) θ)‖) (C := M) (fun θ _ ↦ by
        rw [norm_norm]
        refine hM w hw _ ?_
        rw [mem_closedBall, dist_zero_right, norm_circleMap_zero]; norm_num)
    rw [sub_zero, abs_of_pos (by positivity)] at h
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
  gcongr
  calc (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖Econv (w, circleMap 0 (3 / 2) θ)‖
      ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

/-- The Taylor remainder: `|E(û, s) − Σ_{k<N} E_k(û)s^k| ≤ 3M|s|^N` for `|s| ≤ 1`. -/
lemma n76_jd_rem {M : ℝ} (hM : ∀ w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54) {s : ℂ} (hs : ‖s‖ ≤ 1) (N : ℕ) :
    ‖Econv (w, s) - ∑ n ∈ Finset.range N, s ^ n * n76_jd_Ek n w‖ ≤ 3 * M * ‖s‖ ^ N := by
  have hser := n76_jd_series hw (s := s) (by linarith)
  have h2 := (hasSum_nat_add_iff' N).2 hser
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w hw 0 (mem_closedBall_self (by norm_num)))
  have hg : HasSum (fun n : ℕ ↦ M * ‖s‖ ^ N * (2 / 3 : ℝ) ^ n) (M * ‖s‖ ^ N * 3) := by
    have := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (M * ‖s‖ ^ N)
    convert this using 2; norm_num
  have := h2.norm_le_of_bounded hg fun n ↦ by
    rw [norm_mul, norm_pow]
    have h3 := n76_jd_coef hM hw (n + N)
    have h1 : ‖s‖ ^ (n + N) ≤ ‖s‖ ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hs)
    have h4 : (2 / 3 : ℝ) ^ (n + N) ≤ (2 / 3) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right n N)
    calc ‖s‖ ^ (n + N) * ‖n76_jd_Ek (n + N) w‖ ≤ ‖s‖ ^ N * (M * (2 / 3) ^ n) :=
          mul_le_mul h1 (h3.trans (mul_le_mul_of_nonneg_left h4 hM0)) (norm_nonneg _)
            (by positivity)
      _ = M * ‖s‖ ^ N * (2 / 3) ^ n := by ring
  exact this.trans_eq (by ring)

/-- The `E_k` are holomorphic on `|û − π/3| < 0.54`. -/
lemma n76_jd_Ek_diff (k : ℕ) :
    DifferentiableOn ℂ (n76_jd_Ek k) (ball ((π / 3 : ℝ) : ℂ) 0.54) := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM0, hM⟩ := n76_jd_bound
  set c : ℝ → ℂ := circleMap 0 (3 / 2)
  have hc : ∀ θ, c θ ∈ closedBall (0 : ℂ) (3 / 2) := fun θ ↦ by
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero]; norm_num
  set F : ℂ → ℝ → ℂ := fun w θ ↦ deriv c θ • ((1 / (c θ - 0)) ^ k • (c θ - 0)⁻¹ •
    Econv (w, c θ)) with hF
  have heq : ∀ w, n76_jd_Ek k w = (2 * π * I : ℂ)⁻¹ *
      ∫ θ in Ioc (0 : ℝ) (2 * π), F w θ := by
    intro w
    rw [n76_jd_Ek, cauchyPowerSeries_apply, circleIntegral, intervalIntegral.integral_of_le
      (by positivity), smul_eq_mul]
  have hU : IsOpen (ball ((π / 3 : ℝ) : ℂ) 0.54) := isOpen_ball
  have hcont : ∀ w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54, Continuous (F w) := by
    intro w hw
    have h1 : Continuous fun θ ↦ Econv (w, c θ) :=
      lemmaP239_a.1.continuousOn.comp_continuous (by fun_prop) fun θ ↦ n76_jd_mem hw (hc θ)
    have hd : deriv c = fun θ ↦ circleMap 0 (3 / 2) θ * I := funext (deriv_circleMap 0 _)
    have hcc : Continuous c := continuous_circleMap 0 _
    have hne : ∀ θ, c θ - 0 ≠ 0 := fun θ h0 ↦ by
      have : ‖c θ‖ = |3 / 2| := norm_circleMap_zero _ θ
      rw [sub_zero] at h0; rw [h0, norm_zero] at this; norm_num at this
    have hc1 : Continuous fun θ ↦ c θ - 0 := hcc.sub continuous_const
    simp only [hF, hd, smul_eq_mul]
    exact Continuous.mul (by fun_prop) (Continuous.mul (Continuous.pow
      (Continuous.div continuous_const hc1 hne) k) (Continuous.mul (Continuous.inv₀ hc1 hne) h1))
  have hdiff : DifferentiableOn ℂ (fun w ↦ ∫ θ in Ioc (0 : ℝ) (2 * π), F w θ)
      (ball ((π / 3 : ℝ) : ℂ) 0.54) := by
    refine QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex hU
      (fun w hw ↦ (hcont w (ball_subset_closedBall hw)).aestronglyMeasurable) (fun θ ↦ ?_)
      (fun w hw ↦ ?_)
    · have hd : DifferentiableOn ℂ (fun w ↦ Econv (w, c θ)) (ball ((π / 3 : ℝ) : ℂ) 0.54) :=
        lemmaP239_a.1.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ (w, c θ)).differentiableOn
          fun w hw ↦ n76_jd_mem (ball_subset_closedBall hw) (hc θ)
      simp only [hF, smul_eq_mul]
      exact (differentiableOn_const _).mul ((differentiableOn_const _).mul
        ((differentiableOn_const _).mul hd))
    · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU w hw
      refine ⟨ε, hε, fun _ ↦ 3 / 2 * ((2 / 3) ^ k * (2 / 3 * M)), integrable_const _,
        fun y hy θ ↦ ?_⟩
      have hy' := ball_subset_closedBall (hεU hy)
      have hn : ‖c θ‖ = 3 / 2 := by rw [norm_circleMap_zero]; norm_num
      have hdn : ‖deriv c θ‖ = 3 / 2 := by
        simp only [c, deriv_circleMap, norm_mul, norm_I, mul_one, norm_circleMap_zero]; norm_num
      simp only [hF, smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one, norm_inv, sub_zero,
        hn, hdn]
      have := hM y hy' (c θ) (hc θ)
      have e : (1 : ℝ) / (3 / 2) = 2 / 3 := by norm_num
      rw [e, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
      gcongr
  have := hdiff.const_mul ((2 * π * I : ℂ)⁻¹)
  exact this.congr fun w _ ↦ heq w

/-- The line `π/3 + e^{iθ}ℝ` keeps the distance `(π/3)·sin θ` from `2πℤ`. -/
lemma n76_jd_line {θ : ℝ} (hs : 0 < Real.sin θ) (l : ℝ) :
    n48_fLine (π / 3 * Real.sin θ) θ (π / 3 + l * cexp (θ * I)) := by
  intro x k
  have hpi := Real.pi_pos
  have h := n52_rot_dist hs (π / 3 + l * cexp (θ * I) + x * cexp (θ * I)) k
  have hA : n52_rot_A θ (π / 3 + l * cexp (θ * I) + x * cexp (θ * I)) = π / 3 := by
    have := n52_rot_A_add hs.ne' (π / 3 : ℂ) 0 (l + x)
    simp only [ofReal_zero, add_zero] at this
    rw [show (π / 3 + l * cexp (θ * I) + x * cexp (θ * I) : ℂ) =
      π / 3 + ((l + x : ℝ) : ℂ) * cexp (θ * I) by push_cast; ring, this]
    simp [n52_rot_A]
  rw [hA] at h
  have hk : π / 3 ≤ |π / 3 - 2 * π * k| := by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
  calc π / 3 * Real.sin θ ≤ Real.sin θ * |π / 3 - 2 * π * k| := by nlinarith
    _ ≤ _ := h

/-- `∫₀^{∞e^{iθ}} e^{−s/τ}s^k ds = k!τ^{k+1}` for `Re(e^{iθ}/τ) > 0`. -/
lemma n76_jd_lap {τ : ℂ} {θ : ℝ} (hae : 0 < (cexp (θ * I) / τ).re) (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
      ((r : ℂ) * cexp (θ * I)) ^ k * cexp (θ * I)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
      ((r : ℂ) * cexp (θ * I)) ^ k * cexp (θ * I) = k.factorial * τ ^ (k + 1) := by
  set e := cexp (θ * I)
  set ξ := e / τ
  have hτ : τ ≠ 0 := fun h ↦ by simp [ξ, h] at hae
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hξ : ξ ≠ 0 := div_ne_zero he hτ
  have hfun : (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) * ((r : ℂ) * e) ^ k * e) =
      fun r : ℝ ↦ e ^ (k + 1) * ((r : ℂ) ^ k * cexp (-ξ * r)) := by
    funext r
    rw [show -((r : ℂ) * e) / τ = -ξ * r by simp only [ξ]; ring]
    ring
  rw [hfun]
  refine ⟨(QSeries.Analytic.integrableOn_pow_mul_cexp_neg_Ioi hae k).const_mul _, ?_⟩
  rw [integral_const_mul, QSeries.Analytic.integral_pow_mul_cexp_neg_Ioi hae k]
  simp only [ξ]
  rw [div_pow]
  field_simp

/-- **Lemma P292 (d)** of v228: with `E(û, s) = Σ_{k≥0} E_k(û)s^k`, the `E_k` holomorphic on
`|û − π/3| < 0.54`, for `û = π/3 + λe^{iθ}` with `|λ| ≤ 1/2`, `a = Re(e^{iθ}/τ) ≥ a₀ > 0` and
every `K ≥ 1`: `𝔅_θ(û) = 1 + Σ_{k=1}^{K−1} (k − 1)!·E_{k−1}(û)·τ^k + R_K`,
`|R_K| ≤ C(K, a₀, θ)·a^{−K}`.

Scope: `0 < θ < π` (only `sin θ > 0` is used; the text has `0 < θ ≤ φ`), any `τ` with
`Re(e^{iθ}/τ) ≥ a₀` (`= cos(φ − θ)/|τ|` for `τ = |τ|e^{iφ}`); `𝔅_θ = n48_fB τ θ`,
`E_k = n76_jd_Ek k` (the Cauchy coefficients over `|s| = 3/2`); the sum is written with `k − 1`
renamed `k`. The expansion of `E` holds for `|s| < 3/2` and `|û − π/3| ≤ 0.54`.

[formalises: v228 Lemma P292 (d)] -/
theorem n76_jd_P292d {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π) :
    (∀ k : ℕ, DifferentiableOn ℂ (n76_jd_Ek k) (ball ((π / 3 : ℝ) : ℂ) 0.54)) ∧
    (∀ w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54, ∀ s : ℂ, ‖s‖ < 3 / 2 →
      HasSum (fun k ↦ n76_jd_Ek k w * s ^ k) (Econv (w, s))) ∧
    ∀ K : ℕ, 1 ≤ K → ∀ a₀ : ℝ, 0 < a₀ → ∃ C : ℝ, ∀ τ : ℂ, a₀ ≤ (cexp (θ * I) / τ).re →
      ∀ l : ℝ, |l| ≤ 1 / 2 →
        ‖n48_fB τ θ (π / 3 + l * cexp (θ * I)) - (1 + ∑ k ∈ Finset.range (K - 1),
          (k.factorial : ℂ) * n76_jd_Ek k (π / 3 + l * cexp (θ * I)) * τ ^ (k + 1))‖ ≤
          C * ((cexp (θ * I) / τ).re)⁻¹ ^ K := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  refine ⟨n76_jd_Ek_diff, fun w hw s hs' ↦ ?_, fun K hK a₀ ha₀ ↦ ?_⟩
  · exact (n76_jd_series hw hs').congr_fun fun k ↦ by ring
  obtain ⟨M, hM0, hM⟩ := n76_jd_bound
  set ℓ := π / 3 * Real.sin θ with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  obtain ⟨hc0, hP⟩ := n48_fP268_c hℓ0
  set c := n48_fcl ℓ
  set C1 : ℝ := 3 * M + c + K * M with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨C1 * Real.exp (2 * c / a₀) * (K - 1).factorial * 2 ^ K, fun τ ha l hl ↦ ?_⟩
  set e := cexp (θ * I) with he_def
  set a := (e / τ).re with ha_def
  have ha0 : 0 < a := lt_of_lt_of_le ha₀ ha
  set w : ℂ := π / 3 + l * e with hw_def
  have hw : w ∈ closedBall ((π / 3 : ℝ) : ℂ) 0.54 := by
    rw [mem_closedBall, dist_eq_norm]
    rw [show w - ((π / 3 : ℝ) : ℂ) = l * e by simp only [hw_def]; push_cast; ring, norm_mul,
      he_def, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hE := (hP θ w (n76_jd_line hs l)).2.1
  set P : ℂ → ℂ := fun s ↦ ∑ n ∈ Finset.range (K - 1), s ^ n * n76_jd_Ek n w with hP_def
  -- the bound on the ray
  have hD : ∀ r : ℝ, 0 ≤ r → ‖Econv (w, r * e) - P (r * e)‖ ≤
      C1 * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by
    intro r hr
    have hn : ‖(r : ℂ) * e‖ = r := by
      rw [norm_mul, he_def, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
    have hex : 1 ≤ Real.exp (2 * √(c * r)) := Real.one_le_exp (by positivity)
    rcases le_total r 1 with h1 | h1
    · have := n76_jd_rem hM hw (s := r * e) (by rw [hn]; exact h1) (K - 1)
      rw [hn] at this
      refine this.trans ?_
      have h3M : 3 * M ≤ C1 := by
        rw [hC1]; have : (0 : ℝ) ≤ K * M := by positivity
        linarith
      calc 3 * M * r ^ (K - 1) ≤ C1 * r ^ (K - 1) :=
            mul_le_mul_of_nonneg_right h3M (pow_nonneg hr _)
        _ ≤ C1 * r ^ (K - 1) * Real.exp (2 * √(c * r)) :=
            le_mul_of_one_le_right (mul_nonneg hC10 (pow_nonneg hr _)) hex
    · have hEb := hE r
      rw [abs_of_nonneg hr] at hEb
      have hPb : ‖P (r * e)‖ ≤ K * M * r ^ (K - 1) := by
        simp only [hP_def]
        refine (norm_sum_le _ _).trans ?_
        have hb : ∀ n ∈ Finset.range (K - 1), ‖((r : ℂ) * e) ^ n * n76_jd_Ek n w‖ ≤
            M * r ^ (K - 1) := by
          intro n hn'
          rw [norm_mul, norm_pow, hn]
          have h2 : r ^ n ≤ r ^ (K - 1) :=
            pow_le_pow_right₀ h1 (Finset.mem_range.1 hn').le
          have h3 := n76_jd_coef hM hw n
          have h4 : M * (2 / 3) ^ n ≤ M :=
            mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num))
          calc r ^ n * ‖n76_jd_Ek n w‖ ≤ r ^ (K - 1) * M :=
                mul_le_mul h2 (h3.trans h4) (norm_nonneg _) (by positivity)
            _ = M * r ^ (K - 1) := by ring
        refine (Finset.sum_le_sum hb).trans ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
        have h5 : 0 ≤ M * r ^ (K - 1) := by positivity
        nlinarith
      have hr1 : 1 ≤ r ^ (K - 1) := one_le_pow₀ h1
      calc ‖Econv (w, r * e) - P (r * e)‖ ≤ ‖Econv (w, r * e)‖ + ‖P (r * e)‖ := norm_sub_le _ _
        _ ≤ c * Real.exp (2 * √(c * r)) + K * M * r ^ (K - 1) := add_le_add hEb hPb
        _ ≤ C1 * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by
            have t1 : c * Real.exp (2 * √(c * r)) ≤ c * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by
              have := mul_le_mul_of_nonneg_left hr1 hc0
              nlinarith [Real.exp_pos (2 * √(c * r))]
            have t2 : K * M * r ^ (K - 1) ≤ K * M * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by
              have : 0 ≤ K * M * r ^ (K - 1) := by positivity
              nlinarith
            have t3 : C1 * r ^ (K - 1) * Real.exp (2 * √(c * r)) = c * r ^ (K - 1) *
                Real.exp (2 * √(c * r)) + K * M * r ^ (K - 1) * Real.exp (2 * √(c * r)) +
                3 * M * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by simp only [hC1]; ring
            have t4 : 0 ≤ 3 * M * r ^ (K - 1) * Real.exp (2 * √(c * r)) := by positivity
            linarith
  -- integrability of the `E`-part
  have hnexp : ∀ r : ℝ, ‖cexp (-((r : ℂ) * e) / τ)‖ = Real.exp (-(a * r)) := fun r ↦ by
    rw [show ((r : ℂ) * e) = ((0 : ℝ) : ℂ) + r * e by simp, n76_jr_norm_exp]
    congr 1; simp only [zero_mul, zero_add, ha_def]; ring
  have hmeasE : AEStronglyMeasurable (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) *
      Econv (w, r * e) * e) (volume.restrict (Ioi 0)) := by
    have h1 : Measurable fun r : ℝ ↦ Econv (w, (r : ℂ) * e) :=
      MockTheta.N71.n71_e2_measurable_Econv.comp (by fun_prop)
    exact (((by fun_prop : Continuous fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ)).measurable.mul
      h1).mul_const e).aestronglyMeasurable
  have hintE : IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) * Econv (w, r * e) * e)
      (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (by positivity : 0 < a / 2)).const_mul
      (c * Real.exp (2 * c / a))) hmeasE
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) ↦ ?_))
    rw [norm_mul, norm_mul, hnexp, he_def, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := hE r
    rw [abs_of_pos hr] at h1
    have h2 := n76_sqrt_le hc0 ha0 hr.le
    calc Real.exp (-(a * r)) * ‖Econv (w, r * cexp (θ * I))‖
        ≤ Real.exp (-(a * r)) * (c * Real.exp (2 * √(c * r))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = c * Real.exp (2 * √(c * r) + -(a * r)) := by rw [Real.exp_add]; ring
      _ ≤ c * Real.exp (2 * c / a + -(a / 2) * r) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc0
      _ = c * Real.exp (2 * c / a) * Real.exp (-(a / 2) * r) := by rw [Real.exp_add]; ring
  -- the polynomial part
  have hintP : ∀ n : ℕ, IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) *
      (((r : ℂ) * e) ^ n * n76_jd_Ek n w) * e) (Ioi 0) := fun n ↦ by
    have := ((n76_jd_lap ha0 n).1).mul_const (n76_jd_Ek n w)
    exact IntegrableOn.congr_fun this (fun r _ ↦ by ring) measurableSet_Ioi
  have hPint : ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / τ) * P (r * e) * e =
      ∑ k ∈ Finset.range (K - 1), (k.factorial : ℂ) * n76_jd_Ek k w * τ ^ (k + 1) := by
    simp only [hP_def, Finset.mul_sum, Finset.sum_mul]
    rw [integral_finsetSum _ fun n _ ↦ hintP n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h := (n76_jd_lap ha0 n).2
    rw [show (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) * (((r : ℂ) * e) ^ n * n76_jd_Ek n w) * e) =
      fun r : ℝ ↦ (cexp (-((r : ℂ) * e) / τ) * ((r : ℂ) * e) ^ n * e) * n76_jd_Ek n w by
        funext r; ring, integral_mul_const, h]
    ring
  have hintPt : IntegrableOn (fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) * P (r * e) * e) (Ioi 0) := by
    have : IntegrableOn (fun r : ℝ ↦ ∑ n ∈ Finset.range (K - 1),
        cexp (-((r : ℂ) * e) / τ) * (((r : ℂ) * e) ^ n * n76_jd_Ek n w) * e) (Ioi 0) :=
      integrable_finsetSum _ fun n _ ↦ hintP n
    refine IntegrableOn.congr_fun this (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [hP_def, Finset.mul_sum, Finset.sum_mul]
  have hsplit : n48_fB τ θ w - (1 + ∑ k ∈ Finset.range (K - 1),
      (k.factorial : ℂ) * n76_jd_Ek k w * τ ^ (k + 1)) =
      ∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / τ) * (Econv (w, r * e) - P (r * e)) * e := by
    rw [n48_fB, ← hPint, ← he_def, add_sub_add_left_eq_sub, ← integral_sub hintE hintPt]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    ring
  rw [hsplit]
  -- the final estimate
  have hbi := (integrableOn_pow_exp (K - 1) (by positivity : 0 < a / 2)).const_mul
    (C1 * Real.exp (2 * c / a))
  have hne1 : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0))
    (f := fun r : ℝ ↦ cexp (-((r : ℂ) * e) / τ) * (Econv (w, r * e) - P (r * e)) * e) hbi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) ↦ by
      rw [norm_mul, norm_mul, hnexp, hne1, mul_one]
      have h1 := hD r hr.le
      have h2 := n76_sqrt_le hc0 ha0 hr.le
      calc Real.exp (-(a * r)) * ‖Econv (w, r * e) - P (r * e)‖
          ≤ Real.exp (-(a * r)) * (C1 * r ^ (K - 1) * Real.exp (2 * √(c * r))) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C1 * r ^ (K - 1) * Real.exp (2 * √(c * r) + -(a * r)) := by
            rw [Real.exp_add]; ring
        _ ≤ C1 * r ^ (K - 1) * Real.exp (2 * c / a + -(a / 2) * r) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
              (mul_nonneg hC10 (pow_nonneg hr.le _))
        _ = C1 * Real.exp (2 * c / a) * (r ^ (K - 1) * Real.exp (-(a / 2) * r)) := by
            rw [Real.exp_add]; ring))
  refine hb.trans ?_
  rw [integral_const_mul, integral_pow_exp (K - 1) (by positivity : 0 < a / 2),
    Nat.sub_add_cancel hK]
  have hexp : Real.exp (2 * c / a) ≤ Real.exp (2 * c / a₀) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) ha₀ ha)
  have e1 : ((K - 1).factorial : ℝ) / (a / 2) ^ K = (K - 1).factorial * 2 ^ K * a⁻¹ ^ K := by
    rw [div_pow, inv_pow]; field_simp
  rw [e1]
  have h0 : 0 ≤ ((K - 1).factorial : ℝ) * 2 ^ K * a⁻¹ ^ K := by positivity
  calc C1 * Real.exp (2 * c / a) * (((K - 1).factorial : ℝ) * 2 ^ K * a⁻¹ ^ K)
      ≤ C1 * Real.exp (2 * c / a₀) * (((K - 1).factorial : ℝ) * 2 ^ K * a⁻¹ ^ K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC10) h0
    _ = _ := by ring

/-- **Lemma P292** of v228 (the dual factor with a ray in another direction): parts (a), (b),
(c) and (d).

Scope: as in `n76_jr_P292a` (rotation of the Laplace integral of `ρ̂` to the ray of direction
`θ`), `n76_jb_P292b` (`𝔅_θ` on `S^θ`, the product formula and the formula for `𝔐`),
`MockTheta.N76.n76_P292c` (the bounds on a line avoiding `2πℤ`) and `n76_jd_P292d` (the
expansion of `𝔅_θ` near `û = π/3`).

[formalises: v228 Lemma P292] -/
theorem n76_jd_P292_whole :
    type_of% @n76_jr_P292a ∧ type_of% @n76_jb_P292b ∧ type_of% @n76_P292c ∧
      type_of% @n76_jd_P292d :=
  ⟨@n76_jr_P292a, @n76_jb_P292b, @n76_P292c, @n76_jd_P292d⟩

end MockTheta.N76
