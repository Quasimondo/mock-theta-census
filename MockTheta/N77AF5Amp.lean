module

public import MockTheta.N76JP292d
import Mathlib.Tactic

/-!
# v290 Lemma P413, Step 3: the Gevrey-1 truncation of `𝔅_θ` with explicit constants

For a centre `x₀` with `(û, s) ∈ Ω` whenever `|û − x₀| ≤ 0.54`, `|s| ≤ 3/2` (`n77_af5_mem`:
every real `x₀` with `|x₀ − 2πk| ≥ π/3` for all `k ∈ ℤ`, e.g. `π/3` and `5π/3`):

* one bound `M` for `E` (`n77_af5_bound`), `|E_k(û)| ≤ M(2/3)^k` (`n77_af5_coef`), the `E_k`
  (`n76_jd_Ek`) are holomorphic on `|û − x₀| < 0.54` (`n77_af5_Ek_diff`);
* for `û` in the disc on a line `û + e^{iθ}ℝ` at the distance `ℓ` from `2πℤ`, every `K ≥ 1` and
  `a = Re(e^{iθ}/τ) > 0`: `|𝔅_θ(û) − 1 − Σ_{k<K−1} k!E_k(û)τ^{k+1}| ≤
  (3M + c_ℓ + KM)e^{2c_ℓ/a}(K − 1)!2^Ka^{−K}` (`n77_af5_Bexp`), the proof of `v228` Lemma
  P292 (d) with the constant kept explicit.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N76

/-- The disc `|û − x₀| ≤ 0.54` times `|s| ≤ 3/2` lies in `Ω` when `x₀` is real and at the
distance `≥ π/3` from `2πℤ`. -/
lemma n77_af5_mem {x₀ : ℝ} (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|) {w s : ℂ}
    (hw : w ∈ closedBall (x₀ : ℂ) 0.54) (hs : s ∈ closedBall (0 : ℂ) (3 / 2)) :
    (w, s) ∈ Omega := by
  rw [mem_closedBall, dist_eq_norm] at hw
  rw [mem_closedBall, dist_zero_right] at hs
  have hp := Real.pi_gt_d2
  change ‖s‖ < π * infDist w S2pi
  have hne : S2pi.Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hd : π / 3 - 0.54 ≤ infDist w S2pi := by
    refine (le_infDist hne).2 fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := hy
    rw [dist_eq_norm]
    have h1 := norm_sub_norm_le ((x₀ : ℂ) - 2 * π * k) (w - 2 * π * k)
    have h2 : ‖(x₀ : ℂ) - 2 * π * k‖ = |x₀ - 2 * π * k| := by
      rw [show (x₀ : ℂ) - 2 * π * k = ((x₀ - 2 * π * k : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have h3 : (x₀ : ℂ) - 2 * π * k - (w - 2 * π * k) = -(w - x₀) := by ring
    rw [h3, norm_neg, h2] at h1
    linarith [hx k]
  nlinarith

lemma n77_af5_dist_pi3 (k : ℤ) : π / 3 ≤ |π / 3 - 2 * π * k| := by
  have hpi := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonpos (by nlinarith)]; nlinarith

lemma n77_af5_dist_5pi3 (k : ℤ) : π / 3 ≤ |5 * π / 3 - 2 * π * k| := by
  have hpi := Real.pi_pos
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonpos (by nlinarith)]; nlinarith

section centre

variable {x₀ : ℝ} (hx : ∀ k : ℤ, π / 3 ≤ |x₀ - 2 * π * k|)
include hx

/-- One bound for `E` on `|û − x₀| ≤ 0.54`, `|s| ≤ 3/2`. -/
lemma n77_af5_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closedBall (x₀ : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    ).exists_bound_of_continuousOn
    (lemmaP239_a.1.continuousOn.mono fun p hp ↦ n77_af5_mem hx hp.1 hp.2)
  exact ⟨max M 0, le_max_right _ _, fun w hw s hs ↦ (hM (w, s) ⟨hw, hs⟩).trans
    (le_max_left _ _)⟩

lemma n77_af5_diffS {w : ℂ} (hw : w ∈ closedBall (x₀ : ℂ) 0.54) :
    DifferentiableOn ℂ (fun s ↦ Econv (w, s)) (closedBall 0 (3 / 2)) :=
  lemmaP239_a.1.comp (by fun_prop : Differentiable ℂ fun s : ℂ ↦ (w, s)).differentiableOn
    fun _ hs ↦ n77_af5_mem hx hw hs

lemma n77_af5_series {w : ℂ} (hw : w ∈ closedBall (x₀ : ℂ) 0.54) {s : ℂ}
    (hs : ‖s‖ < 3 / 2) : HasSum (fun n ↦ s ^ n * n76_jd_Ek n w) (Econv (w, s)) := by
  have h0 := (n77_af5_diffS hx hw).hasFPowerSeriesOnBall (R := (3 / 2 : ℝ≥0)) (by norm_num)
  rw [n76_jd_R] at h0
  have h := h0.hasSum (y := s) (by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    simpa using hs)
  simp only [zero_add, n76_jd_apply] at h
  exact h

lemma n77_af5_coef {M : ℝ} (hM : ∀ w ∈ closedBall (x₀ : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall (x₀ : ℂ) 0.54) (n : ℕ) :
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

lemma n77_af5_rem {M : ℝ} (hM : ∀ w ∈ closedBall (x₀ : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) {w : ℂ}
    (hw : w ∈ closedBall (x₀ : ℂ) 0.54) {s : ℂ} (hs : ‖s‖ ≤ 1) (N : ℕ) :
    ‖Econv (w, s) - ∑ n ∈ Finset.range N, s ^ n * n76_jd_Ek n w‖ ≤ 3 * M * ‖s‖ ^ N := by
  have hser := n77_af5_series hx hw (s := s) (by linarith)
  have h2 := (hasSum_nat_add_iff' N).2 hser
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w hw 0 (mem_closedBall_self (by norm_num)))
  have hg : HasSum (fun n : ℕ ↦ M * ‖s‖ ^ N * (2 / 3 : ℝ) ^ n) (M * ‖s‖ ^ N * 3) := by
    have := (hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (M * ‖s‖ ^ N)
    convert this using 2; norm_num
  have := h2.norm_le_of_bounded hg fun n ↦ by
    rw [norm_mul, norm_pow]
    have h3 := n77_af5_coef hx hM hw (n + N)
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

/-- The `E_k` are holomorphic on `|û − x₀| < 0.54`. -/
lemma n77_af5_Ek_diff (k : ℕ) :
    DifferentiableOn ℂ (n76_jd_Ek k) (ball (x₀ : ℂ) 0.54) := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM0, hM⟩ := n77_af5_bound hx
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
  have hU : IsOpen (ball (x₀ : ℂ) 0.54) := isOpen_ball
  have hcont : ∀ w ∈ closedBall (x₀ : ℂ) 0.54, Continuous (F w) := by
    intro w hw
    have h1 : Continuous fun θ ↦ Econv (w, c θ) :=
      lemmaP239_a.1.continuousOn.comp_continuous (by fun_prop) fun θ ↦ n77_af5_mem hx hw (hc θ)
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
      (ball (x₀ : ℂ) 0.54) := by
    refine QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex hU
      (fun w hw ↦ (hcont w (ball_subset_closedBall hw)).aestronglyMeasurable) (fun θ ↦ ?_)
      (fun w hw ↦ ?_)
    · have hd : DifferentiableOn ℂ (fun w ↦ Econv (w, c θ)) (ball (x₀ : ℂ) 0.54) :=
        lemmaP239_a.1.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ (w, c θ)).differentiableOn
          fun w hw ↦ n77_af5_mem hx (ball_subset_closedBall hw) (hc θ)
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

/-- **The truncation of `𝔅_θ` with an explicit constant** (the proof of `v228` Lemma P292 (d)). -/
theorem n77_af5_Bexp {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w ∈ closedBall (x₀ : ℂ) 0.54,
    ∀ s ∈ closedBall (0 : ℂ) (3 / 2), ‖Econv (w, s)‖ ≤ M) {ℓ θ : ℝ} (hℓ0 : 0 < ℓ) {w : ℂ}
    (hw : w ∈ closedBall (x₀ : ℂ) 0.54) (hL : n48_fLine ℓ θ w) {K : ℕ} (hK : 1 ≤ K) {τ : ℂ}
    (ha0 : 0 < (cexp (θ * I) / τ).re) :
    ‖n48_fB τ θ w - (1 + ∑ k ∈ Finset.range (K - 1),
        (k.factorial : ℂ) * n76_jd_Ek k w * τ ^ (k + 1))‖ ≤
      (3 * M + n48_fcl ℓ + K * M) * Real.exp (2 * n48_fcl ℓ / (cexp (θ * I) / τ).re) *
        (K - 1).factorial * 2 ^ K * ((cexp (θ * I) / τ).re)⁻¹ ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hP⟩ := n48_fP268_c hℓ0
  set c := n48_fcl ℓ
  set C1 : ℝ := 3 * M + c + K * M with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set e := cexp (θ * I) with he_def
  set a := (e / τ).re with ha_def
  have hE := (hP θ w hL).2.1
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
    · have := n77_af5_rem hx hM hw (s := r * e) (by rw [hn]; exact h1) (K - 1)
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
          have h3 := n77_af5_coef hx hM hw n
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
  have e1 : ((K - 1).factorial : ℝ) / (a / 2) ^ K = (K - 1).factorial * 2 ^ K * a⁻¹ ^ K := by
    rw [div_pow, inv_pow]; field_simp
  rw [e1]
  exact le_of_eq (by ring)

end centre

end MockTheta.N77
