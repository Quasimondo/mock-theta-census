module

public import QSeries.Analytic.GaussHalfMoment
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# Gevrey-1 expansion of a radial Gaussian primitive between two decay directions

Let `b` be holomorphic on `|s| ≤ R` with `|b| ≤ M`, Taylor coefficients `b_m` (`grpCoeff`, the
Cauchy coefficients over `|s| = R`), and `Φ(v) = ∫₀¹ b(tv)e^{−c(tv)²}v dt` (the primitive of
`b(s)e^{−cs²}` vanishing at `0`). For two points `s₊`, `s₋` with `|s±| ≤ R/2`,
`Re(cs±²) ≥ X > 0`, lying in opposite decay sectors (`q(s₋) = −q(s₊)`,
`q(v) = v(π/(cv²))^{1/2}`), and every `N`:
`|Φ(s₊) − Φ(s₋) − q(s₊)Σ_{n<N} b_{2n}(2n − 1)!!/(2c)^n| ≤ 4MR·N!/(X^N√X)` (`grp_main`).

Proof: `b = Σ_{m<2N} b_mσ^m + R_{2N}(σ)` with `|R_{2N}(σ)| ≤ 2M(|σ|/R)^{2N}` (`grp_rem`);
`∫₀¹ = ∫₀^∞ − ∫₁^∞`; the full moments are `v^{2n+1}∫₀^∞t^{2n}e^{−cv²t²} = q(v)(2n − 1)!!/(2c)^n/2`
and `v^{2n+2}∫₀^∞t^{2n+1}e^{−cv²t²} = n!/(2c^{n+1})` (`ghm_even`, `ghm_odd`), the tails and the
remainder are bounded by `∫₀^∞t^{2N}e^{−Xt²} ≤ N!/(X^N√X)` (`ghm_real_le`, `ghm_tail_le`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real NNReal Nat Interval

noncomputable section

namespace QSeries.Analytic

/-- Taylor coefficients at `0` of `b`, by the Cauchy integral over `|s| = R`. -/
def grpCoeff (b : ℂ → ℂ) (R : ℝ) (m : ℕ) : ℂ := cauchyPowerSeries b 0 R m (fun _ ↦ 1)

lemma grp_apply (b : ℂ → ℂ) (R : ℝ) (s : ℂ) (n : ℕ) :
    cauchyPowerSeries b 0 R n (fun _ ↦ s) = s ^ n * grpCoeff b R n := by
  have h := (cauchyPowerSeries b 0 R n).map_smul_univ (fun _ ↦ s) (fun _ ↦ (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, grpCoeff]

lemma grp_series {b : ℂ → ℂ} {R : ℝ≥0} (hb : DifferentiableOn ℂ b (closedBall 0 R))
    (hR : 0 < R) {s : ℂ} (hs : ‖s‖ < R) :
    HasSum (fun n ↦ s ^ n * grpCoeff b R n) (b s) := by
  have h := (hb.hasFPowerSeriesOnBall hR).hasSum (y := s) (by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]; exact hs)
  simp only [zero_add, grp_apply] at h
  exact h

lemma grp_coeff_le {b : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hM : ∀ s ∈ closedBall (0 : ℂ) R, ‖b s‖ ≤ M) (n : ℕ) :
    ‖grpCoeff b R n‖ ≤ M * R⁻¹ ^ n := by
  have hpi := Real.pi_pos
  have h1 : ‖grpCoeff b R n‖ ≤ ‖cauchyPowerSeries b 0 R n‖ := by
    have := (cauchyPowerSeries b 0 R n).le_opNorm (fun _ ↦ 1)
    simpa only [grpCoeff, norm_one, Finset.prod_const_one, mul_one] using this
  refine h1.trans ((norm_cauchyPowerSeries_le _ _ _ n).trans ?_)
  have hint : ∫ θ : ℝ in 0..2 * π, ‖b (circleMap 0 R θ)‖ ≤ M * (2 * π) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun θ ↦ ‖b (circleMap 0 R θ)‖) (C := M) (fun θ _ ↦ by
        rw [norm_norm]
        refine hM _ ?_
        rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hR])
    rw [sub_zero, abs_of_pos (by positivity)] at h
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)
  rw [abs_of_pos hR]
  gcongr
  calc (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖b (circleMap 0 R θ)‖
      ≤ (2 * π)⁻¹ * (M * (2 * π)) := by gcongr
    _ = M := by field_simp

/-- The Taylor remainder on `|σ| ≤ R/2`: `|b(σ) − Σ_{n<K} b_nσ^n| ≤ 2M(|σ|/R)^K`. -/
lemma grp_rem {b : ℂ → ℂ} {R : ℝ≥0} {M : ℝ} (hb : DifferentiableOn ℂ b (closedBall 0 R))
    (hR : 0 < R) (hM : ∀ s ∈ closedBall (0 : ℂ) R, ‖b s‖ ≤ M) {σ : ℂ} (hσ : ‖σ‖ ≤ R / 2)
    (K : ℕ) :
    ‖b σ - ∑ n ∈ Finset.range K, σ ^ n * grpCoeff b R n‖ ≤ 2 * M * (‖σ‖ / R) ^ K := by
  have hR' : (0 : ℝ) < R := hR
  have hser := grp_series hb hR (s := σ) (by linarith)
  have h2 := (hasSum_nat_add_iff' K).2 hser
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR'.le))
  set x := ‖σ‖ / R with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ hR']; linarith
  have hg : HasSum (fun n : ℕ ↦ M * x ^ K * x ^ n) (M * x ^ K * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * x ^ K)
  have := h2.norm_le_of_bounded hg fun n ↦ by
    rw [norm_mul, norm_pow]
    have h3 := grp_coeff_le hR' hM (n + K)
    calc ‖σ‖ ^ (n + K) * ‖grpCoeff b R (n + K)‖ ≤ ‖σ‖ ^ (n + K) * (M * (↑R)⁻¹ ^ (n + K)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = M * x ^ K * x ^ n := by rw [hx, div_pow, div_pow, inv_pow, pow_add, pow_add]; field_simp
  refine this.trans ?_
  have : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  calc M * x ^ K * (1 - x)⁻¹ ≤ M * x ^ K * 2 := by gcongr
    _ = 2 * M * x ^ K := by ring

/-! ### Moments along `[0, 1]` -/

lemma grp_ne_of_re {c v : ℂ} {X : ℝ} (hX : 0 < X) (hv : X ≤ (c * v ^ 2).re) : v ≠ 0 := by
  rintro rfl; simp at hv; linarith

/-- `∫₀¹ t^me^{−at²} = ∫₀^∞ − ∫₁^∞`. -/
lemma grp_split {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * cexp (-a * t ^ 2) =
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2)) -
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (ghm_integrableOn ha m _)
      (ghm_integrableOn ha m _)]
  ring

/-- The bound of the tail `∫₁^∞`. -/
lemma grp_tail_le {a : ℂ} {X : ℝ} (hX : 0 < X) (ha : X ≤ a.re) {m N : ℕ} (hm : m ≤ 2 * N) :
    ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2)‖ ≤ N ! / (X ^ N * √X) := by
  refine le_trans ?_ (ghm_tail_le hX hm)
  refine norm_integral_le_of_norm_le (ghm_real_integrableOn hX m _) (ae_of_all _ fun t ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  gcongr
  have e : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, re_mul_ofReal, neg_re]
  nlinarith [sq_nonneg t]

/-- The even full moments: `v^{2n+1}∫₀^∞t^{2n}e^{−cv²t²} = q(v)(2n − 1)!!/(2c)^n/2`. -/
lemma grp_even {c v : ℂ} (hv0 : v ≠ 0) (ha : 0 < (c * v ^ 2).re) (n : ℕ) :
    v ^ (2 * n + 1) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n) * cexp (-(c * v ^ 2) * t ^ 2) =
      v * (π / (c * v ^ 2)) ^ (1 / 2 : ℂ) * ((2 * n - 1).doubleFactorial / (2 * c) ^ n) / 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at ha
  rw [ghm_even ha n]
  field_simp
  ring

/-- The odd full moments: `v^{2n+2}∫₀^∞t^{2n+1}e^{−cv²t²} = n!/(2c^{n+1})`. -/
lemma grp_odd {c v : ℂ} (hv0 : v ≠ 0) (ha : 0 < (c * v ^ 2).re) (n : ℕ) :
    v ^ (2 * n + 1 + 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n + 1) * cexp (-(c * v ^ 2) * t ^ 2) =
      n ! / (2 * c ^ (n + 1)) := by
  have hc : c ≠ 0 := by rintro rfl; simp at ha
  rw [ghm_odd ha n]
  field_simp
  ring

/-- The radial primitive `Φ(v) = ∫₀¹ b(tv)e^{−c(tv)²}v dt`. -/
def grpPrim (b : ℂ → ℂ) (c v : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, b (t * v) * cexp (-(c * (t * v) ^ 2)) * v

lemma grp_cont_line {b : ℂ → ℂ} {R : ℝ} (hb : ContinuousOn b (closedBall 0 R)) {v : ℂ}
    (hv : ‖v‖ ≤ R) : ContinuousOn (fun t : ℝ ↦ b (t * v)) (uIcc 0 1) := by
  refine hb.comp (by fun_prop) fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  nlinarith [norm_nonneg v, ht.2]

/-- One endpoint: `Φ(v) = Σ_{m<2N} b_m(X_m(v) − T_m(v)) + Rem(v)` with the bound of the tails and
the remainder. -/
lemma grp_one {b : ℂ → ℂ} {R : ℝ≥0} {M : ℝ} (hb : DifferentiableOn ℂ b (closedBall 0 R))
    (hR : 0 < R) (hM : ∀ s ∈ closedBall (0 : ℂ) R, ‖b s‖ ≤ M) {c v : ℂ} {X : ℝ} (hX : 0 < X)
    (hv : ‖v‖ ≤ R / 2) (hXv : X ≤ (c * v ^ 2).re) (N : ℕ) :
    ‖grpPrim b c v - ∑ m ∈ Finset.range (2 * N), grpCoeff b R m * (v ^ (m + 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(c * v ^ 2) * t ^ 2))‖ ≤
      2 * M * R * (N ! / (X ^ N * √X)) := by
  have hR' : (0 : ℝ) < R := hR
  set a := c * v ^ 2 with ha_def
  have ha : 0 < a.re := lt_of_lt_of_le hX hXv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hR'.le))
  set B := N ! / (X ^ N * √X) with hB
  have hB0 : 0 ≤ B := by positivity
  set P : ℕ → ℂ := fun m ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * cexp (-a * t ^ 2)
  set Rm : ℂ → ℂ := fun σ ↦ b σ - ∑ n ∈ Finset.range (2 * N), σ ^ n * grpCoeff b R n
  have hvR : ‖v‖ ≤ R := by linarith [hR'.le]
  have hcb := grp_cont_line hb.continuousOn hvR
  have hce : Continuous fun t : ℝ ↦ cexp (-(c * (t * v) ^ 2)) := by fun_prop
  -- decomposition
  have hdec : grpPrim b c v = ∑ m ∈ Finset.range (2 * N), grpCoeff b R m * (v ^ (m + 1) * P m) +
      ∫ t in (0 : ℝ)..1, Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v := by
    have e1 : ∀ t : ℝ, b (t * v) * cexp (-(c * (t * v) ^ 2)) * v =
        (∑ m ∈ Finset.range (2 * N), grpCoeff b R m * v ^ (m + 1) *
          ((t : ℂ) ^ m * cexp (-a * t ^ 2))) +
        Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v := by
      intro t
      have hs : ∑ m ∈ Finset.range (2 * N), grpCoeff b R m * v ^ (m + 1) *
          ((t : ℂ) ^ m * cexp (-a * t ^ 2)) =
          (∑ n ∈ Finset.range (2 * N), ((t : ℂ) * v) ^ n * grpCoeff b R n) *
            cexp (-(c * (t * v) ^ 2)) * v := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ha_def, show -(c * v ^ 2) * (t : ℂ) ^ 2 = -(c * (t * v) ^ 2) by ring]
        ring
      simp only [Rm]
      rw [hs]
      ring
    simp only [grpPrim]
    rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (∑ m ∈ Finset.range (2 * N),
      grpCoeff b R m * v ^ (m + 1) * ((t : ℂ) ^ m * cexp (-a * t ^ 2))) +
        Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v) fun t _ ↦ e1 t]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ ∑ m ∈ Finset.range (2 * N),
        grpCoeff b R m * v ^ (m + 1) * ((t : ℂ) ^ m * cexp (-a * t ^ 2))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ ∑ m ∈ Finset.range (2 * N),
        grpCoeff b R m * v ^ (m + 1) * ((t : ℂ) ^ m * cexp (-a * t ^ 2))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v)
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((hcb.sub (by fun_prop)).mul hce.continuousOn).mul continuousOn_const
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro m _
      exact (by fun_prop : Continuous fun t : ℝ ↦
        grpCoeff b R m * v ^ (m + 1) * ((t : ℂ) ^ m * cexp (-a * t ^ 2))).intervalIntegrable _ _
  -- the remainder bound
  have hrem : ‖∫ t in (0 : ℝ)..1, Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v‖ ≤ M * R * B := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v‖ ≤
        M * R * (|t| ^ (2 * N) * Real.exp (-X * t ^ 2)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have htv : ‖(t : ℂ) * v‖ = t * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      have hσ : ‖(t : ℂ) * v‖ ≤ R / 2 := by rw [htv]; nlinarith [norm_nonneg v, ht.2]
      have h1 := grp_rem hb hR hM hσ (2 * N)
      have h2 : (‖(t : ℂ) * v‖ / R) ^ (2 * N) ≤ |t| ^ (2 * N) := by
        rw [abs_of_nonneg ht0]
        gcongr
        rw [htv, div_le_iff₀ hR']
        nlinarith [norm_nonneg v]
      have h3 : ‖cexp (-(c * ((t : ℂ) * v) ^ 2))‖ ≤ Real.exp (-X * t ^ 2) := by
        rw [Complex.norm_exp]
        gcongr
        rw [show -(c * ((t : ℂ) * v) ^ 2) = ((t ^ 2 : ℝ) : ℂ) * -a by push_cast; ring,
          re_ofReal_mul, neg_re]
        nlinarith [sq_nonneg t]
      rw [norm_mul, norm_mul]
      calc ‖Rm (↑t * v)‖ * ‖cexp (-(c * (↑t * v) ^ 2))‖ * ‖v‖
          ≤ (2 * M * |t| ^ (2 * N)) * Real.exp (-X * t ^ 2) * (R / 2) := by
            gcongr
            · exact h1.trans (by gcongr)
        _ = M * R * (|t| ^ (2 * N) * Real.exp (-X * t ^ 2)) := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ hpt) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (IntegrableOn.mono_set (t := Ioi 0)
          ((ghm_real_integrableOn hX (2 * N) (Ioi 0)).const_mul (M * R)) Ioc_subset_Ioi_self))
    refine hint.trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
    gcongr
    refine le_trans ?_ (ghm_real_le hX N)
    exact setIntegral_mono_set (ghm_real_integrableOn hX _ _)
      (ae_of_all _ fun t ↦ by positivity)
      (ae_of_all _ fun t ht ↦ (Ioc_subset_Ioi_self ht : t ∈ Ioi (0 : ℝ)))
  -- the tails
  have htail : ‖∑ m ∈ Finset.range (2 * N), grpCoeff b R m * (v ^ (m + 1) *
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2))‖ ≤ M * R * B := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ m ∈ Finset.range (2 * N), ‖grpCoeff b R m * (v ^ (m + 1) *
        ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2))‖ ≤ M * R / 2 * (1 / 2) ^ m * B := by
      intro m hm
      have hm2 : m ≤ 2 * N := (Finset.mem_range.1 hm).le
      rw [norm_mul, norm_mul, norm_pow]
      have h1 := grp_coeff_le hR' hM m
      have h2 := grp_tail_le hX hXv hm2
      have h3 : ‖v‖ ^ (m + 1) ≤ (R / 2) ^ (m + 1) := by gcongr
      calc ‖grpCoeff b R m‖ * (‖v‖ ^ (m + 1) * ‖∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m *
            cexp (-a * t ^ 2)‖) ≤ (M * (↑R)⁻¹ ^ m) * ((R / 2) ^ (m + 1) * B) := by gcongr
        _ = M * R / 2 * (1 / 2) ^ m * B := by
            rw [pow_succ, div_pow, inv_pow, one_div_pow]; field_simp
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hg : ∑ m ∈ Finset.range (2 * N), (1 / 2 : ℝ) ^ m ≤ 2 := by
      have := sum_geometric_two_le (2 * N)
      simpa using this
    calc (M * R / 2 * ∑ m ∈ Finset.range (2 * N), (1 / 2 : ℝ) ^ m) * B
        ≤ (M * R / 2 * 2) * B := by gcongr
      _ = M * R * B := by ring
  -- assemble
  have hP : ∀ m, v ^ (m + 1) * P m = v ^ (m + 1) *
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2)) -
        v ^ (m + 1) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2) := fun m ↦ by
    simp only [P]; rw [grp_split ha m]; ring
  rw [hdec]
  simp only [hP, mul_sub, Finset.sum_sub_distrib]
  set S0 := ∑ m ∈ Finset.range (2 * N), grpCoeff b R m *
    (v ^ (m + 1) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2))
  set S1 := ∑ m ∈ Finset.range (2 * N), grpCoeff b R m *
    (v ^ (m + 1) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ m * cexp (-a * t ^ 2))
  set Rr := ∫ t in (0 : ℝ)..1, Rm (t * v) * cexp (-(c * (t * v) ^ 2)) * v
  rw [show S0 - S1 + Rr - S0 = -S1 + Rr by ring]
  calc ‖-S1 + Rr‖ ≤ ‖S1‖ + ‖Rr‖ := by rw [← norm_neg S1]; exact norm_add_le _ _
    _ ≤ M * R * B + M * R * B := add_le_add htail hrem
    _ = 2 * M * R * B := by ring

/-- The sum of the full moments splits into even and odd parts. -/
lemma grp_sum_split (f : ℕ → ℂ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m =
      ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- **Gevrey-1 expansion of the radial primitive between two opposite decay directions.** -/
theorem grp_main {b : ℂ → ℂ} {R : ℝ≥0} {M : ℝ} (hb : DifferentiableOn ℂ b (closedBall 0 R))
    (hR : 0 < R) (hM : ∀ s ∈ closedBall (0 : ℂ) R, ‖b s‖ ≤ M) {c sp sm : ℂ} {X : ℝ}
    (hX : 0 < X) (hsp : ‖sp‖ ≤ R / 2) (hsm : ‖sm‖ ≤ R / 2) (hXp : X ≤ (c * sp ^ 2).re)
    (hXm : X ≤ (c * sm ^ 2).re)
    (hq : sm * (π / (c * sm ^ 2)) ^ (1 / 2 : ℂ) = -(sp * (π / (c * sp ^ 2)) ^ (1 / 2 : ℂ)))
    (N : ℕ) :
    ‖grpPrim b c sp - grpPrim b c sm - sp * (π / (c * sp ^ 2)) ^ (1 / 2 : ℂ) *
        ∑ n ∈ Finset.range N, grpCoeff b R (2 * n) * ((2 * n - 1).doubleFactorial / (2 * c) ^ n)‖ ≤
      4 * M * R * (N ! / (X ^ N * √X)) := by
  have hp := grp_one hb hR hM hX hsp hXp N
  have hm := grp_one hb hR hM hX hsm hXm N
  have hap : 0 < (c * sp ^ 2).re := lt_of_lt_of_le hX hXp
  have ham : 0 < (c * sm ^ 2).re := lt_of_lt_of_le hX hXm
  have hp0 := grp_ne_of_re hX hXp
  have hm0 := grp_ne_of_re hX hXm
  set qp := sp * (π / (c * sp ^ 2)) ^ (1 / 2 : ℂ)
  set Sp := ∑ m ∈ Finset.range (2 * N), grpCoeff b R m * (sp ^ (m + 1) *
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(c * sp ^ 2) * t ^ 2))
  set Sm := ∑ m ∈ Finset.range (2 * N), grpCoeff b R m * (sm ^ (m + 1) *
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ m * cexp (-(c * sm ^ 2) * t ^ 2))
  have hS : Sp - Sm = qp * ∑ n ∈ Finset.range N,
      grpCoeff b R (2 * n) * ((2 * n - 1).doubleFactorial / (2 * c) ^ n) := by
    simp only [Sp, Sm, grp_sum_split, grp_even hp0 hap, grp_even hm0 ham, grp_odd hp0 hap,
      grp_odd hm0 ham, hq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [qp]
    ring
  rw [← hS]
  calc ‖grpPrim b c sp - grpPrim b c sm - (Sp - Sm)‖
      = ‖(grpPrim b c sp - Sp) - (grpPrim b c sm - Sm)‖ := by ring_nf
    _ ≤ ‖grpPrim b c sp - Sp‖ + ‖grpPrim b c sm - Sm‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end QSeries.Analytic
