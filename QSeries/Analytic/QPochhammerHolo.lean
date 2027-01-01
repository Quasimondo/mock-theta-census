module

public import QSeries.Analytic.QPochhammerInf
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# `(a; q)_∞` is an entire function of `a`, and its zeros

For `q ∈ ℂ` with `‖q‖ < 1`, the finite symbols `(a; q)_n` converge to `(a; q)_∞` uniformly on
bounded sets of `a` (`tendstoUniformlyOn_qPochhammer`), so `a ↦ (a; q)_∞` is entire
(`differentiable_qPochhammerInf`); it vanishes exactly when some factor does
(`qPochhammerInf_eq_zero_iff`, for any complete normed field). Also the bound
`‖(a; q)_n‖ ≤ exp(‖a‖/(1 − ‖q‖))` (`norm_qPochhammer_le`).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Metric

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
/-- `‖(a; q)_n‖ ≤ exp(‖a‖/(1 − ‖q‖))`. -/
theorem norm_qPochhammer_le (a : 𝕜) (hq : ‖q‖ < 1) (N : ℕ) :
    ‖qPochhammer a q N‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  rw [qPochhammer]
  calc ‖∏ k ∈ range N, (1 - a * q ^ k)‖ ≤ ∏ k ∈ range N, ‖1 - a * q ^ k‖ :=
        Finset.norm_prod_le _ _
    _ ≤ ∏ k ∈ range N, Real.exp (‖a‖ * ‖q‖ ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖1 - a * q ^ k‖ ≤ ‖(1 : 𝕜)‖ + ‖a * q ^ k‖ := norm_sub_le _ _
          _ = ‖a‖ * ‖q‖ ^ k + 1 := by rw [norm_one, norm_mul, norm_pow, add_comm]
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ range N, ‖a‖ * ‖q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        gcongr
        refine ((hg.mul_left ‖a‖).sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]

/-- `(a; q)_n → (a; q)_∞` uniformly on `‖a‖ ≤ R`. -/
theorem tendstoUniformlyOn_qPochhammer (hq : ‖q‖ < 1) (R : ℝ) :
    TendstoUniformlyOn (fun n a ↦ qPochhammer a q n) (fun a ↦ qPochhammerInf a q) atTop
      (closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set B := Real.exp (|R| / (1 - ‖q‖)) with hB
  have hB0 : 0 < B := Real.exp_pos _
  obtain ⟨δ, hδ, hδε⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_qPochhammerInf_nhds_zero hq)
    (ε / B) (div_pos hε hB0)
  have hlim : Tendsto (fun n : ℕ ↦ |R| * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul |R|
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn a ha
  rw [mem_closedBall, dist_zero_right] at ha
  have haR : ‖a‖ ≤ |R| := ha.trans (le_abs_self R)
  rw [qPochhammerInf_eq_qPochhammer_mul a hq n, dist_eq_norm,
    show qPochhammer a q n * qPochhammerInf (a * q ^ n) q - qPochhammer a q n =
      qPochhammer a q n * (qPochhammerInf (a * q ^ n) q - 1) by ring, norm_mul]
  have h1 : ‖qPochhammer a q n‖ ≤ B := (norm_qPochhammer_le a hq n).trans (by
    rw [hB]; gcongr)
  have h2 : ‖qPochhammerInf (a * q ^ n) q - 1‖ < ε / B := by
    have := hδε (x := a * q ^ n) (by
      rw [dist_zero_right, norm_mul, norm_pow]
      calc ‖a‖ * ‖q‖ ^ n ≤ |R| * ‖q‖ ^ n := by gcongr
        _ < δ := hn)
    rwa [dist_eq_norm] at this
  calc _ ≤ B * ‖qPochhammerInf (a * q ^ n) q - 1‖ := by gcongr
    _ < B * (ε / B) := by gcongr
    _ = ε := by field_simp

/-- `(a; q)_∞ ≠ 0` when no factor `1 − aqⁱ` vanishes. -/
theorem qPochhammerInf_ne_zero (a : 𝕜) (hq : ‖q‖ < 1) (ha : ∀ i : ℕ, a * q ^ i ≠ 1) :
    qPochhammerInf a q ≠ 0 := by
  obtain ⟨n, hn⟩ := ((tendsto_qPochhammerInf_mul_pow a hq).eventually
    (isOpen_ne.mem_nhds one_ne_zero)).exists
  rw [qPochhammerInf_eq_qPochhammer_mul a hq n]
  refine mul_ne_zero ?_ hn
  rw [qPochhammer, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ sub_ne_zero.mpr (ha i).symm

/-- `(a; q)_∞ = 0` iff `aqⁱ = 1` for some `i`. -/
theorem qPochhammerInf_eq_zero_iff (a : 𝕜) (hq : ‖q‖ < 1) :
    qPochhammerInf a q = 0 ↔ ∃ i : ℕ, a * q ^ i = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hc
    push Not at hc
    exact qPochhammerInf_ne_zero a hq hc h
  · rw [qPochhammerInf_eq_qPochhammer_mul a hq (i + 1), qPochhammer, Finset.prod_range_succ, hi,
      sub_self, mul_zero, zero_mul]

/-- `a ↦ (a; q)_∞` is entire for `‖q‖ < 1`. -/
theorem differentiable_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) :
    Differentiable ℂ fun a ↦ qPochhammerInf a q := by
  rw [← differentiableOn_univ]
  refine TendstoLocallyUniformlyOn.differentiableOn (F := fun n a ↦ qPochhammer a q n)
    (φ := atTop) ?_
    (Eventually.of_forall fun n ↦ ?_) isOpen_univ
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (tendstoUniformlyOn_qPochhammer hq R).mono hR
  · simp only [qPochhammer]
    exact (Differentiable.fun_finsetProd fun k _ ↦
      (differentiable_const _).sub (differentiable_id.mul_const _)).differentiableOn

end QSeries.Analytic
