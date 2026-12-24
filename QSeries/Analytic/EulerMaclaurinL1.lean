module

public import QSeries.Analytic.EulerMaclaurinOffset
import Mathlib.Tactic

/-!
# Euler–Maclaurin on `[0, ∞)` with an `L¹` remainder; the bound `|B_{2k}(x)| ≤ |B_{2k}|`

* `abs_bernoulliFun_two_mul_le`: for `k ≥ 1` and `x ∈ [0, 1]`, `|B_{2k}(x)| ≤ |B_{2k}|`, from
  the Fourier series `Σ_n cos(2πnx)/n^{2k} ∝ B_{2k}(x)` (Mathlib's
  `hasSum_one_div_nat_pow_mul_cos`), which is largest at `x = 0`.
* `tendsto_eulerMaclaurin_sum_L1`: the version of `tendsto_eulerMaclaurin_sum` in which the
  exponential bound for `D_K` is replaced by its integrability on `[0, ∞)`; the remainder `ρ`
  satisfies `‖ρ‖ ≤ (M/K!)·∫₀^∞ ‖D_K‖`.
-/

@[expose] public section

open Filter Topology Set Finset MeasureTheory intervalIntegral

noncomputable section

namespace QSeries.Analytic

/-- `|B_{2k}(x)| ≤ |B_{2k}|` for `k ≥ 1` and `x ∈ [0, 1]`. -/
theorem abs_bernoulliFun_two_mul_le {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| := by
  have h1 := hasSum_one_div_nat_pow_mul_cos hk hx
  have h0 := hasSum_one_div_nat_pow_mul_cos hk (x := 0) ⟨le_rfl, zero_le_one⟩
  simp only [mul_zero, Real.cos_zero, mul_one] at h0
  set c : ℝ := (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 / (2 * k).factorial
  have hc : c ≠ 0 := by
    have : (0 : ℝ) < (2 * k).factorial := by exact_mod_cast Nat.factorial_pos _
    simp only [c]
    have : (2 * Real.pi) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by positivity)
    positivity
  have hb := h1.norm_le_of_bounded h0 fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 / (n : ℝ) ^ (2 * k)| * |Real.cos (2 * Real.pi * n * x)| ≤
        |1 / (n : ℝ) ^ (2 * k)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = 1 / (n : ℝ) ^ (2 * k) := by
          rw [mul_one, abs_of_nonneg (by positivity)]
  have hpos : 0 ≤ c * (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k))).eval 0 :=
    h0.nonneg fun n ↦ by positivity
  rw [Real.norm_eq_abs, abs_mul, ← abs_of_nonneg hpos, abs_mul] at hb
  have := le_of_mul_le_mul_left hb (abs_pos.2 hc)
  have e0 := bernoulliFun_eval_zero (2 * k)
  simp only [bernoulliFun] at e0 ⊢
  rw [e0] at this
  exact this

/-- **Euler–Maclaurin on `[0, ∞)` with offset `a ∈ [0, 1]` and an `L¹` remainder**: if `D 0 = f`,
`D k' = D (k + 1)` on `[0, ∞)` for `k < K` (`K ≥ 1`), `D K` is continuous and integrable there,
`|B_K| ≤ M` on `[0, 1]`, `D_k(N) → 0` for `k < K` and `∫₀^N f → I`, then there is `ρ` with
`‖ρ‖ ≤ (M/K!)·∫₀^∞ ‖D_K‖` and `Σ_{n<N} f(n + a) → I − Σ_{k<K} B_{k+1}(a)/(k+1)!·D_k(0) + ρ`. -/
theorem tendsto_eulerMaclaurin_sum_L1 {D : ℕ → ℝ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a M : ℝ}
    {I : ℂ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hD : ∀ k < K, ∀ y : ℝ, 0 ≤ y → HasDerivAt (D k) (D (k + 1) y) y)
    (hc : ContinuousOn (D K) (Ici 0)) (hint : IntegrableOn (D K) (Ioi 0))
    (hM : ∀ v ∈ Icc (0 : ℝ) 1, |bernoulliFun K v| ≤ M)
    (hlim : ∀ k < K, Tendsto (fun N : ℕ ↦ D k N) atTop (𝓝 0))
    (hI : Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..N, D 0 y) atTop (𝓝 I)) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ M / K.factorial * ∫ y in Ioi 0, ‖D K y‖ ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, D 0 (n + a)) atTop
        (𝓝 (I - ∑ k ∈ range K,
          ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * D k 0 + ρ)) := by
  set c : ℕ → ℂ := fun k ↦ ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have hMK : 0 ≤ M / K.factorial := div_nonneg hM0 hKf.le
  have hcont0 : ContinuousOn (D 0) (Ici 0) :=
    fun y hy ↦ (hD 0 (by omega) y hy).continuousAt.continuousWithinAt
  have hcn : ∀ n : ℕ, ContinuousOn (fun y ↦ ‖D K y‖) (uIcc (n : ℝ) (n + 1 : ℕ)) := fun n ↦ by
    rw [Set.uIcc_of_le (by push_cast; linarith)]
    exact hc.norm.mono fun y hy ↦ by
      simp only [Set.mem_Ici]; exact le_trans (Nat.cast_nonneg n) hy.1
  set e : ℕ → ℂ := fun n ↦ D 0 (n + a) - (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) -
    ∑ k ∈ range K, c k * (D k (n + 1 : ℕ) - D k n)
  set b : ℕ → ℝ := fun n ↦ M / K.factorial * ∫ y in (n : ℝ)..(n + 1 : ℕ), ‖D K y‖
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦
    mul_nonneg hMK (intervalIntegral.integral_nonneg (by push_cast; linarith)
      fun _ _ ↦ norm_nonneg _)
  have he : ∀ n : ℕ, ‖e n‖ ≤ b n := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := norm_eulerMaclaurin_interval_le (D := fun k y ↦ D k (y + n)) hK ha
      (fun k hk y hy ↦ (hD k hk (y + n) (by linarith [hy.1])).comp_add_const y n)
      (hc.comp (by fun_prop : Continuous fun y : ℝ ↦ y + (n : ℝ)).continuousOn fun y hy ↦ by
        simp only [Set.mem_Ici]; linarith [hy.1]) hM
    have i1 : (∫ y in (0 : ℝ)..1, D 0 (y + n)) = ∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y := by
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ D 0 y)]; push_cast; ring_nf
    have i2 : (∫ y in (0 : ℝ)..1, ‖D K (y + n)‖) = ∫ y in (n : ℝ)..(n + 1 : ℕ), ‖D K y‖ := by
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ ‖D K y‖)]; push_cast; ring_nf
    rw [i1, i2] at h
    have e1 : e n = D 0 (a + n) - (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) -
        ∑ k ∈ range K, c k * (D k (1 + n) - D k (0 + n)) := by
      simp only [e, c]; rw [add_comm (n : ℝ) a, zero_add]; push_cast; ring_nf
    rw [e1]
    exact h
  have hJ : ∀ N : ℕ, ∫ y in (0 : ℝ)..N, ‖D K y‖ ≤ ∫ y in Ioi 0, ‖D K y‖ := by
    intro N
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall Ioc_subset_Ioi_self)
  have hsumb : ∀ N, ∑ n ∈ range N, b n ≤ M / K.factorial * ∫ y in Ioi 0, ‖D K y‖ := by
    intro N
    have : ∑ n ∈ range N, b n = M / K.factorial * ∫ y in (0 : ℝ)..N, ‖D K y‖ := by
      simp only [b]
      rw [← Finset.mul_sum]
      congr 1
      have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun y ↦ ‖D K y‖) (a := fun n : ℕ ↦ (n : ℝ)) (n := N)
        (fun k _ ↦ (hcn k).intervalIntegrable)
      simpa using this
    rw [this]
    exact mul_le_mul_of_nonneg_left (hJ N) hMK
  have hbs : Summable b := summable_of_sum_range_le hb0 hsumb
  have hes : Summable e := Summable.of_norm_bounded hbs he
  refine ⟨∑' n, e n, ?_, ?_⟩
  · calc ‖∑' n, e n‖ ≤ ∑' n, ‖e n‖ := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hbs
          (fun n ↦ by simpa using he n))
      _ ≤ ∑' n, b n := Summable.tsum_le_tsum he (Summable.of_norm_bounded hbs
          (fun n ↦ by simpa using he n)) hbs
      _ ≤ _ := Real.tsum_le_of_sum_range_le hb0 hsumb
  · have hid : ∀ N : ℕ, ∑ n ∈ range N, D 0 (n + a) = (∑ n ∈ range N, e n) +
        (∫ y in (0 : ℝ)..N, D 0 y) + ∑ k ∈ range K, c k * (D k N - D k 0) := by
      intro N
      have hint0 : ∑ n ∈ range N, (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) =
          ∫ y in (0 : ℝ)..N, D 0 y := by
        have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := D 0)
          (a := fun n : ℕ ↦ (n : ℝ)) (n := N) (fun k _ ↦ ContinuousOn.intervalIntegrable (by
            rw [Set.uIcc_of_le (by push_cast; linarith)]
            exact hcont0.mono fun y hy ↦ by
              simp only [Set.mem_Ici]; exact le_trans (Nat.cast_nonneg k) hy.1))
        simpa using this
      have htel : ∑ n ∈ range N, ∑ k ∈ range K, c k * (D k (n + 1 : ℕ) - D k n) =
          ∑ k ∈ range K, c k * (D k N - D k 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ ↦ D k n)]
        simp
      rw [← hint0, ← htel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [e]; ring
    have hlim' : Tendsto (fun N : ℕ ↦ ∑ k ∈ range K, c k * (D k N - D k 0)) atTop
        (𝓝 (∑ k ∈ range K, c k * (0 - D k 0))) :=
      tendsto_finsetSum _ fun k hk ↦ ((hlim k (mem_range.1 hk)).sub_const _).const_mul _
    have := (hes.hasSum.tendsto_sum_nat.add hI).add hlim'
    rw [show I - ∑ k ∈ range K, c k * D k 0 + ∑' n, e n =
      ∑' n, e n + I + ∑ k ∈ range K, c k * (0 - D k 0) by
        simp only [zero_sub, mul_neg, Finset.sum_neg_distrib]; ring]
    exact this.congr fun N ↦ (hid N).symm

end QSeries.Analytic
