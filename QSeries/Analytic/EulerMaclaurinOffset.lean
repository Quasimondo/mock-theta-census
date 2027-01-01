module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Euler–Maclaurin summation with an offset `a ∈ [0, 1]`, to any order

Let `D 0 = f` and `D k' = D (k + 1)` (`k < K`, `K ≥ 1`) for complex functions of a real variable,
`B_k = bernoulliFun k` the Bernoulli polynomials and `M ≥ |B_K|` on `[0, 1]`.

* `norm_eulerMaclaurin_interval_le`: on one interval,
  `‖f(a) − ∫₀¹ f − Σ_{k=1}^{K} B_k(a)/k!·(D_{k−1}(1) − D_{k−1}(0))‖ ≤ (M/K!)·∫₀¹ ‖D_K‖`
  (repeated integration by parts on `[0, a]` against `B_k(a − y)/k!` and on `[a, 1]` against
  `B_k(a − y + 1)/k!`);
* `tendsto_eulerMaclaurin_sum`: on `[0, ∞)`, if `‖D_K(y)‖ ≤ A·e^{−uy}`, `D_k(N) → 0` (`k < K`) and
  `∫₀^N f → I`, then `Σ_{n<N} f(n + a) → I − Σ_{k=1}^{K} B_k(a)/k!·D_{k−1}(0) + ρ` with
  `‖ρ‖ ≤ (M/K!)·A/u`.
-/

@[expose] public section

open Filter Topology Set Finset MeasureTheory intervalIntegral

noncomputable section

namespace QSeries.Analytic

/-- `B_k(a − y)/k!` as a complex function of `y`. -/
def emKerL (a : ℝ) (k : ℕ) (y : ℝ) : ℂ := ((bernoulliFun k (a - y) / k.factorial : ℝ) : ℂ)

/-- `B_k(a − y + 1)/k!` as a complex function of `y`. -/
def emKerR (a : ℝ) (k : ℕ) (y : ℝ) : ℂ :=
  ((bernoulliFun k (a - y + 1) / k.factorial : ℝ) : ℂ)

lemma hasDerivAt_bernoulliFun_div (k : ℕ) (c y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((bernoulliFun (k + 1) (c - y) / (k + 1).factorial : ℝ) : ℂ))
      (-((bernoulliFun k (c - y) / k.factorial : ℝ) : ℂ)) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c - y) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub c
  have h2 := ((hasDerivAt_bernoulliFun (k + 1) (c - y)).comp y h1).div_const
    ((k + 1).factorial : ℝ)
  have h3 := h2.ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  rw [Nat.factorial_succ]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  field_simp

lemma hasDerivAt_emKerL (a : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (emKerL a (k + 1)) (-emKerL a k y) y :=
  hasDerivAt_bernoulliFun_div k a y

lemma hasDerivAt_emKerR (a : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (emKerR a (k + 1)) (-emKerR a k y) y := by
  have := hasDerivAt_bernoulliFun_div k (a + 1) y
  have e : ∀ j : ℕ, emKerR a j =
      fun y ↦ ((bernoulliFun j (a + 1 - y) / j.factorial : ℝ) : ℂ) := fun j ↦ funext fun y ↦ by
    simp only [emKerR]; rw [show a - y + 1 = a + 1 - y by ring]
  rw [e (k + 1), e k]; exact this

lemma continuous_emKerL (a : ℝ) (k : ℕ) : Continuous (emKerL a k) := by
  unfold emKerL; fun_prop

lemma continuous_emKerR (a : ℝ) (k : ℕ) : Continuous (emKerR a k) := by
  unfold emKerR; fun_prop

lemma emKerL_zero (a y : ℝ) : emKerL a 0 y = 1 := by simp [emKerL]

lemma emKerR_zero (a y : ℝ) : emKerR a 0 y = 1 := by simp [emKerR]

/-- **Euler–Maclaurin on one interval, with offset `a ∈ [0, 1]`**: if `D 0 = f`,
`D k' = D (k + 1)` on `[0, 1]` for `k < K`, `D K` is continuous there, `K ≥ 1` and
`|B_K| ≤ M` on `[0, 1]`, then
`‖f(a) − ∫₀¹ f − Σ_{k<K} B_{k+1}(a)/(k+1)!·(D_k(1) − D_k(0))‖ ≤ (M/K!)·∫₀¹ ‖D_K‖`. -/
theorem norm_eulerMaclaurin_interval_le {D : ℕ → ℝ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a M : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1)
    (hD : ∀ k < K, ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (D k) (D (k + 1) y) y)
    (hc : ContinuousOn (D K) (Icc 0 1))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun K u| ≤ M) :
    ‖D 0 a - (∫ y in (0 : ℝ)..1, D 0 y) - ∑ k ∈ range K,
        ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * (D k 1 - D k 0)‖ ≤
      M / K.factorial * ∫ y in (0 : ℝ)..1, ‖D K y‖ := by
  obtain ⟨ha0, ha1⟩ := ha
  have hcont : ∀ k ≤ K, ContinuousOn (D k) (Icc 0 1) := by
    intro k hk
    rcases lt_or_eq_of_le hk with h | h
    · exact fun y hy ↦ (hD k h y hy).continuousAt.continuousWithinAt
    · rw [h]; exact hc
  have sub1 : Icc (0 : ℝ) a ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ha1
  have sub2 : Icc a (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc ha0 le_rfl
  have u1 : uIcc (0 : ℝ) a = Icc 0 a := uIcc_of_le ha0
  have u2 : uIcc a (1 : ℝ) = Icc a 1 := uIcc_of_le ha1
  have iL : ∀ k ≤ K, ∀ j : ℕ, IntervalIntegrable (fun y ↦ emKerL a j y * D k y) volume 0 a :=
    fun k hk j ↦ ContinuousOn.intervalIntegrable (by
      rw [u1]; exact (continuous_emKerL a j).continuousOn.mul ((hcont k hk).mono sub1))
  have iR : ∀ k ≤ K, ∀ j : ℕ, IntervalIntegrable (fun y ↦ emKerR a j y * D k y) volume a 1 :=
    fun k hk j ↦ ContinuousOn.intervalIntegrable (by
      rw [u2]; exact (continuous_emKerR a j).continuousOn.mul ((hcont k hk).mono sub2))
  set I : ℕ → ℂ := fun k ↦ (∫ y in (0 : ℝ)..a, emKerL a k y * D k y) +
    ∫ y in a..1, emKerR a k y * D k y
  -- the recursion
  have step : ∀ k < K, I (k + 1) = I k - (if k = 0 then D 0 a else 0) +
      ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * (D k 1 - D k 0) := by
    intro k hk
    have pL := integral_mul_deriv_eq_deriv_mul (a := 0) (b := a) (u := emKerL a (k + 1))
      (v := D k) (u' := fun y ↦ -emKerL a k y) (v' := D (k + 1))
      (fun y _ ↦ hasDerivAt_emKerL a k y)
      (fun y hy ↦ hD k hk y (sub1 (by rwa [u1] at hy)))
      ((continuous_emKerL a k).neg.intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (by rw [u1]; exact (hcont (k + 1) hk).mono sub1))
    have pR := integral_mul_deriv_eq_deriv_mul (a := a) (b := 1) (u := emKerR a (k + 1))
      (v := D k) (u' := fun y ↦ -emKerR a k y) (v' := D (k + 1))
      (fun y _ ↦ hasDerivAt_emKerR a k y)
      (fun y hy ↦ hD k hk y (sub2 (by rwa [u2] at hy)))
      ((continuous_emKerR a k).neg.intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (by rw [u2]; exact (hcont (k + 1) hk).mono sub2))
    simp only [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at pL pR
    simp only [I]
    have e1 : emKerL a (k + 1) a - emKerR a (k + 1) a = -(if k = 0 then 1 else 0) := by
      simp only [emKerL, emKerR, sub_self, zero_add]
      rw [bernoulliFun_eval_one]
      by_cases h0 : k = 0 <;> simp [h0]
    have e2 : emKerL a (k + 1) 0 = ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) := by
      simp [emKerL]
    have e3 : emKerR a (k + 1) 1 = ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) := by
      simp [emKerR]
    have e4 : emKerR a (k + 1) a = emKerL a (k + 1) a + (if k = 0 then 1 else 0) := by
      linear_combination -e1
    rw [pL, pR, e2, e3, e4]
    split_ifs with h0
    · subst h0; ring
    · ring
  have hI0 : I 0 = ∫ y in (0 : ℝ)..1, D 0 y := by
    simp only [I, emKerL_zero, emKerR_zero, one_mul]
    exact integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable (by rw [u1]; exact (hcont 0 (by omega)).mono sub1))
      (ContinuousOn.intervalIntegrable (by rw [u2]; exact (hcont 0 (by omega)).mono sub2))
  have hIk : ∀ k ≤ K, 1 ≤ k → I k = (∫ y in (0 : ℝ)..1, D 0 y) - D 0 a + ∑ j ∈ range k,
      ((bernoulliFun (j + 1) a / (j + 1).factorial : ℝ) : ℂ) * (D j 1 - D j 0) := by
    intro k hk hk1
    induction k with
    | zero => omega
    | succ k ih =>
      rw [step k (by omega), Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [hI0]
      · rw [ih (by omega) h0]; simp only [show k ≠ 0 by omega, ↓reduceIte]; ring
  have key : D 0 a - (∫ y in (0 : ℝ)..1, D 0 y) - ∑ k ∈ range K,
      ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * (D k 1 - D k 0) = -I K := by
    rw [hIk K le_rfl hK]; ring
  rw [key, norm_neg]
  -- the bound
  have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have bL : ∀ y ∈ Icc (0 : ℝ) a, ‖emKerL a K y * D K y‖ ≤ M / K.factorial * ‖D K y‖ := by
    intro y hy
    rw [norm_mul, emKerL, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hKf]
    gcongr
    exact hM _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have bR : ∀ y ∈ Icc a (1 : ℝ), ‖emKerR a K y * D K y‖ ≤ M / K.factorial * ‖D K y‖ := by
    intro y hy
    rw [norm_mul, emKerR, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hKf]
    gcongr
    exact hM _ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have nI : ∀ (b c : ℝ), b ≤ c → Icc b c ⊆ Icc 0 1 →
      IntervalIntegrable (fun y ↦ M / K.factorial * ‖D K y‖) volume b c := by
    intro b c hbc hs
    exact ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hbc]; exact continuousOn_const.mul ((hc.mono hs).norm))
  have hL : ‖∫ y in (0 : ℝ)..a, emKerL a K y * D K y‖ ≤
      ∫ y in (0 : ℝ)..a, M / K.factorial * ‖D K y‖ :=
    norm_integral_le_of_norm_le ha0 (Eventually.of_forall fun y hy ↦ bL y (Ioc_subset_Icc_self hy))
      (nI 0 a ha0 sub1)
  have hR : ‖∫ y in a..1, emKerR a K y * D K y‖ ≤
      ∫ y in a..1, M / K.factorial * ‖D K y‖ :=
    norm_integral_le_of_norm_le ha1 (Eventually.of_forall fun y hy ↦ bR y (Ioc_subset_Icc_self hy))
      (nI a 1 ha1 sub2)
  calc ‖I K‖ ≤ ‖∫ y in (0 : ℝ)..a, emKerL a K y * D K y‖ + ‖∫ y in a..1, emKerR a K y * D K y‖ :=
        norm_add_le _ _
    _ ≤ (∫ y in (0 : ℝ)..a, M / K.factorial * ‖D K y‖) +
        ∫ y in a..1, M / K.factorial * ‖D K y‖ := add_le_add hL hR
    _ = ∫ y in (0 : ℝ)..1, M / K.factorial * ‖D K y‖ :=
        integral_add_adjacent_intervals (nI 0 a ha0 sub1) (nI a 1 ha1 sub2)
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- `∫_n^{n+1} A·e^{−uy} dy = (A/u)(e^{−un} − e^{−u(n+1)})`, in the form `∫₀¹ A·e^{−u(y + n)}`. -/
lemma integral_exp_shift_eq {A u : ℝ} (hu : 0 < u) (n : ℝ) :
    ∫ y in (0 : ℝ)..1, A * Real.exp (-(u * (y + n))) =
      A / u * (Real.exp (-(u * n)) - Real.exp (-(u * (n + 1)))) := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ -(A / u) * Real.exp (-(u * (y + n))))
      (A * Real.exp (-(u * (y + n)))) y := by
    intro y _
    have h0 := (((hasDerivAt_id y).add_const n).const_mul u).neg
    have h1 : HasDerivAt (fun y : ℝ ↦ -(u * (y + n))) (-(u * 1)) y := h0
    have := (h1.exp.const_mul (-(A / u)))
    refine this.congr_deriv ?_
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [zero_add]; rw [add_comm (1 : ℝ) n]; ring

/-- **Euler–Maclaurin on `[0, ∞)` with offset `a ∈ [0, 1]`**: if `D 0 = f`, `D k' = D (k + 1)` on
`[0, ∞)` for `k < K` (`K ≥ 1`), `D K` is continuous there with `‖D_K(y)‖ ≤ A·e^{−uy}` (`u > 0`),
`|B_K| ≤ M` on `[0, 1]`, `D_k(N) → 0` for `k < K` and `∫₀^N f → I`, then there is `ρ` with
`‖ρ‖ ≤ (M/K!)·A/u` and `Σ_{n<N} f(n + a) → I − Σ_{k<K} B_{k+1}(a)/(k+1)!·D_k(0) + ρ`. -/
theorem tendsto_eulerMaclaurin_sum {D : ℕ → ℝ → ℂ} {K : ℕ} (hK : 1 ≤ K) {a M A u : ℝ}
    {I : ℂ} (ha : a ∈ Icc (0 : ℝ) 1) (hu : 0 < u)
    (hD : ∀ k < K, ∀ y : ℝ, 0 ≤ y → HasDerivAt (D k) (D (k + 1) y) y)
    (hc : ContinuousOn (D K) (Ici 0))
    (hM : ∀ v ∈ Icc (0 : ℝ) 1, |bernoulliFun K v| ≤ M)
    (hA : ∀ y : ℝ, 0 ≤ y → ‖D K y‖ ≤ A * Real.exp (-(u * y)))
    (hlim : ∀ k < K, Tendsto (fun N : ℕ ↦ D k N) atTop (𝓝 0))
    (hI : Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..N, D 0 y) atTop (𝓝 I)) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ M / K.factorial * (A / u) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, D 0 (n + a)) atTop
        (𝓝 (I - ∑ k ∈ range K,
          ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * D k 0 + ρ)) := by
  set c : ℕ → ℂ := fun k ↦ ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hA0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hA 0 le_rfl); simpa using this
  have hKf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have hcont0 : ContinuousOn (D 0) (Ici 0) :=
    fun y hy ↦ (hD 0 (by omega) y hy).continuousAt.continuousWithinAt
  set e : ℕ → ℂ := fun n ↦ D 0 (n + a) - (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) -
    ∑ k ∈ range K, c k * (D k (n + 1 : ℕ) - D k n)
  set b : ℕ → ℝ := fun n ↦ M / K.factorial *
    (A / u * (Real.exp (-(u * n)) - Real.exp (-(u * ((n : ℝ) + 1)))))
  have hb0 : ∀ n, 0 ≤ b n := fun n ↦ by
    have : Real.exp (-(u * ((n : ℝ) + 1))) ≤ Real.exp (-(u * n)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have : 0 ≤ A / u := div_nonneg hA0 hu.le
    simp only [b]; have := div_nonneg hM0 hKf.le; positivity
  have he : ∀ n : ℕ, ‖e n‖ ≤ b n := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := norm_eulerMaclaurin_interval_le (D := fun k y ↦ D k (y + n)) hK ha
      (fun k hk y hy ↦ (hD k hk (y + n) (by linarith [hy.1])).comp_add_const y n)
      (hc.comp (by fun_prop : Continuous fun y : ℝ ↦ y + (n : ℝ)).continuousOn fun y hy ↦ by
        simp only [Set.mem_Ici]; linarith [hy.1]) hM
    have i1 : (∫ y in (0 : ℝ)..1, D 0 (y + n)) = ∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y := by
      rw [intervalIntegral.integral_comp_add_right (fun y ↦ D 0 y)]; push_cast; ring_nf
    have i2 : (∫ y in (0 : ℝ)..1, ‖D K (y + n)‖) ≤
        A / u * (Real.exp (-(u * n)) - Real.exp (-(u * ((n : ℝ) + 1)))) := by
      rw [← integral_exp_shift_eq hu]
      refine intervalIntegral.integral_mono_on zero_le_one ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy ↦
        hA _ (by linarith [hy.1])
      exact ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact (hc.comp (by fun_prop : Continuous fun y : ℝ ↦ y + (n : ℝ)).continuousOn fun y hy ↦ by
          simp only [Set.mem_Ici]; linarith [hy.1]).norm)
    rw [i1] at h
    have e1 : e n = D 0 (a + n) - (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) -
        ∑ k ∈ range K, c k * (D k (1 + n) - D k (0 + n)) := by
      simp only [e, c]; rw [add_comm (n : ℝ) a, zero_add]; push_cast; ring_nf
    rw [e1]
    refine h.trans ?_
    simp only [b]
    exact mul_le_mul_of_nonneg_left i2 (div_nonneg hM0 hKf.le)
  have hsumb : ∀ N, ∑ n ∈ range N, b n ≤ M / K.factorial * (A / u) := by
    intro N
    have : ∑ n ∈ range N, b n = M / K.factorial * (A / u) * (1 - Real.exp (-(u * N))) := by
      simp only [b]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have := Finset.sum_range_sub' (fun n : ℕ ↦ Real.exp (-(u * n))) N
      simp only [Nat.cast_add, Nat.cast_one] at this
      rw [this]; simp only [CharP.cast_eq_zero, mul_zero, neg_zero, Real.exp_zero]; ring
    rw [this]
    have : 0 ≤ M / K.factorial * (A / u) := by
      have := div_nonneg hM0 hKf.le; have := div_nonneg hA0 hu.le; positivity
    nlinarith [Real.exp_pos (-(u * N))]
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
      have hint : ∑ n ∈ range N, (∫ y in (n : ℝ)..(n + 1 : ℕ), D 0 y) =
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
      rw [← hint, ← htel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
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
