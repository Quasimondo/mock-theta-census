module

public import MockTheta.N69ALemma1
public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# Shifted Euler–Maclaurin for `log(1 + e^{ζ₀ − t₁y})` with `Re ζ` bounded by any `B`

A variant of `N69.n69_a_lemma1` (v15 Lemma 1′) with the hypothesis `n77_ab2_hyp η B t₁ ζ₀`:
along the path `ζ(y) = ζ₀ − t₁y`, `y ≥ 0`, distance `≥ η` from every `iπ(2m + 1)`,
`Re ζ(y) ≤ B` and `1 + e^{ζ(y)} ∉ (−∞, 0]` (in `N69` the bound is `Re ζ ≤ η/2`, which gives the
last condition). The constant then depends on `(K, η, B)`. Also: the product form
`(−e^{ζ₀ − t₁a}; e^{−t₁})_∞ = exp(…)` and a uniform bound for `Li_{−j}(−e^{ζ₀})`.
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69

/-- The hypothesis: distance `≥ η` from the lattice, `Re ζ ≤ B`, and `1 + e^ζ` in the slit plane
along the path `ζ₀ − t₁y`, `y ≥ 0`. -/
def n77_ab2_hyp (η B : ℝ) (t₁ ζ₀ : ℂ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → (∀ m : ℤ, η ≤ ‖ζ₀ - t₁ * y - π * I * (2 * m + 1)‖) ∧
    (ζ₀ - t₁ * y).re ≤ B ∧ 1 + cexp (ζ₀ - t₁ * y) ∈ slitPlane

variable {η B : ℝ} {t₁ ζ₀ : ℂ}

lemma n77_ab2_D_deriv (hyp : n77_ab2_hyp η B t₁ ζ₀) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (n69_a_D t₁ ζ₀ k) (n69_a_D t₁ ζ₀ (k + 1) y) y := by
  have hs := (hyp y hy).2.2
  have hne : 1 + cexp (ζ₀ - t₁ * y) ≠ 0 := slitPlane_ne_zero hs
  have hz := n66_hasDerivAt_zeta (ζ₀ := ζ₀) (t₁ := t₁) y
  cases k with
  | zero =>
    have h := (hz.cexp.const_add 1).clog_real hs
    refine h.congr_deriv ?_
    simp only [n69_a_D, zero_add, pow_one, iteratedDeriv_zero, expRatio]
    field_simp
  | succ j =>
    have h := ((n69_a_hasDeriv_iter j hne).comp y hz).const_mul ((-t₁) ^ (j + 1))
    refine h.congr_deriv ?_
    simp only [n69_a_D]; ring

/-- `‖h^{(j)}(ζ)‖ ≤ j!·(e^{B + η/2}/c)/(η/2)^j·e^{Re ζ − B}` at a point with `Re ζ ≤ B`. -/
lemma n77_ab2_iter_pt (hη : 0 < η) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ζ : ℂ, (∀ m : ℤ, η / 2 ≤ ‖ζ - π * I * (2 * m + 1)‖) → ζ.re ≤ B + η / 2 →
      c ≤ ‖1 + cexp ζ‖) {ζ : ℂ} (hd : ∀ m : ℤ, η ≤ ‖ζ - π * I * (2 * m + 1)‖)
    (hre : ζ.re ≤ B) (j : ℕ) :
    ‖iteratedDeriv j expRatio ζ‖ ≤ j.factorial * (Real.exp (ζ.re + η / 2) / c) / (η / 2) ^ j :=
  norm_iteratedDeriv_expRatio_le (R := η / 2) (by positivity) hc0
    (fun m ↦ by rw [show 2 * (η / 2) = η by ring]; exact hd m)
    (fun ζ' hd' hre' ↦ hc ζ' hd' (by linarith)) j

/-- The bound `‖h^{(j)}(ζ(y))‖ ≤ j!·(e^{B + η/2}/c)/(η/2)^j·e^{−Re t₁·y}` on the path. -/
lemma n77_ab2_iter_bound (hη : 0 < η) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ζ : ℂ, (∀ m : ℤ, η / 2 ≤ ‖ζ - π * I * (2 * m + 1)‖) → ζ.re ≤ B + η / 2 →
      c ≤ ‖1 + cexp ζ‖)
    (hyp : n77_ab2_hyp η B t₁ ζ₀) (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖iteratedDeriv j expRatio (ζ₀ - t₁ * y)‖ ≤
      j.factorial * (Real.exp (B + η / 2) / c) / (η / 2) ^ j * Real.exp (-(t₁.re * y)) := by
  obtain ⟨hd, hre, -⟩ := hyp y hy
  have h0 := (hyp 0 le_rfl).2.1
  simp only [ofReal_zero, mul_zero, sub_zero] at h0
  refine (n77_ab2_iter_pt hη hc0 hc hd hre j).trans (le_of_eq_of_le rfl ?_)
  have hr : (ζ₀ - t₁ * y).re = ζ₀.re - t₁.re * y := by simp
  have he : Real.exp ((ζ₀ - t₁ * y).re + η / 2) ≤
      Real.exp (B + η / 2) * Real.exp (-(t₁.re * y)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hr]; linarith)
  have hp : 0 < (η / 2) ^ j := by positivity
  calc (j.factorial : ℝ) * (Real.exp ((ζ₀ - t₁ * y).re + η / 2) / c) / (η / 2) ^ j
      ≤ j.factorial * (Real.exp (B + η / 2) * Real.exp (-(t₁.re * y)) / c) / (η / 2) ^ j := by
        gcongr
    _ = _ := by ring

/-- **Uniform bound for `Li_{−j}(−e^{ζ})`** at points with distance `≥ η`, `Re ζ ≤ B`. -/
theorem n77_ab2_Li_bound (hη : 0 < η) (B : ℝ) (j : ℕ) :
    ∃ C : ℝ, ∀ ζ : ℂ, (∀ m : ℤ, η ≤ ‖ζ - π * I * (2 * m + 1)‖) → ζ.re ≤ B →
      1 + cexp ζ ∈ slitPlane → ‖n69_a_Li (j + 1) (-cexp ζ)‖ ≤ C := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_exp (d := η / 2) (B := B + η / 2)
    (by positivity)
  refine ⟨j.factorial * (Real.exp (B + η / 2) / c) / (η / 2) ^ j, fun ζ hd hre hs ↦ ?_⟩
  rw [n69_a_Li_eq j ζ hs, norm_neg]
  refine (n77_ab2_iter_pt hη hc0 hc hd hre j).trans ?_
  gcongr

/-- **Shifted Euler–Maclaurin** (v15 Lemma 1′ with `Re ζ ≤ B`): for `K ≥ 1`, `η > 0` and `B`
there is `C` such that, under `n77_ab2_hyp η B t₁ ζ₀`, `Re t₁ > 0`, `a ∈ (0, 1]`:
`Σ_{n≥0} log(1 + e^{ζ₀ − t₁(n + a)}) = −Li₂(−e^{ζ₀})/t₁ +
Σ_{k<K} B_{k+1}(a)(−t₁)^k Li_{1−k}(−e^{ζ₀})/(k+1)! + ρ`, `|ρ| ≤ C|t₁|^{K−1}/cos(arg t₁)`. -/
theorem n77_ab2_em {K : ℕ} (hK : 1 ≤ K) (hη : 0 < η) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₁ ζ₀ : ℂ) (a : ℝ), 0 < t₁.re → a ∈ Ioc (0 : ℝ) 1 →
      n77_ab2_hyp η B t₁ ζ₀ →
      ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖t₁‖ ^ (K - 1) / Real.cos (arg t₁) ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
            Complex.log (1 + cexp (ζ₀ - t₁ * ((n : ℝ) + a : ℝ)))) atTop
          (𝓝 (-(Li2c (-cexp ζ₀) / t₁) + ∑ k ∈ range K, ((bernoulliFun (k + 1) a : ℝ) : ℂ) *
            (-t₁) ^ k * n69_a_Li k (-cexp ζ₀) / ((k + 1).factorial : ℂ) + ρ)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun (k := K)).continuousOn
  simp only [Real.norm_eq_abs] at hM
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_exp (d := η / 2) (B := B + η / 2)
    (by positivity)
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hKf : (0 : ℝ) < (J + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  set Bc : ℝ := J.factorial * (Real.exp (B + η / 2) / c) / (η / 2) ^ J
  have hB : 0 ≤ Bc := by positivity
  refine ⟨M / (J + 1).factorial * Bc, by positivity, fun t₁ ζ₀ a ht ha hyp ↦ ?_⟩
  have ht0 : t₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have htn : 0 < ‖t₁‖ := norm_pos_iff.2 ht0
  set D := n69_a_D t₁ ζ₀
  have hD : ∀ k < J + 1, ∀ y : ℝ, 0 ≤ y → HasDerivAt (D k) (D (k + 1) y) y :=
    fun k _ y hy ↦ n77_ab2_D_deriv hyp k hy
  have hcont : ∀ k, ContinuousOn (D k) (Ici 0) :=
    fun k y hy ↦ (n77_ab2_D_deriv hyp k hy).continuousAt.continuousWithinAt
  have hDb : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → ‖D (j + 1) y‖ ≤
      ‖t₁‖ ^ (j + 1) * (j.factorial * (Real.exp (B + η / 2) / c) / (η / 2) ^ j) *
        Real.exp (-(t₁.re * y)) := by
    intro j y hy
    simp only [D, n69_a_D, norm_mul, norm_pow, norm_neg]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (n77_ab2_iter_bound hη hc0 hc hyp j hy) (by positivity)
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(t₁.re * N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ht))
  have hlim : ∀ k < J + 1, Tendsto (fun N : ℕ ↦ D k N) atTop (𝓝 0) := by
    intro k _
    cases k with
    | zero =>
      have h1 : Tendsto (fun N : ℕ ↦ cexp (ζ₀ - t₁ * (N : ℝ))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : (fun N : ℕ ↦ ‖cexp (ζ₀ - t₁ * (N : ℝ))‖) =
            fun N : ℕ ↦ Real.exp ζ₀.re * Real.exp (-(t₁.re * N)) := by
          funext N; rw [Complex.norm_exp, ← Real.exp_add]; congr 1; simp; ring
        rw [this]; simpa using hexp.const_mul (Real.exp ζ₀.re)
      have h2 : ContinuousAt (fun w : ℂ ↦ Complex.log (1 + w)) 0 :=
        (continuousAt_clog (by simp)).comp (by fun_prop)
      have := h2.tendsto.comp h1
      rw [add_zero, Complex.log_one] at this
      exact this
    | succ j =>
      refine squeeze_zero_norm (fun N ↦ hDb j N (Nat.cast_nonneg N)) ?_
      simpa using hexp.const_mul
        (‖t₁‖ ^ (j + 1) * (j.factorial * (Real.exp (B + η / 2) / c) / (η / 2) ^ j))
  set Φ : ℝ → ℂ := fun y ↦ Li2c (-cexp (ζ₀ - t₁ * y)) / t₁
  have hΦ : ∀ y : ℝ, 0 ≤ y → HasDerivAt Φ (D 0 y) y := by
    intro y hy
    have hU := n69_a_mem_U (hyp y hy).2.2
    have h1 := (n66_hasDerivAt_zeta (ζ₀ := ζ₀) (t₁ := t₁) y).cexp.neg
    have h2 := ((hasDerivAt_Li2c hU).comp y h1).div_const t₁
    refine h2.congr_deriv ?_
    have hne : -cexp (ζ₀ - t₁ * y) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
    simp only [D, n69_a_D]
    rw [fL_eq hne, sub_neg_eq_add]
    field_simp
  have hI : Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..N, D 0 y) atTop
      (𝓝 (-(Li2c (-cexp ζ₀) / t₁))) := by
    have he : ∀ N : ℕ, ∫ y in (0 : ℝ)..N, D 0 y = Φ N - Φ 0 := fun N ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hΦ y ?_) ?_
      · rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hy; exact hy.1
      · exact ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (Nat.cast_nonneg N)]
          exact (hcont 0).mono fun y hy ↦ hy.1)
    simp_rw [he]
    have h0 : Φ 0 = Li2c (-cexp ζ₀) / t₁ := by simp [Φ]
    rw [h0, show -(Li2c (-cexp ζ₀) / t₁) = 0 - Li2c (-cexp ζ₀) / t₁ by ring]
    exact ((n66_tendsto_Phi (ζ₀ := ζ₀) ht).comp tendsto_natCast_atTop_atTop).sub_const _
  have hA : ∀ y : ℝ, 0 ≤ y → ‖D (J + 1) y‖ ≤ ‖t₁‖ ^ (J + 1) * Bc * Real.exp (-(t₁.re * y)) :=
    fun y hy ↦ hDb J y hy
  obtain ⟨ρ, hρ, hT⟩ := tendsto_eulerMaclaurin_sum (D := D) (by omega)
    (Ioc_subset_Icc_self ha) ht hD (hcont _) hM hA hlim hI
  refine ⟨ρ, ?_, ?_⟩
  · refine hρ.trans (le_of_eq ?_)
    rw [Complex.cos_arg ht0, Nat.add_sub_cancel]
    field_simp
    ring
  · have hζ₀ : ζ₀ ∈ n69_a_V := by
      have := (hyp 0 le_rfl).2.2
      simpa [n69_a_V] using this
    have heq : -(Li2c (-cexp ζ₀) / t₁) + ∑ k ∈ range (J + 1),
        ((bernoulliFun (k + 1) a : ℝ) : ℂ) * (-t₁) ^ k * n69_a_Li k (-cexp ζ₀) /
          ((k + 1).factorial : ℂ) + ρ = -(Li2c (-cexp ζ₀) / t₁) - ∑ k ∈ range (J + 1),
        ((bernoulliFun (k + 1) a / (k + 1).factorial : ℝ) : ℂ) * D k 0 + ρ := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero =>
        simp only [D, n69_a_D, n69_a_Li, ofReal_zero, mul_zero, sub_zero, sub_neg_eq_add,
          pow_zero]
        push_cast; ring
      | succ j =>
        simp only [D, n69_a_D, ofReal_zero, mul_zero, sub_zero]
        rw [n69_a_Li_eq j ζ₀ hζ₀]
        push_cast; ring
    rw [heq]
    exact hT

/-- The product form: `Π_{n≥0}(1 + e^{ζ₀ − t₁(n + a)}) = exp(lim of the log sums)`. -/
theorem n77_ab2_prod_eq (ht : 0 < t₁.re) {a : ℝ} (ha : 0 ≤ a) (hyp : n77_ab2_hyp η B t₁ ζ₀)
    {S : ℂ} (hS : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
      Complex.log (1 + cexp (ζ₀ - t₁ * ((n : ℝ) + a : ℝ)))) atTop (𝓝 S)) :
    ∏' k : ℕ, (1 + cexp (ζ₀ - t₁ * a) * cexp (-t₁) ^ k) = cexp S := by
  have hq : ‖cexp (-t₁)‖ < 1 := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h1 := tendsto_qPochhammer_qPochhammerInf (-cexp (ζ₀ - t₁ * a)) hq
  rw [qPochhammerInf_eq_tprod _ hq] at h1
  have h2 := (Complex.continuous_exp.tendsto _).comp hS
  have e : ∏' k : ℕ, (1 + cexp (ζ₀ - t₁ * a) * cexp (-t₁) ^ k) =
      ∏' i : ℕ, (1 - -cexp (ζ₀ - t₁ * a) * cexp (-t₁) ^ i) := by
    congr 1; funext i; ring
  rw [e]
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  simp only [Function.comp_apply, Complex.exp_sum, qPochhammer]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hs := (hyp ((n : ℝ) + a) (by positivity)).2.2
  rw [Complex.exp_log (slitPlane_ne_zero hs), ← Complex.exp_nat_mul, neg_mul, sub_neg_eq_add,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

end MockTheta.N77
