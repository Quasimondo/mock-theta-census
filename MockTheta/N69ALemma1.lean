module

public import MockTheta.N66AEM
public import MockTheta.N69ALemmaA
public import QSeries.Analytic.EulerMaclaurinOffset
public import QSeries.Analytic.OneAddExpLattice
import Mathlib.Tactic

/-!
# v15 Lemma 1′ (Euler–Maclaurin) for general `K` and `a ∈ (0, 1]`

Notation of `docs/addendum-v15.md` §2.2: `Re t₁ > 0`, `ζ(y) = ζ₀ − t₁y`, the hypotheses
`n69_a_hyp η t₁ ζ₀` (distance `≥ η` from every `iπ(2m + 1)` and `Re ζ(y) ≤ η/2` for `y ≥ 0`),
`F(y) = log(1 + e^{ζ(y)})`, `Li₂ = V189.Li2c`, `B_k = bernoulliFun k`.

* `n69_a_Li j = Li_{1−j}`: `Li₁(z) = −log(1 − z)` and `Li_{s−1}(z) = z·(d/dz)Li_s(z)`;
* `n69_a_Li_eq`: `Li_{−j}(−e^ζ) = −h^{(j)}(ζ)`, `h(ζ) = e^ζ/(1 + e^ζ)`;
* `n69_a_lemma1`: **Lemma 1′**,
  `Σ_{n≥0} F(n + a) = −Li₂(−e^{ζ₀})/t₁ + Σ_{k=1}^{K} B_k(a)(−t₁)^{k−1}Li_{2−k}(−e^{ζ₀})/k! + ρ_K`
  with `|ρ_K| ≤ C(K, η)·|t₁|^{K−1}/cos(arg t₁)`.
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory

noncomputable section

namespace MockTheta.N69

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66

/-- `Li_{1−j}`: `Li₁(z) = −log(1 − z)` (principal), `Li_{s−1}(z) = z·(d/dz)Li_s(z)`. -/
def n69_a_Li : ℕ → ℂ → ℂ
  | 0 => fun z ↦ -Complex.log (1 - z)
  | j + 1 => fun z ↦ z * deriv (n69_a_Li j) z

lemma n69_a_Li_succ (j : ℕ) (z : ℂ) : n69_a_Li (j + 1) z = z * deriv (n69_a_Li j) z := rfl

lemma n69_a_Li_diff (j : ℕ) : DifferentiableOn ℂ (n69_a_Li j) Uslit := by
  induction j with
  | zero => exact differentiableOn_negLog
  | succ j ih =>
    have : n69_a_Li (j + 1) = fun z ↦ z * deriv (n69_a_Li j) z := rfl
    rw [this]
    exact differentiableOn_id.mul (ih.deriv isOpen_Ud)

lemma n69_a_mem_U {ζ : ℂ} (hζ : 1 + cexp ζ ∈ slitPlane) : -cexp ζ ∈ Uslit := by
  change 1 - -cexp ζ ∈ slitPlane; rwa [sub_neg_eq_add]

/-- `d/dζ Li_{1−j}(−e^ζ) = Li_{−j}(−e^ζ)` where `1 + e^ζ ∉ (−∞, 0]`. -/
lemma n69_a_Li_hasDeriv (j : ℕ) {ζ : ℂ} (hζ : 1 + cexp ζ ∈ slitPlane) :
    HasDerivAt (fun ζ ↦ n69_a_Li j (-cexp ζ)) (n69_a_Li (j + 1) (-cexp ζ)) ζ := by
  have hU := n69_a_mem_U hζ
  have h1 := ((n69_a_Li_diff j).differentiableAt (isOpen_Ud.mem_nhds hU)).hasDerivAt
  have h2 := h1.comp ζ (Complex.hasDerivAt_exp ζ).neg
  refine h2.congr_deriv ?_
  rw [n69_a_Li_succ]; ring

/-- The open set `{ζ : 1 + e^ζ ∉ (−∞, 0]}`. -/
def n69_a_V : Set ℂ := {ζ | 1 + cexp ζ ∈ slitPlane}

lemma n69_a_isOpen_V : IsOpen n69_a_V := isOpen_slitPlane.preimage (by fun_prop)

lemma n69_a_Li_one {ζ : ℂ} (hζ : 1 + cexp ζ ∈ slitPlane) :
    n69_a_Li 1 (-cexp ζ) = -expRatio ζ := by
  have hU := n69_a_mem_U hζ
  have hs : 1 - -cexp ζ ∈ slitPlane := hU
  have hd : HasDerivAt (fun z ↦ -Complex.log (1 - z)) ((1 - -cexp ζ)⁻¹) (-cexp ζ) := by
    have := (((hasDerivAt_id (-cexp ζ)).const_sub 1).clog hs).neg
    refine this.congr_deriv ?_
    simp [div_eq_mul_inv]
  have h0 : n69_a_Li 0 = fun z ↦ -Complex.log (1 - z) := rfl
  rw [n69_a_Li_succ, h0, hd.deriv, expRatio, sub_neg_eq_add]
  ring

/-- **`Li_{−j}(−e^ζ) = −h^{(j−1)}(ζ)`**: `Li_{1−(j+1)}(−e^ζ) = −h^{(j)}(ζ)` on `n69_a_V`. -/
theorem n69_a_Li_eq (j : ℕ) : ∀ ζ ∈ n69_a_V,
    n69_a_Li (j + 1) (-cexp ζ) = -iteratedDeriv j expRatio ζ := by
  induction j with
  | zero => intro ζ hζ; rw [iteratedDeriv_zero]; exact n69_a_Li_one hζ
  | succ j ih =>
    intro ζ hζ
    have h1 := (n69_a_Li_hasDeriv (j + 1) hζ).deriv
    have hev : (fun ζ ↦ n69_a_Li (j + 1) (-cexp ζ)) =ᶠ[𝓝 ζ]
        fun ζ ↦ -iteratedDeriv j expRatio ζ :=
      Filter.eventually_of_mem (n69_a_isOpen_V.mem_nhds hζ) fun z hz ↦ ih z hz
    rw [← h1, hev.deriv_eq, iteratedDeriv_succ]
    exact deriv.neg

/-! ### The derivatives along the path -/

lemma n69_a_expRatio_diff : DifferentiableOn ℂ expRatio {ζ | 1 + cexp ζ ≠ 0} := fun _ hz ↦
  ((differentiableAt_exp).div ((differentiableAt_const 1).add differentiableAt_exp)
    hz).differentiableWithinAt

lemma n69_a_hasDeriv_iter (j : ℕ) {ζ : ℂ} (h : 1 + cexp ζ ≠ 0) :
    HasDerivAt (iteratedDeriv j expRatio) (iteratedDeriv (j + 1) expRatio ζ) ζ := by
  have hO : IsOpen {ζ : ℂ | 1 + cexp ζ ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hA := (n69_a_expRatio_diff.analyticOnNhd hO).iterated_deriv j
  rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
  exact (hA ζ h).differentiableAt.hasDerivAt

/-- The derivatives of `F` along the path: `D 0 = F`, `D (j + 1)(y) = (−t₁)^{j+1}·h^{(j)}(ζ(y))`. -/
def n69_a_D (t₁ ζ₀ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun y ↦ Complex.log (1 + cexp (ζ₀ - t₁ * y))
  | j + 1 => fun y ↦ (-t₁) ^ (j + 1) * iteratedDeriv j expRatio (ζ₀ - t₁ * y)

variable {η : ℝ} {t₁ ζ₀ : ℂ}

lemma n69_a_path_slit (hη : 0 < η) (hyp : n69_a_hyp η t₁ ζ₀) {y : ℝ} (hy : 0 ≤ y) :
    1 + cexp (ζ₀ - t₁ * y) ∈ slitPlane :=
  one_add_exp_mem_slitPlane_of_dist (hyp y hy).1 (by linarith [(hyp y hy).2])

lemma n69_a_D_deriv (hη : 0 < η) (hyp : n69_a_hyp η t₁ ζ₀) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (n69_a_D t₁ ζ₀ k) (n69_a_D t₁ ζ₀ (k + 1) y) y := by
  have hs := n69_a_path_slit hη hyp hy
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

/-- The bound `‖h^{(j)}(ζ(y))‖ ≤ j!·(e^{η}/c)/(η/2)^j·e^{−Re t₁·y}` on the path. -/
lemma n69_a_iter_bound (hη : 0 < η) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ζ : ℂ, (∀ m : ℤ, η / 2 ≤ ‖ζ - π * I * (2 * m + 1)‖) → ζ.re ≤ η →
      c ≤ ‖1 + cexp ζ‖)
    (hyp : n69_a_hyp η t₁ ζ₀) (j : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ‖iteratedDeriv j expRatio (ζ₀ - t₁ * y)‖ ≤
      j.factorial * (Real.exp η / c) / (η / 2) ^ j * Real.exp (-(t₁.re * y)) := by
  obtain ⟨hd, hre⟩ := hyp y hy
  have h0 := (hyp 0 le_rfl).2
  simp only [ofReal_zero, mul_zero, sub_zero] at h0
  have h := norm_iteratedDeriv_expRatio_le (R := η / 2) (by positivity) hc0
    (fun m ↦ by rw [show 2 * (η / 2) = η by ring]; exact hd m)
    (fun ζ' hd' hre' ↦ hc ζ' hd' (by linarith)) j
  refine h.trans (le_of_eq_of_le rfl ?_)
  have hr : (ζ₀ - t₁ * y).re = ζ₀.re - t₁.re * y := by simp
  have he : Real.exp ((ζ₀ - t₁ * y).re + η / 2) ≤ Real.exp η * Real.exp (-(t₁.re * y)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [hr] at hre ⊢; linarith)
  have hp : 0 < (η / 2) ^ j := by positivity
  calc (j.factorial : ℝ) * (Real.exp ((ζ₀ - t₁ * y).re + η / 2) / c) / (η / 2) ^ j
      ≤ j.factorial * (Real.exp η * Real.exp (-(t₁.re * y)) / c) / (η / 2) ^ j := by gcongr
    _ = _ := by ring

/-- **v15 Lemma 1′ (Euler–Maclaurin).** For `K ≥ 1` and `η > 0` there is `C = C(K, η)` such that
for all `t₁` with `Re t₁ > 0`, all `ζ₀` whose path `ζ(y) = ζ₀ − t₁y` (`y ≥ 0`) has distance `≥ η`
from every `iπ(2m + 1)` and `Re ζ(y) ≤ η/2`, and all `a ∈ (0, 1]`: with `F(y) = log(1 + e^{ζ(y)})`,
`Σ_{n≥0} F(n + a) = −Li₂(−e^{ζ₀})/t₁ + Σ_{k=1}^{K} B_k(a)(−t₁)^{k−1}Li_{2−k}(−e^{ζ₀})/k! + ρ_K`
(limit of the partial sums) with `|ρ_K| ≤ C·|t₁|^{K−1}/cos(arg t₁)`.

Scope: the sum over `k` is written with `k ↦ k + 1`, `Li_{2−(k+1)} = n69_a_Li k`
(`Li₁ = −log(1 − z)`, `Li_{s−1} = z·d/dz Li_s`); the hypotheses are `n69_a_hyp η t₁ ζ₀`, the
text's verbatim; the constant is explicit, `C = (M_K/K!)·(K − 1)!·e^{η}/(c_η(η/2)^{K−1})` with
`M_K ≥ max_{[0,1]}|B_K|` and `c_η` a lower bound of `|1 + e^ζ|` at distance `≥ η/2` from the
lattice with `Re ζ ≤ η`.
[formalises: v15 Lemma 1′] -/
theorem n69_a_lemma1 {K : ℕ} (hK : 1 ≤ K) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₁ ζ₀ : ℂ) (a : ℝ), 0 < t₁.re → a ∈ Ioc (0 : ℝ) 1 →
      n69_a_hyp η t₁ ζ₀ →
      ∃ ρ : ℂ, ‖ρ‖ ≤ C * ‖t₁‖ ^ (K - 1) / Real.cos (arg t₁) ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
            Complex.log (1 + cexp (ζ₀ - t₁ * ((n : ℝ) + a : ℝ)))) atTop
          (𝓝 (-(Li2c (-cexp ζ₀) / t₁) + ∑ k ∈ range K, ((bernoulliFun (k + 1) a : ℝ) : ℂ) *
            (-t₁) ^ k * n69_a_Li k (-cexp ζ₀) / ((k + 1).factorial : ℂ) + ρ)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun (k := K)).continuousOn
  simp only [Real.norm_eq_abs] at hM
  obtain ⟨c, hc0, hc⟩ := exists_pos_le_norm_one_add_exp (d := η / 2) (B := η) (by positivity)
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hKf : (0 : ℝ) < (J + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  set B : ℝ := J.factorial * (Real.exp η / c) / (η / 2) ^ J
  have hB : 0 ≤ B := by positivity
  refine ⟨M / (J + 1).factorial * B, by positivity, fun t₁ ζ₀ a ht ha hyp ↦ ?_⟩
  have ht0 : t₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have htn : 0 < ‖t₁‖ := norm_pos_iff.2 ht0
  set D := n69_a_D t₁ ζ₀
  have hD : ∀ k < J + 1, ∀ y : ℝ, 0 ≤ y → HasDerivAt (D k) (D (k + 1) y) y :=
    fun k _ y hy ↦ n69_a_D_deriv hη hyp k hy
  have hcont : ∀ k, ContinuousOn (D k) (Ici 0) :=
    fun k y hy ↦ (n69_a_D_deriv hη hyp k hy).continuousAt.continuousWithinAt
  have hDb : ∀ j : ℕ, ∀ y : ℝ, 0 ≤ y → ‖D (j + 1) y‖ ≤
      ‖t₁‖ ^ (j + 1) * (j.factorial * (Real.exp η / c) / (η / 2) ^ j) *
        Real.exp (-(t₁.re * y)) := by
    intro j y hy
    simp only [D, n69_a_D, norm_mul, norm_pow, norm_neg]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (n69_a_iter_bound hη hc0 hc hyp j hy) (by positivity)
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
      simpa using hexp.const_mul (‖t₁‖ ^ (j + 1) * (j.factorial * (Real.exp η / c) / (η / 2) ^ j))
  -- the integral of `F`
  set Φ : ℝ → ℂ := fun y ↦ Li2c (-cexp (ζ₀ - t₁ * y)) / t₁
  have hΦ : ∀ y : ℝ, 0 ≤ y → HasDerivAt Φ (D 0 y) y := by
    intro y hy
    have hU := n69_a_mem_U (n69_a_path_slit hη hyp hy)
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
  -- Euler–Maclaurin
  have hA : ∀ y : ℝ, 0 ≤ y → ‖D (J + 1) y‖ ≤ ‖t₁‖ ^ (J + 1) * B * Real.exp (-(t₁.re * y)) :=
    fun y hy ↦ hDb J y hy
  obtain ⟨ρ, hρ, hT⟩ := tendsto_eulerMaclaurin_sum (D := D) (by omega)
    (Ioc_subset_Icc_self ha) ht hD (hcont _) hM hA hlim hI
  refine ⟨ρ, ?_, ?_⟩
  · refine hρ.trans (le_of_eq ?_)
    rw [Complex.cos_arg ht0, Nat.add_sub_cancel]
    field_simp
    ring
  · have hζ₀ : ζ₀ ∈ n69_a_V := by
      have := n69_a_path_slit hη hyp le_rfl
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

end MockTheta.N69
