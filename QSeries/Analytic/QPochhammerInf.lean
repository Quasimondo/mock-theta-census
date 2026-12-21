module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Tactic

/-!
# The infinite `q`-Pochhammer symbol in a complete normed field

For `‖q‖ < 1` in a complete normed field `𝕜` (e.g. `ℂ`), RogersRamanujan's
`qPochhammerInf a q = (a; q)_∞`, defined as a conditionally convergent product, is the
(unconditionally) convergent product `∏_{i ≥ 0} (1 − a qⁱ)`. This file gives the basic analytic
facts about it:

* `qPochhammerInf_eq_tprod`, `hasProd_qPochhammerInf`, `tendsto_qPochhammer_qPochhammerInf`:
  the product converges, also as the limit of the finite symbols `(a; q)_n`;
* `qPochhammerInf_eq_one_sub_mul`, `qPochhammerInf_eq_qPochhammer_mul`: `(a; q)_∞ =
  (1 − a)(aq; q)_∞ = (a; q)_n (aqⁿ; q)_∞`;
* `norm_qPochhammerInf_le`: `‖(a; q)_∞‖ ≤ exp(‖a‖/(1 − ‖q‖))`;
* `tendsto_qPochhammerInf_nhds_zero`: `(a; q)_∞ → 1` as `a → 0`, hence `(aq^N; q)_∞ → 1`;
* `hasSum_pow_mul_qPochhammerInf` (Euler):
  `Σ_{r ≥ 0} q^{(i+1)r} (q^{r+1}; q)_∞ = (q; q)_i`.

Source: `MockTheta/BlrRadialProd.lean` (radial limits of the BLR `k = 1` paper), generalised from
`ℂ` to complete normed fields and restated with RogersRamanujan's symbols.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
lemma summable_norm_mul_pow (a : 𝕜) (hq : ‖q‖ < 1) : Summable fun i : ℕ ↦ ‖a * q ^ i‖ := by
  simp_rw [norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _

/-- `∏_{i ≥ 0} (1 − a qⁱ)` converges (unconditionally) for `‖q‖ < 1`. -/
theorem multipliable_qPochhammerInf (a : 𝕜) (hq : ‖q‖ < 1) :
    Multipliable fun i : ℕ ↦ 1 - a * q ^ i :=
  multipliable_one_sub_of_summable (summable_norm_mul_pow a hq)

/-- `(a; q)_∞ = ∏'_{i ≥ 0} (1 − a qⁱ)` for `‖q‖ < 1`. -/
theorem qPochhammerInf_eq_tprod (a : 𝕜) (hq : ‖q‖ < 1) :
    qPochhammerInf a q = ∏' i : ℕ, (1 - a * q ^ i) :=
  tprod_eq_of_multipliable_unconditional (multipliable_qPochhammerInf a hq)

theorem hasProd_qPochhammerInf (a : 𝕜) (hq : ‖q‖ < 1) :
    HasProd (fun i : ℕ ↦ 1 - a * q ^ i) (qPochhammerInf a q) := by
  rw [qPochhammerInf_eq_tprod a hq]; exact (multipliable_qPochhammerInf a hq).hasProd

/-- `(a; q)_n → (a; q)_∞`. -/
theorem tendsto_qPochhammer_qPochhammerInf (a : 𝕜) (hq : ‖q‖ < 1) :
    Tendsto (fun n ↦ qPochhammer a q n) atTop (𝓝 (qPochhammerInf a q)) :=
  (hasProd_qPochhammerInf a hq).tendsto_prod_nat

/-- `(a; q)_∞ = (1 − a)(aq; q)_∞`. -/
theorem qPochhammerInf_eq_one_sub_mul (a : 𝕜) (hq : ‖q‖ < 1) :
    qPochhammerInf a q = (1 - a) * qPochhammerInf (a * q) q := by
  rw [qPochhammerInf_eq_tprod a hq, qPochhammerInf_eq_tprod _ hq,
    tprod_eq_zero_mul' (f := fun i : ℕ ↦ 1 - a * q ^ i)]
  · simp only [pow_zero, mul_one]
    congr 2; ext i; ring
  · exact (multipliable_qPochhammerInf (a * q) hq).congr fun i ↦ by ring

/-- `(a; q)_∞ = (a; q)_n (aqⁿ; q)_∞`. -/
theorem qPochhammerInf_eq_qPochhammer_mul (a : 𝕜) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf a q = qPochhammer a q n * qPochhammerInf (a * q ^ n) q := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [ih, qPochhammerInf_eq_one_sub_mul (a * q ^ n) hq,
      show a * q ^ n * q = a * q ^ (n + 1) by ring]
    simp only [qPochhammer, prod_range_succ]
    ring

/-- `(1; q)_∞ = 0`. -/
theorem qPochhammerInf_one (hq : ‖q‖ < 1) : qPochhammerInf (1 : 𝕜) q = 0 := by
  rw [qPochhammerInf_eq_one_sub_mul 1 hq, sub_self, zero_mul]

/-- `‖(a; q)_∞‖ ≤ exp(‖a‖/(1 − ‖q‖))`. -/
theorem norm_qPochhammerInf_le (a : 𝕜) (hq : ‖q‖ < 1) :
    ‖qPochhammerInf a q‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  refine le_of_tendsto (tendsto_qPochhammer_qPochhammerInf a hq).norm
    (Eventually.of_forall fun N ↦ ?_)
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

/-- `(a; q)_∞ → 1` as `a → 0`. -/
theorem tendsto_qPochhammerInf_nhds_zero (hq : ‖q‖ < 1) :
    Tendsto (fun a ↦ qPochhammerInf a q) (𝓝 0) (𝓝 1) := by
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 (0 : 𝕜))
    (f := fun a k ↦ -(a * q ^ k)) (g := fun _ ↦ (0 : 𝕜))
    (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun k ↦ ?_) ?_
  · simp only [add_zero, tprod_one] at h
    refine h.congr fun a ↦ ?_
    rw [qPochhammerInf_eq_tprod a hq]
    simp only [sub_eq_add_neg]
  · have : Tendsto (fun a : 𝕜 ↦ -(a * q ^ k)) (𝓝 0) (𝓝 (-(0 * q ^ k))) :=
      (tendsto_id.mul_const _).neg
    simpa using this
  · filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) one_pos] with a ha k
    rw [Metric.mem_closedBall, dist_zero_right] at ha
    rw [norm_neg, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) ha

/-- `(aq^N; q)_∞ → 1` as `N → ∞`. -/
theorem tendsto_qPochhammerInf_mul_pow (a : 𝕜) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ ↦ qPochhammerInf (a * q ^ N) q) atTop (𝓝 1) :=
  (tendsto_qPochhammerInf_nhds_zero hq).comp (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul a)

/-! ## The tails `(qⁿ; q)_∞` -/

omit [CompleteSpace 𝕜] in
lemma summable_norm_pow_add (hq : ‖q‖ < 1) (n : ℕ) : Summable fun k : ℕ ↦ ‖q ^ (n + k)‖ :=
  (summable_norm_mul_pow (q ^ n) hq).congr fun k ↦ by rw [pow_add]

lemma multipliable_one_sub_pow_add (hq : ‖q‖ < 1) (n : ℕ) :
    Multipliable fun k : ℕ ↦ 1 - q ^ (n + k) :=
  multipliable_one_sub_of_summable (summable_norm_pow_add hq n)

/-- `(qⁿ; q)_∞ = ∏'_{k ≥ 0} (1 − q^{n+k})`. -/
theorem qPochhammerInf_pow_eq_tprod (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf (q ^ n) q = ∏' k : ℕ, (1 - q ^ (n + k)) := by
  rw [qPochhammerInf_eq_tprod _ hq]; simp_rw [pow_add]

/-- `(qⁿ; q)_∞ = (1 − qⁿ)(q^{n+1}; q)_∞`. -/
theorem qPochhammerInf_pow_eq (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInf (q ^ n) q = (1 - q ^ n) * qPochhammerInf (q ^ (n + 1)) q := by
  rw [qPochhammerInf_eq_one_sub_mul _ hq, ← pow_succ]

/-- `‖(qⁿ; q)_∞‖ ≤ exp(1/(1 − ‖q‖))`. -/
theorem norm_qPochhammerInf_pow_le (hq : ‖q‖ < 1) (n : ℕ) :
    ‖qPochhammerInf (q ^ n) q‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
  refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
  have : 0 < 1 - ‖q‖ := by linarith
  gcongr
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le

/-! ## Euler's sum -/

private lemma summable_euler (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    Summable fun r : ℕ ↦ q ^ (a * r) * qPochhammerInf (q ^ (r + 1)) q := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (Real.exp (1 / (1 - ‖q‖))))
    fun r ↦ ?_
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (norm_qPochhammerInf_pow_le hq _)
    (pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_mul_of_pos_left r ha)) (by positivity)
    (by positivity)

private lemma euler_one (hq : ‖q‖ < 1) :
    ∑' r : ℕ, q ^ (1 * r) * qPochhammerInf (q ^ (r + 1)) q = 1 := by
  have hs := summable_euler hq le_rfl
  refine (hs.hasSum_iff_tendsto_nat.mpr ?_).tsum_eq
  have e : ∀ N, ∑ r ∈ range N, q ^ (1 * r) * qPochhammerInf (q ^ (r + 1)) q =
      qPochhammerInf (q ^ N) q - qPochhammerInf (q ^ 0) q := by
    intro N
    have : ∀ r, q ^ (1 * r) * qPochhammerInf (q ^ (r + 1)) q =
        qPochhammerInf (q ^ (r + 1)) q - qPochhammerInf (q ^ r) q := by
      intro r; rw [qPochhammerInf_pow_eq hq r]; ring
    rw [Finset.sum_congr rfl fun r _ ↦ this r]
    exact Finset.sum_range_sub (fun r ↦ qPochhammerInf (q ^ r) q) N
  simp_rw [e, pow_zero, qPochhammerInf_one hq, sub_zero]
  simpa using tendsto_qPochhammerInf_mul_pow (1 : 𝕜) hq

private lemma euler_succ (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    ∑' r : ℕ, q ^ ((a + 1) * r) * qPochhammerInf (q ^ (r + 1)) q =
      (1 - q ^ a) * ∑' r : ℕ, q ^ (a * r) * qPochhammerInf (q ^ (r + 1)) q := by
  set U : ℕ → 𝕜 := fun a ↦ ∑' r : ℕ, q ^ (a * r) * qPochhammerInf (q ^ (r + 1)) q
  have hs := summable_euler hq ha
  have hs1 := summable_euler hq (show 1 ≤ a + 1 by omega)
  have h1 : U a - U (a + 1) = ∑' r : ℕ, q ^ (a * r) * qPochhammerInf (q ^ r) q := by
    simp only [U]
    rw [← hs.tsum_sub hs1]
    congr 1; ext r
    rw [qPochhammerInf_pow_eq hq r, add_mul, pow_add, pow_mul]; ring
  have hs2 : Summable fun r : ℕ ↦ q ^ (a * r) * qPochhammerInf (q ^ r) q := by
    rw [← summable_nat_add_iff 1]
    refine (hs.mul_left (q ^ a)).congr fun r ↦ ?_
    rw [mul_add, pow_add]; ring
  have h2 : ∑' r : ℕ, q ^ (a * r) * qPochhammerInf (q ^ r) q = q ^ a * U a := by
    rw [hs2.tsum_eq_zero_add, pow_zero, qPochhammerInf_one hq, mul_zero, zero_add, ← tsum_mul_left]
    congr 1; ext r
    rw [mul_add, pow_add]; ring
  change U (a + 1) = (1 - q ^ a) * U a
  linear_combination -h1 - h2

/-- **Euler's sum**: `Σ_{r ≥ 0} q^{(i+1)r} (q^{r+1}; q)_∞ = (q; q)_i` for `‖q‖ < 1`. (Equivalently
`Σ_r q^{(i+1)r}/(q; q)_r = 1/(q^{i+1}; q)_∞`, Euler's identity, multiplied by `(q; q)_∞`.) -/
theorem hasSum_pow_mul_qPochhammerInf (hq : ‖q‖ < 1) (i : ℕ) :
    HasSum (fun r : ℕ ↦ q ^ ((i + 1) * r) * qPochhammerInf (q ^ (r + 1)) q)
      (qPochhammer q q i) := by
  have hs := (summable_euler hq (show 1 ≤ i + 1 by omega)).hasSum
  convert hs using 1
  induction i with
  | zero => rw [euler_one hq]; simp [qPochhammer]
  | succ i ih =>
    rw [euler_succ hq (by omega), ← ih (summable_euler hq (by omega)).hasSum]
    simp only [qPochhammer, prod_range_succ]
    ring

end QSeries.Analytic
