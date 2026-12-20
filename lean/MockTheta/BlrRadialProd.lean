module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, radial limits: the products `(Q^n; Q)_∞` over `ℂ`

`bld_pinf Q n = (Qⁿ; Q)_∞ = ∏_{k ≥ 0} (1 − Q^{n+k})` for `‖Q‖ < 1`; the recursion, the bound
`‖(Qⁿ; Q)_∞‖ ≤ exp(1/(1 − ‖Q‖))`, `(Q^N; Q)_∞ → 1`, Euler's sum
`Σ_{r ≥ 0} Q^{ar} (Q^{r+1}; Q)_∞ = (Q; Q)_{a−1}` (by `U_{a+1} = (1 − Q^a) U_a`), and the closed
form of the row sums `ρ_a = Σ_{b ≥ 1} Q^{ab} (Q^{a+b+δ}; Q)_∞` (paper (8.2), v250 Theorem 275 (1)).
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- `(Qⁿ; Q)_∞ = ∏_{k ≥ 0} (1 − Q^{n+k})` (a complex number for `‖Q‖ < 1`). -/
noncomputable def bld_pinf (Q : ℂ) (n : ℕ) : ℂ := ∏' k : ℕ, (1 - Q ^ (n + k))

variable {Q : ℂ}

lemma bld_summable_norm (hQ : ‖Q‖ < 1) (n : ℕ) : Summable fun k : ℕ ↦ ‖Q ^ (n + k)‖ := by
  simp_rw [norm_pow, pow_add]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left _

lemma bld_mult (hQ : ‖Q‖ < 1) (n : ℕ) : Multipliable fun k : ℕ ↦ (1 - Q ^ (n + k)) :=
  multipliable_one_sub_of_summable (bld_summable_norm hQ n)

lemma bld_tendsto_partial (hQ : ‖Q‖ < 1) (n : ℕ) :
    Tendsto (fun N ↦ ∏ k ∈ range N, (1 - Q ^ (n + k))) atTop (𝓝 (bld_pinf Q n)) :=
  (bld_mult hQ n).hasProd.tendsto_prod_nat

lemma bld_pinf_succ (hQ : ‖Q‖ < 1) (n : ℕ) :
    bld_pinf Q n = (1 - Q ^ n) * bld_pinf Q (n + 1) := by
  unfold bld_pinf
  rw [tprod_eq_zero_mul' (f := fun k ↦ 1 - Q ^ (n + k))]
  · simp only [add_zero]
    congr 2
    ext k
    ring_nf
  · have := bld_mult hQ (n + 1)
    refine this.congr fun k ↦ ?_
    ring_nf

lemma bld_pinf_zero (hQ : ‖Q‖ < 1) : bld_pinf Q 0 = 0 := by
  rw [bld_pinf_succ hQ 0]; simp

/-- `‖(Qⁿ; Q)_∞‖ ≤ exp(1/(1 − ‖Q‖))`. -/
lemma bld_norm_pinf_le (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖bld_pinf Q n‖ ≤ Real.exp (1 / (1 - ‖Q‖)) := by
  refine le_of_tendsto (bld_tendsto_partial hQ n).norm (Eventually.of_forall fun N ↦ ?_)
  have hg := summable_geometric_of_lt_one (norm_nonneg Q) hQ
  calc ‖∏ k ∈ range N, (1 - Q ^ (n + k))‖ ≤ ∏ k ∈ range N, ‖1 - Q ^ (n + k)‖ :=
        Finset.norm_prod_le _ _
    _ ≤ ∏ k ∈ range N, Real.exp (‖Q‖ ^ k) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
        calc ‖1 - Q ^ (n + k)‖ ≤ ‖(1 : ℂ)‖ + ‖Q ^ (n + k)‖ := norm_sub_le _ _
          _ ≤ ‖Q‖ ^ k + 1 := by
              rw [norm_one, norm_pow, add_comm, pow_add]
              gcongr
              exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hQ.le)
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (∑ k ∈ range N, ‖Q‖ ^ k) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
        gcongr
        refine (hg.sum_le_tsum _ fun _ _ ↦ by positivity).trans ?_
        rw [tsum_geometric_of_lt_one (norm_nonneg Q) hQ, one_div]

/-- `(Q^N; Q)_∞ → 1` as `N → ∞`. -/
lemma bld_tendsto_pinf_one (hQ : ‖Q‖ < 1) :
    Tendsto (fun N ↦ bld_pinf Q N) atTop (𝓝 1) := by
  have h := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := atTop)
    (f := fun N k ↦ -Q ^ (N + k)) (g := fun _ ↦ (0 : ℂ))
    (summable_geometric_of_lt_one (norm_nonneg Q) hQ) (fun k ↦ ?_) ?_
  · simpa [bld_pinf, sub_eq_add_neg] using h
  · have : Tendsto (fun N : ℕ ↦ Q ^ N * Q ^ k) atTop (𝓝 (0 * Q ^ k)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const _
    simpa [pow_add] using this.neg
  · refine Eventually.of_forall fun N k ↦ ?_
    rw [norm_neg, norm_pow, pow_add]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hQ.le)

/-! ## Euler's sum `Σ_r Q^{ar} (Q^{r+1}; Q)_∞ = (Q; Q)_{a−1}` -/

/-- `U_a = Σ_{r ≥ 0} Q^{ar} (Q^{r+1}; Q)_∞`. -/
noncomputable def bld_U (Q : ℂ) (a : ℕ) : ℂ := ∑' r : ℕ, Q ^ (a * r) * bld_pinf Q (r + 1)

lemma bld_summable_U (hQ : ‖Q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    Summable fun r : ℕ ↦ Q ^ (a * r) * bld_pinf Q (r + 1) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (Real.exp (1 / (1 - ‖Q‖))))
    fun r ↦ ?_
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (bld_norm_pinf_le hQ _)
    (pow_le_pow_of_le_one (norm_nonneg _) hQ.le (Nat.le_mul_of_pos_left r ha)) (by positivity)
    (by positivity)

lemma bld_U_one (hQ : ‖Q‖ < 1) : bld_U Q 1 = 1 := by
  have hs := bld_summable_U hQ le_rfl
  refine (hs.hasSum_iff_tendsto_nat.mpr ?_).tsum_eq
  have e : ∀ N, ∑ r ∈ range N, Q ^ (1 * r) * bld_pinf Q (r + 1) = bld_pinf Q N := by
    intro N
    have : ∀ r, Q ^ (1 * r) * bld_pinf Q (r + 1) = bld_pinf Q (r + 1) - bld_pinf Q r := by
      intro r; rw [bld_pinf_succ hQ r]; ring
    simp_rw [this, Finset.sum_range_sub, bld_pinf_zero hQ, sub_zero]
  simp_rw [e]
  exact bld_tendsto_pinf_one hQ

lemma bld_U_succ (hQ : ‖Q‖ < 1) {a : ℕ} (ha : 1 ≤ a) :
    bld_U Q (a + 1) = (1 - Q ^ a) * bld_U Q a := by
  have hs := bld_summable_U hQ ha
  have hs1 := bld_summable_U hQ (show 1 ≤ a + 1 by omega)
  -- `U_a − U_{a+1} = Σ_r Q^{ar} (Q^r; Q)_∞ = Q^a U_a`
  have h1 : bld_U Q a - bld_U Q (a + 1) =
      ∑' r : ℕ, Q ^ (a * r) * bld_pinf Q r := by
    rw [bld_U, bld_U, ← hs.tsum_sub hs1]
    congr 1; ext r
    rw [bld_pinf_succ hQ r, add_mul, pow_add, pow_mul]; ring
  have hs2 : Summable fun r : ℕ ↦ Q ^ (a * r) * bld_pinf Q r := by
    rw [← summable_nat_add_iff 1]
    refine (hs.mul_left (Q ^ a)).congr fun r ↦ ?_
    rw [mul_add, pow_add]; ring
  have h2 : ∑' r : ℕ, Q ^ (a * r) * bld_pinf Q r = Q ^ a * bld_U Q a := by
    rw [hs2.tsum_eq_zero_add, bld_pinf_zero hQ, mul_zero, zero_add, bld_U, ← tsum_mul_left]
    congr 1; ext r
    rw [mul_add, pow_add]; ring
  linear_combination -h1 - h2

/-- **Euler's sum**: `Σ_{r ≥ 0} Q^{(i+1)r} (Q^{r+1}; Q)_∞ = (Q; Q)_i`. -/
lemma bld_U_eq (hQ : ‖Q‖ < 1) (i : ℕ) :
    bld_U Q (i + 1) = ∏ k ∈ range i, (1 - Q ^ (k + 1)) := by
  induction i with
  | zero => simpa using bld_U_one hQ
  | succ i ih => rw [bld_U_succ hQ (by omega), ih, prod_range_succ]; ring

/-! ## The row sums -/

/-- The row `a = i + 1` of `T_δ`: `ρ_a = Σ_{b ≥ 1} Q^{ab} (Q^{a+b+δ}; Q)_∞`. -/
noncomputable def bld_row (δ : ℕ) (Q : ℂ) (i : ℕ) : ℂ :=
  ∑' j : ℕ, Q ^ ((i + 1) * (j + 1)) * bld_pinf Q (i + j + 2 + δ)

lemma bld_summable_row (hQ : ‖Q‖ < 1) (δ i : ℕ) :
    Summable fun j : ℕ ↦ Q ^ ((i + 1) * (j + 1)) * bld_pinf Q (i + j + 2 + δ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left (Real.exp (1 / (1 - ‖Q‖))))
    fun j ↦ ?_
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (bld_norm_pinf_le hQ _)
    (pow_le_pow_of_le_one (norm_nonneg _) hQ.le (by nlinarith)) (by positivity) (by positivity)

/-- **The closed form of the rows** (paper (8.2)):
`Q^{a(a−1+δ)} ρ_a = (Q; Q)_{a−1} − Σ_{r=0}^{a−1+δ} Q^{ar} (Q^{r+1}; Q)_∞`, here `a = i + 1`. -/
lemma bld_row_eq (hQ : ‖Q‖ < 1) (δ i : ℕ) :
    Q ^ ((i + 1) * (i + δ)) * bld_row δ Q i = ∏ k ∈ range i, (1 - Q ^ (k + 1)) -
      ∑ r ∈ range (i + 1 + δ), Q ^ ((i + 1) * r) * bld_pinf Q (r + 1) := by
  have hs := bld_summable_U hQ (show 1 ≤ i + 1 by omega)
  rw [← bld_U_eq hQ i, bld_U, ← hs.sum_add_tsum_nat_add (i + 1 + δ), add_sub_cancel_left,
    bld_row, ← tsum_mul_left]
  congr 1; ext j
  rw [← mul_assoc, ← pow_add]
  congr 2 <;> ring

end MockTheta.BlrRadial
