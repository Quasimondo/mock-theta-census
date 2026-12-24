module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Elementary bounds for factorial (Gevrey) remainder estimates

* `summable_natCast_pow_mul_geometric`, `tsum_natCast_pow_mul_geometric_le`: for `0 ≤ r < 1`,
  `Σ_{n≥0} nᴷ·rⁿ` converges and is at most `K!/(1 − r)^{K+1}` (via `nᴷ ≤ (n+1)⋯(n+K)`);
* `exp_neg_div_le_factorial_mul_pow`: `e^{−a/x} ≤ K!·(x/a)ᴷ` for `a, x > 0`;
* `norm_sub_sum_range_le_of_geom`: if `Σ fₖ = s` and `‖fₖ‖ ≤ C·rᵏ` with `0 ≤ r < 1`, then
  `‖s − Σ_{k<K} fₖ‖ ≤ C·rᴷ/(1 − r)`;
* `sum_range_pow_le_of_le`: for `0 < u₀ < 1` and `u ≥ u₀`, `Σ_{k<K} uᵏ ≤ (u/u₀)ᴷ/(1 − u₀)`.
-/

@[expose] public section

namespace QSeries.Analytic

open Nat

/-- `Σ nᴷ·rⁿ` converges for `0 ≤ r < 1`. -/
theorem summable_natCast_pow_mul_geometric (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ K * r ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one K
    (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr)

/-- `Σ_{n≥0} nᴷ·rⁿ ≤ K!/(1 − r)^{K+1}` for `0 ≤ r < 1`. -/
theorem tsum_natCast_pow_mul_geometric_le (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    ∑' n : ℕ, (n : ℝ) ^ K * r ^ n ≤ K ! / (1 - r) ^ (K + 1) := by
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one K hr'
  have h2 := hs.mul_left (K ! : ℝ)
  rw [show (K ! : ℝ) / (1 - r) ^ (K + 1) = K ! * (1 / (1 - r) ^ (K + 1)) by ring,
    ← h2.tsum_eq]
  refine (summable_natCast_pow_mul_geometric K hr0 hr).tsum_le_tsum (fun n ↦ ?_) h2.summable
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  have h := Nat.pow_succ_le_ascFactorial (n + 1) K
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  exact_mod_cast h.trans' (Nat.pow_le_pow_left (Nat.le_succ n) K)

/-- `e^{−a/x} ≤ K!·(x/a)ᴷ` for `a, x > 0`. -/
theorem exp_neg_div_le_factorial_mul_pow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (K : ℕ) :
    Real.exp (-(a / x)) ≤ K ! * (x / a) ^ K := by
  have h := Real.pow_div_factorial_le_exp (x := a / x) (le_of_lt (div_pos ha hx)) K
  have hK : (0 : ℝ) < K ! := by exact_mod_cast K.factorial_pos
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hK] at h
  calc (1 : ℝ) = (a / x) ^ K * (x / a) ^ K := by
        rw [← mul_pow, div_mul_div_cancel₀ hx.ne', div_self ha.ne', one_pow]
    _ ≤ Real.exp (a / x) * K ! * (x / a) ^ K :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- Geometric tail: `Σ fₖ = s`, `‖fₖ‖ ≤ C·rᵏ`, `0 ≤ r < 1` give
`‖s − Σ_{k<K} fₖ‖ ≤ C·rᴷ/(1 − r)`. -/
theorem norm_sub_sum_range_le_of_geom {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {s : E} (hs : HasSum f s) {C r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hf : ∀ k, ‖f k‖ ≤ C * r ^ k) (K : ℕ) :
    ‖s - ∑ k ∈ Finset.range K, f k‖ ≤ C * r ^ K / (1 - r) := by
  have ht := (hasSum_nat_add_iff' K).2 hs
  have hg : HasSum (fun k ↦ C * r ^ K * r ^ k) (C * r ^ K * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr).mul_left _
  rw [div_eq_mul_inv, ← ht.tsum_eq]
  refine tsum_of_norm_bounded hg fun k ↦ ?_
  rw [mul_assoc, ← pow_add, add_comm K k]
  exact hf _

/-- `Σ_{k<K} uᵏ ≤ (u/u₀)ᴷ/(1 − u₀)` for `0 < u₀ < 1`, `u₀ ≤ u`. -/
theorem sum_range_pow_le_of_le {u u₀ : ℝ} (h0 : 0 < u₀) (h1 : u₀ < 1) (hu : u₀ ≤ u) (K : ℕ) :
    ∑ k ∈ Finset.range K, u ^ k ≤ (u / u₀) ^ K / (1 - u₀) := by
  have hq : 1 ≤ u / u₀ := by rw [le_div_iff₀ h0]; linarith
  calc ∑ k ∈ Finset.range K, u ^ k = ∑ k ∈ Finset.range K, (u / u₀) ^ k * u₀ ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_pow, div_mul_cancel₀ _ h0.ne']
    _ ≤ ∑ k ∈ Finset.range K, (u / u₀) ^ K * u₀ ^ k := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le k)
        exact pow_le_pow_right₀ hq (Finset.mem_range.1 hk).le
    _ = (u / u₀) ^ K * ∑ k ∈ Finset.range K, u₀ ^ k := by rw [Finset.mul_sum]
    _ ≤ (u / u₀) ^ K * (1 - u₀)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ (fun k _ ↦ pow_nonneg h0.le k)
          |>.trans (tsum_geometric_of_lt_one h0.le h1).le
    _ = _ := (div_eq_mul_inv _ _).symm

end QSeries.Analytic
