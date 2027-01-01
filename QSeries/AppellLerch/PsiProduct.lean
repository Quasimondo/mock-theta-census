module

public import QSeries.AppellLerch.Special
public import QSeries.Analytic.EulerSwap
public import QSeries.Analytic.RecurrenceSum
import Mathlib.Tactic

/-!
# Ramanujan's `ψ` as a product

In a complete normed field with `2 ≠ 0`, for `‖q‖ < 1` (Gauss):

* `tsum_psi_eq_qPochhammerInf_div`:
  `ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = (q²; q²)_∞/(q; q²)_∞`,

from `ψ(q) = ½·j(−1; q)` (`hasSum_psi`), `j(−1; q) = 2(−q; q)_∞²(q; q)_∞` and the splittings
`(q; q)_∞ = (q; q²)_∞(q²; q²)_∞`, `(q; q)_∞(−q; q)_∞ = (q²; q²)_∞`. The companion
`θ₄(q) = (q; q)_∞/(−q; q)_∞` is `QSeries.Analytic.theta4_eq_qPochhammerInf_div`.

Source: `MockTheta/N24C.lean` (the constant `κ` of v10 in v12 Theorem C).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Analytic
open scoped QTheory

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

/-- **Gauss**: `ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = (q²; q²)_∞/(q; q²)_∞` for `‖q‖ < 1`. -/
theorem tsum_psi_eq_qPochhammerInf_div (h2 : (2 : 𝕜) ≠ 0) (hq : ‖q‖ < 1) :
    ∑' n : ℕ, q ^ (n * (n + 1) / 2) = (q ^ 2; q ^ 2)_∞ / (q; q ^ 2)_∞ := by
  have hq2 := norm_sq_lt_one hq
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 : ((0 : 𝕜); 0 ^ 2)_∞ = 1 := by
      rw [qPochhammerInf_eq_tprod _ hq2]; simp
    have h1 : ((0 : 𝕜) ^ 2; 0 ^ 2)_∞ = 1 := by
      rw [qPochhammerInf_eq_tprod _ hq2]; simp
    rw [h0, h1, div_one, tsum_eq_single 0 fun n hn ↦ by
      have : n * (n + 1) / 2 ≠ 0 := by
        have : 2 ≤ n * (n + 1) := by nlinarith [Nat.pos_of_ne_zero hn]
        omega
      exact zero_pow this]
    simp
  have hA := qPochhammerInf_self_ne_zero hq
  have hC := qPochhammerInf_self_sq_ne_zero hq
  have e1 := qPochhammerInf_split_sq q hq
  rw [← pow_two] at e1
  have e2 := qPochhammerInf_mul_neg_sq q hq
  have hs : HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2)) (jTheta q (-1) / 2) := by
    refine (hasSum_psi h2 hq0 hq).congr_fun fun n ↦ ?_
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
  have e3 : (-q; q)_∞ * (q; q ^ 2)_∞ = 1 := by
    apply mul_left_cancel₀ hA
    rw [← mul_assoc, e2, mul_one, e1, mul_comm]
  rw [hs.tsum_eq, jTheta_neg_one hq, mul_assoc, mul_div_cancel_left₀ _ h2, eq_div_iff hC, ← e2]
  linear_combination ((-q; q)_∞ * (q; q)_∞) * e3

end QSeries.AppellLerch
