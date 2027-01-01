module

public import MockTheta.Theorem217
import Mathlib.Tactic

/-!
# v206 Observation M83 (Theorem 217 of v207, second form)

`N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}` equals
`½·[Σ_{|j|>3|n|} + ½·Σ_{|j|=3|n|, n≠0}] (−1)^{n+j+1}Q^{j²−3n²}`; `V207.theorem217_second` states
it with the weights `2, 1, 0` (`wCone`) and the sum `4N₃`.
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.DiscreteTopology

namespace MockTheta.N75

open MockTheta.V207

variable {K : Type*} [Field K]

/-- **Observation M83** (v206): with `N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}`,
`N₃(Q) = ½·[Σ_{|j|>3|n|} + ½·Σ_{|j|=3|n|, n≠0}] (−1)^{n+j+1}·Q^{j²−3n²}` over `(n, j) ∈ ℤ²`.

Scope: in `K⟦Q⟧` (`Q = X`) for a field `K` with `2 ≠ 0`; `N₃` is `V207.N3`, and the summand at
`(n, j)` is `¼·coneN(n, j)`, i.e. `½` resp. `¼` times `(−1)^{n+j+1}Q^{j²−3n²}` inside the cone
resp. on its edge (`wCone = 2, 1, 0`); the sum is a `HasSum` in the `X`-adic topology. The
illustrative expansion `Q − Q⁴ − Q⁶ + …` and the commentary are not formalised. Proof: the second
form of Theorem 217 of v207.
[formalises: v206 Observation M83] -/
theorem n75_c1_obsM83 (h2 : (2 : K) ≠ 0) :
    HasSum (fun p : ℤ × ℤ ↦ (1 / 4 : K) • coneN (K := K) p) (N3 (K := K)) := by
  have h := (theorem217_second (K := K)).const_smul (1 / 4 : K)
  convert h using 1
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  rw [show (4 : K⟦X⟧) * N3 = (4 : K) • N3 by
    rw [Algebra.smul_def, map_ofNat], smul_smul,
    one_div, inv_mul_cancel₀ h4, one_smul]

end MockTheta.N75
