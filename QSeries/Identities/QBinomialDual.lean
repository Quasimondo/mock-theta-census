module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The q-binomial theorem with separated denominators

Over a field `F` with `(q; q)_k ≠ 0` for all `k`:

* `QBinomialDual.sum_div_poch`: `Σ_{d≤M} (−z)^d q^{C(d,2)}/((q)_d(q)_{M−d}) = (z; q)_M/(q)_M`
  (the q-binomial theorem divided by `(q)_M`), the identity (3.16)/(3.17) of Hikami–Lovejoy;
* `QBinomialDual.poch_div_poch`: `(q^{T}; q)_M/(q)_M = [M + T − 1; M]_q` for `T ≥ 1`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities.QBinomialDual

variable {F : Type*} [Field F]

/-- The q-binomial theorem with separated denominators:
`Σ_{d≤M} (−z)^d q^{C(d,2)}/((q)_d(q)_{M−d}) = (z; q)_M/(q)_M`. -/
theorem sum_div_poch {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (z : F) (M : ℕ) :
    ∑ d ∈ range (M + 1), (-z) ^ d * q ^ d.choose 2 / ((q; q)_d * (q; q)_(M - d)) =
      (z; q)_M / (q; q)_M := by
  rw [qPochhammer_eq_sum_qChoose, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdM : d ≤ M := by have := mem_range.1 hd; omega
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hdM
  have h1 := hq d
  have h2 := hq (M - d)
  have h3 := hq M
  rw [div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination -((-z) ^ d * q ^ d.choose 2) * h

/-- `(q^T; q)_M/(q)_M = [M + T − 1; M]_q` for `T ≥ 1`. -/
theorem poch_div_poch {q : F} (hq : ∀ k, (q; q)_k ≠ 0) (T M : ℕ) (hT : 1 ≤ T) :
    (q ^ T; q)_M / (q; q)_M = qChoose q (M + T - 1) M := by
  have h := qChoose_eq_bInv_qPochhammer_mul_qPochhammer (q := q) (n := M + T - 1) (k := M)
    (by omega) (isUnit_iff_ne_zero.2 (hq M)) (isUnit_iff_ne_zero.2 (hq _))
  rw [h, show M + T - 1 - M + 1 = T by omega,
    (isUnit_iff_ne_zero.2 (hq M)).bInv_eq_inv_unit]
  simp [div_eq_inv_mul]

end QSeries.Identities.QBinomialDual
