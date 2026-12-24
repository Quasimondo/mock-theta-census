module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The generating series of the multisets on `c` consecutive positions

In any commutative ring `R`, with the Gaussian binomials `qChoose q n i` of RogersRamanujan:

* `qMultichoose q c j = [j + c − 1; j]_q` (for `c = 0`: `1` if `j = 0`, else `0`), the sum of
  `q^{p₁+⋯+p_j}` over the multisets `p₁ ≤ ⋯ ≤ p_j` of size `j` from `{0, …, c − 1}`;
* `multisetSeries q c = Σ_j [j + c − 1; j]_q zʲ` in `R⟦z⟧`, the expansion of
  `1/((1 − z)(1 − zq)⋯(1 − zq^{c−1}))`, stated here without inverses as the recurrence
  `(1 − z)·G_{c+1}(z) = G_c(qz)` (`one_sub_X_mul_multisetSeries`) with `G_0 = 1`
  (`multisetSeries_zero`).

Reference: G. E. Andrews, *The Theory of Partitions*, Theorem 3.3 (the q-binomial series).

Not covered here: the product form with inverses in `R⟦z⟧`.
-/

@[expose] public section

open PowerSeries

namespace QSeries.Identities

variable {R : Type*} [CommRing R]

/-- `[j + c − 1; j]_q`: the generating function by the sum of the multisets of size `j` from `c`
consecutive positions `0, …, c − 1`; for `c = 0` it is `1` if `j = 0` and `0` otherwise. -/
def qMultichoose (q : R) : ℕ → ℕ → R
  | 0, j => if j = 0 then 1 else 0
  | c + 1, j => qChoose q (j + c) j

/-- `[0 + c − 1; 0]_q = 1` for every `c`. -/
@[simp]
theorem qMultichoose_zero_right (q : R) (c : ℕ) : qMultichoose q c 0 = 1 := by
  cases c <;> simp [qMultichoose]

/-- `[j + c; j]_q` as a Gaussian binomial. -/
theorem qMultichoose_succ (q : R) (c j : ℕ) : qMultichoose q (c + 1) j = qChoose q (j + c) j :=
  rfl

/-- The Pascal rule `M_{c+1}(j + 1) = M_{c+1}(j) + q^{j+1}·M_c(j + 1)` for
`M_c(j) = [j + c − 1; j]_q`: a multiset on `{0, …, c}` either contains `0` or is a shifted
multiset on `c` positions. -/
theorem qMultichoose_succ_succ (q : R) (c j : ℕ) :
    qMultichoose q (c + 1) (j + 1) =
      qMultichoose q (c + 1) j + q ^ (j + 1) * qMultichoose q c (j + 1) := by
  cases c with
  | zero => simp [qMultichoose]
  | succ c =>
    simp only [qMultichoose]
    rw [show j + 1 + (c + 1) = (j + 1 + c) + 1 by ring, qChoose_succ_succ,
      show j + (c + 1) = j + 1 + c by ring]

/-- `G_c(z) = Σ_j [j + c − 1; j]_q zʲ`, the generating series of the multisets on `c` consecutive
positions by size and sum. -/
noncomputable def multisetSeries (q : R) (c : ℕ) : R⟦X⟧ := PowerSeries.mk (qMultichoose q c)

/-- `G_0 = 1`. -/
theorem multisetSeries_zero (q : R) : multisetSeries q 0 = 1 := by
  ext j
  simp [multisetSeries, qMultichoose, coeff_one]

/-- The coefficients of `G_c`. -/
@[simp]
theorem coeff_multisetSeries (q : R) (c j : ℕ) :
    coeff j (multisetSeries q c) = qMultichoose q c j := by
  simp [multisetSeries]

/-- **The q-binomial series as a recurrence**: `(1 − z)·G_{c+1}(z) = G_c(qz)`, so that
`G_c(z)·(1 − z)(1 − zq)⋯(1 − zq^{c−1}) = 1`. -/
theorem one_sub_X_mul_multisetSeries (q : R) (c : ℕ) :
    (1 - X) * multisetSeries q (c + 1) = rescale q (multisetSeries q c) := by
  ext j
  rw [sub_mul, one_mul, map_sub, coeff_rescale, coeff_multisetSeries, coeff_multisetSeries]
  cases j with
  | zero => simp
  | succ j =>
    rw [coeff_succ_X_mul, coeff_multisetSeries, qMultichoose_succ_succ]
    ring

end QSeries.Identities
