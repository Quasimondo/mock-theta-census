module

public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# Finite-product reversal of `(u; Q)_∞`

For `Q ≠ 0`, `u ≠ 0`, `|Q| < 1` and `k ∈ ℕ`:

* `qPochhammer_mul_qPochhammerInf_inv`: `(u; Q)_k·(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}·(Q/(uQ^k); Q)_∞`;
* `qPochhammerInf_reverse`:
  `(u; Q)_∞·(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}·(uQ^k; Q)_∞·(Q/(uQ^k); Q)_∞`.

The second form moves an argument `u` of modulus `> 1` to `uQ^k` of modulus `≤ 1`; all three
other products then have arguments in the closed unit disc when `|Q| ≤ |uQ^k| ≤ 1`.
-/

@[expose] public section

open Finset

noncomputable section

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {Q : 𝕜}

/-- `(u; Q)_k·(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}·(Q/(uQ^k); Q)_∞`. -/
theorem qPochhammer_mul_qPochhammerInf_inv (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) {u : 𝕜} (hu : u ≠ 0)
    (k : ℕ) : qPochhammer u Q k * qPochhammerInf (Q / u) Q =
      (-u) ^ k * Q ^ (k * (k - 1) / 2) * qPochhammerInf (Q / (u * Q ^ k)) Q := by
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    have hQk : Q ^ k ≠ 0 := pow_ne_zero _ hQ0
    have hstep : qPochhammerInf (Q / (u * Q ^ (k + 1))) Q =
        (1 - Q / (u * Q ^ (k + 1))) * qPochhammerInf (Q / (u * Q ^ k)) Q := by
      rw [qPochhammerInf_eq_one_sub_mul _ hQ]
      congr 2
      rw [pow_succ]; field_simp
    have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [qPochhammer, prod_range_succ, ← qPochhammer, mul_right_comm, ih, hstep, htri, pow_add,
      pow_succ]
    field_simp
    ring

/-- **Finite-product reversal**:
`(u; Q)_∞·(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}·(uQ^k; Q)_∞·(Q/(uQ^k); Q)_∞`. -/
theorem qPochhammerInf_reverse (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) {u : 𝕜} (hu : u ≠ 0) (k : ℕ) :
    qPochhammerInf u Q * qPochhammerInf (Q / u) Q =
      (-u) ^ k * Q ^ (k * (k - 1) / 2) *
        (qPochhammerInf (u * Q ^ k) Q * qPochhammerInf (Q / (u * Q ^ k)) Q) := by
  rw [qPochhammerInf_eq_qPochhammer_mul u hQ k, mul_right_comm,
    qPochhammer_mul_qPochhammerInf_inv hQ hQ0 hu k]
  ring

end QSeries.Analytic
