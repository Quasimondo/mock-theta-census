module

public import QSeries.LinearAlgebra.PowerSeriesBits
import Mathlib.Tactic

/-!
# Division by `1 + X^i` of bit-packed power series over `𝔽₂`

For the truncated power series over `𝔽₂` packed into natural numbers of `PowerSeriesBits`:
`a/(1 + X^i)` below `X^K` is `Σ_{j ≤ K/i} X^{ij}·a` (`divBin2`, `rep2_divBin`), so that
`1/(−q; q)_n` and series with such denominators reduce modulo `2` by a few shifts and `xor`s.
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Finset PowerSeries

/-- `a/(1 + X^i)` over `𝔽₂` below `X^K`, bit-packed (`i ≥ 1`): `Σ_{j ≤ K/i} X^{ij}·a`. -/
def divBin2 (K i a : ℕ) : ℕ := sum2 (K / i + 1) fun j ↦ shiftMask K (i * j) a

lemma rep2_divBin {K i a : ℕ} (hi : 0 < i) {P Q : (ZMod 2)⟦X⟧} (ha : Rep2 K a P)
    (hQ : Q * (1 + X ^ i) = P) : Rep2 K (divBin2 K i a) Q := by
  set J := K / i + 1
  have h := rep2_sum K J _ (fun j ↦ X ^ (i * j) * P) fun j _ ↦ rep2_shift ha
  have hJ : K < i * J := by
    have := Nat.lt_div_mul_add (a := K) hi
    simp only [J]; nlinarith
  have hm : (-1 : (ZMod 2)⟦X⟧) = 1 := by
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
      rw [← map_ofNat (C (R := ZMod 2)) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]
    linear_combination -h2
  have e : ∑ j ∈ range J, X ^ (i * j) * P = Q + X ^ (i * J) * Q := by
    have g := mul_neg_geom_sum (-(X : (ZMod 2)⟦X⟧) ^ i) J
    have hx : -(X : (ZMod 2)⟦X⟧) ^ i = X ^ i := by rw [neg_eq_neg_one_mul, hm, one_mul]
    rw [hx, sub_eq_add_neg, hx] at g
    rw [← hQ]
    have : ∀ j, X ^ (i * j) * (Q * (1 + X ^ i)) = (X ^ i) ^ j * Q * (1 + X ^ i) := fun j ↦ by
      rw [pow_mul]; ring
    rw [sum_congr rfl fun j _ ↦ this j, ← sum_mul, ← sum_mul, mul_assoc, mul_comm Q,
      ← mul_assoc, mul_comm _ (1 + X ^ i), g, sub_eq_add_neg, neg_eq_neg_one_mul, hm, one_mul,
      pow_mul]
    ring
  refine ⟨h.1, fun k hk ↦ ?_⟩
  rw [divBin2, ← h.2 k hk, e, map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

end QSeries.LinearAlgebra
