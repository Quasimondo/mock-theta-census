module

public import MockTheta.N24Defs
public import MockTheta.N21CSeries
public import QSeries.Analytic.EvenOddParts
import Mathlib.Tactic

/-!
# v6 §1: the series `N₀, N₁, X, Y, E±, E±′` as values of `H`

Notation of `MockTheta.N21Defs`, `MockTheta.N24Defs`: `Im x > 0`, `q = e(x)`, `p = e(−1/(2x))`,
`H(y; q) = Σ_m y^m q^{m²/4}/(q; q)_m` (`n21_H x`), `H_e`, `H_o` its even and odd parts in `y`
(`n21_He`, `n21_Ho`), `H(·; p²)` is `n21_H (−1/x)`. The statements of v6 §1:

* `n24_He_I`, `n24_Ho_I`: `X` and `i·q^{1/4}·N₁` are the even and odd parts of `H(i; q)`;
* `n24_He_Iq`, `n24_Ho_Iq`: `N₀` and `i·q^{−1/4}·Y` are the even and odd parts of
  `H(i·q^{1/2}; q)`;
* `n24_Hd_neg_one`, `n24_Hd_one`, `n24_Hd_neg_three`, `n24_Hd_three`:
  `E₊(p) = H(−Q^{1/4}; Q)`, `E₊′(p) = H(Q^{1/4}; Q)`, `E₋(p) = H(−Q^{3/4}; Q)`,
  `E₋′(p) = H(Q^{3/4}; Q)` at `Q = p²`, with `Q^{1/4} = p^{1/2} = e(−1/(4x))`.

The even and odd parts are sums over the even and odd `m` (`n24_He_eq`, `n24_Ho_eq`, by
`QSeries.Analytic.two_mul_tsum_even`, `two_mul_tsum_odd`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N24

open MockTheta.N21 MockTheta.Z9 QSeries.Modular QSeries.Analytic

variable {x : ℂ}

/-! ### The even and odd parts of `H(y; q)` -/

lemma n24_H_neg (hx : 0 < x.im) (y : ℂ) :
    n21_H x (-y) =
      ∑' m : ℕ, (-1 : ℂ) ^ m * (y ^ m * qOf (m ^ 2 * x / 4) / (qOf x; qOf x)_m) := by
  rw [← (n21_c_hasSum_H hx (-y)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [neg_pow y]; ring

/-- `H_e(y; q) = Σ_n y^{2n}q^{n²}/(q; q)_{2n}`. -/
lemma n24_He_eq (hx : 0 < x.im) (y : ℂ) :
    n21_He x y = ∑' n : ℕ, (y ^ 2) ^ n * qOf x ^ (n ^ 2) / (qOf x; qOf x)_(2 * n) := by
  have h := two_mul_tsum_even (n21_c_hasSum_H hx y).summable
  rw [(n21_c_hasSum_H hx y).tsum_eq, ← n24_H_neg hx] at h
  rw [n21_He, ← h, mul_div_cancel_left₀ _ two_ne_zero]
  refine tsum_congr fun n ↦ ?_
  have e : qOf (((2 * n : ℕ) : ℂ) ^ 2 * x / 4) = qOf x ^ (n ^ 2) := by
    rw [qOf_pow]; congr 1; push_cast; ring
  rw [e, pow_mul]

/-- `H_o(y; q) = y·q^{1/4}·Σ_n y^{2n}q^{n²+n}/(q; q)_{2n+1}`. -/
lemma n24_Ho_eq (hx : 0 < x.im) (y : ℂ) :
    n21_Ho x y = y * qOf (x / 4) *
      ∑' n : ℕ, (y ^ 2) ^ n * qOf x ^ (n ^ 2 + n) / (qOf x; qOf x)_(2 * n + 1) := by
  have h := two_mul_tsum_odd (n21_c_hasSum_H hx y).summable
  rw [(n21_c_hasSum_H hx y).tsum_eq, ← n24_H_neg hx] at h
  rw [n21_Ho, ← h, mul_div_cancel_left₀ _ two_ne_zero, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have e : qOf (((2 * n + 1 : ℕ) : ℂ) ^ 2 * x / 4) = qOf (x / 4) * qOf x ^ (n ^ 2 + n) := by
    rw [qOf_pow, ← qOf_add]; congr 1; push_cast; ring
  rw [e, pow_succ, pow_mul]
  ring

/-- `H_e(−y) = H_e(y)`. -/
lemma n24_He_neg (x y : ℂ) : n21_He x (-y) = n21_He x y := by
  rw [n21_He, n21_He, neg_neg, add_comm]

/-- `H_o(−y) = −H_o(y)`. -/
lemma n24_Ho_neg (x y : ℂ) : n21_Ho x (-y) = -n21_Ho x y := by
  rw [n21_Ho, n21_Ho, neg_neg]; ring

/-- `X(q)` is the even part of `H(i; q)` (v6 §1). -/
theorem n24_He_I (hx : 0 < x.im) : n21_He x I = n24_X (qOf x) := by
  rw [n24_He_eq hx, n24_X, I_sq]

/-- `i·q^{1/4}·N₁(q)` is the odd part of `H(i; q)` (v6 §1). -/
theorem n24_Ho_I (hx : 0 < x.im) : n21_Ho x I = I * qOf (x / 4) * n24_N1 (qOf x) := by
  rw [n24_Ho_eq hx, n24_N1, I_sq]

lemma n24_qOf_half_sq (x : ℂ) : qOf (x / 2) ^ 2 = qOf x := by
  rw [qOf_pow]; congr 1; push_cast; ring

/-- `N₀(q)` is the even part of `H(i·q^{1/2}; q)` (v6 §1). -/
theorem n24_He_Iq (hx : 0 < x.im) : n21_He x (I * qOf (x / 2)) = n24_N0 (qOf x) := by
  rw [n24_He_eq hx, n24_N0, mul_pow, I_sq, n24_qOf_half_sq]
  refine tsum_congr fun n ↦ ?_
  rw [neg_one_mul, neg_pow, pow_add]
  ring

/-- `i·q^{−1/4}·Y(q)` is the odd part of `H(i·q^{1/2}; q)` (v6 §1). -/
theorem n24_Ho_Iq (hx : 0 < x.im) :
    n21_Ho x (I * qOf (x / 2)) = I * qOf (-x / 4) * n24_Y (qOf x) := by
  have e : qOf (x / 2) * qOf (x / 4) = qOf (-x / 4) * qOf x := by
    rw [← qOf_add, ← qOf_add]; congr 1; ring
  rw [n24_Ho_eq hx, n24_Y, mul_pow, I_sq, n24_qOf_half_sq, mul_assoc I, e, ← mul_assoc,
    mul_assoc (I * qOf (-x / 4)), ← tsum_mul_left (a := qOf x)]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [neg_one_mul, neg_pow]
  ring

/-! ### The dual side: `E±`, `E±′` as values of `H(·; p²)` -/

lemma n24_p_eq_sq (x : ℂ) : n21_p x = qOf (-1 / x / 4) ^ 2 := by
  rw [n21_p, qOf_pow]; congr 1; push_cast; ring

lemma n24_qt_eq_sq (x : ℂ) : qOf (-1 / x) = n21_p x ^ 2 := by
  rw [n21_p, qOf_pow]; congr 1; push_cast; ring

/-- The term of `H(ε·Q^{j/4}; Q)`, `Q = p²`: `ε^m p^{m(m+j)/2}/(p²; p²)_m` (`j` odd). -/
lemma n24_Hd_term (x ε : ℂ) {j : ℕ} (hj : Odd j) (m : ℕ) :
    (ε * qOf (-1 / x / 4) ^ j) ^ m * qOf (m ^ 2 * (-1 / x) / 4) /
        (qOf (-1 / x); qOf (-1 / x))_m =
      ε ^ m * n21_p x ^ (m * (m + j) / 2) / (n21_p x ^ 2; n21_p x ^ 2)_m := by
  have he : Even (m * (m + j)) := by
    rcases Nat.even_or_odd m with h | h
    · exact h.mul_right _
    · exact (h.add_odd hj).mul_left _
  have e1 : qOf (m ^ 2 * (-1 / x) / 4) = qOf (-1 / x / 4) ^ (m ^ 2) := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have e2 : n21_p x ^ (m * (m + j) / 2) = qOf (-1 / x / 4) ^ (m * (m + j)) := by
    rw [n24_p_eq_sq, ← pow_mul, Nat.two_mul_div_two_of_even he]
  rw [e1, e2, n24_qt_eq_sq, mul_pow, ← pow_mul]
  ring

/-- `E₊(p) = H(−Q^{1/4}; Q)`, `Q = p²` (v6 §1). -/
theorem n24_Hd_neg_one (x : ℂ) : n21_H (-1 / x) (-qOf (-1 / x / 4)) = n24_Ep (n21_p x) := by
  rw [n21_H, n24_Ep]
  refine tsum_congr fun m ↦ ?_
  have h := n24_Hd_term x (-1) odd_one m
  rwa [pow_one, neg_one_mul] at h

/-- `E₊′(p) = H(Q^{1/4}; Q)`, `Q = p²` (v6 §1). -/
theorem n24_Hd_one (x : ℂ) : n21_H (-1 / x) (qOf (-1 / x / 4)) = n24_Epc (n21_p x) := by
  rw [n21_H, n24_Epc]
  refine tsum_congr fun m ↦ ?_
  have h := n24_Hd_term x 1 odd_one m
  rwa [pow_one, one_mul, one_pow, one_mul] at h

/-- `E₋(p) = H(−Q^{3/4}; Q)`, `Q = p²` (v6 §1). -/
theorem n24_Hd_neg_three (x : ℂ) :
    n21_H (-1 / x) (-qOf (-1 / x / 4) ^ 3) = n24_Em (n21_p x) := by
  rw [n21_H, n24_Em]
  refine tsum_congr fun m ↦ ?_
  have h := n24_Hd_term x (-1) (by decide : Odd 3) m
  rwa [neg_one_mul] at h

/-- `E₋′(p) = H(Q^{3/4}; Q)`, `Q = p²` (v6 §1). -/
theorem n24_Hd_three (x : ℂ) :
    n21_H (-1 / x) (qOf (-1 / x / 4) ^ 3) = n24_Emc (n21_p x) := by
  rw [n21_H, n24_Emc]
  refine tsum_congr fun m ↦ ?_
  have h := n24_Hd_term x 1 (by decide : Odd 3) m
  rwa [one_mul, one_pow, one_mul] at h

end MockTheta.N24
