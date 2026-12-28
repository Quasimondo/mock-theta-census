module

public import QSeries.AppellLerch.ALSplitTwo
public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.JThetaDissect
import Mathlib.Tactic

/-!
# The `2`-splitting of an Appell–Lerch sum with `z = −1`

The `2`-splitting `appellLerch_split_two` followed by the change of `z` to `−1`
(`appellLerch_sub`) in each of its four Appell–Lerch sums (Hickerson–Mortenson, Theorem 3.5 for
`n = 2`, with an explicit theta remainder). With `P = q⁴`, `A = −qx²`, `B = −x²/q`,
`w₁ = −qz²`, `w₂ = −q³z²` and the change of `z`
`Δ(x, w) = m(x, P, w) − m(x, P, −1) = −J_P³ j(−w) j(−xw)/(j(−1) j(w) j(−x) j(xw))`
(`alZDelta`, nome `P`):

* `appellLerch_split_two_neg_one`: for `0 < ‖q‖ < 1`, `x, z ≠ 0`, `xz ∉ ±q^ℤ`, `qx², x²/q ∉ P^ℤ`
  and `j(z; q), j(w₁; P), j(w₂; P) ≠ 0`,
  `m(x, q, z) = m(A, P, −1) − (x/q) m(B, P, −1) + D(q, x, z)` with
  `D = [j(w₁; P)(Δ(A, w₁) − (x/q)Δ(B, w₁)) − z j(w₂; P)(Δ(A, w₂) − (x/q)Δ(B, w₂))]/j(z; q)`
  (`alSplitTwoCorr`); the coefficient `j(w₁; P) − z j(w₂; P) = j(z; q)` of the `m(·, P, −1)` is
  the `2`-dissection of `j`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset

noncomputable section

/-- `Δ(x, w) = −J_P³ j(−w; P) j(−xw; P)/(j(−1; P) j(w; P) j(−x; P) j(xw; P))`, the change
`m(x, P, w) − m(x, P, −1)`. -/
def alZDelta (P x w : ℂ) : ℂ :=
  -(qPochhammerInf P P ^ 3 * jTheta P (-w) * jTheta P (-(x * w))) /
    (jTheta P (-1) * jTheta P w * jTheta P (-x) * jTheta P (x * w))

/-- The theta remainder `D(q, x, z)` of the `2`-splitting with `z = −1`. -/
def alSplitTwoCorr (q x z : ℂ) : ℂ :=
  (jTheta (q ^ 4) (-q * z ^ 2) * (alZDelta (q ^ 4) (-q * x ^ 2) (-q * z ^ 2) -
      x / q * alZDelta (q ^ 4) (-x ^ 2 / q) (-q * z ^ 2)) -
    z * jTheta (q ^ 4) (-q ^ 3 * z ^ 2) * (alZDelta (q ^ 4) (-q * x ^ 2) (-q ^ 3 * z ^ 2) -
      x / q * alZDelta (q ^ 4) (-x ^ 2 / q) (-q ^ 3 * z ^ 2))) / jTheta q z

variable {q x z : ℂ}

/-- `m(x, P, w) = m(x, P, −1) + Δ(x, w)` for `w, −x, xw ∉ P^ℤ`. -/
theorem appellLerch_eq_neg_one_add_alZDelta {P x w : ℂ} (hP0 : P ≠ 0) (hP : ‖P‖ < 1)
    (hx : x ≠ 0) (hw0 : w ≠ 0) (hw : ∀ k : ℤ, w ≠ P ^ k) (hxn : ∀ k : ℤ, -x ≠ P ^ k)
    (hxw : ∀ k : ℤ, x * w ≠ P ^ k) :
    appellLerch x P w = appellLerch x P (-1) + alZDelta P x w := by
  have h := appellLerch_sub hP0 hP hx (by norm_num : (-1 : ℂ) ≠ 0) hw0
    (neg_one_ne_zpow (by norm_num) hP) hw (fun k ↦ by rw [mul_neg_one]; exact hxn k) hxw
  rw [alZDelta]
  rw [show w / -1 = -w by ring, show x * -1 * w = -(x * w) by ring, mul_neg_one] at h
  linear_combination h

lemma alSplitTwo_sq_ne (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k)
    (k : ℤ) : x ^ 2 * z ^ 2 ≠ (q ^ k) ^ 2 := by
  intro h
  have : (x * z - q ^ k) * (x * z + q ^ k) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hxz k (by linear_combination h1)
  · exact hxz' k (by linear_combination h1)

/-- **The `2`-splitting with `z = −1`**: `m(x, q, z) = m(−qx², q⁴, −1) − (x/q) m(−x²/q, q⁴, −1)
+ D(q, x, z)` (see the module docstring for the hypotheses). -/
theorem appellLerch_split_two_neg_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k) (h0 : jTheta q z ≠ 0)
    (h1 : jTheta (q ^ 4) (-q * z ^ 2) ≠ 0) (h3 : jTheta (q ^ 4) (-q ^ 3 * z ^ 2) ≠ 0)
    (hA : ∀ k : ℤ, q * x ^ 2 ≠ (q ^ 4) ^ k) (hB : ∀ k : ℤ, x ^ 2 / q ≠ (q ^ 4) ^ k) :
    appellLerch x q z = appellLerch (-q * x ^ 2) (q ^ 4) (-1) -
      x / q * appellLerch (-x ^ 2 / q) (q ^ 4) (-1) + alSplitTwoCorr q x z := by
  have hP0 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hP : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hA0 : -q * x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hx)
  have hB0 : -x ^ 2 / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx)) hq0
  have hw1 : -q * z ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hz)
  have hw3 : -q ^ 3 * z ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
    (pow_ne_zero 2 hz)
  have nz : ∀ {w : ℂ}, jTheta (q ^ 4) w ≠ 0 → ∀ k : ℤ, w ≠ (q ^ 4) ^ k := fun hj k hk ↦ by
    rw [hk, jTheta_zpow hP0 hP] at hj; exact hj rfl
  have sq := alSplitTwo_sq_ne hxz hxz'
  -- `x·w ∉ P^ℤ` for the four products: they are `q^{2j} x² z²`
  have hprod : ∀ j : ℕ, ∀ k : ℤ, q ^ (2 * j) * (x ^ 2 * z ^ 2) ≠ (q ^ 4) ^ k := by
    intro j k hk
    refine sq (2 * k - j) ?_
    have hq2 : (q ^ (2 * j) : ℂ) ≠ 0 := pow_ne_zero _ hq0
    have e1 : (q ^ (2 * k - j)) ^ 2 = (q ^ 4) ^ k / q ^ (2 * j) := by
      rw [← zpow_natCast (q ^ (2 * k - j)) 2, ← zpow_mul, ← zpow_natCast q 4, ← zpow_mul,
        ← zpow_natCast q (2 * j), ← zpow_sub₀ hq0]
      congr 1; push_cast; ring
    rw [e1, eq_div_iff hq2, ← hk]; ring
  have hAn : ∀ k : ℤ, -(-q * x ^ 2) ≠ (q ^ 4) ^ k := fun k ↦ by rw [neg_mul, neg_neg]; exact hA k
  have hBn : ∀ k : ℤ, -(-x ^ 2 / q) ≠ (q ^ 4) ^ k := fun k ↦ by rw [neg_div, neg_neg]; exact hB k
  have p1 : ∀ k : ℤ, -q * x ^ 2 * (-q * z ^ 2) ≠ (q ^ 4) ^ k := fun k ↦ by
    have := hprod 1 k; rwa [show q ^ (2 * 1) * (x ^ 2 * z ^ 2) = -q * x ^ 2 * (-q * z ^ 2) by
      ring] at this
  have p2 : ∀ k : ℤ, -q * x ^ 2 * (-q ^ 3 * z ^ 2) ≠ (q ^ 4) ^ k := fun k ↦ by
    have := hprod 2 k; rwa [show q ^ (2 * 2) * (x ^ 2 * z ^ 2) = -q * x ^ 2 * (-q ^ 3 * z ^ 2) by
      ring] at this
  have p3 : ∀ k : ℤ, -x ^ 2 / q * (-q * z ^ 2) ≠ (q ^ 4) ^ k := fun k ↦ by
    have := hprod 0 k
    rwa [show q ^ (2 * 0) * (x ^ 2 * z ^ 2) = -x ^ 2 / q * (-q * z ^ 2) by
      field_simp; ring] at this
  have p4 : ∀ k : ℤ, -x ^ 2 / q * (-q ^ 3 * z ^ 2) ≠ (q ^ 4) ^ k := fun k ↦ by
    have := hprod 1 k
    rwa [show q ^ (2 * 1) * (x ^ 2 * z ^ 2) = -x ^ 2 / q * (-q ^ 3 * z ^ 2) by field_simp]
      at this
  have hs := appellLerch_split_two hq0 hq hx hz hxz hxz' h0 h1 h3
  rw [appellLerch_eq_neg_one_add_alZDelta hP0 hP hA0 hw1 (nz h1) hAn p1,
    appellLerch_eq_neg_one_add_alZDelta hP0 hP hB0 hw1 (nz h1) hBn p3,
    appellLerch_eq_neg_one_add_alZDelta hP0 hP hA0 hw3 (nz h3) hAn p2,
    appellLerch_eq_neg_one_add_alZDelta hP0 hP hB0 hw3 (nz h3) hBn p4] at hs
  have hd := jTheta_dissect hq0 hq hz (m := 2) (by norm_num)
  have c2 : zChoose2 2 = 1 := by decide
  have c0 : zChoose2 0 = 0 := by decide
  have c1 : zChoose2 1 = 0 := by decide
  simp only [show (2 : ℤ).toNat = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    jDissectTerm, Nat.cast_zero, Nat.cast_one] at hd
  simp only [c2, c0, c1, zpow_zero, zpow_one, zero_mul,
    add_zero, one_mul, mul_one, zero_add] at hd
  rw [show (2 : ℤ) ^ 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
    show (1 : ℤ) + 2 = 3 by norm_num] at hd
  simp only [zpow_ofNat] at hd
  rw [show (-1 : ℂ) ^ 3 * q * z ^ 2 = -q * z ^ 2 by ring,
    show (-1 : ℂ) ^ 3 * q ^ 3 * z ^ 2 = -q ^ 3 * z ^ 2 by ring] at hd
  rw [alSplitTwoCorr, ← sub_eq_iff_eq_add', eq_div_iff h0]
  linear_combination hs - (appellLerch (-q * x ^ 2) (q ^ 4) (-1) -
    x / q * appellLerch (-x ^ 2 / q) (q ^ 4) (-1)) * hd

end

end QSeries.AppellLerch
