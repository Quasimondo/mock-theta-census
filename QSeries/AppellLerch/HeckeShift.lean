module

public import QSeries.AppellLerch.HeckeSum
import Mathlib.Tactic

/-!
# Iterated shifts and the functional equation in `x` of `f_{a,b,c}(x, y, q)`

For `0 < ‖q‖ < 1`, `x, y ≠ 0`, `a, c ≥ 1`, `b ≥ 0` and the Hecke-type double sum
`f = heckeF a b c` of Hickerson–Mortenson (*Hecke-type double sums, Appell–Lerch sums, and mock
theta functions, I*, Proc. LMS 109 (2014)):

* `heckeF_shift_left_iter`: `f(x, y) = (−x)^ℓ q^{a·ℓ(ℓ−1)/2} f(q^{aℓ}x, q^{bℓ}y)
  + Σ_{m<ℓ} (−x)^m q^{a·m(m−1)/2} j(q^{bm}y; q^c)` (H–M (5.5) with `k = 0`, `ℓ ≥ 0`);
* `heckeF_shift_right_iter`: the same in `y` (H–M (5.5) with `ℓ = 0`, `k ≥ 0`);
* `heckeF_fe_x`: the functional equation in `x` for fixed `y` (H–M Proposition 5.5 for `f`),
  with `D = b² − ac`:
  `f(q^D x, y) = (−q^D x)^c q^{a·c(c−1)/2} (−y)^{−b} q^{−c·b(b−1)/2}
      [f(x, y) − Σ_{m<b} (−y)^m q^{c·m(m−1)/2} j(q^{bm}x; q^a)]
    + Σ_{m<c} (−q^D x)^m q^{a·m(m−1)/2} j(q^{bm}y; q^c)`.
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset

noncomputable section

variable {a b c : ℤ} {x y q : ℂ}

/-- **Iterated shift in `r`**: `f(x, y) = (−x)^ℓ q^{a·ℓ(ℓ−1)/2} f(q^{aℓ}x, q^{bℓ}y) +
Σ_{m<ℓ} (−x)^m q^{a·m(m−1)/2} j(q^{bm}y; q^c)`. -/
theorem heckeF_shift_left_iter (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) (ℓ : ℕ) :
    heckeF a b c x y q = (-x) ^ ℓ * q ^ (a * (ℓ.choose 2 : ℕ)) *
        heckeF a b c (q ^ (a * ℓ) * x) (q ^ (b * ℓ) * y) q +
      ∑ m ∈ range ℓ, (-x) ^ m * q ^ (a * (m.choose 2 : ℕ)) * jTheta (q ^ c) (q ^ (b * m) * y) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hX : q ^ (a * ℓ) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
    have hY : q ^ (b * ℓ) * y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hy
    have h := heckeF_shift_left ha hb hc hq0 hq hX hY
    have e1 : q ^ a * (q ^ (a * ℓ) * x) = q ^ (a * ((ℓ + 1 : ℕ) : ℤ)) * x := by
      rw [← mul_assoc, ← zpow_add₀ hq0]; push_cast; ring_nf
    have e2 : q ^ b * (q ^ (b * ℓ) * y) = q ^ (b * ((ℓ + 1 : ℕ) : ℤ)) * y := by
      rw [← mul_assoc, ← zpow_add₀ hq0]; push_cast; ring_nf
    have e3 : q ^ (a * (((ℓ + 1).choose 2 : ℕ) : ℤ)) =
        q ^ (a * ((ℓ.choose 2 : ℕ) : ℤ)) * q ^ (a * (ℓ : ℤ)) := by
      rw [← zpow_add₀ hq0, Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring_nf
    rw [e1, e2] at h
    rw [ih, h, sum_range_succ, e3]
    ring

/-- **Iterated shift in `s`**: `f(x, y) = (−y)^k q^{c·k(k−1)/2} f(q^{bk}x, q^{ck}y) +
Σ_{m<k} (−y)^m q^{c·m(m−1)/2} j(q^{bm}x; q^a)`. -/
theorem heckeF_shift_right_iter (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    heckeF a b c x y q = (-y) ^ k * q ^ (c * (k.choose 2 : ℕ)) *
        heckeF a b c (q ^ (b * k) * x) (q ^ (c * k) * y) q +
      ∑ m ∈ range k, (-y) ^ m * q ^ (c * (m.choose 2 : ℕ)) * jTheta (q ^ a) (q ^ (b * m) * x) := by
  rw [heckeF_swap, heckeF_shift_left_iter hc hb ha hq0 hq hy hx k, heckeF_swap]

/-- **The functional equation in `x`** (H–M Proposition 5.5 for `f`), `D = b² − ac`:
`f(q^D x, y) = (−q^D x)^c q^{a·c(c−1)/2} / ((−y)^b q^{c·b(b−1)/2})
  · [f(x, y) − Σ_{m<b} (−y)^m q^{c·m(m−1)/2} j(q^{bm}x; q^a)]
  + Σ_{m<c} (−q^D x)^m q^{a·m(m−1)/2} j(q^{bm}y; q^c)`. -/
theorem heckeF_fe_x (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 1 ≤ c) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    heckeF a b c (q ^ (b ^ 2 - a * c) * x) y q =
      (-(q ^ (b ^ 2 - a * c) * x)) ^ c.toNat * q ^ (a * (c.toNat.choose 2 : ℕ)) /
          ((-y) ^ b.toNat * q ^ (c * (b.toNat.choose 2 : ℕ))) *
        (heckeF a b c x y q - ∑ m ∈ range b.toNat,
          (-y) ^ m * q ^ (c * (m.choose 2 : ℕ)) * jTheta (q ^ a) (q ^ (b * m) * x)) +
      ∑ m ∈ range c.toNat, (-(q ^ (b ^ 2 - a * c) * x)) ^ m * q ^ (a * (m.choose 2 : ℕ)) *
        jTheta (q ^ c) (q ^ (b * m) * y) := by
  have hX : q ^ (b ^ 2 - a * c) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) hx
  have hL := heckeF_shift_left_iter ha hb hc hq0 hq hX hy c.toNat
  have hR := heckeF_shift_right_iter ha hb hc hq0 hq hx hy b.toNat
  have hcn : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb
  rw [hcn] at hL
  rw [hbn] at hR
  have e1 : q ^ (a * c) * (q ^ (b ^ 2 - a * c) * x) = q ^ (b * b) * x := by
    rw [← mul_assoc, ← zpow_add₀ hq0]; ring_nf
  have e2 : q ^ (b * c) * y = q ^ (c * b) * y := by rw [mul_comm b c]
  rw [e1, e2] at hL
  have hD : (-y) ^ b.toNat * q ^ (c * (b.toNat.choose 2 : ℕ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hy)) (zpow_ne_zero _ hq0)
  have hF : heckeF a b c (q ^ (b * b) * x) (q ^ (c * b) * y) q =
      (heckeF a b c x y q - ∑ m ∈ range b.toNat,
        (-y) ^ m * q ^ (c * (m.choose 2 : ℕ)) * jTheta (q ^ a) (q ^ (b * m) * x)) /
        ((-y) ^ b.toNat * q ^ (c * (b.toNat.choose 2 : ℕ))) := by
    rw [eq_div_iff hD]; linear_combination -hR
  rw [hL, hF]
  ring

end

end QSeries.AppellLerch
