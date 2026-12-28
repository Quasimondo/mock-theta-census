module

public import QSeries.AppellLerch.Basic
import Mathlib.Tactic

/-!
# The `2`-splitting of an Appell–Lerch sum

Splitting the summation index of `m(x, q, z)` by parity, after writing
`1/(1 − u) = (1 + u)/(1 − u²)` with `u = q^{r−1}xz` (the case `n = 2` of Hickerson–Mortenson,
Theorem 3.5, before the change of `z`). For `0 < ‖q‖ < 1`, `x, z ≠ 0`, `xz ∉ ±q^ℤ`:

* `alSum_split_two`: `Σ(x, q, z) = Σ(−qx², q⁴, −qz²) − z·Σ(−qx², q⁴, −q³z²)
  + (xz/q)·Σ(−x²/q, q⁴, −q³z²) − xz²·Σ(−x²/q, q⁴, −q⁵z²)` with `Σ = alSum`;
* `appellLerch_split_two`: with `A = −qx²`, `B = −x²/q`, `P = q⁴`,
  `j(z; q)m(x, q, z) = j(−qz²; P)(m(A, P, −qz²) − (x/q)m(B, P, −qz²))
  − z·j(−q³z²; P)(m(A, P, −q³z²) − (x/q)m(B, P, −q³z²))`
  (for `j(−qz²; P), j(−q³z²; P) ≠ 0`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities Finset

noncomputable section

variable {x q z : ℂ}

lemma alSplit_zc_even (l : ℤ) : zChoose2 (2 * l) = 4 * zChoose2 l + l := by
  have h1 := zChoose2_mul_two (2 * l); have h2 := zChoose2_mul_two l
  have : zChoose2 (2 * l) * 2 = (4 * zChoose2 l + l) * 2 := by
    linear_combination h1 - 4 * h2
  omega

lemma alSplit_zc_odd (l : ℤ) : zChoose2 (2 * l + 1) = 4 * zChoose2 l + 3 * l := by
  have h1 := zChoose2_mul_two (2 * l + 1); have h2 := zChoose2_mul_two l
  have : zChoose2 (2 * l + 1) * 2 = (4 * zChoose2 l + 3 * l) * 2 := by
    linear_combination h1 - 4 * h2
  omega

lemma alSplit_z2 (a : ℂ) (l : ℤ) : a ^ (2 * l) = (a ^ l) ^ 2 := by
  rw [mul_comm, zpow_mul]; norm_cast

lemma alSplit_pz (a : ℂ) (n : ℕ) (m : ℤ) : (a ^ n) ^ m = (a ^ m) ^ n := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

lemma alSplit_pow (n : ℕ) (l : ℤ) :
    (-q ^ n * z ^ 2) ^ l = (-1) ^ l * (q ^ l) ^ n * (z ^ l) ^ 2 := by
  rw [neg_mul, neg_eq_neg_one_mul, mul_zpow, mul_zpow, alSplit_pz, alSplit_pz]; ring

lemma alSplit_sq_ne (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k) (j : ℤ) :
    (x * z) ^ 2 ≠ q ^ (2 * j) := by
  intro h
  rw [alSplit_z2] at h
  have : (x * z - q ^ j) * (x * z + q ^ j) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact hxz j (by linear_combination h)
  · exact hxz' j (by linear_combination h)

lemma alSplit_ne (hq0 : q ≠ 0) (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k)
    (e : ℤ) {X Z : ℂ} (hXZ : X * Z = q ^ (2 * e) * (x * z) ^ 2) :
    ∀ k : ℤ, X * Z ≠ (q ^ 4) ^ k := by
  intro k hk
  refine alSplit_sq_ne hxz hxz' (2 * k - e) ?_
  have h4 : (q ^ 4) ^ k = q ^ (2 * (2 * k - e)) * q ^ (2 * e) := by
    rw [← zpow_add₀ hq0, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  rw [hk, h4] at hXZ
  exact mul_left_cancel₀ (zpow_ne_zero (2 * e) hq0) (hXZ.symm.trans (mul_comm _ _))

lemma alSplit_c (c : ℂ) (hc : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  rcases mul_eq_zero.mp (show (c - 1) * (c + 1) = 0 by linear_combination hc) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- The even and odd terms of the Appell–Lerch series. -/
lemma alSplit_term (hq0 : q ≠ 0) (hz0 : z ≠ 0) (hxz : ∀ k : ℤ, x * z ≠ q ^ k)
    (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k) (l : ℤ) :
    alTerm x q z (2 * l) = alTerm (-q * x ^ 2) (q ^ 4) (-q * z ^ 2) l +
        x * z / q * alTerm (-x ^ 2 / q) (q ^ 4) (-q ^ 3 * z ^ 2) l ∧
      alTerm x q z (2 * l + 1) = -z * alTerm (-q * x ^ 2) (q ^ 4) (-q ^ 3 * z ^ 2) l -
        x * z ^ 2 * alTerm (-x ^ 2 / q) (q ^ 4) (-q ^ 5 * z ^ 2) l := by
  have e1 : 1 - q ^ (2 * l - 1) * x * z ≠ 0 := fun h ↦ hxz (-(2 * l - 1)) (by
    rw [zpow_neg]; field_simp; linear_combination -h)
  have e2 : 1 + q ^ (2 * l - 1) * x * z ≠ 0 := fun h ↦ hxz' (-(2 * l - 1)) (by
    rw [zpow_neg]; field_simp; linear_combination h)
  have e3 : 1 - q ^ (2 * l) * x * z ≠ 0 := fun h ↦ hxz (-(2 * l)) (by
    rw [zpow_neg]; field_simp; linear_combination -h)
  have e4 : 1 + q ^ (2 * l) * x * z ≠ 0 := fun h ↦ hxz' (-(2 * l)) (by
    rw [zpow_neg]; field_simp; linear_combination h)
  have p1 : q ^ (2 * l - 1) = (q ^ l) ^ 2 / q := by
    rw [zpow_sub_one₀ hq0, alSplit_z2, div_eq_mul_inv]
  have p3 : (q ^ 4) ^ (l - 1) = (q ^ l) ^ 4 / q ^ 4 := by
    rw [zpow_sub_one₀ (pow_ne_zero 4 hq0), alSplit_pz, div_eq_mul_inv]
  have pe : q ^ zChoose2 (2 * l) = (q ^ zChoose2 l) ^ 4 * q ^ l := by
    rw [alSplit_zc_even, zpow_add₀ hq0, zpow_mul, ← alSplit_pz]; norm_num
  have po : q ^ zChoose2 (2 * l + 1) = (q ^ zChoose2 l) ^ 4 * (q ^ l) ^ 3 := by
    rw [alSplit_zc_odd, zpow_add₀ hq0, zpow_mul, zpow_mul, ← alSplit_pz, ← alSplit_pz]
    norm_num
  have n1 : (-1 : ℂ) ^ (2 * l) = 1 := by rw [zpow_mul]; norm_num
  have n2 : (-1 : ℂ) ^ (2 * l + 1) = -1 := by rw [zpow_add_one₀ (by norm_num), n1]; norm_num
  have c2 : ((-1 : ℂ) ^ l) ^ 2 = 1 := by rw [← alSplit_z2, n1]
  have ha : q ^ l ≠ 0 := zpow_ne_zero _ hq0
  rw [show -q * z ^ 2 = -q ^ 1 * z ^ 2 by ring]
  rw [p1] at e1 e2
  rw [alSplit_z2] at e3 e4
  simp only [alTerm]
  rw [show 2 * l + 1 - 1 = 2 * l by ring, alSplit_z2 q, n1, n2, pe, po, zpow_add_one₀ hz0,
    alSplit_z2 z, p1, alSplit_pz q 4 (zChoose2 l), alSplit_pow 1, alSplit_pow 3, alSplit_pow 5, p3]
  generalize q ^ l = a at *
  generalize z ^ l = w
  generalize q ^ zChoose2 l = b
  have f1 : q - a ^ 2 * x * z ≠ 0 := fun h ↦ e1 (by field_simp; linear_combination h)
  have f2 : q + a ^ 2 * x * z ≠ 0 := fun h ↦ e2 (by field_simp; linear_combination h)
  have f3 : q ^ 2 - a ^ 4 * x ^ 2 * z ^ 2 ≠ 0 := by
    rw [show q ^ 2 - a ^ 4 * x ^ 2 * z ^ 2 = (q - a ^ 2 * x * z) * (q + a ^ 2 * x * z) by ring]
    exact mul_ne_zero f1 f2
  have f4 : 1 - a ^ 4 * x ^ 2 * z ^ 2 ≠ 0 := by
    rw [show 1 - a ^ 4 * x ^ 2 * z ^ 2 = (1 - a ^ 2 * x * z) * (1 + a ^ 2 * x * z) by ring]
    exact mul_ne_zero e3 e4
  have f5 : 1 - a ^ 2 * z * x ≠ 0 := by rw [mul_assoc, mul_comm z, ← mul_assoc]; exact e3
  have f6 : 1 - a ^ 4 * z ^ 2 * x ^ 2 ≠ 0 := by
    rw [mul_assoc, mul_comm (z ^ 2), ← mul_assoc]; exact f4
  rcases alSplit_c _ c2 with hc | hc <;> rw [hc] <;>
  · refine ⟨?_, ?_⟩
    · have d1 : 1 - a ^ 4 / q ^ 4 * (-q * x ^ 2) * (-q ^ 1 * z ^ 2) ≠ 0 := by
        rw [show 1 - a ^ 4 / q ^ 4 * (-q * x ^ 2) * (-q ^ 1 * z ^ 2) =
          (1 - a ^ 2 / q * x * z) * (1 + a ^ 2 / q * x * z) by field_simp; ring]
        exact mul_ne_zero e1 e2
      have d2 : 1 - a ^ 4 / q ^ 4 * (-x ^ 2 / q) * (-q ^ 3 * z ^ 2) ≠ 0 := by
        rw [show 1 - a ^ 4 / q ^ 4 * (-x ^ 2 / q) * (-q ^ 3 * z ^ 2) =
          (1 - a ^ 2 / q * x * z) * (1 + a ^ 2 / q * x * z) by field_simp; ring]
        exact mul_ne_zero e1 e2
      field_simp
      ring
    · have d1 : 1 - a ^ 4 / q ^ 4 * (-q * x ^ 2) * (-q ^ 3 * z ^ 2) ≠ 0 := by
        rw [show 1 - a ^ 4 / q ^ 4 * (-q * x ^ 2) * (-q ^ 3 * z ^ 2) =
          (1 - a ^ 2 * x * z) * (1 + a ^ 2 * x * z) by field_simp; ring]
        exact mul_ne_zero e3 e4
      have d2 : 1 - a ^ 4 / q ^ 4 * (-x ^ 2 / q) * (-q ^ 5 * z ^ 2) ≠ 0 := by
        rw [show 1 - a ^ 4 / q ^ 4 * (-x ^ 2 / q) * (-q ^ 5 * z ^ 2) =
          (1 - a ^ 2 * x * z) * (1 + a ^ 2 * x * z) by field_simp; ring]
        exact mul_ne_zero e3 e4
      field_simp
      ring

/-- **The `2`-splitting of `Σ(x, q, z)`**: for `xz ∉ ±q^ℤ`,
`Σ(x, q, z) = Σ(−qx², q⁴, −qz²) − z·Σ(−qx², q⁴, −q³z²) + (xz/q)·Σ(−x²/q, q⁴, −q³z²)
− xz²·Σ(−x²/q, q⁴, −q⁵z²)`. -/
theorem alSum_split_two (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k) :
    alSum x q z = alSum (-q * x ^ 2) (q ^ 4) (-q * z ^ 2) -
      z * alSum (-q * x ^ 2) (q ^ 4) (-q ^ 3 * z ^ 2) +
      x * z / q * alSum (-x ^ 2 / q) (q ^ 4) (-q ^ 3 * z ^ 2) -
      x * z ^ 2 * alSum (-x ^ 2 / q) (q ^ 4) (-q ^ 5 * z ^ 2) := by
  have hQ0 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hQ : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hA : -q * x ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hx)
  have hB : -x ^ 2 / q ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hx)) hq0
  have hZ : ∀ n : ℕ, -q ^ n * z ^ 2 ≠ 0 := fun n ↦
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n hq0)) (pow_ne_zero 2 hz)
  have e1 : q ^ (2 * (1 : ℤ)) = q ^ 2 := by norm_num
  have e2 : q ^ (2 * (2 : ℤ)) = q ^ 4 := by norm_num
  have s1 := hasSum_alTerm hQ0 hQ hA (mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hz))
    (alSplit_ne hq0 hxz hxz' 1 (by rw [e1]; ring))
  have s2 := hasSum_alTerm hQ0 hQ hA (hZ 3) (alSplit_ne hq0 hxz hxz' 2 (by rw [e2]; ring))
  have s3 := hasSum_alTerm hQ0 hQ hB (hZ 3)
    (alSplit_ne hq0 hxz hxz' 1 (by rw [e1]; field_simp))
  have s4 := hasSum_alTerm hQ0 hQ hB (hZ 5)
    (alSplit_ne hq0 hxz hxz' 2 (by rw [e2]; field_simp))
  set F : Fin 2 → ℂ := ![alSum (-q * x ^ 2) (q ^ 4) (-q * z ^ 2) +
      x * z / q * alSum (-x ^ 2 / q) (q ^ 4) (-q ^ 3 * z ^ 2),
    -z * alSum (-q * x ^ 2) (q ^ 4) (-q ^ 3 * z ^ 2) -
      x * z ^ 2 * alSum (-x ^ 2 / q) (q ^ 4) (-q ^ 5 * z ^ 2)] with hF
  have h1 : HasSum (alTerm x q z) (alSum x q z) := hasSum_alTerm hq0 hq hx hz hxz
  have h2 := (Int.divModEquiv 2).symm.hasSum_iff.mpr h1
  have h3 : HasSum (fun p : Fin 2 × ℤ ↦ alTerm x q z ((Int.divModEquiv 2).symm p.swap))
      (alSum x q z) := (Equiv.prodComm _ _).hasSum_iff.mpr h2
  have h4 := h3.prod_fiberwise (g := F) fun k ↦ by
    simp only [Prod.swap_prod_mk, Int.divModEquiv_symm_apply]
    fin_cases k
    · refine (s1.add (s3.mul_left (x * z / q))).congr_fun fun l ↦ ?_
      simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, Nat.cast_zero, add_zero]
      rw [Nat.cast_ofNat, mul_comm l 2, (alSplit_term hq0 hz hxz hxz' l).1]
    · refine ((s2.mul_left (-z)).sub (s4.mul_left (x * z ^ 2))).congr_fun fun l ↦ ?_
      simp only [Fin.mk_one, Fin.isValue, Fin.val_one, Nat.cast_one]
      rw [Nat.cast_ofNat, mul_comm l 2, (alSplit_term hq0 hz hxz hxz' l).2]
  rw [h4.unique (hasSum_fintype _), Fin.sum_univ_two, hF]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The `2`-splitting of `m(x, q, z)`** (Hickerson–Mortenson, Theorem 3.5 for `n = 2`, before
the change of `z`): with `A = −qx²`, `B = −x²/q`, `P = q⁴`, for `xz ∉ ±q^ℤ` and
`j(z; q), j(−qz²; P), j(−q³z²; P) ≠ 0`,
`j(z; q)m(x, q, z) = j(−qz²; P)(m(A, P, −qz²) − (x/q)m(B, P, −qz²))
− z·j(−q³z²; P)(m(A, P, −q³z²) − (x/q)m(B, P, −q³z²))`. -/
theorem appellLerch_split_two (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx : x ≠ 0) (hz : z ≠ 0)
    (hxz : ∀ k : ℤ, x * z ≠ q ^ k) (hxz' : ∀ k : ℤ, x * z ≠ -q ^ k) (h0 : jTheta q z ≠ 0)
    (h1 : jTheta (q ^ 4) (-q * z ^ 2) ≠ 0) (h3 : jTheta (q ^ 4) (-q ^ 3 * z ^ 2) ≠ 0) :
    jTheta q z * appellLerch x q z =
      jTheta (q ^ 4) (-q * z ^ 2) * (appellLerch (-q * x ^ 2) (q ^ 4) (-q * z ^ 2) -
          x / q * appellLerch (-x ^ 2 / q) (q ^ 4) (-q * z ^ 2)) -
        z * jTheta (q ^ 4) (-q ^ 3 * z ^ 2) *
          (appellLerch (-q * x ^ 2) (q ^ 4) (-q ^ 3 * z ^ 2) -
            x / q * appellLerch (-x ^ 2 / q) (q ^ 4) (-q ^ 3 * z ^ 2)) := by
  have hQ0 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq0
  have hQ : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hw : -q * z ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) (pow_ne_zero 2 hz)
  have e5 : -q ^ 5 * z ^ 2 = q ^ 4 * (-q * z ^ 2) := by ring
  have j5 : jTheta (q ^ 4) (-q ^ 5 * z ^ 2) = -(jTheta (q ^ 4) (-q * z ^ 2) / (-q * z ^ 2)) := by
    rw [e5, jTheta_mul_q hQ0 hQ hw]
  have m5 : appellLerch (-x ^ 2 / q) (q ^ 4) (-q ^ 5 * z ^ 2) =
      appellLerch (-x ^ 2 / q) (q ^ 4) (-q * z ^ 2) := by
    rw [e5, appellLerch_mul_q hQ0 hQ hw]
  have hj5 : jTheta (q ^ 4) (-q ^ 5 * z ^ 2) ≠ 0 := by
    rw [j5]; exact neg_ne_zero.mpr (div_ne_zero h1 hw)
  have hs := alSum_split_two hq0 hq hx hz hxz hxz'
  have key : ∀ {X Z : ℂ}, jTheta (q ^ 4) Z ≠ 0 →
      alSum X (q ^ 4) Z = jTheta (q ^ 4) Z * appellLerch X (q ^ 4) Z := fun hj ↦ by
    rw [appellLerch, mul_div_cancel₀ _ hj]
  rw [key h1, key h3, key h3, key hj5, j5, m5] at hs
  rw [appellLerch, mul_div_cancel₀ _ h0, hs]
  field_simp
  ring

end

end QSeries.AppellLerch
