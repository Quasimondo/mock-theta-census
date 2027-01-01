module

public import MockTheta.N77AJ8HM817
public import QSeries.AppellLerch.KroneckerDissect
public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# The Appell–Lerch part of the mock theta conjectures for `f₀` and `f₁`

For `q ∈ ℂ`, `0 < |q| < 1`, with `m = appellLerch`, `J_N = (q^N; q^N)_∞`, `j = jTheta`:

* `n77_aja_B0`: `2(m(q¹⁴, q³⁰, −1) − m(q¹⁴, q³⁰, q¹⁰)) + 2q⁻²(m(q⁴, q³⁰, −1) − m(q⁴, q³⁰, q²⁰))
  + 2q²J₃₀³/(J₁₀ j(q⁶; q³⁰)) = 2q⁻² j(−q⁶; q³⁰)J₁₀²/(j(−1; q³⁰) j(q²; q¹⁰))`;
* `n77_aja_B1`: `2q⁻³(m(q², q³⁰, −1) − m(q², q³⁰, q¹⁰)) + 2q⁻⁹(m(q⁻⁸, q³⁰, −1) −
  m(q⁻⁸, q³⁰, q²⁰)) + 2q³J₃₀³/(J₁₀ j(q¹²; q³⁰)) = 2q⁻³ j(−q¹²; q³⁰)J₁₀²/(j(−1; q³⁰) j(q⁴; q¹⁰))`.

These connect the Appell–Lerch sums `m(·, q³⁰, −1)` of `g_{3,7,3}` at the points of `f₀`, `f₁`
(`n77_aj6_g_f0`, `n77_aj6_g_f1`) with those of `Φ(q²)`, `qΨ(q²)` (`n77_aj6_Phi2`,
`n77_aj6_Psi2`). Proof: the change of `z` (`appellLerch_sub`) produces three theta quotients
`J₃₀³ j(−x³ypᵏ)/(j(x³) j(ypᵏ))` of nome `q³⁰`, `p = q¹⁰`, whose sum is the `3`-dissection of
Kronecker's quotient `J₁₀³ j(xy; q¹⁰)/(j(x; q¹⁰) j(y; q¹⁰))` (`kronecker_dissect`) at
`x = q², y = −q⁴` resp. `x = q⁶, y = −q²`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

variable {q : ℂ}

/-- `qᵏ ∉ (q^N)^ℤ` for `N ∤ k`. -/
lemma n77_aja_ndp (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N k : ℕ} (hk : ¬ (N : ℤ) ∣ k) :
    ∀ t : ℤ, q ^ k ≠ (q ^ N) ^ t := fun t h ↦
  n77_aj2_nd hq0 hq (N := N) (s := 1) (k := k) (Or.inr ⟨rfl, hk⟩) t (by rw [← h]; ring)

/-- `−qᵏ ∉ (q^N)^ℤ`. -/
lemma n77_aja_ndn (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (k : ℕ) :
    ∀ t : ℤ, -q ^ k ≠ (q ^ N) ^ t := fun t h ↦
  n77_aj2_nd hq0 hq (N := N) (s := -1) (k := k) (Or.inl rfl) t (by rw [← h]; ring)

/-- `j(qᵏ; q^N) ≠ 0` for `N ∤ k`. -/
lemma n77_aja_jne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {k : ℕ}
    (hk : ¬ (N : ℤ) ∣ k) : jTheta (q ^ N) (q ^ k) ≠ 0 :=
  jTheta_ne_zero (pow_ne_zero N hq0) (n77_aj2_norm_pow hq hN) (pow_ne_zero k hq0)
    (n77_aja_ndp hq0 hq hk)

/-- `j(s qᵃ; q^N) = j(s qᵇ; q^N)` for `a + b = N`, `s² = 1`. -/
lemma n77_aja_refl (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) (s : ℂ) (hs : s ^ 2 = 1)
    (a b : ℕ) (hab : a + b = N) : jTheta (q ^ N) (s * q ^ a) = jTheta (q ^ N) (s * q ^ b) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine jTheta_eq_of_mul_eq (pow_ne_zero N hq0) (n77_aj2_norm_pow hq hN)
    (mul_ne_zero hs0 (pow_ne_zero a hq0)) ?_
  rw [← hab, pow_add]; linear_combination q ^ a * q ^ b * hs

/-- **The Appell–Lerch part for `f₀`.** -/
theorem n77_aja_B0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (appellLerch (q ^ 14) (q ^ 30) (-1) - appellLerch (q ^ 14) (q ^ 30) (q ^ 10)) +
      2 * (appellLerch (q ^ 4) (q ^ 30) (-1) - appellLerch (q ^ 4) (q ^ 30) (q ^ 20)) / q ^ 2 +
      2 * (q ^ 2 * qPochhammerInf (q ^ 30) (q ^ 30) ^ 3 /
        (qPochhammerInf (q ^ 10) (q ^ 10) * jTheta (q ^ 30) (q ^ 6))) =
    2 * jTheta (q ^ 30) (-q ^ 6) * qPochhammerInf (q ^ 10) (q ^ 10) ^ 2 /
      (q ^ 2 * jTheta (q ^ 30) (-1) * jTheta (q ^ 10) (q ^ 2)) := by
  have hQ0 : q ^ 30 ≠ 0 := pow_ne_zero 30 hq0
  have hQ : ‖q ^ 30‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have m1 : ∀ k : ℤ, (-1 : ℂ) ≠ (q ^ 30) ^ k := fun k h ↦
    n77_aja_ndn hq0 hq 0 k (by rw [← h]; ring)
  have s1 := appellLerch_sub hQ0 hQ (x := q ^ 14) (z₀ := -1) (z₁ := q ^ 10) (pow_ne_zero _ hq0)
    (by norm_num) (pow_ne_zero _ hq0) m1 (n77_aja_ndp hq0 hq (by norm_num))
    (fun k h ↦ n77_aja_ndn hq0 hq 14 k (by rw [← h]; ring))
    (fun k h ↦ n77_aja_ndp hq0 hq (N := 30) (k := 24) (by norm_num) k (by rw [← h]; ring))
  have s2 := appellLerch_sub hQ0 hQ (x := q ^ 4) (z₀ := -1) (z₁ := q ^ 20) (pow_ne_zero _ hq0)
    (by norm_num) (pow_ne_zero _ hq0) m1 (n77_aja_ndp hq0 hq (by norm_num))
    (fun k h ↦ n77_aja_ndn hq0 hq 4 k (by rw [← h]; ring))
    (fun k h ↦ n77_aja_ndp hq0 hq (N := 30) (k := 24) (by norm_num) k (by rw [← h]; ring))
  have hy : ∀ k : ℤ, -q ^ 4 ≠ (q ^ 10) ^ k := n77_aja_ndn hq0 hq 4
  have h1 : ‖q ^ 10‖ < ‖q ^ 2‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq (by norm_num)
  have K := kronecker_dissect (pow_ne_zero 10 hq0) h1 (n77_aj2_norm_pow hq (by norm_num))
    (neg_ne_zero.mpr (pow_ne_zero 4 hq0)) hy (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    ← pow_mul, Nat.reduceMul] at K
  have c1 := jTheta_cube_self (pow_ne_zero 10 hq0) (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  have c2 := jTheta_cube_sq (pow_ne_zero 10 hq0) (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  simp only [← pow_mul, Nat.reduceMul] at c1 c2
  have rn := fun a b hab ↦ n77_aja_refl hq0 hq (N := 30) (by norm_num) (-1) (by norm_num) a b hab
  have rp := fun a b hab ↦ n77_aja_refl hq0 hq (N := 30) (by norm_num) 1 (by norm_num) a b hab
  simp only [neg_one_mul, one_mul] at rn rp
  have e1 : jTheta (q ^ 30) (-q ^ 24) = jTheta (q ^ 30) (-q ^ 6) := rn 24 6 rfl
  have e2 : jTheta (q ^ 30) (q ^ 24) = jTheta (q ^ 30) (q ^ 6) := rp 24 6 rfl
  have e3 : jTheta (q ^ 30) (-q ^ 20) = jTheta (q ^ 30) (-q ^ 10) := rn 20 10 rfl
  have e4 : jTheta (q ^ 10) (-q ^ 6) = jTheta (q ^ 10) (-q ^ 4) := by
    simpa using n77_aja_refl hq0 hq (N := 10) (by norm_num) (-1) (by norm_num) 6 4 rfl
  have e5 : jTheta (q ^ 30) (-q ^ 30) = jTheta (q ^ 30) (-1) := by
    rw [show -q ^ 30 = q ^ 30 * (-1) by ring, jTheta_mul_q hQ0 hQ (by norm_num)]; ring
  rw [show q ^ 10 / -1 = -q ^ 10 by ring, show q ^ 14 * -1 * q ^ 10 = -q ^ 24 by ring,
    show q ^ 14 * -1 = -q ^ 14 by ring, show q ^ 14 * q ^ 10 = q ^ 24 by ring, e1, e2, c1] at s1
  rw [show q ^ 20 / -1 = -q ^ 20 by ring, show q ^ 4 * -1 * q ^ 20 = -q ^ 24 by ring,
    show q ^ 4 * -1 = -q ^ 4 by ring, show q ^ 4 * q ^ 20 = q ^ 24 by ring, e1, e2, e3, c2] at s2
  rw [show q ^ 2 * -q ^ 4 = -q ^ 6 by ring, e4, show q ^ 6 * -q ^ 4 = -q ^ 10 by ring,
    show q ^ 6 * (-q ^ 4 * q ^ 10) = -q ^ 20 by ring, show -q ^ 4 * q ^ 10 = -q ^ 14 by ring,
    show q ^ 6 * (-q ^ 4 * q ^ 20) = -q ^ 30 by ring, show -q ^ 4 * q ^ 20 = -q ^ 24 by ring,
    e1, e3, e5] at K
  have nP := QSeries.AppellLerch.qPochhammerInf_self_ne_zero
    (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  have nD0 : jTheta (q ^ 30) (-1) ≠ 0 := jTheta_ne_zero hQ0 hQ (by norm_num) m1
  have nN := fun (N : ℕ) (hN : 0 < N) (k : ℕ) ↦ n77_aj8_negpow_ne hq0 hq (a := k) (N := N) hN
  have n4 := nN 30 (by norm_num) 4
  have n6 := nN 30 (by norm_num) 6
  have n14 := nN 30 (by norm_num) 14
  have t4 := nN 10 (by norm_num) 4
  have d6 := n77_aja_jne hq0 hq (N := 30) (k := 6) (by norm_num) (by norm_num)
  have t2 := n77_aja_jne hq0 hq (N := 10) (k := 2) (by norm_num) (by norm_num)
  linear_combination (norm := skip) -2 * s1 - 2 / q ^ 2 * s2 - 2 * jTheta (q ^ 30) (-q ^ 6) /
    (q ^ 2 * jTheta (q ^ 30) (-1) * qPochhammerInf (q ^ 10) (q ^ 10)) * K
  field_simp
  ring

/-- **The Appell–Lerch part for `f₁`.** -/
theorem n77_aja_B1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * (appellLerch (q ^ 2) (q ^ 30) (-1) - appellLerch (q ^ 2) (q ^ 30) (q ^ 10)) / q ^ 3 +
      2 * (appellLerch (q ^ 8)⁻¹ (q ^ 30) (-1) - appellLerch (q ^ 8)⁻¹ (q ^ 30) (q ^ 20)) /
        q ^ 9 +
      2 * (q ^ 3 * qPochhammerInf (q ^ 30) (q ^ 30) ^ 3 /
        (qPochhammerInf (q ^ 10) (q ^ 10) * jTheta (q ^ 30) (q ^ 12))) =
    2 * jTheta (q ^ 30) (-q ^ 12) * qPochhammerInf (q ^ 10) (q ^ 10) ^ 2 /
      (q ^ 3 * jTheta (q ^ 30) (-1) * jTheta (q ^ 10) (q ^ 4)) := by
  have hQ0 : q ^ 30 ≠ 0 := pow_ne_zero 30 hq0
  have hQ : ‖q ^ 30‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have h8 : q ^ 8 ≠ 0 := pow_ne_zero 8 hq0
  have m1 : ∀ k : ℤ, (-1 : ℂ) ≠ (q ^ 30) ^ k := fun k h ↦
    n77_aja_ndn hq0 hq 0 k (by rw [← h]; ring)
  have s1 := appellLerch_sub hQ0 hQ (x := q ^ 2) (z₀ := -1) (z₁ := q ^ 10) (pow_ne_zero _ hq0)
    (by norm_num) (pow_ne_zero _ hq0) m1 (n77_aja_ndp hq0 hq (by norm_num))
    (fun k h ↦ n77_aja_ndn hq0 hq 2 k (by rw [← h]; ring))
    (fun k h ↦ n77_aja_ndp hq0 hq (N := 30) (k := 12) (by norm_num) k (by rw [← h]; ring))
  have s2 := appellLerch_sub hQ0 hQ (x := (q ^ 8)⁻¹) (z₀ := -1) (z₁ := q ^ 20) (inv_ne_zero h8)
    (by norm_num) (pow_ne_zero _ hq0) m1 (n77_aja_ndp hq0 hq (by norm_num))
    (fun k h ↦ n77_aja_ndn hq0 hq 8 (-k) (by
      rw [zpow_neg, ← h]; field_simp))
    (fun k h ↦ n77_aja_ndp hq0 hq (N := 30) (k := 12) (by norm_num) k (by
      rw [← h]; field_simp))
  have hy : ∀ k : ℤ, -q ^ 2 ≠ (q ^ 10) ^ k := n77_aja_ndn hq0 hq 2
  have h1 : ‖q ^ 10‖ < ‖q ^ 6‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq (by norm_num)
  have K := kronecker_dissect (pow_ne_zero 10 hq0) h1 (n77_aj2_norm_pow hq (by norm_num))
    (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) hy (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    ← pow_mul, Nat.reduceMul] at K
  have c1 := jTheta_cube_self (pow_ne_zero 10 hq0) (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  have c2 := jTheta_cube_sq (pow_ne_zero 10 hq0) (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  simp only [← pow_mul, Nat.reduceMul] at c1 c2
  have rn := fun a b hab ↦ n77_aja_refl hq0 hq (N := 30) (by norm_num) (-1) (by norm_num) a b hab
  have rp := fun a b hab ↦ n77_aja_refl hq0 hq (N := 30) (by norm_num) 1 (by norm_num) a b hab
  simp only [neg_one_mul, one_mul] at rn rp
  have e2 : jTheta (q ^ 30) (q ^ 18) = jTheta (q ^ 30) (q ^ 12) := rp 18 12 rfl
  have e3 : jTheta (q ^ 30) (-q ^ 20) = jTheta (q ^ 30) (-q ^ 10) := rn 20 10 rfl
  have e6 : jTheta (q ^ 30) (-q ^ 22) = jTheta (q ^ 30) (-q ^ 8) := rn 22 8 rfl
  have e4 : jTheta (q ^ 10) (-q ^ 8) = jTheta (q ^ 10) (-q ^ 2) := by
    simpa using n77_aja_refl hq0 hq (N := 10) (by norm_num) (-1) (by norm_num) 8 2 rfl
  have e4' : jTheta (q ^ 10) (q ^ 6) = jTheta (q ^ 10) (q ^ 4) := by
    simpa using n77_aja_refl hq0 hq (N := 10) (by norm_num) 1 (by norm_num) 6 4 rfl
  have e5 : jTheta (q ^ 30) (-q ^ 30) = jTheta (q ^ 30) (-1) := by
    rw [show -q ^ 30 = q ^ 30 * (-1) by ring, jTheta_mul_q hQ0 hQ (by norm_num)]; ring
  have e7 : jTheta (q ^ 30) (-q ^ 40) = jTheta (q ^ 30) (-q ^ 10) / q ^ 10 := by
    rw [show -q ^ 40 = q ^ 30 * (-q ^ 10) by ring,
      jTheta_mul_q hQ0 hQ (neg_ne_zero.mpr (pow_ne_zero 10 hq0))]; ring
  have e8 : jTheta (q ^ 30) ((q ^ 8)⁻¹ * -1) = jTheta (q ^ 30) (-q ^ 8) / q ^ 8 := by
    rw [show (q ^ 8)⁻¹ * -1 = (-q ^ 8)⁻¹ by ring,
      jTheta_inv hQ (neg_ne_zero.mpr h8)]; ring
  rw [show q ^ 10 / -1 = -q ^ 10 by ring, show q ^ 2 * -1 * q ^ 10 = -q ^ 12 by ring,
    show q ^ 2 * -1 = -q ^ 2 by ring, show q ^ 2 * q ^ 10 = q ^ 12 by ring, c1] at s1
  rw [show q ^ 20 / -1 = -q ^ 20 by ring, show (q ^ 8)⁻¹ * -1 * q ^ 20 = -q ^ 12 by
      field_simp, e8, show (q ^ 8)⁻¹ * q ^ 20 = q ^ 12 by field_simp, e3, c2] at s2
  rw [show q ^ 6 * -q ^ 2 = -q ^ 8 by ring, e4, e4', show q ^ 18 * -q ^ 2 = -q ^ 20 by ring,
    show q ^ 18 * (-q ^ 2 * q ^ 10) = -q ^ 30 by ring, show -q ^ 2 * q ^ 10 = -q ^ 12 by ring,
    show q ^ 18 * (-q ^ 2 * q ^ 20) = -q ^ 40 by ring, show -q ^ 2 * q ^ 20 = -q ^ 22 by ring,
    e2, e3, e5, e6, e7] at K
  have nP := QSeries.AppellLerch.qPochhammerInf_self_ne_zero
    (n77_aj2_norm_pow hq (N := 10) (by norm_num))
  have nD0 : jTheta (q ^ 30) (-1) ≠ 0 := jTheta_ne_zero hQ0 hQ (by norm_num) m1
  have nN := fun (N : ℕ) (hN : 0 < N) (k : ℕ) ↦ n77_aj8_negpow_ne hq0 hq (a := k) (N := N) hN
  have n2 := nN 30 (by norm_num) 2
  have n8 := nN 30 (by norm_num) 8
  have n12 := nN 30 (by norm_num) 12
  have t2 := nN 10 (by norm_num) 2
  have d12 := n77_aja_jne hq0 hq (N := 30) (k := 12) (by norm_num) (by norm_num)
  have t4 := n77_aja_jne hq0 hq (N := 10) (k := 4) (by norm_num) (by norm_num)
  linear_combination (norm := skip) -2 / q ^ 3 * s1 - 2 / q ^ 9 * s2 -
    2 * jTheta (q ^ 30) (-q ^ 12) /
      (q ^ 3 * jTheta (q ^ 30) (-1) * qPochhammerInf (q ^ 10) (q ^ 10)) * K
  field_simp
  ring

end MockTheta.N77
