module

public import MockTheta.N77AJ2Base
public import QSeries.AppellLerch.ThetaHM19
import Mathlib.Tactic

/-!
# Hickerson–Mortenson's theta identities (8.17) and (8.19)

For `q ∈ ℂ`, `0 < |q| < 1`, with `J_{a,m} = j(qᵃ; qᵐ)`, `J̄_{a,m} = j(−qᵃ; qᵐ)` (`jTheta`):

* `n77_aj8_hm817`: `J̄_{5,20}J̄_{6,30} − q²J̄_{1,5}J̄_{30,120} = J_{2,20}J_{3,12}` (H–M (8.17), the
  identity behind `f₀`; H–M print `J_{1,5}` for `J̄_{1,5}`, a lost bar);
* `n77_aj8_hm819`: `J̄_{5,20}J̄_{12,30} − q³J̄_{2,5}J̄_{30,120} = J_{6,20}J_{3,12}` (H–M (8.19), the
  identity behind `f₁`; again `J̄_{2,5}`, not `J_{2,5}`).

Both follow from H–M (1.9) (`QSeries.AppellLerch.jTheta_hm19`) at `x = 1` and `x = q⁶`, with the
product identities `J_{1,4}J̄_{1,10} = J_{2,5}J_{4,20}` (`n77_aj8_prod1`) and
`J_{1,4}J̄_{3,10} = J_{1,5}J_{8,20}` (`n77_aj8_prod2`) at `q³`, proved by reduction to the atoms
`(pʳ; p²⁰)_∞`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic

variable {p : ℂ}

lemma n77_aj8_jpos (hp0 : p ≠ 0) {N : ℕ} (r t : ℕ) (ht : r + t = N) :
    jTheta (p ^ N) (p ^ r) = (p ^ r; p ^ N)_∞ * (p ^ t; p ^ N)_∞ * (p ^ N; p ^ N)_∞ := by
  rw [jTheta, ← ht, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero r hp0)]

lemma n77_aj8_jneg (hp0 : p ≠ 0) {N : ℕ} (r t : ℕ) (ht : r + t = N) :
    jTheta (p ^ N) (-p ^ r) = (-p ^ r; p ^ N)_∞ * (-p ^ t; p ^ N)_∞ * (p ^ N; p ^ N)_∞ := by
  have hr := pow_ne_zero r hp0
  rw [jTheta, ← ht, pow_add, show p ^ r * p ^ t / -p ^ r = -p ^ t by field_simp]

/-- `J_{1,4}J̄_{1,10} = J_{2,5}J_{4,20}`. -/
theorem n77_aj8_prod1 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    jTheta (p ^ 4) (p ^ 1) * jTheta (p ^ 10) (-p ^ 1) =
      jTheta (p ^ 5) (p ^ 2) * jTheta (p ^ 20) (p ^ 4) := by
  rw [n77_aj8_jpos hp0 (N := 4) 1 3 rfl, n77_aj8_jneg hp0 (N := 10) 1 9 rfl,
    n77_aj8_jpos hp0 (N := 5) 2 3 rfl,
    n77_aj8_jpos hp0 (N := 20) 4 16 rfl,
    n77_aj2_negsplit hp (N := 10) (by norm_num) (r := 1) (by norm_num) 20 2 11 rfl rfl rfl,
    n77_aj2_negsplit hp (N := 10) (by norm_num) (r := 9) (by norm_num) 20 18 19 rfl rfl rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 1 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 3 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 4 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 10) (by norm_num) 10 2 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 2 4 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 3 4 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 5 4 20 (by norm_num) rfl]
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.reduceAdd, Nat.reduceMul]
  have a1 := n77_aj2_atom_ne hp (r := 1) (M := 20) (by norm_num) (by norm_num)
  have a9 := n77_aj2_atom_ne hp (r := 9) (M := 20) (by norm_num) (by norm_num)
  have a11 := n77_aj2_atom_ne hp (r := 11) (M := 20) (by norm_num) (by norm_num)
  have a19 := n77_aj2_atom_ne hp (r := 19) (M := 20) (by norm_num) (by norm_num)
  generalize (p ^ 1; p ^ 20)_∞ = A1 at *
  generalize (p ^ 2; p ^ 20)_∞ = A2 at *
  generalize (p ^ 3; p ^ 20)_∞ = A3 at *
  generalize (p ^ 4; p ^ 20)_∞ = A4 at *
  generalize (p ^ 5; p ^ 20)_∞ = A5 at *
  generalize (p ^ 6; p ^ 20)_∞ = A6 at *
  generalize (p ^ 7; p ^ 20)_∞ = A7 at *
  generalize (p ^ 8; p ^ 20)_∞ = A8 at *
  generalize (p ^ 9; p ^ 20)_∞ = A9 at *
  generalize (p ^ 10; p ^ 20)_∞ = A10 at *
  generalize (p ^ 11; p ^ 20)_∞ = A11 at *
  generalize (p ^ 12; p ^ 20)_∞ = A12 at *
  generalize (p ^ 13; p ^ 20)_∞ = A13 at *
  generalize (p ^ 14; p ^ 20)_∞ = A14 at *
  generalize (p ^ 15; p ^ 20)_∞ = A15 at *
  generalize (p ^ 16; p ^ 20)_∞ = A16 at *
  generalize (p ^ 17; p ^ 20)_∞ = A17 at *
  generalize (p ^ 18; p ^ 20)_∞ = A18 at *
  generalize (p ^ 19; p ^ 20)_∞ = A19 at *
  generalize (p ^ 20; p ^ 20)_∞ = A20 at *
  rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc', eq_comm,
    eq_div_iff (by simp [*])]
  ring

/-- `J_{1,4}J̄_{3,10} = J_{1,5}J_{8,20}`. -/
theorem n77_aj8_prod2 (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    jTheta (p ^ 4) (p ^ 1) * jTheta (p ^ 10) (-p ^ 3) =
      jTheta (p ^ 5) (p ^ 1) * jTheta (p ^ 20) (p ^ 8) := by
  rw [n77_aj8_jpos hp0 (N := 4) 1 3 rfl, n77_aj8_jneg hp0 (N := 10) 3 7 rfl,
    n77_aj8_jpos hp0 (N := 5) 1 4 rfl,
    n77_aj8_jpos hp0 (N := 20) 8 12 rfl,
    n77_aj2_negsplit hp (N := 10) (by norm_num) (r := 3) (by norm_num) 20 6 13 rfl rfl rfl,
    n77_aj2_negsplit hp (N := 10) (by norm_num) (r := 7) (by norm_num) 20 14 17 rfl rfl rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 1 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 3 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 4) (by norm_num) 4 5 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 10) (by norm_num) 10 2 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 1 4 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 4 4 20 (by norm_num) rfl,
    n77_aj2_dis hp (m := 5) (by norm_num) 5 4 20 (by norm_num) rfl]
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.reduceAdd, Nat.reduceMul]
  have a3 := n77_aj2_atom_ne hp (r := 3) (M := 20) (by norm_num) (by norm_num)
  have a7 := n77_aj2_atom_ne hp (r := 7) (M := 20) (by norm_num) (by norm_num)
  have a13 := n77_aj2_atom_ne hp (r := 13) (M := 20) (by norm_num) (by norm_num)
  have a17 := n77_aj2_atom_ne hp (r := 17) (M := 20) (by norm_num) (by norm_num)
  generalize (p ^ 1; p ^ 20)_∞ = A1 at *
  generalize (p ^ 2; p ^ 20)_∞ = A2 at *
  generalize (p ^ 3; p ^ 20)_∞ = A3 at *
  generalize (p ^ 4; p ^ 20)_∞ = A4 at *
  generalize (p ^ 5; p ^ 20)_∞ = A5 at *
  generalize (p ^ 6; p ^ 20)_∞ = A6 at *
  generalize (p ^ 7; p ^ 20)_∞ = A7 at *
  generalize (p ^ 8; p ^ 20)_∞ = A8 at *
  generalize (p ^ 9; p ^ 20)_∞ = A9 at *
  generalize (p ^ 10; p ^ 20)_∞ = A10 at *
  generalize (p ^ 11; p ^ 20)_∞ = A11 at *
  generalize (p ^ 12; p ^ 20)_∞ = A12 at *
  generalize (p ^ 13; p ^ 20)_∞ = A13 at *
  generalize (p ^ 14; p ^ 20)_∞ = A14 at *
  generalize (p ^ 15; p ^ 20)_∞ = A15 at *
  generalize (p ^ 16; p ^ 20)_∞ = A16 at *
  generalize (p ^ 17; p ^ 20)_∞ = A17 at *
  generalize (p ^ 18; p ^ 20)_∞ = A18 at *
  generalize (p ^ 19; p ^ 20)_∞ = A19 at *
  generalize (p ^ 20; p ^ 20)_∞ = A20 at *
  rw [div_mul_div_comm, div_mul_eq_mul_div, mul_div_assoc', eq_comm,
    eq_div_iff (by simp [*])]
  ring

variable {q : ℂ}

lemma n77_aj8_negpow_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a N : ℕ} (hN : 0 < N) :
    jTheta (q ^ N) (-q ^ a) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff (pow_ne_zero N hq0) (n77_aj2_norm_pow hq hN)
    (neg_ne_zero.mpr (pow_ne_zero a hq0))).mp h
  have := neg_zpow_ne_pow_pow hq0 hq a N k
  rw [zpow_natCast] at this
  exact this hk

/-- **H–M (8.17)** (the theta identity for `f₀`):
`J̄_{5,20}J̄_{6,30} − q²J̄_{1,5}J̄_{30,120} = J_{2,20}J_{3,12}`. -/
theorem n77_aj8_hm817 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jTheta (q ^ 20) (-q ^ 5) * jTheta (q ^ 30) (-q ^ 6) -
        q ^ 2 * jTheta (q ^ 5) (-q) * jTheta (q ^ 120) (-q ^ 30) =
      jTheta (q ^ 20) (q ^ 2) * jTheta (q ^ 12) (q ^ 3) := by
  have h := jTheta_hm19 hq0 hq one_ne_zero
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3n : ‖q ^ 3‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have hP := n77_aj8_prod1 hq3 hq3n
  simp only [← pow_mul, pow_one] at hP
  norm_num at hP
  have hr : jTheta (q ^ 30) (-q ^ 27) = jTheta (q ^ 30) (-q ^ 3) :=
    jTheta_eq_of_mul_eq (pow_ne_zero 30 hq0) (n77_aj2_norm_pow hq (by norm_num))
      (neg_ne_zero.mpr (pow_ne_zero 27 hq0)) (by ring)
  simp only [mul_one, one_pow] at h
  rw [hr] at h
  have h0 := n77_aj8_negpow_ne hq0 hq (a := 3) (N := 30) (by norm_num)
  apply mul_right_cancel₀ h0
  linear_combination h - jTheta (q ^ 20) (q ^ 2) * hP

/-- **H–M (8.19)** (the theta identity for `f₁`):
`J̄_{5,20}J̄_{12,30} − q³J̄_{2,5}J̄_{30,120} = J_{6,20}J_{3,12}`. -/
theorem n77_aj8_hm819 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jTheta (q ^ 20) (-q ^ 5) * jTheta (q ^ 30) (-q ^ 12) -
        q ^ 3 * jTheta (q ^ 5) (-q ^ 2) * jTheta (q ^ 120) (-q ^ 30) =
      jTheta (q ^ 20) (q ^ 6) * jTheta (q ^ 12) (q ^ 3) := by
  have h := jTheta_hm19 hq0 hq (pow_ne_zero 6 hq0)
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3n : ‖q ^ 3‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have hP := n77_aj8_prod2 hq3 hq3n
  simp only [← pow_mul, pow_one] at hP
  norm_num at hP
  have n30 : ‖q ^ 30‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have n5 : ‖q ^ 5‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have n20 : ‖q ^ 20‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have n15 : ‖q ^ 15‖ < 1 := n77_aj2_norm_pow hq (by norm_num)
  have e1 : jTheta (q ^ 30) (-q ^ 6 * q ^ 6) = jTheta (q ^ 30) (-q ^ 12) := by ring_nf
  have e2 : jTheta (q ^ 30) (-q ^ 3 * (q ^ 6) ^ 3) = jTheta (q ^ 30) (-q ^ 9) := by
    rw [jTheta_eq_of_mul_eq (pow_ne_zero 30 hq0) n30 (by simp [hq0]) (w := -q ^ 9) (by ring)]
  have e3 : jTheta (q ^ 5) (-q * q ^ 6) = jTheta (q ^ 5) (-q ^ 2) / q ^ 2 := by
    rw [show -q * q ^ 6 = (q ^ 5) ^ 1 * (-q ^ 2) by ring,
      jTheta_pow_mul_eq_div (pow_ne_zero 5 hq0) n5 (by simp [hq0])]
    norm_num
  have e4 : jTheta (q ^ 30) (-q ^ 27 * (q ^ 6) ^ 2) = jTheta (q ^ 30) (-q ^ 9) / q ^ 9 := by
    rw [show -q ^ 27 * (q ^ 6) ^ 2 = (q ^ 30) ^ 1 * (-q ^ 9) by ring,
      jTheta_pow_mul_eq_div (pow_ne_zero 30 hq0) n30 (by simp [hq0])]
    norm_num
  have e5 : jTheta (q ^ 20) (q ^ 2 * (q ^ 6) ^ 2) = jTheta (q ^ 20) (q ^ 6) :=
    jTheta_eq_of_mul_eq (pow_ne_zero 20 hq0) n20 (by simp [hq0]) (by ring)
  have e6 : jTheta (q ^ 15) (q ^ 6 * q ^ 6) = jTheta (q ^ 15) (q ^ 3) :=
    jTheta_eq_of_mul_eq (pow_ne_zero 15 hq0) n15 (by simp [hq0]) (by ring)
  have e7 : jTheta (q ^ 60) (q ^ 12 * (q ^ 6) ^ 2) = jTheta (q ^ 60) (q ^ 24) := by ring_nf
  rw [e1, e2, e3, e4, e5, e6, e7] at h
  have h0 := n77_aj8_negpow_ne hq0 hq (a := 9) (N := 30) (by norm_num)
  apply mul_right_cancel₀ h0
  linear_combination (norm := skip) h - jTheta (q ^ 20) (q ^ 6) * hP
  field_simp
  ring

end MockTheta.N77
