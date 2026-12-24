module

public import MockTheta.R187C
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The sequences `a_m`, `V_e^{(m)}` continued to all integers `m`

`a_m = (−1)^m q^{m(m+1)/2}/(−q; q)_m` for `m ≥ 0`, `a_{−1−i} = −2(−1)^i (−q; q)_i`;
`V^{(m)} = 1 + 2·Σ_{r=1}^{m} c_r` for `m ≥ 0`, `V^{(−1−i)} = 1 − 2·Σ_{r=0}^{i} c_{−r}`, with
`c_n = RK.rk_cz q k n`. They satisfy the recurrences `a_m(1 + q^m) = −a_{m−1}q^m` and
`V^{(m)} − V^{(m−1)} = 2c_m` of v187 Lemma P183 for all integers `m` (when `q ≠ 0` and no
`1 + q^m` vanishes), so the statements of `RK.lemmaP183` apply to them.
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.N75

open MockTheta.RK

variable {F : Type*} [Field F]

/-- `a_m` for all integers `m`. -/
def n75_aZ (q : F) : ℤ → F
  | Int.ofNat n => (-1) ^ n * q ^ (n * (n + 1) / 2) / qPochhammer (-q) q n
  | Int.negSucc i => -2 * (-1) ^ i * qPochhammer (-q) q i

/-- `V_e^{(m)}` (`e = 2k − 1`) for all integers `m`. -/
def n75_VZ (q : F) (k : ℤ) : ℤ → F
  | Int.ofNat n => 1 + 2 * ∑ r ∈ range n, rk_cz q k (r + 1)
  | Int.negSucc i => 1 - 2 * ∑ r ∈ range (i + 1), rk_cz q k (-(r : ℤ))

lemma n75_poch_eq (q : F) (i : ℕ) :
    qPochhammer (-q) q i = ∏ j ∈ range i, (1 + q ^ (j + 1)) := by
  unfold qPochhammer
  exact prod_congr rfl fun j _ ↦ by ring

lemma n75_aZ_nat (q : F) (n : ℕ) :
    n75_aZ q n = (-1) ^ n * q ^ (n * (n + 1) / 2) / qPochhammer (-q) q n := rfl

lemma n75_aZ_neg (q : F) (i : ℕ) :
    n75_aZ q (-1 - i) = -2 * (-1) ^ i * qPochhammer (-q) q i := by
  rw [show (-1 - i : ℤ) = Int.negSucc i by rw [Int.negSucc_eq]; ring]
  rfl

lemma n75_aZ_zero (q : F) : n75_aZ q 0 = 1 := by
  simp [n75_aZ, qPochhammer]

lemma n75_VZ_zero (q : F) (k : ℤ) : n75_VZ q k 0 = 1 := by
  simp [n75_VZ]

lemma n75_VZ_nat (q : F) (k : ℤ) (n : ℕ) :
    n75_VZ q k n = 1 + 2 * ∑ r ∈ range n, rk_cz q k (r + 1) := rfl

lemma n75_tri_succ (m : ℕ) : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [show (m + 1) * (m + 1 + 1) = m * (m + 1) + (m + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

/-- The recurrence `a_m(1 + q^m) = −a_{m−1}q^m` for all integers `m`. -/
lemma n75_aZ_rec {q : F} (hq : q ≠ 0) (hq1 : ∀ m : ℤ, 1 + q ^ m ≠ 0) (m : ℤ) :
    n75_aZ q m * (1 + q ^ m) = -n75_aZ q (m - 1) * q ^ m := by
  have hP : ∀ n, qPochhammer (-q) q n ≠ 0 := fun n ↦ by
    rw [n75_poch_eq, prod_ne_zero_iff]
    intro j _
    have := hq1 ((j + 1 : ℕ) : ℤ)
    rwa [zpow_natCast] at this
  have hPs : ∀ n, qPochhammer (-q) q (n + 1) = qPochhammer (-q) q n * (1 + q ^ (n + 1)) := by
    intro n; rw [n75_poch_eq, n75_poch_eq, prod_range_succ]
  rcases m with n | i
  · rcases n with _ | n
    · rw [show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl]
      simp [n75_aZ, qPochhammer]
      norm_num
    · rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by simp]
      have h1 := hq1 ((n + 1 : ℕ) : ℤ)
      rw [zpow_natCast] at h1
      simp only [n75_aZ, Int.ofNat_eq_natCast, zpow_natCast]
      rw [n75_tri_succ, hPs, pow_succ (-1 : F)]
      field_simp [hP n]
      ring
  · rw [show Int.negSucc i - 1 = Int.negSucc (i + 1) from rfl]
    simp only [n75_aZ, zpow_negSucc]
    have h1 := hq1 ((i + 1 : ℕ) : ℤ)
    rw [zpow_natCast] at h1
    rw [hPs, pow_succ (-1 : F)]
    have : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hq
    field_simp
    ring

/-- The recurrence `V^{(m)} − V^{(m−1)} = 2c_m` for all integers `m`. -/
lemma n75_VZ_rec (q : F) (k m : ℤ) : n75_VZ q k m - n75_VZ q k (m - 1) = 2 * rk_cz q k m := by
  rcases m with n | i
  · rcases n with _ | n
    · rw [show Int.ofNat 0 - 1 = Int.negSucc 0 from rfl]
      simp [n75_VZ]
    · rw [show Int.ofNat (n + 1) - 1 = Int.ofNat n by simp]
      simp only [n75_VZ, sum_range_succ, Int.ofNat_eq_natCast]
      push_cast
      ring
  · rw [show Int.negSucc i - 1 = Int.negSucc (i + 1) from rfl]
    simp only [n75_VZ, sum_range_succ (n := i + 1), Int.negSucc_eq]
    push_cast
    ring_nf

end MockTheta.N75
