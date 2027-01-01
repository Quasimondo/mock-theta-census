module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Cyclotomic factors of `1 − Xⁿ` and `1 + Xⁿ`

* `cyclotomic_dvd_one_sub_X_pow`: `Φ_d ∣ 1 − Xⁿ` if `d ∣ n`;
* `cyclotomic_two_mul_dvd_one_add_X_pow`: `Φ_{2r} ∣ 1 + Xⁿ` if `n ≡ r (mod 2r)`, i.e. `n` is an
  odd multiple of `r`.

Both over any commutative ring. These are the factors of `q`-Pochhammer symbols
`(±Xˢ; X^δ)_n = ∏_{i<n} (1 ∓ X^{s+δi})`.
-/

@[expose] public section

open Polynomial

namespace QSeries.Cyclotomic

variable (R : Type*) [CommRing R]

/-- `Φ_d ∣ 1 − Xⁿ` whenever `d ∣ n`. -/
theorem cyclotomic_dvd_one_sub_X_pow {d n : ℕ} (h : d ∣ n) : cyclotomic d R ∣ 1 - X ^ n := by
  refine dvd_neg.1 ?_
  rw [neg_sub]
  refine (cyclotomic.dvd_X_pow_sub_one d R).trans ?_
  obtain ⟨k, rfl⟩ := h
  have := sub_dvd_pow_sub_pow ((X : R[X]) ^ d) 1 k
  rwa [one_pow, ← pow_mul] at this

/-- `Φ_{2r} ∣ Xʳ + 1` over `ℤ`. -/
lemma cyclotomic_two_mul_dvd_X_pow_add_one_int {r : ℕ} (hr : 0 < r) :
    cyclotomic (2 * r) ℤ ∣ (X : ℤ[X]) ^ r + 1 := by
  have h1 : ((X : ℤ[X]) ^ r - 1) * cyclotomic (2 * r) ℤ ∣ X ^ (2 * r) - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.2 ⟨⟨2, by ring⟩, by omega⟩)
  have h2 : (X : ℤ[X]) ^ (2 * r) - 1 = (X ^ r - 1) * (X ^ r + 1) := by ring
  rw [h2] at h1
  have hne : (X : ℤ[X]) ^ r - 1 ≠ 0 := X_pow_sub_C_ne_zero hr 1
  exact (mul_dvd_mul_iff_left hne).1 h1

/-- `Φ_{2r} ∣ 1 + Xⁿ` whenever `n` is an odd multiple of `r`, i.e. `n ≡ r (mod 2r)`. -/
theorem cyclotomic_two_mul_dvd_one_add_X_pow {r n : ℕ} (hr : 0 < r) (h : n % (2 * r) = r) :
    cyclotomic (2 * r) R ∣ 1 + X ^ n := by
  have hn : n = r * (2 * (n / (2 * r)) + 1) := by
    have := Nat.div_add_mod n (2 * r)
    rw [h] at this
    linarith [this]
  set t := n / (2 * r)
  have hZ : cyclotomic (2 * r) ℤ ∣ 1 + (X : ℤ[X]) ^ n := by
    have h4 : (X : ℤ[X]) ^ r + 1 ∣ (X ^ r) ^ (2 * t + 1) + 1 ^ (2 * t + 1) :=
      Odd.add_dvd_pow_add_pow _ _ (odd_two_mul_add_one t)
    rw [one_pow, ← pow_mul, ← hn] at h4
    rw [add_comm]; exact (cyclotomic_two_mul_dvd_X_pow_add_one_int hr).trans h4
  have := Polynomial.map_dvd (Int.castRingHom R) hZ
  simpa [map_cyclotomic] using this

end QSeries.Cyclotomic
