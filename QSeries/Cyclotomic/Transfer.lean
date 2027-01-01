module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

/-!
# Transfer of integer identities at a root of unity

If an integer polynomial `p` vanishes at a primitive `m`-th root of unity `ζ` of a field of
characteristic `0`, then `Φ_m ∣ p` in `ℤ[X]` (`Φ_m` is the minimal polynomial of `ζ` and is monic),
so `p(q)` is a multiple of `Φ_m(q)` for every element `q` of every commutative ring:

* `cyclotomic_eval_dvd_aeval`: `Φ_m(q) ∣ p(q)`;
* `aeval_eq_zero_of_cyclotomic`: `p(q) = 0` when `Φ_m(q) = 0`;
* `X_pow_dvd_cyclotomic_eval`: in `R[X]` with `char R = ℓ` prime, `ℓ ∤ r`, and `Φ_r(z) = 0`,
  `X^{ℓ−1}` divides `Φ_{ℓr}(z(1 + X))`, since `Φ_{ℓr} = Φ_r^{ℓ−1}` in characteristic `ℓ`.

So an identity proved at a complex root of unity (often analytically) holds exactly at a root
of `Φ_m` in any ring, and modulo `X^{ℓ−1}` at `z(1 + X)` in characteristic `ℓ`.
-/

@[expose] public section

open Polynomial

namespace QSeries.Cyclotomic

/-- If `p ∈ ℤ[X]` vanishes at a primitive `m`-th root of unity in a field of characteristic `0`,
then `Φ_m(q) ∣ p(q)` for every `q` in every commutative ring. -/
theorem cyclotomic_eval_dvd_aeval {K : Type*} [Field K] [CharZero K] {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {p : ℤ[X]} (hp : aeval ζ p = 0)
    {R : Type*} [CommRing R] (q : R) : (cyclotomic m R).eval q ∣ aeval q p := by
  have h1 : cyclotomic m ℤ ∣ p := by
    rw [cyclotomic_eq_minpoly hζ hm]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) hp
  obtain ⟨g, rfl⟩ := h1
  rw [map_mul]
  refine dvd_mul_of_dvd_left (dvd_of_eq ?_) _
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]

/-- If `p ∈ ℤ[X]` vanishes at a primitive `m`-th root of unity in a field of characteristic `0`,
then `p(q) = 0` at every root `q` of `Φ_m` in every commutative ring. -/
theorem aeval_eq_zero_of_cyclotomic {K : Type*} [Field K] [CharZero K] {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {p : ℤ[X]} (hp : aeval ζ p = 0)
    {R : Type*} [CommRing R] {q : R} (hq : (cyclotomic m R).IsRoot q) : aeval q p = 0 := by
  obtain ⟨g, hg⟩ := cyclotomic_eval_dvd_aeval hζ hm hp q
  rw [hg, hq.eq_zero, zero_mul]

/-- In characteristic `ℓ`, for `ℓ ∤ r` and a root `z` of `Φ_r`, `X^{ℓ−1} ∣ Φ_{ℓr}(z(1 + X))`
in `R[X]`. -/
theorem X_pow_dvd_cyclotomic_eval {R : Type*} [CommRing R] {ℓ : ℕ} [Fact ℓ.Prime] [CharP R ℓ]
    {r : ℕ} (hr : ¬ ℓ ∣ r) {z : R} (hz : (cyclotomic r R).IsRoot z) :
    (X : R[X]) ^ (ℓ - 1) ∣ (cyclotomic (ℓ * r) R[X]).eval (C z * (1 + X)) := by
  have e := cyclotomic_mul_prime_pow_eq R[X] hr (k := 1) one_pos
  rw [pow_one, pow_zero] at e
  rw [e, eval_pow]
  refine pow_dvd_pow_of_dvd ?_ _
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, ← map_cyclotomic r (C : R →+* R[X]), eval_map,
    ← coe_evalRingHom, hom_eval₂]
  have : (evalRingHom (0 : R)).comp C = RingHom.id R := by ext; simp
  rw [this, ← eval, coe_evalRingHom]
  simpa using hz.eq_zero

end QSeries.Cyclotomic
