module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import QSeries.Cyclotomic.Window
import Mathlib.Tactic

/-!
# Products of powers of distinct cyclotomic polynomials

Divisor polynomials of the form `g = ∏_{d ∈ S} Φ_{f(d)}^{e(d)}` (with `f` injective on `S`).

* `prod_cyclotomic_pow_dvd_int`, `prod_cyclotomic_pow_dvd`: `g ∣ P` in `ℤ[X]`, resp. in `K[X]` for
  a field of characteristic zero, as soon as every factor `Φ_{f(d)}^{e(d)}` divides `P`. Distinct
  cyclotomic polynomials are coprime over `ℚ` (not over `ℤ`: `Φ₁ = X − 1`, `Φ₂ = X + 1`); over `ℤ`
  the product is monic, so divisibility descends from `ℚ[X]`.
* `monic_prod_cyclotomic_pow`, `natDegree_prod_cyclotomic_pow`: `g` is monic of degree
  `Σ_{d ∈ S} e(d) φ(f(d))`.
* `cyclotomic_pow_dvd_of_forall_isPrimitiveRoot`: `Φ_d^e ∣ P` in `K[X]` (`K` a field with a
  primitive `d`-th root of unity) as soon as every primitive `d`-th root `ζ` is a root of `P` of
  multiplicity at least `e`.
* `X_sub_C_pow_dvd_prod_window`: the root-level window count. If `f n` vanishes at `ζ` whenever
  `ηⁿ⁺¹ = t` (`η` a primitive `d`-th root of unity, `tᵈ = 1`), then `(X − ζ)^{⌊M/d⌋}` divides
  `∏_{i<L} f(a + i)` for `L ≥ M`.
* `map_dvd_of_monic_of_injective`: a monic integer divisor of `P.map ι` divides `P`, for an
  injective ring map `ι : S →+* T` (e.g. from `ℤ[ω]` to `ℂ`). Together with the previous item:
  cyclotomic divisibility over a subring of `ℂ` can be checked at the roots in `ℂ`.
-/

@[expose] public section

open Finset Polynomial

namespace QSeries.Cyclotomic

lemma monic_prod_cyclotomic_pow (R : Type*) [CommRing R] (S : Finset ℕ) (f e : ℕ → ℕ) :
    (∏ d ∈ S, cyclotomic (f d) R ^ e d).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ R).pow _

lemma natDegree_prod_cyclotomic_pow (R : Type*) [CommRing R] [Nontrivial R] (S : Finset ℕ)
    (f e : ℕ → ℕ) :
    (∏ d ∈ S, cyclotomic (f d) R ^ e d).natDegree = ∑ d ∈ S, e d * (f d).totient := by
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ (cyclotomic.monic _ R).pow _]
  exact sum_congr rfl fun d _ ↦ by
    rw [(cyclotomic.monic _ R).natDegree_pow, natDegree_cyclotomic, mul_comm]

/-- In a field of characteristic zero, distinct cyclotomic polynomials are coprime. -/
lemma isCoprime_cyclotomic (K : Type*) [Field K] [CharZero K] {n m : ℕ} (h : n ≠ m) :
    IsCoprime (cyclotomic n K) (cyclotomic m K) := by
  have := (cyclotomic.isCoprime_rat h).map (Polynomial.mapRingHom (algebraMap ℚ K))
  simpa [map_cyclotomic] using this

/-- In `K[X]`, `K` a field of characteristic zero, `∏_{d ∈ S} Φ_{f(d)}^{e(d)} ∣ P` if `f` is
injective on `S` and every factor divides `P`. -/
theorem prod_cyclotomic_pow_dvd (K : Type*) [Field K] [CharZero K] {S : Finset ℕ} {f e : ℕ → ℕ}
    (hf : Set.InjOn f S) {P : K[X]} (h : ∀ d ∈ S, cyclotomic (f d) K ^ e d ∣ P) :
    ∏ d ∈ S, cyclotomic (f d) K ^ e d ∣ P :=
  prod_dvd_of_coprime (fun _ ha _ hb hab ↦
    (isCoprime_cyclotomic K fun h ↦ hab (hf ha hb h)).pow) h

/-- In `ℤ[X]`, `∏_{d ∈ S} Φ_{f(d)}^{e(d)} ∣ P` if `f` is injective on `S` and every factor
divides `P`. -/
theorem prod_cyclotomic_pow_dvd_int {S : Finset ℕ} {f e : ℕ → ℕ} (hf : Set.InjOn f S)
    {P : ℤ[X]} (h : ∀ d ∈ S, cyclotomic (f d) ℤ ^ e d ∣ P) :
    ∏ d ∈ S, cyclotomic (f d) ℤ ^ e d ∣ P := by
  rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _)
    (monic_prod_cyclotomic_pow ℤ S f e), Polynomial.map_prod]
  simp only [Polynomial.map_pow, map_cyclotomic]
  exact prod_cyclotomic_pow_dvd ℚ hf fun d hd ↦ by
    simpa [map_cyclotomic] using Polynomial.map_dvd (Int.castRingHom ℚ) (h d hd)

/-- `Φ_d^e ∣ P` in `K[X]` if `(X − ζ)^e ∣ P` for every primitive `d`-th root of unity `ζ ∈ K`,
provided the field `K` contains one. -/
theorem cyclotomic_pow_dvd_of_forall_isPrimitiveRoot {K : Type*} [Field K]
    {d : ℕ} {μ : K} (hμ : IsPrimitiveRoot μ d) (e : ℕ) {P : K[X]}
    (h : ∀ ζ : K, IsPrimitiveRoot ζ d → (X - C ζ) ^ e ∣ P) : cyclotomic d K ^ e ∣ P := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hμ, ← prod_pow]
  exact prod_dvd_of_coprime (fun a _ b _ hab ↦
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hab).isUnit).pow)
    fun ζ hζ ↦ h ζ ((mem_primitiveRoots hd).1 hζ)

/-- **Root-level window count.** Let `η` be a primitive `d`-th root of unity and `tᵈ = 1`. If
`f n` has the root `ζ` whenever `ηⁿ⁺¹ = t`, then `(X − ζ)^{⌊M/d⌋} ∣ ∏_{i<L} f(a + i)` for every
window of length `L ≥ M`. -/
theorem X_sub_C_pow_dvd_prod_window {K : Type*} [CommRing K] [IsDomain K] {ζ η t : K} {d : ℕ}
    (hd : 0 < d) (hη : IsPrimitiveRoot η d) (ht : t ^ d = 1) (f : ℕ → K[X])
    (hf : ∀ n, η ^ (n + 1) = t → (f n).IsRoot ζ) {M L : ℕ} (hL : M ≤ L) (a : ℕ) :
    (X - C ζ) ^ (M / d) ∣ ∏ i ∈ range L, f (a + i) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨n0, hn0, hn0t⟩ := hη.eq_pow_of_pow_eq_one ht
  refine (pow_dvd_pow _ (div_le_window_count (a := a) (e := d - n0) hL)).trans
    (pow_dvd_prod_window (c := X - C ζ) (p := d) (e := d - n0) f (fun i hi ↦ ?_) L a)
  rw [dvd_iff_isRoot]
  apply hf
  obtain ⟨m, hm⟩ := hi
  have h1 : η ^ (i + 1) * η ^ (d - n0) = η ^ n0 * η ^ (d - n0) := by
    rw [← pow_add, ← pow_add, show i + 1 + (d - n0) = i + (d - n0) + 1 by omega, hm, pow_mul,
      hη.pow_eq_one, one_pow, show n0 + (d - n0) = d by omega, hη.pow_eq_one]
  rw [← hn0t]
  exact mul_right_cancel₀ (pow_ne_zero _ (hη.ne_zero hd.ne')) h1

/-- A monic integer polynomial `g` divides `P ∈ S[X]` if its image divides `P.map ι` for an
injective ring map `ι : S →+* T`. -/
theorem map_dvd_of_monic_of_injective {S T : Type*} [CommRing S] [CommRing T] (ι : S →+* T)
    (hι : Function.Injective ι) {g : ℤ[X]} (hg : g.Monic) {P : S[X]}
    (h : g.map (Int.castRingHom T) ∣ P.map ι) : g.map (Int.castRingHom S) ∣ P := by
  rw [← map_dvd_map ι hι (hg.map _), Polynomial.map_map,
    show ι.comp (Int.castRingHom S) = Int.castRingHom T from RingHom.ext_int _ _]
  exact h

end QSeries.Cyclotomic
