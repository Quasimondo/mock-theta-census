module

public import QSeries.Cyclotomic.Transfer
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

/-!
# Reducing a complex root of unity to a chosen root in characteristic `ℓ`

Let `p ∈ ℂ` be a primitive root of unity of order `r·ℓ^a` (`ℓ` prime) and `x₀` a primitive `r`-th
root of unity in a field `k` of characteristic `ℓ`. Then there are a domain `D` of characteristic
`ℓ` and a ring homomorphism `f` from the ring `ℤ̄` of algebraic integers of `ℂ` to `D` such that
`f(p)` satisfies every integer polynomial relation of `x₀`
(`exists_reduction_of_primitiveRoot`).

So among the primes of `ℤ̄` above `ℓ` one may choose the one at which `p` reduces to a root of
a given irreducible factor of `Φ_r` modulo `ℓ` (the minimal polynomial of `x₀`), not only some
root of `Φ_r`. Proof: `q ↦ q(p^{ℓ^a})` maps `ℤ[X]` to `ℤ̄` with kernel `(Φ_r)`, which lies in the
prime ideal `𝔪 = {q : q(x₀) = 0}`; a prime `𝔔` of `ℤ̄` over `𝔪` exists because `ℤ̄` is integral
over `ℤ[X]` (lying over); and in the domain `ℤ̄ ⧸ 𝔔` of characteristic `ℓ`,
`q(p)^{ℓ^a} = q(p^{ℓ^a}) = 0`.
-/

@[expose] public section

open Polynomial

namespace QSeries.Cyclotomic

/-- In characteristic `ℓ`: `q(y^{ℓ^a}) = q(y)^{ℓ^a}` for `q ∈ ℤ[X]`. -/
lemma eval₂_int_pow_prime_pow {D : Type*} [CommRing D] (ℓ : ℕ) [Fact ℓ.Prime] [CharP D ℓ]
    (a : ℕ) (q : ℤ[X]) (y : D) :
    q.eval₂ (Int.castRingHom D) (y ^ ℓ ^ a) = q.eval₂ (Int.castRingHom D) y ^ ℓ ^ a := by
  have e := hom_eval₂ q (Int.castRingHom D) (iterateFrobenius D ℓ a) y
  rw [iterateFrobenius_def, iterateFrobenius_def,
    RingHom.ext_int ((iterateFrobenius D ℓ a).comp (Int.castRingHom D)) (Int.castRingHom D)] at e
  exact e.symm

/-- **Reduction to a chosen root.** For a primitive root of unity `p ∈ ℂ` of order `r·ℓ^a` and a
primitive `r`-th root of unity `x₀` in a field of characteristic `ℓ`, there is a ring homomorphism
`f` from the algebraic integers to a domain of characteristic `ℓ` with `q(f(p)) = 0` for every
`q ∈ ℤ[X]` with `q(x₀) = 0`. -/
theorem exists_reduction_of_primitiveRoot {ℓ r a : ℕ} (hℓ : ℓ.Prime) (hr : 0 < r) {p : ℂ}
    (hp : IsPrimitiveRoot p (r * ℓ ^ a)) (hpi : IsIntegral ℤ p) {k : Type} [Field k] {x0 : k}
    (hx0 : IsPrimitiveRoot x0 r) (hk : (ℓ : k) = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (f : integralClosure ℤ ℂ →+* D),
      ((ℓ : D) = 0) ∧ ∀ q : ℤ[X], q.eval₂ (Int.castRingHom k) x0 = 0 →
        q.eval₂ (Int.castRingHom D) (f ⟨p, hpi⟩) = 0 := by
  have hL0 : 0 < ℓ ^ a := pow_pos hℓ.pos a
  set S := integralClosure ℤ ℂ
  let P : S := ⟨p, hpi⟩
  have hval : Function.Injective (S.val : S → ℂ) := Subtype.val_injective
  have hprim : IsPrimitiveRoot (p ^ ℓ ^ a) r := by
    have := hp.pow_of_dvd hL0.ne' (Dvd.intro_left r rfl)
    rwa [Nat.mul_div_cancel _ hL0] at this
  let φ : ℤ[X] →+* S := eval₂RingHom (Int.castRingHom S) (P ^ ℓ ^ a)
  let ψ : ℤ[X] →+* k := eval₂RingHom (Int.castRingHom k) x0
  have hx0root : (cyclotomic r k).IsRoot x0 := hx0.isRoot_cyclotomic hr
  -- the kernel of `φ` lies in the kernel of `ψ`
  have hker : RingHom.ker φ ≤ RingHom.ker ψ := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    have h1 : aeval (p ^ ℓ ^ a) q = 0 := by
      have := congrArg (S.val : S → ℂ) hq
      rw [map_zero] at this
      rw [← this]
      change _ = S.val.toRingHom (eval₂ (Int.castRingHom S) (P ^ ℓ ^ a) q)
      rw [hom_eval₂, aeval_def]
      congr 1
    have := aeval_eq_zero_of_cyclotomic hprim hr h1 hx0root
    rwa [aeval_def] at this
  let : Algebra ℤ[X] S := φ.toAlgebra
  have halg : algebraMap ℤ[X] S = φ := rfl
  have : IsScalarTower ℤ ℤ[X] S := IsScalarTower.of_algebraMap_eq fun n ↦ by
    rw [halg]; simp [φ]
  have : Algebra.IsIntegral ℤ[X] S := ⟨fun s ↦ (Algebra.IsIntegral.isIntegral (R := ℤ) s).tower_top⟩
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S)
    (RingHom.ker ψ) (by rw [halg]; exact hker)
  have hmem : ∀ q : ℤ[X], ψ q = 0 → φ q ∈ Q := fun q hq ↦ by
    have : q ∈ Q.under ℤ[X] := by rw [hQ]; exact (RingHom.mem_ker).2 hq
    exact this
  let f : S →+* S ⧸ Q := Ideal.Quotient.mk Q
  have hℓD : ((ℓ : ℕ) : S ⧸ Q) = 0 := by
    have h1 : ψ (C (ℓ : ℤ)) = 0 := by simp [ψ, hk]
    have h2 := hmem _ h1
    have h3 : φ (C (ℓ : ℤ)) = (ℓ : S) := by simp [φ]
    rw [h3] at h2
    have := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rwa [map_natCast] at this
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : CharP (S ⧸ Q) ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 hℓD
  refine ⟨S ⧸ Q, inferInstance, inferInstance, f, hℓD, fun q hq ↦ ?_⟩
  have h1 : f (φ q) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hmem q hq)
  have h2 : f (φ q) = q.eval₂ (Int.castRingHom (S ⧸ Q)) (f P ^ ℓ ^ a) := by
    change f (eval₂ (Int.castRingHom S) (P ^ ℓ ^ a) q) = _
    rw [hom_eval₂, map_pow, RingHom.ext_int (f.comp (Int.castRingHom S)) (Int.castRingHom _)]
  rw [h2, eval₂_int_pow_prime_pow] at h1
  exact pow_eq_zero_iff (pow_pos hℓ.pos a).ne' |>.1 h1

end QSeries.Cyclotomic

end
