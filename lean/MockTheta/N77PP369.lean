module

public import MockTheta.N77PT303
public import QSeries.Arithmetic.RamanujanSum
import Mathlib.Tactic

/-!
# v273 Lemma P369: divisibility by `ℓ` in `ℤ[ρ]` through traces

`Tr(x ρ^{−i})` for `x = q(ρ)` is the sum of the conjugates `∑_{ζ primitive} q(ζ) ζ^{−i}`
(`n77_pp_tr`); it is the integer `trZ r (q X^{(r−1)i})` (Ramanujan sums,
`QSeries.RamanujanSum.sum_primitiveRoots_eval`).
-/

@[expose] public section

namespace MockTheta.N77

open Finset Polynomial QSeries.RamanujanSum

/-- `Tr(q(ρ) ρ^{−i})`, the sum of the conjugates of `q(ρ) ρ^{−i}` over the primitive `r`-th roots
of unity in `ℂ`. -/
noncomputable def n77_pp_tr (r : ℕ) (q : ℤ[X]) (i : ℕ) : ℂ :=
  ∑ ζ ∈ primitiveRoots r ℂ, aeval ζ q * ζ⁻¹ ^ i

lemma n77_pp_inv_pow {K : Type*} [Field K] {x : K} {r : ℕ} (hx : x ^ r = 1) (hr : 0 < r)
    (i : ℕ) : x⁻¹ ^ i = x ^ ((r - 1) * i) := by
  have h : x ^ (r - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel hr, hx]
  rw [pow_mul, ← eq_inv_of_mul_eq_one_left h]

/-- `∑_{x primitive} q(x) x^{−i}` is the integer `trZ r (q X^{(r−1)i})`, in every field with a
primitive `r`-th root of unity. -/
lemma n77_pp_trsum {K : Type*} [Field K] {ζ : K} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (q : ℤ[X]) (i : ℕ) :
    ∑ x ∈ primitiveRoots r K, (q.map (Int.castRingHom K)).eval x * x⁻¹ ^ i =
      (trZ r (q * X ^ ((r - 1) * i)) : K) := by
  rw [← sum_primitiveRoots_eval hζ hr]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := (mem_primitiveRoots hr).1 hx
  rw [Polynomial.map_mul, eval_mul, Polynomial.map_pow, map_X, eval_pow, eval_X,
    n77_pp_inv_pow hx'.pow_eq_one hr]

/-- `Tr(q(ρ) ρ^{−i}) = trZ r (q X^{(r−1)i})`: the trace is an integer. -/
lemma n77_pp_tr_eq {r : ℕ} (hr : 0 < r) (q : ℤ[X]) (i : ℕ) :
    n77_pp_tr r q i = (trZ r (q * X ^ ((r - 1) * i)) : ℂ) := by
  rw [n77_pp_tr, ← n77_pp_trsum (Complex.isPrimitiveRoot_exp r hr.ne') hr]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [aeval_def, algebraMap_int_eq, eval_map]

/-- A primitive `r`-th root of unity in `\bar 𝔽_ℓ`, `ℓ ∤ r`. -/
lemma n77_pp_exists_prim {r ℓ : ℕ} [Fact ℓ.Prime] (hr : 0 < r) (hlr : ¬ ℓ ∣ r) :
    ∃ ζ : n77_pp_Fb ℓ, IsPrimitiveRoot ζ r := by
  have : NeZero (r : n77_pp_Fb ℓ) :=
    ⟨fun h0 ↦ hlr ((CharP.cast_eq_zero_iff (n77_pp_Fb ℓ) ℓ r).1 h0)⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic r (n77_pp_Fb ℓ))
    (degree_cyclotomic_pos r _ hr).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

/-- **Lemma P369** (v273). Let `ℓ` be a prime not dividing `r` and `x = q(ρ) ∈ ℤ[ρ]`. Then
`ℓ ∣ x` in `ℤ[ρ]` exactly if `ℓ ∣ Tr(x ρ^{−i})` for all `0 ≤ i < r`.

Scope: `Tr(x ρ^{−i})` is `n77_pp_tr r q i`, the sum of the conjugates over the primitive `r`-th
roots of unity (an integer, `n77_pp_tr_eq`); `ℓ ∣ x` in `ℤ[ρ]` is `n77_pp_Dvd ℓ q ρ`. The proof
works in `\bar 𝔽_ℓ` (Lagrange interpolation at the primitive roots) instead of the discriminant.

[formalises: v273 Lemma P369] -/
theorem n77_pp_lemmaP369 {r ℓ : ℕ} (hr : 0 < r) (hℓ : ℓ.Prime) (hlr : ¬ ℓ ∣ r) {ρ : ℂ}
    (hρ : IsPrimitiveRoot ρ r) (q : ℤ[X]) :
    n77_pp_Dvd ℓ q ρ ↔ ∀ i < r, ∃ t : ℤ, n77_pp_tr r q i = ℓ * t := by
  classical
  have := Fact.mk hℓ
  set K := n77_pp_Fb ℓ
  obtain ⟨ζ, hζ⟩ := n77_pp_exists_prim (ℓ := ℓ) hr hlr
  have hT : ∀ i, (trZ r (q * X ^ ((r - 1) * i)) : K) =
      ∑ x ∈ primitiveRoots r K, (q.map (Int.castRingHom K)).eval x * x⁻¹ ^ i :=
    fun i ↦ (n77_pp_trsum hζ hr q i).symm
  rw [n77_pp_dvd_iff_modL hr hρ, ← not_not (a := n77_pp_ModL r ℓ q), n77_pp_modL_iff_hub hr hlr]
  simp_rw [n77_pp_tr_eq hr]
  constructor
  · intro h i _
    simp only [not_exists, not_and, ne_eq, not_not] at h
    have h0 : (trZ r (q * X ^ ((r - 1) * i)) : K) = 0 := by
      rw [hT]
      exact sum_eq_zero fun x hx ↦ by rw [h x ((mem_primitiveRoots hr).1 hx), zero_mul]
    obtain ⟨t, ht⟩ := (CharP.intCast_eq_zero_iff K ℓ _).1 h0
    exact ⟨t, by rw [ht]; push_cast; ring⟩
  · intro h ⟨x1, hx1, hne⟩
    have hP : x1 ∈ primitiveRoots r K := (mem_primitiveRoots hr).2 hx1
    have hz : ∀ i < r, ∑ x ∈ primitiveRoots r K,
        (q.map (Int.castRingHom K)).eval x * x⁻¹ ^ i = 0 := by
      intro i hi
      obtain ⟨t, ht⟩ := h i hi
      have ht' : trZ r (q * X ^ ((r - 1) * i)) = ℓ * t := by exact_mod_cast ht
      rw [← hT, ht', Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
    set f : K[X] := ∏ y ∈ (primitiveRoots r K).erase x1, (X - C y⁻¹)
    have hdeg : f.natDegree < r := by
      refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
      rw [sum_congr rfl fun y _ ↦ natDegree_X_sub_C (y⁻¹), sum_const, smul_eq_mul, mul_one,
        card_erase_of_mem hP, hζ.card_primitiveRoots]
      have := Nat.totient_le r
      omega
    have hsum : ∑ x ∈ primitiveRoots r K, (q.map (Int.castRingHom K)).eval x * f.eval x⁻¹ = 0 := by
      simp_rw [eval_eq_sum_range' hdeg, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i hi ↦ ?_
      calc _ = f.coeff i * ∑ x ∈ primitiveRoots r K,
            (q.map (Int.castRingHom K)).eval x * x⁻¹ ^ i := by
              rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
        _ = 0 := by rw [hz i (mem_range.1 hi), mul_zero]
    rw [sum_eq_single x1 (fun x hx hx1' ↦ ?_) (fun h ↦ absurd hP h)] at hsum
    · rcases mul_eq_zero.1 hsum with h1 | h1
      · exact hne h1
      · rw [eval_prod, prod_eq_zero_iff] at h1
        obtain ⟨y, hy, hy0⟩ := h1
        rw [eval_sub, eval_X, eval_C, sub_eq_zero, inv_inj] at hy0
        exact (ne_of_mem_erase hy) hy0.symm
    · rw [eval_prod, prod_eq_zero (mem_erase.2 ⟨hx1', hx⟩) (by rw [eval_sub, eval_X, eval_C,
        sub_self]), mul_zero]

end MockTheta.N77
