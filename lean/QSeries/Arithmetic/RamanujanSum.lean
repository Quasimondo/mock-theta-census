module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Ramanujan sums: sums of powers of the primitive roots of unity

For a domain `K` with a primitive `n`-th root of unity, `∑_{x primitive} x^k` is the image of the
integer `c_n(k) = ∑_{d ∣ n} μ(n/d) [d ∣ k] d` (`QSeries.RamanujanSum.sum_primitiveRoots_pow`). In
particular it is the same integer in every such domain, in characteristic 0 and in characteristic
`ℓ ∤ n`; `sum_primitiveRoots_eval` gives the same for `∑_{x primitive} q(x)`, `q ∈ ℤ[X]`.
-/

@[expose] public section

namespace QSeries.RamanujanSum

open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- `[n ∣ k] n`. -/
def gsum (k n : ℕ) : ℤ := if n ∣ k then n else 0

/-- The Ramanujan sum `c_n(k) = ∑_{d ∣ n} μ(n/d) [d ∣ k] d`. -/
def ram (n k : ℕ) : ℤ := ∑ x ∈ n.divisorsAntidiagonal, μ x.1 • gsum k x.2

variable {K : Type*} [CommRing K] [IsDomain K]

/-- `∑_{x^n = 1} x^k = [n ∣ k] n`. -/
lemma sum_nthRoots_pow {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (k : ℕ) :
    ∑ x ∈ nthRootsFinset n (1 : K), x ^ k = (gsum k n : K) := by
  by_cases h : n ∣ k
  · obtain ⟨j, rfl⟩ := h
    rw [sum_congr rfl fun x hx ↦ by rw [pow_mul, (mem_nthRootsFinset hn 1).1 hx, one_pow]]
    simp [gsum, hζ.card_nthRootsFinset]
  · have hne : ζ ^ k ≠ 1 := fun h1 ↦ h (hζ.dvd_of_pow_eq_one k h1)
    have hS : ∑ x ∈ nthRootsFinset n (1 : K), ζ ^ k * x ^ k =
        ∑ x ∈ nthRootsFinset n (1 : K), x ^ k := by
      refine sum_nbij' (fun x ↦ ζ * x) (fun x ↦ ζ ^ (n - 1) * x) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_nthRootsFinset hn] at hx ⊢
        rw [mul_pow, hζ.pow_eq_one, hx, one_mul]
      · intro x hx
        simp only [mem_nthRootsFinset hn] at hx ⊢
        rw [mul_pow, ← pow_mul, mul_comm (n - 1), pow_mul, hζ.pow_eq_one, one_pow, hx, one_mul]
      · intro x _
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, hζ.pow_eq_one, one_mul]
      · intro x _
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, hζ.pow_eq_one, one_mul]
      · intro x _
        simp only [mul_pow]
    rw [← mul_sum] at hS
    have h0 : (ζ ^ k - 1) * ∑ x ∈ nthRootsFinset n (1 : K), x ^ k = 0 := by
      rw [sub_mul, hS, one_mul, sub_self]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hne
    · simp [gsum, h, h1]

/-- **Ramanujan sums.** `∑_{x ∈ K primitive n-th root} x^k = c_n(k)`. -/
theorem sum_primitiveRoots_pow {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (k : ℕ) :
    ∑ x ∈ primitiveRoots n K, x ^ k = (ram n k : K) := by
  classical
  have key := (sum_eq_iff_sum_smul_moebius_eq_on (R := K)
    (f := fun m ↦ ∑ x ∈ primitiveRoots m K, x ^ k) (g := fun m ↦ (gsum k m : K))
    {m | m ∣ n} (fun a b hab hb ↦ dvd_trans hab hb)).1 (by
      intro m hm hmn
      simp only [Set.mem_ofPred_eq] at hmn
      have hp : IsPrimitiveRoot (ζ ^ (n / m)) m := by
        have := hζ.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hmn) hm).ne' (Nat.div_dvd_of_dvd hmn)
        rwa [Nat.div_div_self hmn hn.ne'] at this
      rw [← sum_nthRoots_pow hp hm k, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
        sum_biUnion]
      intro i _ j _ hij
      exact IsPrimitiveRoot.disjoint hij) n hn (dvd_refl n)
  rw [← key, ram, Int.cast_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [zsmul_eq_mul, smul_eq_mul, Int.cast_mul]

/-- The integer `∑_k q_k c_n(k)`, the trace of `q(ρ)` from `ℚ(ρ)` to `ℚ`. -/
def trZ (n : ℕ) (q : ℤ[X]) : ℤ := ∑ k ∈ range (q.natDegree + 1), q.coeff k * ram n k

/-- `∑_{x primitive} q(x) = ∑_k q_k c_n(k)`, in every domain with a primitive `n`-th root. -/
theorem sum_primitiveRoots_eval {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (q : ℤ[X]) : ∑ x ∈ primitiveRoots n K, (q.map (Int.castRingHom K)).eval x = (trZ n q : K) := by
  simp_rw [eval_map, eval₂_eq_sum_range, eq_intCast]
  rw [sum_comm, trZ, Int.cast_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sum, sum_primitiveRoots_pow hζ hn, Int.cast_mul]

end QSeries.RamanujanSum
