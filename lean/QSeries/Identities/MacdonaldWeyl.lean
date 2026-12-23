module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# The Weyl denominator formula of type `Cₙ`

For `z₁, …, zₙ ≠ 0` in a field,
`det (z_i^{j−n} − z_i^{n−j})_{0 ≤ i, j < n} = ∏ᵢ zᵢ⁻¹(1 − zᵢ²) ∏_{i<k} zᵢ⁻¹(1 − zᵢz_k)(1 − zᵢ/z_k)`
(`det_weyl_C`). The proof writes `z^m − z^{−m} = (z − z⁻¹) S_{m−1}(z + z⁻¹)` with the monic
Chebyshev polynomials `S` and reduces to the Vandermonde determinant in `tᵢ = zᵢ + zᵢ⁻¹`.
-/

@[expose] public section

open Polynomial Finset Matrix

namespace QSeries.Macdonald

variable {K : Type*} [Field K]

lemma S_monic_natDegree (m : ℕ) :
    (Chebyshev.S K m).Monic ∧ (Chebyshev.S K m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => simp [Chebyshev.S_zero]
  | 1 => simp [Chebyshev.S_one]
  | m + 2 =>
    obtain ⟨h1, h1'⟩ := ih (m + 1) (by omega)
    obtain ⟨h0, h0'⟩ := ih m (by omega)
    have e : Chebyshev.S K ((m + 2 : ℕ) : ℤ) =
        X * Chebyshev.S K ((m + 1 : ℕ) : ℤ) - Chebyshev.S K (m : ℤ) := by
      push_cast; exact Chebyshev.S_add_two K m
    have hX : (X * Chebyshev.S K ((m + 1 : ℕ) : ℤ)).Monic := monic_X.mul h1
    have hXd : (X * Chebyshev.S K ((m + 1 : ℕ) : ℤ)).natDegree = m + 2 := by
      rw [monic_X.natDegree_mul h1, natDegree_X, h1']; ring
    have hlt : (Chebyshev.S K (m : ℤ)).degree < (X * Chebyshev.S K ((m + 1 : ℕ) : ℤ)).degree := by
      rw [degree_eq_natDegree h0.ne_zero, degree_eq_natDegree hX.ne_zero, h0', hXd]
      exact_mod_cast (by omega : m < m + 2)
    rw [e]
    exact ⟨hX.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt
      (by rw [h0', hXd]; omega), hXd]⟩

lemma S_eval_zpow {z : K} (hz : z ≠ 0) (m : ℕ) :
    (z - z⁻¹) * (Chebyshev.S K m).eval (z + z⁻¹) = z ^ ((m : ℤ) + 1) - z ^ (-((m : ℤ) + 1)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => simp [Chebyshev.S_zero, zpow_neg]
  | 1 =>
    simp only [Nat.cast_one, Chebyshev.S_one, eval_X]
    rw [show (1 : ℤ) + 1 = 2 by norm_num, zpow_neg, zpow_two]
    field_simp
    ring
  | m + 2 =>
    have e : Chebyshev.S K ((m + 2 : ℕ) : ℤ) =
        X * Chebyshev.S K ((m + 1 : ℕ) : ℤ) - Chebyshev.S K (m : ℤ) := by
      push_cast; exact Chebyshev.S_add_two K m
    rw [e, eval_sub, eval_mul, eval_X, mul_sub, mul_left_comm, ih (m + 1) (by omega),
      ih m (by omega)]
    push_cast
    simp only [neg_add, zpow_add₀ hz, zpow_one, zpow_neg]
    field_simp
    ring

/-- **The Weyl denominator formula of type `Cₙ`.** -/
theorem det_weyl_C {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ≠ 0) :
    (of fun i j : Fin n ↦ z i ^ ((j : ℤ) - n) - z i ^ ((n : ℤ) - j)).det =
      (∏ i, (z i)⁻¹ * (1 - z i ^ 2)) *
        ∏ i, ∏ k ∈ Ioi i, (z i)⁻¹ * (1 - z i * z k) * (1 - z i / z k) := by
  set t : Fin n → K := fun i ↦ z i + (z i)⁻¹
  have hE : (of fun i j : Fin n ↦ z i ^ ((j : ℤ) - n) - z i ^ ((n : ℤ) - j)) =
      of fun i j : Fin n ↦ (-(z i - (z i)⁻¹)) *
        ((of fun i j : Fin n ↦ (Chebyshev.S K (j : ℕ)).eval (t i)).submatrix id
          Fin.revPerm) i j := by
    ext i j
    simp only [of_apply, submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    rw [neg_mul, S_eval_zpow (hz i)]
    have : ((n - (j + 1) : ℕ) : ℤ) + 1 = n - j := by have := j.isLt; omega
    rw [this, neg_sub, neg_sub]
  rw [hE, det_mul_column, det_permute', ← det_eval_matrixOfPolynomials_eq_det_vandermonde t
    (fun j ↦ Chebyshev.S K (j : ℕ)) (fun j ↦ (S_monic_natDegree _).2)
    (fun j ↦ (S_monic_natDegree _).1), det_vandermonde, Equiv.Perm.sign_eq_prod_prod_Ioi]
  have hs : ∀ i : Fin n, ∀ k ∈ Ioi i,
      (if Fin.revPerm i < Fin.revPerm k then (1 : ℤˣ) else -1) = -1 :=
    fun i k hk ↦ by
      have : i < k := Finset.mem_Ioi.1 hk
      simp [Fin.rev_lt_rev, this.not_gt]
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hs i)]
  push_cast
  rw [← Finset.prod_mul_distrib (s := univ) (f := fun i ↦ ∏ k ∈ Ioi i, (-1 : K))]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := hz i
    field_simp
    ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have := hz i; have := hz k
    simp only [t]
    field_simp
    ring

end QSeries.Macdonald
