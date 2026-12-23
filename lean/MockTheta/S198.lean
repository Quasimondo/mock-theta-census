module

public import MockTheta.S197
public import MockTheta.Theorem215
public import MockTheta.ForMathlib.GaussAlternating
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean

/-!
# v198 Lemma P210: `𝒜_j` from the `A′_{j+i}`

In `K[[s]]`, `Q = s²`: `𝒜_j = (−Q)∞·Σ_{i≥0} (−1)ⁱ·A′_{j+i}/(Q)_i` for every integer `j`
(`𝒜 = ZS.Acal`, `A′ = ZS.Ap`). v198 compares coefficients of `t` in
`1/(t²; Q²)∞ = Σ_i ((−t)ⁱ/(Q)_i)·1/(t)∞`; the coefficient of `t^L` is
`Σ_{i+M=L} (−1)ⁱ/((Q)_i(Q)_M) = [L; ·]`-alternating sum `/(Q)_L`, which is Gauss's
`(Q; Q²)_{L/2}/(Q)_L = 1/(Q²; Q²)_{L/2}` for even `L` and `0` for odd `L`
(`qChooseAltSum_even`, `qChooseAltSum_odd`). The exchange of the sums is over the antidiagonals.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- `(q; q)_{2N} = (q; q²)_N·(q²; q²)_N`. -/
lemma rk_poch_even (q : K⟦X⟧) (N : ℕ) : (q; q)_(2 * N) = (q; q ^ 2)_N * (q ^ 2; q ^ 2)_N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ']
    ring

lemma rk_Pinv_even (N : ℕ) : (Pinv (2 * N) : K⟦X⟧) * ((X : K⟦X⟧) ^ 2; (X ^ 2) ^ 2)_N = P2 N := by
  have h1 := poch_mul_Pinv (K := K) (2 * N)
  have h2 := poch_mul_P2 (K := K) N
  rw [rk_poch_even] at h1
  rw [← pow_mul] at h1
  calc _ = Pinv (2 * N) * ((X : K⟦X⟧) ^ 2; (X ^ 2) ^ 2)_N * (((X ^ 4 : K⟦X⟧); X ^ 4)_N * P2 N) := by
        rw [h2, mul_one]
    _ = P2 N * (((X : K⟦X⟧) ^ 2; X ^ (2 * 2))_N * ((X ^ 2) ^ 2; X ^ (2 * 2))_N * Pinv (2 * N)) := by
        rw [← pow_mul, show (2 * 2 : ℕ) = 4 by rfl]; ring
    _ = P2 N := by
        rw [show ((X : K⟦X⟧) ^ 2) ^ 2 = X ^ (2 * 2) by rw [← pow_mul], h1, mul_one]

/-- `c_L = Σ_{i+M=L} (−1)ⁱ/((Q)_i(Q)_M)`. -/
lemma rk_cL (L : ℕ) : ∑ i ∈ range (L + 1), ((-1) ^ i * Pinv i * Pinv (L - i) : K⟦X⟧) =
    if Even L then P2 (L / 2) else 0 := by
  have e : ∑ i ∈ range (L + 1), ((-1) ^ i * Pinv i * Pinv (L - i) : K⟦X⟧) =
      Pinv L * qChooseAltSum ((X : K⟦X⟧) ^ 2) L := by
    rw [qChooseAltSum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have := Pinv_mul_Pinv (K := K) L i (Nat.lt_succ_iff.1 (mem_range.1 hi))
    linear_combination (-1) ^ i * this
  rw [e]
  split_ifs with h
  · obtain ⟨N, rfl⟩ := h
    rw [show N + N = 2 * N by ring, qChooseAltSum_even, Nat.mul_div_cancel_left _ two_pos,
      rk_Pinv_even]
  · obtain ⟨N, rfl⟩ := Nat.not_even_iff_odd.1 h
    rw [qChooseAltSum_odd, mul_zero]

/-- The double series `Σ_{i,M} (−1)ⁱΩ′(M + i + j)/((Q)_i(Q)_M)`. -/
noncomputable def rk_F210 (j : ℤ) (p : ℕ × ℕ) : K⟦X⟧ :=
  (-1) ^ p.1 * Pinv p.1 * (Pinv p.2 * Ωp ((p.2 : ℤ) + (j + p.1)))

lemma rk_summable_F210 (j : ℤ) : Summable (rk_F210 (K := K) j) := by
  refine summable_of_dvd' (n := fun p : ℕ × ℕ ↦ 2 * ((p.2 : ℤ) + (j + p.1)).toNat) ?_ fun p ↦
    Dvd.dvd.mul_left (Dvd.dvd.mul_left (X_pow_dvd_Ωp _) _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine ((Set.finite_Iic (b + j.natAbs)).prod (Set.finite_Iic (b + j.natAbs))).subset
    fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_prod, Set.mem_Iic] at hp ⊢
  omega

lemma rk_F210_anti (j : ℤ) : HasSum (fun L : ℕ ↦
    (if Even L then P2 (L / 2) else 0) * (Ωp ((L : ℤ) + j) : K⟦X⟧)) (∑' p, rk_F210 j p) := by
  have h2 := hasSum_antidiag (rk_summable_F210 (K := K) j).hasSum
  refine h2.congr_fun fun L ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ rk_F210 (K := K) j (a, b)),
    ← rk_cL, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [rk_F210]
  rw [show ((L - i : ℕ) : ℤ) + (j + i) = (L : ℤ) + j by push_cast [this]; ring]
  ring

lemma rk_ml (c : K⟦X⟧) {f : ℕ → K⟦X⟧} {a : K⟦X⟧} (h : HasSum f a) :
    HasSum (fun n ↦ c * f n) (c * a) := h.mul_left c

lemma rk_F210_even (j : ℤ) : HasSum (fun L : ℕ ↦
    (if Even L then P2 (L / 2) else 0) * (Ωp ((L : ℤ) + j) : K⟦X⟧))
      (∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + j)) := by
  set F : ℕ → K⟦X⟧ := fun L ↦ (if Even L then P2 (L / 2) else 0) * Ωp ((L : ℤ) + j) with hF
  have he : HasSum (fun N : ℕ ↦ F (2 * N)) (∑' N : ℕ, P2 N * Ωp (2 * (N : ℤ) + j)) := by
    refine (hasSum_Acal (K := K) j).congr_fun fun N ↦ ?_
    rw [hF]
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have ho : HasSum (fun N : ℕ ↦ F (2 * N + 1)) 0 :=
    hasSum_zero.congr_fun fun N ↦ by
      rw [hF]
      simp only [Nat.not_even_bit1, ↓reduceIte, zero_mul]
  have := HasSum.even_add_odd he ho
  rwa [add_zero] at this

lemma rk_F210_rows (j : ℤ) : HasSum (fun i : ℕ ↦ ((-1) ^ i * Ap (j + i) * Pinv i : K⟦X⟧))
    (PQ * ∑' p, rk_F210 (K := K) j p) := by
  have hrow : ∀ i : ℕ, HasSum (fun M ↦ rk_F210 (K := K) j (i, M))
      ((-1) ^ i * Pinv i * ∑' M : ℕ, Pinv M * Ωp ((M : ℤ) + (j + i))) := fun i ↦
    (rk_ml ((-1) ^ i * Pinv i) (hasSum_Ap (K := K) (j + i))).congr_fun fun M ↦ by
      simp only [rk_F210]
  have h1 := (rk_summable_F210 (K := K) j).hasSum.prod_fiberwise hrow
  refine (rk_ml PQ h1).congr_fun fun i ↦ ?_
  rw [Ap]; ring

lemma rk_PQ_neg : (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ * PQ = PQ2 := by
  rw [PQ2_eq, mul_comm, PQ, pochInf_mul_neg, ← pow_mul]

/-- **Lemma P210** (v198): `𝒜_j = (−Q)∞·Σ_{i≥0} (−1)ⁱ·A′_{j+i}/(Q)_i` for every integer `j`.

[formalises: v198 Lemma P210]

Scope: in `K[[s]]` (`K` any field), `Q = s²`; `𝒜_j = ZS.Acal j`, `A′_j = ZS.Ap j`; the series as
a `HasSum`. The first form; the second (`V_j`, `u_{j+i}`) is the same divided by `2Q^j`. -/
theorem lemmaP210 (j : ℤ) :
    HasSum (fun i : ℕ ↦ ((-1) ^ i * Ap (j + i) * Pinv i : K⟦X⟧))
      (∑' i : ℕ, (-1) ^ i * Ap (j + i) * Pinv i) ∧
    Acal j = (-(X : K⟦X⟧) ^ 2; X ^ 2)_∞ * ∑' i : ℕ, (-1) ^ i * Ap (j + i) * Pinv i := by
  have hR := rk_F210_rows (K := K) j
  have hT := (rk_F210_anti (K := K) j).unique (rk_F210_even j)
  refine ⟨hR.summable.hasSum, ?_⟩
  rw [hR.tsum_eq, Acal, ← hT, ← mul_assoc, rk_PQ_neg]

end MockTheta.RK
