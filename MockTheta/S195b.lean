module

public import MockTheta.S195
public import MockTheta.Theorem216
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# v195 Lemma P203 and Theorem 205 (b): the lattice family `A_j`

In `K[[Q]]` (`Q = X`): `A_j = Σ_{N≥0} (Q^{N+1})∞·Ω(N + j)` (`rk_A195`, with `V206.Pt N = (Q^{N+1})∞`
and `Ω = rk_Ω` of `S195`). Lemma P203 by the summation by parts of v195:
`Q^N(Q^{N+1})∞ = (Q^{N+1})∞ − (Q^N)∞` and `Σ_N Q^N(Q^{N+1})∞ = 1`; the limit of v195 is the
reindexing `N ↦ N + 1` of a convergent series. Theorem 205 (b): `V206.hasSum_T0` with
`S_N = Σ_{c+d−1=N} Q^{c(2d−1)}` (the regrouping of the double sum) and `S_N = V206.Sv N`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.V206 MockTheta.ZS

variable {K : Type*} [Field K]

lemma rk_X_pow_dvd_Ω (M : ℤ) : (X : K⟦X⟧) ^ M.toNat ∣ rk_Ω M := by
  rcases le_or_gt 0 M with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.toNat_natCast]
    exact (lemmaP202 (K := K)).2.1.2.2 n |>.1
  · rw [show M.toNat = 0 by omega, pow_zero]; exact one_dvd _

/-- `X^q·Ω(M + 1) = X^p·(Ω(M) + 2)` whenever `p − q = M + 1`: Lemma P202 (i) in both ranges. -/
lemma rk_Ω_rec_gen (M : ℤ) (p q : ℕ) (h : (p : ℤ) - q = M + 1) :
    (X : K⟦X⟧) ^ q * rk_Ω (M + 1) = X ^ p * (rk_Ω M + 2) := by
  have hP := (lemmaP202 (K := K)).1 M
  rcases le_total 0 (M + 1) with h0 | h0
  · rw [hP.1 h0, ← mul_assoc, ← pow_add]
    congr 2; omega
  · rw [← hP.2 h0, ← mul_assoc, ← pow_add]
    congr 2; omega

lemma rk_summable_A195 (j : ℤ) : Summable (fun N : ℕ ↦ (Pt N * rk_Ω ((N : ℤ) + j) : K⟦X⟧)) := by
  refine summable_of_dvd' (n := fun N : ℕ ↦ ((N : ℤ) + j).toNat) ?_ fun N ↦
    Dvd.dvd.mul_left (rk_X_pow_dvd_Ω _) _
  refine Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2 ?_
  refine (Set.finite_Iic (b + j.natAbs)).subset fun N hN ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iic] at hN ⊢
  omega

/-- `A_j = Σ_{N≥0} (Q^{N+1})∞·Ω(N + j)` of v195. -/
noncomputable def rk_A195 (j : ℤ) : K⟦X⟧ := ∑' N : ℕ, Pt N * rk_Ω ((N : ℤ) + j)

lemma rk_hasSum_A195 (j : ℤ) :
    HasSum (fun N : ℕ ↦ (Pt N * rk_Ω ((N : ℤ) + j) : K⟦X⟧)) (rk_A195 j) :=
  (rk_summable_A195 j).hasSum

/-- `(Q^{N+1})∞ = (1 − Q^{N+1})(Q^{N+2})∞`. -/
lemma rk_Pt_succ (N : ℕ) : (Pt N : K⟦X⟧) = (1 - X ^ (N + 1)) * Pt (N + 1) := by
  rw [Pt, qPochhammerInf_eq_one_sub_mul_qPochhammerInf tn_X, ← pow_succ, Pt]

/-- The core of Lemma P203: `X^q·A_{j+1} = X^p·(A_j − A_{j+1} + 2)` when `p − q = j + 1`. -/
lemma rk_A195_core (j : ℤ) (p q : ℕ) (h : (p : ℤ) - q = j + 1) :
    (X : K⟦X⟧) ^ q * rk_A195 (j + 1) = X ^ p * (rk_A195 j - rk_A195 (j + 1) + 2) := by
  set Y : ℕ → K⟦X⟧ := fun N ↦ rk_Ω ((N : ℤ) + j) with hY
  have hterm : ∀ N : ℕ, (X : K⟦X⟧) ^ q * (Pt N * rk_Ω ((N : ℤ) + (j + 1))) =
      X ^ p * (Pt N * Y N - (if N = 0 then 0 else Pt (N - 1) * Y N) + 2 * (Pt N * X ^ (N * 1))) :=
    fun N ↦ by
    have hr := rk_Ω_rec_gen (K := K) ((N : ℤ) + j) (N + p) q (by push_cast; omega)
    rw [show (N : ℤ) + (j + 1) = (N : ℤ) + j + 1 by ring, mul_left_comm, hr, hY]
    rcases N with _ | N
    · simp only [Nat.cast_zero, zero_add, ite_true, sub_zero, mul_one, pow_zero]; ring
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, rk_Pt_succ N]
      ring
  have hS2 : HasSum (fun N : ℕ ↦ if N = 0 then (0 : K⟦X⟧) else Pt (N - 1) * Y N)
      (rk_A195 (j + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, range_one, sum_singleton,
      ite_true, sub_zero, hY]
    convert rk_hasSum_A195 (K := K) (j + 1) using 2 with N
    congr 1; push_cast; ring_nf
  have H := (((rk_hasSum_A195 (K := K) j).sub hS2).add
    ((hasSum_Pt_pow (K := K) 0).mul_left 2)).mul_left (X ^ p)
  have H1 := (rk_hasSum_A195 (K := K) (j + 1)).mul_left (X ^ q)
  rw [funext hterm] at H1
  have := H1.unique H
  simp only [qPochhammer_zero, mul_one] at this
  exact this

/-- **Lemma P203** (v195): `A_j = (1 + Q^{−j−1})·A_{j+1} − 2` for every integer `j`.

[formalises: v195 Lemma P203]

Scope: in `K[[Q]]` (`Q = X`), `K` any field. For `j + 1 ≥ 0` the relation is stated multiplied
by `Q^{j+1}`: `Q^{j+1}(A_j + 2) = (Q^{j+1} + 1)·A_{j+1}`; for `j + 1 ≤ 0` as it stands, with
`Q^{−j−1}` a power series. `A_j` is `rk_A195`. -/
theorem lemmaP203 (j : ℤ) :
    (0 ≤ j + 1 → (X : K⟦X⟧) ^ (j + 1).toNat * (rk_A195 j + 2) =
      (X ^ (j + 1).toNat + 1) * rk_A195 (j + 1)) ∧
    (j + 1 ≤ 0 → (rk_A195 j : K⟦X⟧) = (1 + X ^ (-(j + 1)).toNat) * rk_A195 (j + 1) - 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := rk_A195_core (K := K) j (j + 1).toNat 0 (by omega)
    rw [pow_zero, one_mul] at this
    linear_combination -this
  · have := rk_A195_core (K := K) j 0 (-(j + 1)).toNat (by omega)
    rw [pow_zero, one_mul] at this
    linear_combination -this

/-! ## Theorem 205 (b) -/

lemma rk_Sv_eq (h2 : (2 : K) ≠ 0) (N : ℕ) : (Sv N : K⟦X⟧) = rk_S195 N := by
  have h2' : (2 : K⟦X⟧) = C (2 : K) := (map_ofNat C 2).symm
  have hΩ : ∀ N : ℕ, (rk_Ωn N : K⟦X⟧) = 2 * Sv N := fun N ↦ by
    induction N with
    | zero => simp [rk_Ωn_zero, Sv]
    | succ N ih => rw [rk_Ωn_succ, ih, Sv]; ring
  have e := (hΩ N).symm.trans (rk_Ωn_eq_two_S N)
  rw [h2'] at e
  have hu : IsUnit (C (2 : K) : K⟦X⟧) := (isUnit_iff_ne_zero.2 h2).map C
  exact hu.mul_left_cancel e

lemma rk_PX_inv (N : ℕ) : ((X : K⟦X⟧); X)_∞ * (((X : K⟦X⟧); X)_N)⁻¹ = Pt N := by
  rw [← PX_mul_Pt N, mul_comm (((X : K⟦X⟧); X)_N), mul_assoc,
    PowerSeries.mul_inv_cancel _ ?_, mul_one]
  rw [map_qPochhammer, constantCoeff_X]; simp [qPochhammer]

/-- The terms `(Q)∞·Q^{c(2d−1)}/(Q)_{c+d−1}`, at `c = p.1 + 1`, `d = p.2 + 1`. -/
noncomputable def rk_cd (p : ℕ × ℕ) : K⟦X⟧ :=
  ((X : K⟦X⟧); X)_∞ * (X ^ ((p.1 + 1) * (2 * p.2 + 1)) * (((X : K⟦X⟧); X)_(p.1 + p.2 + 1))⁻¹)

lemma rk_cd_eq (p : ℕ × ℕ) : (rk_cd p : K⟦X⟧) =
    Pt (p.1 + p.2 + 1) * X ^ ((p.1 + 1) * (2 * p.2 + 1)) := by
  rw [rk_cd, mul_left_comm, rk_PX_inv, mul_comm]

lemma rk_summable_cd : Summable (rk_cd (K := K)) := by
  refine summable_of_dvd' (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦ ?_
  rw [rk_cd_eq]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _

lemma rk_sum_antidiag (n : ℕ) :
    ∑ x ∈ antidiagonal n, (X : K⟦X⟧) ^ ((x.1 + 1) * (2 * x.2 + 1)) = rk_S195 (n + 1) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun d c ↦ (X : K⟦X⟧) ^ ((c + 1) * (2 * d + 1))), rk_S195]
  refine sum_congr rfl fun d hd ↦ ?_
  have := mem_range.1 hd
  congr 2; omega

/-- **Theorem 205 (b)** (v195, Observation M12 of v101):
`(Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1} = Σ_{n≥0} Q^{n+1}(Q²; Q²)_n = −σ*(Q)/2`.

[formalises: v195 Theorem 205 (b)]

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0` (used only to identify `S_N` with the
recursive `V206.Sv`); `(Q)∞` taken inside the double sum (`rk_cd`, `c, d` shifted by one);
`−σ*/2` stated as `σ* = −2·(the sum)` (`ZS.sigmaStar`). -/
theorem theorem205_b (h2 : (2 : K) ≠ 0) :
    HasSum (rk_cd (K := K)) (∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) ∧
    sigmaStar (X : K⟦X⟧) = -2 * ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n := by
  refine ⟨?_, rfl⟩
  have hS := (rk_summable_cd (K := K)).hasSum
  have hsig := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hS).sigma fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ rk_cd x
  have hT := hasSum_T0 (K := K)
  rw [← hasSum_nat_add_iff' 1] at hT
  simp only [range_one, sum_singleton, Sv, mul_zero, sub_zero] at hT
  have e : (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, (rk_cd x : K⟦X⟧)) =
      fun n ↦ Pt (n + 1) * Sv (n + 1) := funext fun n ↦ by
    rw [rk_Sv_eq h2, ← rk_sum_antidiag, mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [rk_cd_eq, (mem_antidiagonal.1 hx)]
  have hsig' : HasSum (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, (rk_cd x : K⟦X⟧)) (∑' p, rk_cd p) :=
    hsig
  rw [e, hT.unique hsig'] at *
  exact hS

end MockTheta.RK
