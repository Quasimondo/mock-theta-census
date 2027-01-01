module

public import MockTheta.S195c
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent

/-!
# v195 Theorem 205 (a), Lemmas P205, P206 and Corollary 55 (c)

In `K[[Q]]` (`Q = X`). `R = Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]` (`rk_R195`).

* Theorem 205 (a), as in v195: Lemma P203 at `j = −κ` telescoped with `(−Q^κ)∞`, and the limit
  of Lemma P204.
* Lemma P205, as in v195: Euler's `(Q)_{n−1} = (Q)∞·Σ_m Q^{nm}/(Q)_m`, the `q`-binomial theorem
  and Fubini.
* Lemma P206: v195 proves it by the functional equation of `C`; here it follows from Theorem
  205 (a), (b) (whose proof in `S195b` is independent of Lemma P206, via `V206.hasSum_T0`) and
  Lemma P205. Corollary 55 (c) is Lemma P206 with `C(Q) = −σ*(Q)/2`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.RK

open MockTheta.V206 MockTheta.ZS

variable {K : Type*} [Field K]

/-- `(−Q^κ)∞`. -/
noncomputable abbrev rk_E195 (κ : ℕ) : K⟦X⟧ := (-(X : K⟦X⟧) ^ κ; X)_∞

lemma rk_E195_succ (κ : ℕ) : (rk_E195 κ : K⟦X⟧) = (1 + X ^ κ) * rk_E195 (κ + 1) := by
  rw [rk_E195, qPochhammerInf_eq_one_sub_mul_qPochhammerInf tn_X, sub_neg_eq_add, neg_mul,
    ← pow_succ]

lemma rk_X_pow_dvd_E195_sub_one (κ : ℕ) : (X : K⟦X⟧) ^ κ ∣ rk_E195 κ - 1 := by
  have := X_pow_dvd_one_sub_pochInf (K := K) κ (-1) X tn_X
  rwa [mul_neg_one] at this

/-- `R = Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]`, over `i − 1`. -/
noncomputable def rk_R195 : K⟦X⟧ := ∑' i : ℕ, (rk_E195 (i + 1) - Pt i)

lemma rk_X_pow_dvd_R_term (i : ℕ) : (X : K⟦X⟧) ^ (i + 1) ∣ rk_E195 (i + 1) - Pt i := by
  obtain ⟨a, ha⟩ := rk_X_pow_dvd_E195_sub_one (K := K) (i + 1)
  obtain ⟨b, hb⟩ := rk_X_pow_dvd_one_sub_Pt (K := K) i
  exact ⟨a + b, by linear_combination ha + hb⟩

lemma rk_summable_R : Summable (fun i : ℕ ↦ (rk_E195 (i + 1) - Pt i : K⟦X⟧)) :=
  summable_of_dvd fun i ↦ (pow_dvd_pow _ (Nat.le_succ i)).trans (rk_X_pow_dvd_R_term i)

lemma rk_R_partial (κ : ℕ) :
    (X : K⟦X⟧) ^ κ ∣ rk_R195 - ∑ i ∈ range κ, (rk_E195 (i + 1) - Pt i) := by
  have h := (hasSum_nat_add_iff' κ).mpr (rk_summable_R (K := K)).hasSum
  exact X_pow_dvd_of_hasSum h fun i ↦
    (pow_dvd_pow _ (by omega)).trans (rk_X_pow_dvd_R_term (i + κ))

/-- `B_κ = (−Q^κ)∞·A_{−κ} = B₀ − 2Σ_{i<κ} (−Q^{i+1})∞`. -/
lemma rk_B195 (κ : ℕ) : rk_E195 κ * rk_A195 (-(κ : ℤ)) =
    (rk_E195 0 * rk_A195 0 : K⟦X⟧) - 2 * ∑ i ∈ range κ, rk_E195 (i + 1) := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    have h := (lemmaP203 (K := K) (-((κ + 1 : ℕ) : ℤ))).2 (by omega)
    rw [show -((κ + 1 : ℕ) : ℤ) + 1 = -(κ : ℤ) by push_cast; ring,
      show (-(-(κ : ℤ))).toNat = κ by omega] at h
    rw [h, sum_range_succ]
    linear_combination ih - rk_A195 (-(κ : ℤ)) * rk_E195_succ (K := K) κ

lemma rk_hasSum_PtS : HasSum (fun N : ℕ ↦ (Pt N * rk_S195 N : K⟦X⟧)) (∑' p, rk_cd p) := by
  have hS := (rk_summable_cd (K := K)).hasSum
  have hsig := ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hS).sigma fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ rk_cd x
  have e : (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, (rk_cd x : K⟦X⟧)) =
      fun n ↦ Pt (n + 1) * rk_S195 (n + 1) := funext fun n ↦ by
    rw [← rk_sum_antidiag, mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [rk_cd_eq, (mem_antidiagonal.1 hx)]
  have hsig' : HasSum (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, (rk_cd x : K⟦X⟧)) (∑' p, rk_cd p) :=
    hsig
  rw [e] at hsig'
  rw [← hasSum_nat_add_iff' 1]
  simpa [rk_S195] using hsig'

/-- `A₀ = 2·(Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1}`. -/
lemma rk_A195_zero : (rk_A195 0 : K⟦X⟧) = 2 * ∑' p, rk_cd p := by
  refine (rk_hasSum_A195 (K := K) 0).unique ((rk_hasSum_PtS (K := K)).mul_left 2 |>.congr_fun ?_)
  intro N
  rw [add_zero, rk_Ω_nat, rk_Ωn_eq_two_S]; ring

lemma rk_E195_zero : (rk_E195 0 : K⟦X⟧) = 2 * (-(X : K⟦X⟧); X)_∞ := by
  rw [rk_E195, qPochhammerInf_eq_one_sub_mul_qPochhammerInf tn_X, pow_zero, sub_neg_eq_add,
    neg_mul, one_mul]
  norm_num

/-- `B₀ = 2R`. -/
lemma rk_B195_zero : rk_E195 0 * rk_A195 0 = (2 * rk_R195 : K⟦X⟧) := by
  refine eq_of_X_pow_dvd fun κ ↦ ?_
  have hB := rk_B195 (K := K) κ
  obtain ⟨a, ha⟩ := lemmaP204 (K := K) κ
  obtain ⟨e, he⟩ := rk_X_pow_dvd_E195_sub_one (K := K) κ
  obtain ⟨d, hd⟩ := rk_D_partial (K := K) κ
  obtain ⟨r, hr⟩ := rk_R_partial (K := K) κ
  have hsum : ∑ i ∈ range κ, (rk_E195 (i + 1) - Pt i : K⟦X⟧) =
      ∑ i ∈ range κ, rk_E195 (i + 1) - (κ : K⟦X⟧) + ∑ i ∈ range κ, (1 - Pt i : K⟦X⟧) := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; ring
  refine ⟨e * rk_A195 (-(κ : ℤ)) + a + 2 * d - 2 * r, ?_⟩
  linear_combination -hB + he * rk_A195 (-(κ : ℤ)) + ha + 2 * hd - 2 * hr - 2 * hsum

/-- **Theorem 205 (a)** (v195):
`(Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1} = (1/(2·(−Q)∞))·Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]`.

[formalises: v195 Theorem 205 (a)]

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0`; stated multiplied by `2·(−Q)∞`; the
double sum as in Theorem 205 (b) (`rk_cd`), `R = rk_R195`. -/
theorem theorem205_a (h2 : (2 : K) ≠ 0) :
    2 * (-(X : K⟦X⟧); X)_∞ * ∑' p, rk_cd p = rk_R195 := by
  have h := rk_B195_zero (K := K)
  rw [rk_E195_zero, rk_A195_zero] at h
  have h2' : (2 : K⟦X⟧) = C (2 : K) := (map_ofNat C 2).symm
  have hu : IsUnit (C (2 : K) : K⟦X⟧) := (isUnit_iff_ne_zero.2 h2).map C
  refine hu.mul_left_cancel ?_
  rw [← h2']
  linear_combination h

/-- **Theorem 205** (v195), (a) and (b) together.

[formalises: v195 Theorem 205]

Scope: as for `theorem205_a` and `theorem205_b`: `K[[Q]]`, `2 ≠ 0`. -/
theorem theorem205 (h2 : (2 : K) ≠ 0) :
    2 * (-(X : K⟦X⟧); X)_∞ * ∑' p, rk_cd p = rk_R195 ∧
    HasSum (rk_cd (K := K)) (∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n) ∧
    sigmaStar (X : K⟦X⟧) = -2 * ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n :=
  ⟨theorem205_a h2, theorem205_b h2⟩

/-! ## Lemma P205 -/

/-- `Y = Σ_{n≥1} (−Q)_{n−1}·Qⁿ/(1 − Qⁿ)`, over `n − 1`. -/
noncomputable def rk_Y : K⟦X⟧ :=
  ∑' n : ℕ, (-(X : K⟦X⟧); X)_n * X ^ (n + 1) * (1 - X ^ (n + 1))⁻¹

lemma rk_isUnit_PX (n : ℕ) : IsUnit ((X : K⟦X⟧); X)_n := isUnit_PX n

/-- `(−1)_{n+1}·Q^{n+1}·(Q)_n/(Q)_{n+1} = 2(−Q)_n·Q^{n+1}/(1 − Q^{n+1})`. -/
lemma rk_col_value (n : ℕ) :
    ((-1 : K⟦X⟧); X)_(n + 1) * bInv ((X : K⟦X⟧); X)_(n + 1) * X ^ (n + 1) * ((X : K⟦X⟧); X)_n =
      2 * ((-(X : K⟦X⟧); X)_n * X ^ (n + 1) * (1 - X ^ (n + 1))⁻¹) := by
  have hinv : bInv ((X : K⟦X⟧); X)_(n + 1) * ((X : K⟦X⟧); X)_n = (1 - X ^ (n + 1))⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
    have hp : ((X : K⟦X⟧); X)_(n + 1) = ((X : K⟦X⟧); X)_n * (1 - X ^ (n + 1)) := by
      rw [qPochhammer_succ', ← pow_succ']
    rw [mul_assoc, ← hp]
    exact (rk_isUnit_PX (K := K) (n + 1)).bInv_mul_cancel
  rw [qPochhammer_succ, neg_mul, one_mul, sub_neg_eq_add]
  rw [show ((1 : K⟦X⟧) + 1) * (-(X : K⟦X⟧); X)_n * bInv ((X : K⟦X⟧); X)_(n + 1) * X ^ (n + 1) *
    ((X : K⟦X⟧); X)_n = 2 * ((-(X : K⟦X⟧); X)_n * X ^ (n + 1) *
      (bInv ((X : K⟦X⟧); X)_(n + 1) * ((X : K⟦X⟧); X)_n)) by ring, hinv]

/-- The double series of Lemma P205, at `(m, n − 1)`. -/
noncomputable def rk_T205 (p : ℕ × ℕ) : K⟦X⟧ :=
  Pt p.1 * (((-1 : K⟦X⟧); X)_(p.2 + 1) * bInv ((X : K⟦X⟧); X)_(p.2 + 1) *
    (X ^ (p.1 + 1)) ^ (p.2 + 1))

lemma rk_summable_T205 : Summable (rk_T205 (K := K)) := by
  refine summable_of_dvd' (n := fun p ↦ p.1 + p.2) tendsto_add_cofinite fun p ↦ ?_
  rw [rk_T205, ← pow_mul]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (pow_dvd_pow _ (by nlinarith)) _) _

/-- The rows: the `q`-binomial theorem at `z = Q^{m+1}`, `a = −1`. -/
lemma rk_T205_row (m : ℕ) : HasSum (fun n ↦ rk_T205 (m, n)) (rk_E195 (m + 1) - Pt m : K⟦X⟧) := by
  set z : K⟦X⟧ := X ^ (m + 1) with hz
  have hzn : IsTopologicallyNilpotent z := tn_X_pow (by omega)
  have hq := qPochhammerInf_mul_tsum_eq_tsum (a := (-1 : K⟦X⟧)) hzn tn_X
  have he := (hasSum_bInv_qPochhammerInf z X hzn tn_X).tsum_eq
  have hs : Summable fun n : ℕ ↦ ((-1 : K⟦X⟧); X)_n * bInv ((X : K⟦X⟧); X)_n * z ^ n :=
    summable_of_dvd fun n ↦ Dvd.dvd.mul_left
      (by rw [hz, ← pow_mul]; exact pow_dvd_pow _ (by nlinarith)) _
  have h1 := (hasSum_nat_add_iff' 1).2 hs.hasSum
  have hb1 : bInv (1 : K⟦X⟧) = 1 := by simp
  simp only [range_one, sum_singleton, qPochhammer_zero, pow_zero, mul_one, hb1] at h1
  rw [← hq, he, neg_one_mul] at h1
  have hu := isUnit_qPochhammerInf (R := K⟦X⟧) hzn tn_X
  have hv : (rk_E195 (m + 1) - Pt m : K⟦X⟧) = Pt m * ((-z; X)_∞ * bInv (z; X)_∞ - 1) := by
    rw [show (Pt m : K⟦X⟧) = (z; X)_∞ from rfl, mul_sub, mul_one, mul_left_comm,
      hu.mul_bInv_cancel, mul_one]
  rw [hv]
  exact (h1.mul_left (Pt m)).congr_fun fun n ↦ rfl

/-- The columns: `Σ_m (Q^{m+1})∞·Q^{(m+1)(n+1)} = Q^{n+1}(Q)_n`. -/
lemma rk_T205_col (n : ℕ) : HasSum (fun m ↦ rk_T205 (m, n))
    (2 * ((-(X : K⟦X⟧); X)_n * X ^ (n + 1) * (1 - X ^ (n + 1))⁻¹)) := by
  rw [← rk_col_value]
  have h := (hasSum_Pt_pow (K := K) n).mul_left
    (((-1 : K⟦X⟧); X)_(n + 1) * bInv ((X : K⟦X⟧); X)_(n + 1) * X ^ (n + 1))
  convert h using 1
  funext m
  rw [rk_T205, ← pow_mul, show (m + 1) * (n + 1) = m * (n + 1) + (n + 1) by ring, pow_add]
  ring

/-- **Lemma P205** (v195): `2Y = Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]`.

[formalises: v195 Lemma P205]

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `Y = rk_Y`, the right side `rk_R195`. -/
theorem lemmaP205 : 2 * rk_Y = (rk_R195 : K⟦X⟧) := by
  have hT := (rk_summable_T205 (K := K)).hasSum
  have h1 := hT.prod_fiberwise rk_T205_row
  have hsw : HasSum (fun p : ℕ × ℕ ↦ rk_T205 (K := K) p.swap) (∑' p, rk_T205 p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hT
  have h2 := hsw.prod_fiberwise fun n ↦ rk_T205_col n
  have hY : HasSum (fun n : ℕ ↦ 2 * ((-(X : K⟦X⟧); X)_n * X ^ (n + 1) *
      (1 - X ^ (n + 1))⁻¹)) (2 * rk_Y) := by
    refine (Summable.hasSum ?_).mul_left 2
    exact summable_of_dvd fun n ↦ Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (pow_dvd_pow _ (Nat.le_succ n)) _) _
  rw [h2.unique hY] at h1
  exact h1.unique (rk_summable_R (K := K)).hasSum

/-! ## Lemma P206 and Corollary 55 (c) -/

/-- `C(Q) = Σ_{n≥1} (Q²; Q²)_{n−1}·Qⁿ`, over `n − 1`. -/
noncomputable def rk_CQ : K⟦X⟧ := ∑' n : ℕ, X ^ (n + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_n

lemma rk_cancel_two (h2 : (2 : K) ≠ 0) {a b : K⟦X⟧} (h : 2 * a = 2 * b) : a = b := by
  have h2' : (2 : K⟦X⟧) = C (2 : K) := (map_ofNat C 2).symm
  have hu : IsUnit (C (2 : K) : K⟦X⟧) := (isUnit_iff_ne_zero.2 h2).map C
  rw [h2'] at h
  exact hu.mul_left_cancel h

/-- **Lemma P206** (v195): `Y = (−Q)∞·C(Q)`.

[formalises: v195 Lemma P206]

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0`; `Y = rk_Y`, `C(Q) = rk_CQ`. Not the
proof of v195 (the functional equation of `C`): from Theorem 205 (a), (b) and Lemma P205. -/
theorem lemmaP206 (h2 : (2 : K) ≠ 0) : (rk_Y : K⟦X⟧) = (-(X : K⟦X⟧); X)_∞ * rk_CQ := by
  have ha := theorem205_a (K := K) h2
  have hb := (theorem205_b (K := K) h2).1.tsum_eq
  rw [hb, ← lemmaP205] at ha
  refine rk_cancel_two h2 ?_
  rw [rk_CQ, ← ha]; ring

/-- **Corollary 55 (c)** (v195): `Σ_{n≥1} (−Q)_{n−1}Qⁿ/(1 − Qⁿ) = −(−Q)∞·σ*(Q)/2`.

[formalises: v195 Corollary 55 (c)]

Scope: in `K[[Q]]` (`Q = X`), `K` a field with `2 ≠ 0`; stated multiplied by `2`, with
`σ* = ZS.sigmaStar`. -/
theorem corollary55_c (h2 : (2 : K) ≠ 0) :
    2 * (rk_Y : K⟦X⟧) = -((-(X : K⟦X⟧); X)_∞ * sigmaStar X) := by
  rw [lemmaP206 h2, sigmaStar, rk_CQ]; ring

end MockTheta.RK
