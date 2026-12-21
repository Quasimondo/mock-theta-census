module

public import MockTheta.LemmaP217
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.Topology.Algebra.InfiniteSum.Nonarchimedean
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# The size of the constant terms `y_κ` (v201 §3, with v200 §§1–2)

In `K[[s]]`, `Q = s²`:

* `Eco i = Σ_b Q^b/((Q)_b(Q)_{b+i})`, so that the Laurent coefficients of
  `E(z) = 1/((sz)∞(s/z)∞)` are `E_{±i} = sⁱ·Eco i`; Lemma P214 (i) of v200 is
  `(Q)∞²·Eco i = S(i) = Σ_j (−1)ʲQ^{j(j+1)/2 + ij}` (`hasSum_Sth`).
* The partial theta functions satisfy `S(i) = 1 − Q^{i+1}S(i+1)` (`Sth_rec`). With it the
  cancellation of Lemma P218 is termwise.
* `Φ N = s^{−N}[z^N](E·L(sz))` and `Ψ M = s^{−M}[z^{−M}](E·L(sz))` (as series, `Φ`, `Ψ`), and
  their sizes: `(Q)∞²Φ(N) = 2N − 1 + 𝔇 + O(Q^{N−1})`, `(Q)∞²Ψ(M) = 𝔇 + O(Q^{M+1})`.
* `e_{κ,j} = (Q)∞/(Q)_j + O(Q^κ)`, and the combination with Lemma P215 (b).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Euler's series for `(Q^{m+1})∞` and its inverse -/

lemma poch_tail (m : ℕ) :
    (((X : K⟦X⟧) ^ (2 * (m + 1))); X ^ 2)_∞ = PQ * Pinv m := by
  have h := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (X : K⟦X⟧) ^ 2)
    (q := X ^ 2) m (by simp)
  rw [show (X : K⟦X⟧) ^ 2 * (X ^ 2) ^ m = X ^ (2 * (m + 1)) by ring] at h
  rw [PQ, h, mul_comm (((X : K⟦X⟧) ^ 2; X ^ 2)_m), mul_assoc, poch_mul_Pinv, mul_one]

/-- `(Q^{m+1})∞ = Σ_j (−1)ʲQ^{j(j−1)/2 + (m+1)j}/(Q)_j`. -/
lemma hasSum_euler_tail (m : ℕ) : HasSum (fun j : ℕ ↦
    (-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (m + 1) * j) * Pinv j) (PQ * Pinv m) := by
  have h := hasSum_qPochhammerInf (R := K⟦X⟧) (X ^ (2 * (m + 1))) (q := X ^ 2) (by simp)
  rw [poch_tail] at h
  convert h using 1
  funext j
  rw [qPochhammerInfInner, bInv_poch_X, neg_pow, pow_add, pow_mul (X : K⟦X⟧) 2,
    pow_mul (X : K⟦X⟧) (2 * (m + 1))]
  ring

lemma bInv_PQ_Pinv (j : ℕ) :
    bInv (PQ * Pinv j : K⟦X⟧) = bInv PQ * ((X : K⟦X⟧) ^ 2; X ^ 2)_j := by
  refine bInv_eq_of_mul_eq_one ?_
  have a := PQ_mul_bInv (K := K)
  have b := poch_mul_Pinv (K := K) j
  linear_combination ((X : K⟦X⟧) ^ 2; X ^ 2)_j * Pinv j * a + b

/-- `1/(Q^{j+1})∞ = Σ_b Q^{(j+1)b}/(Q)_b`. -/
lemma hasSum_bInv_tail (j : ℕ) : HasSum (fun b : ℕ ↦
    (X : K⟦X⟧) ^ (2 * (j + 1) * b) * Pinv b) (bInv PQ * ((X : K⟦X⟧) ^ 2; X ^ 2)_j) := by
  have h := hasSum_bInv_qPochhammerInf (R := K⟦X⟧) (X ^ (2 * (j + 1))) (X ^ 2) (by simp)
    (by simp)
  rw [poch_tail, bInv_PQ_Pinv] at h
  convert h using 1
  funext b
  rw [bInv_poch_X, pow_mul]; ring

/-! ## Lemma P214 (i) of v200 -/

/-- `Eco i = Σ_b Q^b/((Q)_b(Q)_{b+i})`. -/
noncomputable def Eco (i : ℕ) : K⟦X⟧ := ∑' b : ℕ, X ^ (2 * b) * Pinv b * Pinv (b + i)

lemma hasSum_Eco (i : ℕ) :
    HasSum (fun b : ℕ ↦ (X : K⟦X⟧) ^ (2 * b) * Pinv b * Pinv (b + i)) (Eco i) :=
  (summable_of_dvd fun b ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _).hasSum

/-- **Lemma P214 (i)** of v200: `(Q)∞²·Σ_b Q^b/((Q)_b(Q)_{b+i}) = Σ_j (−1)ʲQ^{j(j+1)/2 + ij}`. -/
theorem hasSum_Sth (i : ℕ) : HasSum (fun j : ℕ ↦
    (-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j)) (PQ * PQ * Eco i) := by
  set F : ℕ × ℕ → K⟦X⟧ := fun p ↦
    (X ^ (2 * p.2.choose 2 + 2 * (i + 1) * p.2) * X ^ (2 * (p.2 + 1) * p.1)) *
      ((-1) ^ p.2 * Pinv p.2 * Pinv p.1) with hF
  have hs : Summable F := summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    refine dvd_mul_of_dvd_left ?_ _
    rw [← pow_add]; exact pow_dvd_pow _ (by nlinarith)
  -- the fibres `b` fixed: `Q^b/(Q)_b·(Q)∞/(Q)_{b+i}`
  have hb := hs.hasSum.prod_fiberwise (g := fun b : ℕ ↦
      (X : K⟦X⟧) ^ (2 * b) * Pinv b * (PQ * Pinv (b + i))) fun b ↦ by
    have := (hasSum_euler_tail (K := K) (b + i)).mul_left ((X : K⟦X⟧) ^ (2 * b) * Pinv b)
    convert this using 1
    funext j
    simp only [hF]
    have e : (X : K⟦X⟧) ^ (2 * j.choose 2 + 2 * (i + 1) * j) * X ^ (2 * (j + 1) * b) =
        X ^ (2 * b) * X ^ (2 * j.choose 2 + 2 * (b + i + 1) * j) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [e]; ring
  -- the fibres `j` fixed
  have hs' : Summable (F ∘ Prod.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have hj := hs'.hasSum.prod_fiberwise (g := fun j : ℕ ↦
      (-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j) * bInv PQ) fun j ↦ by
    have := (hasSum_bInv_tail (K := K) j).mul_left
      ((-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j) * Pinv j)
    convert this using 1
    · funext b; simp only [Function.comp_apply, Prod.swap_prod_mk, hF]; ring
    · have := poch_mul_Pinv (K := K) j
      linear_combination (-((-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j) *
        bInv PQ)) * this
  have h2 : HasSum (fun b : ℕ ↦ (X : K⟦X⟧) ^ (2 * b) * Pinv b * (PQ * Pinv (b + i)))
      (PQ * Eco i) := by
    convert (hasSum_Eco (K := K) i).mul_left PQ using 1; funext b; ring
  have e1 : ∑' p, F p = PQ * Eco i := hb.unique h2
  have e2 : ∑' p, (F ∘ Prod.swap) p = ∑' p, F p := (Equiv.prodComm ℕ ℕ).tsum_eq F
  rw [e2, e1] at hj
  have := hj.mul_left PQ
  convert this using 1
  · funext j
    have := PQ_mul_bInv (K := K)
    linear_combination (-((-1 : K⟦X⟧) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1) * j))) * this
  · ring

/-- `S(i) = (Q)∞²·Eco i`. -/
noncomputable def Sth (i : ℕ) : K⟦X⟧ := PQ * PQ * Eco i

lemma choose_succ_two (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

/-- `S(i) = 1 − Q^{i+1}·S(i + 1)`. -/
lemma Sth_rec (i : ℕ) : (Sth i : K⟦X⟧) = 1 - X ^ (2 * (i + 1)) * Sth (i + 1) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_Sth (K := K) i)
  simp only [range_one, sum_singleton, pow_zero, Nat.choose_zero_succ, mul_zero, zero_add,
    one_mul] at h
  have h2 := (hasSum_Sth (K := K) (i + 1)).mul_left (-(X : K⟦X⟧) ^ (2 * (i + 1)))
  have e : (fun j : ℕ ↦ (-1 : K⟦X⟧) ^ (j + 1) *
      X ^ (2 * (j + 1).choose 2 + 2 * (i + 1) * (j + 1))) = fun j ↦
      -X ^ (2 * (i + 1)) * ((-1) ^ j * X ^ (2 * j.choose 2 + 2 * (i + 1 + 1) * j)) := by
    funext j
    rw [choose_succ_two, show 2 * (j.choose 2 + j) + 2 * (i + 1) * (j + 1) =
      2 * (i + 1) + (2 * j.choose 2 + 2 * (i + 1 + 1) * j) by ring, pow_add, pow_succ]
    ring
  rw [e] at h
  have := h.unique h2
  rw [Sth, Sth]
  linear_combination this

lemma Sth_cong (i : ℕ) : (X : K⟦X⟧) ^ (2 * (i + 1)) ∣ Sth i - 1 := by
  have h := ((hasSum_Eco (K := K) i).mul_left PQ).sub (hasSum_Pinv_pow (K := K))
  have hd : (X : K⟦X⟧) ^ (2 * (i + 1)) ∣ PQ * Eco i - bInv PQ := by
    refine X_pow_dvd_of_hasSum h fun b ↦ ?_
    obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ_Pinv (K := K) (b + i)
    refine ⟨-(X ^ (2 * b) * Pinv b * X ^ (2 * b) * v), ?_⟩
    rw [show 2 * (b + i + 1) = 2 * (i + 1) + 2 * b by ring, pow_add] at hv
    linear_combination (-(X ^ (2 * b) * Pinv b)) * hv
  obtain ⟨c, hc⟩ := hd
  exact ⟨PQ * c, by rw [Sth]; linear_combination PQ * hc + PQ_mul_bInv (K := K)⟩

/-! ## `L(Q) = 𝔇` and the partial sums of the `γ_n` -/

/-- `L(Q) = Σ_m γ_m Q^m = 𝔇`. -/
lemma hasSum_LQ : HasSum (fun m : ℕ ↦ (X : K⟦X⟧) ^ (2 * m) * γ m) frakD := by
  have hs : Summable (fun p : ℕ × ℕ ↦ (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1)))) :=
    summable_of_dvd' tendsto_add_cofinite fun p ↦ pow_dvd_pow _ (by nlinarith)
  have h := hasSum_antidiag hs.hasSum
  have e : ∀ n, ∑ p ∈ antidiagonal n, (X : K⟦X⟧) ^ (2 * ((p.1 + 1) * (p.2 + 1))) =
      X ^ (2 * (n + 1)) * γ (n + 1) := fun n ↦ by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, γ, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [← pow_add]; congr 1
    rw [show n + 1 - 1 - j = n - j by omega]
    obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by omega⟩
    rw [show j + d - j = d by omega]; ring
  simp_rw [e] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, V152.γ_zero, mul_zero, sub_zero]
  exact h

lemma sum_γ (k : ℕ) : ∑ n ∈ range (k + 2), (γ n : K⟦X⟧) =
    2 * (k : K⟦X⟧) + 1 + ∑ m ∈ range k, X ^ (2 * m) * γ m := by
  induction k with
  | zero => simp [sum_range_succ, V152.γ_zero, V152.γ_one]
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, V152.γ_rec]; push_cast; ring

lemma X_pow_dvd_LQ_tail (k : ℕ) :
    (X : K⟦X⟧) ^ (2 * k) ∣ frakD - ∑ m ∈ range k, X ^ (2 * m) * γ m := by
  have h := (hasSum_nat_add_iff' k).mpr (hasSum_LQ (K := K))
  exact X_pow_dvd_of_hasSum h fun m ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-! ## The coefficients `Φ`, `Ψ` of `E·L(sz)` and their sizes -/

/-- `s^{−M}·[z^{−M}](E(z)·L(sz)) = Σ_n γ_n Qⁿ·Eco(M + n)`. -/
noncomputable def Ψ (M : ℕ) : K⟦X⟧ := ∑' n : ℕ, γ n * X ^ (2 * n) * Eco (M + n)

lemma hasSum_Ψ (M : ℕ) :
    HasSum (fun n : ℕ ↦ (γ n : K⟦X⟧) * X ^ (2 * n) * Eco (M + n)) (Ψ M) :=
  (summable_of_dvd fun n ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _).hasSum

/-- `(Q)∞²·Ψ(M) = 𝔇 + O(Q^{M+2})` (as Lemma P214 (iii) of v200; the second statement of Lemma
P218 of v201). -/
lemma Ψ_size (M : ℕ) : (X : K⟦X⟧) ^ (2 * (M + 2)) ∣ PQ * PQ * Ψ M - frakD := by
  have h := ((hasSum_Ψ (K := K) M).mul_left (PQ * PQ)).sub (hasSum_LQ (K := K))
  refine X_pow_dvd_of_hasSum h fun n ↦ ?_
  rcases n with _ | n
  · simp [V152.γ_zero]
  obtain ⟨v, hv⟩ := Sth_cong (K := K) (M + (n + 1))
  refine ⟨γ (n + 1) * X ^ (2 * (2 * n + 1)) * v, ?_⟩
  have e : (X : K⟦X⟧) ^ (2 * (n + 1)) * X ^ (2 * (M + (n + 1) + 1)) =
      X ^ (2 * (M + 2)) * X ^ (2 * (2 * n + 1)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [Sth] at hv
  linear_combination (γ (n + 1) * X ^ (2 * (n + 1))) * hv + (γ (n + 1) * v) * e

/-- `s^{−N}·[z^N](E(z)·L(sz)) = Σ_{n≤N} γ_n·Eco(N − n) + Σ_{d≥1} γ_{N+d}Q^d·Eco(d)`. -/
noncomputable def Φ (N : ℕ) : K⟦X⟧ := ∑ n ∈ range (N + 1), γ n * Eco (N - n) +
  ∑' d : ℕ, γ (N + d + 1) * X ^ (2 * (d + 1)) * Eco (d + 1)

lemma hasSum_Φ_tail (N : ℕ) : HasSum (fun d : ℕ ↦
    (γ (N + d + 1) : K⟦X⟧) * X ^ (2 * (d + 1)) * Eco (d + 1))
    (∑' d : ℕ, γ (N + d + 1) * X ^ (2 * (d + 1)) * Eco (d + 1)) :=
  (summable_of_dvd fun d ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _).hasSum

/-- `(Q)∞²·Φ(N) = 2N − 1 + 𝔇 + O(Q^{N−1})` for `N ≥ 1`, here at `N = k + 1` (as Lemma P214 (ii)
of v200; the first statement of Lemma P218 of v201). -/
lemma Φ_size (k : ℕ) : (X : K⟦X⟧) ^ (2 * k) ∣
    PQ * PQ * Φ (k + 1) - (2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 + frakD) := by
  set T := ∑' d : ℕ, (γ (k + 1 + d + 1) : K⟦X⟧) * X ^ (2 * (d + 1)) * Eco (d + 1) with hT
  set R := ∑ d ∈ range (k + 1), (γ (k + 1 - d) : K⟦X⟧) * X ^ (2 * (d + 1)) * Sth (d + 1)
    with hR
  -- the finite part, with `S(i) = 1 − Q^{i+1}S(i+1)`
  have hfin : PQ * PQ * ∑ n ∈ range (k + 1 + 1), (γ n : K⟦X⟧) * Eco (k + 1 - n) =
      ∑ n ∈ range (k + 2), γ n - R := by
    have e1 : ∀ m ∈ range (k + 1), PQ * PQ * ((γ (m + 1) : K⟦X⟧) * Eco (k + 1 - (m + 1))) =
        γ (m + 1) - γ (m + 1) * X ^ (2 * (k - m + 1)) * Sth (k - m + 1) := fun m hm ↦ by
      rw [show k + 1 - (m + 1) = k - m by omega]
      have := Sth_rec (K := K) (k - m)
      rw [Sth] at this
      linear_combination (γ (m + 1) : K⟦X⟧) * this
    have a : ∑ n ∈ range (k + 2), (γ n : K⟦X⟧) = ∑ m ∈ range (k + 1), γ (m + 1) := by
      rw [sum_range_succ', V152.γ_zero, add_zero]
    have b : R = ∑ m ∈ range (k + 1),
        (γ (m + 1) : K⟦X⟧) * X ^ (2 * (k - m + 1)) * Sth (k - m + 1) := by
      rw [hR, ← sum_range_reflect (fun m ↦ (γ (m + 1) : K⟦X⟧) * X ^ (2 * (k - m + 1)) *
        Sth (k - m + 1)) (k + 1)]
      refine sum_congr rfl fun d hd ↦ ?_
      rw [mem_range] at hd
      rw [show k + 1 - 1 - d + 1 = k + 1 - d by omega,
        show k - (k + 1 - 1 - d) + 1 = d + 1 by omega]
    rw [mul_sum, sum_range_succ', V152.γ_zero, zero_mul, mul_zero, add_zero,
      sum_congr rfl e1, sum_sub_distrib, a, b]
  -- the tail minus the finite sum, term by term
  have htail : HasSum (fun d : ℕ ↦ (γ (k + 1 + d + 1) : K⟦X⟧) * X ^ (2 * (d + 1)) *
      Sth (d + 1)) (PQ * PQ * T) := by
    convert (hasSum_Φ_tail (K := K) (k + 1)).mul_left (PQ * PQ) using 1
    funext d; rw [Sth]; ring
  have hRs : HasSum (fun d : ℕ ↦ (if d < k + 1 then (γ (k + 1 - d) : K⟦X⟧) else 0) *
      X ^ (2 * (d + 1)) * Sth (d + 1)) R := by
    have h : HasSum (fun d : ℕ ↦ (if d < k + 1 then (γ (k + 1 - d) : K⟦X⟧) else 0) *
        X ^ (2 * (d + 1)) * Sth (d + 1)) (∑ d ∈ range (k + 1),
          (if d < k + 1 then (γ (k + 1 - d) : K⟦X⟧) else 0) * X ^ (2 * (d + 1)) *
            Sth (d + 1)) :=
      hasSum_sum_of_ne_finset_zero fun d hd ↦ by rw [mem_range] at hd; simp [hd]
    convert h using 1
    exact sum_congr rfl fun d hd ↦ by rw [mem_range] at hd; simp [hd]
  obtain ⟨c₁, hc₁⟩ : (X : K⟦X⟧) ^ (2 * k) ∣ PQ * PQ * T - R := by
    refine X_pow_dvd_of_hasSum (htail.sub hRs) fun d ↦ ?_
    rw [← sub_mul, ← sub_mul]
    rcases lt_or_ge d k with hd | hd
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      obtain ⟨e, rfl⟩ : ∃ e, k = d + 1 + e := ⟨k - d - 1, by omega⟩
      rw [show d + 1 + e + 1 + d + 1 = (2 * d + 1 + e) + 2 by ring,
        show d + 1 + e + 1 - d = e + 2 by omega, V152.γ_rec, V152.γ_rec]
      refine ⟨(X ^ (2 * (2 * d + 1)) * γ (2 * d + 1 + e) - γ e) * Sth (d + 1), ?_⟩
      have h1 : (X : K⟦X⟧) ^ (2 * (2 * d + 1 + e)) * X ^ (2 * (d + 1)) =
          X ^ (2 * (d + 1 + e)) * X ^ (2 * (2 * d + 1)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      have h2 : (X : K⟦X⟧) ^ (2 * e) * X ^ (2 * (d + 1)) = X ^ (2 * (d + 1 + e)) := by
        rw [← pow_add]; congr 1; ring
      linear_combination γ (2 * d + 1 + e) * Sth (d + 1) * h1 - γ e * Sth (d + 1) * h2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨c₂, hc₂⟩ := X_pow_dvd_LQ_tail (K := K) k
  refine ⟨c₁ - c₂, ?_⟩
  have hs := sum_γ (K := K) k
  rw [Φ, mul_add, hfin, hs]
  push_cast
  linear_combination hc₁ - hc₂

/-! ## `e_{κ,j}` and the combination -/

lemma poch_tail_split (j n : ℕ) : (PQ * Pinv j : K⟦X⟧) =
    ((X : K⟦X⟧) ^ (2 * (j + 1)); X ^ 2)_n * (PQ * Pinv (j + n)) := by
  have h := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (X : K⟦X⟧) ^ (2 * (j + 1)))
    (q := X ^ 2) n (by simp)
  rw [show (X : K⟦X⟧) ^ (2 * (j + 1)) * (X ^ 2) ^ n = X ^ (2 * (j + n + 1)) by ring,
    poch_tail, poch_tail] at h
  exact h

lemma poch_cong (j n : ℕ) : (X : K⟦X⟧) ^ (2 * (j + n + 1)) ∣
    ((X : K⟦X⟧) ^ (2 * (j + 1)); X ^ 2)_n - PQ * Pinv j := by
  obtain ⟨v, hv⟩ := X_pow_dvd_one_sub_PQ_Pinv (K := K) (j + n)
  refine ⟨((X : K⟦X⟧) ^ (2 * (j + 1)); X ^ 2)_n * v, ?_⟩
  rw [poch_tail_split j n]
  linear_combination ((X : K⟦X⟧) ^ (2 * (j + 1)); X ^ 2)_n * hv

/-- `e_{κ,j} = (Q)∞/(Q)_j + O(Q^κ)` for `κ ≥ 1`. -/
lemma eC_cong (κ j : ℕ) (hκ : 1 ≤ κ) : (X : K⟦X⟧) ^ (2 * κ) ∣ eC κ j - PQ * Pinv j := by
  rw [eC, show 2 * j + 2 = 2 * (j + 1) by ring]
  rcases j with _ | j
  · obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
    rw [qPochhammer_succ]
    obtain ⟨v, hv⟩ := poch_cong (K := K) 0 (κ' + 1)
    exact ⟨X ^ 2 * v, by
      rw [mul_zero, pow_zero, sub_self, zero_mul, zero_add, one_mul]
      rw [show 2 * (0 + (κ' + 1) + 1) = 2 * (κ' + 1) + 2 by ring, pow_add] at hv
      linear_combination hv⟩
  · obtain ⟨v, hv⟩ := poch_cong (K := K) j κ
    obtain ⟨w, hw⟩ := poch_cong (K := K) (j + 1) κ
    have hp := Pinv_succ (K := K) j
    refine ⟨X ^ (2 * (j + 1)) * v + X ^ (2 * (j + 1)) * X ^ (2 * (j + 2)) * w, ?_⟩
    rw [show 2 * (j + κ + 1) = 2 * κ + 2 * (j + 1) by ring, pow_add] at hv
    rw [show 2 * (j + 1 + κ + 1) = 2 * κ + 2 * (j + 2) by ring, pow_add] at hw
    linear_combination hv + X ^ (2 * (j + 1)) * hw - PQ * hp

/-- The last step of Theorem 212: from Lemma P215 (a) in the form
`Q^{−κ}y_κ = Σ_j (−1)ʲQ^{j(j+1)/2}e_{κ,j}·(Φ(κ + 2j) + Ψ(κ + 2j))`, the sizes of `Φ` and `Ψ`
and Lemma P215 (b) give `2κ − 1 − 2𝔇 + O(Q^{κ−1})`. -/
theorem size_of_hasSum (k : ℕ) {W : K⟦X⟧} (hW : HasSum (fun j : ℕ ↦
    (-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) * eC (k + 1) j *
      (Φ (k + 1 + 2 * j) + Ψ (k + 1 + 2 * j))) W) :
    ∃ c : K⟦X⟧, W = 2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 - 2 * frakD + X ^ (2 * k) * c := by
  set t : ℕ → K⟦X⟧ := fun j ↦ (-1 : K⟦X⟧) ^ j * X ^ (2 * j + 2 * j.choose 2) with ht
  have h1 := hW.mul_left (PQ * PQ)
  have h2 := ((hasSum_euler (K := K)).mul_left
    (PQ * (2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 + 2 * frakD))).add
    ((hasSum_euler_deriv (K := K)).mul_left (4 * PQ))
  obtain ⟨c, hc⟩ := X_pow_dvd_of_hasSum (m := 2 * k) (h1.sub h2) fun j ↦ by
    obtain ⟨u, hu⟩ := Φ_size (K := K) (k + 2 * j)
    obtain ⟨u', hu'⟩ := Ψ_size (K := K) (k + 1 + 2 * j)
    obtain ⟨v, hv⟩ := eC_cong (K := K) (k + 1) j (by omega)
    rw [show k + 2 * j + 1 = k + 1 + 2 * j by ring] at hu
    rw [show 2 * (k + 2 * j) = 2 * k + 4 * j by ring, pow_add] at hu
    rw [show 2 * (k + 1 + 2 * j + 2) = 2 * k + (4 * j + 6) by ring, pow_add] at hu'
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add] at hv
    set U := X ^ (4 * j) * u + X ^ (4 * j + 6) * u' with hU
    have hsum : PQ * PQ * (Φ (k + 1 + 2 * j) + Ψ (k + 1 + 2 * j)) =
        2 * ((k + 1 + 2 * j : ℕ) : K⟦X⟧) - 1 + 2 * frakD + X ^ (2 * k) * U := by
      rw [hU]; linear_combination hu + hu'
    refine ⟨(-1) ^ j * X ^ (2 * j + 2 * j.choose 2) * (X ^ 2 * v *
      (2 * ((k + 1 + 2 * j : ℕ) : K⟦X⟧) - 1 + 2 * frakD + X ^ (2 * k) * U) +
        PQ * Pinv j * U), ?_⟩
    have ev : eC (k + 1) j = PQ * Pinv j + X ^ (2 * k) * X ^ 2 * v := by
      linear_combination hv
    rw [ev]
    push_cast at hsum ⊢
    linear_combination ((-1) ^ j * X ^ (2 * j + 2 * j.choose 2) *
      (PQ * Pinv j + X ^ (2 * k) * X ^ 2 * v)) * hsum
  refine ⟨c * bInv PQ * bInv PQ, ?_⟩
  have hb := PQ_mul_bInv (K := K)
  linear_combination (bInv PQ * bInv PQ) * hc -
    (W - (2 * ((k + 1 : ℕ) : K⟦X⟧) - 1 - 2 * frakD)) * (bInv PQ * PQ + 1) * hb

end MockTheta.ZS
