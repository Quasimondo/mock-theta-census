module

public import MockTheta.IrrPade2
public import MockTheta.IrrDegree
import Mathlib.Tactic

/-!
# v239 §3 at `δ = 2`, `a = 0`: degrees and the odd common divisor

* `deg B_{M,k}, deg A_{M,k} ≤ D_2 = 2M(M+1) + (2k+1)M + 2C(k+1,2) + k` (v239 (3.1) at `δ = 2`;
  `2C(k+1,2) + k = k² + 2k`), with `Q = X²`, `z_k = X^{2k+1}`: the coefficients are those of `δ = 1`
  with `X ↦ X²`;
* `g_{M,k} = ∏_{d ≤ M, d odd} Φ_d^{n_d}`, `n_d = min(ν_d(k), 2⌊M/d⌋)`, divides `A_{M,k}` and
  `B_{M,k}` (from Lemma P321 (a) at `δ = 2`). (v239 uses `N_d = min(⌊(M+1)/d⌋ + ⌊M/d⌋, ν_d(k))`
  for all odd `d ≤ 2M + 1`; the difference has degree `O(M)`.)
-/

@[expose] public section

open Finset Polynomial Function

namespace MockTheta.V239

/-- `X ↦ X²` as a ring endomorphism of `ℤ[X]`. -/
noncomputable abbrev ex2 : ℤ[X] →+* ℤ[X] := (expand ℤ 2).toRingHom

lemma ex2_X : ex2 X = (X : ℤ[X]) ^ 2 := by simp [ex2]

lemma natDegree_ex2 (p : ℤ[X]) : (ex2 p).natDegree = p.natDegree * 2 := by
  simp [ex2, natDegree_expand]

lemma natDegree_eP2_le {M j : ℕ} (hj : j ≤ M) :
    (eP ((X : ℤ[X]) ^ 2) M j).natDegree ≤ 2 * (j * (2 * M + 1 - j)) := by
  rw [← ex2_X, ← map_eP, natDegree_ex2]
  have := natDegree_eP_le hj
  omega

lemma natDegree_pP2_le {M m : ℕ} (hm : m ≤ M) :
    (pP ((X : ℤ[X]) ^ 2) M m).natDegree ≤ 2 * (m * (2 * M + 1 - m)) := by
  rw [← ex2_X, ← map_pP, natDegree_ex2]
  have := natDegree_pP_le hm
  omega

lemma z2_eq (k : ℕ) : (X : ℤ[X]) * (X ^ 2) ^ k = X ^ (2 * k + 1) := by ring

lemma natDegree_QM2_le (M k : ℕ) :
    (QM ((X : ℤ[X]) ^ 2) M (X * (X ^ 2) ^ k)).natDegree ≤
      2 * (M * (M + 1)) + (2 * k + 1) * M := by
  rw [z2_eq]
  unfold QM
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have := natDegree_eP2_le hj'
  obtain ⟨t, rfl⟩ : ∃ t, M = j + t := ⟨M - j, by omega⟩
  rw [show 2 * (j + t) + 1 - j = j + 2 * t + 1 by omega] at this
  nlinarith

lemma natDegree_PM2_le (M k : ℕ) :
    (PM ((X : ℤ[X]) ^ 2) M (X * (X ^ 2) ^ k)).natDegree ≤
      2 * (M * (M + 1)) + (2 * k + 1) * M := by
  rw [z2_eq]
  unfold PM
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have := natDegree_pP2_le hm'
  obtain ⟨t, rfl⟩ : ∃ t, M = m + t := ⟨M - m, by omega⟩
  rw [show 2 * (m + t) + 1 - m = m + 2 * t + 1 by omega] at this
  nlinarith

lemma W2X_eq (k : ℕ) : W2 ((X : ℤ[X]) ^ 2) X k = X ^ (2 * (k + 1).choose 2 + k) := by
  rw [W2_eq, ← pow_mul, ← pow_add]; ring_nf

lemma natDegree_U2_le : ∀ k, (U2 ((X : ℤ[X]) ^ 2) X k).natDegree ≤ 2 * (k + 1).choose 2
  | 0 => by simp [U2]
  | k + 1 => by
    rw [U2]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [W2X_eq, natDegree_X_pow, choose_two_succ (k + 1)]; omega
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - (X : ℤ[X]) * (X ^ 2) ^ k).natDegree ≤ 2 * k + 1 := by
        rw [z2_eq]; exact (natDegree_sub_le _ _).trans (by simp)
      have := natDegree_U2_le k
      rw [choose_two_succ (k + 1)]; omega

lemma natDegree_V2_le : ∀ k, (V2 ((X : ℤ[X]) ^ 2) X k).natDegree ≤ 2 * (k + 1).choose 2
  | 0 => by simp [V2]
  | k + 1 => by
    rw [V2]
    refine natDegree_mul_le.trans ?_
    have h1 : (-(1 - (X : ℤ[X]) * (X ^ 2) ^ k)).natDegree ≤ 2 * k + 1 := by
      rw [natDegree_neg, z2_eq]; exact (natDegree_sub_le _ _).trans (by simp)
    have := natDegree_V2_le k
    rw [choose_two_succ (k + 1)]; omega

/-- The degree bound `D` of v239 (3.1) at `δ = 2`. -/
def D2 (M k : ℕ) : ℕ := 2 * (M * (M + 1)) + (2 * k + 1) * M + 2 * (k + 1).choose 2 + k

lemma natDegree_B2_le (M k : ℕ) : (B2 ((X : ℤ[X]) ^ 2) X M k).natDegree ≤ D2 M k := by
  refine natDegree_mul_le.trans ?_
  have := natDegree_QM2_le M k; have := natDegree_V2_le k
  unfold D2; omega

lemma natDegree_A2_le (M k : ℕ) : (A2 ((X : ℤ[X]) ^ 2) X M k).natDegree ≤ D2 M k := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [W2X_eq, natDegree_X_pow]
    have := natDegree_PM2_le M k
    unfold D2; omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_QM2_le M k; have := natDegree_U2_le k
    unfold D2; omega

/-! ### The odd common divisor -/

/-- The multiplicity `n_d = min(ν_d(k), 2⌊M/d⌋)`. -/
def nd2 (M k d : ℕ) : ℕ := min ((2 * k + d - 1) / (2 * d)) (2 * (M / d))

/-- `g_{M,k} = ∏_{d ≤ M, d odd} Φ_d^{n_d}`. -/
noncomputable def gM2 (M k : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M k d

lemma gM2_monic (M k : ℕ) : (gM2 M k).Monic :=
  monic_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _

lemma natDegree_gM2 (M k : ℕ) :
    (gM2 M k).natDegree = ∑ d ∈ (Icc 1 M).filter Odd, nd2 M k d * d.totient := by
  rw [gM2, natDegree_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

/-- `g_{M,k}` divides `A_{M,k}` and `B_{M,k}` in `ℤ[X]` at `δ = 2`. -/
theorem gM2_dvd (M k : ℕ) :
    gM2 M k ∣ A2 ((X : ℤ[X]) ^ 2) X M k ∧ gM2 M k ∣ B2 ((X : ℤ[X]) ^ 2) X M k := by
  have hcop : (↑((Icc 1 M).filter Odd) : Set ℕ).Pairwise
      (IsCoprime on fun d ↦ (cyclotomic d ℤ ^ nd2 M k d).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat hde).pow
  have hmap : ∀ p : ℤ[X], (∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M k d ∣ p) →
      gM2 M k ∣ p := by
    intro p hp
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gM2_monic M k), gM2,
      Polynomial.map_prod]
    exact prod_dvd_of_coprime hcop fun d hd ↦ Polynomial.map_dvd _ (hp d hd)
  have hdiv : ∀ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ nd2 M k d ∣ A2 (X ^ 2) X M k ∧
      cyclotomic d ℤ ^ nd2 M k d ∣ B2 (X ^ 2) X M k := fun d hd ↦ by
    have hodd := (mem_filter.1 hd).2
    have h2 : M / d ≤ (M + 1) / d := Nat.div_le_div_right (by omega)
    exact cyc_pow_dvd_A2_B2 hodd (min_le_left _ _) ((min_le_right _ _).trans (by omega))
  exact ⟨hmap _ fun d hd ↦ (hdiv d hd).1, hmap _ fun d hd ↦ (hdiv d hd).2⟩

end MockTheta.V239
