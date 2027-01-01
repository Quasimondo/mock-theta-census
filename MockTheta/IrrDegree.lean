module

public import MockTheta.IrrPade
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# v239 §3 at `δ = 1`, `a = 0`: degrees, the common divisor `g_M`, and the integers `p_M`, `q_M`

* `deg B_{M,k}, deg A_{M,k} ≤ D = M(M+1) + (k+1)M + C(k+1,2) + k` (v239 (3.1) at `δ = 1`);
* `g_{M,k} = ∏_{d ≤ M} Φ_d^{⌊k/d⌋}` divides `A_{M,k}` and `B_{M,k}` when `2k ≤ 3M`
  (from Lemma P321 (a): for `d ≤ M`, `⌊k/d⌋ ≤ 2⌊M/d⌋`); it is monic of degree
  `Σ_{d ≤ M} ⌊k/d⌋ φ(d)`. (v239 uses `N_d = min(⌊(M+1)/d⌋ + ⌊M/d⌋, ⌊k/d⌋)` for all `d ≤ 2M + 1`;
  for `d ≤ M` this is `⌊k/d⌋`, and the factors with `d > M` change the degree by `O(M)` only.)
* a polynomial `h ∈ ℤ[X]` of degree `≤ D'` gives the integer `b^{D'} h(1/b)`.
-/

@[expose] public section

open Finset Polynomial Function

namespace MockTheta.V239

lemma natDegree_poch_le (s n : ℕ) : (poch (X : ℤ[X]) s n).natDegree ≤ s * n + n.choose 2 := by
  unfold poch
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ range n, (1 - (X : ℤ[X]) ^ (s + i)).natDegree ≤ s + i := fun i _ ↦
    (natDegree_sub_le _ _).trans (by simp)
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id, Nat.choose_two_right,
    mul_comm]

lemma natDegree_qc_le (n : ℕ) : (qc (X : ℤ[X]) n).natDegree ≤ (n + 1).choose 2 := by
  refine (natDegree_poch_le 1 n).trans (le_of_eq ?_)
  rw [choose_two_succ]; ring

lemma natDegree_qbin_le : ∀ n k : ℕ, (qbin (X : ℤ[X]) n k).natDegree ≤ k * (n - k)
  | n, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
    rw [qbin_succ_succ]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_qbin_le n k).trans ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
      exact Nat.mul_le_mul_right _ (by omega)
    · rcases Nat.lt_or_ge n (k + 1) with h | h
      · rw [qbin_eq_zero_of_lt _ h, mul_zero, natDegree_zero]; exact Nat.zero_le _
      · refine (natDegree_mul_le).trans ?_
        obtain ⟨t, rfl⟩ : ∃ t, n = k + 1 + t := ⟨n - (k + 1), by omega⟩
        have := natDegree_qbin_le (k + 1 + t) (k + 1)
        rw [natDegree_X_pow]
        rw [show k + 1 + t - (k + 1) = t by omega] at this
        rw [show k + 1 + t + 1 - (k + 1) = t + 1 by omega]
        nlinarith

lemma natDegree_eP_le {M j : ℕ} (hj : j ≤ M) :
    (eP (X : ℤ[X]) M j).natDegree ≤ j * (2 * M + 1 - j) := by
  unfold eP
  refine natDegree_mul_le.trans ?_
  have h1 : ((-1 : ℤ[X]) ^ j * X ^ (j.choose 2) * qbin X M j).natDegree ≤
      j.choose 2 + j * (M - j) := by
    refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_qbin_le M j))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow, show ((-1 : ℤ[X]) ^ j) = C ((-1) ^ j) by simp, natDegree_C]; simp
  refine (add_le_add h1 (natDegree_poch_le _ _)).trans (le_of_eq ?_)
  obtain ⟨t, rfl⟩ : ∃ t, M = j + t := ⟨M - j, by omega⟩
  rw [show j + t - j = t by omega, show j + t + 2 - j = t + 2 by omega,
    show 2 * (j + t) + 1 - j = j + 2 * t + 1 by omega]
  have := choose_two_mul_two j
  nlinarith

lemma natDegree_QM_le (M k : ℕ) :
    (QM (X : ℤ[X]) M (X ^ (k + 1))).natDegree ≤ M * (M + 1) + (k + 1) * M := by
  unfold QM
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have := natDegree_eP_le hj'
  obtain ⟨t, rfl⟩ : ∃ t, M = j + t := ⟨M - j, by omega⟩
  rw [show 2 * (j + t) + 1 - j = j + 2 * t + 1 by omega] at this
  nlinarith

lemma natDegree_pP_le {M m : ℕ} (hm : m ≤ M) :
    (pP (X : ℤ[X]) M m).natDegree ≤ m * (2 * M + 1 - m) := by
  unfold pP
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_eP_le (show j ≤ M by omega)
  have h2 := natDegree_qc_le (m - j)
  obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, M = j + t + u := ⟨M - (j + t), by omega⟩
  rw [show j + t - j = t by omega] at h2 ⊢
  rw [show 2 * (j + t + u) + 1 - j = j + 2 * t + 2 * u + 1 by omega] at h1
  rw [show 2 * (j + t + u) + 1 - (j + t) = j + t + 2 * u + 1 by omega]
  have := choose_two_mul_two (t + 1)
  nlinarith

lemma natDegree_PM_le (M k : ℕ) :
    (PM (X : ℤ[X]) M (X ^ (k + 1))).natDegree ≤ M * (M + 1) + (k + 1) * M := by
  unfold PM
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have := natDegree_pP_le hm'
  obtain ⟨t, rfl⟩ : ∃ t, M = m + t := ⟨M - m, by omega⟩
  rw [show 2 * (m + t) + 1 - m = m + 2 * t + 1 by omega] at this
  nlinarith

lemma Wk_eq {R : Type*} [CommRing R] (x : R) : ∀ k, Wk x k = x ^ ((k + 1).choose 2 + k)
  | 0 => by simp [Wk]
  | k + 1 => by
    rw [Wk, Wk_eq x k, ← pow_add, choose_two_succ (k + 1)]; ring_nf

lemma natDegree_Uk_le : ∀ k, (Uk (X : ℤ[X]) k).natDegree ≤ (k + 1).choose 2
  | 0 => by simp [Uk]
  | k + 1 => by
    rw [Uk]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Wk_eq, natDegree_X_pow, choose_two_succ (k + 1)]; omega
    · refine natDegree_mul_le.trans ?_
      have h1 : (1 - (X : ℤ[X]) ^ (k + 1)).natDegree ≤ k + 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have := natDegree_Uk_le k
      rw [choose_two_succ (k + 1)]; omega

lemma natDegree_Vk_le (k : ℕ) : (Vk (X : ℤ[X]) k).natDegree ≤ (k + 1).choose 2 := by
  rw [Vk_eq]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : ℤ[X]) ^ k) = C ((-1) ^ k) by simp, natDegree_C, zero_add]
  exact natDegree_qc_le k

/-- The degree bound `D` of v239 (3.1) at `δ = 1`. -/
def Dd (M k : ℕ) : ℕ := M * (M + 1) + (k + 1) * M + (k + 1).choose 2 + k

lemma natDegree_Bp_le (M k : ℕ) : (Bp (X : ℤ[X]) M k).natDegree ≤ Dd M k := by
  refine natDegree_mul_le.trans ?_
  have := natDegree_QM_le M k; have := natDegree_Vk_le k
  unfold Dd; omega

lemma natDegree_Ap_le (M k : ℕ) : (Ap (X : ℤ[X]) M k).natDegree ≤ Dd M k := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    rw [Wk_eq, natDegree_X_pow]
    have := natDegree_PM_le M k
    unfold Dd; omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_QM_le M k; have := natDegree_Uk_le k
    unfold Dd; omega

/-! ### The common divisor -/

/-- `g_{M,k} = ∏_{1 ≤ d ≤ M} Φ_d^{⌊k/d⌋}`. -/
noncomputable def gM (M k : ℕ) : ℤ[X] := ∏ d ∈ Icc 1 M, cyclotomic d ℤ ^ (k / d)

lemma gM_monic (M k : ℕ) : (gM M k).Monic :=
  monic_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _

lemma natDegree_gM (M k : ℕ) : (gM M k).natDegree = ∑ d ∈ Icc 1 M, k / d * d.totient := by
  rw [gM, natDegree_prod_of_monic _ _ fun d _ ↦ (cyclotomic.monic d ℤ).pow _]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [natDegree_pow, natDegree_cyclotomic]

lemma div_le_two_mul_div {M k d : ℕ} (h2k : 2 * k ≤ 3 * M) (hd : 0 < d) (hdM : d ≤ M) :
    k / d ≤ (M + 1) / d + M / d := by
  have hq : 1 ≤ M / d := (Nat.one_le_div_iff hd).2 hdM
  have hM := Nat.div_add_mod M d
  have hr := Nat.mod_lt M hd
  have h1 : k / d < 2 * (M / d) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    nlinarith
  have h2 : M / d ≤ (M + 1) / d := Nat.div_le_div_right (by omega)
  omega

/-- `g_{M,k}` divides `A_{M,k}` and `B_{M,k}` in `ℤ[X]` when `2k ≤ 3M`. -/
theorem gM_dvd {M k : ℕ} (h2k : 2 * k ≤ 3 * M) :
    gM M k ∣ Ap (X : ℤ[X]) M k ∧ gM M k ∣ Bp (X : ℤ[X]) M k := by
  have hcop : (↑(Icc 1 M) : Set ℕ).Pairwise
      (IsCoprime on fun d ↦ (cyclotomic d ℤ ^ (k / d)).map (Int.castRingHom ℚ)) := by
    intro d _ e _ hde
    simp only [Function.onFun, Polynomial.map_pow, map_cyclotomic]
    exact (cyclotomic.isCoprime_rat hde).pow
  have hmap : ∀ p : ℤ[X], (∀ d ∈ Icc 1 M, cyclotomic d ℤ ^ (k / d) ∣ p) → gM M k ∣ p := by
    intro p hp
    rw [← map_dvd_map (Int.castRingHom ℚ) (RingHom.injective_int _) (gM_monic M k), gM,
      Polynomial.map_prod]
    exact prod_dvd_of_coprime hcop fun d hd ↦ Polynomial.map_dvd _ (hp d hd)
  have hdiv : ∀ d ∈ Icc 1 M, cyclotomic d ℤ ^ (k / d) ∣ Ap (X : ℤ[X]) M k ∧
      cyclotomic d ℤ ^ (k / d) ∣ Bp (X : ℤ[X]) M k := fun d hd ↦ by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hd
    exact cyc_pow_dvd_Ap_Bp (by omega) le_rfl (div_le_two_mul_div h2k (by omega) h2)
  exact ⟨hmap _ fun d hd ↦ (hdiv d hd).1, hmap _ fun d hd ↦ (hdiv d hd).2⟩

/-! ### Integers from polynomials -/

/-- The integer `Σ_{i ≤ D'} h_i b^{D'−i}`, which is `b^{D'} h(1/b)` when `deg h ≤ D'`. -/
def revInt (h : ℤ[X]) (D' : ℕ) (b : ℤ) : ℤ := ∑ i ∈ range (D' + 1), h.coeff i * b ^ (D' - i)

lemma revInt_cast {h : ℤ[X]} {D' : ℕ} (hh : h.natDegree ≤ D') {b : ℤ} (hb : b ≠ 0) :
    (revInt h D' b : ℝ) = (b : ℝ) ^ D' * h.eval₂ (Int.castRingHom ℝ) (b : ℝ)⁻¹ := by
  rw [revInt, eval₂_eq_sum_range' _ (show h.natDegree < D' + 1 by omega), mul_sum]
  push_cast
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [inv_pow, show (b : ℝ) ^ D' = b ^ (D' - i) * b ^ i by rw [← pow_add]; congr 1; omega]
  field_simp
  simp

end MockTheta.V239
