module

public import MockTheta.IrrMockDefs
public import MockTheta.IrrMaassDegree
import Mathlib.Tactic

/-!
# v240 Lemma P323 (b1): the degrees of `B_{M,M}` and `A_{M,M}`

With `Q = X²`, `u = u_s X^{u_p}`, `z = z_s X^{z_p}` (`u_s, z_s ∈ ℤ`), `k = M`:

* `deg e_j ≤ 4Mj − 2j² + u_p j`, so `deg Q_M(X^{2M} z) ≤ 4M² + (u_p + z_p)M`;
* `deg p_m (X^{2M} z)^m ≤ 4M² + (u_p + z_p)M` for `m ≤ M`;
* `deg V_k ≤ k z_p + k(k−1)`, `deg W_k ≤ k(u_p + z_p) + k(k−1)`, `deg U_k ≤ k(u_p + z_p) + k(k−1)`;
* hence `deg B_{M,M}, deg A_{M,M} ≤ D(M) = 5M² + (2u_p + 2z_p − 1)M`.
-/

@[expose] public section

open Finset Polynomial

namespace MockTheta.V239

lemma hd_two_choose : ∀ n : ℕ, 2 * n.choose 2 + n = n * n
  | 0 => by simp
  | n + 1 => by
    have := hd_two_choose n
    rw [choose_two_succ]; nlinarith

lemma hd_deg_qbin (n k : ℕ) : (qbin ((X : ℤ[X]) ^ 2) n k).natDegree ≤ k * (n - k) * 2 := by
  rw [← ex2_X, ← map_qbin, natDegree_ex2]
  exact Nat.mul_le_mul_right _ (natDegree_qbin_le n k)

lemma hd_deg_u (us : ℤ) (up : ℕ) : (C us * (X : ℤ[X]) ^ up).natDegree ≤ up :=
  natDegree_C_mul_X_pow_le us up

lemma hd_deg_Qpow (i : ℕ) : (((X : ℤ[X]) ^ 2) ^ i).natDegree = 2 * i := by
  rw [← pow_mul, natDegree_X_pow]

/-- `deg (u Q^k; Q)_n ≤ n (u_p + 2k) + 2 C(n,2)`. -/
lemma hd_deg_apoch (us : ℤ) (up k n : ℕ) :
    (apoch (C us * (X : ℤ[X]) ^ up) (X ^ 2) k n).natDegree ≤ n * (up + 2 * k) + 2 * n.choose 2 := by
  unfold apoch
  refine (natDegree_prod_le _ _).trans ?_
  rw [← deg_sum_lin]
  refine sum_le_sum fun i _ ↦ ?_
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [hd_deg_Qpow]
  have := hd_deg_u us up
  omega

/-- `deg e_j ≤ 2j² + 4jt + u_p j` for `M = j + t`. -/
lemma hd_deg_eH (us : ℤ) (up j t : ℕ) :
    (eH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (j + t) j).natDegree ≤ 2 * j * j + 4 * j * t + up * j := by
  unfold eH
  have h1 : ((-1 : ℤ[X]) ^ j).natDegree = 0 := by
    rcases neg_one_pow_eq_or ℤ[X] j with h | h <;> rw [h] <;> simp
  have h2 : (((X : ℤ[X]) ^ 2) ^ j.choose 2).natDegree = 2 * j.choose 2 := hd_deg_Qpow _
  have h3 := hd_deg_qbin (j + t) j
  have h4 := hd_deg_apoch us up (j + t + 1 - j) j
  rw [show j + t - j = t by omega] at h3
  rw [show j + t + 1 - j = t + 1 by omega] at h4 ⊢
  refine natDegree_mul_le.trans ?_
  refine (add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans
    (add_le_add h1.le h2.le)) h3)) h4).trans ?_
  nlinarith [hd_two_choose j]

lemma hd_deg_eH' (us : ℤ) {up M j : ℕ} (hj : j ≤ M) :
    (eH ((X : ℤ[X]) ^ 2) (C us * X ^ up) M j).natDegree ≤
      2 * j * j + 4 * j * (M - j) + up * j := by
  have := hd_deg_eH us up j (M - j)
  rwa [show j + (M - j) = M by omega] at this

lemma hd_deg_QH (us : ℤ) {up zp M : ℕ} {w : ℤ[X]} (hw : w.natDegree ≤ 2 * M + zp) :
    (QH ((X : ℤ[X]) ^ 2) (C us * X ^ up) M w).natDegree ≤ 4 * M * M + (up + zp) * M := by
  unfold QH
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
  refine natDegree_mul_le.trans ?_
  have he := hd_deg_eH' us (up := up) hj'
  have hp : (w ^ j).natDegree ≤ j * (2 * M + zp) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw)
  obtain ⟨t, rfl⟩ : ∃ t, M = j + t := ⟨M - j, by omega⟩
  rw [show j + t - j = t by omega] at he
  nlinarith

lemma hd_deg_PH (us : ℤ) {up zp M : ℕ} {w : ℤ[X]} (hw : w.natDegree ≤ 2 * M + zp) :
    (PH ((X : ℤ[X]) ^ 2) (C us * X ^ up) M w).natDegree ≤ 4 * M * M + (up + zp) * M := by
  unfold PH
  refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  refine natDegree_mul_le.trans ?_
  have hp : (w ^ m).natDegree ≤ m * (2 * M + zp) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hw)
  have hpm : (pH ((X : ℤ[X]) ^ 2) (C us * X ^ up) M m).natDegree ≤
      4 * M * M + (up + zp) * M - m * (2 * M + zp) := by
    unfold pH
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    refine natDegree_mul_le.trans ?_
    have he := hd_deg_eH' us (up := up) (show j ≤ M by omega)
    have ha := hd_deg_apoch us up 0 (m - j)
    obtain ⟨d, rfl⟩ : ∃ d, m = j + d := ⟨m - j, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, M = j + d + e := ⟨M - (j + d), by omega⟩
    rw [show j + d - j = d by omega] at ha ⊢
    rw [show j + d + e - j = d + e by omega] at he
    have hc := hd_two_choose d
    refine Nat.le_sub_of_add_le ?_
    nlinarith [Nat.zero_le (e * e), Nat.zero_le (j * e), Nat.zero_le (d * e),
      Nat.zero_le (up * e), Nat.zero_le (zp * e)]
  have : m * (2 * M + zp) ≤ 4 * M * M + (up + zp) * M := by nlinarith
  omega

lemma hd_deg_z (zs : ℤ) (zp M : ℕ) :
    (((X : ℤ[X]) ^ 2) ^ M * (C zs * X ^ zp)).natDegree ≤ 2 * M + zp := by
  refine natDegree_mul_le.trans ?_
  rw [hd_deg_Qpow]
  have := natDegree_C_mul_X_pow_le zs zp
  omega

lemma hd_deg_lin (zs : ℤ) (zp k : ℕ) :
    (1 - ((X : ℤ[X]) ^ 2) ^ k * (C zs * X ^ zp)).natDegree ≤ 2 * k + zp := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_mul_le.trans ?_
  rw [hd_deg_Qpow]
  have := natDegree_C_mul_X_pow_le zs zp
  omega

lemma hd_deg_VH (zs : ℤ) (zp : ℕ) : ∀ k,
    (VH ((X : ℤ[X]) ^ 2) (C zs * X ^ zp) k).natDegree ≤ k * zp + 2 * k.choose 2
  | 0 => by simp [VH]
  | k + 1 => by
    have ih := hd_deg_VH zs zp k
    have h1 := hd_deg_lin zs zp k
    rw [VH, choose_two_succ]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_neg]
    nlinarith

lemma hd_deg_WH (us zs : ℤ) (up zp : ℕ) : ∀ k,
    (WH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) k).natDegree ≤
      k * (up + zp) + 2 * k.choose 2
  | 0 => by simp [WH]
  | k + 1 => by
    have ih := hd_deg_WH us zs up zp k
    rw [WH, choose_two_succ]
    refine natDegree_mul_le.trans ?_
    have h1 : (C us * (X : ℤ[X]) ^ up * ((X : ℤ[X]) ^ 2) ^ k * (C zs * X ^ zp)).natDegree ≤
        up + 2 * k + zp := by
      refine natDegree_mul_le.trans ?_
      refine (add_le_add (natDegree_mul_le.trans (add_le_add (hd_deg_u us up)
        (hd_deg_Qpow k).le)) (natDegree_C_mul_X_pow_le zs zp)).trans ?_
      omega
    nlinarith

lemma hd_deg_UH (us zs : ℤ) (up zp : ℕ) : ∀ k,
    (UH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) k).natDegree ≤
      k * (up + zp) + 2 * k.choose 2
  | 0 => by simp [UH]
  | k + 1 => by
    have ih := hd_deg_UH us zs up zp k
    have hw := hd_deg_WH us zs up zp k
    have h1 := hd_deg_lin zs zp k
    rw [UH, choose_two_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · nlinarith
    · refine natDegree_mul_le.trans ?_
      nlinarith

/-- `deg B_{M,M} ≤ D(M) = 5M² + (2u_p + 2z_p − 1)M` (v240 Lemma P323 (b1)). -/
theorem natDegree_BH_le (us zs : ℤ) {up zp M : ℕ} (hup : 1 ≤ up) (hzp : 1 ≤ zp) :
    (BH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M).natDegree ≤ DH up zp M := by
  unfold BH DH
  refine natDegree_mul_le.trans ?_
  have hq := hd_deg_QH us (up := up) (hd_deg_z zs zp M)
  have hv := hd_deg_VH zs zp M
  have hc := hd_two_choose M
  obtain ⟨u', rfl⟩ : ∃ u', up = u' + 1 := ⟨up - 1, by omega⟩
  rw [show 2 * (u' + 1) + 2 * zp - 1 = 2 * u' + 2 * zp + 1 by omega]
  nlinarith

/-- `deg A_{M,M} ≤ D(M) = 5M² + (2u_p + 2z_p − 1)M` (v240 Lemma P323 (b1)).
[formalises: v240 Lemma P323 (b1, degrees)] -/
theorem natDegree_AH_le (us zs : ℤ) {up zp M : ℕ} (hup : 1 ≤ up) (hzp : 1 ≤ zp) :
    (AH ((X : ℤ[X]) ^ 2) (C us * X ^ up) (C zs * X ^ zp) M M).natDegree ≤ DH up zp M := by
  unfold AH DH
  have hq := hd_deg_QH us (up := up) (hd_deg_z zs zp M)
  have hp := hd_deg_PH us (up := up) (hd_deg_z zs zp M)
  have hw := hd_deg_WH us zs up zp M
  have hu := hd_deg_UH us zs up zp M
  have hc := hd_two_choose M
  obtain ⟨u', rfl⟩ : ∃ u', up = u' + 1 := ⟨up - 1, by omega⟩
  rw [show 2 * (u' + 1) + 2 * zp - 1 = 2 * u' + 2 * zp + 1 by omega]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> refine natDegree_mul_le.trans ?_ <;>
    nlinarith

end MockTheta.V239
