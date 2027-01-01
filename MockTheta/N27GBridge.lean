module

public import MockTheta.N27Defs
public import MockTheta.N20T80
import Mathlib.Tactic

/-!
# The series of Theorem 40 of v59 in terms of the pair `V₊`, `V₋` (helper G of N27)

The series `𝐧`, `𝐪₀`, `𝐪₁`, `S[1]`, `S[θ]` of Theorem 40 of v59 (`n27_nvec`, `n27_q0vec`,
`n27_q1vec`, `n27_S`, written in the variable `t`) expressed through the objects of
`MockTheta.N20` and `MockTheta.N18` (partly in the base `p = −t`), with `Π = (−t; t²)∞`,
`J = (t²; t²)∞`, `0 < |t| < 1`:

* `n27_g_nvec`: `𝐧 = V₊/Π` (from (P), `n20_P_A1`, `n20_P_A0`);
* `n27_g_q1vec`: `𝐪₁ = [φ·V₋ − V₊]/(2Π)` (from (I1), `n20_N0_eq`, `n20_N1_eq`, and (P));
* `n27_g_q0vec`: `𝐪₀ = n20_q0` (the same series), so (I2) (`n20_I2`) applies;
* `n27_g_S_one`: `S[1] = −𝔱/Π` ((I3), `n20_frt_eq`);
* `n27_g_S_th`: `S[θ] = n18_Stheta (−t)` (the same series in the base `p = −t`);
* `n27_g_th`: `θ_j(t) = n14_theta (−t) j`;
* summability of the `θ`-weighted series (`n27_g_summable_N0`, `n27_g_summable_N1`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18
  MockTheta.N20

variable {t : ℂ}

/-! ### `𝔑`, `θ`, `ψ` in the notation of `MockTheta.N20` -/

lemma n27_g_frN_one (t : ℂ) : n27_frN t t = n20_nu (t ^ 2) t 0 := by
  rw [n27_frN, n20_nu]
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, neg_pow,
    ← pow_mul]
  ring

lemma n27_g_frN_three (t : ℂ) : n27_frN t (t ^ 3) = n20_nu (t ^ 2) t 1 := by
  rw [n27_frN, n20_nu]
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 1 * j) = ((j ^ 2 + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    neg_pow, ← pow_mul, ← pow_mul]
  ring

/-- `θ_j(t) = Σ_{|n|≤j} t^{−n²}` is `n14_theta (−t) j = Σ_{|n|≤j} (−1)ⁿ(−t)^{−n²}`. -/
lemma n27_g_th (t : ℂ) (j : ℕ) : n27_th t j = n14_theta (-t) j := by
  rw [n27_th, n14_theta]
  refine sum_congr rfl fun n _ ↦ ?_
  have e1 : ((-1 : ℂ) ^ n.natAbs) * ((-1) ^ n.natAbs)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [n20a_neg_one_zpow n, neg_pow t (n.natAbs ^ 2), n20a_neg_one_pow_sq, mul_inv]
  linear_combination (-(t ^ n.natAbs ^ 2)⁻¹) * e1

/-- `α_{j−1}(t²) = ψ_{j−1}(t)`. -/
lemma n27_g_alpha (t : ℂ) (j : ℕ) : n14_alpha (t ^ 2) ((j : ℤ) - 1) = n27_psi t j := by
  rw [n14_alpha, ite_eq_left (show (-1 : ℤ) ≤ (j : ℤ) - 1 by omega),
    show ((j : ℤ) - 1 + 1).toNat = j by omega, n27_psi]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [zTri_natCast, zpow_neg, zpow_natCast, ← pow_mul]
  congr 3
  rw [Nat.choose_two_right, Nat.succ_sub_one]
  have h := (Nat.even_mul_succ_self m).two_dvd
  rw [mul_comm (m + 1) m, Nat.mul_div_cancel' h]

/-! ### Summability -/

/-- A series of blocks `σ_j·(Σ_{i∈s_j} t^{e_j(i)})/(t²; t²)_j` with `|σ_j| ≤ 1`,
`e_j(i) ≥ j(j−1)/2` and `|s_j| ≤ 3^{j+1}` converges. -/
lemma n27_g_summable_block (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ι : Type*} (σ : ℕ → ℂ)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (s : ℕ → Finset ι) (e : ℕ → ι → ℕ)
    (he : ∀ j, ∀ i ∈ s j, j.choose 2 ≤ e j i) (hs : ∀ j, (s j).card ≤ 3 ^ (j + 1)) :
    Summable fun j : ℕ ↦ σ j * (∑ i ∈ s j, t ^ e j i) / (t ^ 2; t ^ 2)_j := by
  have hBs : Summable fun j : ℕ ↦ 3 * (‖t‖ ^ j.choose 2 * (3 / (1 - ‖t‖ ^ 2)) ^ j) :=
    (summable_pow_choose_two_mul_pow (norm_pos_iff.mpr ht0) ht _).mul_left 3
  exact Summable.of_norm_bounded hBs fun j ↦
    (n20a_lev_block ht (hσ j) j (s j) (e j) (he j) (hs j)).norm_le

/-- The series `Σ_j (−1)ʲt^{2j²+j}θ_j/(t²; t²)_j` converges. -/
lemma n27_g_summable_N0 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    Summable fun j : ℕ ↦ (-1) ^ j * t ^ (2 * j ^ 2 + j) * n27_th t j / (t ^ 2; t ^ 2)_j := by
  have h := n27_g_summable_block ht0 ht (fun j ↦ (-1) ^ j) (fun j ↦ by simp)
    (fun j ↦ Icc (-(j : ℤ)) j) (fun j n ↦ 2 * j ^ 2 + j - n.natAbs ^ 2)
    (fun j n hn ↦ n20a_exp_bound (by rw [mem_Icc] at hn; omega) (by omega))
    (fun j ↦ by
      have := n20a_card_bound j
      simp only [Int.card_Icc]
      omega)
  refine h.congr fun j ↦ ?_
  rw [mul_assoc, n27_g_th, n20a_theta_mul ht0 (by nlinarith)]

/-- The series `Σ_j (−1)ʲt^{2j²+3j}θ_{j+1}/(t²; t²)_j` converges. -/
lemma n27_g_summable_N1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    Summable fun j : ℕ ↦
      (-1) ^ j * t ^ (2 * j ^ 2 + 3 * j) * n27_th t (j + 1) / (t ^ 2; t ^ 2)_j := by
  have h := n27_g_summable_block ht0 ht (fun j ↦ (-1) ^ j) (fun j ↦ by simp)
    (fun j ↦ Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ))
    (fun j n ↦ 2 * j ^ 2 + 3 * j + 1 - n.natAbs ^ 2)
    (fun j n hn ↦ by
      have hm : n.natAbs ≤ j + 1 := by rw [mem_Icc] at hn; omega
      have h1 := Nat.pow_le_pow_left hm 2
      have h2 := PropN.choose_two_add_choose_two_succ j
      have h3 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      omega)
    (fun j ↦ by
      have := n20a_card_bound j
      simp only [Int.card_Icc]
      omega)
  have h' := h.mul_left t⁻¹
  refine h'.congr fun j ↦ ?_
  rw [n27_g_th, ← n20a_theta_mul ht0 (a := 2 * j ^ 2 + 3 * j + 1) (j := j + 1) (by nlinarith),
    pow_succ]
  field_simp

lemma n27_g_summable_frN (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (n : ℕ) :
    Summable fun j : ℕ ↦ (-1) ^ j * t ^ (2 * j ^ 2) * (t ^ (2 * n + 1)) ^ j / (t ^ 2; t ^ 2)_j := by
  refine (n20_summable_nu (pow_ne_zero 2 ht0) (n18_norm_sq_lt ht) t n).congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + n * j) = ((j ^ 2 + n * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    neg_pow, ← pow_mul, ← pow_mul]
  ring

/-! ### The vectors -/

/-- `𝐧 = V₊/Π` (from (P)). -/
theorem n27_g_nvec (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n27_nvec t = (qPochhammerInf (-t) (t ^ 2))⁻¹ • n20_Vp t := by
  have hPi := n18_Pi_ne_zero ht
  rw [n27_nvec, n20_Vp, n20_P_A1 ht0 ht, n20_P_A0 ht0 ht, n27_g_frN_one, n27_g_frN_three]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp

/-- `𝐪₀` is the vector `n20_q0` (the same series). -/
theorem n27_g_q0vec (t : ℂ) : n27_q0vec t = n20_q0 t := by
  rw [n27_q0vec, n20_q0, n20_Psi, n20_Psi]
  congr 1
  · congr 1
    refine tsum_congr fun j ↦ ?_
    rw [show (j : ℤ) + 0 - 1 = (j : ℤ) - 1 by ring, n27_g_alpha,
      show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, neg_pow,
      ← pow_mul]
    ring
  · congr 1
    refine tsum_congr fun j ↦ ?_
    rw [show (j : ℤ) + 1 - 1 = ((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring, n27_g_alpha,
      show ((j : ℤ) ^ 2 + 1 * j) = ((j ^ 2 + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      neg_pow, ← pow_mul]
    ring

lemma n27_g_N0 (t : ℂ) :
    n20_N0 t = ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + j) * n27_th t j / (t ^ 2; t ^ 2)_j := by
  rw [n20_N0]
  refine tsum_congr fun j ↦ ?_
  have hs : (-1 : ℂ) ^ (2 * j ^ 2 + j) = (-1) ^ j := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [neg_pow, hs, n27_g_th]

lemma n27_g_N1 (t : ℂ) :
    n20_N1 t = ∑' j : ℕ,
      (-1) ^ j * t ^ (2 * j ^ 2 + 3 * j) * n27_th t (j + 1) / (t ^ 2; t ^ 2)_j := by
  rw [n20_N1]
  refine tsum_congr fun j ↦ ?_
  have hs : (-1 : ℂ) ^ (2 * j ^ 2 + 3 * j) = (-1) ^ j := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_mul]
    norm_num
  rw [neg_pow, hs, n27_g_th]

/-- `𝐪₁ = [φ·V₋ − V₊]/(2Π)` (from (I1) and (P)). -/
theorem n27_g_q1vec (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n27_q1vec t = (2 * qPochhammerInf (-t) (t ^ 2))⁻¹ • (n14_phi t • n20_Vm t - n20_Vp t) := by
  have hPi := n18_Pi_ne_zero ht
  have hf1 : Summable fun j : ℕ ↦ (-1) ^ j * t ^ (2 * j ^ 2) * t ^ j / (t ^ 2; t ^ 2)_j := by
    simpa using n27_g_summable_frN ht0 ht 0
  have hf3 : Summable fun j : ℕ ↦ (-1) ^ j * t ^ (2 * j ^ 2) * (t ^ 3) ^ j / (t ^ 2; t ^ 2)_j := by
    simpa using n27_g_summable_frN ht0 ht 1
  have s1 : ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + j) * (n27_th t j - 1) / (t ^ 2; t ^ 2)_j =
      n20_N0 t - n27_frN t t := by
    rw [n27_g_N0, n27_frN, ← (n27_g_summable_N0 ht0 ht).tsum_sub hf1]
    refine tsum_congr fun j ↦ ?_
    ring
  have s2 : ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + 3 * j) * (n27_th t (j + 1) - 1) /
      (t ^ 2; t ^ 2)_j = n20_N1 t - n27_frN t (t ^ 3) := by
    rw [n27_g_N1, n27_frN, ← (n27_g_summable_N1 ht0 ht).tsum_sub hf3]
    refine tsum_congr fun j ↦ ?_
    ring
  have hA1 := n20_P_A1 ht0 ht
  have hA0 := n20_P_A0 ht0 ht
  have hN0 := n20_N0_eq ht0 ht
  have hN1 := n20_N1_eq ht0 ht
  rw [← n27_g_frN_one] at hA1
  rw [← n27_g_frN_three] at hA0
  rw [n27_q1vec, s1, s2, n20_Vm, n20_Vp]
  have e0 : n20_N0 t = n14_phi t * n20_B1 t / qPochhammerInf (-t) (t ^ 2) :=
    eq_div_of_mul_eq hPi hN0
  have e1 : n20_N1 t = n14_phi t * n20_B0 t / (t * qPochhammerInf (-t) (t ^ 2)) :=
    eq_div_of_mul_eq (mul_ne_zero ht0 hPi) (by linear_combination hN1)
  have e2 : n27_frN t t = n20_A1 t / qPochhammerInf (-t) (t ^ 2) :=
    eq_div_of_mul_eq hPi (by linear_combination -hA1)
  have e3 : n27_frN t (t ^ 3) = -n20_A0 t / (t * qPochhammerInf (-t) (t ^ 2)) :=
    eq_div_of_mul_eq (mul_ne_zero ht0 hPi) (by linear_combination hA0)
  rw [e0, e1, e2, e3]
  ext
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring

/-! ### The sums `S[g]` -/

/-- (I3) in the notation of v59: `S[1] = −𝔱/Π`. -/
theorem n27_g_S_one (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n27_S t (fun _ ↦ 1) = -(n20_frt t / qPochhammerInf (-t) (t ^ 2)) := by
  have hPi := n18_Pi_ne_zero ht
  have e : n27_S t (fun _ ↦ 1) = t * n20_D t := by
    rw [n27_S, n20_D, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hs : (-1 : ℂ) ^ (2 * k ^ 2 + 3 * k) = (-1) ^ k := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_mul]
      norm_num
    have h2 : (-t) ^ (2 * k + 1) = -t ^ (2 * k + 1) := by
      rw [neg_pow, pow_succ, pow_mul]; norm_num
    rw [neg_pow t (2 * k ^ 2 + 3 * k), hs, h2, pow_succ]
    ring
  rw [e, n20_frt_eq ht0 ht]
  field_simp

/-- `S[θ]` is `n18_Stheta (−t)` (the same series in the base `p = −t`). -/
theorem n27_g_S_th (t : ℂ) : n27_S t (n27_th t) = n18_Stheta (-t) := by
  rw [n27_S, n18_Stheta, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have hs : (-1 : ℂ) ^ (2 * k ^ 2 + 3 * k + 1) = -(-1) ^ k := by
    rw [pow_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_mul]
    norm_num
  have h2 : (-t) ^ (2 * k + 1) = -t ^ (2 * k + 1) := by
    rw [neg_pow, pow_succ, pow_mul]; norm_num
  rw [neg_pow t (2 * k ^ 2 + 3 * k + 1), hs, h2, neg_sq, n27_g_th]
  ring

end MockTheta.N27
