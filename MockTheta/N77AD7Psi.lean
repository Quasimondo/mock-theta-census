module

public import MockTheta.N77AD4Psi4
import Mathlib.Tactic

/-!
# `Ψ₃(±e^{−t})`, `Ψ₄(−e^{−t})` are `O(1)`

With `u = t/24`, `g(n) = e^{−un²}` and the pentagonal exponents
`(3m² ∓ m)/2 = ((6m ∓ 1)² − 1)/24`, each of `Ψ₃(e^{−t})`, `Ψ₃(−e^{−t})`, `Ψ₄(−e^{−t})` equals
`e^u·Σ_{k≥0} ψ_k g(k + 1)` with `ψ` of period `24` and mean `0` (`n77_ad7_Psi3_eq`,
`n77_ad7_Psi3n_eq`, `n77_ad7_Psi4n_eq`; the signs `(−1)^{(3m² ∓ m)/2}` have period `4` in `m`).
`QSeries.Analytic.periodic_gauss_expansion` with `K = 0` bounds the sums, so the three values
are bounded on `0 < t ≤ 1/2` (`n77_ad7_Psi_bdd`).
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

/-! ### The exponents -/

lemma n77_ad7_e1 (t : ℝ) (n : ℕ) : (rexp (-t) : ℂ) ^ n77_ad1_pent (n + 1) =
    cexp ((t / 24 : ℝ) : ℂ) * n77_ad4_g (t / 24) (6 * n + 5) := by
  rw [n77_ad4_qpow, n77_ad4_pent_cast, n77_ad4_g, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n77_ad7_e2 (t : ℝ) (n : ℕ) : (rexp (-t) : ℂ) ^ (n77_ad1_pent (n + 1) + (n + 1)) =
    cexp ((t / 24 : ℝ) : ℂ) * n77_ad4_g (t / 24) (6 * n + 7) := by
  rw [n77_ad4_qpow, n77_ad4_g, ← Complex.exp_add]
  have := n77_ad4_pent_cast n
  push_cast at this ⊢
  rw [this]; congr 1; ring

/-- The general term with a unimodular factor `w`. -/
lemma n77_ad7_term (w : ℂ) (t : ℝ) (n : ℕ) :
    (w * (rexp (-t) : ℂ)) ^ n77_ad1_pent (n + 1) * (1 - (w * (rexp (-t) : ℂ)) ^ (n + 1)) =
      cexp ((t / 24 : ℝ) : ℂ) * (w ^ n77_ad1_pent (n + 1) * n77_ad4_g (t / 24) (6 * n + 5) -
        w ^ (n77_ad1_pent (n + 1) + (n + 1)) * n77_ad4_g (t / 24) (6 * n + 7)) := by
  have h1 := n77_ad7_e1 t n
  have h2 := n77_ad7_e2 t n
  rw [pow_add] at h2
  rw [mul_pow, mul_pow, pow_add]
  linear_combination w ^ n77_ad1_pent (n + 1) * h1 -
    w ^ n77_ad1_pent (n + 1) * w ^ (n + 1) * h2

/-- Parity of the pentagonal numbers: `(3m² − m)/2` is odd iff `m ≡ 1, 2 (mod 4)`. -/
lemma n77_ad7_pent_par (n : ℕ) :
    n77_ad1_pent (n + 1) % 2 = if n % 4 = 0 ∨ n % 4 = 1 then 1 else 0 := by
  rw [n77_ad1_pent_eq]
  have h2 := n77_ad1_choose_two_succ n
  obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < 4 ∧ n = 4 * a + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  generalize (4 * a + r + 1).choose 2 = X at h2 ⊢
  rw [show (4 * a + r) % 4 = r by omega]
  interval_cases r <;> norm_num <;> ring_nf at h2 ⊢ <;> generalize a ^ 2 = Y at h2 <;> omega

lemma n77_ad7_neg_one_pow (N : ℕ) : (-1 : ℂ) ^ N = if N % 2 = 1 then -1 else 1 := by
  rw [← Nat.mod_add_div N 2, pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

/-- `(−1)^{(3m² − m)/2}` with `m = n + 1`. -/
def n77_ad7_s1 (n : ℕ) : ℂ := if n % 4 = 0 ∨ n % 4 = 1 then -1 else 1

/-- `(−1)^{(3m² + m)/2}` with `m = n + 1`. -/
def n77_ad7_s2 (n : ℕ) : ℂ := if n % 4 = 1 ∨ n % 4 = 2 then -1 else 1

/-- `(−1)^{n + 1}`. -/
def n77_ad7_s3 (n : ℕ) : ℂ := if n % 4 = 0 ∨ n % 4 = 2 then -1 else 1

lemma n77_ad7_sgn1 (n : ℕ) : (-1 : ℂ) ^ n77_ad1_pent (n + 1) = n77_ad7_s1 n := by
  rw [n77_ad7_neg_one_pow, n77_ad7_pent_par, n77_ad7_s1]
  split_ifs <;> simp_all

lemma n77_ad7_sgn2 (n : ℕ) : (-1 : ℂ) ^ (n77_ad1_pent (n + 1) + (n + 1)) = n77_ad7_s2 n := by
  rw [n77_ad7_neg_one_pow, n77_ad7_s2]
  have h := n77_ad7_pent_par n
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have e : (n77_ad1_pent (n + 1) + (n + 1)) % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
    split_ifs at h ⊢ <;> omega
  rw [e]; split_ifs <;> simp_all

lemma n77_ad7_sgn3 (n : ℕ) : (-1 : ℂ) ^ (n + 1) = n77_ad7_s3 n := by
  rw [n77_ad7_neg_one_pow, n77_ad7_s3]
  split_ifs <;> first | rfl | omega

lemma n77_ad7_s_per (j l : ℕ) : n77_ad7_s1 (j + 4 * l) = n77_ad7_s1 j ∧
    n77_ad7_s2 (j + 4 * l) = n77_ad7_s2 j ∧ n77_ad7_s3 (j + 4 * l) = n77_ad7_s3 j := by
  simp only [n77_ad7_s1, n77_ad7_s2, n77_ad7_s3, show (j + 4 * l) % 4 = j % 4 by omega,
    and_self]

lemma n77_ad7_s_bnd (n : ℕ) : ‖n77_ad7_s1 n‖ ≤ 1 ∧ ‖n77_ad7_s2 n‖ ≤ 1 ∧ ‖n77_ad7_s3 n‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n77_ad7_s1, n77_ad7_s2, n77_ad7_s3] <;> split_ifs <;> simp

/-! ### Residue splits -/

/-- `S_b = Σ_l g(24l + b)`. -/
def n77_ad7_S (u : ℝ) (b : ℕ) : ℂ := ∑' l : ℕ, n77_ad4_g u (24 * l + b)

/-- The `k`-side split modulo `24`. -/
lemma n77_ad7_kside {u : ℝ} (hu : 0 < u) (ψ : ℕ → ℂ) (hper : ∀ j l, ψ (j + 24 * l) = ψ j)
    (hb : ∀ k, ‖ψ k‖ ≤ 1) :
    ∑' k : ℕ, ψ k * n77_ad4_g u (k + 1) = ∑ r ∈ range 24, ψ r * n77_ad7_S u (r + 1) := by
  have hTs : Summable fun k : ℕ ↦ ψ k * n77_ad4_g u (k + 1) := by
    refine Summable.of_norm_bounded ((n77_ad4_g_summable hu 1 1 le_rfl).norm) fun k ↦ ?_
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb k)
  have : NeZero 24 := ⟨by norm_num⟩
  rw [Nat.sumByResidueClasses hTs 24,
    sum_zmod_val (fun r ↦ ∑' m : ℕ, ψ (r + 24 * m) * n77_ad4_g u (r + 24 * m + 1))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [hper, tsum_mul_left, n77_ad7_S]
  congr 1
  exact tsum_congr fun m ↦ by congr 1; ring

/-- The `n`-side split modulo `4`. -/
lemma n77_ad7_nside {u : ℝ} (hu : 0 < u) (c1 c2 : ℕ → ℂ) (h1 : ∀ j l, c1 (j + 4 * l) = c1 j)
    (h2 : ∀ j l, c2 (j + 4 * l) = c2 j) (hb1 : ∀ k, ‖c1 k‖ ≤ 1) (hb2 : ∀ k, ‖c2 k‖ ≤ 1) :
    ∑' n : ℕ, (c1 n * n77_ad4_g u (6 * n + 5) - c2 n * n77_ad4_g u (6 * n + 7)) =
      ∑ r ∈ range 4, (c1 r * n77_ad7_S u (6 * r + 5) - c2 r * n77_ad7_S u (6 * r + 7)) := by
  have sg := fun a b (ha : 1 ≤ a) ↦ n77_ad4_g_summable hu a b ha
  have hA : Summable fun n : ℕ ↦
      c1 n * n77_ad4_g u (6 * n + 5) - c2 n * n77_ad4_g u (6 * n + 7) := by
    refine Summable.of_norm_bounded ((sg 6 5 (by norm_num)).norm.add (sg 6 7 (by norm_num)).norm)
      fun n ↦ ?_
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_of_le_one_left (norm_nonneg _) (hb1 n)
    · exact mul_le_of_le_one_left (norm_nonneg _) (hb2 n)
  have : NeZero 4 := ⟨by norm_num⟩
  rw [Nat.sumByResidueClasses hA 4, sum_zmod_val (fun r ↦ ∑' m : ℕ,
    (c1 (r + 4 * m) * n77_ad4_g u (6 * (r + 4 * m) + 5) -
      c2 (r + 4 * m) * n77_ad4_g u (6 * (r + 4 * m) + 7)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [h1, h2]
  have e5 : ∀ m : ℕ, 6 * (r + 4 * m) + 5 = 24 * m + (6 * r + 5) := fun m ↦ by ring
  have e7 : ∀ m : ℕ, 6 * (r + 4 * m) + 7 = 24 * m + (6 * r + 7) := fun m ↦ by ring
  simp only [e5, e7]
  rw [((sg 24 _ (by norm_num)).mul_left (c1 r)).tsum_sub ((sg 24 _ (by norm_num)).mul_left (c2 r)),
    tsum_mul_left, tsum_mul_left, n77_ad7_S, n77_ad7_S]

lemma n77_ad7_S1 {u : ℝ} (hu : 0 < u) : n77_ad7_S u 1 = n77_ad4_g u 1 + n77_ad7_S u 25 := by
  rw [n77_ad7_S, (n77_ad4_g_summable hu 24 1 (by norm_num)).tsum_eq_zero_add]
  simp only [mul_zero, zero_add, n77_ad7_S]
  congr 1

lemma n77_ad7_g1 (u : ℝ) : cexp (u : ℂ) * n77_ad4_g u 1 = 1 := by
  rw [n77_ad4_g, ← Complex.exp_add]; simp

lemma n77_ad7_conv (u : ℝ) (ψ : ℕ → ℂ) :
    ∑' k : ℕ, ψ k * cexp (-(u : ℂ) * ((k : ℂ) + 1) ^ 2) =
      ∑' k : ℕ, ψ k * n77_ad4_g u (k + 1) := by
  refine tsum_congr fun k ↦ ?_
  rw [n77_ad4_g]; push_cast; rfl

/-! ### The three representations -/

/-- `ψ` for `Ψ₃(e^{−t})`: `1` at `k ≡ 0 (mod 6)`, `−1` at `k ≡ 4 (mod 6)`. -/
def n77_ad7_psiA (k : ℕ) : ℂ :=
  if k % 24 = 0 ∨ k % 24 = 6 ∨ k % 24 = 12 ∨ k % 24 = 18 then 1
  else if k % 24 = 4 ∨ k % 24 = 10 ∨ k % 24 = 16 ∨ k % 24 = 22 then -1 else 0

/-- `ψ` for `Ψ₃(−e^{−t})`: `1` at `k ≡ 0, 4, 6, 10`, `−1` at `k ≡ 12, 16, 18, 22 (mod 24)`. -/
def n77_ad7_psiB (k : ℕ) : ℂ :=
  if k % 24 = 0 ∨ k % 24 = 4 ∨ k % 24 = 6 ∨ k % 24 = 10 then 1
  else if k % 24 = 12 ∨ k % 24 = 16 ∨ k % 24 = 18 ∨ k % 24 = 22 then -1 else 0

/-- `ψ` for `Ψ₄(−e^{−t})`: `1` at `k ≡ 0, 10, 16, 18`, `−1` at `k ≡ 4, 6, 12, 22 (mod 24)`. -/
def n77_ad7_psiC (k : ℕ) : ℂ :=
  if k % 24 = 0 ∨ k % 24 = 10 ∨ k % 24 = 16 ∨ k % 24 = 18 then 1
  else if k % 24 = 4 ∨ k % 24 = 6 ∨ k % 24 = 12 ∨ k % 24 = 22 then -1 else 0

lemma n77_ad7_psi_per (j l : ℕ) : n77_ad7_psiA (j + 24 * l) = n77_ad7_psiA j ∧
    n77_ad7_psiB (j + 24 * l) = n77_ad7_psiB j ∧ n77_ad7_psiC (j + 24 * l) = n77_ad7_psiC j := by
  simp only [n77_ad7_psiA, n77_ad7_psiB, n77_ad7_psiC, Nat.add_mul_mod_self_left, and_self]

lemma n77_ad7_psi_bnd (k : ℕ) :
    ‖n77_ad7_psiA k‖ ≤ 1 ∧ ‖n77_ad7_psiB k‖ ≤ 1 ∧ ‖n77_ad7_psiC k‖ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n77_ad7_psiA, n77_ad7_psiB, n77_ad7_psiC] <;>
    split_ifs <;> simp

/-- `Ψ₃(e^{−t}) = e^{t/24}·Σ_k ψ_k e^{−(t/24)(k+1)²}`. -/
theorem n77_ad7_Psi3_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_Psi3 (rexp (-t) : ℂ) = cexp ((t / 24 : ℝ) : ℂ) *
      ∑' k : ℕ, n77_ad7_psiA k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hu : 0 < t / 24 := by positivity
  have hterm : ∀ n : ℕ, (rexp (-t) : ℂ) ^ n77_ad1_pent (n + 1) * (1 - (rexp (-t) : ℂ) ^ (n + 1)) =
      cexp ((t / 24 : ℝ) : ℂ) * ((fun _ ↦ (1 : ℂ)) n * n77_ad4_g (t / 24) (6 * n + 5) -
        (fun _ ↦ (1 : ℂ)) n * n77_ad4_g (t / 24) (6 * n + 7)) := by
    intro n; simpa using n77_ad7_term 1 t n
  rw [n77_ad1_Psi3, tsum_congr hterm, tsum_mul_left,
    n77_ad7_nside hu _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp),
    n77_ad7_conv, n77_ad7_kside hu _ (fun j l ↦ (n77_ad7_psi_per j l).1)
      (fun k ↦ (n77_ad7_psi_bnd k).1)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, n77_ad7_psiA]
  norm_num
  rw [n77_ad7_S1 hu]
  have hg := n77_ad7_g1 (t / 24)
  push_cast at hg ⊢
  linear_combination -hg

/-- `Ψ₃(−e^{−t}) = e^{t/24}·Σ_k ψ_k e^{−(t/24)(k+1)²}`. -/
theorem n77_ad7_Psi3n_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_Psi3 (-(rexp (-t) : ℂ)) = cexp ((t / 24 : ℝ) : ℂ) *
      ∑' k : ℕ, n77_ad7_psiB k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hu : 0 < t / 24 := by positivity
  have hterm : ∀ n : ℕ,
      (-(rexp (-t) : ℂ)) ^ n77_ad1_pent (n + 1) * (1 - (-(rexp (-t) : ℂ)) ^ (n + 1)) =
      cexp ((t / 24 : ℝ) : ℂ) * (n77_ad7_s1 n * n77_ad4_g (t / 24) (6 * n + 5) -
        n77_ad7_s2 n * n77_ad4_g (t / 24) (6 * n + 7)) := by
    intro n
    rw [show (-(rexp (-t) : ℂ)) = -1 * (rexp (-t) : ℂ) by ring,
      n77_ad7_term, n77_ad7_sgn1, n77_ad7_sgn2]
  rw [n77_ad1_Psi3, tsum_congr hterm, tsum_mul_left,
    n77_ad7_nside hu _ _ (fun j l ↦ (n77_ad7_s_per j l).1) (fun j l ↦ (n77_ad7_s_per j l).2.1)
      (fun k ↦ (n77_ad7_s_bnd k).1) (fun k ↦ (n77_ad7_s_bnd k).2.1),
    n77_ad7_conv, n77_ad7_kside hu _ (fun j l ↦ (n77_ad7_psi_per j l).2.1)
      (fun k ↦ (n77_ad7_psi_bnd k).2.1)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, n77_ad7_psiB, n77_ad7_s1, n77_ad7_s2]
  norm_num
  rw [n77_ad7_S1 hu]
  have hg := n77_ad7_g1 (t / 24)
  push_cast at hg ⊢
  linear_combination -hg

/-- `Ψ₄(−e^{−t}) = e^{t/24}·Σ_k ψ_k e^{−(t/24)(k+1)²}`. -/
theorem n77_ad7_Psi4n_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_Psi4 (-(rexp (-t) : ℂ)) = cexp ((t / 24 : ℝ) : ℂ) *
      ∑' k : ℕ, n77_ad7_psiC k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hu : 0 < t / 24 := by positivity
  have hterm : ∀ n : ℕ, (-1) ^ (n + 1) * (-(rexp (-t) : ℂ)) ^ n77_ad1_pent (n + 1) *
      (1 - (-(rexp (-t) : ℂ)) ^ (n + 1)) =
      cexp ((t / 24 : ℝ) : ℂ) * ((fun n ↦ n77_ad7_s3 n * n77_ad7_s1 n) n *
        n77_ad4_g (t / 24) (6 * n + 5) -
        (fun n ↦ n77_ad7_s3 n * n77_ad7_s2 n) n * n77_ad4_g (t / 24) (6 * n + 7)) := by
    intro n
    rw [mul_assoc, show (-(rexp (-t) : ℂ)) = -1 * (rexp (-t) : ℂ) by ring, n77_ad7_term,
      n77_ad7_sgn1, n77_ad7_sgn2, n77_ad7_sgn3]
    ring
  rw [n77_ad1_Psi4, tsum_congr hterm, tsum_mul_left,
    n77_ad7_nside hu _ _
      (fun j l ↦ by simp only [(n77_ad7_s_per j l).1, (n77_ad7_s_per j l).2.2])
      (fun j l ↦ by simp only [(n77_ad7_s_per j l).2.1, (n77_ad7_s_per j l).2.2])
      (fun k ↦ by
        rw [norm_mul]
        exact (mul_le_mul (n77_ad7_s_bnd k).2.2 (n77_ad7_s_bnd k).1
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      (fun k ↦ by
        rw [norm_mul]
        exact (mul_le_mul (n77_ad7_s_bnd k).2.2 (n77_ad7_s_bnd k).2.1
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)),
    n77_ad7_conv, n77_ad7_kside hu _ (fun j l ↦ (n77_ad7_psi_per j l).2.2)
      (fun k ↦ (n77_ad7_psi_bnd k).2.2)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, n77_ad7_psiC, n77_ad7_s1, n77_ad7_s2,
    n77_ad7_s3]
  norm_num
  rw [n77_ad7_S1 hu]
  have hg := n77_ad7_g1 (t / 24)
  push_cast at hg ⊢
  linear_combination -hg

/-! ### Boundedness -/

/-- `e^{t/24}·Σ_k ψ_k e^{−(t/24)(k+1)²} = O(1)` for `ψ` of period `24` and mean `0`. -/
lemma n77_ad7_gauss_bdd {ψ : ℕ → ℂ} (hper : ∀ k, ψ (k + 24) = ψ k)
    (hmean : ∑ r ∈ range 24, ψ r = 0) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ‖cexp ((t / 24 : ℝ) : ℂ) *
        ∑' k : ℕ, ψ k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2)‖ ≤ C := by
  obtain ⟨C, hC⟩ := periodic_gauss_expansion (by norm_num) hper hmean 0
  refine ⟨3 * |C|, fun t ht ht2 ↦ ?_⟩
  have h := hC (t / 24) (by positivity) (by linarith)
  simp only [Finset.sum_range_zero, sub_zero, pow_zero, mul_one] at h
  have hE3 : rexp (t / 24) ≤ 3 := by
    calc rexp (t / 24) ≤ rexp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [norm_mul, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul hE3 (h.trans (le_abs_self C)) (norm_nonneg _) (by norm_num)

lemma n77_ad7_per24 (j : ℕ) : n77_ad7_psiA (j + 24) = n77_ad7_psiA j ∧
    n77_ad7_psiB (j + 24) = n77_ad7_psiB j ∧ n77_ad7_psiC (j + 24) = n77_ad7_psiC j := by
  simpa using n77_ad7_psi_per j 1

/-- `Ψ₃(e^{−t})`, `Ψ₃(−e^{−t})`, `Ψ₄(−e^{−t})` are bounded on `0 < t ≤ 1/2`. -/
theorem n77_ad7_Psi_bdd : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad1_Psi3 (rexp (-t) : ℂ)‖ ≤ C ∧ ‖n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖ ≤ C ∧
      ‖n77_ad1_Psi4 (-(rexp (-t) : ℂ))‖ ≤ C := by
  obtain ⟨A, hA⟩ := n77_ad7_gauss_bdd (fun k ↦ (n77_ad7_per24 k).1)
    (by simp [Finset.sum_range_succ, n77_ad7_psiA])
  obtain ⟨B, hB⟩ := n77_ad7_gauss_bdd (fun k ↦ (n77_ad7_per24 k).2.1)
    (by simp [Finset.sum_range_succ, n77_ad7_psiB])
  obtain ⟨D, hD⟩ := n77_ad7_gauss_bdd (fun k ↦ (n77_ad7_per24 k).2.2)
    (by simp [Finset.sum_range_succ, n77_ad7_psiC])
  refine ⟨max A (max B D), fun t ht ht2 ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [n77_ad7_Psi3_eq ht]; exact (hA t ht ht2).trans (le_max_left _ _)
  · rw [n77_ad7_Psi3n_eq ht]
    exact (hB t ht ht2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [n77_ad7_Psi4n_eq ht]
    exact (hD t ht ht2).trans ((le_max_right _ _).trans (le_max_right _ _))

end MockTheta.N77
