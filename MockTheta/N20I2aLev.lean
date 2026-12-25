module

public import MockTheta.N20I2aP
public import MockTheta.T2V76
public import MockTheta.PropN45
public import QSeries.Analytic.LaurentEvalInv
import Mathlib.Tactic

/-!
# (I1) of v59 over `ℂ`, by evaluating the formal identity

Theorem 43 of v60 is proved in `ℂ⸨X⸩` (`T2.theorem43`, at the base `X`):
`Θ₁·(−X; X²)∞ = φ·B₁`, `Θ₂·(−X; X²)∞ = φ·B₀`. All five series are sums of blocks
`σ_j·(Σ_{i∈s_j} X^{e_j(i)})/(X²; X²)_j` with `|σ_j| ≤ 1`, `e_j(i) ≥ j(j−1)/2` and `|s_j| ≤ 3^{j+1}`
(`n20a_lev_series`; for `(−X; X²)∞` by Euler's expansion, formally and analytically), or the
theta series `φ`; so they evaluate at `t`, `0 < |t| < 1`, in the sense of
`QSeries.Analytic.LEv`, and the identities hold for the values (`n20a_I1`).
-/

@[expose] public section

open Finset Filter WithZero QSeries.Analytic
open scoped QTheory LaurentSeries

namespace MockTheta.N20

open MockTheta.Theorem31 MockTheta.V73 MockTheta.PropN MockTheta.T2 MockTheta.N14
  MockTheta.N18 QSeries.Identities

attribute [local instance] QSeries.Identities.nonarchimedeanRing_of_valued
  QSeries.Identities.strongNonarchimedeanRing_of_valued

variable {t : ℂ}

/-! ## Evaluation of the blocks -/

lemma n20a_lev_pp (t : ℂ) (n : ℕ) : LEv ((pp : ℂ⸨X⸩) ^ n) t (t ^ n) (‖t‖ ^ n) :=
  LEv.X_pow t n

lemma n20a_lev_zero (t : ℂ) : LEv (0 : ℂ⸨X⸩) t 0 0 := by
  simpa using LEv.C (0 : ℂ) t

/-- Finite sums of series that evaluate with the same bound. -/
lemma n20a_lev_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ⸨X⸩} {V : ι → ℂ} {b : ℝ}
    (h : ∀ i ∈ s, LEv (F i) t (V i) b) :
    LEv (∑ i ∈ s, F i) t (∑ i ∈ s, V i) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using n20a_lev_zero t
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, card_insert_of_notMem ha]
    have h1 := (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    refine h1.mono (le_of_eq ?_)
    push_cast
    ring

/-- `1/(X²; X²)_n` evaluated at `t`. -/
lemma n20a_lev_inv_poch (ht : ‖t‖ < 1) (n : ℕ) :
    LEv (((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_n)⁻¹ t ((t ^ 2; t ^ 2)_n)⁻¹ ((1 - ‖t‖ ^ 2)⁻¹ ^ n) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one t
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', mul_inv, mul_inv, pow_succ (1 - ‖t‖ ^ 2)⁻¹ n,
      show (pp : ℂ⸨X⸩) ^ 2 * (pp ^ 2) ^ n = pp ^ (2 * (n + 1)) by ring,
      show t ^ 2 * (t ^ 2) ^ n = t ^ (2 * (n + 1)) by ring]
    have h2 : ‖t‖ ^ (2 * (n + 1)) ≤ ‖t‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) ht.le (by omega)
    have h3 : ‖t‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) ht two_ne_zero
    refine ih.mul ((LEv.inv_one_sub (n20a_lev_pp t (2 * (n + 1))) ?_ ?_).mono ?_)
    · change ((HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (2 * (n + 1))).coeff 0 = 0
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
        HahnSeries.coeff_single_of_ne (by push_cast; omega)]
    · exact pow_lt_one₀ (norm_nonneg _) ht (by omega)
    · exact inv_anti₀ (by linarith) (by linarith)

lemma n20a_card_bound (j : ℕ) : 2 * j + 3 ≤ 3 ^ (j + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

/-- A block `σ·(Σ_{i∈s} X^{e(i)})/(X²; X²)_j` evaluated at `t`. -/
lemma n20a_lev_block (ht : ‖t‖ < 1) {σ : ℂ} (hσ : ‖σ‖ ≤ 1) (j : ℕ) {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) (he : ∀ i ∈ s, j.choose 2 ≤ e i) (hs : s.card ≤ 3 ^ (j + 1)) :
    LEv (HahnSeries.C σ * (∑ i ∈ s, (pp : ℂ⸨X⸩) ^ e i) / ((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_j) t
      (σ * (∑ i ∈ s, t ^ e i) / (t ^ 2; t ^ 2)_j)
      (3 * (‖t‖ ^ j.choose 2 * (3 / (1 - ‖t‖ ^ 2)) ^ j)) := by
  have h1 : ∀ i ∈ s, LEv ((pp : ℂ⸨X⸩) ^ e i) t (t ^ e i) (‖t‖ ^ j.choose 2) := fun i hi ↦
    (n20a_lev_pp t (e i)).mono (pow_le_pow_of_le_one (norm_nonneg _) ht.le (he i hi))
  have h := ((LEv.C σ t).mul (n20a_lev_sum s h1)).mul (n20a_lev_inv_poch ht j)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine h.mono ?_
  have hr : 0 < 1 - ‖t‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg t) ht two_ne_zero
    linarith
  have hc : (s.card : ℝ) ≤ 3 * 3 ^ j := by
    rw [pow_succ'] at hs
    exact_mod_cast hs
  have hi : 0 ≤ (1 - ‖t‖ ^ 2)⁻¹ ^ j := pow_nonneg (inv_nonneg.mpr hr.le) j
  calc ‖σ‖ * (s.card * ‖t‖ ^ j.choose 2) * (1 - ‖t‖ ^ 2)⁻¹ ^ j
      ≤ 1 * (3 * 3 ^ j * ‖t‖ ^ j.choose 2) * (1 - ‖t‖ ^ 2)⁻¹ ^ j := by gcongr
    _ = 3 * (‖t‖ ^ j.choose 2 * (3 / (1 - ‖t‖ ^ 2)) ^ j) := by
      rw [div_eq_mul_inv, mul_pow]; ring

lemma n20a_v_C (c : ℂ) : Valued.v (HahnSeries.C c : ℂ⸨X⸩) ≤ 1 := by
  rw [← exp_zero, show (0 : ℤ) = -((0 : ℤ)) by simp,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]

/-- A series of blocks: `Σ_j σ_j·(Σ_{i∈s_j} X^{e_j(i)})/(X²; X²)_j` with `|σ_j| ≤ 1`,
`e_j(i) ≥ j(j−1)/2`, `|s_j| ≤ 3^{j+1}` evaluates at `t` to the same series in `t`. -/
lemma n20a_lev_series (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ι : Type*} (σ : ℕ → ℂ)
    (hσ : ∀ j, ‖σ j‖ ≤ 1) (s : ℕ → Finset ι) (e : ℕ → ι → ℕ)
    (he : ∀ j, ∀ i ∈ s j, j.choose 2 ≤ e j i) (hs : ∀ j, (s j).card ≤ 3 ^ (j + 1)) :
    ∃ B, LEv (∑' j : ℕ, HahnSeries.C (σ j) * (∑ i ∈ s j, (pp : ℂ⸨X⸩) ^ e j i) /
        ((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_j) t
      (∑' j : ℕ, σ j * (∑ i ∈ s j, t ^ e j i) / (t ^ 2; t ^ 2)_j) B := by
  have hB := isBase_pp (K := ℂ)
  have hsum : Summable fun j : ℕ ↦ HahnSeries.C (σ j) * (∑ i ∈ s j, (pp : ℂ⸨X⸩) ^ e j i) /
      ((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_j := by
    refine hB.summable 1 fun j ↦ ?_
    rw [map_div₀, map_mul, (t2v_hB2 hB).v_poch, div_one]
    have h2 : Valued.v (∑ i ∈ s j, (pp : ℂ⸨X⸩) ^ e j i) ≤ exp (-(j.choose 2 : ℤ)) :=
      Valuation.map_sum_le _ fun i hi ↦ by
        rw [Theorem31.v_pp_pow, exp_le_exp]
        have := he j i hi
        omega
    calc Valued.v (HahnSeries.C (σ j) : ℂ⸨X⸩) * Valued.v (∑ i ∈ s j, (pp : ℂ⸨X⸩) ^ e j i)
        ≤ 1 * exp (-(j.choose 2 : ℤ)) := mul_le_mul' (n20a_v_C _) h2
      _ ≤ exp (-(1 * ((j : ℤ) - 1))) := by
        rw [one_mul, exp_le_exp]
        rcases j with _ | k
        · simp
        · have := PropN.choose_two_succ k
          push_cast
          omega
  have hBs : Summable fun j : ℕ ↦ 3 * (‖t‖ ^ j.choose 2 * (3 / (1 - ‖t‖ ^ 2)) ^ j) :=
    (summable_pow_choose_two_mul_pow (norm_pos_iff.mpr ht0) ht _).mul_left 3
  obtain ⟨h1, -, -⟩ := LEv.hasSum hsum.hasSum
    (fun j ↦ n20a_lev_block ht (hσ j) j (s j) (e j) (he j) (hs j)) hBs
  exact ⟨_, h1⟩

/-! ## The theta polynomials -/

lemma n20a_neg_one_zpow (n : ℤ) : (-1 : ℂ) ^ n = (-1) ^ n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
    norm_num

/-- `X^a·θ_j(X) = Σ_{|n|≤j} X^{a−n²}` for `a ≥ j²`. -/
lemma n20a_theta_mul_formal {a j : ℕ} (h : j ^ 2 ≤ a) :
    (pp : ℂ⸨X⸩) ^ a * t2v_θn pp j = ∑ n ∈ Icc (-(j : ℤ)) j, pp ^ (a - n.natAbs ^ 2) := by
  rw [t2v_θn, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n.natAbs ≤ j := by rw [mem_Icc] at hn; omega
  have h2 : n.natAbs ^ 2 ≤ a := (Nat.pow_le_pow_left hn' 2).trans h
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero]
  congr 1
  push_cast [Nat.cast_sub h2]
  rw [sq_abs]
  ring

/-- `t^a·θ_j = Σ_{|n|≤j} t^{a−n²}` for `a ≥ j²`, `θ_j = n14_theta (−t) j`. -/
lemma n20a_theta_mul (ht0 : t ≠ 0) {a j : ℕ} (h : j ^ 2 ≤ a) :
    t ^ a * n14_theta (-t) j = ∑ n ∈ Icc (-(j : ℤ)) j, t ^ (a - n.natAbs ^ 2) := by
  rw [n14_theta, mul_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' : n.natAbs ≤ j := by rw [mem_Icc] at hn; omega
  have h2 : n.natAbs ^ 2 ≤ a := (Nat.pow_le_pow_left hn' 2).trans h
  have hta : t ^ a = t ^ (a - n.natAbs ^ 2) * t ^ n.natAbs ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have e1 : ((-1 : ℂ) ^ n.natAbs) * ((-1) ^ n.natAbs)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  have e2 : t ^ n.natAbs ^ 2 * (t ^ n.natAbs ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ht0)
  rw [n20a_neg_one_zpow n, neg_pow t (n.natAbs ^ 2), n20a_neg_one_pow_sq, hta, mul_inv]
  linear_combination (t ^ (a - n.natAbs ^ 2) * (t ^ n.natAbs ^ 2 * (t ^ n.natAbs ^ 2)⁻¹)) * e1 +
    t ^ (a - n.natAbs ^ 2) * e2

lemma n20a_exp_bound {j m a : ℕ} (hm : m ≤ j) (ha : 2 * j ^ 2 ≤ a) : j.choose 2 ≤ a - m ^ 2 := by
  have h1 := Nat.pow_le_pow_left hm 2
  have h2 := PropN.choose_two_add_choose_two_succ j
  omega

lemma n20a_C_neg_one_pow (j : ℕ) : (-1 : ℂ⸨X⸩) ^ j = HahnSeries.C ((-1 : ℂ) ^ j) := by
  rw [map_pow, map_neg, map_one]

/-! ## The five series -/

/-- `Θ₁` evaluates at `t` to `N₀[θ_j]`. -/
lemma n20a_lev_Theta1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (t2v_Θ1 (pp : ℂ⸨X⸩)) t (n20_N0 t) B := by
  obtain ⟨B, h⟩ := n20a_lev_series ht0 ht (fun j ↦ (-1) ^ j) (fun j ↦ by simp)
    (fun j ↦ Icc (-(j : ℤ)) j) (fun j n ↦ 2 * j ^ 2 + j - n.natAbs ^ 2)
    (fun j n hn ↦ n20a_exp_bound (by rw [mem_Icc] at hn; omega) (by omega))
    (fun j ↦ by
      have := n20a_card_bound j
      simp only [Int.card_Icc]
      omega)
  refine ⟨B, ?_⟩
  convert h using 1
  · refine tsum_congr fun j ↦ ?_
    rw [n20a_C_neg_one_pow, mul_assoc, n20a_theta_mul_formal (by nlinarith)]
  · refine tsum_congr fun j ↦ ?_
    have hs : (-1 : ℂ) ^ (2 * j ^ 2 + j) = (-1) ^ j := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [neg_pow, hs, mul_assoc, n20a_theta_mul ht0 (by nlinarith)]

/-- `Θ₂` evaluates at `t` to `t·N₁[θ_{j+1}]`. -/
lemma n20a_lev_Theta2 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (t2v_Θ2 (pp : ℂ⸨X⸩)) t (t * n20_N1 t) B := by
  obtain ⟨B, h⟩ := n20a_lev_series ht0 ht (fun j ↦ (-1) ^ j) (fun j ↦ by simp)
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
  refine ⟨B, ?_⟩
  convert h using 1
  · refine tsum_congr fun j ↦ ?_
    rw [n20a_C_neg_one_pow, mul_assoc, n20a_theta_mul_formal (by nlinarith)]
  · rw [n20_N1, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hs : (-1 : ℂ) ^ (2 * j ^ 2 + 3 * j) = (-1) ^ j := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_mul]
      norm_num
    rw [← n20a_theta_mul ht0 (a := 2 * j ^ 2 + 3 * j + 1) (j := j + 1) (by nlinarith), neg_pow,
      hs, pow_succ]
    ring

lemma n20a_norm_eps (m : ℕ) : ‖n20_eps m‖ ≤ 1 ∧ ‖n20_epsp m‖ ≤ 1 := by
  unfold n20_eps n20_epsp
  constructor <;> split_ifs <;> simp

lemma n20a_eps_formal (m : ℕ) : t2v_ε (K := ℂ) (m : ℤ) = HahnSeries.C (n20_eps m) ∧
    t2v_ε' (K := ℂ) (m : ℤ) = HahnSeries.C (n20_epsp m) := by
  unfold t2v_ε t2v_ε' n20_eps n20_epsp
  constructor
  · by_cases h : m % 4 < 2
    · have h' : (m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 1 := by omega
      simp only [h, h', ↓reduceIte, map_one]
    · have h' : ¬((m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 1) := by omega
      simp only [h, h', ↓reduceIte, map_neg, map_one]
  · by_cases h : m % 4 = 0 ∨ m % 4 = 3
    · have h' : (m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 3 := by omega
      simp only [h, h', ↓reduceIte, map_one]
    · have h' : ¬((m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 3) := by omega
      simp only [h, h', ↓reduceIte, map_neg, map_one]

/-- `B₁` evaluates at `t`. -/
lemma n20a_lev_B1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (t2v_B1 (pp : ℂ⸨X⸩)) t (n20_B1 t) B := by
  obtain ⟨B, h⟩ := n20a_lev_series ht0 ht n20_epsp (fun j ↦ (n20a_norm_eps j).2)
    (fun _ ↦ range 1) (fun j _ ↦ (j + 1).choose 2)
    (fun j _ _ ↦ Nat.choose_le_choose 2 (by omega)) (fun j ↦ by simp [Nat.one_le_pow])
  refine ⟨B, ?_⟩
  convert h using 1
  · refine tsum_congr fun j ↦ ?_
    rw [(n20a_eps_formal j).2, sum_range_one]
  · refine tsum_congr fun j ↦ ?_
    rw [sum_range_one]

/-- `B₀` evaluates at `t`. -/
lemma n20a_lev_B0 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv (t2v_B0 (pp : ℂ⸨X⸩)) t (n20_B0 t) B := by
  obtain ⟨B, h⟩ := n20a_lev_series ht0 ht n20_eps (fun j ↦ (n20a_norm_eps j).1)
    (fun _ ↦ range 1) (fun j _ ↦ j.choose 2)
    (fun j _ _ ↦ le_rfl) (fun j ↦ by simp [Nat.one_le_pow])
  refine ⟨B, ?_⟩
  convert h using 1
  · refine tsum_congr fun j ↦ ?_
    rw [(n20a_eps_formal j).1, sum_range_one]
  · refine tsum_congr fun j ↦ ?_
    rw [sum_range_one]

lemma n20a_sq_eq (k : ℕ) : k ^ 2 = k + 2 * k.choose 2 := by
  have h1 := PropN.choose_two_add_choose_two_succ k
  have h2 := PropN.choose_two_succ k
  omega

/-- `(−X; X²)∞` evaluates at `t` to `(−t; t²)∞` (Euler's expansion on both sides). -/
lemma n20a_lev_Pi (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ∃ B, LEv ((-(pp : ℂ⸨X⸩); pp ^ 2)_∞) t (qPochhammerInf (-t) (t ^ 2)) B := by
  have hB := isBase_pp (K := ℂ)
  obtain ⟨B, h⟩ := n20a_lev_series ht0 ht (fun _ ↦ 1) (fun j ↦ by simp)
    (fun _ ↦ range 1) (fun j _ ↦ j ^ 2)
    (fun j _ _ ↦ by have := n20a_sq_eq j; omega) (fun j ↦ by simp [Nat.one_le_pow])
  refine ⟨B, ?_⟩
  convert h using 1
  · rw [← (hasSum_qPochhammerInf (-(pp : ℂ⸨X⸩)) (t2v_hB2 hB).isTopNil).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    rw [qPochhammerInfInner, t2v_bInv ((t2v_hB2 hB).poch_ne_zero j), neg_neg, sum_range_one,
      map_one, one_mul, n20a_sq_eq j, pow_add, pow_mul, div_eq_mul_inv, mul_comm]
  · have hq : ‖t ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero
    rw [← (hasSum_qPochhammerInf_euler' hq (-t)).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have e : ((-1 : ℂ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [eulerCoeff, sum_range_one, one_mul, n20a_sq_eq j, pow_add, pow_mul, neg_pow t j,
      div_mul_eq_mul_div]
    congr 1
    linear_combination (t ^ j * (t ^ 2) ^ j.choose 2) * e

/-- `φ = Σ_n X^{n²}` evaluates at `t` to `φ(t)`. -/
lemma n20a_lev_phi (ht : ‖t‖ < 1) : ∃ B, LEv (t2v_φ (pp : ℂ⸨X⸩)) t (n14_phi t) B := by
  have hB := isBase_pp (K := ℂ)
  have hf : HasSum (fun n : ℤ ↦ (pp : ℂ⸨X⸩) ^ (n.natAbs ^ 2)) (t2v_φ pp) :=
    (t2v_hasSum_φ hB).summable.hasSum
  have hl : ∀ n : ℤ, LEv ((pp : ℂ⸨X⸩) ^ (n.natAbs ^ 2)) t (t ^ n.natAbs ^ 2)
      (‖t‖ ^ n.natAbs) := fun n ↦
    (n20a_lev_pp t _).mono (pow_le_pow_of_le_one (norm_nonneg _) ht.le
      (Nat.le_self_pow two_ne_zero _))
  have hs : Summable fun n : ℤ ↦ ‖t‖ ^ n.natAbs :=
    Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one (norm_nonneg _) ht)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg _) ht)
  obtain ⟨h1, -, -⟩ := LEv.hasSum hf hl hs
  exact ⟨_, h1⟩

/-- **(I1) over `ℂ`** (Theorem 43 of v60), from the formal identity `T2.theorem43`:
`N₀[θ_j]·Π = φ·B₁` and `t·N₁[θ_{j+1}]·Π = φ·B₀`, `Π = (−t; t²)∞`. -/
theorem n20a_I1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_N0 t * qPochhammerInf (-t) (t ^ 2) = n14_phi t * n20_B1 t ∧
      t * n20_N1 t * qPochhammerInf (-t) (t ^ 2) = n14_phi t * n20_B0 t := by
  have hB := isBase_pp (K := ℂ)
  obtain ⟨f1, f2⟩ := theorem43 hB (two_ne_zero (α := ℂ))
  have hP : ((pp : ℂ⸨X⸩) ^ 2; pp ^ 2)_∞ ≠ 0 :=
    (isUnit_qPochhammerInf (t2v_hB2 hB).isTopNil (t2v_hB2 hB).isTopNil).ne_zero
  have hM : (-(pp : ℂ⸨X⸩); pp ^ 2)_∞ ≠ 0 := fun h ↦ hP (by rw [← t2v_ϑ_mul hB, h, mul_zero])
  rw [eq_div_iff hM] at f1 f2
  obtain ⟨_, l1⟩ := n20a_lev_Theta1 ht0 ht
  obtain ⟨_, l2⟩ := n20a_lev_Theta2 ht0 ht
  obtain ⟨_, lP⟩ := n20a_lev_Pi ht0 ht
  obtain ⟨_, lφ⟩ := n20a_lev_phi ht
  obtain ⟨_, b1⟩ := n20a_lev_B1 ht0 ht
  obtain ⟨_, b0⟩ := n20a_lev_B0 ht0 ht
  exact ⟨(l1.mul lP).unique (f1 ▸ lφ.mul b1), (l2.mul lP).unique (f2 ▸ lφ.mul b0)⟩

end MockTheta.N20
