module

public import MockTheta.N75C1Kr
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# v216 Corollary 78: the constants at the order 3

`d_j = Σ_{k<3} a_k·𝔠(ω², ω^k)·c^{(3)}_j(ω², ω^k)` (v216 §5, before Theorem 228), with the recipe
`(R₃)` (`n75_c1_rec`) and the constant `𝔠` (`n75_c1_frc`) of v216 §4 at `ξ = ω²`,
`w₀ = ω^kφ^{−1/3}`, `ũ₀ = iL/3`, and `a₀ = a₁ = (2 + ω)/3`, `a₂ = (1 + 2ω²)/3` (Lemma P261 (a)).

Proof. With `A = φ^{1/3}`, `Y_j = 1 − ω^j/A` and `ℓ_j = log Y_j`: `ℓ₀ + ℓ₁ + ℓ₂ = −6 log A`
(`Y₀Y₁Y₂ = A^{−6}`, `Y₂ = conj Y₁`), so the three products of principal powers in `𝔠` are a
common factor `P = (1 + φ/2)^{−1/2}e^{−L/6}e^{−ℓ₀/2 + (ℓ₁−ℓ₂)/6}` times `t_k ∈ ℚ(A, ω)`; the recipe
at `w₀ = ω^k/A` is evaluated exactly in the model `n75_c1_KE` (`N75C1Kr`), so
`d_j/d₀ = Σt_kc_j(k)/Σt_k` is an identity in `ℚ(A, ω)`. For `d₀²`, `e^{(ℓ₁−ℓ₂)/3}` is the cube root
`γ ∈ ℚ(A, ω)` of `Y₁/Y₂` (`γ³ = Y₁/Y₂` exactly, and `Re(γ·conj e^{(ℓ₁−ℓ₂)/3}) > 0` picks the root).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N75

/-! ### The data of Corollary 78 -/

/-- `ω = e^{2πi/3}`. -/
def n75_c1_om : ℂ := cexp (2 * π * I / 3)

/-- `a₀ = a₁ = (2 + ω)/3`, `a₂ = (1 + 2ω²)/3`. -/
def n75_c1_a78 (k : ℕ) : ℂ := if k = 2 then (1 + 2 * n75_c1_om ^ 2) / 3 else (2 + n75_c1_om) / 3

/-- `w₀ = ω^k·φ^{−1/3}`. -/
def n75_c1_w78 (k : ℕ) : ℂ :=
  n75_c1_om ^ k * ((Real.goldenRatio ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)

/-- `ũ₀ = iL/3`, `L = log φ`. -/
def n75_c1_u78 : ℂ := I * (Real.log Real.goldenRatio : ℂ) / 3

/-- `d_j = Σ_k a_k·𝔠(ω², ω^k)·c^{(3)}_j(ω², ω^k)`. -/
def n75_c1_d78 (j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range 3, n75_c1_a78 k * n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 k) n75_c1_u78 *
    n75_c1_rec 3 (n75_c1_om ^ 2) (n75_c1_w78 k) j

/-! ### `ω` and `A = φ^{1/3}` -/

lemma n75_c1_sqrt3sq78 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma n75_c1_om_eq : n75_c1_om = -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  rw [n75_c1_om, show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hc : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hc, hs]; push_cast; ring

lemma n75_c1_hW : n75_c1_om ^ 2 + n75_c1_om + 1 = 0 := by
  rw [n75_c1_om_eq]; push_cast
  linear_combination (-1 / 4 : ℂ) * n75_c1_sqrt3sq78 + (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * I_sq

lemma n75_c1_hW3 : n75_c1_om ^ 3 = 1 := by linear_combination (n75_c1_om - 1) * n75_c1_hW

lemma n75_c1_om_sq : n75_c1_om ^ 2 = -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  linear_combination n75_c1_hW - n75_c1_om_eq

lemma n75_c1_norm_om : ‖n75_c1_om‖ = 1 := by
  rw [n75_c1_om, show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `A = φ^{1/3}` (real). -/
def n75_c1_Ar : ℝ := Real.goldenRatio ^ ((1 : ℝ) / 3)

lemma n75_c1_Ar_pos : 0 < n75_c1_Ar := Real.rpow_pos_of_pos Real.goldenRatio_pos _

lemma n75_c1_Ar_cube : n75_c1_Ar ^ 3 = Real.goldenRatio := by
  rw [n75_c1_Ar, ← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le]; norm_num

lemma n75_c1_gold_bounds : 1.618 < Real.goldenRatio ∧ Real.goldenRatio < 1.6181 := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Real.goldenRatio]; constructor <;> linarith

lemma n75_c1_Ar_bounds : 1.17 < n75_c1_Ar ∧ n75_c1_Ar < 1.18 := by
  have h := n75_c1_Ar_cube
  have hg := n75_c1_gold_bounds
  have hp := n75_c1_Ar_pos
  constructor
  · by_contra hc
    push Not at hc
    have : n75_c1_Ar ^ 3 ≤ 1.17 ^ 3 := pow_le_pow_left₀ hp.le hc 3
    norm_num at this; linarith
  · by_contra hc
    push Not at hc
    have : (1.18 : ℝ) ^ 3 ≤ n75_c1_Ar ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
    norm_num at this; linarith

lemma n75_c1_w78_coe : ((Real.goldenRatio ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = (n75_c1_Ar : ℂ)⁻¹ := by
  rw [Real.rpow_neg Real.goldenRatio_pos.le]; push_cast; rfl

/-- `A` as a complex number. -/
abbrev n75_c1_A : ℂ := (n75_c1_Ar : ℂ)

lemma n75_c1_A_cube : n75_c1_A ^ 3 = (Real.goldenRatio : ℂ) := by
  rw [n75_c1_A, ← ofReal_pow, n75_c1_Ar_cube]

lemma n75_c1_hA6 : n75_c1_A ^ 6 = n75_c1_A ^ 3 + 1 := by
  rw [show n75_c1_A ^ 6 = (n75_c1_A ^ 3) ^ 2 by ring, n75_c1_A_cube, ← ofReal_pow,
    Real.goldenRatio_sq]; push_cast; ring

lemma n75_c1_A_ne : n75_c1_A ≠ 0 := ofReal_ne_zero.2 n75_c1_Ar_pos.ne'

lemma n75_c1_s5 : 2 * n75_c1_A ^ 3 - 1 = ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [n75_c1_A_cube, Real.goldenRatio]; push_cast; ring

lemma n75_c1_is3 : 2 * n75_c1_om + 1 = ((Real.sqrt 3 : ℝ) : ℂ) * I := by
  rw [n75_c1_om_eq]; push_cast; ring

/-! ### The evaluation map -/

/-- The evaluation of the model at `a = A`, `ω = e^{2πi/3}`. -/
abbrev n75_c1_ev : n75_c1_KE → ℂ := n75_c1_evK n75_c1_A n75_c1_om

lemma n75_c1_hf : n75_c1_IsHom n75_c1_ev := n75_c1_isHom_evK n75_c1_hA6 n75_c1_hW

lemma n75_c1_ev_aK : n75_c1_ev n75_c1_aK = n75_c1_A := by
  simp [n75_c1_evK, n75_c1_aK, n75_c1_evQA, show (0 : n75_c1_QA) = ⟨0, 0, 0, 0, 0, 0⟩ from rfl]

lemma n75_c1_ev_wK : n75_c1_ev n75_c1_wK = n75_c1_om := by
  simp [n75_c1_evK, n75_c1_wK, n75_c1_evQA, show (0 : n75_c1_QA) = ⟨0, 0, 0, 0, 0, 0⟩ from rfl,
    show (1 : n75_c1_QA) = ⟨1, 0, 0, 0, 0, 0⟩ from rfl]

lemma n75_c1_ev_gpow (x : n75_c1_KE) (n : ℕ) :
    n75_c1_ev (n75_c1_gpow x n) = n75_c1_ev x ^ n := by
  rw [n75_c1_map_gpow n75_c1_hf, n75_c1_gpow_eq]

lemma n75_c1_ev_ainv : n75_c1_ev n75_c1_ainvK = n75_c1_A⁻¹ := by
  have h := congrArg n75_c1_ev n75_c1_K0
  rw [n75_c1_hf.mul, n75_c1_hf.one, n75_c1_ev_aK] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The simp set for evaluating explicit elements. -/
lemma n75_c1_ev_one : n75_c1_ev 1 = 1 := n75_c1_hf.one

lemma n75_c1_ev_YK (j : ℕ) : n75_c1_ev (n75_c1_YK j) = 1 - n75_c1_om ^ j * n75_c1_A⁻¹ := by
  simp only [n75_c1_YK, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_hf.one,
    n75_c1_ev_gpow, n75_c1_ev_wK, n75_c1_ev_ainv]
  push_cast; ring

lemma n75_c1_ev_yK (j : ℕ) : n75_c1_ev (n75_c1_yK j) = n75_c1_om ^ j * n75_c1_A ^ 3 *
    (n75_c1_A ^ 2 + n75_c1_A * n75_c1_om ^ j + (n75_c1_om ^ j) ^ 2) := by
  simp only [n75_c1_yK, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_ev_gpow, n75_c1_ev_wK,
    n75_c1_ev_aK]
  ring

lemma n75_c1_ev_AcK (k : ℕ) : n75_c1_ev (n75_c1_AcK k) = n75_c1_a78 k := by
  unfold n75_c1_AcK n75_c1_a78
  split_ifs <;>
  · simp only [n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_hf.one, n75_c1_ev_gpow,
      n75_c1_ev_wK]
    push_cast; ring

/-- `Y_j = 1 − ω^j/A`. -/
abbrev n75_c1_Y (j : ℕ) : ℂ := 1 - n75_c1_om ^ j * n75_c1_A⁻¹

lemma n75_c1_ev_tK0 : n75_c1_ev (n75_c1_tK 0) = n75_c1_a78 0 := by
  simp [n75_c1_tK, n75_c1_ev_AcK]

lemma n75_c1_ev_tK1 : n75_c1_ev (n75_c1_tK 1) =
    n75_c1_a78 1 * n75_c1_A ^ 4 * n75_c1_Y 0 * n75_c1_Y 2 := by
  simp [n75_c1_tK, n75_c1_hf.mul, n75_c1_ev_AcK, n75_c1_ev_gpow, n75_c1_ev_aK, n75_c1_ev_YK]

lemma n75_c1_ev_tK2 : n75_c1_ev (n75_c1_tK 2) = n75_c1_a78 2 * n75_c1_A ^ 2 * n75_c1_Y 0 := by
  simp [n75_c1_tK, n75_c1_hf.mul, n75_c1_ev_AcK, n75_c1_ev_gpow, n75_c1_ev_aK, n75_c1_ev_YK]

lemma n75_c1_ev_ipK : n75_c1_ev n75_c1_ipK = -6 / 5 + 2 / 5 * n75_c1_A ^ 3 := by
  simp only [n75_c1_ipK, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_gpow,
    n75_c1_ev_aK]
  push_cast; ring

lemma n75_c1_ev_mPhiK : n75_c1_ev n75_c1_mPhiK = 1 + n75_c1_A ^ 3 / 2 := by
  simp only [n75_c1_mPhiK, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_hf.one,
    n75_c1_ev_gpow, n75_c1_ev_aK]
  push_cast; ring

lemma n75_c1_ev_s5K : n75_c1_ev n75_c1_s5K = ((Real.sqrt 5 : ℝ) : ℂ) := by
  simp only [n75_c1_s5K, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_gpow,
    n75_c1_ev_aK]
  rw [← n75_c1_s5]; push_cast; ring

lemma n75_c1_ev_is3K : n75_c1_ev n75_c1_is3K = ((Real.sqrt 3 : ℝ) : ℂ) * I := by
  simp only [n75_c1_is3K, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_hf.one,
    n75_c1_ev_wK]
  rw [← n75_c1_is3]; push_cast; ring

lemma n75_c1_sqrt15 :
    ((Real.sqrt 15 : ℝ) : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) := by
  rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num

lemma n75_c1_ev_cl0K : n75_c1_ev n75_c1_cl0K = 3 / 2 - ((Real.sqrt 5 : ℝ) : ℂ) / 10 +
    I * (((Real.sqrt 3 : ℝ) : ℂ) / 2 + ((Real.sqrt 15 : ℝ) : ℂ) / 10) := by
  simp only [n75_c1_cl0K, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_s5K,
    n75_c1_ev_is3K, n75_c1_sqrt15]
  push_cast; ring

lemma n75_c1_ev_cl1K : n75_c1_ev n75_c1_cl1K =
    -11 * ((Real.sqrt 5 : ℝ) : ℂ) / 40 - I * ((Real.sqrt 3 : ℝ) : ℂ) / 20 := by
  simp only [n75_c1_cl1K, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_s5K,
    n75_c1_ev_is3K]
  push_cast; ring

lemma n75_c1_ev_cl2K : n75_c1_ev n75_c1_cl2K =
    4089 / 3200 + 17 * I * ((Real.sqrt 15 : ℝ) : ℂ) / 160 := by
  simp only [n75_c1_cl2K, n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_s5K,
    n75_c1_ev_is3K, n75_c1_sqrt15]
  push_cast; ring

/-! ### The recipe at `w₀ = ω^k/A` -/

lemma n75_c1_om_pow_mod (n : ℕ) : n75_c1_om ^ n = n75_c1_om ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, n75_c1_hW3, one_pow, mul_one]

lemma n75_c1_w78_mul (k r : ℕ) :
    n75_c1_w78 k * (n75_c1_om ^ 2) ^ r = n75_c1_om ^ ((k + 2 * r) % 3) * n75_c1_A⁻¹ := by
  rw [n75_c1_w78, n75_c1_w78_coe, ← n75_c1_om_pow_mod, pow_add, ← pow_mul]; ring

lemma n75_c1_A_ne_om (j : ℕ) : n75_c1_A - n75_c1_om ^ j ≠ 0 := by
  intro h
  have h1 : ‖n75_c1_A‖ = ‖n75_c1_om ^ j‖ := by rw [sub_eq_zero.1 h]
  rw [norm_pow, n75_c1_norm_om, one_pow, n75_c1_A, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos n75_c1_Ar_pos] at h1
  linarith [n75_c1_Ar_bounds.1]

lemma n75_c1_y_id (j : ℕ) : n75_c1_om ^ j * n75_c1_A⁻¹ / (1 - n75_c1_om ^ j * n75_c1_A⁻¹) =
    n75_c1_ev (n75_c1_yK j) := by
  rw [n75_c1_ev_yK]
  have hA := n75_c1_A_ne
  have hd := n75_c1_A_ne_om j
  have h3 : (n75_c1_om ^ j) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, n75_c1_hW3, one_pow]
  have e : 1 - n75_c1_om ^ j * n75_c1_A⁻¹ = (n75_c1_A - n75_c1_om ^ j) / n75_c1_A := by
    field_simp
  rw [e, div_div_eq_mul_div, div_eq_iff hd]
  field_simp
  linear_combination (-(n75_c1_om ^ j)) * n75_c1_hA6 + (n75_c1_om ^ j * n75_c1_A ^ 3) * h3

lemma n75_c1_li78 (k r i : ℕ) (hi : i ≤ 4) :
    V190.Lneg i (n75_c1_w78 k * (n75_c1_om ^ 2) ^ r) =
      n75_c1_ev (n75_c1_liT ((k + 2 * r) % 3) i) := by
  rw [n75_c1_liT_eq _ (Nat.mod_lt _ (by norm_num)) i hi, n75_c1_map_pN n75_c1_hf,
    ← n75_c1_y_id, n75_c1_w78_mul, n75_c1_pN_eq_Lneg]

lemma n75_c1_pN_zero (y : ℂ) : n75_c1_pN 0 y = y := by
  simp [n75_c1_pN, n75_c1_lsum, n75_c1_dd, n75_c1_gpow]

lemma n75_c1_Lneg0 (k r : ℕ) : V190.Lneg 0 (n75_c1_w78 k * (n75_c1_om ^ 2) ^ r) =
    n75_c1_ev (n75_c1_yK ((k + 2 * r) % 3)) := by
  rw [n75_c1_li78 k r 0 (by norm_num), n75_c1_liT_eq _ (Nat.mod_lt _ (by norm_num)) 0 (by norm_num),
    n75_c1_map_pN n75_c1_hf, n75_c1_pN_zero]

lemma n75_c1_Phi78 (k : ℕ) (hk : k < 3) :
    n75_c1_PhiPP 3 (n75_c1_om ^ 2) (n75_c1_w78 k) = -(1 + n75_c1_A ^ 3 / 2) := by
  have h5 := congrArg n75_c1_ev n75_c1_K5
  simp only [n75_c1_hf.add, n75_c1_hf.mul, n75_c1_hf.rat, n75_c1_ev_gpow, n75_c1_ev_aK] at h5
  rw [n75_c1_PhiPP]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, n75_c1_Lneg0]
  interval_cases k <;> norm_num <;> linear_combination (-1 / 6 : ℂ) * h5

lemma n75_c1_ip78 (k : ℕ) (hk : k < 3) :
    (n75_c1_PhiPP 3 (n75_c1_om ^ 2) (n75_c1_w78 k))⁻¹ = n75_c1_ev n75_c1_ipK := by
  rw [n75_c1_Phi78 k hk, n75_c1_ev_ipK]
  refine inv_eq_of_mul_eq_one_left ?_
  linear_combination (-1 / 5 : ℂ) * n75_c1_hA6

lemma n75_c1_rec78 (k : ℕ) (hk : k < 3) (j : ℕ) (hj : j ≤ 2) :
    n75_c1_rec 3 (n75_c1_om ^ 2) (n75_c1_w78 k) j = n75_c1_ev (n75_c1_recK k j) := by
  rw [n75_c1_rec, n75_c1_recK, n75_c1_map_recG n75_c1_hf, ← n75_c1_ip78 k hk]
  refine n75_c1_recG_congr 3 _ j (fun r _ i hi ↦ n75_c1_li78 k r i (by omega)) ?_
  intro κ h1 h2
  obtain rfl : κ = 1 := by omega
  rw [Nat.mul_one, bernoulli_two]; norm_num

lemma n75_c1_recG_zero (Np : ℕ) (li : ℕ → ℕ → ℂ) (b : ℕ → ℚ) (ip : ℂ) :
    n75_c1_recG Np li b ip 0 = 1 := by
  simp [n75_c1_recG, n75_c1_Es, n75_c1_gauss, n75_c1_lsum, n75_c1_gpow]

/-! ### The principal powers in `𝔠` -/

lemma n75_c1_Ar_gt_one : 1 < n75_c1_Ar := by linarith [n75_c1_Ar_bounds.1]

lemma n75_c1_Arinv_pos : 0 < n75_c1_Ar⁻¹ := inv_pos.2 n75_c1_Ar_pos

lemma n75_c1_Arinv_lt : n75_c1_Ar⁻¹ < 1 := inv_lt_one_of_one_lt₀ n75_c1_Ar_gt_one

lemma n75_c1_Y0_eq : n75_c1_Y 0 = ((1 - n75_c1_Ar⁻¹ : ℝ) : ℂ) := by
  simp [n75_c1_Y]

lemma n75_c1_Y1_eq : n75_c1_Y 1 =
    ((1 + n75_c1_Ar⁻¹ / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 * n75_c1_Ar⁻¹ : ℝ) : ℂ) * I := by
  rw [n75_c1_Y, pow_one, n75_c1_om_eq]; push_cast; ring

lemma n75_c1_Y2_eq : n75_c1_Y 2 =
    ((1 + n75_c1_Ar⁻¹ / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 * n75_c1_Ar⁻¹ : ℝ) : ℂ) * I := by
  rw [n75_c1_Y, n75_c1_om_sq]; push_cast; ring

lemma n75_c1_Y2_conj : n75_c1_Y 2 = (starRingEnd ℂ) (n75_c1_Y 1) := by
  rw [n75_c1_Y1_eq, n75_c1_Y2_eq, map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring

lemma n75_c1_Y1_re : (n75_c1_Y 1).re = 1 + n75_c1_Ar⁻¹ / 2 := by
  rw [n75_c1_Y1_eq]; simp

lemma n75_c1_Y1_im : (n75_c1_Y 1).im = -(Real.sqrt 3 / 2 * n75_c1_Ar⁻¹) := by
  rw [n75_c1_Y1_eq]; simp

lemma n75_c1_Y1_re_pos : 0 < (n75_c1_Y 1).re := by
  rw [n75_c1_Y1_re]; linarith [n75_c1_Arinv_pos]

lemma n75_c1_Y1_im_neg : (n75_c1_Y 1).im < 0 := by
  rw [n75_c1_Y1_im]
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have := n75_c1_Arinv_pos
  nlinarith

lemma n75_c1_Y_ne (j : ℕ) (hj : j < 3) : n75_c1_Y j ≠ 0 := by
  interval_cases j
  · rw [n75_c1_Y0_eq, ofReal_ne_zero]; linarith [n75_c1_Arinv_lt]
  · intro h; have := n75_c1_Y1_re_pos; rw [h, zero_re] at this; exact lt_irrefl _ this
  · intro h; have := n75_c1_Y1_re_pos
    rw [n75_c1_Y2_conj, map_eq_zero] at h; rw [h, zero_re] at this; exact lt_irrefl _ this

lemma n75_c1_arg1_neg : arg (n75_c1_Y 1) < 0 := arg_neg_iff.2 n75_c1_Y1_im_neg

lemma n75_c1_arg1_gt : -(π / 2) < arg (n75_c1_Y 1) :=
  (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl n75_c1_Y1_re_pos))).1

lemma n75_c1_arg1_ne_pi : arg (n75_c1_Y 1) ≠ π := by
  have := n75_c1_arg1_neg; have := Real.pi_pos; intro h; linarith

lemma n75_c1_prodY : n75_c1_Y 0 * n75_c1_Y 1 * n75_c1_Y 2 = (n75_c1_A ^ 6)⁻¹ := by
  have hA := n75_c1_A_ne
  simp only [n75_c1_Y, pow_zero, one_mul, pow_one]
  field_simp
  linear_combination n75_c1_hA6 + (n75_c1_A ^ 4 - n75_c1_A ^ 3) * n75_c1_hW3 +
    (n75_c1_A ^ 4 - n75_c1_A ^ 5) * n75_c1_hW


/-- `ℓ_j = log Y_j`. -/
abbrev n75_c1_l (j : ℕ) : ℂ := log (n75_c1_Y j)

lemma n75_c1_l2 : n75_c1_l 2 = (starRingEnd ℂ) (n75_c1_l 1) := by
  rw [n75_c1_l, n75_c1_Y2_conj, log_conj _ n75_c1_arg1_ne_pi]

lemma n75_c1_logA : log n75_c1_A = ((Real.log n75_c1_Ar : ℝ) : ℂ) :=
  (ofReal_log n75_c1_Ar_pos.le).symm

lemma n75_c1_hsum : n75_c1_l 0 + n75_c1_l 1 + n75_c1_l 2 = -6 * log n75_c1_A := by
  have h0 := n75_c1_Y_ne 0 (by norm_num)
  have h1 := n75_c1_Y_ne 1 (by norm_num)
  have h2 := n75_c1_Y_ne 2 (by norm_num)
  apply Complex.ext
  · simp only [add_re, log_re, n75_c1_logA]
    rw [← Real.log_mul (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2 h1),
      ← Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2 h1))
        (norm_ne_zero_iff.2 h2), ← norm_mul, ← norm_mul, n75_c1_prodY, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos n75_c1_Ar_pos, Real.log_inv,
      Real.log_pow]
    simp
  · simp only [add_im, log_im, n75_c1_logA]
    rw [n75_c1_Y2_conj, arg_conj, n75_c1_Y0_eq,
      arg_ofReal_of_nonneg (by linarith [n75_c1_Arinv_lt])]
    simp [n75_c1_arg1_ne_pi]

/-- `E₀ = e^{−ℓ₀/2 + (ℓ₁ − ℓ₂)/6}`. -/
def n75_c1_E0 : ℂ := cexp (-(n75_c1_l 0) / 2 + (n75_c1_l 1 - n75_c1_l 2) / 6)

lemma n75_c1_cpowY (j : ℕ) (hj : j < 3) (s : ℂ) : n75_c1_Y j ^ s = cexp (n75_c1_l j * s) :=
  cpow_def_of_ne_zero (n75_c1_Y_ne j hj) s

lemma n75_c1_expY (j : ℕ) (hj : j < 3) : cexp (n75_c1_l j) = n75_c1_Y j :=
  exp_log (n75_c1_Y_ne j hj)

lemma n75_c1_expA (n : ℕ) : cexp (n * log n75_c1_A) = n75_c1_A ^ n := by
  rw [exp_nat_mul, exp_log n75_c1_A_ne]

lemma n75_c1_prod0 : n75_c1_Y 0 ^ (-(1 / 2) : ℂ) * n75_c1_Y 2 ^ (-(1 / 6) : ℂ) *
    n75_c1_Y 1 ^ (1 / 6 : ℂ) = n75_c1_E0 := by
  rw [n75_c1_cpowY 0 (by norm_num), n75_c1_cpowY 2 (by norm_num), n75_c1_cpowY 1 (by norm_num),
    ← exp_add, ← exp_add, n75_c1_E0]
  congr 1; ring

lemma n75_c1_prod1 : n75_c1_Y 1 ^ (-(1 / 2) : ℂ) * n75_c1_Y 0 ^ (-(1 / 6) : ℂ) *
    n75_c1_Y 2 ^ (1 / 6 : ℂ) = n75_c1_E0 * n75_c1_A ^ 4 * n75_c1_Y 0 * n75_c1_Y 2 := by
  rw [n75_c1_cpowY 0 (by norm_num), n75_c1_cpowY 2 (by norm_num), n75_c1_cpowY 1 (by norm_num),
    ← exp_add, ← exp_add, n75_c1_E0, ← n75_c1_expA 4, ← n75_c1_expY 0 (by norm_num),
    ← n75_c1_expY 2 (by norm_num), ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  linear_combination (-2 / 3 : ℂ) * n75_c1_hsum

lemma n75_c1_prod2 : n75_c1_Y 2 ^ (-(1 / 2) : ℂ) * n75_c1_Y 1 ^ (-(1 / 6) : ℂ) *
    n75_c1_Y 0 ^ (1 / 6 : ℂ) = n75_c1_E0 * n75_c1_A ^ 2 * n75_c1_Y 0 := by
  rw [n75_c1_cpowY 0 (by norm_num), n75_c1_cpowY 2 (by norm_num), n75_c1_cpowY 1 (by norm_num),
    ← exp_add, ← exp_add, n75_c1_E0, ← n75_c1_expA 2, ← n75_c1_expY 0 (by norm_num),
    ← exp_add, ← exp_add]
  congr 1
  push_cast
  linear_combination (-1 / 3 : ℂ) * n75_c1_hsum


/-- `M = (1 + φ/2)^{−1/2}`. -/
def n75_c1_M : ℂ := ((1 + Real.goldenRatio / 2 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ)

/-- `L = log φ`. -/
abbrev n75_c1_L78 : ℂ := ((Real.log Real.goldenRatio : ℝ) : ℂ)

/-- The common factor `P = M·e^{−L/6}·E₀`. -/
def n75_c1_Pc : ℂ := n75_c1_M * cexp (-(n75_c1_L78 / 6)) * n75_c1_E0

lemma n75_c1_frc_pre (k : ℕ) (hk : k < 3) :
    n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 k) n75_c1_u78 = n75_c1_M * cexp (-(n75_c1_L78 / 6)) *
      (n75_c1_Y ((k + 2 * 0) % 3) ^ ((0 : ℂ) / 3 - 1 / 2) *
        n75_c1_Y ((k + 2 * 1) % 3) ^ ((1 : ℂ) / 3 - 1 / 2) *
        n75_c1_Y ((k + 2 * 2) % 3) ^ ((2 : ℂ) / 3 - 1 / 2)) := by
  rw [n75_c1_frc, n75_c1_Phi78 k hk]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, n75_c1_w78_mul]
  congr 2
  · rw [n75_c1_M, neg_neg, n75_c1_A_cube]; push_cast; ring_nf
  · rw [n75_c1_u78]; congr 1; linear_combination (n75_c1_L78 / 6) * I_mul_I
  · push_cast; ring_nf

lemma n75_c1_T0 : n75_c1_a78 0 * n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 0) n75_c1_u78 =
    n75_c1_Pc * n75_c1_ev (n75_c1_tK 0) := by
  rw [n75_c1_frc_pre 0 (by norm_num), n75_c1_ev_tK0, n75_c1_Pc, ← n75_c1_prod0]
  norm_num
  ring

lemma n75_c1_T1 : n75_c1_a78 1 * n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 1) n75_c1_u78 =
    n75_c1_Pc * n75_c1_ev (n75_c1_tK 1) := by
  rw [n75_c1_frc_pre 1 (by norm_num), n75_c1_ev_tK1, n75_c1_Pc]
  have := n75_c1_prod1
  norm_num at this ⊢
  rw [this]
  ring

lemma n75_c1_T2 : n75_c1_a78 2 * n75_c1_frc 3 (n75_c1_om ^ 2) (n75_c1_w78 2) n75_c1_u78 =
    n75_c1_Pc * n75_c1_ev (n75_c1_tK 2) := by
  rw [n75_c1_frc_pre 2 (by norm_num), n75_c1_ev_tK2, n75_c1_Pc]
  have := n75_c1_prod2
  norm_num at this ⊢
  rw [this]
  ring


/-! ### `d_j` -/

lemma n75_c1_d78_eq (j : ℕ) (hj : j ≤ 2) : n75_c1_d78 j = n75_c1_Pc *
    n75_c1_ev (n75_c1_tK 0 * n75_c1_recK 0 j + n75_c1_tK 1 * n75_c1_recK 1 j +
      n75_c1_tK 2 * n75_c1_recK 2 j) := by
  rw [n75_c1_d78]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [n75_c1_T0, n75_c1_T1, n75_c1_T2, n75_c1_rec78 0 (by norm_num) j hj,
    n75_c1_rec78 1 (by norm_num) j hj, n75_c1_rec78 2 (by norm_num) j hj]
  simp only [n75_c1_hf.add, n75_c1_hf.mul]
  ring

lemma n75_c1_rec_zero (Np : ℕ) (ξ w0 : ℂ) : n75_c1_rec Np ξ w0 0 = 1 :=
  n75_c1_recG_zero _ _ _ _

lemma n75_c1_d0_eq : n75_c1_d78 0 = n75_c1_Pc * n75_c1_ev n75_c1_StK := by
  rw [n75_c1_d78]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, n75_c1_rec_zero, mul_one]
  rw [n75_c1_T0, n75_c1_T1, n75_c1_T2, n75_c1_StK, n75_c1_hf.add, n75_c1_hf.add]
  ring

lemma n75_c1_d1_eq : n75_c1_d78 1 = n75_c1_Pc * n75_c1_ev n75_c1_cl1K * n75_c1_ev n75_c1_StK := by
  rw [n75_c1_d78_eq 1 (by norm_num), n75_c1_K1, n75_c1_hf.mul]; ring

lemma n75_c1_d2_eq : n75_c1_d78 2 = n75_c1_Pc * n75_c1_ev n75_c1_cl2K * n75_c1_ev n75_c1_StK := by
  rw [n75_c1_d78_eq 2 (by norm_num), n75_c1_K2, n75_c1_hf.mul]; ring

/-! ### The cube root -/

/-- `Pu`, `Pv`: `γ = Pu(A) + Pv(A)·ω`. -/
def n75_c1_Pu : ℝ := (n75_c1_Ar - n75_c1_Ar ^ 2 - n75_c1_Ar ^ 3 + n75_c1_Ar ^ 4 + n75_c1_Ar ^ 5) / 3

def n75_c1_Pv : ℝ :=
  (2 * n75_c1_Ar - 2 * n75_c1_Ar ^ 2 - 2 * n75_c1_Ar ^ 3 - n75_c1_Ar ^ 4 + 2 * n75_c1_Ar ^ 5) / 3

lemma n75_c1_ev_gK : n75_c1_ev n75_c1_gK =
    ((n75_c1_Pu - n75_c1_Pv / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 * n75_c1_Pv : ℝ) : ℂ) * I := by
  simp only [n75_c1_evK, n75_c1_gK, n75_c1_evQA, n75_c1_Pu, n75_c1_Pv]
  rw [n75_c1_om_eq]; push_cast; ring

lemma n75_c1_Pv_neg : n75_c1_Pv < 0 := by
  have h3 := n75_c1_Ar_cube
  have hb := n75_c1_Ar_bounds
  have hg := n75_c1_gold_bounds
  have h4 : n75_c1_Ar ^ 4 = Real.goldenRatio * n75_c1_Ar := by rw [← h3]; ring
  have h5 : n75_c1_Ar ^ 5 = Real.goldenRatio * n75_c1_Ar ^ 2 := by rw [← h3]; ring
  rw [n75_c1_Pv, h3, h4, h5]
  nlinarith [mul_lt_mul_of_pos_left hb.2 (show (0 : ℝ) < 2 - Real.goldenRatio by linarith),
    mul_pos (show (0 : ℝ) < 1.18 - n75_c1_Ar by linarith)
      (show (0 : ℝ) < 1.18 + n75_c1_Ar by linarith),
    mul_pos (show (0 : ℝ) < 1.6181 - Real.goldenRatio by linarith)
      (pow_pos n75_c1_Ar_pos 2)]

lemma n75_c1_Pu_pos : 0 < n75_c1_Pu := by
  have h3 := n75_c1_Ar_cube
  have hb := n75_c1_Ar_bounds
  have hg := n75_c1_gold_bounds
  have h4 : n75_c1_Ar ^ 4 = Real.goldenRatio * n75_c1_Ar := by rw [← h3]; ring
  have h5 : n75_c1_Ar ^ 5 = Real.goldenRatio * n75_c1_Ar ^ 2 := by rw [← h3]; ring
  rw [n75_c1_Pu, h3, h4, h5]
  nlinarith [mul_pos (show (0 : ℝ) < Real.goldenRatio - 1 by linarith)
      (pow_pos n75_c1_Ar_pos 2),
    mul_pos (show (0 : ℝ) < Real.goldenRatio by linarith)
      (show (0 : ℝ) < n75_c1_Ar - 1 by linarith)]

lemma n75_c1_cube_one {h : ℂ} (h3 : h ^ 3 = 1) (hre : 0 < h.re) : h = 1 := by
  have hf : (h - 1) * (h ^ 2 + h + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 hf with h1 | h2
  · linear_combination h1
  · exfalso
    have hr := congrArg re h2
    have hi := congrArg im h2
    simp only [add_re, add_im, pow_two, mul_re, mul_im, one_re, one_im, zero_re, zero_im] at hr hi
    have hy : h.im = 0 := by
      have : h.im * (2 * h.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · linarith
    rw [hy] at hr
    nlinarith

lemma n75_c1_cube_root : cexp ((n75_c1_l 1 - n75_c1_l 2) / 3) = n75_c1_ev n75_c1_gK := by
  set ψ : ℝ := 2 * arg (n75_c1_Y 1) / 3 with hψ
  have hl : (n75_c1_l 1 - n75_c1_l 2) / 3 = (ψ : ℂ) * I := by
    rw [n75_c1_l2, Complex.sub_conj, log_im, hψ]; push_cast; ring
  have h1 := n75_c1_Y_ne 1 (by norm_num)
  have h2 := n75_c1_Y_ne 2 (by norm_num)
  set g := n75_c1_ev n75_c1_gK with hg
  have hg3 : g ^ 3 * n75_c1_Y 2 = n75_c1_Y 1 := by
    have := congrArg n75_c1_ev n75_c1_K4
    simp only [n75_c1_hf.mul, n75_c1_ev_YK] at this
    rw [hg]; linear_combination this
  have he3 : cexp (-(3 * ((ψ : ℂ) * I))) = n75_c1_Y 2 / n75_c1_Y 1 := by
    rw [← hl, show -(3 * ((n75_c1_l 1 - n75_c1_l 2) / 3)) = n75_c1_l 2 - n75_c1_l 1 by ring,
      exp_sub, n75_c1_expY 1 (by norm_num), n75_c1_expY 2 (by norm_num)]
  set h := g * cexp (-((ψ : ℂ) * I)) with hh
  have hh3 : h ^ 3 = 1 := by
    rw [hh, mul_pow, ← exp_nat_mul, show ((3 : ℕ) : ℂ) * -((ψ : ℂ) * I) = -(3 * ((ψ : ℂ) * I)) by
      push_cast; ring, he3]
    rw [← mul_div_assoc, hg3, div_self h1]
  have hψ1 : -(π / 3) < ψ := by rw [hψ]; linarith [n75_c1_arg1_gt]
  have hψ2 : ψ < 0 := by rw [hψ]; linarith [n75_c1_arg1_neg]
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    linarith [Real.pi_pos]⟩
  have hsin : Real.sin ψ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hψ2 (by linarith [Real.pi_pos])
  have hre : 0 < h.re := by
    rw [hh, show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, hg,
      n75_c1_ev_gK, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have := n75_c1_Pu_pos
    have := n75_c1_Pv_neg
    nlinarith [mul_pos hcos (show 0 < n75_c1_Pu - n75_c1_Pv / 2 by linarith),
      mul_pos (mul_pos h3 (neg_pos.2 this)) (neg_pos.2 hsin)]
  have h1' := n75_c1_cube_one hh3 hre
  rw [hl]
  calc cexp ((ψ : ℂ) * I) = h * cexp ((ψ : ℂ) * I) := by rw [h1', one_mul]
    _ = g := by rw [hh, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-! ### Corollary 78 -/

lemma n75_c1_E0_sq : n75_c1_E0 ^ 2 = (n75_c1_Y 0)⁻¹ * n75_c1_ev n75_c1_gK := by
  rw [n75_c1_E0, ← exp_nat_mul, ← n75_c1_cube_root, ← n75_c1_expY 0 (by norm_num), ← exp_neg,
    ← exp_add]
  congr 1; push_cast; ring

lemma n75_c1_M_sq : n75_c1_M ^ 2 = (1 + n75_c1_A ^ 3 / 2)⁻¹ := by
  have hx : ((1 + Real.goldenRatio / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; linarith [Real.goldenRatio_pos]
  rw [n75_c1_M, sq, ← cpow_add _ _ hx, show -(1 / 2 : ℂ) + -(1 / 2) = -1 by norm_num, cpow_neg_one,
    n75_c1_A_cube]
  push_cast; ring

lemma n75_c1_expL : cexp (-(n75_c1_L78 / 6)) ^ 2 = n75_c1_A⁻¹ := by
  have hL : Real.log Real.goldenRatio = 3 * Real.log n75_c1_Ar := by
    rw [← n75_c1_Ar_cube, Real.log_pow]; push_cast; ring
  rw [← exp_nat_mul, n75_c1_L78, hL, ← exp_log n75_c1_A_ne, ← exp_neg, n75_c1_logA]
  congr 1; push_cast; ring

/-- **Corollary 78** (v216): the constants at the order 3.

Scope: `d_j = Σ_{k<3} a_k·𝔠(ω², ω^k)·c^{(3)}_j(ω², ω^k)` (`n75_c1_d78`) with the recipe `(R₃)` of
v216 §4 (`n75_c1_rec`: the coefficient of `τ^j` in `⟨e^S⟩`, `S` from the expansion of `𝒯(X, τ)`)
and its constant `𝔠` (`n75_c1_frc`, principal powers) at `ξ = ω²`, `w₀ = ω^kφ^{−1/3}`, `ũ₀ = iL/3`;
the three closed forms are proved exactly (the text verifies them to `10⁻⁴⁰`). Not formalised:
the decimal value `d₀ = 1.2379918 + 0.5061922i` (the sign of `d₀`) and that these `d_j` are the
coefficients of Theorem 228 (which rests on Lemma P264).
[formalises: v216 Corollary 78 (the closed forms of d₀², d₁/d₀ and d₂/d₀)] -/
theorem n75_c1_cor78 :
    n75_c1_d78 0 ^ 2 = 3 / 2 - ((Real.sqrt 5 : ℝ) : ℂ) / 10 +
      I * (((Real.sqrt 3 : ℝ) : ℂ) / 2 + ((Real.sqrt 15 : ℝ) : ℂ) / 10) ∧
    n75_c1_d78 1 / n75_c1_d78 0 =
      -11 * ((Real.sqrt 5 : ℝ) : ℂ) / 40 - I * ((Real.sqrt 3 : ℝ) : ℂ) / 20 ∧
    n75_c1_d78 2 / n75_c1_d78 0 = 4089 / 3200 + 17 * I * ((Real.sqrt 15 : ℝ) : ℂ) / 160 := by
  have h3 := congrArg n75_c1_ev n75_c1_K3
  simp only [n75_c1_hf.mul, n75_c1_ev_mPhiK, n75_c1_ev_aK, n75_c1_ev_YK] at h3
  have hY0 := n75_c1_Y_ne 0 (by norm_num)
  have hA := n75_c1_A_ne
  have hphi : (1 + n75_c1_A ^ 3 / 2) ≠ 0 := by
    rw [n75_c1_A_cube]; norm_cast; linarith [Real.goldenRatio_pos]
  have hcl0 : n75_c1_ev n75_c1_cl0K ≠ 0 := by
    intro h; have := congrArg re h
    rw [n75_c1_ev_cl0K] at this
    simp at this
    have : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hS : n75_c1_ev n75_c1_StK ≠ 0 := by
    intro h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hcl0 hphi) hA) hY0) (by rw [← h3, h]; ring)
  have hP : n75_c1_Pc ≠ 0 := by
    rw [n75_c1_Pc, n75_c1_E0, n75_c1_M]
    refine mul_ne_zero (mul_ne_zero ?_ (exp_ne_zero _)) (exp_ne_zero _)
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exfalso
    rw [ofReal_eq_zero] at h; linarith [Real.goldenRatio_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [n75_c1_d0_eq, mul_pow, n75_c1_Pc, mul_pow, mul_pow, n75_c1_M_sq, n75_c1_expL, n75_c1_E0_sq,
      ← n75_c1_ev_cl0K]
    rw [show (1 + n75_c1_A ^ 3 / 2)⁻¹ * n75_c1_A⁻¹ * ((n75_c1_Y 0)⁻¹ * n75_c1_ev n75_c1_gK) *
        n75_c1_ev n75_c1_StK ^ 2 = (1 + n75_c1_A ^ 3 / 2)⁻¹ * n75_c1_A⁻¹ * (n75_c1_Y 0)⁻¹ *
        (n75_c1_ev n75_c1_gK * n75_c1_ev n75_c1_StK * n75_c1_ev n75_c1_StK) by ring, h3,
      show (1 + n75_c1_A ^ 3 / 2)⁻¹ * n75_c1_A⁻¹ * (n75_c1_Y 0)⁻¹ * (n75_c1_ev n75_c1_cl0K *
        (1 + n75_c1_A ^ 3 / 2) * n75_c1_A * n75_c1_Y 0) = n75_c1_ev n75_c1_cl0K *
        ((1 + n75_c1_A ^ 3 / 2)⁻¹ * (1 + n75_c1_A ^ 3 / 2)) * (n75_c1_A⁻¹ * n75_c1_A) *
        ((n75_c1_Y 0)⁻¹ * n75_c1_Y 0) by ring, inv_mul_cancel₀ hphi, inv_mul_cancel₀ hA,
      inv_mul_cancel₀ hY0]
    ring
  · rw [n75_c1_d1_eq, n75_c1_d0_eq, ← n75_c1_ev_cl1K]; field_simp
  · rw [n75_c1_d2_eq, n75_c1_d0_eq, ← n75_c1_ev_cl2K]; field_simp

end MockTheta.N75
