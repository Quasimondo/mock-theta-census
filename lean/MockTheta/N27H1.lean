module

public import MockTheta.N27Mu
public import MockTheta.N26T75a
import Mathlib.Tactic

/-!
# Theorem 37 of v55 at the two points `a = ½`, `a = ½ + x` (v73 §2, Lemma P41): the bookkeeping

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, with the reduced forms `n27_T38 x 0 a` (the
braces of the formula for `J` of Theorem 37, `w̃ = 1`) and `n27_T37I x a` (the braces of the
formula for `I`) of `MockTheta.N27Defs`:

* the algebra of the fractional powers `Q^α`, `P^α` (`n27_h_Qp_add`, …), `|Q|, |P| < 1`;
* `N_Q(−1) = ν₀`, `N_Q(−Q) = ν₁` (`n27_h_NQ_half`, `n27_h_NQ_halfx`);
* the double sums at `z = −1`, `−1/Q` as single sums after `m → j − 1 − m` (finite identities for
  each `j`): `𝒬₀(½) = −Q^{−1/8}Ψ₀`, `𝒬₀(½ + x) = −Q^{3/8}(ν₁ − Ψ₁)`, `𝒬₁(½) = iQ^{−1/8}Υ₀`,
  `𝒬₁(½ + x) = iQ^{3/8}(Υ₁ − ν₁)` (`n27_h_Q0_half`, `n27_h_Q0_halfx`, `n27_h_Q1_half`,
  `n27_h_Q1_halfx`), with `ν_i`, `Ψ_i`, `Υ_i` of v73 over `ℂ` (`V76C.cnu`, `T5.cPsi`,
  `V76C.cUps`);
* `C(½ + x) = −C(½)`, `E(½ + x) = −Q^{1/2}E(½)` (both for `ρ` and `ρ″`), and (M2):
  `μ(½ + x) = −Q^{1/2}μ(½) + Q^{3/8}`, `μ(x) = Q^{1/2}μ(0) + iQ^{3/8}`;
* the objects `r₀`, `C`, `C″`, `E(½)`, `E″(½)`, `𝒜`, `𝒜″` of Lemma P41 (`n27_h_r0`, …) and the
  braces at the two points (`n27_h_T38_half`, `n27_h_T38_halfx`, `n27_h_T37I_half`,
  `n27_h_T37I_halfx`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open Finset QSeries.Analytic QSeries.Identities QSeries.AppellLerch

variable {x : ℂ}

lemma n27_h_Qp_add (x a b : ℂ) : n27_Qp x a * n27_Qp x b = n27_Qp x (a + b) := by
  simp only [n27_Qp, ← Complex.exp_add]; congr 1; ring

lemma n27_h_Pp_add (x a b : ℂ) : n27_Pp x a * n27_Pp x b = n27_Pp x (a + b) := by
  simp only [n27_Pp, ← Complex.exp_add]; congr 1; ring

lemma n27_h_Qp_nat (x : ℂ) (n : ℕ) : n27_Qp x n = n27_Q x ^ n := by
  rw [n27_Qp, n27_Q, ← Complex.exp_nat_mul]; congr 1; ring

lemma n27_h_Qp_int (x : ℂ) (k : ℤ) : n27_Qp x k = n27_Q x ^ k := by
  rw [n27_Qp, n27_Q, ← Complex.exp_int_mul]; congr 1; ring

lemma n27_h_Pp_nat (x : ℂ) (n : ℕ) : n27_Pp x n = n27_P x ^ n := by
  rw [n27_Pp, n27_P, ← Complex.exp_nat_mul]; congr 1; ring

lemma n27_h_Qp_neg (x a : ℂ) : n27_Qp x (-a) = (n27_Qp x a)⁻¹ := by
  rw [n27_Qp, n27_Qp, ← Complex.exp_neg]; congr 1; ring

lemma n27_h_Pp_neg (x a : ℂ) : n27_Pp x (-a) = (n27_Pp x a)⁻¹ := by
  rw [n27_Pp, n27_Pp, ← Complex.exp_neg]; congr 1; ring

lemma n27_h_Qp_ne (x a : ℂ) : n27_Qp x a ≠ 0 := Complex.exp_ne_zero _

lemma n27_h_Pp_ne (x a : ℂ) : n27_Pp x a ≠ 0 := Complex.exp_ne_zero _

/-- `e^{−πin} = (−1)ⁿ`. -/
lemma n27_h_exp_half (n : ℕ) : cexp (-(2 * π * I * (1 / 2) * n)) = (-1) ^ n := by
  rw [show -(2 * π * I * (1 / 2) * n) = n * (-(π * I)) by ring, Complex.exp_nat_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- `e^{−2πi(½+x)n} = (−1)ⁿQⁿ`. -/
lemma n27_h_exp_halfx (x : ℂ) (n : ℕ) :
    cexp (-(2 * π * I * (1 / 2 + x) * n)) = (-1) ^ n * n27_Q x ^ n := by
  rw [show -(2 * π * I * (1 / 2 + x) * n) = -(2 * π * I * (1 / 2) * n) + n * (-(2 * π * I * x))
    by ring, Complex.exp_add, n27_h_exp_half, Complex.exp_nat_mul, n27_Q]

lemma n27_h_exp_neg_pi_I : cexp (-(2 * π * I * (1 / 2))) = -1 := by
  rw [show -(2 * π * I * (1 / 2)) = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma n27_h_exp_neg_pi_I_x (x : ℂ) : cexp (-(2 * π * I * (1 / 2 + x))) = -n27_Q x := by
  rw [show -(2 * π * I * (1 / 2 + x)) = -(2 * π * I * (1 / 2)) + -(2 * π * I * x) by ring,
    Complex.exp_add, n27_h_exp_neg_pi_I, n27_Q]; ring

/-- `e^{−πi/2} = −i`. -/
lemma n27_h_exp_quarter : cexp (-(π * I * (1 / 2))) = -I := by
  rw [Complex.exp_neg, show π * I * (1 / 2) = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  simp

/-- `e^{−πi(½+x)} = −i·Q^{1/2}`. -/
lemma n27_h_exp_quarter_x (x : ℂ) : cexp (-(π * I * (1 / 2 + x))) = -I * n27_Qp x (1 / 2) := by
  rw [show -(π * I * (1 / 2 + x)) = -(π * I * (1 / 2)) + -(2 * π * I * (1 / 2) * x) by ring,
    Complex.exp_add, n27_h_exp_quarter, n27_Qp]

lemma n27_h_normQ (hx : x.im < 0) : ‖n27_Q x‖ < 1 := by
  rw [n27_Q, Complex.norm_exp, Real.exp_lt_one_iff]
  have : (-(2 * π * I * x)).re = 2 * π * x.im := by simp
  rw [this]
  nlinarith [Real.pi_pos]

lemma n27_h_Q_ne (x : ℂ) : n27_Q x ≠ 0 := Complex.exp_ne_zero _

lemma n27_h_normP (hx : x.im < 0) : ‖n27_P x‖ < 1 := by
  have hx0 : x ≠ 0 := n27_x_ne_zero hx
  rw [n27_P, Complex.norm_exp, Real.exp_lt_one_iff]
  have e : (π * I / x).re = π * x.im / Complex.normSq x := by simp [Complex.div_re]
  rw [e]
  have : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hx) this

lemma n27_h_P_ne (x : ℂ) : n27_P x ≠ 0 := Complex.exp_ne_zero _

/-- `N_Q(−1) = ν₀`. -/
lemma n27_h_NQ_half (x : ℂ) :
    n27_NQ x (cexp (-(2 * π * I * (1 / 2)))) = V76C.cnu (n27_Q x) 0 := by
  have h := T5.t5d_cnu_nat (n27_Q x) 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  rw [h, n27_NQ, n27_h_exp_neg_pi_I]
  exact tsum_congr fun j ↦ by ring

/-- `N_Q(−Q) = ν₁`. -/
lemma n27_h_NQ_halfx (x : ℂ) :
    n27_NQ x (cexp (-(2 * π * I * (1 / 2 + x)))) = V76C.cnu (n27_Q x) 1 := by
  have h := T5.t5d_cnu_nat (n27_Q x) 1
  simp only [Nat.cast_one, one_mul] at h
  rw [h, n27_NQ, n27_h_exp_neg_pi_I_x]
  exact tsum_congr fun j ↦ by rw [neg_pow, pow_add]; ring
/-- `w_{n−1} = Σ_{m<n} εᵐq^{−m(m+1)/2}` for `n ∈ ℕ`. -/
lemma n27_h_w_nat (q ε : ℂ) (n : ℕ) :
    T5.t5_w q ε ((n : ℤ) - 1) = ∑ m ∈ range n, ε ^ m * (q ^ ((m + 1).choose 2))⁻¹ := by
  have h : (-1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  rw [T5.t5_w]
  simp only [h, ↓reduceIte]
  rw [show ((n : ℤ) - 1 + 1).toNat = n by omega]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [zTri_natCast, zpow_neg, zpow_natCast]

lemma n27_h_sign (m n : ℕ) : (-1 : ℂ) ^ (m + 1 + n) = -((-1) ^ m * (-1) ^ n) := by
  rw [pow_add, pow_add]; ring

lemma n27_h_sq_sign (m : ℕ) : (-1 : ℂ) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow]; norm_num

/-- The exponents of the double sums at `a = ½`. -/
lemma n27_h_expo0 (x : ℂ) (m n : ℕ) :
    n27_Qp x (3 / 8) * n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2) *
      n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n - (n : ℂ) ^ 2) / 2) =
      n27_Qp x (-(1 / 8)) * n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 0 * ((m + 1 + n : ℕ) : ℤ)) *
        (n27_Q x ^ ((m + 1).choose 2))⁻¹ := by
  rw [zero_mul, add_zero, ← n27_h_Qp_int, ← n27_h_Qp_nat, ← n27_h_Qp_neg, n27_h_Qp_add,
    n27_h_Qp_add, n27_h_Qp_add, n27_h_Qp_add]
  congr 1
  push_cast
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The exponents of the double sums at `a = ½ + x`. -/
lemma n27_h_expo1 (x : ℂ) (m n : ℕ) :
    n27_Qp x (1 / 2) * n27_Qp x (3 / 8) * n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2) *
      n27_Q x ^ n *
      n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n - (n : ℂ) ^ 2) / 2) =
      n27_Qp x (3 / 8) * n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 1 * ((m + 1 + n : ℕ) : ℤ)) *
        (n27_Q x ^ ((m + 1 + 1).choose 2))⁻¹ := by
  rw [one_mul, ← n27_h_Qp_int, ← n27_h_Qp_nat, ← n27_h_Qp_nat, ← n27_h_Qp_neg, n27_h_Qp_add,
    n27_h_Qp_add, n27_h_Qp_add, n27_h_Qp_add, n27_h_Qp_add, n27_h_Qp_add]
  congr 1
  push_cast
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- `𝒬₀(½) = −Q^{−1/8}·Ψ₀` (v73, proof of Lemma P41). -/
theorem n27_h_Q0_half (x : ℂ) :
    n27_Q0 x 0 (1 / 2) = -(n27_Qp x (-(1 / 8)) * T5.cPsi (n27_Q x) 0) := by
  rw [n27_Q0, T5.cPsi, T5.t5_N, n27_h_exp_quarter, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [T5.t5_t, T5.calpha, show ((j : ℤ) + 0 - 1) = (j : ℤ) - 1 by ring, n27_h_w_nat,
    ← sum_range_reflect, mul_sum, mul_sum, sum_div, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, j = m + 1 + n := ⟨j - (m + 1), by have := mem_range.mp hm; omega⟩
  rw [show m + 1 + n - 1 - m = n by omega, n27_h_exp_half, n27_c, n27_h_sign]
  have hq := n27_h_expo0 x m n
  have ht := n27_h_sq_sign m
  set D := (n27_Q x; n27_Q x)_(m + 1 + n)
  set A := n27_Qp x (3 / 8)
  set B := n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2)
  set E := n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n -
    (n : ℂ) ^ 2) / 2)
  set F := n27_Qp x (-(1 / 8)) *
    n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 0 * ((m + 1 + n : ℕ) : ℤ)) *
      (n27_Q x ^ ((m + 1).choose 2))⁻¹
  simp only [mul_zero, Complex.exp_zero, mul_one]
  linear_combination ((-1) ^ n / D) * hq - (F * (-1) ^ n / D) * ht -
    (A * B * E * (-1) ^ n / D) * I_mul_I

/-- `𝒬₁(½) = i·Q^{−1/8}·Υ₀` (v73, proof of Lemma P41). -/
theorem n27_h_Q1_half (x : ℂ) :
    n27_Q1 x (1 / 2) = I * n27_Qp x (-(1 / 8)) * V76C.cUps (n27_Q x) 0 := by
  rw [n27_Q1, T5.cUps_eq, T5.t5_N, n27_h_exp_quarter, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [T5.t5_t, show ((j : ℤ) + 0 - 1) = (j : ℤ) - 1 by ring, n27_h_w_nat,
    ← sum_range_reflect, mul_sum, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, j = m + 1 + n := ⟨j - (m + 1), by have := mem_range.mp hm; omega⟩
  rw [show m + 1 + n - 1 - m = n by omega, n27_h_exp_half, n27_c, one_pow, one_mul]
  have hq := n27_h_expo0 x m n
  have ht := n27_h_sq_sign n
  set D := (n27_Q x; n27_Q x)_(m + 1 + n)
  set A := n27_Qp x (3 / 8)
  set B := n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2)
  set E := n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n -
    (n : ℂ) ^ 2) / 2)
  set F := n27_Qp x (-(1 / 8)) *
    n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 0 * ((m + 1 + n : ℕ) : ℤ)) *
      (n27_Q x ^ ((m + 1).choose 2))⁻¹
  set S := (-1 : ℂ) ^ (m + 1 + n)
  linear_combination (I * S * ((-1) ^ n * (-1) ^ n) / D) * hq + (I * S * F / D) * ht

/-- The terms of `ν₁ − Ψ₁`. -/
lemma n27_h_nu_sub_Psi (q : ℂ) (j : ℕ) :
    T5.t5_t q (fun _ ↦ 1) 1 j - T5.t5_t q (T5.calpha q) 1 j =
      (-1) ^ j * q ^ ((j : ℤ) ^ 2 + 1 * j) *
        (∑ m ∈ range j, (-1) ^ m * (q ^ ((m + 1 + 1).choose 2))⁻¹) / (q; q)_j := by
  rw [T5.t5_t, T5.t5_t, T5.calpha,
    show ((j : ℤ) + 1 - 1) = ((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
    n27_h_w_nat, sum_range_succ']
  have h0 : (-1 : ℂ) ^ 0 * (q ^ ((0 + 1).choose 2))⁻¹ = 1 := by simp
  have hs : ∑ m ∈ range j, (-1 : ℂ) ^ (m + 1) * (q ^ ((m + 1 + 1).choose 2))⁻¹ =
      -∑ m ∈ range j, (-1) ^ m * (q ^ ((m + 1 + 1).choose 2))⁻¹ := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun m _ ↦ by ring
  rw [h0, hs]
  ring

/-- The terms of `Υ₁ − ν₁`. -/
lemma n27_h_Ups_sub_nu (q : ℂ) (j : ℕ) :
    T5.t5_t q (T5.t5_w q 1) 1 j - T5.t5_t q (fun _ ↦ 1) 1 j =
      (-1) ^ j * q ^ ((j : ℤ) ^ 2 + 1 * j) *
        (∑ m ∈ range j, (q ^ ((m + 1 + 1).choose 2))⁻¹) / (q; q)_j := by
  rw [T5.t5_t, T5.t5_t, show ((j : ℤ) + 1 - 1) = ((j + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
    n27_h_w_nat, sum_range_succ']
  have h0 : (1 : ℂ) ^ 0 * (q ^ ((0 + 1).choose 2))⁻¹ = 1 := by simp
  have hs : ∑ m ∈ range j, (1 : ℂ) ^ (m + 1) * (q ^ ((m + 1 + 1).choose 2))⁻¹ =
      ∑ m ∈ range j, (q ^ ((m + 1 + 1).choose 2))⁻¹ := sum_congr rfl fun m _ ↦ by ring
  rw [h0, hs]
  ring

/-- `𝒬₀(½ + x) = −Q^{3/8}·(ν₁ − Ψ₁)` (v73, proof of Lemma P41). -/
theorem n27_h_Q0_halfx (hx : x.im < 0) :
    n27_Q0 x 0 (1 / 2 + x) =
      -(n27_Qp x (3 / 8) * (V76C.cnu (n27_Q x) 1 - T5.cPsi (n27_Q x) 1)) := by
  have hq0 := n27_h_Q_ne x
  have hq := n27_h_normQ hx
  have hs1 := T5.t5_hs_nu hq0 hq 1
  have hs2 : Summable (T5.t5_t (n27_Q x) (T5.calpha (n27_Q x)) 1) :=
    T5.t5_hs_w hq0 hq (by simp) 1
  rw [T5.cnu_eq, T5.cPsi, T5.t5_N, T5.t5_N, ← hs1.tsum_sub hs2, n27_Q0, n27_h_exp_quarter_x,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  rw [n27_h_nu_sub_Psi, ← sum_range_reflect, mul_sum, mul_sum, sum_div, mul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, j = m + 1 + n := ⟨j - (m + 1), by have := mem_range.mp hm; omega⟩
  rw [show m + 1 + n - 1 - m = n by omega, n27_h_exp_halfx, n27_c, n27_h_sign]
  have hq1 := n27_h_expo1 x m n
  have ht := n27_h_sq_sign m
  set D := (n27_Q x; n27_Q x)_(m + 1 + n)
  set A := n27_Qp x (3 / 8)
  set H := n27_Qp x (1 / 2)
  set B := n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2)
  set E := n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n -
    (n : ℂ) ^ 2) / 2)
  set G := A * n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 1 * ((m + 1 + n : ℕ) : ℤ)) *
        (n27_Q x ^ ((m + 1 + 1).choose 2))⁻¹
  simp only [mul_zero, Complex.exp_zero, mul_one]
  linear_combination ((-1) ^ n / D) * hq1 - (G * (-1) ^ n / D) * ht -
    (A * H * B * n27_Q x ^ n * E * (-1) ^ n / D) * I_mul_I

/-- `𝒬₁(½ + x) = i·Q^{3/8}·(Υ₁ − ν₁)` (v73, proof of Lemma P41). -/
theorem n27_h_Q1_halfx (hx : x.im < 0) :
    n27_Q1 x (1 / 2 + x) =
      I * n27_Qp x (3 / 8) * (V76C.cUps (n27_Q x) 1 - V76C.cnu (n27_Q x) 1) := by
  have hq0 := n27_h_Q_ne x
  have hq := n27_h_normQ hx
  have hs1 := T5.t5_hs_nu hq0 hq 1
  have hs2 : Summable (T5.t5_t (n27_Q x) (T5.t5_w (n27_Q x) 1) 1) :=
    T5.t5_hs_w hq0 hq (by simp) 1
  rw [T5.cnu_eq, T5.cUps_eq, T5.t5_N, T5.t5_N, ← hs2.tsum_sub hs1, n27_Q1, n27_h_exp_quarter_x,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [n27_h_Ups_sub_nu, ← sum_range_reflect, mul_sum, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, j = m + 1 + n := ⟨j - (m + 1), by have := mem_range.mp hm; omega⟩
  rw [show m + 1 + n - 1 - m = n by omega, n27_h_exp_halfx, n27_c]
  have hq1 := n27_h_expo1 x m n
  have ht := n27_h_sq_sign n
  set D := (n27_Q x; n27_Q x)_(m + 1 + n)
  set A := n27_Qp x (3 / 8)
  set H := n27_Qp x (1 / 2)
  set B := n27_Qp x (((m + 1 + n : ℕ) : ℂ) ^ 2 / 2)
  set E := n27_Qp x ((2 * ((m + 1 + n : ℕ) : ℂ) * n + ((m + 1 + n : ℕ) : ℂ) - 1 - n -
    (n : ℂ) ^ 2) / 2)
  set G := A * n27_Q x ^ (((m + 1 + n : ℕ) : ℤ) ^ 2 + 1 * ((m + 1 + n : ℕ) : ℤ)) *
        (n27_Q x ^ ((m + 1 + 1).choose 2))⁻¹
  set S := (-1 : ℂ) ^ (m + 1 + n)
  linear_combination (I * S * ((-1) ^ n * (-1) ^ n) / D) * hq1 + (I * S * G / D) * ht


/-! ### The `P`-series and the Mordell integrals at `a = ½ + x` -/

/-- `C[r](½ + x) = −C[r](½)`. -/
theorem n27_h_Cof_shift (hx : x.im < 0) (r : ℕ → ℂ) :
    n27_Cof x r (1 / 2 + x) = -n27_Cof x r (1 / 2) := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_Cof, n27_Cof, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have e : -(2 * π * I * (1 / 2 + x) * (k + 1 / 2) / x) =
      -(2 * π * I * (1 / 2) * (k + 1 / 2) / x) + k * (-(2 * π * I)) + -(π * I) := by
    field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg (2 * π * I),
    Complex.exp_two_pi_mul_I, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
  norm_num

/-- `γ(x − i) = Q^{1/2}·γ(−i)` for `i ∈ ℕ`. -/
lemma n27_h_gam_shift (hx : x.im < 0) (i : ℕ) :
    n27_gam x (1 / 2 + x - 1 / 2 - i) = n27_Qp x (1 / 2) * n27_gam x (1 / 2 - 1 / 2 - i) := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_gam, n27_gam, n27_Qp]
  have e : -(π * I * (1 / 2 + x - 1 / 2 - i) ^ 2 / x) =
      i * (2 * π * I) + (-(2 * π * I * (1 / 2) * x) + -(π * I * (1 / 2 - 1 / 2 - i) ^ 2 / x)) := by
    field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_add]
  ring

/-- `E[r](½ + x) = −Q^{1/2}·E[r](½)`. -/
theorem n27_h_Eof_shift (hx : x.im < 0) (r : ℕ → ℂ) :
    n27_Eof x r (1 / 2 + x) = -(n27_Qp x (1 / 2) * n27_Eof x r (1 / 2)) := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_Eof, n27_Eof, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  have e : -(2 * π * I * (1 / 2 + x) * (k + 1 / 2) / x) =
      -(2 * π * I * (1 / 2) * (k + 1 / 2) / x) + k * (-(2 * π * I)) + -(π * I) := by
    field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg (2 * π * I),
    Complex.exp_two_pi_mul_I, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]
  have hs : ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 + x - 1 / 2 - i) =
      n27_Qp x (1 / 2) * ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [n27_h_gam_shift hx]; ring
  rw [hs]
  norm_num
  ring

/-- `μ(½ + x) = −Q^{1/2}·μ(½) + Q^{3/8}` ((M2) of v55). -/
theorem n27_h_mu_halfx (hx : x.im < 0) :
    n27_mu x (1 / 2 + x) = -(n27_Qp x (1 / 2) * n27_mu x (1 / 2)) + n27_Qp x (3 / 8) := by
  rw [n27_mu_add_x hx, n27_h_exp_neg_pi_I, show -(π * I * (1 / 2)) = -(π * I * (1 / 2)) from rfl,
    n27_h_exp_quarter]
  linear_combination (-n27_Qp x (3 / 8)) * I_mul_I

/-- `μ(x) = Q^{1/2}·μ(0) + i·Q^{3/8}` ((M2) of v55). -/
theorem n27_h_mu_x (hx : x.im < 0) :
    n27_mu x x = n27_Qp x (1 / 2) * n27_mu x 0 + I * n27_Qp x (3 / 8) := by
  have h := n27_mu_add_x hx 0
  simp only [zero_add, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h
  exact h


/-! ### The objects of Lemma P41 and the reduced forms at the two points -/

/-- `r₀ = 1/(P; P²)∞` (v55, v73). -/
def n27_h_r0 (x : ℂ) : ℂ := ((n27_P x; n27_P x ^ 2)_∞)⁻¹

/-- `C = C(½)` (v73 Lemma P41): `C[ρ](½)` with `ρ_k = ρ_k(1)` of v55. -/
def n27_h_C (x : ℂ) : ℂ := n27_Cof x (n27_rho x 1) (1 / 2)

/-- `C″ = C″(½)` (v73 Lemma P41). -/
def n27_h_C2 (x : ℂ) : ℂ := n27_Cof x (n27_rho2 x) (1 / 2)

/-- `E(½)` (v73 Lemma P41). -/
def n27_h_E (x : ℂ) : ℂ := n27_Eof x (n27_rho x 1) (1 / 2)

/-- `E″(½)` (v73 Lemma P41). -/
def n27_h_E2 (x : ℂ) : ℂ := n27_Eof x (n27_rho2 x) (1 / 2)

/-- `𝒜 = r₀μ(½) + ½γ(0)C + E(½)` (v73 Lemma P41). -/
def n27_h_A (x : ℂ) : ℂ :=
  n27_h_r0 x * n27_mu x (1 / 2) + 1 / 2 * n27_gam x 0 * n27_h_C x + n27_h_E x

/-- `𝒜″ = ½γ(0)C″ + E″(½)` (v73 Lemma P41). -/
def n27_h_A2 (x : ℂ) : ℂ := 1 / 2 * n27_gam x 0 * n27_h_C2 x + n27_h_E2 x

lemma n27_h_rhat (x a : ℂ) : n27_rhat x 0 a = n27_h_r0 x := by
  simp [n27_rhat, n27_h_r0]

lemma n27_h_w_one (x : ℂ) : cexp (2 * π * I * 0 / x) = 1 := by simp

/-- Theorem 37 at `a = ½`, the braces: `𝒜ν₀ − r₀Q^{−1/8}Ψ₀ + i·C·Q^{−1/8}Υ₀`. -/
theorem n27_h_T38_half (hx : x.im < 0) :
    n27_T38 x 0 (1 / 2) = n27_h_A x * V76C.cnu (n27_Q x) 0 -
      n27_h_r0 x * n27_Qp x (-(1 / 8)) * T5.cPsi (n27_Q x) 0 +
      I * n27_h_C x * n27_Qp x (-(1 / 8)) * V76C.cUps (n27_Q x) 0 := by
  rw [n27_T38, n27_h_w_one, n27_h_rhat, add_zero, sub_self, n27_h_NQ_half, n27_h_Q0_half,
    n27_h_Q1_half, n27_mu_zero hx, n27_h_A]
  rw [← n27_h_C, ← n27_h_E]
  ring

/-- Theorem 37 at `a = ½ + x`, the braces: `−Q^{1/2}𝒜ν₁ + r₀Q^{3/8}Ψ₁ − i·C·Q^{3/8}Υ₁`. -/
theorem n27_h_T38_halfx (hx : x.im < 0) :
    n27_T38 x 0 (1 / 2 + x) = -(n27_Qp x (1 / 2) * n27_h_A x * V76C.cnu (n27_Q x) 1) +
      n27_h_r0 x * n27_Qp x (3 / 8) * T5.cPsi (n27_Q x) 1 -
      I * n27_h_C x * n27_Qp x (3 / 8) * V76C.cUps (n27_Q x) 1 := by
  rw [n27_T38, n27_h_w_one, n27_h_rhat, add_zero, show (1 / 2 + x - 1 / 2 : ℂ) = x by ring,
    n27_h_NQ_halfx, n27_h_Q0_halfx hx, n27_h_Q1_halfx hx, n27_h_Cof_shift hx,
    n27_h_Eof_shift hx, n27_h_mu_halfx hx, n27_h_mu_x hx, n27_mu_zero hx, n27_h_A]
  rw [← n27_h_C, ← n27_h_E]
  ring

/-- Theorem 37 (formula for `I`) at `a = ½`, the braces: `𝒜″ν₀ + i·C″·Q^{−1/8}Υ₀`. -/
theorem n27_h_T37I_half (hx : x.im < 0) :
    n27_T37I x (1 / 2) = n27_h_A2 x * V76C.cnu (n27_Q x) 0 +
      I * n27_h_C2 x * n27_Qp x (-(1 / 8)) * V76C.cUps (n27_Q x) 0 := by
  rw [n27_T37I, sub_self, n27_h_NQ_half, n27_h_Q1_half, n27_mu_zero hx, n27_h_A2]
  rw [← n27_h_C2, ← n27_h_E2]
  ring

/-- Theorem 37 (formula for `I`) at `a = ½ + x`, the braces: `−Q^{1/2}𝒜″ν₁ − i·C″·Q^{3/8}Υ₁`. -/
theorem n27_h_T37I_halfx (hx : x.im < 0) :
    n27_T37I x (1 / 2 + x) = -(n27_Qp x (1 / 2) * n27_h_A2 x * V76C.cnu (n27_Q x) 1) -
      I * n27_h_C2 x * n27_Qp x (3 / 8) * V76C.cUps (n27_Q x) 1 := by
  rw [n27_T37I, show (1 / 2 + x - 1 / 2 : ℂ) = x by ring, n27_h_NQ_halfx, n27_h_Q1_halfx hx,
    n27_h_Cof_shift hx, n27_h_Eof_shift hx, n27_h_mu_x hx, n27_mu_zero hx, n27_h_A2]
  rw [← n27_h_C2, ← n27_h_E2]
  ring

end MockTheta.N27
