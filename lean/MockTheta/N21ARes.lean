module

public import MockTheta.N21Defs
public import QSeries.Analytic.EulerSwap
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v12 Theorem A: the values of `g_u` at the poles of the kernel, and the series `F`, `F̌`

Notation of `MockTheta.N21Defs`. The kernel `1/(1 + e^{2πy/b})` has its poles at
`y_n = ib(n + ½)`, `n ∈ ℤ` (`z9_pt x (n + ½) 0`). There `D(y_n) = (p; p²)_∞`, and

* for `n ≥ 0`: `N(y_n) = (−q^{n+1}; q)_∞ = (−q; q)_∞/(−q; q)_n`, so
  `g_u(y_n) = q^{1/8}e^{πiub}·((p; p²)_∞/(−q; q)_∞)·q^{n(n+1)/2}e^{2πiubn}(−q; q)_n`
  (`n21_a_g_pole_up`), the terms of `F(e^{2πiub})`;
* for `n = −(j + 1)`, `j ≥ 0`: `N(y_n) = (−q^{−j}; q)_∞ = 2q^{−j(j+1)/2}(−q; q)_j(−q; q)_∞`, so
  `g_u(y_n) = q^{1/8}e^{−πiub}·((p; p²)_∞/(2(−q; q)_∞))·q^{j²+j}e^{−2πiubj}/(−q; q)_j`
  (`n21_a_g_pole_down`), the terms of `F̌(e^{−2πiub})`.

The series `F(z) = Σ q^{n(n+1)/2}zⁿ(−q; q)_n` and `F̌(v) = Σ q^{n²+n}vⁿ/(−q; q)_n` converge
absolutely for `|q| < 1` and all `z`, `v` (`n21_a_summable_F`, `n21_a_summable_Fc`).
-/

@[expose] public section

open Complex Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular QSeries.Analytic

variable {x : ℂ}

/-! ### Basic facts -/

/-- `p² = q̃`. -/
lemma n21_a_p_sq (x : ℂ) : n21_p x ^ 2 = z9_Qt x := by
  rw [n21_p, qOf, z9_Qt, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma n21_a_norm_p_lt_one (hx : 0 < x.im) : ‖n21_p x‖ < 1 := by
  refine norm_qOf_lt_one ?_
  have h := z9_im_neg_inv hx
  rw [Complex.div_ofNat_im]
  linarith

/-- `g_u = e^{−πiy² + 2πuy}·D/N`. -/
lemma n21_a_g_eq (x u y : ℂ) :
    n21_g x u y = cexp (-(π * I * y ^ 2) + 2 * π * u * y) * z9_D x y / z9_N x y := by
  rw [n21_g, z9_Phi, div_div_eq_mul_div]

lemma n21_a_Q_eq (x : ℂ) : z9_Q x = qOf x := rfl

/-- `(−q; q)_n ≠ 0`. -/
lemma n21_a_negq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (-q; q)_n ≠ 0 := by
  intro h
  have h1 := norm_qPochhammer_ge_of_norm_le hq (a := -q) (by rw [norm_neg]) n
  have h2 := qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n
  have h3 := qPochhammerInf_norm_pos hq
  rw [h, norm_zero] at h1
  linarith

/-- `(−q; q)_∞ ≠ 0`. -/
lemma n21_a_negq_inf_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : (-q; q)_∞ ≠ 0 := by
  intro h
  have h1 := norm_qPochhammerInf_ge_of_norm_le hq (a := -q) (by rw [norm_neg])
  have h3 := qPochhammerInf_norm_pos hq
  rw [h, norm_zero] at h1
  linarith

lemma n21_a_two_choose (j : ℕ) : (j + 1).choose 2 + (j + 1).choose 2 = j ^ 2 + j := by
  have h : (((j + 1).choose 2 + (j + 1).choose 2 : ℕ) : ℚ) = ((j ^ 2 + j : ℕ) : ℚ) := by
    push_cast
    rw [Nat.cast_choose_two]
    push_cast; ring
  exact_mod_cast h

lemma n21_a_half_eq_choose (n : ℕ) : n * (n + 1) / 2 = (n + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-! ### `D` and `N` at the poles of the kernel -/

/-- `−p·e^{2πy/b} = p` at `y = ib(M + ½)`, `M ∈ ℤ`. -/
lemma n21_a_aD_pole (hx : 0 < x.im) (k : ℤ) :
    z9_aD x (z9_pt x (k + 1 / 2) 0) = n21_p x := by
  have h := z9_aD_mul_pow hx (k + 1 / 2) 0 0
  rw [pow_zero, mul_one] at h
  rw [h, n21_p, qOf, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k + 1, ?_⟩
  have hx0 := z9_ne_zero hx
  push_cast
  field_simp
  ring

/-- `D(y_n) = (p; p²)_∞`. -/
lemma n21_a_D_pole (hx : 0 < x.im) (k : ℤ) :
    z9_D x (z9_pt x (k + 1 / 2) 0) = (n21_p x; n21_p x ^ 2)_∞ := by
  rw [z9_D, n21_a_aD_pole hx, n21_a_p_sq]

/-- `−q^{1/2}e^{2πby} = −q^{n+1}` at `y = ib(n + ½)`. -/
lemma n21_a_aN_pole_up (hx : 0 < x.im) (n : ℕ) :
    z9_aN x (z9_pt x (n + 1 / 2) 0) = -qOf x * qOf x ^ n := by
  rw [z9_aN_pt hx, qOf, ← Complex.exp_nat_mul,
    show -cexp (2 * π * I * x) = cexp (π * I) * cexp (2 * π * I * x) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `−q^{1/2}e^{2πby} = −q^{−j}` at `y = −ib(j + ½)`. -/
lemma n21_a_aN_pole_down (hx : 0 < x.im) (j : ℕ) :
    z9_aN x (z9_pt x (-(j + 1 / 2)) 0) = -(qOf x ^ j)⁻¹ := by
  rw [z9_aN_pt hx, qOf, ← Complex.exp_nat_mul, ← Complex.exp_neg,
    show -cexp (-(j * (2 * π * I * x))) = cexp (π * I) * cexp (-(j * (2 * π * I * x))) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `(−q; q)_∞ = (−q; q)_n·N(y_n)`, `n ≥ 0`. -/
lemma n21_a_N_pole_up (hx : 0 < x.im) (n : ℕ) :
    (-qOf x; qOf x)_∞ = (-qOf x; qOf x)_n * z9_N x (z9_pt x (n + 1 / 2) 0) := by
  rw [z9_N, n21_a_aN_pole_up hx, n21_a_Q_eq,
    ← qPochhammerInf_eq_qPochhammer_mul _ (norm_qOf_lt_one hx) n]

/-- `(−q^{−j}; q)_{j+1}·q^{j(j+1)/2} = 2(−q; q)_j`. -/
lemma n21_a_qPochhammer_neg_inv {q : ℂ} (hq0 : q ≠ 0) (j : ℕ) :
    (-(q ^ j)⁻¹; q)_(j + 1) * q ^ (j + 1).choose 2 = 2 * (-q; q)_j := by
  induction j with
  | zero => simp [qPochhammer]; norm_num
  | succ j ih =>
    have hq : q ^ j ≠ 0 := pow_ne_zero _ hq0
    have e1 : -(q ^ (j + 1))⁻¹ * q = -(q ^ j)⁻¹ := by
      rw [pow_succ]; field_simp
    have e2 : (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) := by
      rw [Nat.choose_succ_succ' (j + 1) 1, Nat.choose_one_right, add_comm]
    rw [qPochhammer_succ (a := -(q ^ (j + 1))⁻¹) (n := j + 1), e1, e2, pow_add,
      qPochhammer_succ' (a := -q) (n := j)]
    have e3 : (1 - -(q ^ (j + 1))⁻¹) * q ^ (j + 1) = 1 - -q * q ^ j := by
      have : q ^ (j + 1) ≠ 0 := pow_ne_zero _ hq0
      field_simp; ring
    linear_combination (1 - -q * q ^ j) * ih + (-(q ^ j)⁻¹; q)_(j + 1) *
      q ^ (j + 1).choose 2 * e3

/-- `N(y_{−(j+1)})·q^{j(j+1)/2} = 2(−q; q)_j(−q; q)_∞`. -/
lemma n21_a_N_pole_down (hx : 0 < x.im) (j : ℕ) :
    z9_N x (z9_pt x (-(j + 1 / 2)) 0) * qOf x ^ (j + 1).choose 2 =
      2 * (-qOf x; qOf x)_j * (-qOf x; qOf x)_∞ := by
  have hq0 : qOf x ≠ 0 := exp_ne_zero _
  have e : -(qOf x ^ j)⁻¹ * qOf x ^ (j + 1) = -qOf x := by
    have : qOf x ^ j ≠ 0 := pow_ne_zero _ hq0
    rw [pow_succ]; field_simp
  rw [z9_N, n21_a_aN_pole_down hx, n21_a_Q_eq,
    qPochhammerInf_eq_qPochhammer_mul _ (norm_qOf_lt_one hx) (j + 1), e,
    ← n21_a_qPochhammer_neg_inv hq0 j]
  ring

/-! ### The exponential factor at the poles -/

lemma n21_a_exp_pole_up (hx : 0 < x.im) (u : ℂ) (n : ℕ) :
    cexp (-(π * I * z9_pt x (n + 1 / 2) 0 ^ 2) + 2 * π * u * z9_pt x (n + 1 / 2) 0) =
      qOf (x / 8) * cexp (π * I * u * z9_b x) *
        (qOf x ^ (n * (n + 1) / 2) * cexp (2 * π * I * u * z9_b x) ^ n) := by
  have h2 := z9_b_sq hx
  have hk : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = n * (n + 1) := by
    have := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
    exact_mod_cast this
  simp only [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [z9_pt]
  push_cast
  linear_combination (-(π * I * (n + 1 / 2) ^ 2 * z9_b x ^ 2)) * I_sq +
    (π * I * (n + 1 / 2) ^ 2) * h2 - (π * I * x) * hk

lemma n21_a_exp_pole_down (hx : 0 < x.im) (u : ℂ) (j : ℕ) :
    cexp (-(π * I * z9_pt x (-(j + 1 / 2)) 0 ^ 2) + 2 * π * u * z9_pt x (-(j + 1 / 2)) 0) =
      qOf (x / 8) * cexp (-(π * I * u * z9_b x)) *
        (qOf x ^ (j + 1).choose 2 * cexp (-(2 * π * I * u * z9_b x)) ^ j) := by
  have h2 := z9_b_sq hx
  simp only [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [z9_pt]
  rw [Nat.cast_choose_two]
  push_cast
  linear_combination (-(π * I * (j + 1 / 2) ^ 2 * z9_b x ^ 2)) * I_sq +
    (π * I * (j + 1 / 2) ^ 2) * h2

/-! ### `g_u` at the poles of the kernel -/

/-- `g_u` at the kernel pole `y_n = ib(n + ½)`, `n ≥ 0`: the term `n` of `F(e^{2πiub})`. -/
theorem n21_a_g_pole_up (hx : 0 < x.im) (u : ℂ) (n : ℕ) :
    n21_g x u (z9_pt x (n + 1 / 2) 0) = qOf (x / 8) * cexp (π * I * u * z9_b x) *
      ((n21_p x; n21_p x ^ 2)_∞ / (-qOf x; qOf x)_∞) *
      (qOf x ^ (n * (n + 1) / 2) * cexp (2 * π * I * u * z9_b x) ^ n * (-qOf x; qOf x)_n) := by
  have hq := norm_qOf_lt_one hx
  have hD := n21_a_D_pole hx (n : ℤ)
  rw [Int.cast_natCast] at hD
  have hN := n21_a_N_pole_up hx n
  have hPn := n21_a_negq_ne_zero hq n
  have hNne : z9_N x (z9_pt x (n + 1 / 2) 0) ≠ 0 := fun h0 ↦
    n21_a_negq_inf_ne_zero hq (by rw [hN, h0, mul_zero])
  rw [n21_a_g_eq, n21_a_exp_pole_up hx, hD, hN]
  field_simp

/-- `g_u` at the kernel pole `y_{−(j+1)} = −ib(j + ½)`, `j ≥ 0`: the term `j` of
`F̌(e^{−2πiub})`. -/
theorem n21_a_g_pole_down (hx : 0 < x.im) (u : ℂ) (j : ℕ) :
    n21_g x u (z9_pt x (-(j + 1 / 2)) 0) = qOf (x / 8) * cexp (-(π * I * u * z9_b x)) *
      ((n21_p x; n21_p x ^ 2)_∞ / (2 * (-qOf x; qOf x)_∞)) *
      (qOf x ^ (j ^ 2 + j) * cexp (-(2 * π * I * u * z9_b x)) ^ j / (-qOf x; qOf x)_j) := by
  have hq := norm_qOf_lt_one hx
  have hq0 : qOf x ≠ 0 := exp_ne_zero _
  have hD := n21_a_D_pole hx (-(j + 1) : ℤ)
  rw [show (((-(j + 1) : ℤ) : ℝ) + 1 / 2) = -((j : ℝ) + 1 / 2) by push_cast; ring] at hD
  have hN := n21_a_N_pole_down hx j
  have hPj := n21_a_negq_ne_zero hq j
  have hPi := n21_a_negq_inf_ne_zero hq
  have hc : qOf x ^ (j + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
  have hNv : z9_N x (z9_pt x (-(j + 1 / 2)) 0) =
      2 * (-qOf x; qOf x)_j * (-qOf x; qOf x)_∞ / qOf x ^ (j + 1).choose 2 :=
    eq_div_of_mul_eq hc hN
  rw [n21_a_g_eq, n21_a_exp_pole_down hx, hD, ← n21_a_two_choose, pow_add, hNv]
  field_simp

/-! ### Convergence of `F` and `F̌` -/

/-- `F(z) = Σ q^{n(n+1)/2}zⁿ(−q; q)_n` converges absolutely for `|q| < 1`. -/
theorem n21_a_summable_F {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * z ^ n * (-q; q)_n := by
  have hs := (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq (‖q‖ * ‖z‖)).mul_right
    (Real.exp (‖q‖ / (1 - ‖q‖)))
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  have h1 := norm_qPochhammer_le (-q) hq n
  rw [norm_neg] at h1
  rw [norm_mul, norm_mul, norm_pow, norm_pow, n21_a_half_eq_choose, choose_two_succ', pow_add,
    mul_pow]
  calc ‖q‖ ^ n.choose 2 * ‖q‖ ^ n * ‖z‖ ^ n * ‖(-q; q)_n‖
      ≤ ‖q‖ ^ n.choose 2 * ‖q‖ ^ n * ‖z‖ ^ n * Real.exp (‖q‖ / (1 - ‖q‖)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- `F̌(v) = Σ q^{n²+n}vⁿ/(−q; q)_n` converges absolutely for `|q| < 1`. -/
theorem n21_a_summable_Fc {q : ℂ} (hq : ‖q‖ < 1) (v : ℂ) :
    Summable fun n : ℕ ↦ q ^ (n ^ 2 + n) * v ^ n / (-q; q)_n := by
  have hP := qPochhammerInf_norm_pos hq
  have hs := (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq (‖q‖ * ‖v‖)).div_const
    (qPochhammerInf ‖q‖ ‖q‖)
  refine Summable.of_norm_bounded hs fun n ↦ ?_
  have h1 := norm_qPochhammer_ge_of_norm_le hq (a := -q) (by rw [norm_neg]) n
  have h2 := qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n
  have h3 : ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ (n.choose 2 + n) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (Nat.add_le_add_right (Nat.choose_le_pow n 2) n)
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  calc ‖q‖ ^ (n ^ 2 + n) * ‖v‖ ^ n / ‖(-q; q)_n‖
      ≤ ‖q‖ ^ (n.choose 2 + n) * ‖v‖ ^ n / qPochhammerInf ‖q‖ ‖q‖ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h3 (by positivity)) hP
          (h2.trans h1)
    _ = _ := by rw [pow_add, mul_pow]; ring

end MockTheta.N21
