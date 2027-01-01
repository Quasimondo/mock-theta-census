module

public import MockTheta.N27H1
public import MockTheta.N20I2a
public import MockTheta.N18T80
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# Lemma P41 (iii) of v73: the `P`-side values and the eta laws at the modulus `x`

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, `Π = (P; P²)∞`:

* `n27_h_cc`: `−i·c = (ix)^{−1/2}` (`c = n27_cc x`, principal powers);
* the laws of `η` at `τ = −x` (`QSeries.Modular.qPochhammerInf_self_dual`,
  `qPochhammerInf_neg_self_dual`): `(P²; P²)∞ = (ix)^{1/2}P^{−1/12}Q^{1/24}(Q; Q)∞`
  (`n27_h_eta3`) and `Π = √2·P^{1/24}Q^{1/24}(−Q; Q)∞` (`n27_h_eta1`, v72 §1);
* the five values of Lemma P41 (iii): `P₀b·r₀ = Q^{1/8}/(2(−Q; Q)∞)` (`n27_h_P0b_r0`),
  `C = −P^{−1/4}𝔱(−P)/(P; P)∞` (`n27_h_C_eq`, Theorem 42 of v60 as `n20_frt_eq`),
  `C″ = P^{−1/4}A₁(−P)/(P; P)∞` (`n27_h_C2_eq`, (P) of v60 as `n20_P_A1`),
  `½γ(0)C + E(½) = ½(ix)^{−1/2}P^{−1/4}·Π·Δ(−P)` (`n27_h_CE_eq`; `Δ(−P)` of v61/v64 at `t = −P`
  is `n18_Delta (n27_P x)` in the base `p = P`), and
  `𝒜″ = ½(ix)^{−1/2}P^{−1/4}·Π·B₁(−P)` (`n27_h_A2_eq`, Theorem 43 of v60 as `n20_N0_eq`).
  The series of `C`, `S[θ]`, `C″` and `N₀[θ_j]` converge (`n20a_hasSum_frt`, `n18_stepB`,
  `n20a_hasSum_A1`, `n27_h_summable_N0`), so `E(½)`, `E″(½)` may be combined termwise with
  `C`, `C″`.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open Finset QSeries.Analytic QSeries.Identities QSeries.AppellLerch QSeries.Modular
  MockTheta.N14 MockTheta.N18 MockTheta.N20

variable {x : ℂ}

lemma n27_h_b_ne (hx : x.im < 0) : n27_b x ≠ 0 := by
  have hx0 := n27_x_ne_zero hx
  refine inv_ne_zero (Z9.z9_b_ne_zero ?_)
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr hx) (Complex.normSq_pos.mpr hx0)

lemma n27_h_P0b (hx : x.im < 0) :
    n27_P0 x * n27_b x = ((√2 : ℝ) : ℂ)⁻¹ * n27_Qp x (1 / 6) * n27_Pp x (1 / 24) := by
  have hb := n27_h_b_ne hx
  rw [n27_P0]
  field_simp

/-- `−i·c = (ix)^{−1/2}` for `Im x < 0`, `c = e^{πi/4}x^{−1/2}`. -/
lemma n27_h_cc (hx : x.im < 0) : -I * n27_cc x = (I * x) ^ (-(1 / 2) : ℂ) := by
  have ha : x.arg < 0 := Complex.arg_neg_iff.mpr hx
  have hb := Complex.neg_pi_lt_arg x
  have h : I.arg + x.arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_I]; constructor <;> linarith [Real.pi_pos]
  rw [Complex.mul_cpow h, n27_cc, Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
  have e : -I = cexp (-(π * I / 2)) := by
    rw [Complex.exp_neg, show π * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]; simp
  rw [e, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma n27_h_g_mul (hx : x.im < 0) : (I * x) ^ (-(1 / 2) : ℂ) * (I * x) ^ (1 / 2 : ℂ) = 1 := by
  have h0 : I * x ≠ 0 := mul_ne_zero I_ne_zero (n27_x_ne_zero hx)
  rw [Complex.cpow_neg,
    inv_mul_cancel₀ ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr h0)]

lemma n27_h_negx_im (hx : x.im < 0) : 0 < (-x).im := by simpa using hx

/-- `(P²; P²)∞ = (ix)^{1/2}·P^{−1/12}·Q^{1/24}·(Q; Q)∞` (`η(−1/τ) = (−iτ)^{1/2}η(τ)` at
`τ = −x`). -/
theorem n27_h_eta3 (hx : x.im < 0) :
    (n27_P x ^ 2; n27_P x ^ 2)_∞ =
      (I * x) ^ (1 / 2 : ℂ) * n27_Pp x (-(1 / 12)) * n27_Qp x (1 / 24) * (n27_Q x; n27_Q x)_∞ := by
  have hx0 := n27_x_ne_zero hx
  have h := qPochhammerInf_self_dual (n27_h_negx_im hx)
  have e1 : qOf (-1 / -x) = n27_P x ^ 2 := by
    rw [qOf, n27_P, ← Complex.exp_nat_mul]; congr 1; field_simp; norm_num
  have e2 : qOf (-1 / -x / 24) = n27_Pp x (1 / 12) := by
    rw [qOf, n27_Pp]; congr 1; field_simp; ring
  have e3 : qOf (-x / 24) = n27_Qp x (1 / 24) := by rw [qOf, n27_Qp]; congr 1; ring
  have e4 : qOf (-x) = n27_Q x := by rw [qOf, n27_Q]; congr 1; ring
  rw [e1, e2, e3, e4, show -I * -x = I * x by ring] at h
  have hP : n27_Pp x (-(1 / 12)) * n27_Pp x (1 / 12) = 1 := by
    rw [n27_h_Pp_add]; simp [n27_Pp]
  linear_combination n27_Pp x (-(1 / 12)) * h - (n27_P x ^ 2; n27_P x ^ 2)_∞ * hP

/-- `(P; P²)∞ = √2·P^{1/24}·Q^{1/24}·(−Q; Q)∞` (Weber, v72 §1). -/
theorem n27_h_eta1 (hx : x.im < 0) :
    (n27_P x; n27_P x ^ 2)_∞ =
      ((√2 : ℝ) : ℂ) * n27_Pp x (1 / 24) * n27_Qp x (1 / 24) * (-n27_Q x; n27_Q x)_∞ := by
  have hx0 := n27_x_ne_zero hx
  have h := qPochhammerInf_neg_self_dual (n27_h_negx_im hx)
  have e1 : qOf (-1 / -x / 2) = n27_P x := by
    rw [qOf, n27_P]; congr 1; field_simp
  have e2 : qOf (1 / -x / 48) = n27_Pp x (-(1 / 24)) := by
    rw [qOf, n27_Pp]; congr 1; field_simp; ring
  have e3 : qOf (-(-x) / 24) = n27_Qp x (-(1 / 24)) := by rw [qOf, n27_Qp]; congr 1; ring
  have e4 : qOf (-x) = n27_Q x := by rw [qOf, n27_Q]; congr 1; ring
  rw [e1, e2, e3, e4] at h
  have hP : n27_Pp x (1 / 24) * n27_Pp x (-(1 / 24)) = 1 := by
    rw [n27_h_Pp_add]; simp [n27_Pp]
  have hQ : n27_Qp x (1 / 24) * n27_Qp x (-(1 / 24)) = 1 := by
    rw [n27_h_Qp_add]; simp [n27_Qp]
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  rw [h]
  calc (n27_P x; n27_P x ^ 2)_∞ = (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)⁻¹) *
        (n27_Pp x (1 / 24) * n27_Pp x (-(1 / 24))) * (n27_Qp x (1 / 24) * n27_Qp x (-(1 / 24))) *
          (n27_P x; n27_P x ^ 2)_∞ := by rw [mul_inv_cancel₀ hr, hP, hQ]; ring
    _ = _ := by ring


/-! ### The `P`-series of Lemma P41 (iii) -/

lemma n27_h_Pfac (x : ℂ) (k : ℕ) :
    n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) =
      n27_Pp x (-(1 / 4)) * n27_P x ^ (k ^ 2) := by
  rw [show cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) = n27_Pp x (-(k + 1 / 2)) by
    rw [n27_Pp]; congr 1; ring, ← n27_h_Pp_nat, n27_h_Pp_add, n27_h_Pp_add]
  congr 1
  push_cast
  ring

lemma n27_h_Pi_ne (hx : x.im < 0) : (n27_P x; n27_P x ^ 2)_∞ ≠ 0 := by
  have h := n18_Pi_ne_zero (t := -n27_P x) (by rw [norm_neg]; exact n27_h_normP hx)
  rwa [neg_neg, neg_sq] at h

lemma n27_h_P2_ne (hx : x.im < 0) : (n27_P x ^ 2; n27_P x ^ 2)_∞ ≠ 0 :=
  QSeries.Analytic.qPochhammerInf_self_ne_zero (n18_norm_sq_lt (n27_h_normP hx))

lemma n27_h_PP (hx : x.im < 0) :
    (n27_P x; n27_P x)_∞ = (n27_P x; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_∞ := by
  rw [qPochhammerInf_split_sq _ (n27_h_normP hx), ← pow_two]

/-- The terms of `C`: `(−1)ᵏρ_kP^{(k+½)²}e^{−πi(k+½)/x}`. -/
lemma n27_h_C_term (x : ℂ) (k : ℕ) :
    (-1) ^ k * n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) =
      -(n27_Pp x (-(1 / 4)) * n27_P x / (n27_P x ^ 2; n27_P x ^ 2)_∞) *
        (n27_P x ^ (2 * k ^ 2 + 3 * k) /
          ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1)))) := by
  rw [mul_assoc _ (n27_Pp x _), n27_h_Pfac, n27_rho]
  have e : (-1 : ℂ) ^ k * (-1) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have e2 : n27_P x ^ (k ^ 2 + 3 * k + 1) * n27_P x ^ (k ^ 2) =
      n27_P x * n27_P x ^ (2 * k ^ 2 + 3 * k) := by rw [← pow_add, ← pow_succ']; ring_nf
  set c := n27_Pp x (-(1 / 4))
  simp only [one_mul, div_eq_mul_inv, mul_inv]
  set A := ((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹
  set B := ((n27_P x ^ 2; n27_P x ^ 2)_k)⁻¹
  set D := (1 - n27_P x ^ (2 * k + 1))⁻¹
  linear_combination (c * n27_P x ^ (k ^ 2 + 3 * k + 1) * n27_P x ^ (k ^ 2) *
    A * B * D) * e - (c * A * B * D) * e2

/-- **Lemma P41 (iii)**, second value: `C = −P^{−1/4}𝔱(−P)/(P; P)∞` (Theorem 42 of v60). -/
theorem n27_h_C_eq (hx : x.im < 0) :
    n27_h_C x = -(n27_Pp x (-(1 / 4)) * n20_frt (-n27_P x) / (n27_P x; n27_P x)_∞) := by
  have hP0 := n27_h_P_ne x
  have hP := n27_h_normP hx
  have hf := n20_frt_eq (t := -n27_P x) (neg_ne_zero.mpr hP0) (by rwa [norm_neg])
  simp only [neg_neg, neg_sq] at hf
  have hD : n20_D (-n27_P x) = ∑' k : ℕ, n27_P x ^ (2 * k ^ 2 + 3 * k) /
      ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1))) := by
    rw [n20_D]; simp only [neg_neg, neg_sq]
  rw [n27_h_C, n27_Cof]
  simp only [n27_h_C_term]
  rw [tsum_mul_left, ← hD, hf, n27_h_PP hx]
  have := n27_h_Pi_ne hx
  have := n27_h_P2_ne hx
  field_simp


/-- The terms of `C″`: `(−1)ᵏρ″_kP^{(k+½)²}e^{−πi(k+½)/x}`. -/
lemma n27_h_C2_term (x : ℂ) (k : ℕ) :
    (-1) ^ k * n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) =
      n27_Pp x (-(1 / 4)) / (n27_P x ^ 2; n27_P x ^ 2)_∞ *
        (n27_P x ^ (2 * k ^ 2 + k) / (n27_P x ^ 2; n27_P x ^ 2)_k) := by
  rw [mul_assoc _ (n27_Pp x _), n27_h_Pfac, n27_rho2]
  have e : (-1 : ℂ) ^ k * (-1) ^ k = 1 := n27_h_sq_sign k
  have e2 : n27_P x ^ (k ^ 2 + k) * n27_P x ^ (k ^ 2) = n27_P x ^ (2 * k ^ 2 + k) := by
    rw [← pow_add]; ring_nf
  set c := n27_Pp x (-(1 / 4))
  simp only [div_eq_mul_inv, mul_inv]
  set A := ((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹
  set B := ((n27_P x ^ 2; n27_P x ^ 2)_k)⁻¹
  linear_combination (c * n27_P x ^ (k ^ 2 + k) * n27_P x ^ (k ^ 2) * A * B) * e +
    (c * A * B) * e2

/-- `𝔑(P) = Σ_j P^{2j²+j}/(P²; P²)_j` in the variable `t = −P`. -/
lemma n27_h_nu_P (x : ℂ) :
    n20_nu (n27_P x ^ 2) (-n27_P x) 0 =
      ∑' j : ℕ, n27_P x ^ (2 * j ^ 2 + j) / (n27_P x ^ 2; n27_P x ^ 2)_j := by
  rw [n20_nu]
  refine tsum_congr fun j ↦ ?_
  rw [neg_neg, show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, ← pow_mul, ← pow_add]
  congr 2
  ring

/-- **Lemma P41 (iii)**, third value: `C″ = P^{−1/4}A₁(−P)/(P; P)∞` ((P) of v60). -/
theorem n27_h_C2_eq (hx : x.im < 0) :
    n27_h_C2 x = n27_Pp x (-(1 / 4)) * n20_A1 (-n27_P x) / (n27_P x; n27_P x)_∞ := by
  have hP0 := n27_h_P_ne x
  have hP := n27_h_normP hx
  have hA := n20_P_A1 (t := -n27_P x) (neg_ne_zero.mpr hP0) (by rwa [norm_neg])
  simp only [neg_neg, neg_sq] at hA
  rw [n27_h_C2, n27_Cof]
  simp only [n27_h_C2_term]
  rw [tsum_mul_left, ← n27_h_nu_P, hA, n27_h_PP hx]
  have := n27_h_Pi_ne hx
  have := n27_h_P2_ne hx
  field_simp

/-- `γ(0) = (ix)^{−1/2}`. -/
lemma n27_h_gam_zero (x : ℂ) : n27_gam x 0 = (I * x) ^ (-(1 / 2) : ℂ) := by
  simp [n27_gam]

/-- `Σ_{i=1}^{k} (−1)^{k+i}γ(−i) = (ix)^{−1/2}·(−1)ᵏ·(θ_k − 1)/2`, `θ_k` in the base `P`. -/
lemma n27_h_gam_sum (x : ℂ) (k : ℕ) :
    ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) =
      (I * x) ^ (-(1 / 2) : ℂ) * (-1) ^ k * (n14_theta (n27_P x) k - 1) / 2 := by
  rw [n14_theta_eq, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show k + 1 - 1 = k by omega]
  have e : ∀ n ∈ range k, (-1 : ℂ) ^ (k + (1 + n)) * n27_gam x (1 / 2 - 1 / 2 - ((1 + n : ℕ) : ℂ)) =
      -((I * x) ^ (-(1 / 2) : ℂ) * (-1) ^ k * ((-1) ^ n * (n27_P x ^ ((n + 1) ^ 2))⁻¹)) := by
    intro n _
    rw [n27_gam, show cexp (-(π * I * (1 / 2 - 1 / 2 - ((1 + n : ℕ) : ℂ)) ^ 2 / x)) =
      n27_Pp x (-(((n + 1) ^ 2 : ℕ) : ℂ)) by rw [n27_Pp]; congr 1; push_cast; ring,
      n27_h_Pp_neg, n27_h_Pp_nat, pow_add, pow_add]
    ring
  rw [sum_congr rfl e, sum_neg_distrib, ← mul_sum]
  ring


/-- The terms of `½γ(0)C + E(½)`. -/
lemma n27_h_CE_term (x : ℂ) (k : ℕ) :
    1 / 2 * n27_gam x 0 * ((-1) ^ k * n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x))) +
      n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) *
        ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) =
      -(1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) / (n27_P x ^ 2; n27_P x ^ 2)_∞) *
        (n27_P x ^ (2 * k ^ 2 + 3 * k + 1) * n14_theta (n27_P x) k /
          ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1)))) := by
  have hC := n27_h_C_term x k
  rw [n27_h_gam_sum, n27_h_gam_zero]
  have e : n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) =
      (-1) ^ k * ((-1) ^ k * n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x))) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, n27_h_sq_sign, one_mul]
  rw [e, hC]
  have := n27_h_sq_sign k
  set g := (I * x) ^ (-(1 / 2) : ℂ)
  set c := n27_Pp x (-(1 / 4))
  set th := n14_theta (n27_P x) k
  simp only [div_eq_mul_inv, mul_inv]
  set A := ((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹
  set B := ((n27_P x ^ 2; n27_P x ^ 2)_k)⁻¹
  set D := (1 - n27_P x ^ (2 * k + 1))⁻¹
  linear_combination (-(c * n27_P x * A * (n27_P x ^ (2 * k ^ 2 + 3 * k) * B * D)) * g *
    (th - 1) * 2⁻¹) * this

/-- **Lemma P41 (iii)**, fourth value: `½γ(0)C + E(½) = ½(ix)^{−1/2}P^{−1/4}·Π·Δ(−P)`,
`Π = (P; P²)∞`, `Δ(−P) = S[θ]/(Π(P²; P²)∞)` in the base `P` (`n18_Delta (n27_P x)`). -/
theorem n27_h_CE_eq (hx : x.im < 0) :
    1 / 2 * n27_gam x 0 * n27_h_C x + n27_h_E x =
      1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) * (n27_P x; n27_P x ^ 2)_∞ *
        n18_Delta (n27_P x) := by
  have hP0 := n27_h_P_ne x
  have hP := n27_h_normP hx
  set c : ℕ → ℂ := fun k ↦ (-1) ^ k * n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
    cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) with hc_def
  set e : ℕ → ℂ := fun k ↦ n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
    cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) *
      ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) with he_def
  set s : ℕ → ℂ := fun k ↦ n27_P x ^ (2 * k ^ 2 + 3 * k + 1) * n14_theta (n27_P x) k /
    ((n27_P x ^ 2; n27_P x ^ 2)_k * (1 - n27_P x ^ (2 * k + 1))) with hs_def
  set K := -(1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) /
    (n27_P x ^ 2; n27_P x ^ 2)_∞)
  have hcs : Summable c := by
    have h := ((n20a_hasSum_frt hP).summable.mul_left
      (-(n27_Pp x (-(1 / 4)) / (n27_P x ^ 2; n27_P x ^ 2)_∞)))
    refine h.congr fun k ↦ ?_
    rw [hc_def]
    dsimp only
    rw [n27_h_C_term, pow_succ]
    ring
  have hss : Summable s := (n18_stepB hP0 hP).1
  have hterm : ∀ k, 1 / 2 * n27_gam x 0 * c k + e k = K * s k := fun k ↦ n27_h_CE_term x k
  have hes : Summable e := by
    refine ((hss.mul_left K).sub (hcs.mul_left (1 / 2 * n27_gam x 0))).congr fun k ↦ ?_
    rw [← hterm k]; ring
  have h1 : n27_h_C x = ∑' k, c k := rfl
  have h2 : n27_h_E x = ∑' k, e k := rfl
  rw [h1, h2, ← tsum_mul_left, ← (hcs.mul_left _).tsum_add hes]
  simp only [hterm]
  rw [tsum_mul_left]
  have hS : ∑' k, s k = -n18_Stheta (n27_P x) := by rw [n18_Stheta, neg_neg]
  rw [hS, n18_Delta]
  have := n27_h_Pi_ne hx
  have := n27_h_P2_ne hx
  simp only [K]
  field_simp


/-- `|θ_j| ≤ (2j + 1)·|p|^{−j²}`. -/
lemma n27_h_norm_theta {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) (j : ℕ) :
    ‖n14_theta p j‖ ≤ (2 * j + 1) * (‖p‖ ^ (j ^ 2))⁻¹ := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  rw [n14_theta]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ n ∈ Icc (-(j : ℤ)) j, ‖(-1 : ℂ) ^ n * (p ^ (n.natAbs ^ 2))⁻¹‖ ≤
      (‖p‖ ^ (j ^ 2))⁻¹ := by
    intro n hn
    rw [mem_Icc] at hn
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_inv, norm_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_of_le_one hr.le hp.le ?_)
    have : n.natAbs ≤ j := by omega
    exact Nat.pow_le_pow_left this 2
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  gcongr
  rw [show (j : ℤ) + 1 - -(j : ℤ) = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast
  rfl

/-- The series `N₀[θ_j] = Σ_j p^{2j²+j}θ_j/(p²; p²)_j` converges. -/
lemma n27_h_summable_N0 {p : ℂ} (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    Summable fun j : ℕ ↦ p ^ (2 * j ^ 2 + j) * n14_theta p j / (p ^ 2; p ^ 2)_j := by
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hq2 : ‖p ^ 2‖ < 1 := n18_norm_sq_lt hp
  have hD := qPochhammerInf_norm_pos hq2
  set D := qPochhammerInf ‖p ^ 2‖ ‖p ^ 2‖
  have hg1 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 1 * ‖p‖ ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hr.le]; exact hp)
  have hg2 : Summable (fun j : ℕ ↦ ‖p‖ ^ j) := summable_geometric_of_lt_one hr.le hp
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (2 * ((j : ℝ) ^ 1 * ‖p‖ ^ j) + ‖p‖ ^ j) / D)
    (((hg1.mul_left 2).add hg2).div_const D) fun j ↦ ?_
  rw [norm_div, norm_mul, norm_pow]
  have h1 := n27_h_norm_theta hp0 hp j
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq2 j
  have h3 : ‖p‖ ^ (2 * j ^ 2 + j) * (‖p‖ ^ (j ^ 2))⁻¹ ≤ ‖p‖ ^ j := by
    rw [show 2 * j ^ 2 + j = j ^ 2 + (j ^ 2 + j) by ring, pow_add, mul_comm,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact pow_le_pow_of_le_one hr.le hp.le (by nlinarith)
  calc ‖p‖ ^ (2 * j ^ 2 + j) * ‖n14_theta p j‖ / ‖(p ^ 2; p ^ 2)_j‖
      ≤ ‖p‖ ^ (2 * j ^ 2 + j) * ((2 * j + 1) * (‖p‖ ^ (j ^ 2))⁻¹) / D := by gcongr
    _ = (2 * j + 1) * (‖p‖ ^ (2 * j ^ 2 + j) * (‖p‖ ^ (j ^ 2))⁻¹) / D := by ring
    _ ≤ (2 * j + 1) * ‖p‖ ^ j / D := by gcongr
    _ = _ := by ring

/-- The terms of `𝒜″ = ½γ(0)C″ + E″(½)`. -/
lemma n27_h_A2_term (x : ℂ) (k : ℕ) :
    1 / 2 * n27_gam x 0 * ((-1) ^ k * n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x))) +
      n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) *
        ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) =
      1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) / (n27_P x ^ 2; n27_P x ^ 2)_∞ *
        (n27_P x ^ (2 * k ^ 2 + k) * n14_theta (n27_P x) k / (n27_P x ^ 2; n27_P x ^ 2)_k) := by
  have hC := n27_h_C2_term x k
  rw [n27_h_gam_sum, n27_h_gam_zero]
  have e : n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) =
      (-1) ^ k * ((-1) ^ k * n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x))) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, n27_h_sq_sign, one_mul]
  rw [e, hC]
  have := n27_h_sq_sign k
  set g := (I * x) ^ (-(1 / 2) : ℂ)
  set c := n27_Pp x (-(1 / 4))
  set th := n14_theta (n27_P x) k
  simp only [div_eq_mul_inv]
  set A := ((n27_P x ^ 2; n27_P x ^ 2)_∞)⁻¹
  set B := ((n27_P x ^ 2; n27_P x ^ 2)_k)⁻¹
  linear_combination (c * A * (n27_P x ^ (2 * k ^ 2 + k) * B) * g * (th - 1) * 2⁻¹) * this

/-- **Lemma P41 (iii)**, fifth value: `𝒜″ = ½(ix)^{−1/2}P^{−1/4}·Π·B₁(−P)` (Theorem 43 of v60). -/
theorem n27_h_A2_eq (hx : x.im < 0) :
    n27_h_A2 x = 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) *
      (n27_P x; n27_P x ^ 2)_∞ * n20_B1 (-n27_P x) := by
  have hP0 := n27_h_P_ne x
  have hP := n27_h_normP hx
  set c : ℕ → ℂ := fun k ↦ (-1) ^ k * n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
    cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) with hc_def
  set e : ℕ → ℂ := fun k ↦ n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
    cexp (-(2 * π * I * (1 / 2) * (k + 1 / 2) / x)) *
      ∑ i ∈ Icc 1 k, (-1) ^ (k + i) * n27_gam x (1 / 2 - 1 / 2 - i) with he_def
  set s : ℕ → ℂ := fun k ↦ n27_P x ^ (2 * k ^ 2 + k) * n14_theta (n27_P x) k /
    (n27_P x ^ 2; n27_P x ^ 2)_k with hs_def
  set K := 1 / 2 * (I * x) ^ (-(1 / 2) : ℂ) * n27_Pp x (-(1 / 4)) /
    (n27_P x ^ 2; n27_P x ^ 2)_∞
  have hcs : Summable c := by
    have h := ((n20a_hasSum_A1 hP).summable.mul_left
      (n27_Pp x (-(1 / 4)) / (n27_P x ^ 2; n27_P x ^ 2)_∞))
    refine h.congr fun k ↦ ?_
    rw [hc_def]
    dsimp only
    rw [n27_h_C2_term]
  have hss : Summable s := n27_h_summable_N0 hP0 hP
  have hterm : ∀ k, 1 / 2 * n27_gam x 0 * c k + e k = K * s k := fun k ↦ n27_h_A2_term x k
  have hes : Summable e := by
    refine ((hss.mul_left K).sub (hcs.mul_left (1 / 2 * n27_gam x 0))).congr fun k ↦ ?_
    rw [← hterm k]; ring
  have h1 : n27_h_C2 x = ∑' k, c k := rfl
  have h2 : n27_h_E2 x = ∑' k, e k := rfl
  rw [n27_h_A2, h1, h2, ← tsum_mul_left, ← (hcs.mul_left _).tsum_add hes]
  simp only [hterm]
  rw [tsum_mul_left]
  have hN := n20_N0_eq (t := -n27_P x) (neg_ne_zero.mpr hP0) (by rwa [norm_neg])
  have hphi := n18_phi_neg_eq_prod hP0 hP
  have hS : n20_N0 (-n27_P x) = ∑' k, s k := by
    rw [n20_N0]; simp only [neg_neg, neg_sq, hs_def]
  simp only [neg_neg, neg_sq] at hN
  rw [hphi, hS] at hN
  have hPi := n27_h_Pi_ne hx
  have := n27_h_P2_ne hx
  have hS' : ∑' k, s k = (n27_P x; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_∞ *
      n20_B1 (-n27_P x) := by
    apply mul_right_cancel₀ hPi
    linear_combination hN
  rw [hS']
  simp only [K]
  field_simp

/-- **Lemma P41 (iii)**, first value: `P₀b·r₀ = Q^{1/8}/(2(−Q; Q)∞)`. -/
theorem n27_h_P0b_r0 (hx : x.im < 0) :
    n27_P0 x * n27_b x * n27_h_r0 x = n27_Qp x (1 / 8) / (2 * (-n27_Q x; n27_Q x)_∞) := by
  have hM : (-n27_Q x; n27_Q x)_∞ ≠ 0 :=
    V76C.qinf_ne (n27_h_normQ hx) (by rw [norm_neg]; exact n27_h_normQ hx)
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hQ : n27_Qp x (1 / 6) = n27_Qp x (1 / 8) * n27_Qp x (1 / 24) := by
    rw [n27_h_Qp_add]; norm_num
  rw [n27_h_P0b hx, n27_h_r0, n27_h_eta1 hx, hQ]
  have := n27_h_Pp_ne x (1 / 24)
  have := n27_h_Qp_ne x (1 / 24)
  field_simp
  linear_combination (-n27_Qp x (1 / 8)) * h2

end MockTheta.N27
