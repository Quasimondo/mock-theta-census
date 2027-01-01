module

public import MockTheta.N21Z
public import MockTheta.N21Series
public import MockTheta.N21M2
public import MockTheta.N21M3
public import MockTheta.N19P306
import Mathlib.Tactic

/-!
# v24: Proposition M, Theorem 16 with the kernel integrals, and Theorem 17

* `n21_propM` (v24 Proposition M): the state integrals `I(0)`, `I(1/b)`, `I(b)`, `I(b + 1/b)`
  are `e^{−πi/4}(2/√5)sin(π/5 or 2π/5)` times pure powers of `q`, `p` (Theorem C of v12 and the
  collapse of the bilinear series `D`, `N21M*.lean`).
* `n21_thm16` (v24 Theorem 16): the formula of the `z`-family (Theorem Z of v18, `n21_thmZ`)
  at `z = 1` and `z = q` gives the four laws of `f₁, ψ₁, f₀, ψ₀` with the kernel integrals
  `M₁ = 2i·q^{11/60}·P·J(1/b)`, `M₀ = 2i·q^{29/60}·P·J(b + 1/b)` (`n21_M`).
* `n21_thm17` (v24 Theorem 17): comparing with the same laws for the Mordell integrals
  (`N19.n19_thm16`, proved by Zwegers' method), `M₁ = (60t/π)^{1/2}L(2/5, 10t)`,
  `M₀ = (60t/π)^{1/2}L(1/5, 10t)`.
* `n21_p306` (v233 Lemma P306) with `M` the vector of the kernel integrals.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic MockTheta.N6 MockTheta.N16
  MockTheta.N19
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

variable {x : ℂ} {δ : ℝ}

/-! ### Proposition M -/

lemma n21_He_neg (x y : ℂ) : n21_He x (-y) = n21_He x y := by
  rw [n21_He, n21_He, neg_neg, add_comm]

lemma n21_Ho_neg (x y : ℂ) : n21_Ho x (-y) = -n21_Ho x y := by
  rw [n21_Ho, n21_Ho, neg_neg]; ring

/-- The series `D(u)` at `u = 0, 1/b, b, b + 1/b`. -/
lemma n21_D_values (hx : 0 < x.im) :
    n21_D x 0 = 2 * (√2 : ℝ) / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (x / 40) *
      qOf (1 / (40 * x)) ∧
    n21_D x (1 / z9_b x) = 2 * (√2 : ℝ) / (√5 : ℝ) * Real.sin (π / 5) * qOf (x / 40) *
      qOf (-1 / (40 * x)) ∧
    n21_D x (z9_b x) = 2 * (√2 : ℝ) / (√5 : ℝ) * Real.sin (π / 5) * qOf (-x / 40) *
      qOf (1 / (40 * x)) ∧
    n21_D x (z9_b x + 1 / z9_b x) = 2 * (√2 : ℝ) / (√5 : ℝ) * Real.sin (2 * π / 5) *
      qOf (-x / 40) * qOf (-1 / (40 * x)) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hp0 := n21_p_ne x
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have e1 : cexp (π * I * (1 / z9_b x) * z9_b x) = -1 := by
    rw [show π * I * (1 / z9_b x) * z9_b x = π * I by field_simp, Complex.exp_pi_mul_I]
  have e2 : cexp (π * I * (1 / z9_b x) / z9_b x) = (n21_p x)⁻¹ := by
    rw [n21_p_eq, ← Complex.exp_neg]; congr 1
    rw [mul_div_assoc, n21_div_b_sq hx]; ring
  have e3 : cexp (π * I * z9_b x * z9_b x) = qOf (x / 2) := by
    rw [qOf, mul_assoc, hbb]; congr 1; ring
  have e4 : cexp (π * I * z9_b x / z9_b x) = -1 := by
    rw [mul_div_assoc, div_self hb, mul_one, Complex.exp_pi_mul_I]
  have e5 : cexp (π * I * (z9_b x + 1 / z9_b x) * z9_b x) = -qOf (x / 2) := by
    rw [show π * I * (z9_b x + 1 / z9_b x) * z9_b x = π * I * z9_b x * z9_b x + π * I by
      field_simp, Complex.exp_add, e3, Complex.exp_pi_mul_I, mul_neg_one]
  have e6 : cexp (π * I * (z9_b x + 1 / z9_b x) / z9_b x) = -(n21_p x)⁻¹ := by
    rw [show π * I * (z9_b x + 1 / z9_b x) / z9_b x =
      π * I * z9_b x / z9_b x + π * I * (1 / z9_b x) / z9_b x by ring, Complex.exp_add, e4, e2,
      neg_one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(n21_D_eq_H hx 0).2, ← n21_m_D0 hx]
    simp
  · rw [(n21_D_eq_H hx _).2, ← n21_m_D1 hx, e1, e2, mul_inv_cancel₀ hp0, n21_He_neg, n21_Ho_neg]
    ring
  · rw [(n21_D_eq_H hx _).2, ← n21_m_Db hx, e3, e4, mul_neg_one, neg_neg]
  · rw [(n21_D_eq_H hx _).2, ← n21_m_Db1 hx, e5, e6, mul_neg, mul_inv_cancel₀ hp0, neg_neg,
      n21_He_neg, n21_Ho_neg]
    ring

/-- **Proposition M** of v24. For `Im x > 0`, with `ε = e^{−πi/4}`, `s₁ = sin(π/5)`,
`s₂ = sin(2π/5)`: `I(0) = ε·(2/√5)·s₂·q^{−1/60}·p^{1/30}`,
`I(1/b) = ε·(2/√5)·s₁·q^{−1/60}·p^{19/30}`, `I(b) = ε·(2/√5)·s₁·q^{−19/60}·p^{1/30}`,
`I(b + 1/b) = −ε·(2/√5)·s₂·q^{−19/60}·p^{19/30}`.

[formalises: v24 Proposition M]

Scope: `I` is `n21_I x δ`, the integral over `L = e^{−iδ}ℝ`, for any `0 < δ < π/2 − arg b`;
`q^α = qOf (α·x)`, `p^α = qOf (α·(−1/x)/2)` (so `p^{1/30} = qOf (−1/x/60)`,
`p^{19/30} = qOf (19·(−1/x)/60)`). The form of §0 of v24 in terms of `b` is the same statement
(`q = e^{2πib²}`, `p = e^{−πi/b²}`). The text proves this given classical identities (Q1),
(S1)–(S6), (R5); here these are proved (`N21M*.lean`, `QSeries/Modular/RogersSlater.lean`). -/
theorem n21_propM (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_I x δ 0 = cexp (-(π * I / 4)) * (2 / (√5 : ℝ)) * Real.sin (2 * π / 5) *
      qOf (-x / 60) * qOf (-1 / x / 60) ∧
    n21_I x δ (1 / z9_b x) = cexp (-(π * I / 4)) * (2 / (√5 : ℝ)) * Real.sin (π / 5) *
      qOf (-x / 60) * qOf (19 * (-1 / x) / 60) ∧
    n21_I x δ (z9_b x) = cexp (-(π * I / 4)) * (2 / (√5 : ℝ)) * Real.sin (π / 5) *
      qOf (-19 * x / 60) * qOf (-1 / x / 60) ∧
    n21_I x δ (z9_b x + 1 / z9_b x) = -(cexp (-(π * I / 4)) * (2 / (√5 : ℝ)) *
      Real.sin (2 * π / 5) * qOf (-19 * x / 60) * qOf (19 * (-1 / x) / 60)) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hbb : z9_b x ^ 2 = x := z9_b_sq hx
  obtain ⟨d0, d1, db, db1⟩ := n21_D_values hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have g1 : cexp (-(π * I * (1 / z9_b x) ^ 2 / 2)) = qOf (-1 / x / 4) := by
    rw [qOf, div_pow, hbb]; congr 1; field_simp; ring
  have g2 : cexp (-(π * I * z9_b x ^ 2 / 2)) = qOf (-x / 4) := by
    rw [qOf, hbb]; congr 1; ring
  have g3 : cexp (-(π * I * (z9_b x + 1 / z9_b x) ^ 2 / 2)) =
      -(qOf (-x / 4) * qOf (-1 / x / 4)) := by
    rw [show -(π * I * (z9_b x + 1 / z9_b x) ^ 2 / 2) =
        -(π * I * z9_b x ^ 2 / 2) + -(π * I * (1 / z9_b x) ^ 2 / 2) + -(π * I) by
      field_simp; ring, Complex.exp_add, Complex.exp_add, g1, g2, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    ring
  have q1 : qOf (-x / 24) * qOf (x / 40) = qOf (-x / 60) := by
    rw [← qOf_add]; congr 1; ring
  have q2 : qOf (-x / 24) * qOf (-x / 4) * qOf (-x / 40) = qOf (-19 * x / 60) := by
    rw [← qOf_add, ← qOf_add]; congr 1; ring
  have p1 : qOf (-1 / x / 24) * qOf (1 / (40 * x)) = qOf (-1 / x / 60) := by
    rw [← qOf_add]; congr 1; field_simp; ring
  have p2 : qOf (-1 / x / 24) * qOf (-1 / x / 4) * qOf (-1 / (40 * x)) =
      qOf (19 * (-1 / x) / 60) := by
    rw [← qOf_add, ← qOf_add]; congr 1; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n21_thmC hx hδ hδ', d0, n21_c, ← q1, ← p1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      neg_zero, Complex.exp_zero, mul_one]
    field_simp
  · rw [n21_thmC hx hδ hδ', d1, n21_c, g1, ← q1, ← p2]
    field_simp
  · rw [n21_thmC hx hδ hδ', db, n21_c, g2, ← q2, ← p1]
    field_simp
  · rw [n21_thmC hx hδ hδ', db1, n21_c, g3, ← q2, ← p2]
    field_simp

/-! ### Constants -/

/-- `(−ix)^{1/2} = e^{−πi/4}·b` for `Im x > 0` (principal roots). -/
lemma n21_root (hx : 0 < x.im) : (-I * x) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) * z9_b x := by
  have hx0 := z9_ne_zero hx
  have h0 : -I * x ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0
  have harg : 0 ≤ x.arg := Complex.arg_nonneg_iff.2 hx.le
  have harg' : x.arg ≤ π := Complex.arg_le_pi x
  have hlog : Complex.log (-I * x) = Complex.log (-I) + Complex.log x :=
    (Complex.log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hx0).2 (by
      rw [Complex.arg_neg_I]; constructor <;> linarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero h0, hlog, Complex.log_neg_I, z9_b, _root_.sqrt_eq_exp hx0,
    ← Complex.exp_add]
  congr 1
  ring

lemma n21_eps_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * -(π * I / 4) = -(π / 2 * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- `2i·P·I` for a state integral of the shape of Proposition M. -/
lemma n21_two_I_P (hx : 0 < x.im) (s Q1 Q2 : ℂ) :
    2 * I * n21_P x * (cexp (-(π * I / 4)) * (2 / (√5 : ℝ)) * s * Q1 * Q2) =
      2 / ((√10 : ℝ) * (-I * x) ^ (1 / 2 : ℂ)) * (2 * s) * (qOf (-x / 6) * Q1) *
        (qOf (1 / (48 * x)) * Q2) := by
  have hb := z9_b_ne_zero hx
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have h5 : ((√5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  have h10 : ((√10 : ℝ) : ℂ) = (√5 : ℝ) * (√2 : ℝ) := by
    rw [show (10 : ℝ) = 5 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; push_cast; rfl
  have h22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have he := n21_eps_sq
  have hε : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  rw [n21_m_P hx, n21_root hx, h10]
  generalize qOf (-x / 6) = A
  generalize qOf (1 / (48 * x)) = B
  generalize cexp (-(π * I / 4)) = ε at he hε ⊢
  field_simp
  linear_combination (I * A * B * s * Q1 * Q2) * he - (A * B * s * Q1 * Q2) * Complex.I_sq

lemma n21_qOf_zero : qOf 0 = 1 := by simp [qOf]

/-- The four products `2i·P·q^{…}·I(u)` of the proof of Theorem 16 of v24. -/
lemma n21_K (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    2 * I * n21_P x * qOf (11 * x / 60) * n21_I x δ 0 =
      2 * n16_cP x * qOf (-(-1 / x) / 240) ∧
    2 * I * n21_P x * qOf (11 * x / 60) * n21_I x δ (1 / z9_b x) =
      2 * n16_cM x * qOf (71 * (-1 / x) / 240) ∧
    2 * I * n21_P x * qOf (29 * x / 60) * n21_I x δ (z9_b x) =
      2 * n16_cM x * qOf (-(-1 / x) / 240) ∧
    2 * I * n21_P x * qOf (29 * x / 60) * n21_I x δ (z9_b x + 1 / z9_b x) =
      -(2 * n16_cP x * qOf (71 * (-1 / x) / 240)) := by
  have hx0 := z9_ne_zero hx
  obtain ⟨i0, i1, ib, ib1⟩ := n21_propM hx hδ hδ'
  obtain ⟨cM, cP⟩ := n19_consts hx
  have hq1 : qOf (11 * x / 60) * (qOf (-x / 6) * qOf (-x / 60)) = 1 := by
    rw [← qOf_add, ← qOf_add, ← n21_qOf_zero]; congr 1; ring
  have hq2 : qOf (29 * x / 60) * (qOf (-x / 6) * qOf (-19 * x / 60)) = 1 := by
    rw [← qOf_add, ← qOf_add, ← n21_qOf_zero]; congr 1; ring
  have hp1 : qOf (1 / (48 * x)) * qOf (-1 / x / 60) = qOf (-(-1 / x) / 240) := by
    rw [← qOf_add]; congr 1; field_simp; ring
  have hp2 : qOf (1 / (48 * x)) * qOf (19 * (-1 / x) / 60) = qOf (71 * (-1 / x) / 240) := by
    rw [← qOf_add]; congr 1; field_simp; ring
  have t0 := n21_two_I_P hx (Real.sin (2 * π / 5)) (qOf (-x / 60)) (qOf (-1 / x / 60))
  have t1 := n21_two_I_P hx (Real.sin (π / 5)) (qOf (-x / 60)) (qOf (19 * (-1 / x) / 60))
  have tb := n21_two_I_P hx (Real.sin (π / 5)) (qOf (-19 * x / 60)) (qOf (-1 / x / 60))
  have tb1 := n21_two_I_P hx (Real.sin (2 * π / 5)) (qOf (-19 * x / 60))
    (qOf (19 * (-1 / x) / 60))
  rw [hp1] at t0 tb
  rw [hp2] at t1 tb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [i0, cP]
    linear_combination qOf (11 * x / 60) * t0 +
      2 / ((√10 : ℝ) * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (2 * π / 5)) *
        qOf (-(-1 / x) / 240) * hq1
  · rw [i1, cM]
    linear_combination qOf (11 * x / 60) * t1 +
      2 / ((√10 : ℝ) * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (π / 5)) *
        qOf (71 * (-1 / x) / 240) * hq1
  · rw [ib, cM]
    linear_combination qOf (29 * x / 60) * tb +
      2 / ((√10 : ℝ) * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (π / 5)) *
        qOf (-(-1 / x) / 240) * hq2
  · rw [ib1, cP]
    linear_combination -(qOf (29 * x / 60)) * tb1 -
      2 / ((√10 : ℝ) * (-I * x) ^ (1 / 2 : ℂ)) * (2 * Real.sin (2 * π / 5)) *
        qOf (71 * (-1 / x) / 240) * hq2

/-! ### Theorem 16 of v24 with the kernel integrals -/

/-- The kernel integrals `M₁ = 2i·q^{11/60}·P·J(1/b)`, `M₀ = 2i·q^{29/60}·P·J(b + 1/b)` of
Theorem 16 of v24 (over `L = e^{−iδ}ℝ`). -/
def n21_M (x : ℂ) (δ : ℝ) : Fin 2 → ℂ :=
  ![2 * I * qOf (11 * x / 60) * n21_P x * n21_J x δ (1 / z9_b x),
    2 * I * qOf (29 * x / 60) * n21_P x * n21_J x δ (z9_b x + 1 / z9_b x)]

/-- The formula of the family (Theorem Z) at `z = 1` and `z = q`, with `T = p`. -/
lemma n21_Z_special (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    (n6_c101_psi1 (qOf x) = I * n21_P x * (n21_J x δ 0 +
        n21_I x δ 0 * (n6_c101_phi0 (-n21_p x) - 1) -
        n21_I x δ (1 / z9_b x) * n21_W (n21_p x) (n21_p x)) ∧
      n6_c101_f1 (qOf x) = -(2 * I) * n21_P x * (n21_J x δ 0 -
        n21_I x δ 0 * n6_c101_F0 (n21_p x) +
        n21_I x δ (1 / z9_b x) * n6_c101_F1 (n21_p x))) ∧
    (n6_c101_psi0 (qOf x) = I * n21_P x * qOf (x / 2) * (n21_J x δ (z9_b x) +
        n21_I x δ (z9_b x) * (n6_c101_phi0 (-n21_p x) - 1) -
        n21_I x δ (z9_b x + 1 / z9_b x) * n21_W (n21_p x) (n21_p x)) ∧
      n6_c101_f0 (qOf x) = -(2 * I) * n21_P x * qOf (x / 2) * (n21_J x δ (z9_b x) -
        n21_I x δ (z9_b x) * n6_c101_F0 (n21_p x) +
        n21_I x δ (z9_b x + 1 / z9_b x) * n6_c101_F1 (n21_p x))) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hp0 := n21_p_ne x
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have hpp : n21_p x / n21_p x ^ 2 = (n21_p x)⁻¹ := by field_simp
  have hp1 : n21_p x / n21_p x = 1 := div_self hp0
  constructor
  · obtain ⟨zu, zd, -⟩ := n21_thmZ hx hδ hδ' 0
    simp only [mul_zero, zero_div, neg_zero, Complex.exp_zero, mul_one, zero_add] at zu zd
    rw [n21_F_one, hpp, n21_W_inv hp0, hp1, one_mul] at zu
    rw [n21_Fc_one, n21_G0_self hp0, n21_G1_self hp0] at zd
    exact ⟨zu, zd⟩
  · obtain ⟨zu, zd, -⟩ := n21_thmZ hx hδ hδ' x
    have e1 : cexp (2 * π * I * x) = qOf x := rfl
    have e2 : cexp (2 * π * I * x / x) = 1 := by
      rw [mul_div_assoc, div_self hx0, mul_one, Complex.exp_two_pi_mul_I]
    have e3 : x / z9_b x = z9_b x := by rw [div_eq_iff hb, hbb]
    have e4 : (x + 1) / z9_b x = z9_b x + 1 / z9_b x := by rw [add_div, e3]
    have e5 : cexp (-(π * I * x)) = (qOf (x / 2))⁻¹ := by
      rw [qOf, ← Complex.exp_neg]; congr 1; ring
    have e6 : cexp (π * I * x) = qOf (x / 2) := by rw [qOf]; congr 1; ring
    have e7 : cexp (-(2 * π * I * x)) = (qOf x)⁻¹ := by rw [qOf, Complex.exp_neg]
    have e8 : qOf x = qOf (x / 2) * qOf (x / 2) := by rw [← qOf_add]; congr 1; ring
    have h2 := qOf_ne_zero (x / 2)
    rw [e1, e2, e3, e4, e5] at zu
    rw [e7, e2, e3, e4, e6] at zd
    simp only [mul_one] at zu zd
    rw [hpp, n21_W_inv hp0, hp1, one_mul] at zu
    rw [n21_Fc_inv (qOf_ne_zero x), n21_G0_self hp0, n21_G1_self hp0] at zd
    refine ⟨?_, zd⟩
    rw [← n21_F_self, zu, e8]
    field_simp

/-- **Theorem 16** of v24. For `Im x > 0`, with `M₁ = 2i·q^{11/60}·P·J(1/b)` and
`M₀ = 2i·q^{29/60}·P·J(b + 1/b)`:
`q^{11/60}f₁(q) = M₁ + 2c₊p^{−1/120}(F₀(p) − 1) − 2c₋p^{71/120}F₁(p)`,
`2q^{11/60}ψ₁(q) = −M₁ + 2c₊p^{−1/120}φ₀(−p) + 2c₋p^{−49/120}φ₁(−p)`,
`q^{−1/60}f₀(q) = M₀ + 2c₋p^{−1/120}(F₀(p) − 1) + 2c₊p^{71/120}F₁(p)`,
`2q^{−1/60}ψ₀(q) = −M₀ + 2c₋p^{−1/120}φ₀(−p) − 2c₊p^{−49/120}φ₁(−p)`.

[formalises: v24 Theorem 16]

Scope: `M₁`, `M₀` are `n21_M x δ 0`, `n21_M x δ 1`, with the kernel integral `J = n21_J x δ`
over `L = e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b` and `P = n21_P x`; `c₊`, `c₋` are
`N16.n16_cP`, `N16.n16_cM`; `p = qOf (−1/x/2)`, `p^s = qOf (s·(−1/x)/2)`. Proved by the route of
the text: Theorem Z of v18 at `a = 0` and `a = x` (`n21_Z_special`), `J(u) + J(u + 1/b) = I(u)`
(`n21_J_add_J`) and Proposition M (`n21_propM`). -/
theorem n21_thm16 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n21_M x δ 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (11 * x / 60) * n6_c101_psi1 (qOf x)) = -n21_M x δ 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) +
      2 * n16_cM x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) ∧
    qOf (-x / 60) * n6_c101_f0 (qOf x) = n21_M x δ 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (-x / 60) * n6_c101_psi0 (qOf x)) = -n21_M x δ 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) -
      2 * n16_cP x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) := by
  obtain ⟨⟨p1, f1⟩, p0, f0⟩ := n21_Z_special hx hδ hδ'
  obtain ⟨k0, k1, kb, kb1⟩ := n21_K hx hδ hδ'
  have j0 := n21_J_add_J hx hδ hδ' 0
  have jb := n21_J_add_J hx hδ hδ' (z9_b x)
  rw [zero_add] at j0
  have hW := n21_W_self (n21_p x)
  have h49 : qOf (71 * (-1 / x) / 240) = qOf (-49 * (-1 / x) / 240) * n21_p x := by
    rw [n21_p, ← qOf_add]; congr 1; ring
  have h29 : qOf (-x / 60) * qOf (x / 2) = qOf (29 * x / 60) := by
    rw [← qOf_add]; congr 1; ring
  have hM0 : n21_M x δ 0 =
      2 * I * qOf (11 * x / 60) * n21_P x * n21_J x δ (1 / z9_b x) := rfl
  have hM1 : n21_M x δ 1 =
      2 * I * qOf (29 * x / 60) * n21_P x * n21_J x δ (z9_b x + 1 / z9_b x) := rfl
  rw [hM0, hM1, ← n21_p]
  rw [h49] at k1 kb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f1, h49]
    linear_combination (-(2 * I * n21_P x * qOf (11 * x / 60))) * j0 +
      (n6_c101_F0 (n21_p x) - 1) * k0 - n6_c101_F1 (n21_p x) * k1
  · rw [p1]
    linear_combination (2 * I * n21_P x * qOf (11 * x / 60)) * j0 +
      n6_c101_phi0 (-n21_p x) * k0 - n21_W (n21_p x) (n21_p x) * k1 -
      2 * n16_cM x * qOf (-49 * (-1 / x) / 240) * hW
  · rw [f0, h49]
    linear_combination (-(2 * I * n21_P x * qOf (29 * x / 60))) * jb +
      (n6_c101_F0 (n21_p x) - 1) * kb - n6_c101_F1 (n21_p x) * kb1 -
      (2 * I * n21_P x * (n21_J x δ (z9_b x) - n21_I x δ (z9_b x) * n6_c101_F0 (n21_p x) +
        n21_I x δ (z9_b x + 1 / z9_b x) * n6_c101_F1 (n21_p x))) * h29
  · rw [p0]
    linear_combination (2 * I * n21_P x * qOf (29 * x / 60)) * jb +
      n6_c101_phi0 (-n21_p x) * kb - n21_W (n21_p x) (n21_p x) * kb1 +
      2 * n16_cP x * qOf (-49 * (-1 / x) / 240) * hW +
      (2 * I * n21_P x * (n21_J x δ (z9_b x) +
        n21_I x δ (z9_b x) * (n6_c101_phi0 (-n21_p x) - 1) -
        n21_I x δ (z9_b x + 1 / z9_b x) * n21_W (n21_p x) (n21_p x))) * h29

/-! ### Theorem 17 of v24 -/

/-- `(60t/π)^{1/2} = √120·e^{−πi/4}·b`. -/
lemma n21_root60 (hx : 0 < x.im) :
    (60 * n16_t x / π) ^ (1 / 2 : ℂ) = (√120 : ℝ) * (cexp (-(π * I / 4)) * z9_b x) := by
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 : -I * x ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0
  rw [show 60 * n16_t x / π = ((120 : ℝ) : ℂ) * (-I * x) by
    rw [n16_t]; push_cast; field_simp; ring, n16_sqrt_real_mul (by norm_num) h0, n21_root hx]

/-- **Theorem 17** of v24. For `Re t > 0`: `M₁ = (60t/π)^{1/2}·L(2/5, 10t)` and
`M₀ = (60t/π)^{1/2}·L(1/5, 10t)`. Equivalently
`J(1/b) = e^{−πi/4}·(√15·t/π)·q^{−1/60}·p^{1/24}·L(2/5, 10t)`,
`J(b + 1/b) = e^{−πi/4}·(√15·t/π)·q^{−19/60}·p^{1/24}·L(1/5, 10t)`.

[formalises: v24 Theorem 17]

Scope: `t = −2πix` is `N16.n16_t x` (`Re t > 0` is `Im x > 0`), `L` is the Mordell integral
`N16.n16_L`, `M₁`, `M₀` are the kernel integrals `n21_M x δ 0`, `n21_M x δ 1` of Theorem 16,
`J = n21_J x δ` for any `0 < δ < π/2 − arg b`; `p^{1/24} = qOf (−1/x/48)`. The proof is not
the one of the text (which quotes the law (Q2) of `χ₀`, `χ₁` and (R1)–(R4)): the laws of
Theorem 16 hold for the kernel integrals (`n21_thm16`) and for the Mordell integrals
(`N19.n19_thm16`, by Zwegers' method), so the two agree. -/
theorem n21_thm17 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_M x δ 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) ∧
    n21_M x δ 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) ∧
    n21_J x δ (1 / z9_b x) = cexp (-(π * I / 4)) * ((√15 : ℝ) * n16_t x / π) *
      qOf (-x / 60) * qOf (-1 / x / 48) * n16_L (2 / 5) (10 * n16_t x) ∧
    n21_J x δ (z9_b x + 1 / z9_b x) = cexp (-(π * I / 4)) * ((√15 : ℝ) * n16_t x / π) *
      qOf (-19 * x / 60) * qOf (-1 / x / 48) * n16_L (1 / 5) (10 * n16_t x) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨l1, -, l0, -⟩ := n21_thm16 hx hδ hδ'
  obtain ⟨m1, -, m0, -⟩ := n19_thm16 hx
  have hM0 : n21_M x δ 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := by
    have : n16_M x 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := rfl
    rw [← this]; linear_combination m1 - l1
  have hM1 : n21_M x δ 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) := by
    have : n16_M x 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) := rfl
    rw [← this]; linear_combination m0 - l0
  refine ⟨hM0, hM1, ?_, ?_⟩
  all_goals
    have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    have h15 : ((√120 : ℝ) : ℂ) * (√2 : ℝ) = 4 * (√15 : ℝ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num),
        show (120 : ℝ) * 2 = 4 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      push_cast; rfl
    have ht : ((√15 : ℝ) : ℂ) * n16_t x / π = (√15 : ℝ) * -(2 * I * z9_b x ^ 2) := by
      rw [n16_t, z9_b_sq hx]; field_simp
    have hB : qOf (1 / (48 * x)) * qOf (-1 / x / 48) = 1 := by
      rw [← qOf_add, ← n21_qOf_zero]; congr 1; field_simp; ring
    have hP := n21_P_ne hx
  · have hq1 : qOf (11 * x / 60) * (qOf (-x / 6) * qOf (-x / 60)) = 1 := by
      rw [← qOf_add, ← qOf_add, ← n21_qOf_zero]; congr 1; ring
    have hne : 2 * I * qOf (11 * x / 60) * n21_P x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (qOf_ne_zero _)) hP
    refine mul_left_cancel₀ hne ?_
    rw [show 2 * I * qOf (11 * x / 60) * n21_P x * n21_J x δ (1 / z9_b x) = n21_M x δ 0 from
      rfl, hM0, n21_root60 hx, n21_m_P hx, ht]
    generalize qOf (-x / 6) = A at hq1 ⊢
    generalize qOf (1 / (48 * x)) = B at hB ⊢
    generalize qOf (11 * x / 60) = Q at hq1 ⊢
    generalize qOf (-x / 60) = Q' at hq1 ⊢
    generalize qOf (-1 / x / 48) = B' at hB ⊢
    generalize cexp (-(π * I / 4)) = ε
    generalize n16_L (2 / 5) (10 * n16_t x) = L
    field_simp
    linear_combination (ε * L) * h15 + (4 * ε * L * (√15 : ℝ) * I ^ 2 * B * B') * hq1 +
      (4 * ε * L * (√15 : ℝ) * I ^ 2) * hB + (4 * ε * L * (√15 : ℝ)) * Complex.I_sq
  · have hq2 : qOf (29 * x / 60) * (qOf (-x / 6) * qOf (-19 * x / 60)) = 1 := by
      rw [← qOf_add, ← qOf_add, ← n21_qOf_zero]; congr 1; ring
    have hne : 2 * I * qOf (29 * x / 60) * n21_P x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (qOf_ne_zero _)) hP
    refine mul_left_cancel₀ hne ?_
    rw [show 2 * I * qOf (29 * x / 60) * n21_P x * n21_J x δ (z9_b x + 1 / z9_b x) =
      n21_M x δ 1 from rfl, hM1, n21_root60 hx, n21_m_P hx, ht]
    generalize qOf (-x / 6) = A at hq2 ⊢
    generalize qOf (1 / (48 * x)) = B at hB ⊢
    generalize qOf (29 * x / 60) = Q at hq2 ⊢
    generalize qOf (-19 * x / 60) = Q' at hq2 ⊢
    generalize qOf (-1 / x / 48) = B' at hB ⊢
    generalize cexp (-(π * I / 4)) = ε
    generalize n16_L (1 / 5) (10 * n16_t x) = L
    field_simp
    linear_combination (ε * L) * h15 + (4 * ε * L * (√15 : ℝ) * I ^ 2 * B * B') * hq2 +
      (4 * ε * L * (√15 : ℝ) * I ^ 2) * hB + (4 * ε * L * (√15 : ℝ)) * Complex.I_sq

/-! ### Lemma P306 of v233 with the kernel integrals -/

/-- A fixed admissible angle: `δ₀(x) = (π/2 − arg b)/2`. -/
def n21_delta (x : ℂ) : ℝ := (π / 2 - arg (z9_b x)) / 2

lemma n21_delta_spec (hx : 0 < x.im) :
    0 < n21_delta x ∧ n21_delta x < π / 2 - arg (z9_b x) := by
  obtain ⟨-, h⟩ := z9_arg_b hx
  rw [n21_delta]
  constructor <;> linarith

/-- The vector `M(x) = (M₁, M₀)ᵀ` of the kernel integrals, over `L = e^{−iδ₀(x)}ℝ`. -/
def n21_Mk (x : ℂ) : Fin 2 → ℂ := n21_M x (n21_delta x)

/-- The kernel integrals do not depend on the angle `δ` of the contour: they are the Mordell
integrals. -/
lemma n21_M_eq (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_M x δ = n16_M x := by
  obtain ⟨h0, h1, -⟩ := n21_thm17 hx hδ hδ'
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma n21_Mk_eq (hx : 0 < x.im) : n21_Mk x = n16_M x :=
  n21_M_eq hx (n21_delta_spec hx).1 (n21_delta_spec hx).2

open Matrix ModularGroup in
open scoped MatrixGroups UpperHalfPlane in
open MockTheta.N15 in
/-- **Lemma P306** (v233), (a)–(d), with `M(x) = (M₁, M₀)ᵀ` the kernel integrals of
Theorems 16, 17 of v24. (a) *The law.* For `x ∈ ℍ`:
`Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½·M(x)`, with the principal root. (b) *The two periods.*
`Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x)` and `Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y)`. (c) There is
`C₀` with `|M₁(x)|, |M₀(x)| ≤ C₀` for all `x ∈ ℍ`. (d) *The moves.* For `x ∈ ℍ` and integers
`l`, `k`, with `x′ = γ₂^{−k}·x = x/(1 − 2kx)`: (T) `Ψ̃(x + l) = e(l/6)·ϱ(ι(T^l))·Ψ̃(x)`,
(E) `Ψ̃(x′) = (1 − 2kx)^{1/2}·e(−k/24)·ϱ(ι(γ₂^{−k}))·(Ψ̃(x) + ½M(x)) − ½M(x′)`, with the
principal root, `ι(T^l) = T^{−l}` and `ι(γ₂^{−k}) = γ₂^{k}`; `γ₂ = (1 0; 2 1) = S·T^{−2}·S^{−1}`.

[formalises: v233 Lemma P306]

Scope: `M(x)` is `n21_Mk x`, the kernel integrals `2iq^{11/60}PJ(1/b)`, `2iq^{29/60}PJ(b + 1/b)`
over `L = e^{−iδ}ℝ` at the angle `δ = (π/2 − arg b)/2` (`n21_delta`; any admissible `δ` gives
the same vector, `n21_M_eq`). The statement is `N19.n19_p306` with the Mordell integrals
replaced by the kernel integrals, by Theorem 17 of v24 (`n21_thm17`); see the scope line there
for `Ψ̃`, `Φ̃`, `𝒮`, `ϱ`, `ι`, `γ₂`. -/
theorem n21_p306 :
    (∀ x : ℂ, 0 < x.im → n15_Psi x = (π / n16_t x) ^ (1 / 2 : ℂ) •
      ((rrS : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi (-1 / x)) - (1 / 2 : ℂ) • n21_Mk x) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (T ^ (-l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (y : ℂ) (k : ℤ), n16_Phi (y + 2 * k) = cexp (-(2 * π * I * k / 24)) •
        ((rrRho (T ^ (-(2 * k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n16_Phi y))) ∧
    (∃ C₀ : ℝ, ∀ x : ℂ, 0 < x.im → ‖n21_Mk x 0‖ ≤ C₀ ∧ ‖n21_Mk x 1‖ ≤ C₀) ∧
    ((∀ (x : ℂ) (l : ℤ), n15_Psi (x + l) = cexp (2 * π * I * l / 6) •
        ((rrRho (n16_iota (T ^ l)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ n15_Psi x)) ∧
      (∀ (x : ℂ) (k : ℤ), 0 < x.im → n15_Psi (x / (1 - 2 * k * x)) =
        ((1 - 2 * k * x) ^ (1 / 2 : ℂ) * cexp (-(2 * π * I * k / 24))) •
          ((rrRho (n16_iota (n16_gamma2 ^ (-k))) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            (n15_Psi x + (1 / 2 : ℂ) • n21_Mk x)) -
        (1 / 2 : ℂ) • n21_Mk (x / (1 - 2 * k * x))) ∧
      (∀ l : ℤ, n16_iota (T ^ l) = T ^ (-l)) ∧
      (∀ k : ℤ, n16_iota (n16_gamma2 ^ (-k)) = n16_gamma2 ^ k) ∧
      (∀ (z : ℍ) (k : ℤ), ((n16_gamma2 ^ (-k) • z : ℍ) : ℂ) = z / (1 - 2 * k * z)) ∧
      (n16_gamma2 : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] ∧
      n16_gamma2 = S * T ^ (-2 : ℤ) * S⁻¹) := by
  obtain ⟨ha, hb, ⟨C₀, hc⟩, hT, hE, h3, h4, h5, h6, h7⟩ := n19_p306
  refine ⟨fun x hx ↦ ?_, hb, ⟨C₀, fun x hx ↦ ?_⟩, hT, fun x k hx ↦ ?_, h3, h4, h5, h6, h7⟩
  · rw [n21_Mk_eq hx]; exact ha x hx
  · rw [n21_Mk_eq hx]; exact hc x hx
  · have hx' : 0 < (x / (1 - 2 * k * x)).im := by
      have h := h5 ⟨x, hx⟩ k
      rw [UpperHalfPlane.coe_mk] at h
      rw [← h]
      exact UpperHalfPlane.im_pos _
    rw [n21_Mk_eq hx, n21_Mk_eq hx']
    exact hE x k hx

end MockTheta.N21
