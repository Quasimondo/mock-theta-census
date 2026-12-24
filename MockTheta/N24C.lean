module

public import MockTheta.N24Series
public import MockTheta.N21Z
public import QSeries.AppellLerch.PsiProduct
public import QSeries.Modular.EtaDual
import Mathlib.Tactic

/-!
# v12 Theorem C, the "in particular" clause: the four special values of `I(u)`

Notation of `MockTheta.N21Defs`, `MockTheta.N24Defs`: `Im x > 0`, `b = x^{1/2}`, `q = e(x)`,
`p = e(−1/(2x))`, `I(u) = ∫_L g_u` the kernel-free state integral, `𝓑₁, …, 𝓑₄` the bilinear
combinations of v6, `κ` the constant of v10, `P` the prefactor of v11.

* `n24_D_u2`, `n24_D_u4`, `n24_D_u1`, `n24_D_u3`: `D(1/(2b)) = 𝓑₂`, `D(−1/(2b)) = 𝓑₄`,
  `D(b + 1/(2b)) = 𝓑₁`, `D(b − 1/(2b)) = 𝓑₃` (the parity split of `D(u)`, `n21_D_eq_H`, and
  v6 §1, `MockTheta.N24Series`);
* `n24_c_kappa`: `c·p^{1/8} = κ/(2P)`, from Gauss' products for `θ₄`, `ψ` and the
  transformation of Dedekind's `η` at `x` and `2x` (`QSeries/Modular/EtaDual.lean`);
* `n24_thmC_special`: the "in particular" clause of v12 Theorem C;
* `n24_thmC`: **Theorem C of v12**, whole.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N24

open MockTheta.N21 MockTheta.N6 MockTheta.Z9 QSeries.Modular QSeries.Analytic
  QSeries.AppellLerch

variable {x : ℂ} {δ : ℝ}

/-! ### The exponentials at the four points -/

/-- At `u = 1/(2b)`: `e^{πiub} = i`, `p·e^{πiu/b} = p^{1/2}`, `e^{−πiu²/2} = p^{1/8}`. -/
lemma n24_exp_u2 (hx : 0 < x.im) :
    cexp (π * I * (1 / (2 * z9_b x)) * z9_b x) = I ∧
    n21_p x * cexp (π * I * (1 / (2 * z9_b x)) / z9_b x) = qOf (-1 / x / 4) ∧
    cexp (-(π * I * (1 / (2 * z9_b x)) ^ 2 / 2)) = qOf (-1 / x / 16) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  generalize z9_b x = b at hb h2 ⊢
  subst h2
  refine ⟨?_, ?_, ?_⟩
  · rw [show π * I * (1 / (2 * b)) * b = π / 2 * I by field_simp, Complex.exp_pi_div_two_mul_I]
  · rw [n21_p_eq, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  · rw [qOf]; congr 1; field_simp; ring

/-- At `u = −1/(2b)`: `e^{πiub} = −i`, `p·e^{πiu/b} = p^{3/2}`, `e^{−πiu²/2} = p^{1/8}`. -/
lemma n24_exp_u4 (hx : 0 < x.im) :
    cexp (π * I * (-(1 / (2 * z9_b x))) * z9_b x) = -I ∧
    n21_p x * cexp (π * I * (-(1 / (2 * z9_b x))) / z9_b x) = qOf (-1 / x / 4) ^ 3 ∧
    cexp (-(π * I * (-(1 / (2 * z9_b x))) ^ 2 / 2)) = qOf (-1 / x / 16) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  generalize z9_b x = b at hb h2 ⊢
  subst h2
  refine ⟨?_, ?_, ?_⟩
  · rw [show π * I * (-(1 / (2 * b))) * b = -π / 2 * I by field_simp,
      Complex.exp_neg_pi_div_two_mul_I]
  · rw [n21_p_eq, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp; ring
  · rw [qOf]; congr 1; field_simp; ring

/-- At `u = b + 1/(2b)`: `e^{πiub} = i·q^{1/2}`, `p·e^{πiu/b} = −p^{1/2}`,
`e^{−πiu²/2} = −i·q^{−1/4}·p^{1/8}`. -/
lemma n24_exp_u1 (hx : 0 < x.im) :
    cexp (π * I * (z9_b x + 1 / (2 * z9_b x)) * z9_b x) = I * qOf (x / 2) ∧
    n21_p x * cexp (π * I * (z9_b x + 1 / (2 * z9_b x)) / z9_b x) = -qOf (-1 / x / 4) ∧
    cexp (-(π * I * (z9_b x + 1 / (2 * z9_b x)) ^ 2 / 2)) =
      -I * qOf (-x / 4) * qOf (-1 / x / 16) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have r1 : I * qOf (x / 2) = cexp (π / 2 * I + 2 * π * I * (x / 2)) := by
    rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I, qOf]
  have r2 : -qOf (-1 / x / 4) = cexp (π * I + 2 * π * I * (-1 / x / 4)) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, qOf, neg_one_mul]
  have r3 : -I * qOf (-x / 4) * qOf (-1 / x / 16) =
      cexp (-π / 2 * I + 2 * π * I * (-x / 4) + 2 * π * I * (-1 / x / 16)) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, qOf, qOf]
  rw [r1, r2, r3]
  generalize z9_b x = b at hb h2 ⊢
  subst h2
  refine ⟨?_, ?_, ?_⟩
  · congr 1; field_simp; ring
  · rw [n21_p_eq, ← Complex.exp_add]; congr 1; field_simp; ring
  · congr 1; field_simp; ring

/-- At `u = b − 1/(2b)`: `e^{πiub} = −i·q^{1/2}`, `p·e^{πiu/b} = −p^{3/2}`,
`e^{−πiu²/2} = i·q^{−1/4}·p^{1/8}`. -/
lemma n24_exp_u3 (hx : 0 < x.im) :
    cexp (π * I * (z9_b x - 1 / (2 * z9_b x)) * z9_b x) = -(I * qOf (x / 2)) ∧
    n21_p x * cexp (π * I * (z9_b x - 1 / (2 * z9_b x)) / z9_b x) = -qOf (-1 / x / 4) ^ 3 ∧
    cexp (-(π * I * (z9_b x - 1 / (2 * z9_b x)) ^ 2 / 2)) =
      I * qOf (-x / 4) * qOf (-1 / x / 16) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have r1 : -(I * qOf (x / 2)) = cexp (-π / 2 * I + 2 * π * I * (x / 2)) := by
    rw [Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, qOf, neg_mul]
  have r2 : -qOf (-1 / x / 4) ^ 3 = cexp (π * I + (3 : ℕ) * (2 * π * I * (-1 / x / 4))) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, qOf, neg_one_mul]
  have r3 : I * qOf (-x / 4) * qOf (-1 / x / 16) =
      cexp (π / 2 * I + 2 * π * I * (-x / 4) + 2 * π * I * (-1 / x / 16)) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I, qOf, qOf]
  rw [r1, r2, r3]
  generalize z9_b x = b at hb h2 ⊢
  subst h2
  refine ⟨?_, ?_, ?_⟩
  · congr 1; field_simp; ring
  · rw [n21_p_eq, ← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  · congr 1; field_simp; ring

/-! ### `D` at the four points (the parity split of v7, v12 §4) -/

/-- `D(1/(2b)) = 𝓑₂`. -/
theorem n24_D_u2 (hx : 0 < x.im) : n21_D x (1 / (2 * z9_b x)) = n24_B2 x := by
  obtain ⟨e1, e2, -⟩ := n24_exp_u2 hx
  rw [(n21_D_eq_H hx _).2, e1, e2, n24_He_I hx, n24_Ho_I hx, n24_Hd_neg_one, n24_Hd_one,
    n24_B2]

/-- `D(−1/(2b)) = 𝓑₄`. -/
theorem n24_D_u4 (hx : 0 < x.im) : n21_D x (-(1 / (2 * z9_b x))) = n24_B4 x := by
  obtain ⟨e1, e2, -⟩ := n24_exp_u4 hx
  rw [(n21_D_eq_H hx _).2, e1, e2, n24_He_neg, n24_Ho_neg, n24_He_I hx, n24_Ho_I hx,
    n24_Hd_neg_three, n24_Hd_three, n24_B4]
  ring

/-- `D(b + 1/(2b)) = 𝓑₁`. -/
theorem n24_D_u1 (hx : 0 < x.im) : n21_D x (z9_b x + 1 / (2 * z9_b x)) = n24_B1 x := by
  obtain ⟨e1, e2, -⟩ := n24_exp_u1 hx
  rw [(n21_D_eq_H hx _).2, e1, e2, neg_neg, n24_He_Iq hx, n24_Ho_Iq hx, n24_Hd_one,
    n24_Hd_neg_one, n24_B1]

/-- `D(b − 1/(2b)) = 𝓑₃`. -/
theorem n24_D_u3 (hx : 0 < x.im) : n21_D x (z9_b x - 1 / (2 * z9_b x)) = n24_B3 x := by
  obtain ⟨e1, e2, -⟩ := n24_exp_u3 hx
  rw [(n21_D_eq_H hx _).2, e1, e2, neg_neg, n24_He_neg, n24_Ho_neg, n24_He_Iq hx,
    n24_Ho_Iq hx, n24_Hd_three, n24_Hd_neg_three, n24_B3]
  ring

/-! ### The constant -/

lemma n24_exp_neg_pi_four : cexp (-(π * I / 4)) = (1 - I) / (√2 : ℝ) := by
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [show -(π * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  field_simp
  linear_combination (1 - I) * hr2

/-- **The constant of v12 Theorem C is that of v10**: `c·p^{1/8} = κ/(2P)`. -/
theorem n24_c_kappa (hx : 0 < x.im) :
    n21_c x * qOf (-1 / x / 16) = n24_kappa x / (2 * n21_P x) := by
  have hb := z9_b_ne_zero hx
  have hq := norm_qOf_lt_one hx
  have hp := n21_p_norm_lt hx
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hr2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hA := QSeries.Analytic.qPochhammerInf_self_ne_zero hq
  have hB := qPochhammerInf_neg_self_ne_zero hq
  have hC := qPochhammerInf_self_sq_ne_zero hp
  have hD := QSeries.Analytic.qPochhammerInf_self_ne_zero (norm_sq_lt_one hp)
  have hth := theta4_eq_qPochhammerInf_div hq
  have hpsi := tsum_psi_eq_qPochhammerInf_div two_ne_zero hp
  have R1 := qPochhammerInf_self_dual hx
  rw [n24_qt_eq_sq, n21_c_cpow_neg_I hx] at R1
  have R2 := qPochhammerInf_neg_self_dual hx
  rw [show qOf (-1 / x / 2) = n21_p x from rfl] at R2
  have x1 : qOf (-x / 24) * qOf (x / 24) = 1 := by
    rw [← qOf_add, show -x / 24 + x / 24 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  have x2 : qOf (x / 8) = qOf (x / 24) ^ 3 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have x3 : qOf (x / 4) = qOf (x / 24) ^ 6 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have x4 : qOf (1 / x / 48) * qOf (-1 / x / 48) = 1 := by
    rw [← qOf_add, show 1 / x / 48 + -1 / x / 48 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  have x5 : qOf (-1 / x / 24) = qOf (-1 / x / 48) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have x6 : qOf (-1 / x / 16) = qOf (-1 / x / 48) ^ 3 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  rw [x5] at R1
  rw [n21_c, n24_kappa, n21_P, n6_c101_theta4, hth, n24_psi, hpsi, n24_exp_neg_pi_four, x2, x3,
    x5, x6]
  have ha : qOf (x / 24) ≠ 0 := qOf_ne_zero _
  have hd : qOf (-1 / x / 48) ≠ 0 := qOf_ne_zero _
  have ha' : qOf (-x / 24) = (qOf (x / 24))⁻¹ := eq_inv_of_mul_eq_one_left x1
  have hd' : qOf (1 / x / 48) = (qOf (-1 / x / 48))⁻¹ := eq_inv_of_mul_eq_one_left x4
  rw [ha', hd'] at R2
  rw [ha']
  generalize qOf (x / 24) = a at *
  generalize qOf (-1 / x / 48) = d at *
  generalize (qOf x; qOf x)_∞ = A at *
  generalize (-qOf x; qOf x)_∞ = B at *
  generalize (n21_p x; n21_p x ^ 2)_∞ = C at *
  generalize (n21_p x ^ 2; n21_p x ^ 2)_∞ = D at *
  generalize z9_b x = b at *
  generalize ((√2 : ℝ) : ℂ) = r at *
  have hI1 : (1 - I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hC' : C = B * a * d * r := by rw [R2]; field_simp
  have hD' : D = b * (1 - I) * a * A / (r * d ^ 2) := by
    have R1' : d ^ 2 * D * r = b * (1 - I) * (a * A) := by rw [R1]; field_simp
    rw [eq_div_iff (mul_ne_zero hr (pow_ne_zero 2 hd))]
    linear_combination R1'
  subst hC' hD'
  field_simp
  linear_combination (4 * I - 8) * I_sq - (r ^ 4 + 2 * r ^ 2 + 4) * hr2

/-! ### Theorem C -/

/-- The "in particular" clause of **Theorem C** of v12 (the four special values):
`I(1/(2b)) = c·p^{1/8}·𝓑₂`, `I(−1/(2b)) = c·p^{1/8}·𝓑₄`,
`I(b + 1/(2b)) = −i·c·q^{−1/4}·p^{1/8}·𝓑₁`, `I(b − 1/(2b)) = +i·c·q^{−1/4}·p^{1/8}·𝓑₃`, and
`c·p^{1/8} = κ/(2P)`.

[formalises: v12 Theorem C (the four special values and the constant)]

Scope: `I` is `n21_I x δ`, the integral over `L = e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b`;
`𝓑₁, …, 𝓑₄` of v6 §2 are `n24_B1, …, n24_B4`, `κ` of v10 is `n24_kappa`, `c`, `P` are `n21_c`,
`n21_P`; `p^{1/8} = e(−1/(16x))` is `qOf (-1 / x / 16)`, `q^{−1/4} = qOf (-x / 4)`;
`I(−1/(2b))` is written `I(−(1/(2b)))`. -/
theorem n24_thmC_special (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_I x δ (1 / (2 * z9_b x)) = n21_c x * qOf (-1 / x / 16) * n24_B2 x ∧
    n21_I x δ (-(1 / (2 * z9_b x))) = n21_c x * qOf (-1 / x / 16) * n24_B4 x ∧
    n21_I x δ (z9_b x + 1 / (2 * z9_b x)) =
      -I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) * n24_B1 x ∧
    n21_I x δ (z9_b x - 1 / (2 * z9_b x)) =
      I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) * n24_B3 x ∧
    n21_c x * qOf (-1 / x / 16) = n24_kappa x / (2 * n21_P x) := by
  refine ⟨?_, ?_, ?_, ?_, n24_c_kappa hx⟩
  · rw [n21_thmC hx hδ hδ', (n24_exp_u2 hx).2.2, n24_D_u2 hx]
  · rw [n21_thmC hx hδ hδ', (n24_exp_u4 hx).2.2, n24_D_u4 hx]
  · rw [n21_thmC hx hδ hδ', (n24_exp_u1 hx).2.2, n24_D_u1 hx]; ring
  · rw [n21_thmC hx hδ hδ', (n24_exp_u3 hx).2.2, n24_D_u3 hx]; ring

/-- **Theorem C** of v12 (the kernel-free integral). For every `u ∈ ℂ`,
`I(u) = c·e^{−πi·u²/2}·D(u)`. In particular `I(1/(2b)) = c·p^{1/8}·𝓑₂`,
`I(−1/(2b)) = c·p^{1/8}·𝓑₄`, `I(b + 1/(2b)) = −i·c·q^{−1/4}·p^{1/8}·𝓑₁`,
`I(b − 1/(2b)) = +i·c·q^{−1/4}·p^{1/8}·𝓑₃`, and `c·p^{1/8} = κ/(2P)`.

[formalises: v12 Theorem C]

Scope: `I` is `n21_I x δ`, the integral over `L = e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b`;
`c`, `D`, `P` are `n21_c`, `n21_D` (an absolutely convergent sum over `ℕ × ℕ`, `n21_D_eq_H`),
`n21_P`; `𝓑₁, …, 𝓑₄` of v6 §2 are `n24_B1, …, n24_B4` and `κ` of v10 is `n24_kappa`
(`MockTheta.N24Defs`); `p^{1/8} = e(−1/(16x))` is `qOf (-1 / x / 16)`,
`q^{−1/4} = qOf (-x / 4)`; `I(−1/(2b))` is written `I(−(1/(2b)))`. The proof of the formula
for `I(u)` is that of `MockTheta.N21.n21_thmC` (not the one of the text); the special values
follow as in the text from the parity split of `D` and v6 §1, the constant from Gauss'
products for `θ₄`, `ψ` and the transformation of `η`. -/
theorem n24_thmC (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    (∀ u : ℂ, n21_I x δ u = n21_c x * cexp (-(π * I * u ^ 2 / 2)) * n21_D x u) ∧
    n21_I x δ (1 / (2 * z9_b x)) = n21_c x * qOf (-1 / x / 16) * n24_B2 x ∧
    n21_I x δ (-(1 / (2 * z9_b x))) = n21_c x * qOf (-1 / x / 16) * n24_B4 x ∧
    n21_I x δ (z9_b x + 1 / (2 * z9_b x)) =
      -I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) * n24_B1 x ∧
    n21_I x δ (z9_b x - 1 / (2 * z9_b x)) =
      I * n21_c x * qOf (-x / 4) * qOf (-1 / x / 16) * n24_B3 x ∧
    n21_c x * qOf (-1 / x / 16) = n24_kappa x / (2 * n21_P x) :=
  ⟨fun u ↦ n21_thmC hx hδ hδ' u, n24_thmC_special hx hδ hδ'⟩

end MockTheta.N24
