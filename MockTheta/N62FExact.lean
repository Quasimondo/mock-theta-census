module

public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# The four exact formulas behind v19 Theorem 8 (`z = −1` and `z = −q`, `T = 1`)

Notation of v12, v18: `Im x > 0`, `q = e(x)`, `p = e(−1/(2x))`, `b = √x`, `P = n21_P x`,
`I = n21_I x δ`, `J = n21_J x δ`, `W(p) = 𝒲(1; p)`, `W₃(p) = 𝒲(p²; p)` (`n21_W`), `F_a`, `F_b`
(`n21_Fa`, `n21_Fb`), `ψ₁* = F(−1)`, `ψ₀* = q·F(−q)`, `f₁* = F̌(−1)`, `f₀* = F̌(−1/q)`
(`n21_F`, `n21_Fc`), `q^{1/2} = e(x/2)`.

* `n62_f_T`: at `a = ½` and `a = ½ + x` the dual variable `T = p·e^{2πia/x}` is `1`;
* `n62_f_exact`: (v19 §6.1, from v18 Theorem Z with `T = 1` and v12 (B2), (B3))
  - `ψ₁* = P·J(1/(2b)) − P·I(−1/(2b))·W(p) + P·I(1/(2b))·p·W₃(p)`,
  - `ψ₀* = q^{1/2}·P·[J(b + 1/(2b)) − I(b − 1/(2b))·W(p) + I(b + 1/(2b))·p·W₃(p)]`,
  - `f₁* = 2P·[J(1/(2b)) − I(1/(2b))·F_b(p) + I(−1/(2b))·F_a(p)]`,
  - `f₀* = 2q^{1/2}·P·[J(b + 1/(2b)) − I(b + 1/(2b))·F_b(p) + I(b − 1/(2b))·F_a(p)]`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21

variable {x : ℂ} {δ : ℝ}

/-- `p·e^{2πia/x} = 1` for `a = ½ + kx`, `k ∈ ℕ`. -/
lemma n62_f_T (hx : 0 < x.im) (k : ℕ) :
    n21_p x * cexp (2 * π * I * (1 / 2 + k * x) / x) = 1 := by
  have hx0 : x ≠ 0 := z9_ne_zero hx
  rw [n21_p, qOf, ← Complex.exp_add]
  have e : 2 * π * I * (-1 / x / 2) + 2 * π * I * (1 / 2 + k * x) / x = 2 * π * I * k := by
    field_simp; ring
  rw [e, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

lemma n62_f_T_u (hx : 0 < x.im) (k : ℕ) :
    n21_p x * cexp (2 * π * I * ((1 / 2 + k * x) / z9_b x) / z9_b x) = 1 := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have key : ∀ b : ℂ, b ≠ 0 → 2 * π * I * ((1 / 2 + k * b ^ 2) / b) / b =
      2 * π * I * (1 / 2 + k * b ^ 2) / b ^ 2 := fun b hb ↦ by field_simp
  have e := key (z9_b x) hb
  rw [h2] at e
  rw [e]; exact n62_f_T hx k

/-- **The four exact formulas** at `z = −1` and `z = −q`. -/
theorem n62_f_exact (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    n21_F (qOf x) (-1) = n21_P x * n21_J x δ (1 / (2 * z9_b x)) -
        n21_P x * n21_I x δ (-1 / (2 * z9_b x)) * n21_W (n21_p x) 1 +
        n21_P x * n21_I x δ (1 / (2 * z9_b x)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2)) ∧
    qOf x * n21_F (qOf x) (-qOf x) = qOf (x / 2) * n21_P x *
        (n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
          n21_I x δ (z9_b x - 1 / (2 * z9_b x)) * n21_W (n21_p x) 1 +
          n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * n21_P x * (n21_J x δ (1 / (2 * z9_b x)) -
        n21_I x δ (1 / (2 * z9_b x)) * n21_Fb (n21_p x) +
        n21_I x δ (-1 / (2 * z9_b x)) * n21_Fa (n21_p x)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) = 2 * qOf (x / 2) * n21_P x *
        (n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
          n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * n21_Fb (n21_p x) +
          n21_I x δ (z9_b x - 1 / (2 * z9_b x)) * n21_Fa (n21_p x)) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hx0 : x ≠ 0 := z9_ne_zero hx
  have hT0 := n62_f_T hx 0
  have hT1 := n62_f_T hx 1
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hT0 hT1
  obtain ⟨-, Zd0, Zs0, -⟩ := n21_thmZ hx hδ hδ' (1 / 2)
  obtain ⟨-, Zd1, Zs1, -⟩ := n21_thmZ hx hδ hδ' (1 / 2 + x)
  rw [hT0] at Zd0 Zs0
  rw [hT1] at Zd1 Zs1
  -- the values of `e^{±πia}`, `e^{±2πia}`
  have eA : cexp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
    rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, exp_pi_mul_I]
  have eB : cexp (-(π * I * (1 / 2 : ℂ))) = -I := by
    rw [show -(π * I * (1 / 2 : ℂ)) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; push_cast; ring
  have eC : cexp (π * I * (1 / 2 : ℂ)) = I := by
    rw [show π * I * (1 / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  have eD : cexp (-(2 * π * I * (1 / 2 : ℂ))) = -1 := by
    rw [show -(2 * π * I * (1 / 2 : ℂ)) = -(π * I) by ring, Complex.exp_neg, exp_pi_mul_I]
    norm_num
  have hq2 : qOf (x / 2) ^ 2 = qOf x := by
    rw [qOf, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eA1 : cexp (2 * π * I * (1 / 2 + x)) = -qOf x := by
    rw [mul_add, Complex.exp_add, eA, qOf]; ring
  have eB1 : cexp (-(π * I * (1 / 2 + x))) = -I * (qOf (x / 2))⁻¹ := by
    rw [mul_add, neg_add, Complex.exp_add, eB, qOf, ← Complex.exp_neg]; congr 2; ring
  have eC1 : cexp (π * I * (1 / 2 + x)) = I * qOf (x / 2) := by
    rw [mul_add, Complex.exp_add, eC, qOf]; congr 2; ring
  have eD1 : cexp (-(2 * π * I * (1 / 2 + x))) = -(qOf x)⁻¹ := by
    rw [mul_add, neg_add, Complex.exp_add, eD, qOf, Complex.exp_neg]; ring
  have hq0 : qOf (x / 2) ≠ 0 := qOf_ne_zero _
  -- the arguments `a/b`, `(a ± 1)/b`
  have u1 : (1 / 2 : ℂ) / z9_b x = 1 / (2 * z9_b x) := by field_simp
  have u2 : ((1 / 2 : ℂ) - 1) / z9_b x = -1 / (2 * z9_b x) := by field_simp; ring
  have u3 : (1 / 2 + x) / z9_b x = z9_b x + 1 / (2 * z9_b x) := by
    have key : ∀ b : ℂ, b ≠ 0 → (1 / 2 + b ^ 2) / b = b + 1 / (2 * b) := fun b hb ↦ by
      field_simp; ring
    have := key (z9_b x) hb; rwa [h2] at this
  have u4 : ((1 / 2 + x) - 1) / z9_b x = z9_b x - 1 / (2 * z9_b x) := by
    have key : ∀ b : ℂ, b ≠ 0 → ((1 / 2 + b ^ 2) - 1) / b = b - 1 / (2 * b) := fun b hb ↦ by
      field_simp; ring
    have := key (z9_b x) hb; rwa [h2] at this
  have u5 : ((1 / 2 : ℂ) + 1) / z9_b x = 1 / (2 * z9_b x) + 1 / z9_b x := by field_simp
  have u6 : ((1 / 2 + x) + 1) / z9_b x = z9_b x + 1 / (2 * z9_b x) + 1 / z9_b x := by
    have key : ∀ b : ℂ, b ≠ 0 → ((1 / 2 + b ^ 2) + 1) / b = b + 1 / (2 * b) + 1 / b :=
      fun b hb ↦ by field_simp; ring
    have := key (z9_b x) hb; rwa [h2] at this
  rw [eA, eB, u1, u2] at Zs0
  rw [eD, eC, u1, u5] at Zd0
  rw [eA1, eB1, u3, u4] at Zs1
  rw [eD1, eC1, u3, u6] at Zd1
  -- (B2) and (B3) at `u = 1/(2b)` and `u = b + 1/(2b)`
  have T0 := n62_f_T_u hx 0
  have T1 := n62_f_T_u hx 1
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at T0 T1
  rw [u1] at T0
  rw [u3] at T1
  have B2a := (n21_B2 hx hδ hδ' (1 / (2 * z9_b x))).2
  have B3a := (n21_B3 hx hδ hδ' T0).2
  have B2b := (n21_B2 hx hδ hδ' (z9_b x + 1 / (2 * z9_b x))).2
  have B3b := (n21_B3 hx hδ hδ' T1).2
  rw [T0] at B2a
  rw [T1] at B2b
  have v1 : 1 / (2 * z9_b x) - 1 / z9_b x = -1 / (2 * z9_b x) := by field_simp; ring
  have v2 : z9_b x + 1 / (2 * z9_b x) - 1 / z9_b x = z9_b x - 1 / (2 * z9_b x) := by
    field_simp; ring
  rw [v1] at B3a
  rw [v2] at B3b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Zs0]
    simp only [mul_one]
    linear_combination (-(n21_P x) * (n21_J x δ (1 / (2 * z9_b x)) -
      n21_I x δ (-1 / (2 * z9_b x)) * n21_W (n21_p x) 1 +
      n21_p x * n21_I x δ (1 / (2 * z9_b x)) * n21_W (n21_p x) (n21_p x ^ 2))) * I_sq
  · rw [Zs1]
    simp only [mul_one]
    have hqq : qOf x = qOf (x / 2) * qOf (x / 2) := by rw [← hq2]; ring
    have hinv : qOf (x / 2) * (qOf (x / 2))⁻¹ = 1 := mul_inv_cancel₀ hq0
    set B := n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      n21_I x δ (z9_b x - 1 / (2 * z9_b x)) * n21_W (n21_p x) 1 +
      n21_p x * n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * n21_W (n21_p x) (n21_p x ^ 2)
    rw [hqq]
    linear_combination (-(I ^ 2) * n21_P x * B * qOf (x / 2)) * hinv +
      (-(n21_P x) * B * qOf (x / 2)) * I_sq
  · rw [Zd0]
    have e : n21_I x δ (1 / (2 * z9_b x)) * n21_G0 (n21_p x) 1 -
        n21_I x δ (1 / (2 * z9_b x) + 1 / z9_b x) * n21_G1 (n21_p x) 1 =
        n21_I x δ (1 / (2 * z9_b x)) * n21_Fb (n21_p x) -
          n21_I x δ (-1 / (2 * z9_b x)) * n21_Fa (n21_p x) := by rw [← B2a, B3a]
    linear_combination (-2 * n21_P x) * e + (-2 * n21_P x * (n21_J x δ
      (1 / (2 * z9_b x)) - n21_I x δ (1 / (2 * z9_b x)) * n21_G0 (n21_p x) 1 +
      n21_I x δ (1 / (2 * z9_b x) + 1 / z9_b x) * n21_G1 (n21_p x) 1)) * I_sq
  · rw [Zd1]
    have e : n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * n21_G0 (n21_p x) 1 -
        n21_I x δ (z9_b x + 1 / (2 * z9_b x) + 1 / z9_b x) * n21_G1 (n21_p x) 1 =
        n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * n21_Fb (n21_p x) -
          n21_I x δ (z9_b x - 1 / (2 * z9_b x)) * n21_Fa (n21_p x) := by rw [← B2b, B3b]
    linear_combination (-2 * n21_P x * qOf (x / 2)) * e +
      (-2 * qOf (x / 2) * n21_P x * (n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      n21_I x δ (z9_b x + 1 / (2 * z9_b x)) * n21_G0 (n21_p x) 1 +
      n21_I x δ (z9_b x + 1 / (2 * z9_b x) + 1 / z9_b x) * n21_G1 (n21_p x) 1)) * I_sq

end MockTheta.N62
