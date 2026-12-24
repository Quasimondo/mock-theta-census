module

public import MockTheta.N46P344
import Mathlib.Tactic

/-!
# v252 Lemma P342 (2): the exact shift identity for even `X`

At `x = 1/X`, `b = √x`, with the state integral `I(u) = n29_FI δ x u` along `e^{−iδ}ℝ`
(`0 < δ < π/2`), the shift identity of `N46.n46_I_shift`,
`I(u − 1/b) = e^{2πiu/b − πi/x}·(I(u) + e^{πi/x}·I(u + 1/b))`, specialises for even `X`
(`e^{πi/x} = e^{πiX} = 1`) at `u = a/b` to `I((a − 1)/b) − z^X·I(a/b) = z^X·I((a + 1)/b)`,
`z^X = e^{2πiaX}`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.Z9 MockTheta.N29 MockTheta.N46

lemma n50_exp_even {X : ℕ} (hX : Even X) : cexp (π * I * X) = 1 := by
  obtain ⟨k, rfl⟩ := hX
  rw [show (π : ℂ) * I * ((k + k : ℕ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I]

/-- [formalises: v252 Lemma P342 (2, the shift identity)]

Scope: the integrals are `n29_FI δ x`, `x = 1/X = n46_xX X`, along `e^{−iδ}ℝ` with any
`0 < δ < π/2` (the text: `δ = 10°`), `b = √x = z9_b x`, `z^X = e^{2πiaX}`, and `a` is any real
number (the text: `0 < a < 1`); `X ≥ 2` even (`X = 0` is excluded by `0 < X`). Not formalised:
the consequence `F(z; e^{2πi/X}) = iPe^{−πia}[J(a/b) − z^X·I((a + 1)/b)]`, which combines the
identity with v22 Theorem 14 (not in Lean). -/
theorem n50_lemmaP342_two {X : ℕ} (hX : Even X) (hX0 : 0 < X) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < π / 2) (a : ℝ) :
    n29_FI δ (n46_xX X) ((a - 1) / z9_b (n46_xX X)) -
        cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) (a / z9_b (n46_xX X)) =
      cexp (2 * π * a * X * I) * n29_FI δ (n46_xX X) ((a + 1) / z9_b (n46_xX X)) := by
  have hx : 0 < n46_xX X := by unfold n46_xX; positivity
  set x := n46_xX X
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hβ0 : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hX1 : ((X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  have hxX : (x : ℂ) = ((X : ℂ))⁻¹ := by simp [x, n46_xX]
  have hx2 : (β : ℂ) ^ 2 = (X : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le, ← hxX]
  have h := n46_I_shift hx hδ0 hδ (a / β)
  have e1 : ((a / β : ℝ) : ℂ) - 1 / z9_b x = (a - 1) / z9_b x := by rw [hb]; push_cast; ring
  have e2 : ((a / β : ℝ) : ℂ) + 1 / z9_b x = (a + 1) / z9_b x := by rw [hb]; push_cast; ring
  have e3 : ((a / β : ℝ) : ℂ) = a / z9_b x := by rw [hb]; push_cast; ring
  have hP : cexp (π * I / x) = 1 := by
    rw [hxX, div_inv_eq_mul]; exact n50_exp_even hX
  have hK : cexp (2 * π * I * ((a / β : ℝ) : ℂ) / z9_b x - π * I / x) =
      cexp (2 * π * a * X * I) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, hP]
    have : 2 * π * I * ((a / β : ℝ) : ℂ) / z9_b x = 2 * π * a * X * I := by
      have hX2 : (X : ℂ) = ((β : ℂ) ^ 2)⁻¹ := by rw [hx2, inv_inv]
      rw [hb, hX2]; push_cast; field_simp
    rw [this]; ring
  rw [e1, e2, hK, e3, hP] at h
  rw [h]; ring

end MockTheta.N50
