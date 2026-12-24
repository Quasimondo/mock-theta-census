module

public import MockTheta.N21Thm17
import Mathlib.Tactic

/-!
# v96 Theorem 101 (= v93 Observation M10): the constants of the law at `a = ½`, `a = ½ + x`

With `ν₀^{el}(a, x) = −(e^{πi/4}/2π)·e^{−πia − πia/x + πi/(6x) − πix/3}`, the coefficients
`2πi·ν₀^{el}·I(v)` and `−2πi·ν₀^{el}·p·I(v + 1/b)` at `(a, v) = (½, 0)` and `(½ + x, b)` are the
entries of `N = (2/√5)·[−s₂, s₁; s₁, s₂]` times `q^{−e_j}·p^{2e_k}`, `e₁ = 11/60`, `e₂ = 59/60`.
This follows from Proposition M of v24 (`N21.n21_propM`) and (B1) of v12 (`N21.n21_B1`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular MockTheta.N21
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {x : ℂ} {δ : ℝ}

/-- `ν₀^{el}(a, x) = −(e^{πi/4}/2π)·e^{−πia − πia/x + πi/(6x) − πix/3}` (v96 §2). -/
def n73f_nuel (a x : ℂ) : ℂ :=
  -(cexp (π * I / 4) / (2 * π)) *
    cexp (-(π * I * a) - π * I * a / x + π * I / (6 * x) - π * I * x / 3)

lemma n73f_I_exp : I = cexp (π * I / 2) := by
  rw [show (π : ℂ) * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma n73f_negI_exp : -I = cexp (3 * π * I / 2) := by
  rw [show (3 : ℂ) * π * I / 2 = π * I / 2 + π * I by ring, Complex.exp_add, ← n73f_I_exp,
    Complex.exp_pi_mul_I]
  ring

lemma n73f_two_pi_nu (a x : ℂ) :
    2 * π * I * n73f_nuel a x = -I * cexp (π * I / 4) *
      cexp (-(π * I * a) - π * I * a / x + π * I / (6 * x) - π * I * x / 3) := by
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [n73f_nuel]; field_simp

lemma n73f_eps : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
  rw [← Complex.exp_add]; simp

/-- (B1) at `u = v − 1/b` for `v = 0`, `b`: `p·I(v − 1/b) = p²·I(v) + p·I(v + 1/b)`. -/
lemma n73f_R (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (v : ℂ)
    (hv : cexp (2 * π * I * v / z9_b x) = 1) :
    n21_p x * n21_I x δ (v - 1 / z9_b x) =
      n21_p x ^ 2 * n21_I x δ v + n21_p x * n21_I x δ (v + 1 / z9_b x) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hbb : z9_b x ^ 2 = x := z9_b_sq hx
  have hp := n21_p_ne x
  have h := (n21_B1 hx hδ hδ' (v - 1 / z9_b x)).1
  rw [show v - 1 / z9_b x + 1 / z9_b x = v by ring,
    show v - 1 / z9_b x + 2 / z9_b x = v + 1 / z9_b x by ring] at h
  have he : cexp (2 * π * I * (v - 1 / z9_b x) / z9_b x) = n21_p x ^ 2 := by
    rw [show 2 * π * I * (v - 1 / z9_b x) / z9_b x =
        2 * π * I * v / z9_b x + 2 * (-(π * I / x)) by
      have hxi : 1 / x = 1 / z9_b x ^ 2 := by rw [hbb]
      rw [div_eq_mul_one_div (π * I) x, hxi]; field_simp; ring,
      Complex.exp_add, hv, n21_p_eq, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [h, he]
  field_simp

/-- **Theorem 101** of v96 (Observation M10 of v93): for `Im x > 0`, with `e₁ = 11/60`,
`e₂ = 59/60`, `s_j = sin(jπ/5)`, `N = (2/√5)·[−s₂, s₁; s₁, s₂]`, and for `j = 1` (`a = ½`, `v = 0`),
`j = 2` (`a = ½ + x`, `v = b`):
`2πi·ν₀^{el}·I(v) = N_{j1}·e^{−2πix·e_j}·e^{−2πi·e₁/x}`,
`−2πi·ν₀^{el}·p·I(v + 1/b) = N_{j2}·e^{−2πix·e_j}·e^{−2πi·e₂/x}`, and
`2πi·ν₀^{el}·[p²·I(v) − p·I(v − 1/b)]` equals the second expression.

Scope: `Im x > 0` only (the text extends to the cut plane `ℂ′` by analytic continuation, and
restates the result below the axis as `x·A`, `x·B` of Observation M10; neither is formalised).
`I` is `n21_I x δ`, the integral over `L = e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b`, `p = n21_p x`,
`e^{2πiα x} = qOf (α·x)`. The input (M) is Proposition M of v24 (`n21_propM`, proved).

[formalises: v96 Theorem 101 (Im x > 0)] -/
theorem n73f_theorem101 (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    (2 * π * I * n73f_nuel (1 / 2) x * n21_I x δ 0 =
        -(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) * x) * qOf (-(11 / 60) / x) ∧
      -(2 * π * I * n73f_nuel (1 / 2) x * n21_p x * n21_I x δ (1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x) ∧
      2 * π * I * n73f_nuel (1 / 2) x * (n21_p x ^ 2 * n21_I x δ 0 -
          n21_p x * n21_I x δ (0 - 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x)) ∧
    (2 * π * I * n73f_nuel (1 / 2 + x) x * n21_I x δ (z9_b x) =
        2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) * x) * qOf (-(11 / 60) / x) ∧
      -(2 * π * I * n73f_nuel (1 / 2 + x) x * n21_p x * n21_I x δ (z9_b x + 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x) ∧
      2 * π * I * n73f_nuel (1 / 2 + x) x * (n21_p x ^ 2 * n21_I x δ (z9_b x) -
          n21_p x * n21_I x δ (z9_b x - 1 / z9_b x)) =
        2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x)) := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have hbb : z9_b x ^ 2 = x := z9_b_sq hx
  obtain ⟨m0, m1, mb, mb1⟩ := n21_propM hx hδ hδ'
  have hp : n21_p x = qOf (-1 / x / 2) := rfl
  have k := n73f_eps
  set C := (2 : ℂ) / ((√5 : ℝ) : ℂ)
  set E1 := cexp (-(π * I * (1 / 2)) - π * I * (1 / 2) / x + π * I / (6 * x) - π * I * x / 3)
  set E2 := cexp (-(π * I * (1 / 2 + x)) - π * I * (1 / 2 + x) / x + π * I / (6 * x) -
    π * I * x / 3)
  -- the exponential identities
  have e1 : I * E1 * qOf (-x / 60) * qOf (-1 / x / 60) =
      qOf (-(11 / 60) * x) * qOf (-(11 / 60) / x) := by
    rw [n73f_I_exp]; simp only [E1, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have e2 : I * E1 * qOf (-1 / x / 2) * qOf (-x / 60) * qOf (19 * (-1 / x) / 60) =
      qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x) := by
    rw [n73f_I_exp]; simp only [E1, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have e3 : -I * E2 * qOf (-19 * x / 60) * qOf (-1 / x / 60) =
      qOf (-(59 / 60) * x) * qOf (-(11 / 60) / x) := by
    rw [n73f_negI_exp]; simp only [E2, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  have e4 : -I * E2 * qOf (-1 / x / 2) * qOf (-19 * x / 60) * qOf (19 * (-1 / x) / 60) =
      qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x) := by
    rw [n73f_negI_exp]; simp only [E2, qOf, ← Complex.exp_add]; congr 1; field_simp; ring
  -- (R) at v = 0 and v = b
  have r0 := n73f_R hx hδ hδ' 0 (by simp)
  have rb := n73f_R hx hδ hδ' (z9_b x) (by
    rw [show 2 * π * I * z9_b x / z9_b x = 2 * π * I by field_simp]; exact Complex.exp_two_pi_mul_I)
  rw [zero_add] at r0
  have hν1 := n73f_two_pi_nu (1 / 2) x
  have hν2 := n73f_two_pi_nu (1 / 2 + x) x
  set c4 := cexp (π * I / 4)
  set ε := cexp (-(π * I / 4))
  set s1 := ((Real.sin (π / 5) : ℝ) : ℂ)
  set s2 := ((Real.sin (2 * π / 5) : ℝ) : ℂ)
  have A1 : 2 * π * I * n73f_nuel (1 / 2) x * n21_I x δ 0 =
      -(C * s2) * qOf (-(11 / 60) * x) * qOf (-(11 / 60) / x) := by
    rw [hν1, m0]
    linear_combination (-(C * s2) * I * E1 * qOf (-x / 60) * qOf (-1 / x / 60)) * k +
      (-(C * s2)) * e1
  have A2 : -(2 * π * I * n73f_nuel (1 / 2) x * n21_p x * n21_I x δ (1 / z9_b x)) =
      C * s1 * qOf (-(11 / 60) * x) * qOf (-(59 / 60) / x) := by
    rw [hν1, m1, hp]
    linear_combination
      (C * s1 * I * E1 * qOf (-1 / x / 2) * qOf (-x / 60) * qOf (19 * (-1 / x) / 60)) * k +
      (C * s1) * e2
  have B1 : 2 * π * I * n73f_nuel (1 / 2 + x) x * n21_I x δ (z9_b x) =
      C * s1 * qOf (-(59 / 60) * x) * qOf (-(11 / 60) / x) := by
    rw [hν2, mb]
    linear_combination (C * s1 * (-I) * E2 * qOf (-19 * x / 60) * qOf (-1 / x / 60)) * k +
      (C * s1) * e3
  have B2 : -(2 * π * I * n73f_nuel (1 / 2 + x) x * n21_p x * n21_I x δ (z9_b x + 1 / z9_b x)) =
      C * s2 * qOf (-(59 / 60) * x) * qOf (-(59 / 60) / x) := by
    rw [hν2, mb1, hp]
    linear_combination
      (C * s2 * (-I) * E2 * qOf (-1 / x / 2) * qOf (-19 * x / 60) * qOf (19 * (-1 / x) / 60)) *
        k + (C * s2) * e4
  refine ⟨⟨A1, A2, ?_⟩, ⟨B1, B2, ?_⟩⟩
  · rw [← A2]; linear_combination (-(2 * π * I * n73f_nuel (1 / 2) x)) * r0
  · rw [← B2]; linear_combination (-(2 * π * I * n73f_nuel (1 / 2 + x) x)) * rb

end MockTheta.N73

end
