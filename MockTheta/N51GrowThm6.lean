module

public import MockTheta.N51GrowExp
import Mathlib.Tactic

/-!
# v19 Theorem 6, growing half: the constants at `a = ½`

At `a = ½`: `W = e^{2πi/3}` (`W² + W = −1 = e^{−πi}`), `w₀ = 2πi/3`, `r₀ = 0`,
`V(w₀) = −5π²/12 − i·Cl₂(π/3)` (`n51_gm_half_V`), and the main term of v22 Theorem 13 (a),
`(1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}`, equals `(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}`
(`n51_gm_half_M`; principal roots, `t = −2πix`, `x > 0`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49

lemma n51_gm_half_W_eq : cexp (2 * π * I / 3) = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * I := by
  rw [show 2 * (π : ℂ) * I / 3 = ((π - π / 3 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n51_gm_half_W :
    cexp (2 * π * I / 3) ^ 2 + cexp (2 * π * I / 3) = cexp (-(2 * π * I * (1 / 2 : ℝ))) ∧
      0 < (cexp (2 * π * I / 3)).im := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : cexp (-(2 * π * I * (1 / 2 : ℝ))) = -1 := by
    rw [show -(2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = -(π * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [e, n51_gm_half_W_eq]
  refine ⟨?_, by simp⟩
  apply Complex.ext <;> simp [sq] <;> nlinarith

lemma n51_gm_half_log : Complex.log (cexp (2 * π * I / 3)) = 2 * π * I / 3 := by
  apply Complex.log_exp
  · simp; nlinarith [Real.pi_pos]
  · simp; nlinarith [Real.pi_pos]

/-- `V(2πi/3) = −5π²/12 − i·Cl₂(π/3)` at `a = ½`. -/
lemma n51_gm_half_V :
    n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3))) =
      -(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ) := by
  have hm : -cexp (2 * π * I / 3) = cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [n51_gm_half_W_eq, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hn : ‖cexp (((-(π / 3) : ℝ) : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hne : cexp (((-(π / 3) : ℝ) : ℂ) * I) ≠ 1 := by
    rw [← hm, n51_gm_half_W_eq]
    intro h
    have := congrArg Complex.re h
    simp at this; norm_num at this
  rw [n51_gV, n51_gm_half_log, hm, Li2c_eq_Li2 hn.le hne, Li2_exp, Cc2_neg, Cl2_neg,
    Cc2_eq (by positivity) (by nlinarith [Real.pi_pos])]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The principal square root in polar form. -/
lemma n51_gm_sqrt_polar {R θ : ℝ} (hR : 0 < R) (h1 : -π < θ) (h2 : θ ≤ π) :
    ((R : ℂ) * cexp (θ * I)) ^ (1 / 2 : ℂ) = (Real.sqrt R : ℂ) * cexp ((θ / 2 : ℝ) * I) := by
  have hne : (R : ℂ) * cexp (θ * I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hR.ne') (Complex.exp_ne_zero _)
  rw [cpow_def_of_ne_zero hne, log_ofReal_mul hR (Complex.exp_ne_zero _),
    log_exp (by simpa using h1) (by simpa using h2), Real.sqrt_eq_rpow,
    ofReal_cpow hR.le, cpow_def_of_ne_zero (by exact_mod_cast hR.ne'), ← Complex.exp_add,
    ofReal_log hR.le]
  congr 1
  push_cast; ring

lemma n51_gm_sqrt3 : Real.sqrt (Real.sqrt 3) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **The main term at `a = ½`**: `(1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2} =
(t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}`, `V″(w₀) = −(1 + 2W)/(1 + W)`, `W = e^{2πi/3}`. -/
lemma n51_gm_half_M {x : ℝ} (hx : 0 < x) :
    1 / (2 * π * z9_b x) * (-I) * (2 * π * (-2 * π * I * x) /
      (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) =
    (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
      cexp (-(π * I / 12)) * (1 / z9_b x) := by
  have hpi := Real.pi_pos
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h3c : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hb : z9_b (x : ℂ) = (Real.sqrt x : ℂ) := n29_b_real hx
  have hbne : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  -- the two radicands in polar form
  have e1 : 2 * π * (-2 * π * I * x) /
      (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3))) =
      ((4 * π ^ 2 * x / Real.sqrt 3 : ℝ) : ℂ) * cexp ((π / 3 : ℝ) * I) := by
    rw [n51_gm_half_W_eq, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hd : (1 + 2 * (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I)) = (Real.sqrt 3 : ℂ) * I := by
      push_cast; ring
    rw [hd]
    have hW1 : (1 + (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I)) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    field_simp
    push_cast
    have h33 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast h3s
    field_simp
    ring
  have e2 : -2 * π * I * x / (2 * π) = (x : ℂ) * cexp ((-(π / 2) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp; push_cast; ring
  rw [e1, e2, n51_gm_sqrt_polar (by positivity) (by linarith) (by linarith),
    n51_gm_sqrt_polar hx (by linarith) (by linarith), hb]
  have hR : Real.sqrt (4 * π ^ 2 * x / Real.sqrt 3) =
      2 * π * Real.sqrt x * (3 : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [Real.sqrt_div' _ h3.le, n51_gm_sqrt3, Real.sqrt_mul' _ hx.le,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hpi.le, Real.rpow_neg (by norm_num)]
    norm_num
    ring
  rw [hR]
  have hI : -I = cexp ((-(π / 2) : ℝ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
  have hexp : -I * cexp (((π / 3 / 2 : ℝ) : ℂ) * I) =
      cexp (((-(π / 2) / 2 : ℝ) : ℂ) * I) * cexp (-(π * I / 12)) := by
    rw [hI, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcast : ((2 * π * Real.sqrt x * (3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) =
      2 * π * (Real.sqrt x : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) := by push_cast; ring
  rw [hcast]
  calc 1 / (2 * π * (Real.sqrt x : ℂ)) * -I * (2 * π * (Real.sqrt x : ℂ) *
        ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) * cexp ((π / 3 / 2 : ℝ) * I))
      = ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) * (-I * cexp ((π / 3 / 2 : ℝ) * I)) := by
        field_simp
    _ = _ := by
        rw [hexp]; push_cast; field_simp

end MockTheta.N51
