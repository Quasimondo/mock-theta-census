module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The exact algebra inside v182 Observation M58 (d) and v188 Observation M77

Most of the observations of v176–v188 are numerical; two contain small exact statements.

* v182 M58 (d): `d1152(e^{−t}) ~ (C/t)·e^{π²/(30t)}` with `C = πφ/√((1 + s)(3 + s))`, `s = 1/φ²`.
  Exact part: `(1 + s)(3 + s) = (50 − 14√5)/4`, so `C/π = 2φ/√(50 − 14√5)`, and the norm
  `(50 − 14√5)(50 + 14√5) = 1520 = 16·95` is neither a rational square nor `5` times one.
* v188 M77: `G(φ) = −2i/(φ³√((1 + s)(3 + s)))` and `2πi·G(φ) = 4C/φ⁴` with the same `C`.
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N75

/-- `s = 1/φ²`. -/
def n75_s : ℝ := goldenRatio⁻¹ ^ 2

/-- The constant `C = πφ/√((1 + s)(3 + s))` of d1152 at `q = 1` (v182). -/
def n75_C : ℝ := π * goldenRatio / √((1 + n75_s) * (3 + n75_s))

lemma n75_s_eq : n75_s = (3 - √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [n75_s, inv_pow, goldenRatio]
  have hpos : (0 : ℝ) < ((1 + √5) / 2) ^ 2 := by positivity
  field_simp
  nlinarith [h5]

lemma n75_prod_eq : (1 + n75_s) * (3 + n75_s) = (50 - 14 * √5) / 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [n75_s_eq]
  linear_combination h5 / 4

lemma n75_norm_1520 : (50 - 14 * √5) * (50 + 14 * √5) = 1520 ∧ (1520 : ℕ) = 16 * 95 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨by linear_combination (-196) * h5, by norm_num⟩

lemma n75_not_sq_1520 : (∀ r : ℚ, r * r ≠ 1520) ∧ ∀ r : ℚ, 5 * (r * r) ≠ 1520 := by
  have h1 : ¬ ∃ r : ℚ, r * r = 1520 := by
    rw [Rat.exists_mul_self]; decide +kernel
  have h2 : ¬ ∃ r : ℚ, r * r = 304 := by
    rw [Rat.exists_mul_self]; decide +kernel
  refine ⟨fun r hr ↦ h1 ⟨r, hr⟩, fun r hr ↦ h2 ⟨r, by linarith⟩⟩

/-- Scope: the exact algebra of (d): `C/π = 2φ/√(50 − 14√5)` and the norm `1520 = 16·95` of
`50 − 14√5`, neither a rational square nor `5` times one. Not formalised: the asymptotic expansion,
the numerical values of `C, a₁, a₂`, the Galois-theoretic conclusion (non-normal quartic field)
and the heuristic argument against modularity.
[formalises: v182 Observation M58 (the algebra of d)] -/
theorem n75_M58_d :
    n75_C / π = 2 * goldenRatio / √(50 - 14 * √5) ∧
      (50 - 14 * √5) * (50 + 14 * √5) = 1520 ∧ (1520 : ℕ) = 16 * 95 ∧
      (∀ r : ℚ, r * r ≠ 1520) ∧ ∀ r : ℚ, 5 * (r * r) ≠ 1520 := by
  refine ⟨?_, n75_norm_1520.1, n75_norm_1520.2, n75_not_sq_1520.1, n75_not_sq_1520.2⟩
  have hpos : 0 < 50 - 14 * √5 := by
    have : √5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [n75_C, n75_prod_eq, Real.sqrt_div hpos.le, show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have := Real.pi_pos
  have : 0 < √(50 - 14 * √5) := Real.sqrt_pos.2 hpos
  field_simp

/-- Scope: `G(φ) = −2i/(φ³√((1 + s)(3 + s)))` as in the text, `C` the constant of d1152 at
`q = 1` of v182: the identity `2πi·G(φ) = 4C/φ⁴`. Not formalised: the fit of `T₃`, the saddle
constants `G(−1/φ)`, `G(φ)` as coefficients of `φ(−1/N)`, and the interpretation.
[formalises: v188 Observation M77 (the identity for G at the golden ratio)] -/
theorem n75_M77_G :
    2 * π * Complex.I * (-2 * Complex.I /
        (goldenRatio ^ 3 * √((1 + n75_s) * (3 + n75_s)) : ℝ)) =
      4 * (n75_C : ℂ) / (goldenRatio : ℂ) ^ 4 := by
  have hφ : (goldenRatio : ℂ) ≠ 0 := by exact_mod_cast goldenRatio_ne_zero
  have hP : 0 < (1 + n75_s) * (3 + n75_s) := by
    have : 0 ≤ n75_s := by rw [n75_s]; positivity
    positivity
  have hq : (√((1 + n75_s) * (3 + n75_s)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hP).ne'
  rw [n75_C]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

end MockTheta.N75
