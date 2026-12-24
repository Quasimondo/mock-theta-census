module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The Bloch–Wigner dilogarithm: conjugation and the real line

`Li₂(z) = Σ_{n≥1} zⁿ/n²` on the closed unit disc (`li2`), and the Bloch–Wigner dilogarithm

  `D(z) = Im Li₂(z) + arg(1 − z)·log|z|`   for `|z| ≤ 1`,
  `D(z) = −D(1/z)`                          for `|z| > 1`

(`blochWigner`). On the closed disc this is the usual formula (Zagier, *The dilogarithm function*,
§I.3, with the principal branches); outside it the inversion relation `D(1/z) = −D(z)` of the
Bloch–Wigner function is used as the definition, so that no analytic continuation of `Li₂` is
needed. `D(0) = 0` (with `log 0 = 0`).

Results: `D(z̄) = −D(z)` for every `z` (`blochWigner_conj`), hence `D(z) + D(z̄) = 0`, and
`D(x) = 0` for every real `x` (`blochWigner_ofReal`).

Not covered: continuity or real analyticity of `D` on `ℂ ∖ {0, 1}`, the five-term relation, the
agreement of the definition outside the disc with the continued formula.
-/

@[expose] public section

open Complex ComplexConjugate

namespace QSeries.Analytic

/-- `Li₂(z) = Σ_{n≥1} zⁿ/n²` (convergent for `|z| ≤ 1`). -/
noncomputable def li2 (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ 2

theorem li2_conj (z : ℂ) : li2 (conj z) = conj (li2 z) := by
  rw [li2, li2, ← Complex.star_def, tsum_star]
  refine tsum_congr fun n ↦ ?_
  rw [star_div₀, star_pow, star_pow, star_add, star_one]
  simp

theorem li2_ofReal_im (x : ℝ) : (li2 x).im = 0 := by
  have h := li2_conj (x : ℂ)
  rw [Complex.conj_ofReal] at h
  have := congrArg Complex.im h
  rw [Complex.conj_im] at this
  linarith

/-- The formula `Im Li₂(z) + arg(1 − z)·log|z|`, used for `|z| ≤ 1`. -/
noncomputable def bwDisc (z : ℂ) : ℝ := (li2 z).im + arg (1 - z) * Real.log ‖z‖

/-- The Bloch–Wigner dilogarithm: `bwDisc z` for `|z| ≤ 1`, `−bwDisc (1/z)` for `|z| > 1`. -/
noncomputable def blochWigner (z : ℂ) : ℝ := if ‖z‖ ≤ 1 then bwDisc z else -bwDisc z⁻¹

theorem bwDisc_conj {z : ℂ} (hz : ‖z‖ ≤ 1) : bwDisc (conj z) = -bwDisc z := by
  have harg : arg (1 - z) ≠ Real.pi := by
    rw [Ne, arg_eq_pi_iff]
    rintro ⟨h1, -⟩
    have : 1 < z.re := by simp at h1; linarith
    have := Complex.re_le_norm z
    linarith
  rw [bwDisc, bwDisc, li2_conj, Complex.conj_im, show (1 : ℂ) - conj z = conj (1 - z) by simp,
    arg_conj, ite_eq_right harg, Complex.norm_conj]
  ring

theorem bwDisc_ofReal {x : ℝ} (hx : |x| ≤ 1) : bwDisc x = 0 := by
  rw [bwDisc, li2_ofReal_im, show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    arg_ofReal_of_nonneg (by linarith [le_abs_self x]), zero_mul, add_zero]

/-- `D(z̄) = −D(z)`. -/
theorem blochWigner_conj (z : ℂ) : blochWigner (conj z) = -blochWigner z := by
  rw [blochWigner, blochWigner, Complex.norm_conj]
  split_ifs with h
  · exact bwDisc_conj h
  · have hz : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))
    rw [← map_inv₀, bwDisc_conj hz]

/-- `D(z) + D(z̄) = 0`. -/
theorem blochWigner_add_conj (z : ℂ) : blochWigner z + blochWigner (conj z) = 0 := by
  rw [blochWigner_conj]; ring

/-- `D` vanishes on the real line. -/
theorem blochWigner_ofReal (x : ℝ) : blochWigner x = 0 := by
  rw [blochWigner, Complex.norm_real, Real.norm_eq_abs]
  split_ifs with h
  · exact bwDisc_ofReal h
  · have hx : |x⁻¹| ≤ 1 := by
      rw [abs_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))
    rw [← Complex.ofReal_inv, bwDisc_ofReal hx, neg_zero]

end QSeries.Analytic
