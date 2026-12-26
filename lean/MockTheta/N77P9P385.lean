module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v279 Lemma P385: the linear margins of block `A-2` on `0 ≤ a ≤ 0.16`

At `γ = 83°` the linear margins of `H̃_a` (`c₋ = 1 + a`, `c₊ = −a`) are
`2π(1 + a)cos 83° − (log 2)sin 83° ≥ 0.07775 > 0.077` and
`−2πa cos 83° + (log 2)sin 83° ≥ 0.56546 > 0.077` for `0 ≤ a ≤ 0.16`
(`n77_p9_lemmaP385_margins`). The bound `|H̃_a(s)| ≤ C_U e^{−0.077|s|}` that the text derives
from these through v276 Lemma P377 (3) is not formalised (Lemma P377 (3) is not).
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N77

/-- **v279 Lemma P385**, the arithmetic: the two linear margins at `γ = 83°` exceed `0.077`
uniformly on `0 ≤ a ≤ 0.16`.

Scope: the margins only (with the numerical values `0.0776` and `0.5654` as lower bounds);
the integrand bound of block `A-2` on the enlarged range, which needs v276 Lemma P377 (3), is not
formalised.
[formalises: v279 Lemma P385 (the linear margins)] -/
theorem n77_p9_lemmaP385_margins {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 0.16) :
    0.0776 ≤ 2 * π * (1 + a) * cos (83 / 180 * π) - log 2 * sin (83 / 180 * π) ∧
    0.5654 ≤ -(2 * π * a * cos (83 / 180 * π)) + log 2 * sin (83 / 180 * π) := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  set y : ℝ := 7 / 180 * π with hy
  have hy1 : 0.122173 ≤ y := by rw [hy]; linarith
  have hy2 : y ≤ 0.122174 := by rw [hy]; linarith
  have hc : cos (83 / 180 * π) = sin y := by
    rw [hy, ← cos_pi_div_two_sub]; congr 1; ring
  have hs : sin (83 / 180 * π) = cos y := by
    rw [hy, ← sin_pi_div_two_sub]; congr 1; ring
  have hya : |y| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hsb := sin_bound hya
  have hcb := cos_bound hya
  rw [abs_of_pos (by linarith : (0 : ℝ) < y)] at hsb hcb
  rw [abs_le] at hsb hcb
  have hy0 : (0 : ℝ) ≤ 0.122173 := by norm_num
  have p4 := pow_le_pow_left₀ (hy0.trans hy1) hy2 4
  have p5 := pow_le_pow_left₀ (hy0.trans hy1) hy2 5
  have p3b := pow_le_pow_left₀ (hy0.trans hy1) hy2 3
  have p3a := pow_le_pow_left₀ hy0 hy1 3
  have p2b := pow_le_pow_left₀ (hy0.trans hy1) hy2 2
  have p2a := pow_le_pow_left₀ hy0 hy1 2
  norm_num at p5 p4 p3b p3a p2b p2a
  have hs1 : 0.121855 ≤ sin y := by linarith
  have hs2 : sin y ≤ 0.121883 := by linarith
  have hc1 : 0.992524 ≤ cos y := by linarith
  have hc2 : cos y ≤ 0.99255 := by linarith
  have hl1 := log_two_gt_d9
  have hl2 := log_two_lt_d9
  rw [hc, hs]
  have k1 : 2 * 3.141592 * 0.121855 ≤ 2 * π * sin y := by nlinarith
  have k2 : log 2 * cos y ≤ 0.6931471808 * 0.99255 := by nlinarith
  have k3 : 0.6931471803 * 0.992524 ≤ log 2 * cos y := by nlinarith
  have k4 : 2 * π * a * sin y ≤ 2 * 3.141593 * 0.16 * 0.121883 := by
    have : π * sin y ≤ 3.141593 * 0.121883 := by nlinarith
    nlinarith
  have k5 : 0 ≤ 2 * π * a * sin y := by positivity
  constructor
  · have : 2 * π * (1 + a) * sin y = 2 * π * sin y + 2 * π * a * sin y := by ring
    rw [this]; norm_num at k1 k2 ⊢; linarith
  · norm_num at k3 k4 ⊢; linarith

end MockTheta.N77
