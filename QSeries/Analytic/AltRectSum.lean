module

public import QSeries.Analytic.RectSum
import Mathlib.Tactic

/-!
# Alternating sums as boundary integrals over rectangles

The kernel `A(x) = e^{πix}/(e^{2πix} − 1) = 1/(2i·sin πx)` (`altKer`) has simple poles at the
integers with residue `(−1)^m/(2πi)`. For `f` holomorphic on a neighbourhood of the closed
rectangle `[−½, K + ½] × [−η, η]` (`η > 0`), the anticlockwise boundary integral of `f·A` is
`Σ_{m=0}^{K} (−1)^m f(m)` (`alt_sum_eq_rectInt`). This is `sum_eq_rectInt_mul_sumKer` applied to
`x ↦ e^{πi(x−1)}f(x − 1)`, shifted by one.

Values and bounds: on `Re x = −½`, `A(−½ + iy) = i/(2cosh πy)` (`altKer_left`); on the lines
`Re x ∈ ℤ + ½`, `|A| ≤ 1` (`norm_altKer_le_one_of_re_half`); off the real axis
`|A(x)| ≤ e^{−π|Im x|}/(1 − e^{−2π|Im x|})` (`norm_altKer_le`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

/-- The kernel `A(x) = e^{πix}/(e^{2πix} − 1) = 1/(2i·sin πx)`. -/
def altKer (x : ℂ) : ℂ := cexp (π * I * x) * sumKer x

lemma norm_exp_pi_I (x : ℂ) : ‖cexp (π * I * x)‖ = Real.exp (-(π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- On `Re x = −½`: `A(−½ + iy) = i/(2cosh πy)`. -/
lemma altKer_left (y : ℝ) :
    altKer (((-1 / 2 : ℝ) : ℂ) + y * I) = I / (2 * Real.cosh (π * y)) := by
  have e1 : cexp (π * I * (((-1 / 2 : ℝ) : ℂ) + y * I)) = -I * Real.exp (-(π * y)) := by
    rw [show (π : ℂ) * I * (((-1 / 2 : ℝ) : ℂ) + y * I) =
        ((-(π * y) : ℝ) : ℂ) + -(π / 2 * I) by
        push_cast; ring_nf; rw [I_sq]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp,
      Complex.inv_I]
    ring
  have e2 : cexp (2 * π * I * (((-1 / 2 : ℝ) : ℂ) + y * I)) = -Real.exp (-(2 * π * y)) := by
    have := exp_two_pi_I_of_re_half (x := ((-1 / 2 : ℝ) : ℂ) + y * I) (k := -1)
      (by simp; norm_num)
    rw [this]; simp
  have hc : (Real.cosh (π * y) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have hp : (1 : ℂ) + Real.exp (-(2 * π * y)) ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + Real.exp (-(2 * π * y)) ≠ 0 by positivity)
  rw [altKer, sumKer, e1, e2]
  have hch : (Real.cosh (π * y) : ℂ) * 2 * Real.exp (-(π * y)) =
      1 + Real.exp (-(2 * π * y)) := by
    rw [Real.cosh_eq]; push_cast
    have h1 : cexp (π * y) * cexp (-(π * y)) = 1 := by rw [← Complex.exp_add]; simp
    have h2 : cexp (-(2 * π * y)) = cexp (-(π * y)) * cexp (-(π * y)) := by
      rw [← Complex.exp_add]; ring_nf
    rw [h2]; linear_combination h1
  have h2 : -((Real.exp (-(2 * π * y)) : ℝ) : ℂ) - 1 = -(1 + Real.exp (-(2 * π * y))) := by ring
  rw [h2, ← hch]
  have he : (Real.exp (-(π * y)) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  field_simp

/-- On the lines `Re x ∈ ℤ + ½`: `|A(x)| ≤ 1`. -/
lemma norm_altKer_le_one_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) :
    ‖altKer x‖ ≤ 1 := by
  rw [altKer, norm_mul, norm_exp_pi_I, sumKer, exp_two_pi_I_of_re_half hx]
  have : -((Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) - 1 =
      -((1 + Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_inv_le_iff₀ (by positivity), one_mul]
  -- `e^{−πy} ≤ 1 + e^{−2πy}`
  have h := Real.exp_pos (-(2 * π * x.im))
  have h2 : Real.exp (-(π * x.im)) ^ 2 = Real.exp (-(2 * π * x.im)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  nlinarith [sq_nonneg (Real.exp (-(π * x.im)) - 1)]

/-- Off the real axis: `|A(x)| ≤ e^{−π|Im x|}/(1 − e^{−2π|Im x|})`. -/
lemma norm_altKer_le {x : ℂ} (hx : x.im ≠ 0) :
    ‖altKer x‖ ≤ Real.exp (-(π * |x.im|)) / (1 - Real.exp (-(2 * π * |x.im|))) := by
  set y := x.im with hy
  have hay : 0 < |y| := abs_pos.2 hx
  have hlt : Real.exp (-(2 * π * |y|)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  have hd : 0 < 1 - Real.exp (-(2 * π * |y|)) := by linarith
  rw [altKer, norm_mul, norm_exp_pi_I, sumKer, norm_inv]
  have hlow : |Real.exp (-(2 * π * y)) - 1| ≤ ‖cexp (2 * π * I * x) - 1‖ := by
    have := abs_norm_sub_norm_le (cexp (2 * π * I * x)) 1
    rwa [norm_exp_two_pi_I, norm_one] at this
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [abs_of_neg hneg] at hd ⊢
    have h1 : 1 < Real.exp (-(2 * π * y)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
    rw [abs_of_pos (by linarith)] at hlow
    have hpos' : 0 < ‖cexp (2 * π * I * x) - 1‖ := lt_of_lt_of_le (by linarith) hlow
    rw [mul_inv_le_iff₀ hpos', div_mul_eq_mul_div, le_div_iff₀ hd]
    -- `e^{−πy}(1 − e^{2πy}) = e^{πy}(e^{−2πy} − 1) ≤ e^{πy}‖…‖`
    have e1 : Real.exp (-(π * y)) * (1 - Real.exp (-(2 * π * -y))) =
        Real.exp (-(π * -y)) * (Real.exp (-(2 * π * y)) - 1) := by
      rw [mul_sub, mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [e1]
    exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  · rw [abs_of_pos hpos] at hd ⊢
    have h1 : Real.exp (-(2 * π * y)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    rw [abs_of_neg (by linarith)] at hlow
    have hpos' : 0 < ‖cexp (2 * π * I * x) - 1‖ := lt_of_lt_of_le (by linarith) hlow
    rw [mul_inv_le_iff₀ hpos', div_mul_eq_mul_div, le_div_iff₀ hd]
    nlinarith [Real.exp_pos (-(π * y))]

/-- A horizontal shift of a rectangle: `∮_{R+1} G(x − 1) dx = ∮_R G`. -/
lemma rectInt_comp_sub_one (G : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectInt (fun x ↦ G (x - 1)) (x₀ + 1) (x₁ + 1) y₀ y₁ = rectInt G x₀ x₁ y₀ y₁ := by
  simp only [rectInt]
  have h1 : ∀ y : ℝ, (∫ x : ℝ in (x₀ + 1)..(x₁ + 1), G ((x : ℂ) + y * I - 1)) =
      ∫ x : ℝ in x₀..x₁, G ((x : ℂ) + y * I) := by
    intro y
    rw [← intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ G ((x : ℂ) + y * I - 1)) 1]
    congr 1; funext x; congr 1; push_cast; ring
  have h2 : ∀ x' : ℝ, (fun y : ℝ ↦ G (((x' + 1 : ℝ) : ℂ) + y * I - 1)) =
      fun y : ℝ ↦ G ((x' : ℂ) + y * I) := by
    intro x'; funext y; congr 1; push_cast; ring
  rw [h1, h1, h2, h2]

/-- **Alternating sums as boundary integrals.** For `f` holomorphic on an open set containing
the closed rectangle `[−½, K + ½] × [−η, η]`, `η > 0`:
`Σ_{m=0}^{K} (−1)^m f(m) = ∮ f(x)·A(x) dx` over the boundary of the rectangle (anticlockwise). -/
theorem alt_sum_eq_rectInt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {η : ℝ} (hη : 0 < η) (K : ℕ)
    (hR : ∀ x : ℂ, -1 / 2 ≤ x.re → x.re ≤ K + 1 / 2 → |x.im| ≤ η → x ∈ U) :
    ∑ m ∈ Finset.range (K + 1), (-1) ^ m * f m =
      rectInt (fun x ↦ f x * altKer x) (-1 / 2) (K + 1 / 2) (-η) η := by
  set U' : Set ℂ := (fun x ↦ x - 1) ⁻¹' U with hU'
  have hU'o : IsOpen U' := hU.preimage (by fun_prop)
  set F : ℂ → ℂ := fun x ↦ f (x - 1) * cexp (π * I * (x - 1)) with hF
  have hFd : DifferentiableOn ℂ F U' := by
    intro x hx
    have h1 : DifferentiableAt ℂ f (x - 1) := hf.differentiableAt (hU.mem_nhds hx)
    have h2 : DifferentiableAt ℂ (fun x : ℂ ↦ f (x - 1)) x :=
      h1.comp x ((differentiableAt_id).sub_const 1)
    exact (h2.mul (by fun_prop)).differentiableWithinAt
  have hR' : ∀ x : ℂ, 1 / 2 ≤ x.re → x.re ≤ ((K + 1 : ℕ) : ℝ) + 1 / 2 → |x.im| ≤ η → x ∈ U' := by
    intro x h1 h2 h3
    change x - 1 ∈ U
    refine hR _ (by simp; linarith) (by simp; push_cast at h2; linarith) (by simpa using h3)
  have hs := sum_eq_rectInt_mul_sumKer hU'o hFd hη (K + 1) hR'
  have hl : ∑ j ∈ Finset.range (K + 1), F ((j : ℂ) + 1) =
      ∑ m ∈ Finset.range (K + 1), (-1) ^ m * f m := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hF, add_sub_cancel_right]
    rw [show (π : ℂ) * I * j = j * (π * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    ring
  have hr : (fun x ↦ F x * sumKer x) = fun x ↦ (fun x ↦ f x * altKer x) (x - 1) := by
    funext x
    simp only [hF, altKer]
    rw [← sumKer_add_one (x - 1), sub_add_cancel]; ring
  rw [← hl, hs, hr]
  have := rectInt_comp_sub_one (fun x ↦ f x * altKer x) (-1 / 2) (K + 1 / 2) (-η) η
  convert this using 2 <;> push_cast <;> ring

end QSeries.Analytic
