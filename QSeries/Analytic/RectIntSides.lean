module

public import QSeries.Analytic.AltRectSum
import Mathlib.Tactic

/-!
# Boundary integrals over rectangles: linearity and bounds by the sides

For `rectInt g x₀ x₁ y₀ y₁` (the anticlockwise boundary integral over `[x₀, x₁] × [y₀, y₁]`):
it commutes with constant factors (`rectInt_const_mul`) and with finite sums when every summand
is integrable along the four sides (`rectInt_finset_sum`); its norm is at most the sum of the
integrals of bounds on the four sides (`norm_rectInt_le_of_bounds`). For `f` continuous, `f·A`
with the kernel `A = altKer` is integrable along the sides of `[−½, K + ½] × [−η, η]`
(`intervalIntegrable_sides_mul_altKer`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

lemma continuousAt_altKer {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : ContinuousAt altKer x := by
  unfold altKer
  exact (by fun_prop : Continuous fun x : ℂ ↦ cexp (π * I * x)).continuousAt.mul
    (continuousAt_sumKer hx)

lemma rectInt_const_mul (c : ℂ) (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectInt (fun z ↦ c * g z) x₀ x₁ y₀ y₁ = c * rectInt g x₀ x₁ y₀ y₁ := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- The integrability of `g` along the four sides of `[x₀, x₁] × [y₀, y₁]`. -/
def RectSidesIntegrable (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ ↦ g (x + y₀ * I)) volume x₀ x₁ ∧
    IntervalIntegrable (fun x : ℝ ↦ g (x + y₁ * I)) volume x₀ x₁ ∧
    IntervalIntegrable (fun y : ℝ ↦ g (x₁ + y * I)) volume y₀ y₁ ∧
    IntervalIntegrable (fun y : ℝ ↦ g (x₀ + y * I)) volume y₀ y₁

lemma rectInt_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ)
    (h : ∀ i ∈ s, RectSidesIntegrable (g i) x₀ x₁ y₀ y₁) :
    rectInt (fun z ↦ ∑ i ∈ s, g i z) x₀ x₁ y₀ y₁ = ∑ i ∈ s, rectInt (g i) x₀ x₁ y₀ y₁ := by
  unfold rectInt
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (h i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (h i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (h i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (h i hi).2.2.2)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- **The norm by the sides**: with bounds `u_b, u_t` on the horizontal sides (functions of
`x`) and `u_r, u_l` on the vertical sides (functions of `y`),
`‖∮ g‖ ≤ ∫u_b + ∫u_t + ∫u_r + ∫u_l`. -/
lemma norm_rectInt_le_of_bounds (g : ℂ → ℂ) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (ub ut ur ul : ℝ → ℝ) (hb : ∀ x ∈ Icc x₀ x₁, ‖g (x + y₀ * I)‖ ≤ ub x)
    (ht : ∀ x ∈ Icc x₀ x₁, ‖g (x + y₁ * I)‖ ≤ ut x)
    (hr : ∀ y ∈ Icc y₀ y₁, ‖g (x₁ + y * I)‖ ≤ ur y)
    (hl : ∀ y ∈ Icc y₀ y₁, ‖g (x₀ + y * I)‖ ≤ ul y)
    (hib : IntervalIntegrable ub volume x₀ x₁) (hit : IntervalIntegrable ut volume x₀ x₁)
    (hir : IntervalIntegrable ur volume y₀ y₁) (hil : IntervalIntegrable ul volume y₀ y₁) :
    ‖rectInt g x₀ x₁ y₀ y₁‖ ≤
      (∫ x in x₀..x₁, ub x) + (∫ x in x₀..x₁, ut x) + (∫ y in y₀..y₁, ur y) +
        ∫ y in y₀..y₁, ul y := by
  unfold rectInt
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hx
    (ae_of_all _ fun x hx' ↦ hb x (Ioc_subset_Icc_self hx')) hib
  have h2 := intervalIntegral.norm_integral_le_of_norm_le hx
    (ae_of_all _ fun x hx' ↦ ht x (Ioc_subset_Icc_self hx')) hit
  have h3 := intervalIntegral.norm_integral_le_of_norm_le hy
    (ae_of_all _ fun y hy' ↦ hr y (Ioc_subset_Icc_self hy')) hir
  have h4 := intervalIntegral.norm_integral_le_of_norm_le hy
    (ae_of_all _ fun y hy' ↦ hl y (Ioc_subset_Icc_self hy')) hil
  calc ‖(∫ x : ℝ in x₀..x₁, g (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, g (x + y₁ * I)) +
        I * (∫ y : ℝ in y₀..y₁, g (x₁ + y * I)) - I * (∫ y : ℝ in y₀..y₁, g (x₀ + y * I))‖
      ≤ ‖∫ x : ℝ in x₀..x₁, g (x + y₀ * I)‖ + ‖∫ x : ℝ in x₀..x₁, g (x + y₁ * I)‖ +
        ‖I * ∫ y : ℝ in y₀..y₁, g (x₁ + y * I)‖ + ‖I * ∫ y : ℝ in y₀..y₁, g (x₀ + y * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        linarith

/-- For `f` continuous, `f·A` is integrable along the sides of `[−½, K + ½] × [−η, η]`. -/
lemma intervalIntegrable_sides_mul_altKer {f : ℂ → ℂ} (hf : Continuous f) (K : ℕ) {η : ℝ}
    (hη : 0 < η) :
    RectSidesIntegrable (fun z ↦ f z * altKer z) (-1 / 2) (K + 1 / 2) (-η) η := by
  have hc : ∀ z : ℂ, (∀ n : ℤ, z ≠ n) → ContinuousAt (fun z ↦ f z * altKer z) z :=
    fun z hz ↦ hf.continuousAt.mul (continuousAt_altKer hz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s _ ↦
      hc _ (ne_int_of_im_ne (by simp; linarith))
  · exact intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s _ ↦
      hc _ (ne_int_of_im_ne (by simp; linarith))
  · exact intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s _ ↦
      hc _ (ne_int_of_re_half (k := K) (by simp))
  · exact intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s _ ↦
      hc _ (ne_int_of_re_half (k := -1) (by simp; norm_num))

end QSeries.Analytic
