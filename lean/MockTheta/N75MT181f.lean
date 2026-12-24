module

public import MockTheta.N75MT181e
public import QSeries.Analytic.AltRectSum
import Mathlib.Tactic

/-!
# v178 Theorem 181: the contour integral for one residue class

`Σ_{m=0}^{K} (−1)^m g_r(m − J) = ∮ g_r(x − J)·A(x) dx` over the rectangle
`[−½, K + ½] × [−η, η]`, `η = Θ₀/(N²t)` (`n75_m_contour`), and bounds on its sides: horizontal
(`n75_m_hor_int`), left (`n75_m_left_int`), right (`n75_m_right_le`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ} {α δ b : ℤ}

lemma n75_m_G_diff (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (σ : ℂ) {t : ℝ} (ht : 0 < t)
    (g r : ℕ) : Differentiable ℂ (n75_m_G M ζ α δ b σ t g r) := by
  have hD := n75_m_D_diff hζ hM ht r
  unfold n75_m_G n75_m_Phi
  fun_prop

/-- The contour identity. -/
lemma n75_m_contour (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (σ : ℂ) {t : ℝ} (ht : 0 < t)
    (g r J K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∑ m ∈ Finset.range (K + 1), (-1) ^ m * n75_m_G M ζ α δ b σ t g r ((m : ℂ) - J) =
      rectInt (fun x ↦ n75_m_G M ζ α δ b σ t g r (x - J) * altKer x) (-1 / 2) (K + 1 / 2)
        (-η) η := by
  have hd := n75_m_G_diff (α := α) (δ := δ) (b := b) hζ hM σ ht g r
  exact alt_sum_eq_rectInt (f := fun x ↦ n75_m_G M ζ α δ b σ t g r (x - J)) isOpen_univ
    (fun x _ ↦ ((hd (x - J)).comp x ((differentiableAt_id).sub_const _)).differentiableWithinAt)
    hη K (fun _ _ _ _ ↦ Set.mem_univ _)

lemma n75_m_int_exp {a b c J : ℝ} (hab : a ≤ b) (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - J))) ≤ Real.exp (-(c * (a - J))) / c := by
  have h : ∫ x in a..b, Real.exp (-(c * (x - J))) =
      -Real.exp (-(c * (b - J))) / c - -Real.exp (-(c * (a - J))) / c := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun x : ℝ ↦ -(c * (x - J))) (-(c * 1)) x :=
        (((hasDerivAt_id x).sub_const J).const_mul c).neg
      have h2 := (h1.exp).neg.div_const c
      convert h2 using 1
      field_simp
    · exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(c * (x - J)))).intervalIntegrable _ _
  rw [h]
  have : 0 ≤ Real.exp (-(c * (b - J))) / c := by positivity
  rw [neg_div, neg_div]
  linarith

/-- The horizontal sides. -/
theorem n75_m_hor_int (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (hα : 1 ≤ α) {σ : ℂ}
    (hσ : σ ^ 2 = 1) (J : ℕ) :
    ∃ C c₁ : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g r : ℕ, r < 2 * M → ∀ K : ℕ,
      ∀ y₀ : ℝ, (2 * M : ℝ) ^ 2 * t * |y₀| = n75_Θ0 α →
      ‖∫ x in (-1 / 2 : ℝ)..(K + 1 / 2), n75_m_G M ζ α δ b σ t g r ((x + y₀ * I) - J) *
          altKer (x + y₀ * I)‖ ≤
        C / t ^ p * Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (c₁ * (g * t)) := by
  obtain ⟨C, c₁, p, hC, hG⟩ := n75_m_G_hor (δ := δ) (b := b) hζ hM hα hσ J
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨C * Real.exp ((2 * M : ℝ) ^ 2 * (J + 1 / 2)) / (2 * M : ℝ) ^ 2, c₁, p + 1,
    by positivity, fun t ht ht1 g r hr K y₀ hy₀ ↦ ?_⟩
  have hN2 : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hΘ0 := n75_m_Θ0_pos hα
  have hy0 : y₀ ≠ 0 := by
    rintro rfl; simp at hy₀; linarith
  set B : ℝ := C / t ^ p *
    Real.exp ((n75_W α b (2 * M * (g * t)) + n75_κ0 α) / ((2 * M : ℝ) ^ 2 * t)) *
      Real.exp (c₁ * (g * t)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hab : (-1 / 2 : ℝ) ≤ K + 1 / 2 := by
    have : (0 : ℝ) ≤ K := K.cast_nonneg
    linarith
  have hpt : ∀ x : ℝ, x ∈ Set.Ioc (-1 / 2 : ℝ) (K + 1 / 2) →
      ‖n75_m_G M ζ α δ b σ t g r ((x + y₀ * I) - J) * altKer (x + y₀ * I)‖ ≤
        B * Real.exp (-((2 * M : ℝ) ^ 2 * t * (x - J))) := by
    intro x hx
    have hre : ((x : ℂ) + y₀ * I - J).re = x - J := by simp
    have him : ((x : ℂ) + y₀ * I - J).im = y₀ := by simp
    have h1 := hG t ht ht1 g r hr ((x : ℂ) + y₀ * I - J) (by rw [hre]; linarith [hx.1])
      (by rw [him]; exact hy₀)
    rw [hre, him] at h1
    have h2 := norm_altKer_le (x := (x : ℂ) + y₀ * I) (by simpa using hy0)
    have him2 : ((x : ℂ) + y₀ * I).im = y₀ := by simp
    rw [him2] at h2
    rw [norm_mul]
    calc _ ≤ ‖n75_m_G M ζ α δ b σ t g r ((x + y₀ * I) - J)‖ *
          (Real.exp (-(π * |y₀|)) / (1 - Real.exp (-(2 * π * |y₀|)))) := by gcongr
      _ ≤ _ := h1
  have hint := intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hpt)
    ((by fun_prop : Continuous fun x : ℝ ↦
      B * Real.exp (-((2 * M : ℝ) ^ 2 * t * (x - J)))).intervalIntegrable (μ := volume) _ _)
  refine hint.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h3 := n75_m_int_exp (a := -1 / 2) (b := K + 1 / 2) (J := J) hab hN2
  have h4 : Real.exp (-((2 * M : ℝ) ^ 2 * t * (-1 / 2 - J))) / ((2 * M : ℝ) ^ 2 * t) ≤
      Real.exp ((2 * M : ℝ) ^ 2 * (J + 1 / 2)) / (2 * M : ℝ) ^ 2 * (1 / t) := by
    rw [div_mul_div_comm, mul_one]
    apply div_le_div_of_nonneg_right _ hN2.le
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ J + 1 / 2 := by positivity
    have : (2 * M : ℝ) ^ 2 * t * (J + 1 / 2) ≤ (2 * M : ℝ) ^ 2 * (J + 1 / 2) := by
      have := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ (2 * M : ℝ) ^ 2)
      nlinarith
    linarith
  calc B * ∫ x in (-1 / 2 : ℝ)..(K + 1 / 2), Real.exp (-((2 * M : ℝ) ^ 2 * t * (x - J)))
      ≤ B * (Real.exp ((2 * M : ℝ) ^ 2 * (J + 1 / 2)) / (2 * M : ℝ) ^ 2 * (1 / t)) := by
        gcongr
        exact h3.trans h4
    _ = _ := by rw [hB, pow_succ]; field_simp; ring

end MockTheta.N75
