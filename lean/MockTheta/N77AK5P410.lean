module

public import MockTheta.N77AK4P410
public import QSeries.Analytic.BesselKHyperbolic
public import QSeries.Analytic.BinomialRemainder
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# v289 Lemma P410 (1): the Green's-form integral of Cohen's Maass form along vertical rays

Cohen's `u(τ) = Σ_n T(n)√y·K₀(π|n|y/12)e^{πinx/12}` on `ℍ` (`τ = x + iy`, `K₀ = coshMoment 0`;
`n77_ak5_u`), the Wirtinger derivatives `∂_τ = ½(∂ₓ − i∂_y)`, `∂_τ̄ = ½(∂ₓ + i∂_y)` defined from
the real partial derivatives (`n77_ak5_dt`, `n77_ak5_dtb`), the Lewis–Zagier Green's form
`[u, v] = u_τ v dτ + u v_τ̄ dτ̄` integrated along a path (`n77_ak5_green`), and
`r_z(τ) = (Im τ/((τ − z)(τ̄ − z)))^{1/2}` (principal branch; `n77_ak5_r`), which near the vertical
ray above `z` (`z ∈ ℍ`) or above `z̄` (`z ∈ ℍ₋`) is the branch of the text.

Along the vertical ray `τ = Re z + iy`, `y > |Im z|`, the Green's form of each Fourier mode is the
one-mode integrand `QSeries.Analytic.besselKMode` (`n77_ak5_integrand_upper`, `…_lower`), whose
integral is `−(π/4)(1 + s/α)e^{−αa}` (`QSeries.Analytic.integral_besselKMode`); summing over `n`
(Fubini, `|T(n)| ≤ 210|n|`) gives `f(z) = −(2/π)∫_z^{i∞}[u, r_z]` and
`f(z) = (2/π)∫_{z̄}^{i∞}[r_z, u]` (`n77_ak5_P410_one`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

/-! ### Definitions -/

/-- `α_n = π|n|/12`. -/
def n77_ak5_al (n : ℤ) : ℝ := π * |(n : ℝ)| / 12

/-- **Cohen's Maass form** `u(x + iy) = Σ_n T(n)√y·K₀(π|n|y/12)e^{πinx/12}`. -/
def n77_ak5_u (τ : ℂ) : ℂ :=
  ∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) τ.im : ℂ) * cexp (π * I * n * τ.re / 12)

/-- The partial derivative `∂ₓF(τ)`. -/
def n77_ak5_dx (F : ℂ → ℂ) (τ : ℂ) : ℂ := deriv (fun t : ℝ ↦ F (τ + t)) 0

/-- The partial derivative `∂_yF(τ)`. -/
def n77_ak5_dy (F : ℂ → ℂ) (τ : ℂ) : ℂ := deriv (fun t : ℝ ↦ F (τ + t * I)) 0

/-- The Wirtinger derivative `∂_τF = ½(∂ₓF − i∂_yF)`. -/
def n77_ak5_dt (F : ℂ → ℂ) (τ : ℂ) : ℂ := (n77_ak5_dx F τ - I * n77_ak5_dy F τ) / 2

/-- The Wirtinger derivative `∂_τ̄F = ½(∂ₓF + i∂_yF)`. -/
def n77_ak5_dtb (F : ℂ → ℂ) (τ : ℂ) : ℂ := (n77_ak5_dx F τ + I * n77_ak5_dy F τ) / 2

/-- **The Green's form integral** `∫_γ [F, G] = ∫_γ (F_τ G dτ + F G_τ̄ dτ̄)` along `γ : S → ℂ`. -/
def n77_ak5_green (F G : ℂ → ℂ) (γ : ℝ → ℂ) (S : Set ℝ) : ℂ :=
  ∫ t in S, (n77_ak5_dt F (γ t) * G (γ t) * deriv γ t +
    F (γ t) * n77_ak5_dtb G (γ t) * conj (deriv γ t))

/-- `r_z(τ) = (Im τ/((τ − z)(τ̄ − z)))^{1/2}` (principal branch). -/
def n77_ak5_r (z τ : ℂ) : ℂ := ((τ.im : ℂ) / ((τ - z) * (conj τ - z))) ^ (1 / 2 : ℂ)

/-! ### Bounds and summability -/

lemma n77_ak5_T_zero : n77_ak2_T 0 = 0 := by
  rw [n77_ak2_T, n77_ak2_T_zero]; simp

lemma n77_ak5_summable (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ ‖n77_ak2_T n‖ * |(n : ℝ)| ^ p * Real.exp (-(c * |(n : ℝ)|)) := by
  have hk : (0 : ℝ) < 24 * √2 := by positivity
  have h := (n77_ak2_D.summable_mul_exp (p : ℝ) (b := c * (24 * √2)) (by positivity)).mul_left
    ((24 * √2) ^ p)
  refine h.congr fun n ↦ ?_
  simp only [n77_ak2_D]
  rw [Real.rpow_natCast, abs_div, abs_of_pos hk, div_pow]
  have : c * (24 * √2) * (|(n : ℝ)| / (24 * √2)) = c * |(n : ℝ)| := by field_simp
  rw [this]
  field_simp

/-- `|T(n)|K_j(α_n t) ≤ |T(n)|·e^{πy₁/12}K_j(πy₁/12)·e^{−(πy₁/12)|n|}` for `t ≥ y₁ > 0`. -/
lemma n77_ak5_K_bound (j : ℕ) {y₁ t : ℝ} (hy₁ : 0 < y₁) (ht : y₁ ≤ t) (n : ℤ) :
    ‖n77_ak2_T n‖ * coshMoment j (n77_ak5_al n * t) ≤ ‖n77_ak2_T n‖ *
      (Real.exp (π / 12 * y₁) * coshMoment j (π / 12 * y₁)) *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [n77_ak5_T_zero]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hs : 0 < π / 12 * y₁ := by positivity
  have hst : π / 12 * y₁ ≤ n77_ak5_al n * t := by
    rw [n77_ak5_al]
    have : π / 12 * y₁ ≤ π / 12 * t := by gcongr
    nlinarith [Real.pi_pos]
  have h := coshMoment_le_exp j hs hst
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
  rw [mul_comm (Real.exp (π / 12 * y₁)), mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (coshMoment_nonneg _ _)
  rw [n77_ak5_al]
  have : π * |(n : ℝ)| / 12 * y₁ ≤ π * |(n : ℝ)| / 12 * t := by gcongr
  nlinarith [Real.pi_pos]

lemma n77_ak5_norm_e (n : ℤ) (x : ℝ) : ‖cexp (π * I * n * (x : ℂ) / 12)‖ = 1 := by
  rw [show (π : ℂ) * I * n * (x : ℂ) / 12 = ((π * n * x / 12 : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma n77_ak5_al_nonneg (n : ℤ) : 0 ≤ n77_ak5_al n := by rw [n77_ak5_al]; positivity

lemma n77_ak5_al_pos {n : ℤ} (hn : n ≠ 0) : 0 < n77_ak5_al n := by
  rw [n77_ak5_al]
  have : (0 : ℝ) < |(n : ℝ)| := by simpa using hn
  positivity

/-- `‖T(n)‖·√y·K₀(α_n y)` is bounded by a summable sequence, uniformly in `y ∈ [y₁, y₂]`. -/
lemma n77_ak5_sqrtK0_bound {y₁ y₂ t : ℝ} (hy₁ : 0 < y₁) (ht1 : y₁ ≤ t) (ht2 : t ≤ y₂) (n : ℤ) :
    ‖n77_ak2_T n‖ * |sqrtK0 (n77_ak5_al n) t| ≤ √y₂ * (Real.exp (π / 12 * y₁) *
      coshMoment 0 (π / 12 * y₁)) * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by
  have h := abs_sqrtK0_le (α := n77_ak5_al n) ht2
  have hb := n77_ak5_K_bound 0 hy₁ ht1 n
  calc ‖n77_ak2_T n‖ * |sqrtK0 (n77_ak5_al n) t|
      ≤ ‖n77_ak2_T n‖ * (√y₂ * coshMoment 0 (n77_ak5_al n * t)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = √y₂ * (‖n77_ak2_T n‖ * coshMoment 0 (n77_ak5_al n * t)) := by ring
    _ ≤ √y₂ * (‖n77_ak2_T n‖ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁)) *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by gcongr
    _ = _ := by ring

lemma n77_ak5_sqrtK0D_bound {y₁ y₂ t : ℝ} (hy₁ : 0 < y₁) (ht1 : y₁ ≤ t) (ht2 : t ≤ y₂)
    (n : ℤ) :
    ‖n77_ak2_T n‖ * |sqrtK0D (n77_ak5_al n) t| ≤
      (2 * √y₁)⁻¹ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁)) *
        (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) +
      π / 12 * √y₂ * (Real.exp (π / 12 * y₁) * coshMoment 1 (π / 12 * y₁)) *
        (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by
  have h := abs_sqrtK0D_le (n77_ak5_al_nonneg n) hy₁ ht1 ht2
  have hb0 := n77_ak5_K_bound 0 hy₁ ht1 n
  have hb1 := n77_ak5_K_bound 1 hy₁ ht1 n
  have hs1 : 0 ≤ (2 * √y₁)⁻¹ := by positivity
  have hs2 : 0 ≤ π / 12 * √y₂ * |(n : ℝ)| := by positivity
  calc ‖n77_ak2_T n‖ * |sqrtK0D (n77_ak5_al n) t|
      ≤ ‖n77_ak2_T n‖ * ((2 * √y₁)⁻¹ * coshMoment 0 (n77_ak5_al n * t) +
          n77_ak5_al n * √y₂ * coshMoment 1 (n77_ak5_al n * t)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (2 * √y₁)⁻¹ * (‖n77_ak2_T n‖ * coshMoment 0 (n77_ak5_al n * t)) +
          π / 12 * √y₂ * |(n : ℝ)| * (‖n77_ak2_T n‖ * coshMoment 1 (n77_ak5_al n * t)) := by
        rw [n77_ak5_al]; ring
    _ ≤ (2 * √y₁)⁻¹ * (‖n77_ak2_T n‖ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁)) *
          Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) +
        π / 12 * √y₂ * |(n : ℝ)| * (‖n77_ak2_T n‖ * (Real.exp (π / 12 * y₁) *
          coshMoment 1 (π / 12 * y₁)) * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by
        gcongr
    _ = _ := by ring

/-! ### Partial derivatives of `u` -/

lemma n77_ak5_u_shift_x (τ : ℂ) : (fun t : ℝ ↦ n77_ak5_u (τ + t)) = fun t : ℝ ↦
    ∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) τ.im : ℂ) *
      cexp (π * I * n * ((τ.re + t : ℝ) : ℂ) / 12) := by
  funext t
  simp [n77_ak5_u]

lemma n77_ak5_u_shift_y (τ : ℂ) : (fun t : ℝ ↦ n77_ak5_u (τ + t * I)) = fun t : ℝ ↦
    ∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) (τ.im + t) : ℂ) *
      cexp (π * I * n * (τ.re : ℂ) / 12) := by
  funext t
  simp [n77_ak5_u]

/-- `∂ₓu(τ) = Σ T(n)√y·K₀(α_n y)·(πin/12)e^{πinx/12}`. -/
theorem n77_ak5_dx_u {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ak5_dx n77_ak5_u τ = ∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) τ.im : ℂ) *
      (π * I * n / 12) * cexp (π * I * n * (τ.re : ℂ) / 12) := by
  set y := τ.im
  set C := Real.exp (π / 12 * y) * coshMoment 0 (π / 12 * y)
  have hterm : ∀ (n : ℤ) (t : ℝ), HasDerivAt (fun t : ℝ ↦ n77_ak2_T n *
      (sqrtK0 (n77_ak5_al n) y : ℂ) * cexp (π * I * n * ((τ.re + t : ℝ) : ℂ) / 12))
      (n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
        (π * I * n / 12) * cexp (π * I * n * ((τ.re + t : ℝ) : ℂ) / 12)) t := by
    intro n t
    have h1 : HasDerivAt (fun t : ℝ ↦ ((τ.re + t : ℝ) : ℂ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add τ.re).ofReal_comp
    have h2 := ((h1.const_mul (π * I * n)).div_const 12).cexp
    have h3 := h2.const_mul (n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ))
    refine h3.congr_deriv ?_
    ring
  have hbound : ∀ (n : ℤ) (t : ℝ), ‖n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
      (π * I * n / 12) * cexp (π * I * n * ((τ.re + t : ℝ) : ℂ) / 12)‖ ≤
      π / 12 * (√y * C) * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
        Real.exp (-(π * y / 12 * |(n : ℝ)|))) := by
    intro n t
    rw [norm_mul, norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    have hn : ‖(π : ℂ) * I * n / 12‖ = π / 12 * |(n : ℝ)| := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
      ring
    rw [hn]
    have hb := n77_ak5_sqrtK0_bound hτ le_rfl le_rfl n
    have : 0 ≤ π / 12 * |(n : ℝ)| := by positivity
    calc ‖n77_ak2_T n‖ * |sqrtK0 (n77_ak5_al n) y| * (π / 12 * |(n : ℝ)|)
        ≤ √y * C * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 * Real.exp (-(π * y / 12 * |(n : ℝ)|))) *
          (π / 12 * |(n : ℝ)|) := by gcongr
      _ = _ := by ring
  have hsum : Summable fun n : ℤ ↦ π / 12 * (√y * C) * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
      Real.exp (-(π * y / 12 * |(n : ℝ)|))) :=
    (n77_ak5_summable 1 (by positivity)).mul_left _
  have hs0 : Summable fun n : ℤ ↦ n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
      cexp (π * I * n * ((τ.re + (0 : ℝ) : ℝ) : ℂ) / 12) := by
    refine Summable.of_norm_bounded ((n77_ak5_summable 0 (c := π * y / 12)
      (by positivity)).mul_left (√y * C)) fun n ↦ ?_
    rw [norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact n77_ak5_sqrtK0_bound hτ le_rfl le_rfl n
  have h := hasDerivAt_tsum hsum hterm hbound hs0 0
  rw [n77_ak5_dx, n77_ak5_u_shift_x, h.deriv]
  simp

/-- `∂_yu(τ) = Σ T(n)·(√y·K₀(α_n y))′·e^{πinx/12}`. -/
theorem n77_ak5_dy_u {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ak5_dy n77_ak5_u τ = ∑' n : ℤ, n77_ak2_T n * (sqrtK0D (n77_ak5_al n) τ.im : ℂ) *
      cexp (π * I * n * (τ.re : ℂ) / 12) := by
  set y := τ.im
  set y₁ := y / 2
  have hy₁ : 0 < y₁ := half_pos hτ
  set C0 := Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁)
  set C1 := Real.exp (π / 12 * y₁) * coshMoment 1 (π / 12 * y₁)
  set U := Ioo (-(y / 2)) (y / 2)
  have hmem : ∀ t ∈ U, y₁ ≤ y + t ∧ y + t ≤ 2 * y := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := ht; show y / 2 ≤ y + t ∧ y + t ≤ 2 * y; constructor <;> linarith
  have hterm : ∀ (n : ℤ) (t : ℝ), t ∈ U → HasDerivAt (fun t : ℝ ↦ n77_ak2_T n *
      (sqrtK0 (n77_ak5_al n) (y + t) : ℂ) * cexp (π * I * n * (τ.re : ℂ) / 12))
      (n77_ak2_T n * (sqrtK0D (n77_ak5_al n) (y + t) : ℂ) *
        cexp (π * I * n * (τ.re : ℂ) / 12)) t := by
    intro n t ht
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [n77_ak5_T_zero] using hasDerivAt_const t (0 : ℂ)
    have hpos : 0 < y + t := hy₁.trans_le (hmem t ht).1
    have h1 : HasDerivAt (fun t : ℝ ↦ sqrtK0 (n77_ak5_al n) (y + t))
        (sqrtK0D (n77_ak5_al n) (y + t)) t := by
      exact (hasDerivAt_sqrtK0 (n77_ak5_al_pos hn) hpos).comp_const_add y t
    exact (h1.ofReal_comp.const_mul (n77_ak2_T n)).mul_const _
  have hbound : ∀ (n : ℤ) (t : ℝ), t ∈ U → ‖n77_ak2_T n *
      (sqrtK0D (n77_ak5_al n) (y + t) : ℂ) * cexp (π * I * n * (τ.re : ℂ) / 12)‖ ≤
      (2 * √y₁)⁻¹ * C0 * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) +
      π / 12 * √(2 * y) * C1 * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by
    intro n t ht
    rw [norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact n77_ak5_sqrtK0D_bound hy₁ (hmem t ht).1 (hmem t ht).2 n
  have hsum : Summable fun n : ℤ ↦ (2 * √y₁)⁻¹ * C0 * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) +
      π / 12 * √(2 * y) * C1 * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
        Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) :=
    ((n77_ak5_summable 0 (by positivity)).mul_left _).add
      ((n77_ak5_summable 1 (by positivity)).mul_left _)
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have hs0 : Summable fun n : ℤ ↦ n77_ak2_T n * (sqrtK0 (n77_ak5_al n) (y + 0) : ℂ) *
      cexp (π * I * n * (τ.re : ℂ) / 12) := by
    refine Summable.of_norm_bounded ((n77_ak5_summable 0 (c := π * y₁ / 12)
      (by positivity)).mul_left (√(2 * y) * C0)) fun n ↦ ?_
    rw [norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact n77_ak5_sqrtK0_bound hy₁ (hmem 0 h0U).1 (hmem 0 h0U).2 n
  have h := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hterm hbound
    h0U hs0 h0U
  rw [n77_ak5_dy, n77_ak5_u_shift_y, h.deriv]
  simp

/-! ### `r_z` near the vertical ray -/

lemma n77_ak5_cpow_half {G : ℝ} (hG : 0 < G) : (G : ℂ) ^ (1 / 2 : ℂ) = ((√G : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hG.le,
    Real.sqrt_eq_rpow]

lemma n77_ak5_cpow_neg_half {G : ℝ} (hG : 0 < G) :
    (G : ℂ) ^ ((1 / 2 : ℂ) - 1) = (((√G)⁻¹ : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hG.le,
    Real.rpow_neg hG.le, Real.sqrt_eq_rpow]

lemma n77_ak5_ab {c y : ℝ} (hy : |c| < y) : 0 < y - c ∧ 0 < y + c := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy; constructor <;> linarith

/-- `G = y/((y − c)(y + c))`, so that `r_z(Re z + iy) = √G` (`c = Im z`). -/
def n77_ak5_G (c y : ℝ) : ℝ := y / ((y - c) * (y + c))

lemma n77_ak5_G_pos {c y : ℝ} (hy : |c| < y) : 0 < n77_ak5_G c y := by
  obtain ⟨ha, hb⟩ := n77_ak5_ab hy
  have : 0 < y := (abs_nonneg c).trans_lt hy
  rw [n77_ak5_G]; positivity

lemma n77_ak5_r_x (z : ℂ) (y t : ℝ) : n77_ak5_r z ((z.re : ℂ) + y * I + t) =
    ((y : ℂ) / (((t : ℂ) + ((y - z.im : ℝ) : ℂ) * I) * ((t : ℂ) - ((y + z.im : ℝ) : ℂ) * I))) ^
      (1 / 2 : ℂ) := by
  rw [n77_ak5_r]
  congr 2
  · simp
  · congr 1 <;> apply Complex.ext <;> simp <;> ring

lemma n77_ak5_r_y (z : ℂ) {y : ℝ} (hy : |z.im| < y) (t : ℝ) :
    n77_ak5_r z ((z.re : ℂ) + y * I + t * I) =
      (((y + t) / ((y + t - z.im) * (y + t + z.im)) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [n77_ak5_r]
  congr 1
  have e1 : (((z.re : ℂ) + y * I + t * I).im : ℂ) = ((y + t : ℝ) : ℂ) := by simp
  have e2 : ((z.re : ℂ) + y * I + t * I - z) * (conj ((z.re : ℂ) + y * I + t * I) - z) =
      (((y + t - z.im) * (y + t + z.im) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [e1, e2, ← ofReal_div]

lemma n77_ak5_r_val (z : ℂ) {y : ℝ} (hy : |z.im| < y) :
    n77_ak5_r z ((z.re : ℂ) + y * I) = ((√(n77_ak5_G z.im y) : ℝ) : ℂ) := by
  have h := n77_ak5_r_y z hy 0
  simp only [ofReal_zero, zero_mul, add_zero] at h
  rw [h]
  exact n77_ak5_cpow_half (n77_ak5_G_pos hy)

lemma n77_ak5_hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

/-- `∂ₓr_z(Re z + iy) = ½G^{−1/2}·2icy/(y² − c²)²`. -/
theorem n77_ak5_dx_r (z : ℂ) {y : ℝ} (hy : |z.im| < y) :
    n77_ak5_dx (n77_ak5_r z) ((z.re : ℂ) + y * I) = (1 / 2 : ℂ) *
      (((√(n77_ak5_G z.im y))⁻¹ : ℝ) : ℂ) *
        (2 * z.im * I * y / ((((y - z.im) * (y + z.im)) : ℝ) : ℂ) ^ 2) := by
  set c := z.im
  obtain ⟨ha, hb⟩ := n77_ak5_ab hy
  set P : ℝ → ℂ := fun t ↦ ((t : ℂ) + ((y - c : ℝ) : ℂ) * I) * ((t : ℂ) - ((y + c : ℝ) : ℂ) * I)
  have hP : HasDerivAt P (1 * ((0 : ℝ) - ((y + c : ℝ) : ℂ) * I) +
      (((0 : ℝ) : ℂ) + ((y - c : ℝ) : ℂ) * I) * 1) 0 :=
    ((n77_ak5_hasDerivAt_ofReal 0).add_const _).mul ((n77_ak5_hasDerivAt_ofReal 0).sub_const _)
  have hP0 : P 0 = (((y - c) * (y + c) : ℝ) : ℂ) := by
    simp only [P]; push_cast; ring_nf; rw [I_sq]; ring
  have hP0' : P 0 ≠ 0 := by rw [hP0]; exact_mod_cast (mul_pos ha hb).ne'
  have hg := (hasDerivAt_const (0 : ℝ) (y : ℂ)).div hP hP0'
  have hg0 : (y : ℂ) / P 0 = ((n77_ak5_G c y : ℝ) : ℂ) := by rw [hP0, n77_ak5_G]; push_cast; rfl
  have hslit : (y : ℂ) / P 0 ∈ slitPlane := by
    rw [hg0]; exact ofReal_mem_slitPlane.2 (n77_ak5_G_pos hy)
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hslit).hasDerivAt.comp 0 hg
  have hfun : (fun t : ℝ ↦ n77_ak5_r z ((z.re : ℂ) + y * I + t)) =
      (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) ∘ ((fun _ : ℝ ↦ (y : ℂ)) / P) := by
    funext t; simp only [Function.comp, Pi.div_apply, P]; rw [n77_ak5_r_x]
  rw [n77_ak5_dx, hfun, h.deriv, hg0, n77_ak5_cpow_neg_half (n77_ak5_G_pos hy), hP0]
  have hab : (((y - c) * (y + c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos ha hb).ne'
  field_simp
  push_cast
  ring

/-- `∂_yr_z(Re z + iy) = ½G^{−1/2}·(−(y² + c²))/(y² − c²)²`. -/
theorem n77_ak5_dy_r (z : ℂ) {y : ℝ} (hy : |z.im| < y) :
    n77_ak5_dy (n77_ak5_r z) ((z.re : ℂ) + y * I) = (1 / 2 : ℂ) *
      (((√(n77_ak5_G z.im y))⁻¹ : ℝ) : ℂ) *
        ((-(y ^ 2 + z.im ^ 2) / ((y - z.im) * (y + z.im)) ^ 2 : ℝ) : ℂ) := by
  set c := z.im
  obtain ⟨ha, hb⟩ := n77_ak5_ab hy
  set q : ℝ → ℝ := fun t ↦ (y + t) / ((y + t - c) * (y + t + c))
  have hq : HasDerivAt q ((1 * ((y + 0 - c) * (y + 0 + c)) - (y + 0) *
      (1 * (y + 0 + c) + (y + 0 - c) * 1)) / ((y + 0 - c) * (y + 0 + c)) ^ 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ y + t) 1 0 := (hasDerivAt_id 0).const_add y
    have h2 := (h1.sub_const c).mul (h1.add_const c)
    exact h1.div h2 (by rw [add_zero]; exact (mul_pos ha hb).ne')
  have hq0 : q 0 = n77_ak5_G c y := by simp [q, n77_ak5_G]
  have hslit : ((q 0 : ℝ) : ℂ) ∈ slitPlane := by
    rw [hq0]; exact ofReal_mem_slitPlane.2 (n77_ak5_G_pos hy)
  have h := HasDerivAt.comp (h := fun t : ℝ ↦ ((q t : ℝ) : ℂ)) (0 : ℝ)
    (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hslit).hasDerivAt hq.ofReal_comp
  have hfun : (fun t : ℝ ↦ n77_ak5_r z ((z.re : ℂ) + y * I + t * I)) =
      (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) ∘ fun t ↦ ((q t : ℝ) : ℂ) := by
    funext t; simp only [Function.comp, q]; rw [n77_ak5_r_y z hy]
  rw [n77_ak5_dy, hfun, h.deriv, hq0, n77_ak5_cpow_neg_half (n77_ak5_G_pos hy)]
  congr 2
  have : (y - c) * (y + c) ≠ 0 := (mul_pos ha hb).ne'
  simp only [add_zero, one_mul, mul_one]
  rw [div_left_inj₀ (pow_ne_zero 2 this)]
  ring

/-! ### The Green's form along the vertical ray, mode by mode -/

lemma n77_ak5_u_val (x y : ℝ) : n77_ak5_u ((x : ℂ) + y * I) = ∑' n : ℤ, n77_ak2_T n *
    (sqrtK0 (n77_ak5_al n) y : ℂ) * cexp (π * I * n * (x : ℂ) / 12) := by
  simp [n77_ak5_u]

lemma n77_ak5_summA (x : ℝ) {y : ℝ} (hy : 0 < y) : Summable fun n : ℤ ↦ n77_ak2_T n *
    (sqrtK0 (n77_ak5_al n) y : ℂ) * cexp (π * I * n * (x : ℂ) / 12) := by
  refine Summable.of_norm_bounded ((n77_ak5_summable 0 (c := π * y / 12)
    (by positivity)).mul_left (√y * (Real.exp (π / 12 * y) * coshMoment 0 (π / 12 * y))))
    fun n ↦ ?_
  rw [norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact n77_ak5_sqrtK0_bound hy le_rfl le_rfl n

lemma n77_ak5_summB (x : ℝ) {y : ℝ} (hy : 0 < y) : Summable fun n : ℤ ↦ n77_ak2_T n *
    (sqrtK0 (n77_ak5_al n) y : ℂ) * (π * I * n / 12) * cexp (π * I * n * (x : ℂ) / 12) := by
  refine Summable.of_norm_bounded ((n77_ak5_summable 1 (c := π * y / 12)
    (by positivity)).mul_left (π / 12 * (√y * (Real.exp (π / 12 * y) *
      coshMoment 0 (π / 12 * y))))) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hn : ‖(π : ℂ) * I * n / 12‖ = π / 12 * |(n : ℝ)| := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]
    ring
  rw [hn]
  have hb := n77_ak5_sqrtK0_bound hy le_rfl le_rfl n
  have : 0 ≤ π / 12 * |(n : ℝ)| := by positivity
  calc ‖n77_ak2_T n‖ * |sqrtK0 (n77_ak5_al n) y| * (π / 12 * |(n : ℝ)|)
      ≤ √y * (Real.exp (π / 12 * y) * coshMoment 0 (π / 12 * y)) * (‖n77_ak2_T n‖ *
        |(n : ℝ)| ^ 0 * Real.exp (-(π * y / 12 * |(n : ℝ)|))) * (π / 12 * |(n : ℝ)|) := by gcongr
    _ = _ := by ring

lemma n77_ak5_summC (x : ℝ) {y : ℝ} (hy : 0 < y) : Summable fun n : ℤ ↦ n77_ak2_T n *
    (sqrtK0D (n77_ak5_al n) y : ℂ) * cexp (π * I * n * (x : ℂ) / 12) := by
  refine Summable.of_norm_bounded ((((n77_ak5_summable 0 (c := π * y / 12)
    (by positivity)).mul_left ((2 * √y)⁻¹ * (Real.exp (π / 12 * y) *
      coshMoment 0 (π / 12 * y))))).add ((n77_ak5_summable 1 (c := π * y / 12)
    (by positivity)).mul_left (π / 12 * √y * (Real.exp (π / 12 * y) *
      coshMoment 1 (π / 12 * y))))) fun n ↦ ?_
  rw [norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact n77_ak5_sqrtK0D_bound hy le_rfl le_rfl n

lemma n77_ak5_deriv_path (x y : ℝ) : deriv (fun y : ℝ ↦ (x : ℂ) + y * I) y = I := by
  have := ((n77_ak5_hasDerivAt_ofReal y).mul_const I).const_add (x : ℂ)
  rw [this.deriv, one_mul]

/-- The real identity behind each mode. -/
lemma n77_ak5_mode_real (s α c y K0 K1 p q : ℝ) (hp0 : 0 < p) (hq0 : 0 < q) (hp : p ^ 2 = y)
    (hq : q ^ 2 = (y - c) * (y + c)) (hb : 0 < y + c) :
    -(s / 2) * (p / q) * (p * K0) + p / q / 2 * ((2 * p)⁻¹ * K0 - α * p * K1) -
      q / p * (p * K0) / (4 * (y + c) ^ 2) =
    q⁻¹ * (-(s / 2) * y * K0 - α / 2 * y * K1 + c * K0 / (2 * (y + c))) := by
  subst hp
  field_simp
  linear_combination (-4 * K0) * hq

lemma n77_ak5_G_neg (c y : ℝ) : n77_ak5_G (-c) y = n77_ak5_G c y := by
  rw [n77_ak5_G, n77_ak5_G]; ring_nf

/-- One mode of the Green's form along the vertical ray, in terms of `besselKMode`. -/
lemma n77_ak5_term (Tn en : ℂ) (s α c y : ℝ) (hc : |c| < y) :
    Tn * (sqrtK0 α y : ℂ) * (I * s) * en * (((√(n77_ak5_G c y) : ℝ) : ℂ) * I / 2) +
      Tn * (sqrtK0D α y : ℂ) * en * (((√(n77_ak5_G c y) : ℝ) : ℂ) / 2) +
      Tn * (sqrtK0 α y : ℂ) * en * ((-(√(n77_ak5_G c y))⁻¹ / (4 * (y + c) ^ 2) : ℝ) : ℂ) =
    Tn * en * (besselKMode s α c y : ℂ) := by
  obtain ⟨ha, hb⟩ := n77_ak5_ab hc
  have hy : 0 < y := by linarith
  set p := √y
  set q := √((y - c) * (y + c))
  have hp0 : 0 < p := Real.sqrt_pos.2 hy
  have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos ha hb)
  have hp : p ^ 2 = y := Real.sq_sqrt hy.le
  have hq : q ^ 2 = (y - c) * (y + c) := Real.sq_sqrt (mul_pos ha hb).le
  have hG : √(n77_ak5_G c y) = p / q := by rw [n77_ak5_G, Real.sqrt_div' _ (mul_pos ha hb).le]
  have hB : √(y ^ 2 - c ^ 2) = q := by congr 1; ring
  have key := n77_ak5_mode_real s α c y (coshMoment 0 (α * y)) (coshMoment 1 (α * y)) p q hp0
    hq0 hp hq hb
  have e : besselKMode s α c y = -(s / 2) * (p / q) * (p * coshMoment 0 (α * y)) +
      p / q / 2 * ((2 * p)⁻¹ * coshMoment 0 (α * y) - α * p * coshMoment 1 (α * y)) -
      q / p * (p * coshMoment 0 (α * y)) / (4 * (y + c) ^ 2) := by
    rw [key, besselKMode, hB, inv_eq_one_div]
  have hR : -(s / 2) * √(n77_ak5_G c y) * sqrtK0 α y + √(n77_ak5_G c y) / 2 * sqrtK0D α y +
      -(√(n77_ak5_G c y))⁻¹ / (4 * (y + c) ^ 2) * sqrtK0 α y = besselKMode s α c y := by
    rw [e, hG]
    simp only [sqrtK0, sqrtK0D]
    field_simp
    rw [show √y = p from rfl]
    ring
  rw [← hR]
  push_cast
  have hI : I * I = -1 := I_mul_I
  linear_combination (Tn * (sqrtK0 α y : ℂ) * s * en * ((√(n77_ak5_G c y) : ℝ) : ℂ) / 2) * hI

lemma n77_ak5_k_upper (c y : ℝ) (hc : |c| < y) :
    ((1 / 2 : ℂ) * (((√(n77_ak5_G c y))⁻¹ : ℝ) : ℂ) *
        (2 * c * I * y / ((((y - c) * (y + c)) : ℝ) : ℂ) ^ 2) +
      I * ((1 / 2 : ℂ) * (((√(n77_ak5_G c y))⁻¹ : ℝ) : ℂ) *
        ((-(y ^ 2 + c ^ 2) / ((y - c) * (y + c)) ^ 2 : ℝ) : ℂ))) / 2 * conj I =
    ((-(√(n77_ak5_G c y))⁻¹ / (4 * (y + c) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨ha, hb⟩ := n77_ak5_ab hc
  rw [conj_I]
  generalize (√(n77_ak5_G c y))⁻¹ = ρ
  have ha' : ((y : ℂ) - c) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((y : ℂ) + c) ≠ 0 := by exact_mod_cast hb.ne'
  have hI : I * I = -1 := I_mul_I
  push_cast
  field_simp
  linear_combination (4 * (ρ : ℂ) * ((y : ℂ) - c) ^ 2) * hI

lemma n77_ak5_k_lower (c y : ℝ) (hc : |c| < y) :
    ((1 / 2 : ℂ) * (((√(n77_ak5_G c y))⁻¹ : ℝ) : ℂ) *
        (2 * c * I * y / ((((y - c) * (y + c)) : ℝ) : ℂ) ^ 2) -
      I * ((1 / 2 : ℂ) * (((√(n77_ak5_G c y))⁻¹ : ℝ) : ℂ) *
        ((-(y ^ 2 + c ^ 2) / ((y - c) * (y + c)) ^ 2 : ℝ) : ℂ))) / 2 * I =
    ((-(√(n77_ak5_G c y))⁻¹ / (4 * (y - c) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨ha, hb⟩ := n77_ak5_ab hc
  generalize (√(n77_ak5_G c y))⁻¹ = ρ
  have ha' : ((y : ℂ) - c) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((y : ℂ) + c) ≠ 0 := by exact_mod_cast hb.ne'
  have hI : I * I = -1 := I_mul_I
  push_cast
  field_simp
  linear_combination (4 * (ρ : ℂ) * ((y : ℂ) + c) ^ 2) * hI

/-- The mode term `T(n)e^{πinx/12}·ψ(s, α_n, a, y)` of the Green's form along the vertical ray. -/
def n77_ak5_Q (x s a y : ℝ) (n : ℤ) : ℂ :=
  n77_ak2_T n * cexp (π * I * n * (x : ℂ) / 12) * (besselKMode s (n77_ak5_al n) a y : ℂ)

lemma n77_ak5_piIn (n : ℤ) : (π : ℂ) * I * n / 12 = I * ((π * n / 12 : ℝ) : ℂ) := by
  push_cast; ring

/-- **The Green's form `[u, r_z]` along the vertical ray above `z ∈ ℍ`**, mode by mode. -/
theorem n77_ak5_integrand_upper {z : ℂ} (hz : 0 < z.im) {y : ℝ} (hy : z.im < y) :
    n77_ak5_dt n77_ak5_u ((z.re : ℂ) + y * I) * n77_ak5_r z ((z.re : ℂ) + y * I) *
        deriv (fun y : ℝ ↦ (z.re : ℂ) + y * I) y +
      n77_ak5_u ((z.re : ℂ) + y * I) * n77_ak5_dtb (n77_ak5_r z) ((z.re : ℂ) + y * I) *
        conj (deriv (fun y : ℝ ↦ (z.re : ℂ) + y * I) y) =
    ∑' n : ℤ, n77_ak5_Q z.re (π * n / 12) z.im y n := by
  have habs : |z.im| < y := by rw [abs_of_pos hz]; exact hy
  have hy0 : 0 < y := hz.trans hy
  have hτ : 0 < ((z.re : ℂ) + y * I).im := by simpa using hy0
  have hre : ((z.re : ℂ) + y * I).re = z.re := by simp
  have him : ((z.re : ℂ) + y * I).im = y := by simp
  rw [n77_ak5_deriv_path]
  simp only [n77_ak5_dt, n77_ak5_dtb]
  rw [n77_ak5_dx_u hτ, n77_ak5_dy_u hτ, hre, him, n77_ak5_u_val, n77_ak5_r_val z habs,
    n77_ak5_dx_r z habs, n77_ak5_dy_r z habs]
  rw [mul_assoc (∑' n : ℤ, _), n77_ak5_k_upper z.im y habs]
  set c := z.im
  set ρ := √(n77_ak5_G c y)
  have hA := (n77_ak5_summA z.re hy0).hasSum
  have hB := (n77_ak5_summB z.re hy0).hasSum
  have hC := (n77_ak5_summC z.re hy0).hasSum
  have hS := ((hB.mul_right ((ρ : ℂ) * I / 2)).add (hC.mul_right ((ρ : ℂ) / 2))).add
    (hA.mul_right ((-ρ⁻¹ / (4 * (y + c) ^ 2) : ℝ) : ℂ))
  have hI : I * I = -1 := I_mul_I
  have e : ((∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) * (π * I * n / 12) *
      cexp (π * I * n * (z.re : ℂ) / 12)) - I * ∑' n : ℤ, n77_ak2_T n *
      (sqrtK0D (n77_ak5_al n) y : ℂ) * cexp (π * I * n * (z.re : ℂ) / 12)) / 2 * (ρ : ℂ) * I =
      (∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) * (π * I * n / 12) *
        cexp (π * I * n * (z.re : ℂ) / 12)) * ((ρ : ℂ) * I / 2) +
      (∑' n : ℤ, n77_ak2_T n * (sqrtK0D (n77_ak5_al n) y : ℂ) *
        cexp (π * I * n * (z.re : ℂ) / 12)) * ((ρ : ℂ) / 2) := by
    linear_combination (-(∑' n : ℤ, n77_ak2_T n * (sqrtK0D (n77_ak5_al n) y : ℂ) *
      cexp (π * I * n * (z.re : ℂ) / 12)) * (ρ : ℂ) / 2) * hI
  rw [e, ← hS.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ak5_Q, ← n77_ak5_term (n77_ak2_T n) (cexp (π * I * n * (z.re : ℂ) / 12))
    (π * n / 12) (n77_ak5_al n) c y habs, n77_ak5_piIn]

/-- **The Green's form `[r_z, u]` along the vertical ray above `z̄`, `z ∈ ℍ₋`**, mode by mode. -/
theorem n77_ak5_integrand_lower {z : ℂ} (hz : z.im < 0) {y : ℝ} (hy : -z.im < y) :
    n77_ak5_dt (n77_ak5_r z) ((z.re : ℂ) + y * I) * n77_ak5_u ((z.re : ℂ) + y * I) *
        deriv (fun y : ℝ ↦ (z.re : ℂ) + y * I) y +
      n77_ak5_r z ((z.re : ℂ) + y * I) * n77_ak5_dtb n77_ak5_u ((z.re : ℂ) + y * I) *
        conj (deriv (fun y : ℝ ↦ (z.re : ℂ) + y * I) y) =
    ∑' n : ℤ, n77_ak5_Q z.re (-(π * n / 12)) (-z.im) y n := by
  have habs : |z.im| < y := by rw [abs_of_neg hz]; exact hy
  have habs' : |-z.im| < y := by rwa [abs_neg]
  have hy0 : 0 < y := (neg_pos.2 hz).trans hy
  have hτ : 0 < ((z.re : ℂ) + y * I).im := by simpa using hy0
  have hre : ((z.re : ℂ) + y * I).re = z.re := by simp
  have him : ((z.re : ℂ) + y * I).im = y := by simp
  rw [n77_ak5_deriv_path, conj_I]
  simp only [n77_ak5_dt, n77_ak5_dtb]
  rw [n77_ak5_dx_u hτ, n77_ak5_dy_u hτ, hre, him, n77_ak5_u_val, n77_ak5_r_val z habs,
    n77_ak5_dx_r z habs, n77_ak5_dy_r z habs]
  have hk := n77_ak5_k_lower z.im y habs
  set c := z.im
  set ρ := √(n77_ak5_G c y)
  set A := ∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
    cexp (π * I * n * (z.re : ℂ) / 12)
  have hA := (n77_ak5_summA z.re hy0).hasSum
  have hB := (n77_ak5_summB z.re hy0).hasSum
  have hC := (n77_ak5_summC z.re hy0).hasSum
  have hS := ((hB.mul_right (-((ρ : ℂ) * I / 2))).add (hC.mul_right ((ρ : ℂ) / 2))).add
    (hA.mul_right ((-ρ⁻¹ / (4 * (y - c) ^ 2) : ℝ) : ℂ))
  have hI : I * I = -1 := I_mul_I
  set D := ((1 / 2 : ℂ) * ((ρ⁻¹ : ℝ) : ℂ) * (2 * c * I * y / ((((y - c) * (y + c)) : ℝ) : ℂ) ^ 2) -
      I * ((1 / 2 : ℂ) * ((ρ⁻¹ : ℝ) : ℂ) *
        ((-(y ^ 2 + c ^ 2) / ((y - c) * (y + c)) ^ 2 : ℝ) : ℂ))) / 2 with hD
  have e : D * A * I + (ρ : ℂ) * (((∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
      (π * I * n / 12) * cexp (π * I * n * (z.re : ℂ) / 12)) + I * ∑' n : ℤ, n77_ak2_T n *
      (sqrtK0D (n77_ak5_al n) y : ℂ) * cexp (π * I * n * (z.re : ℂ) / 12)) / 2) * -I =
      (∑' n : ℤ, n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) * (π * I * n / 12) *
        cexp (π * I * n * (z.re : ℂ) / 12)) * (-((ρ : ℂ) * I / 2)) +
      (∑' n : ℤ, n77_ak2_T n * (sqrtK0D (n77_ak5_al n) y : ℂ) *
        cexp (π * I * n * (z.re : ℂ) / 12)) * ((ρ : ℂ) / 2) +
      A * ((-ρ⁻¹ / (4 * (y - c) ^ 2) : ℝ) : ℂ) := by
    rw [← hk]
    linear_combination (-(∑' n : ℤ, n77_ak2_T n * (sqrtK0D (n77_ak5_al n) y : ℂ) *
      cexp (π * I * n * (z.re : ℂ) / 12)) * (ρ : ℂ) / 2) * hI
  rw [e, ← hS.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have ht := n77_ak5_term (n77_ak2_T n) (cexp (π * I * n * (z.re : ℂ) / 12))
    (-(π * n / 12)) (n77_ak5_al n) (-c) y habs'
  rw [n77_ak5_G_neg] at ht
  rw [n77_ak5_Q, ← ht, n77_ak5_piIn]
  push_cast
  ring

/-! ### Summation over the modes -/

lemma n77_ak5_norm_Q (x s a y : ℝ) (n : ℤ) :
    ‖n77_ak5_Q x s a y n‖ = ‖n77_ak2_T n‖ * ‖besselKMode s (n77_ak5_al n) a y‖ := by
  rw [n77_ak5_Q, norm_mul, norm_mul, n77_ak5_norm_e, mul_one, Complex.norm_real]

/-- Termwise integration of the modes along the vertical ray `y > a` (Fubini). -/
theorem n77_ak5_integral_tsum (x : ℝ) {a : ℝ} (ha : 0 < a) (s : ℤ → ℝ)
    (hs : ∀ n, |s n| ≤ n77_ak5_al n) :
    ∫ y in Ioi a, ∑' n : ℤ, n77_ak5_Q x (s n) a y n = ∑' n : ℤ, n77_ak2_T n *
      cexp (π * I * n * (x : ℂ) / 12) *
        ((-(π / 4) * (1 + s n / n77_ak5_al n) * Real.exp (-(n77_ak5_al n * a)) : ℝ) : ℂ) := by
  set α₀ := π / 12
  have hα₀ : 0 < α₀ := by positivity
  set C₀ := ∫ w in Ioi (0 : ℝ), (coshMoment 0 (α₀ * √(w ^ 2 + a ^ 2)) +
    coshMoment 1 (α₀ * √(w ^ 2 + a ^ 2)))
  have hC₀ : 0 ≤ C₀ := setIntegral_nonneg measurableSet_Ioi fun w _ ↦
    add_nonneg (coshMoment_nonneg _ _) (coshMoment_nonneg _ _)
  have hal : ∀ n : ℤ, n ≠ 0 → α₀ ≤ n77_ak5_al n := fun n hn ↦ by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    rw [n77_ak5_al]
    have := Real.pi_pos
    simp only [α₀]
    nlinarith
  have hint : ∀ n : ℤ, Integrable (fun y ↦ n77_ak5_Q x (s n) a y n) (volume.restrict (Ioi a)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [n77_ak5_Q, n77_ak5_T_zero, zero_mul]
      exact integrable_zero _ _ _
    · exact ((integral_besselKMode (s n) (hα₀.trans_le (hal n hn)) ha).1.ofReal).const_mul _
  have hle : ∀ n : ℤ, ∫ y in Ioi a, ‖n77_ak5_Q x (s n) a y n‖ ≤
      2 * α₀ * Real.exp (α₀ * a) * C₀ * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
        Real.exp (-(α₀ * a * |(n : ℝ)|))) +
      1 / a * Real.exp (α₀ * a) * C₀ * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 *
        Real.exp (-(α₀ * a * |(n : ℝ)|))) := by
    intro n
    simp_rw [n77_ak5_norm_Q]
    rw [integral_const_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [n77_ak5_T_zero]
    have hb := integral_norm_besselKMode_le (s n) hα₀ (hal n hn) ha
    have hT := norm_nonneg (n77_ak2_T n)
    have hsn := hs n
    have e1 : Real.exp (-((n77_ak5_al n - α₀) * a)) =
        Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|)) := by
      rw [← Real.exp_add]; congr 1; rw [n77_ak5_al]; simp only [α₀]; ring
    rw [e1] at hb
    have hE : 0 ≤ Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|)) := by positivity
    have hal' : n77_ak5_al n = α₀ * |(n : ℝ)| := by rw [n77_ak5_al]; simp only [α₀]; ring
    calc ‖n77_ak2_T n‖ * ∫ y in Ioi a, ‖besselKMode (s n) (n77_ak5_al n) a y‖
        ≤ ‖n77_ak2_T n‖ * ((|s n| + n77_ak5_al n + 1 / a) *
          (Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|))) * C₀) :=
          mul_le_mul_of_nonneg_left hb hT
      _ ≤ ‖n77_ak2_T n‖ * ((2 * n77_ak5_al n + 1 / a) *
          (Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|))) * C₀) := by
          gcongr; linarith
      _ = _ := by rw [hal']; ring
  have hsum : Summable fun n : ℤ ↦ ∫ y in Ioi a, ‖n77_ak5_Q x (s n) a y n‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle ?_
    exact ((n77_ak5_summable 1 (by positivity)).mul_left _).add
      ((n77_ak5_summable 0 (by positivity)).mul_left _)
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [n77_ak5_Q, n77_ak5_T_zero]
  simp only [n77_ak5_Q]
  rw [integral_const_mul, integral_complex_ofReal,
    (integral_besselKMode (s n) (hα₀.trans_le (hal n hn)) ha).2]

/-! ### Lemma P410 (1) along vertical rays -/

lemma n77_ak5_exp_split (n : ℤ) (z : ℂ) : cexp (π * I * n * z / 12) =
    cexp (π * I * n * (z.re : ℂ) / 12) * ((Real.exp (-(π * n * z.im / 12)) : ℝ) : ℂ) := by
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im z]
  push_cast
  linear_combination (π * n * z.im / 12 : ℂ) * I_sq

lemma n77_ak5_ratio_pos {n : ℤ} (hn : 0 < n) : π * n / 12 / n77_ak5_al n = 1 := by
  have h : |(n : ℝ)| = n := abs_of_pos (by exact_mod_cast hn)
  rw [n77_ak5_al, h]
  have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma n77_ak5_ratio_neg {n : ℤ} (hn : n < 0) : π * n / 12 / n77_ak5_al n = -1 := by
  have h : |(n : ℝ)| = -n := abs_of_neg (by exact_mod_cast hn)
  rw [n77_ak5_al, h]
  have : (n : ℝ) < 0 := by exact_mod_cast hn
  have : (n : ℝ) ≠ 0 := this.ne
  field_simp

lemma n77_ak5_abs_s (n : ℤ) : |π * n / 12| ≤ n77_ak5_al n := by
  rw [n77_ak5_al, abs_div, abs_mul, abs_of_pos Real.pi_pos]; norm_num

lemma n77_ak5_abs_s_neg (n : ℤ) : |-(π * n / 12)| ≤ n77_ak5_al n := by
  rw [abs_neg]; exact n77_ak5_abs_s n

/-- Lemma P410 (1) on `ℍ`, along the vertical ray from `z` to `i∞`. -/
theorem n77_ak5_P410_one_upper {z : ℂ} (hz : 0 < z.im) :
    n77_ak2_f z = -(2 / π) *
      n77_ak5_green n77_ak5_u (n77_ak5_r z) (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi z.im) := by
  rw [n77_ak5_green, setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ n77_ak5_integrand_upper hz (mem_Ioi.1 hy)),
    n77_ak5_integral_tsum z.re hz _ n77_ak5_abs_s, n77_ak2_f, if_pos hz, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_neg (not_lt.2 hn.le), n77_ak5_ratio_neg hn]; simp
  · simp [n77_ak5_T_zero]
  · rw [if_pos hn, n77_ak5_ratio_pos hn, n77_ak5_exp_split]
    have hal : n77_ak5_al n * z.im = π * n * z.im / 12 := by
      rw [n77_ak5_al, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]; ring
    rw [hal]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring

/-- Lemma P410 (1) on `ℍ₋`, along the vertical ray from `z̄` to `i∞`. -/
theorem n77_ak5_P410_one_lower {z : ℂ} (hz : z.im < 0) :
    n77_ak2_f z = (2 / π) *
      n77_ak5_green (n77_ak5_r z) n77_ak5_u (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi (-z.im)) := by
  have ha : 0 < -z.im := neg_pos.2 hz
  rw [n77_ak5_green, setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ n77_ak5_integrand_lower hz (mem_Ioi.1 hy)),
    n77_ak5_integral_tsum z.re ha _ n77_ak5_abs_s_neg, n77_ak2_f, if_neg (not_lt.2 hz.le),
    ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_pos hn, neg_div, n77_ak5_ratio_neg hn, n77_ak5_exp_split]
    have hal : n77_ak5_al n * -z.im = π * n * z.im / 12 := by
      rw [n77_ak5_al, abs_of_neg (by exact_mod_cast hn : (n : ℝ) < 0)]; ring
    rw [hal]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  · simp [n77_ak5_T_zero]
  · rw [if_neg (not_lt.2 hn.le), neg_div, n77_ak5_ratio_pos hn]; simp

/-- `K₀` of `QSeries.Analytic.besselKMellin` is `coshMoment 0` on the reals. -/
lemma n77_ak5_besselK (x : ℝ) : besselK 0 (x : ℂ) = (coshMoment 0 x : ℂ) := by
  rw [besselK_zero_ofReal, besselKZero]
  have h := bkh_integral_cosh_pow 0 x
  simp only [pow_zero, one_mul, neg_mul] at h
  rw [h]
  push_cast
  ring

/-- On the imaginary axis `n77_ak5_u` is the K-Bessel series `n77_ak2_u` of the earlier files. -/
lemma n77_ak5_u_imag (y : ℝ) : n77_ak5_u (y * I) = n77_ak2_u y := by
  rw [n77_ak2_u, n77_ak2_A, ← tsum_mul_left]
  simp only [n77_ak5_u]
  refine tsum_congr fun n ↦ ?_
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im,
    zero_mul, add_zero, ofReal_zero, zero_div, Complex.exp_zero, sqrtK0, n77_ak5_besselK]
  rw [n77_ak5_al, show π * |(n : ℝ)| / 12 * y = π * |(n : ℝ)| * y / 12 by ring]
  push_cast
  ring

/-- **Lemma P410 (1) along vertical rays**: for `z ∈ ℍ`,
`f(z) = −(2/π)∫_z^{i∞}[u, r_z]`, and for `z ∈ ℍ₋`, `f(z) = (2/π)∫_{z̄}^{i∞}[r_z, u]`, the
integrals taken along the vertical ray `τ = Re z + iy`, `y > |Im z|`.

Scope: `u` is Cohen's K-Bessel series on `ℍ` (`n77_ak5_u`, equal to `n77_ak2_u` on `iℝ_{>0}`),
`f` the `q`-series of `T(n)` on `ℍ ∪ ℍ₋`, `[F, G] = F_τG dτ + FG_τ̄ dτ̄` with the Wirtinger
derivatives of the real partial derivatives, `r_z` the principal square root, which agrees with
the text's branch near these rays; no symmetry of `u` is needed. Only vertical paths are covered:
path independence (closedness of `[u, r_z]`, Stokes) for arbitrary paths is not formalised.
[formalises: v289 Lemma P410 (1 on vertical paths)] -/
theorem n77_ak5_P410_one :
    (∀ z : ℂ, 0 < z.im → n77_ak2_f z = -(2 / π) *
      n77_ak5_green n77_ak5_u (n77_ak5_r z) (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi z.im)) ∧
    ∀ z : ℂ, z.im < 0 → n77_ak2_f z = (2 / π) *
      n77_ak5_green (n77_ak5_r z) n77_ak5_u (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi (-z.im)) :=
  ⟨fun _ hz ↦ n77_ak5_P410_one_upper hz, fun _ hz ↦ n77_ak5_P410_one_lower hz⟩

/-- **Lemma P410** (given Cohen's symmetry): (1) the Green's-form integrals along vertical rays,
(2) the exact Fricke law `f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z)` with the text's integral
`H_{W₂}` (`n77_ak4_Hint`), holomorphic on `Re z > 0`, and (3) its value at rational `x > 0`.

Scope: as in `n77_ak5_P410_one`, `n77_ak4_P410_two` and `n77_ak3_P410_three`; Cohen's symmetry
enters on the imaginary axis (`n77_ak2_Cohen`, a hypothesis) for (2) and (3); in (1) only
vertical paths are covered (path independence is not formalised), and (2) is proved through the
Lewis–Zagier period function rather than from (1).
[formalises: v289 Lemma P410 (1 on vertical paths, 2 and 3, given Cohen 1988 symmetry)] -/
theorem n77_ak5_P410 (h : n77_ak2_Cohen) :
    ((∀ z : ℂ, 0 < z.im → n77_ak2_f z = -(2 / π) *
      n77_ak5_green n77_ak5_u (n77_ak5_r z) (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi z.im)) ∧
    ∀ z : ℂ, z.im < 0 → n77_ak2_f z = (2 / π) *
      n77_ak5_green (n77_ak5_r z) n77_ak5_u (fun y : ℝ ↦ (z.re : ℂ) + y * I) (Ioi (-z.im))) ∧
    (DifferentiableOn ℂ n77_ak4_Hint {z : ℂ | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re → z.im ≠ 0 →
      n77_ak2_f (-1 / (2 * z)) + (√2 * z) * n77_ak2_f (-z) = n77_ak4_Hint z) ∧
    ∀ x : ℚ, 0 < x → n77_ae1_H x = n77_ak4_Hint (x : ℂ) :=
  ⟨n77_ak5_P410_one, n77_ak4_P410_two h, n77_ak4_P410_three h⟩

end MockTheta.N77
