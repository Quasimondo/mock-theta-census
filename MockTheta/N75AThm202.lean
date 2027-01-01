module

public import MockTheta.N75AThm202a
public import QSeries.Analytic.ThetaDerivSin
public import QSeries.Analytic.DawsonAux
import Mathlib.Tactic

/-!
# v193 Theorem 202: the false theta function `Ψ` through Dawson's function

For `Re τ > 0`, `q = e^{−τ}`, `α = 3τ/2`:

    q^{1/24}·Ψ(q) = (4/√α)·Σ_{k≥1} sin(πk/3)·F(πk/√α)

as the limit of the partial sums (`n75_thm202`), `F` Dawson's function (`n75_dawson`).

The proof replaces the Poisson summation of the text (for the discontinuous function
`sgn(x)e^{−αx²}`) by an integral over Gaussians:
`sgn(x)e^{−αx²} = (2√α/√π)∫_{w>0} x e^{−α(1+w²)x²}dw`
(`n75_gauss_x`); for each `w` the `a`-derivative of Jacobi's theta transformation
(`QSeries.Analytic.hasSum_nat_mul_sin_exp`) turns the sum over `n` into a sum over `k`, whose
partial
sums are bounded by `C(1+w²)^{−1}` (Abel summation, `QSeries.Analytic.norm_sum_mul_exp_sq_le`);
dominated convergence and the substitution `u = w/√(1+w²)`
(`QSeries.Analytic.integral_exp_one_sub_sq_eq`) give the values of `F`.
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N75

/-! ### The signs `sin(πk/3)` -/

lemma n75_sin_partial (K : ℕ) :
    ∑ k ∈ range K, Real.sin (π * ((k : ℝ) + 1) / 3) =
      Real.cos (π / 6) - Real.cos ((2 * K + 1) * π / 6) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    have h := Real.cos_sub_cos ((2 * K + 1) * π / 6) ((2 * ((K + 1 : ℕ) : ℝ) + 1) * π / 6)
    push_cast at h ⊢
    rw [show ((2 * K + 1) * π / 6 + (2 * ((K : ℝ) + 1) + 1) * π / 6) / 2 = π * ((K : ℝ) + 1) / 3
      by ring, show ((2 * K + 1) * π / 6 - (2 * ((K : ℝ) + 1) + 1) * π / 6) / 2 = -(π / 6) by ring,
      Real.sin_neg, Real.sin_pi_div_six] at h
    linarith

lemma n75_sin_partial_bound (K : ℕ) :
    ‖∑ k ∈ range K, ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ)‖ ≤ 2 := by
  rw [← ofReal_sum, norm_real, Real.norm_eq_abs, n75_sin_partial]
  refine (abs_sub _ _).trans ?_
  linarith [Real.abs_cos_le_one (π / 6), Real.abs_cos_le_one ((2 * K + 1) * π / 6)]

/-! ### Elementary facts on the constants -/

lemma n75_re_ofReal_div_pos {z : ℂ} (hz : 0 < z.re) {p : ℝ} (hp : 0 < p) :
    0 < ((p : ℂ) / z).re := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [Complex.div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos hp hz) (Complex.normSq_pos.2 hz0)

lemma n75_sqrt_sq {α : ℂ} : (α ^ (1 / 2 : ℂ)) ^ 2 = α := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow α 2

lemma n75_sqrt_ne {α : ℂ} (hα : 0 < α.re) : α ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]
  intro h
  rw [h.1, zero_re] at hα
  exact lt_irrefl _ hα

lemma n75_pi_cpow_half : (π : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt π : ℝ) : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hhalf, ← ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]

/-! ### The Gaussians in `w` -/

lemma n75_gterm_eq (α : ℂ) (x w : ℝ) :
    (x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2) =
      (x : ℂ) * cexp (-α * (x : ℂ) ^ 2) * cexp (-(α * (x : ℂ) ^ 2) * (w : ℂ) ^ 2) := by
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma n75_re_mul_sq_pos {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : x ≠ 0) :
    0 < (α * (x : ℂ) ^ 2).re := by
  have hx2 : 0 < x ^ 2 := by positivity
  rw [show (x : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
  positivity

lemma n75_gterm_integrable {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun w : ℝ ↦ (x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2)) := by
  have h := (integrable_cexp_neg_mul_sq (n75_re_mul_sq_pos hα hx)).const_mul
    ((x : ℂ) * cexp (-α * (x : ℂ) ^ 2))
  refine h.congr (ae_of_all _ fun w ↦ ?_)
  simp only
  rw [n75_gterm_eq]

lemma n75_gterm_norm_integral {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : 0 < x) :
    ∫ w in Ioi (0 : ℝ), ‖(x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2)‖ =
      Real.exp (-α.re * x ^ 2) * (√(π / α.re) / 2) := by
  have e : ∀ w : ℝ, ‖(x : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2)‖ =
      x * Real.exp (-α.re * x ^ 2) * Real.exp (-(α.re * x ^ 2) * w ^ 2) := by
    intro w
    have h : -(α * (1 + (w : ℂ) ^ 2)) * (x : ℂ) ^ 2 = α * ((-(1 + w ^ 2) * x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, Complex.norm_exp, h,
      Complex.re_mul_ofReal, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian_Ioi]
  have hr := hα
  have hx2 : 0 < x ^ 2 := by positivity
  rw [show π / (α.re * x ^ 2) = (π / α.re) / x ^ 2 by field_simp,
    Real.sqrt_div' _ hx2.le, Real.sqrt_sq hx.le]
  field_simp

/-- The integrand in `w` of the `n`-th term: `x e^{−α(1+w²)x²} − y e^{−α(1+w²)y²}`,
`x = n + 1/6`, `y = n + 5/6`. -/
def n75_Fn (α : ℂ) (n : ℕ) (w : ℝ) : ℂ :=
  (((n : ℝ) + 1 / 6 : ℝ) : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (((n : ℝ) + 1 / 6 : ℝ) : ℂ) ^ 2) -
    (((n : ℝ) + 5 / 6 : ℝ) : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) * (((n : ℝ) + 5 / 6 : ℝ) : ℂ) ^ 2)

lemma n75_Fn_integrable {α : ℂ} (hα : 0 < α.re) (n : ℕ) : Integrable (n75_Fn α n) :=
  (n75_gterm_integrable hα (by positivity)).sub (n75_gterm_integrable hα (by positivity))

lemma n75_Fn_integral {α : ℂ} (hα : 0 < α.re) (n : ℕ) :
    ∫ w in Ioi (0 : ℝ), n75_Fn α n w =
      (cexp (-α * ((n : ℂ) + 1 / 6) ^ 2) - cexp (-α * ((n : ℂ) + 5 / 6) ^ 2)) *
        ((π : ℂ) ^ (1 / 2 : ℂ) / (2 * α ^ (1 / 2 : ℂ))) := by
  unfold n75_Fn
  rw [integral_sub (n75_gterm_integrable hα (by positivity)).integrableOn
    (n75_gterm_integrable hα (by positivity)).integrableOn,
    n75_gauss_x hα (by positivity), n75_gauss_x hα (by positivity)]
  have h1 : (0 : ℝ) < (n : ℝ) + 1 / 6 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 5 / 6 := by positivity
  simp only [h1, h2, ite_true, one_mul]
  push_cast
  ring

lemma n75_exp_shift_le {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Real.exp (-r * ((n : ℝ) + c) ^ 2) ≤ Real.exp (-r) ^ n := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h
      nlinarith
  have : (n : ℝ) ^ 2 ≤ ((n : ℝ) + c) ^ 2 := by
    have := Nat.cast_nonneg (α := ℝ) n
    nlinarith
  nlinarith

lemma n75_Fn_summable {α : ℂ} (hα : 0 < α.re) :
    Summable (fun n : ℕ ↦ ∫ w in Ioi (0 : ℝ), ‖n75_Fn α n w‖) := by
  set r := α.re
  have hle : ∀ n : ℕ, ∫ w in Ioi (0 : ℝ), ‖n75_Fn α n w‖ ≤
      √(π / r) * Real.exp (-r) ^ n := by
    intro n
    have i1 := (n75_gterm_integrable hα (x := (n : ℝ) + 1 / 6) (by positivity)).integrableOn
      (s := Ioi 0)
    have i2 := (n75_gterm_integrable hα (x := (n : ℝ) + 5 / 6) (by positivity)).integrableOn
      (s := Ioi 0)
    calc ∫ w in Ioi (0 : ℝ), ‖n75_Fn α n w‖
        ≤ ∫ w in Ioi (0 : ℝ), (‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ) * cexp (-(α * (1 + (w : ℂ) ^ 2)) *
            (((n : ℝ) + 1 / 6 : ℝ) : ℂ) ^ 2)‖ + ‖(((n : ℝ) + 5 / 6 : ℝ) : ℂ) *
            cexp (-(α * (1 + (w : ℂ) ^ 2)) * (((n : ℝ) + 5 / 6 : ℝ) : ℂ) ^ 2)‖) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (i1.norm.add i2.norm)
            (ae_of_all _ fun w ↦ norm_sub_le _ _)
      _ = Real.exp (-r * ((n : ℝ) + 1 / 6) ^ 2) * (√(π / r) / 2) +
            Real.exp (-r * ((n : ℝ) + 5 / 6) ^ 2) * (√(π / r) / 2) := by
          rw [integral_add i1.norm i2.norm, n75_gterm_norm_integral hα (by positivity),
            n75_gterm_norm_integral hα (by positivity)]
      _ ≤ Real.exp (-r) ^ n * (√(π / r) / 2) + Real.exp (-r) ^ n * (√(π / r) / 2) := by
          gcongr
          · exact n75_exp_shift_le hα (by norm_num) n
          · exact n75_exp_shift_le hα (by norm_num) n
      _ = √(π / r) * Real.exp (-r) ^ n := by ring
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle
    ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _)
  exact Real.exp_lt_one_iff.2 (by linarith)

/-! ### The sum over `n` for fixed `w` -/

/-- `G(w) = Σ_{m∈ℤ} (m + 1/6) e^{−α(1+w²)(m+1/6)²}`. -/
def n75_Gw (α : ℂ) (w : ℝ) : ℂ :=
  ∑' m : ℤ, ((m : ℂ) + ((1 / 6 : ℝ) : ℂ)) *
    cexp (-(α * (1 + (w : ℂ) ^ 2)) * ((m : ℂ) + ((1 / 6 : ℝ) : ℂ)) ^ 2)

lemma n75_one_add_sq_ne (w : ℝ) : (1 + (w : ℂ) ^ 2) ≠ 0 := by
  rw [show (1 + (w : ℂ) ^ 2) = ((1 + w ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact ofReal_ne_zero.2 (by positivity)

lemma n75_re_beta_pos {α : ℂ} (hα : 0 < α.re) (w : ℝ) : 0 < (α * (1 + (w : ℂ) ^ 2)).re := by
  rw [show (1 + (w : ℂ) ^ 2) = ((1 + w ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
  positivity

lemma n75_pi_sq_div_div {X : ℂ} (hX : X ≠ 0) : (π : ℂ) ^ 2 / ((π : ℂ) ^ 2 / X) = X := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

lemma n75_G_hasSum {α : ℂ} (hα : 0 < α.re) (w : ℝ) :
    HasSum (fun n : ℕ ↦ n75_Fn α n w) (n75_Gw α w) := by
  have hX := n75_re_beta_pos hα w
  have hX0 : α * (1 + (w : ℂ) ^ 2) ≠ 0 := fun h ↦ by simp [h] at hX
  have hb : 0 < ((π : ℂ) ^ 2 / (α * (1 + (w : ℂ) ^ 2))).re := by
    have := n75_re_ofReal_div_pos hX (p := π ^ 2) (by positivity)
    simpa using this
  have hs := QSeries.Analytic.summable_int_add_mul_exp hb ((1 / 6 : ℝ) : ℂ)
  rw [n75_pi_sq_div_div hX0] at hs
  refine hs.hasSum.nat_add_neg_add_one.congr_fun fun n ↦ ?_
  rw [n75_Fn]
  push_cast
  have e : (-((n : ℂ) + 1) + 1 / 6) = -((n : ℂ) + 5 / 6) := by ring
  rw [e, neg_sq]
  ring

/-! ### The dual sum over `k` for fixed `w` -/

/-- `D = α√α/(2π√π)`. -/
def n75_Dw (α : ℂ) : ℂ := α * α ^ (1 / 2 : ℂ) / (2 * π * ((Real.sqrt π : ℝ) : ℂ))

lemma n75_D_ne {α : ℂ} (hα : 0 < α.re) : n75_Dw α ≠ 0 := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [n75_Dw]
  exact div_ne_zero (mul_ne_zero hα0 (n75_sqrt_ne hα)) (by simp [hπ, hsπ])

/-- The dual exponent `b_w = (π²/α)/(1+w²)`. -/
def n75_b (α : ℂ) (w : ℝ) : ℂ := (π : ℂ) ^ 2 / α * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)

lemma n75_b_re {α : ℂ} (hα : 0 < α.re) (w : ℝ) : 0 < (n75_b α w).re := by
  rw [n75_b, Complex.re_mul_ofReal]
  have := n75_re_ofReal_div_pos hα (p := π ^ 2) (by positivity)
  push_cast at this
  exact mul_pos this (by positivity)

lemma n75_G_dual {α : ℂ} (hα : 0 < α.re) (w : ℝ) :
    HasSum (fun k : ℕ ↦ ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) * ((k : ℂ) + 1) *
        cexp (-n75_b α w * ((k : ℂ) + 1) ^ 2))
      (n75_Dw α * ((((1 + w ^ 2) * √(1 + w ^ 2)) : ℝ) : ℂ) * n75_Gw α w) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : 0 < 1 + w ^ 2 := by positivity
  have hsc : ((1 + w ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hsπ : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := QSeries.Analytic.hasSum_nat_mul_sin_exp (n75_b_re hα w) (1 / 6)
  have e1 : (π : ℂ) ^ 2 / n75_b α w = α * (1 + (w : ℂ) ^ 2) := by
    rw [n75_b]; push_cast
    have : (1 + (w : ℂ) ^ 2) ≠ 0 := n75_one_add_sq_ne w
    field_simp
  have e2 : (π : ℂ) / n75_b α w = (((1 + w ^ 2) / π : ℝ) : ℂ) * α := by
    rw [n75_b]; push_cast
    have : (1 + (w : ℂ) ^ 2) ≠ 0 := n75_one_add_sq_ne w
    field_simp
  have e3 : ((π : ℂ) / n75_b α w) ^ (1 / 2 : ℂ) =
      ((√(1 + w ^ 2) / √π : ℝ) : ℂ) * α ^ (1 / 2 : ℂ) := by
    rw [e2, n75_cpow_ofReal_mul (by positivity)]
    congr 1
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hhalf, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ Real.pi_pos.le]
  have e4 : (π : ℂ) / (2 * n75_b α w) * ((π : ℂ) / n75_b α w) ^ (1 / 2 : ℂ) =
      n75_Dw α * ((((1 + w ^ 2) * √(1 + w ^ 2)) : ℝ) : ℂ) := by
    rw [e3, n75_Dw, n75_b]
    push_cast
    have : (1 + (w : ℂ) ^ 2) ≠ 0 := n75_one_add_sq_ne w
    field_simp
  rw [e1, e4] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show 2 * π * ((k : ℝ) + 1) * (1 / 6) = π * ((k : ℝ) + 1) / 3 by ring]
  ring

/-! ### Dominated convergence in `w` -/

/-- The truncated dual integrand. -/
def n75_GK (α : ℂ) (K : ℕ) (w : ℝ) : ℂ :=
  (n75_Dw α)⁻¹ * ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ) *
    ∑ k ∈ range K, ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) * ((k : ℂ) + 1) *
      cexp (-n75_b α w * ((k : ℂ) + 1) ^ 2)

lemma n75_GK_tendsto {α : ℂ} (hα : 0 < α.re) (w : ℝ) :
    Tendsto (fun K ↦ n75_GK α K w) atTop (𝓝 (n75_Gw α w)) := by
  have h := ((n75_G_dual hα w).tendsto_sum_nat).const_mul
    ((n75_Dw α)⁻¹ * ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ))
  have hne : ((((1 + w ^ 2) * √(1 + w ^ 2)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (QSeries.Analytic.one_add_sq_mul_sqrt_ne w)
  have e : (n75_Dw α)⁻¹ * ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ) *
      (n75_Dw α * ((((1 + w ^ 2) * √(1 + w ^ 2)) : ℝ) : ℂ) * n75_Gw α w) = n75_Gw α w := by
    have := n75_D_ne hα
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ _ (n75_Dw α), mul_comm _ (n75_Dw α), ← mul_assoc,
      mul_assoc _ _ (((((1 + w ^ 2) * √(1 + w ^ 2)) : ℝ) : ℂ)), ← ofReal_mul,
      inv_mul_cancel₀ (QSeries.Analytic.one_add_sq_mul_sqrt_ne w), ofReal_one, mul_one,
      inv_mul_cancel₀ this, one_mul]
  rw [e] at h
  exact h

lemma n75_GK_bound {α : ℂ} (hα : 0 < α.re) :
    ∃ C : ℝ, ∀ K : ℕ, ∀ w : ℝ, ‖n75_GK α K w‖ ≤ C * (1 + w ^ 2)⁻¹ := by
  obtain ⟨C0, hC0⟩ := QSeries.Analytic.norm_sum_mul_exp_sq_le
  set c := (π : ℂ) ^ 2 / α with hc
  have hcre : 0 < c.re := by
    have := n75_re_ofReal_div_pos hα (p := π ^ 2) (by positivity)
    push_cast at this; exact this
  refine ⟨‖(n75_Dw α)⁻¹‖ * (C0 * 2 * (1 + ‖c‖ / c.re) / √c.re), fun K w ↦ ?_⟩
  have hs : 0 < 1 + w ^ 2 := by positivity
  have hsq : 0 < √(1 + w ^ 2) := Real.sqrt_pos.2 hs
  have hb := hC0 _ 2 n75_sin_partial_bound (n75_b α w) (n75_b_re hα w) K
  have hbre : (n75_b α w).re = c.re * (1 + w ^ 2)⁻¹ := by
    rw [n75_b, Complex.re_mul_ofReal]
  have hbn : ‖n75_b α w‖ = ‖c‖ * (1 + w ^ 2)⁻¹ := by
    rw [n75_b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  have hratio : ‖n75_b α w‖ / (n75_b α w).re = ‖c‖ / c.re := by
    rw [hbre, hbn]; field_simp
  have hsqrt : √((n75_b α w).re) = √c.re / √(1 + w ^ 2) := by
    rw [hbre, ← div_eq_mul_inv, Real.sqrt_div' _ hs.le]
  rw [hratio, hsqrt] at hb
  rw [n75_GK, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hpos : 0 ≤ ‖(n75_Dw α)⁻¹‖ * ((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ := by positivity
  calc ‖(n75_Dw α)⁻¹‖ * ((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ * ‖∑ k ∈ range K,
        ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) * ((k : ℂ) + 1) *
          cexp (-n75_b α w * ((k : ℂ) + 1) ^ 2)‖
      ≤ ‖(n75_Dw α)⁻¹‖ * ((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ *
          (C0 * 2 * (1 + ‖c‖ / c.re) / (√c.re / √(1 + w ^ 2))) :=
        mul_le_mul_of_nonneg_left hb hpos
    _ = ‖(n75_Dw α)⁻¹‖ * (C0 * 2 * (1 + ‖c‖ / c.re) / √c.re) * (1 + w ^ 2)⁻¹ := by
        have : 0 < √c.re := Real.sqrt_pos.2 hcre
        field_simp

lemma n75_GK_continuous (α : ℂ) (K : ℕ) : Continuous (n75_GK α K) := by
  have hρ : Continuous (fun w : ℝ ↦ (1 + w ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun w ↦ (by positivity : (0 : ℝ) < 1 + w ^ 2).ne'
  have hσ := QSeries.Analytic.continuous_inv_one_add_sq_mul_sqrt
  unfold n75_GK n75_b
  refine (continuous_const.mul (continuous_ofReal.comp hσ)).mul
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_)
  exact Complex.continuous_exp.comp (((continuous_const.mul
    (continuous_ofReal.comp hρ)).neg).mul continuous_const)

lemma n75_GK_integral {α : ℂ} (hα : 0 < α.re) (K : ℕ) :
    ∫ w in Ioi (0 : ℝ), n75_GK α K w =
      (n75_Dw α)⁻¹ * ∑ k ∈ range K, ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) * ((k : ℂ) + 1) *
        ∫ u in (0 : ℝ)..1, cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2) * (1 - (u : ℂ) ^ 2)) := by
  have e : ∀ w : ℝ, n75_GK α K w = ∑ k ∈ range K, (n75_Dw α)⁻¹ *
      (((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) * ((k : ℂ) + 1)) *
      (cexp (-((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2) * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) *
        ((((1 + w ^ 2) * √(1 + w ^ 2))⁻¹ : ℝ) : ℂ)) := by
    intro w
    rw [n75_GK, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [n75_b]
    have : -((π : ℂ) ^ 2 / α * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ)) * ((k : ℂ) + 1) ^ 2 =
        -((π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2) * (((1 + w ^ 2)⁻¹ : ℝ) : ℂ) := by ring
    rw [this]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun k _ ↦
    ((QSeries.Analytic.integrableOn_exp_div_one_add_sq _).const_mul _), mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, QSeries.Analytic.integral_exp_one_sub_sq_eq]
  ring

/-! ### Theorem 202 -/

/-- The general form: if `Σ_{n≥0} (e^{−α(n+1/6)²} − e^{−α(n+5/6)²}) = T` with `Re α > 0`, then
`T = lim_K (4/√α)·Σ_{k=1}^{K} sin(πk/3)·F(πk/√α)`. -/
theorem n75_dawson_series {α : ℂ} (hα : 0 < α.re) {T : ℂ}
    (hT : HasSum (fun n : ℕ ↦ cexp (-α * ((n : ℂ) + 1 / 6) ^ 2) -
      cexp (-α * ((n : ℂ) + 5 / 6) ^ 2)) T) :
    Tendsto (fun K : ℕ ↦ 4 / α ^ (1 / 2 : ℂ) * ∑ k ∈ range K,
        ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) *
          n75_dawson (π * ((k : ℂ) + 1) / α ^ (1 / 2 : ℂ)))
      atTop (𝓝 T) := by
  set κ : ℂ := (π : ℂ) ^ (1 / 2 : ℂ) / (2 * α ^ (1 / 2 : ℂ)) with hκ
  have hsα := n75_sqrt_ne hα
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hκ0 : κ ≠ 0 := by
    rw [hκ, n75_pi_cpow_half]; exact div_ne_zero hsπ (mul_ne_zero two_ne_zero hsα)
  -- `T κ = ∫ G`
  have h1 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun n ↦ (n75_Fn_integrable hα n).integrableOn) (n75_Fn_summable hα)
  simp_rw [n75_Fn_integral hα] at h1
  have hG : ∀ w, ∑' n : ℕ, n75_Fn α n w = n75_Gw α w := fun w ↦ (n75_G_hasSum hα w).tsum_eq
  simp_rw [hG] at h1
  have hTk : T * κ = ∫ w in Ioi (0 : ℝ), n75_Gw α w := (hT.mul_right κ).unique h1
  -- `∫ G = lim ∫ G_K`
  obtain ⟨C, hC⟩ := n75_GK_bound hα
  have h2 : Tendsto (fun K ↦ ∫ w in Ioi (0 : ℝ), n75_GK α K w) atTop
      (𝓝 (∫ w in Ioi (0 : ℝ), n75_Gw α w)) :=
    tendsto_integral_of_dominated_convergence (fun w ↦ C * (1 + w ^ 2)⁻¹)
      (fun K ↦ (n75_GK_continuous α K).aestronglyMeasurable)
      (integrable_inv_one_add_sq.const_mul C).integrableOn
      (fun K ↦ ae_of_all _ fun w ↦ hC K w) (ae_of_all _ fun w ↦ n75_GK_tendsto hα w)
  rw [← hTk] at h2
  have h3 := h2.const_mul κ⁻¹
  rw [show κ⁻¹ * (T * κ) = T by field_simp] at h3
  refine h3.congr fun K ↦ ?_
  rw [n75_GK_integral hα, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [n75_dawson]
  have hx2 : (π * ((k : ℂ) + 1) / α ^ (1 / 2 : ℂ)) ^ 2 = (π : ℂ) ^ 2 / α * ((k : ℂ) + 1) ^ 2 := by
    rw [div_pow, n75_sqrt_sq]; ring
  rw [hx2, hκ, n75_pi_cpow_half, n75_Dw]
  field_simp
  rw [n75_sqrt_sq]
  ring

/-- **Theorem 202** of v193: for `Re τ > 0`, `q = e^{−τ}`, `α = 3τ/2`,
`q^{1/24}Ψ(q) = (4/√α)·Σ_{k≥1} sin(πk/3)·F(πk/√α)` (the series as the limit of its partial sums),
`F(x) = e^{−x²}∫₀^x e^{s²}ds` Dawson's function (`n75_dawson`, `n75_dawson_eq`).

Scope: `Ψ = n75_Psi`, principal roots, `q^{1/24} = e^{−τ/24}`. Hypotheses as in the text (Lemma P200
in the analytic form `QSeries.Analytic.falseTheta_complex`). Poisson summation for the
discontinuous `sgn(x)e^{−αx²}` is replaced by a Gaussian integral representation and the theta
transformation; not formalised: the equivalent principal-value integral form of Mordell's type.
[formalises: v193 Theorem 202 (the Dawson series)] -/
theorem n75_thm202 {τ : ℂ} (hτ : 0 < τ.re) :
    Tendsto (fun K : ℕ ↦ 4 / (3 * τ / 2) ^ (1 / 2 : ℂ) * ∑ k ∈ range K,
        ((Real.sin (π * ((k : ℝ) + 1) / 3) : ℝ) : ℂ) *
          n75_dawson (π * ((k : ℂ) + 1) / (3 * τ / 2) ^ (1 / 2 : ℂ)))
      atTop (𝓝 (cexp (-τ / 24) * n75_Psi (cexp (-τ)))) := by
  have hα : 0 < (3 * τ / 2).re := by
    have : (3 * τ / 2).re = 3 / 2 * τ.re := by simp; ring
    rw [this]; positivity
  exact n75_dawson_series hα (n75_theta_form hτ)

end MockTheta.N75
