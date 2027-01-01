module

public import MockTheta.N77AK3P411
public import QSeries.Analytic.MaassPeriodIntegral
import Mathlib.Tactic

/-!
# v289 Lemma P410 (2) with the integral formula of the text

The text's `H_{W₂}(z) = (√2z/π)∫₀^∞ (√t(z² + t²)^{−1/2}·u_x(it)/i − iz√t(z² + t²)^{−3/2}·u(it)) dt`
(`n77_ak4_Hint`, principal branches) equals `n77_ak2_HW = −√2z·Φ₁(√2z)` on `Re z > 0`
(`n77_ak4_Hint_eq`): the period function of the rescaled vector is the integral along the
imaginary axis of `QSeries.Analytic.maass_period_eq_integral` (Lewis–Zagier), and after
`t ↦ √2t` its integrand is the text's. Hence the exact Fricke law with the integral formula
(`n77_ak4_P410_two`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- **The text's `H_{W₂}`**:
`(√2z/π)∫₀^∞ (√t(z² + t²)^{−1/2}·u_x(it)/i − iz√t(z² + t²)^{−3/2}·u(it)) dt`
with principal powers (`(z² + t²)^{−1/2} = 1/√(z² + t²)`). -/
def n77_ak4_Hint (z : ℂ) : ℂ :=
  √2 * z / π * ∫ t in Ioi (0 : ℝ), (((√t : ℝ) : ℂ) * (z ^ 2 + (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
    n77_ak2_ux t - I * (z * ((√t : ℝ) : ℂ) * (z ^ 2 + (t : ℂ) ^ 2) ^ (-(3 / 2 : ℂ))) * n77_ak2_u t)

/-- The two integrands of `maass_period_eq_integral` for the component `k = 1`. -/
def n77_ak4_gA (w : ℂ) (t : ℝ) : ℂ :=
  w ^ 1 * ((t : ℂ) ^ 2 + w ^ 2) ^ (-((3 / 2 : ℝ) : ℂ)) * ((t : ℂ) * maassPhi0 n77_ak2_DD 0 1 t)

def n77_ak4_gB (w : ℂ) (t : ℝ) : ℂ :=
  w ^ 0 * ((t : ℂ) ^ 2 + w ^ 2) ^ (-((1 / 2 : ℝ) : ℂ)) * maassPhi1 n77_ak2_DD 0 1 t

lemma n77_ak4_two_cpow_half : (√2 : ℂ) * ((2 : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) = 1 := by
  rw [← ofReal_neg, ← ofReal_cpow (by norm_num), Real.sqrt_eq_rpow, ← ofReal_mul,
    ← Real.rpow_add two_pos]
  norm_num

lemma n77_ak4_two_cpow_three_half :
    (√2 : ℂ) ^ 3 * ((2 : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) : ℂ)) = 1 := by
  rw [← ofReal_neg, ← ofReal_cpow (by norm_num), show -(3 / 2 : ℝ) = -(1 / 2) + -1 by norm_num,
    Real.rpow_add two_pos, Real.rpow_neg_one]
  have h1 := n77_ak4_two_cpow_half
  rw [← ofReal_neg, ← ofReal_cpow (by norm_num)] at h1
  have h2 : (√2 : ℂ) ^ 2 = 2 := by norm_cast; rw [Real.sq_sqrt (by norm_num)]
  push_cast at h1 ⊢
  linear_combination (√2 : ℂ) ^ 2 / 2 * h1 + (1 / 2 : ℂ) * h2

/-- The integrand of `n77_ak4_Hint` in terms of `g_A`, `g_B` at `w = √2z`, `t = √2s`. -/
lemma n77_ak4_integrand {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) :
    ((√s : ℝ) : ℂ) * (z ^ 2 + (s : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) * n77_ak2_ux s -
      I * (z * ((√s : ℝ) : ℂ) * (z ^ 2 + (s : ℂ) ^ 2) ^ (-(3 / 2 : ℂ))) * n77_ak2_u s =
    -(2 * √2 * π) * n77_ak4_gB (√2 * z) (√2 * s) - √2 * I * n77_ak4_gA (√2 * z) (√2 * s) := by
  have hX : (s : ℂ) ^ 2 + z ^ 2 ≠ 0 := slitPlane_ne_zero (sq_add_sq_mem_slitPlane s hz)
  have h2 : (√2 : ℂ) ^ 2 = 2 := by norm_cast; rw [Real.sq_sqrt (by norm_num)]
  have hsq : ((√s : ℝ) : ℂ) * ((√s : ℝ) : ℂ) = s := by
    rw [← ofReal_mul, Real.mul_self_sqrt hs.le]
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have e0 : ((√2 * s : ℝ) : ℂ) ^ 2 + ((√2 : ℂ) * z) ^ 2 =
      ((2 : ℝ) : ℂ) * ((s : ℂ) ^ 2 + z ^ 2) := by
    push_cast; rw [mul_pow, mul_pow, h2]; ring
  have eA : maassPhi0 n77_ak2_DD 0 1 ((√2 * s : ℝ) : ℂ) = n77_ak2_A s := by
    rw [n77_ak2_phi0]; congr 1; field_simp
  have eB : maassPhi1 n77_ak2_DD 0 1 ((√2 * s : ℝ) : ℂ) = -((s / 24 : ℝ) * n77_ak2_B s) := by
    rw [n77_ak2_phi1]
    simp only [Fin.isValue, one_ne_zero, if_false, neg_one_mul]
    congr 3
    · field_simp
    · field_simp
  have ez : z ^ 2 + (s : ℂ) ^ 2 = (s : ℂ) ^ 2 + z ^ 2 := by ring
  simp only [n77_ak4_gA, n77_ak4_gB, e0, eA, eB, n77_ak2_ux, n77_ak2_u, ez]
  rw [ofReal_mul_cpow two_pos hX, ofReal_mul_cpow two_pos hX]
  have h1 := n77_ak4_two_cpow_half
  have h3 := n77_ak4_two_cpow_three_half
  generalize ((2 : ℝ) : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) = p1 at h1 ⊢
  generalize ((2 : ℝ) : ℂ) ^ (-((3 / 2 : ℝ) : ℂ)) = p3 at h3 ⊢
  push_cast
  generalize ((s : ℂ) ^ 2 + z ^ 2) ^ (-(1 / 2 : ℂ)) = q1
  generalize ((s : ℂ) ^ 2 + z ^ 2) ^ (-(3 / 2 : ℂ)) = q3
  rw [show ((√s : ℝ) : ℂ) = (√s : ℂ) from rfl] at hsq
  linear_combination (π / 12 * q1 * n77_ak2_B s) * hsq - I * z * q3 * n77_ak2_A s * hsq +
    (-(π / 12) * s * q1 * n77_ak2_B s) * h1 + I * z * s * q3 * n77_ak2_A s * h3

lemma n77_ak4_re_mul {z : ℂ} (hz : 0 < z.re) : 0 < ((√2 : ℂ) * z).re := by
  rw [show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl, re_ofReal_mul]
  exact mul_pos (Real.sqrt_pos.2 two_pos) hz

lemma n77_ak4_intA {w : ℂ} (hw : 0 < w.re) (h : n77_ak2_Cohen) :
    IntegrableOn (n77_ak4_gA w) (Ioi 0) :=
  integrableOn_sq_add_sq 1 (by norm_num) (continuous_ofReal.continuousOn.mul
    (continuousOn_maassPhi0 0 1)) (integrableOn_mul_maassPhi0 (n77_ak2_maassFE h) 1) hw

lemma n77_ak4_intB {w : ℂ} (hw : 0 < w.re) (h : n77_ak2_Cohen) :
    IntegrableOn (n77_ak4_gB w) (Ioi 0) :=
  integrableOn_sq_add_sq 0 (by norm_num) (continuousOn_maassPhi1 0 1)
    (integrableOn_maassPhi1 (n77_ak2_maassFE h) 1) hw

lemma n77_ak4_subst (g : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), g t = (√2 : ℂ) * ∫ s in Ioi (0 : ℝ), g (√2 * s) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [integral_comp_mul_left_Ioi g 0 hs, mul_zero, Complex.real_smul, ← mul_assoc]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast hs.ne'), one_mul]

lemma n77_ak4_int_comp {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun s : ℝ ↦ g (√2 * s)) (Ioi 0) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  exact (integrableOn_Ioi_comp_mul_left_iff g 0 hs).2 (by rw [mul_zero]; exact hg)

/-- **The text's integral is `H_{W₂}`**: `n77_ak4_Hint z = n77_ak2_HW h z` for `Re z > 0`. -/
theorem n77_ak4_Hint_eq (h : n77_ak2_Cohen) {z : ℂ} (hz : 0 < z.re) :
    n77_ak4_Hint z = n77_ak2_HW h z := by
  have hw := n77_ak4_re_mul hz
  have hP := maass_period_eq_integral (n77_ak2_maassFE h) n77_ak2_W_sq (n77_ak2_Phi_spec h).1
    (n77_ak3_Phi_psi h) 1 hw
  have hA : ∫ t in Ioi (0 : ℝ), n77_ak4_gA (√2 * z) t =
      (√2 : ℂ) * ∫ s in Ioi (0 : ℝ), n77_ak4_gA (√2 * z) (√2 * s) := n77_ak4_subst _
  have hB : ∫ t in Ioi (0 : ℝ), n77_ak4_gB (√2 * z) t =
      (√2 : ℂ) * ∫ s in Ioi (0 : ℝ), n77_ak4_gB (√2 * z) (√2 * s) := n77_ak4_subst _
  simp only [n77_ak4_gA, n77_ak4_gB] at hA hB
  rw [n77_ak2_HW, hP, hA, hB, n77_ak4_Hint,
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ n77_ak4_integrand hz hs,
    integral_sub ((n77_ak4_int_comp (n77_ak4_intB hw h)).const_mul _)
      ((n77_ak4_int_comp (n77_ak4_intA hw h)).const_mul _), integral_const_mul,
    integral_const_mul]
  simp only [n77_ak4_gA, n77_ak4_gB]
  have h2 : (√2 : ℂ) * √2 = 2 := by
    norm_cast; rw [Real.mul_self_sqrt (by norm_num)]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  generalize ∫ s in Ioi (0 : ℝ), ((√2 : ℂ) * z) ^ 1 * (((√2 * s : ℝ) : ℂ) ^ 2 +
    ((√2 : ℂ) * z) ^ 2) ^ (-((3 / 2 : ℝ) : ℂ)) * (((√2 * s : ℝ) : ℂ) *
      maassPhi0 n77_ak2_DD 0 1 ((√2 * s : ℝ) : ℂ)) = XA
  generalize ∫ s in Ioi (0 : ℝ), ((√2 : ℂ) * z) ^ 0 * (((√2 * s : ℝ) : ℂ) ^ 2 +
    ((√2 : ℂ) * z) ^ 2) ^ (-((1 / 2 : ℝ) : ℂ)) * maassPhi1 n77_ak2_DD 0 1 ((√2 * s : ℝ) : ℂ) = XB
  field_simp
  ring

/-- **Lemma P410 (2)** (given Cohen's symmetry): the text's integral
`H_{W₂}(z) = (√2z/π)∫₀^∞ (√t(z² + t²)^{−1/2}·u_x(it)/i − iz√t(z² + t²)^{−3/2}·u(it)) dt` is
holomorphic on `Re z > 0` and `f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z)` for `Re z > 0`, `z ∉ ℝ`.

Scope: `u(it) = √t·Σ T(n)K₀(π|n|t/12)` and `u_x(it)/i` are the K-Bessel series `n77_ak2_u`,
`n77_ak2_ux`, `f` the `q`-series of `T(n)` on `ℍ ∪ ℍ₋`; Cohen's symmetry enters on the
imaginary axis (`n77_ak2_Cohen`, a hypothesis); the identity is proved through the Lewis–Zagier
period function (`n77_ak4_Hint_eq`, `maass_period_eq_integral`), not through the Green's-form
path integral of part (1), which is not formalised.
[formalises: v289 Lemma P410 (2, given Cohen 1988 symmetry)] -/
theorem n77_ak4_P410_two (h : n77_ak2_Cohen) :
    DifferentiableOn ℂ n77_ak4_Hint {z : ℂ | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re → z.im ≠ 0 →
      n77_ak2_f (-1 / (2 * z)) + (√2 * z) * n77_ak2_f (-z) = n77_ak4_Hint z := by
  refine ⟨((n77_ak2_HW_diff h).mono fun z hz ↦ mem_slitPlane_iff.2 (Or.inl hz)).congr
    fun z hz ↦ n77_ak4_Hint_eq h hz, fun z hz him ↦ ?_⟩
  rw [n77_ak4_Hint_eq h hz]
  exact (n77_ak2_P410_two h).2 z him

/-- Lemma P410 (3) with the text's integral: `f(−1/(2x)) + √2x·conj f(x) = H_{W₂}(x)` for
rational `x > 0` (given Cohen's symmetry). -/
theorem n77_ak4_P410_three (h : n77_ak2_Cohen) (x : ℚ) (hx : 0 < x) :
    n77_ae1_H x = n77_ak4_Hint (x : ℂ) := by
  rw [n77_ak3_P410_three h x hx, n77_ak4_Hint_eq h (by simpa using hx)]

end MockTheta.N77
