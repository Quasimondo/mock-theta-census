module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Fourier coefficients and Sturm's coefficient formula for the holomorphic projection

For `f : ℂ → ℂ` (a function on the upper half-plane, `τ = u + iv`):

* `fourierCoeffAt f D v = ∫₀¹ f(u + iv)e^{−2πiDu} du`, the `D`-th Fourier coefficient at height
  `v` (so `f(τ) = Σ_D fourierCoeffAt f D v · e^{2πiDu}` for nice `f`; for a holomorphic
  `q`-series `Σ c_D q^D` it is `c_D e^{−2πDv}`);
* `holProjCoeff f D = 4πD ∫₀^∞ fourierCoeffAt f D v · e^{−2πDv} dv`, Sturm's formula for the
  `D`-th coefficient (`D > 0`) of the holomorphic projection in weight `2` (for weight `k` the
  factor is `(4πD)^{k−1}/(k − 2)!` and the integrand has `v^{k−2}`); for a holomorphic `q`-series
  it returns `c_D` (`holProjCoeff_hol`).

* `intervalIntegral_cexp_int`: `∫₀¹ e^{2πiku} du = [k = 0]` for `k ∈ ℤ`;
* `fourierCoeffAt_tsum`: if `f(u + iv) = Σ_i c_i e^{2πiN_i u}` with `Σ‖c_i‖ < ∞`, `N_i ∈ ℤ`, then
  `fourierCoeffAt f D v = Σ_i [N_i = D] c_i`.

That `holProjCoeff` gives the coefficients of a modular form (the projection theorem) is not
proved here.
-/

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Set

namespace QSeries.HolProj

/-- The `D`-th Fourier coefficient of `f` at height `v`: `∫₀¹ f(u + iv)e^{−2πiDu} du`. -/
def fourierCoeffAt (f : ℂ → ℂ) (D : ℤ) (v : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, f (u + v * I) * cexp (-(2 * π * I * D * u))

/-- Sturm's formula for the `D`-th coefficient of the holomorphic projection in weight `2`:
`4πD ∫₀^∞ a_D(v)e^{−2πDv} dv` with `a_D(v) = fourierCoeffAt f D v`. -/
def holProjCoeff (f : ℂ → ℂ) (D : ℕ) : ℂ :=
  4 * π * D * ∫ v in Ioi (0 : ℝ), fourierCoeffAt f D v * (Real.exp (-(2 * π * D * v)) : ℂ)

/-- `∫₀¹ e^{2πiku} du = [k = 0]` for `k ∈ ℤ`. -/
theorem intervalIntegral_cexp_int (k : ℤ) :
    ∫ u in (0 : ℝ)..1, cexp (2 * π * I * k * u) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, this, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show 2 * π * I * k * ((1 : ℝ) : ℂ) = k * (2 * π * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]; simp

/-- **Fourier coefficients of an absolutely convergent exponential series**: if
`f(u + iv) = Σ_i c_i e^{2πiN_i u}` for all real `u`, with `Σ_i ‖c_i‖ < ∞` and `N_i ∈ ℤ`, then
`fourierCoeffAt f D v = Σ_i [N_i = D] c_i`. -/
theorem fourierCoeffAt_tsum {ι : Type*} [Countable ι] {c : ι → ℂ}
    (hc : Summable fun i ↦ ‖c i‖) (N : ι → ℤ) (D : ℤ) {f : ℂ → ℂ} {v : ℝ}
    (hf : ∀ u : ℝ, f (u + v * I) = ∑' i, c i * cexp (2 * π * I * N i * u)) :
    fourierCoeffAt f D v = ∑' i, if N i = D then c i else 0 := by
  set F : ι → ℝ → ℂ := fun i u ↦ c i * cexp (2 * π * I * ((N i - D : ℤ) : ℂ) * u)
  have hF : ∀ u : ℝ, f (u + v * I) * cexp (-(2 * π * I * D * u)) = ∑' i, F i u := by
    intro u
    rw [hf, ← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    simp only [F, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hnorm : ∀ i u, ‖F i u‖ = ‖c i‖ := fun i u ↦ by
    simp only [F, norm_mul]
    rw [show 2 * π * I * ((N i - D : ℤ) : ℂ) * u = ((2 * π * (N i - D : ℤ) * u : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcont : ∀ i, Continuous (F i) := fun i ↦ by fun_prop
  unfold fourierCoeffAt
  simp_rw [hF]
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioc 0 1))]
  · refine tsum_congr fun i ↦ ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [F, intervalIntegral.integral_const_mul, intervalIntegral_cexp_int, sub_eq_zero]
    split_ifs <;> simp
  · exact fun i ↦ (hcont i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine hc.congr fun i ↦ ?_
    simp_rw [hnorm]
    simp

/-- For a single holomorphic term: `4πD ∫₀^∞ c e^{−2πDv}e^{−2πDv} dv = c` (`D > 0`). -/
theorem four_pi_mul_integral_exp {D : ℕ} (hD : 0 < D) (c : ℂ) :
    4 * π * D * ∫ v in Ioi (0 : ℝ), c * (Real.exp (-(2 * π * D * v)) : ℂ) *
      (Real.exp (-(2 * π * D * v)) : ℂ) = c := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have e : ∀ v : ℝ, c * (Real.exp (-(2 * π * D * v)) : ℂ) * (Real.exp (-(2 * π * D * v)) : ℂ) =
      c * ((Real.exp ((-(4 * π * D)) * v) : ℝ) : ℂ) := fun v ↦ by
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  simp_rw [e]
  rw [integral_const_mul, integral_complex_ofReal, integral_exp_mul_Ioi (by nlinarith [pi_pos])]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp

end QSeries.HolProj
