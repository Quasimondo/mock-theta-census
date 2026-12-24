module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Absolutely convergent trigonometric series with integer frequencies

For a family `c : ι → ℂ` with `Σ ‖c i‖ < ∞`, integer frequencies `z : ι → ℤ` and a period
`L > 0`, let `f(u) = Σ_i c_i·e^{2πi z_i u/L}`.

* `fourier_fiber_eq`: `(1/L)·∫₀^L f(u)e^{−2πimu/L} du = Σ_{z_i = m} c_i` (the coefficient of the
  frequency `m`);
* `tsum_freq_eq_zero_of_disjoint`: if two such series agree for all real `u` and their frequency
  sets are disjoint, both vanish identically.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

/-- `∫₀^L e^{2πiku/L} du = L` for `k = 0` and `0` otherwise. -/
lemma integral_cexp_int_freq {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ u in (0 : ℝ)..L, cexp (2 * π * I * k * u / L) = if k = 0 then (L : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * k / L : ℂ) ≠ 0 := by
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp; simp [hk', hπ, I_ne_zero, hL.ne']
    have e : ∀ u : ℝ, cexp (2 * π * I * k * u / L) = cexp ((2 * π * I * k / L) * u) := fun u ↦ by
      ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [show (2 * π * I * k / L : ℂ) * L = k * (2 * π * I) by field_simp,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- The coefficient of the frequency `m` of `Σ_i c_i·e^{2πiz_iu/L}` is `Σ_{z_i = m} c_i`. -/
theorem fourier_fiber_eq {ι : Type*} [Countable ι] {L : ℝ} (hL : 0 < L) {c : ι → ℂ}
    (hc : Summable fun i ↦ ‖c i‖) (z : ι → ℤ) (m : ℤ) :
    (1 / L : ℂ) * ∫ u in (0 : ℝ)..L,
        (∑' i, c i * cexp (2 * π * I * z i * u / L)) * cexp (-(2 * π * I * m * u / L)) =
      ∑' i, if z i = m then c i else 0 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set F : ι → ℝ → ℂ := fun i u ↦ c i * cexp (2 * π * I * ((z i - m : ℤ) : ℂ) * u / L)
  have hF : ∀ u : ℝ, (∑' i, c i * cexp (2 * π * I * z i * u / L)) *
      cexp (-(2 * π * I * m * u / L)) = ∑' i, F i u := fun u ↦ by
    rw [← tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    simp only [F, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hF]
  have hcont : ∀ i, Continuous (F i) := fun i ↦ by fun_prop
  have hnorm : ∀ i u, ‖F i u‖ = ‖c i‖ := fun i u ↦ by
    simp only [F, norm_mul]
    rw [show (2 * π * I * ((z i - m : ℤ) : ℂ) * u / L : ℂ) =
      ((2 * π * ((z i - m : ℤ) : ℝ) * u / L : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [intervalIntegral.integral_of_le hL.le]
  rw [← integral_tsum_of_summable_integral_norm
    (fun i ↦ (hcont i).integrableOn_Ioc) ?_]
  · rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have h := integral_cexp_int_freq hL (z i - m)
    rw [intervalIntegral.integral_of_le hL.le] at h
    simp only [F]
    rw [integral_const_mul, h]
    by_cases hz : z i = m
    · simp [hz]; field_simp
    · have : z i - m ≠ 0 := sub_ne_zero.2 hz
      simp [hz, this]
  · simp_rw [hnorm]
    refine (hc.mul_left (volume.real (Set.Ioc (0 : ℝ) L))).congr fun i ↦ ?_
    simp [integral_const, smul_eq_mul]

/-- Two absolutely convergent trigonometric series with integer frequencies (period `L`) that
agree everywhere and have disjoint frequency sets vanish. -/
theorem tsum_freq_eq_zero_of_disjoint {ι κ : Type*} [Countable ι] [Countable κ] {L : ℝ}
    (hL : 0 < L) {c : ι → ℂ} {d : κ → ℂ} (hc : Summable fun i ↦ ‖c i‖)
    (hd : Summable fun j ↦ ‖d j‖) (z : ι → ℤ) (y : κ → ℤ) (hzy : ∀ i j, z i ≠ y j)
    (h : ∀ u : ℝ, ∑' i, c i * cexp (2 * π * I * z i * u / L) =
      ∑' j, d j * cexp (2 * π * I * y j * u / L)) (u : ℝ) :
    ∑' i, c i * cexp (2 * π * I * z i * u / L) = 0 := by
  -- every fibre sum vanishes
  have hfib : ∀ m : ℤ, (∑' i, if z i = m then c i else 0) = 0 := by
    intro m
    by_cases hm : ∃ i, z i = m
    · obtain ⟨i₀, hi₀⟩ := hm
      have e1 := fourier_fiber_eq hL hc z m
      have e2 := fourier_fiber_eq hL hd y m
      simp_rw [h] at e1
      rw [← e1, e2]
      refine (tsum_congr fun j ↦ ?_).trans tsum_zero
      have hj : y j ≠ m := fun hj ↦ hzy i₀ j (hi₀.trans hj.symm)
      simp [hj]
    · simp only [not_exists] at hm
      exact (tsum_congr fun i ↦ by simp [hm i]).trans tsum_zero
  set g : ι → ℂ := fun i ↦ c i * cexp (2 * π * I * z i * u / L)
  have hg : Summable g := by
    refine Summable.of_norm (hc.congr fun i ↦ ?_)
    simp only [g, norm_mul]
    rw [show (2 * π * I * z i * u / L : ℂ) = ((2 * π * z i * u / L : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hs := hg.hasSum.tsum_fiberwise z
  have hzero : ∀ m : ℤ, ∑' b : z ⁻¹' {m}, g b = 0 := by
    intro m
    have e : ∀ b : z ⁻¹' {m}, g b = cexp (2 * π * I * m * u / L) * c b := fun b ↦ by
      have hb : z b = m := b.2
      simp only [g, hb]; ring
    simp_rw [e]
    rw [tsum_mul_left, tsum_subtype (z ⁻¹' {m}) c]
    have : (z ⁻¹' {m}).indicator c = fun i ↦ if z i = m then c i else 0 := by
      ext i; simp [Set.indicator]
    rw [this, hfib m, mul_zero]
  simp_rw [hzero] at hs
  exact hs.tsum_eq.symm.trans (by simp)

end QSeries.Analytic
