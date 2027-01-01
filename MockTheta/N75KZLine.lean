module

public import MockTheta.LemmaP189c
public import MockTheta.LemmaP256
import Mathlib.Tactic

/-!
# `G^ξ_c` on the line `ℝ + iL`

`n75_k_Gx_line`: for `|ξ| ≤ 1`, `‖c‖·e^{−L} < 1`, `Re τ > 0`:
`G^ξ_c(τ) = (2πτ)^{−1/2}e^{τ/8}∫_ℝ e^{iũ/2}e^{−ũ²/(2τ)}/(c·e^{iũ}; ξQ)_∞ dv`, `ũ = v + iL`
(the proof of `V189.gc_eq_integral_line'`, Lemma P184 of v189 on a shifted line, in the base
`ξQ`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N75

open V189

theorem n75_k_Gx_line {ξ c τ : ℂ} {L : ℝ} (hξ : ‖ξ‖ ≤ 1) (hc : ‖c‖ * Real.exp (-L) < 1)
    (hτ : 0 < τ.re) :
    V215.Gx ξ c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * (ξ * cexp (-2 * τ)) ^ k))⁻¹ := by
  set Q := ξ * cexp (-2 * τ)
  set z := c * Real.exp (-L)
  have hQ : ‖Q‖ < 1 := V215.norm_xiQ_lt hξ hτ
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hc
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hw : ∀ v : ℝ, c * cexp (I * (v + L * I)) = z * cexp (I * v) := fun v ↦ by
    simp only [z]
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ∀ v : ℝ, ‖z * cexp (I * v)‖ = ‖z‖ := fun v ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hin : ∀ v : ℝ, (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * Q ^ k))⁻¹ =
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n := fun v ↦ by
    have hz' : ‖z * cexp (I * v)‖ < 1 := by rw [hwn]; exact hz
    have hp := MockTheta.V210.hasProd_q hz' hQ
    simp_rw [hw v]
    rw [hp.tprod_eq]
    exact (hasSum_euler hQ hz' hp).tsum_eq.symm
  simp_rw [hin]
  set a : ℕ → ℂ := fun n ↦ c ^ n / pochQ Q n
  set F : ℕ → ℝ → ℂ := fun n v ↦ a n * cexp (-(1 / (2 * τ)) * v ^ 2 +
    (I * ((n : ℂ) + 1 / 2) - I * L / τ) * v + ((L : ℂ) ^ 2 / (2 * τ) - ((n : ℂ) + 1 / 2) * L))
  have hF : ∀ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n = ∑' n, F n v := fun v ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F, a, z]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [show ∀ x y w p : ℂ, cexp x * cexp y * (c ^ n * cexp w * cexp p / pochQ Q n) =
        c ^ n / pochQ Q n * cexp (x + y + w + p) from fun x y w p ↦ by
          simp only [Complex.exp_add]; ring]
    congr 2
    field_simp
    ring_nf
    rw [I_sq]; push_cast; ring
  simp_rw [hF]
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    (integrable_cexp_quadratic' hb _ _).const_mul (a n)
  set G : ℝ → ℂ := fun v ↦ cexp (-(1 / (2 * τ)) * v ^ 2 + (-(I * L / τ)) * v +
    (L : ℂ) ^ 2 / (2 * τ))
  have hnF : ∀ n v, ‖F n v‖ = ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) * ‖G v‖ := fun n v ↦ by
    have e : F n v = a n * cexp (I * ((n : ℂ) + 1 / 2) * v - ((n : ℂ) + 1 / 2) * L) * G v := by
      simp only [F, G, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [e, norm_mul, norm_mul, Complex.norm_exp]
    congr 3
    simp
  have ha : ∀ n, ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) ≤
      B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := fun n ↦ by
    simp only [a]; rw [div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : Real.exp (-((n + 1 / 2) * L)) = Real.exp (-L / 2) * Real.exp (-L) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [h1]
    calc ‖c‖ ^ n * ‖(pochQ Q n)⁻¹‖ * (Real.exp (-L / 2) * Real.exp (-L) ^ n)
        ≤ ‖c‖ ^ n * B * (Real.exp (-L / 2) * Real.exp (-L) ^ n) := by
          gcongr; exact norm_inv_pochQ_le hQ n
      _ = B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := by rw [mul_pow]; ring
  have hsa : Summable fun n ↦ ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) ha
      ((summable_geometric_of_lt_one (by positivity) hc).mul_left _)
  have hsum : Summable fun n ↦ ∫ v, ‖F n v‖ := by
    simp_rw [hnF, integral_const_mul]
    exact hsa.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum, V215.Gx, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [F]
  rw [integral_const_mul, mul_left_comm, gauss_line hτ n L]
  simp only [a]
  ring

end MockTheta.N75
