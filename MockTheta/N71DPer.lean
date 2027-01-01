module

public import MockTheta.LemmaP186
public import MockTheta.LemmaP256
public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# Tools for Theorem 230 and Corollary 81 of v217 (helper D)

* `g_c(τ)` depends on `τ` only through `e^{−τ}`: `g_c(τ + 2πim) = g_c(τ)` (`n71_d_gc_add`);
* `𝒪(e^{−τ}) = g₁(τ)` (`n71_d_oeF_eq_gc`);
* the bound of the proof of Lemma P186 (c) of v189 on the whole circle:
  `|𝒪(e^{−t+iθ})| ≤ 2t^{−1/2}e^{S(t, 2θ)}` for `|θ| ≤ π` (`n71_d_gc_le_Smaj`);
* `A·t^{−k} ≤ exp((|log A| + k)·t^{−1/2}·log(1/t))` for `0 < t ≤ 1/4` (`n71_d_poly_le`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V215

lemma n71_d_cexp_shift (τ : ℂ) (m : ℤ) : cexp (-(τ + 2 * π * I * m)) = cexp (-τ) := by
  rw [show -(τ + 2 * π * I * m) = -τ + ((-m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma n71_d_cexp_shift2 (τ : ℂ) (m : ℤ) : cexp (-2 * (τ + 2 * π * I * m)) = cexp (-2 * τ) := by
  rw [show -2 * (τ + 2 * π * I * m) = -2 * τ + ((-(2 * m)) : ℤ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `g_c(τ + 2πim) = g_c(τ)`. -/
lemma n71_d_gc_add (c τ : ℂ) (m : ℤ) : gc c (τ + 2 * π * I * m) = gc c τ := by
  unfold gc
  refine tsum_congr fun n ↦ ?_
  rw [cexp_tri, cexp_tri, n71_d_cexp_shift, n71_d_cexp_shift2]

/-- `𝒪(e^{−τ}) = g₁(τ)`. -/
lemma n71_d_oeF_eq_gc {τ : ℂ} (hτ : 0 < τ.re) : oeF (cexp (-τ)) = gc 1 τ := by
  have h := oeF_split (ι := Unit) (ζ := 1) (τ := τ) (by simp) hτ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ by simp) (fun m ↦ by simp)
  simpa [Gx_one] using h

/-- The bound of the proof of Lemma P186 (c) of v189 for every `|θ| ≤ π`:
`|g₁(t − iθ)| ≤ 2t^{−1/2}·e^{S(t, 2θ)}`. -/
theorem n71_d_gc_le_Smaj {t θ : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hθπ : |θ| ≤ π) :
    ‖gc 1 ((t : ℂ) - θ * I)‖ ≤ 2 * (√t)⁻¹ * Real.exp (Smaj t (2 * θ)) := by
  set τ : ℂ := (t : ℂ) - θ * I with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = -θ := by simp [τ]
  have hτ : 0 < τ.re := by rw [hre]; exact ht
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set S := Smaj t (2 * θ)
  set T := ‖τ‖
  have hT0 : 0 < T := norm_pos_iff.2 hτ0
  have hT2 : T ^ 2 = t ^ 2 + θ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  set b := t / (2 * T ^ 2)
  have hb : 0 < b := by positivity
  have hint : ∀ u : ℝ, ‖cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * Real.exp (-b * u ^ 2) := by
    intro u
    set z := 1 * cexp (-τ / 2 + I * u)
    set Q := cexp (-2 * τ)
    have hzn : ‖z‖ = Real.exp (-(t / 2)) := by
      simp only [z, one_mul, Complex.norm_exp]; congr 1; simp [hre]; ring
    have hz : ‖z‖ < 1 := by
      rw [hzn, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have hQe : Q = cexp (-2 * t + (2 * θ : ℝ) * I) := by
      simp only [Q, τ]; congr 1; push_cast; ring
    have hQ : ‖Q‖ < 1 := by
      rw [hQe, Complex.norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simp; linarith)
    obtain ⟨hP, hS⟩ := lemmaP185_a hz hQ
    have hS' := hS t (2 * θ) hzn hQe
    rw [norm_mul, hP.tprod_eq]
    have hpos : 0 < ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ := by
      rw [norm_inv]; exact inv_pos.2 (norm_pos_iff.2 (Complex.exp_ne_zero _))
    have hE : ‖(cexp (-∑' m, lqT z Q m))⁻¹‖ ≤ Real.exp S := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.2 hS'
    have hG : ‖cexp (-(u : ℂ) ^ 2 / (2 * τ))‖ = Real.exp (-b * u ^ 2) := by
      rw [Complex.norm_exp]; congr 1
      have : -(u : ℂ) ^ 2 / (2 * τ) = ((-(u ^ 2) / 2 : ℝ) : ℂ) * τ⁻¹ := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq, hre]
      simp only [b, T]; field_simp
    rw [hG, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
  have hI : ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
      Real.exp S * √(π / b) := by
    refine (norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq hb).const_mul _)
      (Eventually.of_forall hint)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_gaussian]
  have hroot : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b) ≤ 2 * (√t)⁻¹ := by
    have h2πτ : (2 * π * τ : ℂ) ≠ 0 := by
      have : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      exact mul_ne_zero this hτ0
    rw [Complex.norm_cpow_of_ne_zero h2πτ]
    simp only [neg_re, neg_im, div_re, div_im, one_re, one_im]
    have hn : ‖(2 * π * τ : ℂ)‖ = 2 * π * T := by
      rw [norm_mul, norm_mul]; simp [abs_of_pos Real.pi_pos]; rfl
    rw [hn]
    have hsq : (2 * π * T) ^ (-(1 / 2 : ℝ)) = (√(2 * π * T))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    norm_num at hsq ⊢
    rw [hsq, ← div_eq_inv_mul, ← Real.sqrt_div' _ (by positivity)]
    have he : π / b / (2 * π * T) = T / t := by
      simp only [b]; field_simp
    rw [he, Real.sqrt_div' _ ht.le, div_eq_mul_inv]
    have hT4 : T ≤ 4 := by
      have : θ ^ 2 ≤ π ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
      nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have : √T ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT4
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [(lemmaP184 (c := 1) (by simp) hτ).1, norm_mul]
  calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * ‖∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - 1 * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹‖ ≤
        ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * (Real.exp S * √(π / b)) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = (‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ * √(π / b)) * Real.exp S := by ring
    _ ≤ 2 * (√t)⁻¹ * Real.exp S := mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le

/-- `A·t^{−k} ≤ exp((|log A| + k)·t^{−1/2}·log(1/t))` for `0 < t ≤ 1/4`, `A > 0`, `k ≥ 0`. -/
lemma n71_d_poly_le {t A k : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hA : 0 < A) (hk : 0 ≤ k) :
    A * t ^ (-k) ≤ Real.exp ((|Real.log A| + k) * (√t)⁻¹ * Real.log (1 / t)) := by
  have hs := two_le_s ht ht4
  have hL := log_inv_t_ge ht ht4
  have e : A * t ^ (-k) = Real.exp (Real.log A + k * Real.log (1 / t)) := by
    rw [Real.exp_add, Real.exp_log hA, one_div, Real.log_inv, mul_neg, ← Real.log_rpow ht,
      Real.exp_neg, Real.exp_log (Real.rpow_pos_of_pos ht _), Real.rpow_neg ht.le]
  rw [e]
  refine Real.exp_le_exp.2 ?_
  have h1 : Real.log A ≤ |Real.log A| := le_abs_self _
  have h2 : 1 ≤ (√t)⁻¹ * Real.log (1 / t) := by nlinarith
  have h3 : 0 ≤ |Real.log A| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h3,
    mul_nonneg hk (by linarith : (0 : ℝ) ≤ Real.log (1 / t)),
    mul_le_mul_of_nonneg_left (by nlinarith : Real.log (1 / t) ≤ (√t)⁻¹ * Real.log (1 / t)) hk]

end MockTheta.N71
