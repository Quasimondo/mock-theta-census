module

public import MockTheta.LemmaP238
import Mathlib.Tactic

/-!
# `∫₀^b −log(1 − η·e^{−uz}) du` in closed form (for v121 Lemma P102 (i), v122 Lemma P103)

For `Re z > 0`, `|η| = 1` and `b ≥ 0`:

  `∫₀^b −log(1 − η·e^{−uz}) du = (Li₂(η) − Li₂(η·e^{−bz}))/z`,

with `Li₂(w) = Σ_{m≥1} w^m/m²` (`MockTheta.V210.Li2`) and the principal logarithm: termwise
integration of `−log(1 − w) = Σ w^m/m`, the interchange justified by
`∫₀^b |e^{−muz}| du ≤ 1/(m·Re z)` (`n74_k_int_log`). With `η = 1` this gives the closed form of
`g₁` of v121, with `η = −1` that of `g₂`; with `z` real it gives `∫₀^b D` for
`D(u) = −log(1 − e^{−su})`. Also `Li₂(1) = π²/6`, `Li₂(−1) = −π²/12` and the integrability of
`log|1 − η·e^{−uz}|` on `[0, b]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory intervalIntegral Set
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V210

lemma n74_k_norm_succ (m : ℕ) : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
  rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast; ring

/-- `Li₂(w) = Σ_{m≥1} w^m/m²` converges for `|w| ≤ 1`. -/
lemma n74_k_Li2_hasSum {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ w ^ (m + 1) / ((m : ℂ) + 1) ^ 2) (Li2 w) := by
  refine (Summable.of_norm_bounded summable_inv_sq fun m ↦ ?_).hasSum
  rw [norm_div, norm_pow, norm_pow, n74_k_norm_succ]
  have h1 : ‖w‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma n74_k_Li2_one : Li2 1 = (π : ℂ) ^ 2 / 6 := by
  have h := n74_k_Li2_hasSum (w := 1) (by simp)
  have h2 : HasSum (fun m : ℕ ↦ ((1 / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((π ^ 2 / 6 : ℝ) : ℂ) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow two_ne_zero,
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at this
    exact Complex.hasSum_ofReal.2 this
  refine h.unique (h2.congr_fun fun m ↦ ?_) |>.trans (by push_cast; ring)
  push_cast; simp

/-- `Li₂(w) + Li₂(−w) = Li₂(w²)/2` for `|w| ≤ 1`. -/
lemma n74_k_Li2_add_neg {w : ℂ} (hw : ‖w‖ ≤ 1) : Li2 w + Li2 (-w) = Li2 (w ^ 2) / 2 := by
  have h1 := (n74_k_Li2_hasSum hw).add (n74_k_Li2_hasSum (w := -w) (by simpa using hw))
  have h2 := n74_k_Li2_hasSum (w := w ^ 2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw)
  have hE : HasSum (fun k : ℕ ↦ w ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ 2 +
      (-w) ^ (2 * k + 1) / (((2 * k : ℕ) : ℂ) + 1) ^ 2) 0 := by
    refine hasSum_zero.congr_fun fun k ↦ ?_
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  have hO : HasSum (fun k : ℕ ↦ w ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ 2 +
      (-w) ^ (2 * k + 1 + 1) / (((2 * k + 1 : ℕ) : ℂ) + 1) ^ 2) (Li2 (w ^ 2) / 2) := by
    refine (h2.div_const 2).congr_fun fun k ↦ ?_
    rw [Even.neg_pow ⟨k + 1, by ring⟩, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast
    rw [show (2 * (k : ℂ) + 1 + 1) = 2 * ((k : ℂ) + 1) by ring]
    field_simp
    ring
  have := HasSum.even_add_odd
    (f := fun m : ℕ ↦ w ^ (m + 1) / ((m : ℂ) + 1) ^ 2 + (-w) ^ (m + 1) / ((m : ℂ) + 1) ^ 2) hE hO
  rw [zero_add] at this
  exact h1.unique this

lemma n74_k_Li2_neg_one : Li2 (-1) = -((π : ℂ) ^ 2 / 12) := by
  have h := n74_k_Li2_add_neg (w := 1) (by simp)
  rw [one_pow, n74_k_Li2_one] at h
  linear_combination h

lemma n74_k_norm_exp_neg (u : ℝ) (z : ℂ) : ‖cexp (-(u * z))‖ = Real.exp (-(u * z.re)) := by
  rw [Complex.norm_exp]; simp

/-- The `m`-th term `η^{m+1}·e^{−(m+1)zu}/(m + 1)` of `−log(1 − η·e^{−uz})`. -/
def n74_k_ft (η z : ℂ) (m : ℕ) (u : ℝ) : ℂ :=
  η ^ (m + 1) * cexp (-(((m : ℂ) + 1) * z) * u) / ((m : ℂ) + 1)

lemma n74_k_ft_hasSum {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {u : ℝ} (hu : 0 < u) :
    HasSum (fun m ↦ n74_k_ft η z m u) (-log (1 - η * cexp (-(u * z)))) := by
  have hw : ‖η * cexp (-(u * z))‖ < 1 := by
    rw [norm_mul, hη, one_mul, n74_k_norm_exp_neg, Real.exp_lt_one_iff]
    have := mul_pos hu hz; linarith
  refine (hasSum_log_succ hw).congr_fun fun m ↦ ?_
  simp only [n74_k_ft]
  rw [mul_pow, ← Complex.exp_nat_mul]
  congr 3
  push_cast; ring

lemma n74_k_ft_norm (η z : ℂ) (hη : ‖η‖ = 1) (m : ℕ) (u : ℝ) :
    ‖n74_k_ft η z m u‖ = Real.exp (-(((m : ℝ) + 1) * z.re * u)) / ((m : ℝ) + 1) := by
  rw [n74_k_ft, norm_div, norm_mul, norm_pow, hη, one_pow, one_mul, n74_k_norm_succ,
    Complex.norm_exp]
  congr 2
  simp

/-- `∫₀^b e^{−ku} du = (1 − e^{−kb})/k`. -/
lemma n74_k_int_exp_neg {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    ∫ u in (0 : ℝ)..b, Real.exp (-(k * u)) = (1 - Real.exp (-(k * b))) / k := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt (fun u ↦ -Real.exp (-(k * u)) / k)
      (Real.exp (-(k * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun u ↦ -(k * u)) (-k) x := by
      have := hasDerivAt_mul_const (x := x) (-k)
      convert this using 1; ext u; ring
    have := (h1.exp.neg).div_const k
    convert this using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

lemma n74_k_ft_integral {η z : ℂ} (hz : 0 < z.re) (m : ℕ) (b : ℝ) :
    ∫ u in (0 : ℝ)..b, n74_k_ft η z m u =
      (η ^ (m + 1) / ((m : ℂ) + 1) ^ 2 - (η * cexp (-(b * z))) ^ (m + 1) / ((m : ℂ) + 1) ^ 2) /
        z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hc : -(((m : ℂ) + 1) * z) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hm hz0)
  simp only [n74_k_ft]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc, mul_pow, ← Complex.exp_nat_mul]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  field_simp
  ring_nf

lemma n74_k_ft_int_norm {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b)
    (m : ℕ) : ∫ u in Ioc (0 : ℝ) b, ‖n74_k_ft η z m u‖ ≤ 1 / (((m : ℝ) + 1) ^ 2 * z.re) := by
  have hk : ((m : ℝ) + 1) * z.re ≠ 0 := by positivity
  rw [← intervalIntegral.integral_of_le hb]
  simp_rw [n74_k_ft_norm η z hη m]
  rw [intervalIntegral.integral_div, n74_k_int_exp_neg hk]
  have h1 : 0 ≤ Real.exp (-(((m : ℝ) + 1) * z.re * b)) := (Real.exp_pos _).le
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 < ((m : ℝ) + 1) ^ 2 * z.re := by positivity
  nlinarith [mul_nonneg h1 h2.le]

lemma n74_k_ft_integrable {η z : ℂ} (b : ℝ) (m : ℕ) :
    Integrable (n74_k_ft η z m) (volume.restrict (Ioc (0 : ℝ) b)) := by
  have : Continuous (n74_k_ft η z m) := by unfold n74_k_ft; fun_prop
  exact (this.integrableOn_Icc (a := 0) (b := b)).mono_set Ioc_subset_Icc_self

/-- **The closed form**: `∫₀^b −log(1 − η·e^{−uz}) du = (Li₂(η) − Li₂(η·e^{−bz}))/z` for
`Re z > 0`, `|η| = 1`, `b ≥ 0`. -/
theorem n74_k_int_log {η z : ℂ} (hη : ‖η‖ = 1) (hz : 0 < z.re) {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in (0 : ℝ)..b, -log (1 - η * cexp (-(u * z))) =
      (Li2 η - Li2 (η * cexp (-(b * z)))) / z := by
  have hsum : Summable fun m : ℕ ↦ ∫ u in Ioc (0 : ℝ) b, ‖n74_k_ft η z m u‖ := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (n74_k_ft_int_norm hη hz hb) ?_
    have := summable_inv_sq.div_const z.re
    refine this.congr fun m ↦ ?_
    field_simp
  have h := hasSum_integral_of_summable_integral_norm (n74_k_ft_integrable b) hsum
  have hae : (fun u ↦ ∑' m, n74_k_ft η z m u) =ᵐ[volume.restrict (Ioc (0 : ℝ) b)]
      fun u ↦ -log (1 - η * cexp (-(u * z))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (n74_k_ft_hasSum hη hz hu.1).tsum_eq
  rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hb] at h
  have hw : ‖η * cexp (-(b * z))‖ ≤ 1 := by
    rw [norm_mul, hη, one_mul, n74_k_norm_exp_neg, Real.exp_le_one_iff]
    have := mul_nonneg hb hz.le; linarith
  have h2 := ((n74_k_Li2_hasSum hη.le).sub (n74_k_Li2_hasSum hw)).div_const z
  refine h.unique (h2.congr_fun fun m ↦ ?_)
  rw [← intervalIntegral.integral_of_le hb, n74_k_ft_integral hz]

end MockTheta.N74
