module

public import MockTheta.LemmaP238
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# v189: Lemma P184, `g_c` as a Gaussian integral of `1/(w; Q)_∞`

For `Re τ > 0`, `|c| = 1`, `Q = e^{−2τ}`:
`g_c(τ) = Σ_{n≥0} cⁿe^{−τn(n+1)/2}/(Q; Q)_n`
`= (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du`.

The proof is the addendum's: `e^{−τn²/2}` as the Fourier integral of a Gaussian
(`integral_cexp_quadratic`), the exchange of sum and integral by absolute convergence, and Euler's
`Σ_n wⁿ/(Q; Q)_n = 1/(w; Q)_∞`, proved here for complex `|w|, |Q| < 1` (`hasSum_euler`),
from
`F(Qw) = (1 − w)F(w)` and `F(v) → 1` as `v → 0`. The product is the one of `hasProd_q`
(Lemma P238 (a)).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.V189

/-- `(Q; Q)_n = Π_{k=1}^{n} (1 − Q^k)`. -/
def pochQ (Q : ℂ) (n : ℕ) : ℂ := ∏ k ∈ range n, (1 - Q ^ (k + 1))

lemma pochQ_succ (Q : ℂ) (n : ℕ) : pochQ Q (n + 1) = pochQ Q n * (1 - Q ^ (n + 1)) := by
  rw [pochQ, prod_range_succ, pochQ]

lemma one_sub_pow_ne {Q : ℂ} (hQ : ‖Q‖ < 1) (k : ℕ) : 1 - Q ^ (k + 1) ≠ 0 := fun h ↦ by
  have := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_pow] at this
  have : ‖Q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  linarith

lemma pochQ_ne {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) : pochQ Q n ≠ 0 :=
  prod_ne_zero_iff.2 fun k _ ↦ one_sub_pow_ne hQ k

/-- `1/|(Q; Q)_n| ≤ exp(|Q|/(1 − |Q|)²)`. -/
lemma norm_inv_pochQ_le {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖(pochQ Q n)⁻¹‖ ≤ Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2) := by
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : 0 < 1 - r := by linarith
  have step : ∀ n : ℕ, ‖(pochQ Q n)⁻¹‖ ≤
      Real.exp (∑ k ∈ range n, r ^ (k + 1) / (1 - r)) := by
    intro n
    induction n with
    | zero => simp [pochQ]
    | succ n ih =>
      rw [pochQ_succ, mul_inv, norm_mul, sum_range_succ, Real.exp_add]
      refine mul_le_mul ih ?_ (norm_nonneg _) (Real.exp_pos _).le
      have hp : r ^ (n + 1) < 1 := pow_lt_one₀ hr0 hQ (by omega)
      have hp0 : 0 ≤ r ^ (n + 1) := by positivity
      have h1 : 1 - r ^ (n + 1) ≤ ‖1 - Q ^ (n + 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (Q ^ (n + 1))
        rw [norm_one, norm_pow] at this; linarith
      rw [norm_inv]
      calc ‖1 - Q ^ (n + 1)‖⁻¹ ≤ (1 - r ^ (n + 1))⁻¹ := inv_anti₀ (by linarith) h1
        _ = 1 + r ^ (n + 1) / (1 - r ^ (n + 1)) := by field_simp; ring
        _ ≤ Real.exp (r ^ (n + 1) / (1 - r ^ (n + 1))) := by
            linarith [Real.add_one_le_exp (r ^ (n + 1) / (1 - r ^ (n + 1)))]
        _ ≤ Real.exp (r ^ (n + 1) / (1 - r)) := by
            refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left hp0 hr1 ?_)
            have : r ^ (n + 1) ≤ r := pow_le_of_le_one hr0 hQ.le (by omega)
            linarith
  refine (step n).trans (Real.exp_le_exp.2 ?_)
  have hg : ∑ k ∈ range n, r ^ (k + 1) ≤ r / (1 - r) := by
    have h := sum_le_hasSum (range n) (fun _ _ ↦ by positivity)
      ((hasSum_geometric_of_lt_one hr0 hQ).mul_left r)
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using h
  rw [← sum_div, div_le_div_iff₀ hr1 (by positivity)]
  calc (∑ k ∈ range n, r ^ (k + 1)) * (1 - r) ^ 2 ≤ r / (1 - r) * (1 - r) ^ 2 := by gcongr
    _ = r * (1 - r) := by field_simp

lemma summable_euler {Q w : ℂ} (hQ : ‖Q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun n : ℕ ↦ w ^ n / pochQ Q n := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_right
    (Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2))) fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_inv_pochQ_le hQ n) (by positivity)

/-- `F(w) = Σ_n wⁿ/(Q; Q)_n`. -/
def eulerF (Q w : ℂ) : ℂ := ∑' n : ℕ, w ^ n / pochQ Q n

lemma eulerF_rec {Q w : ℂ} (hQ : ‖Q‖ < 1) (hw : ‖w‖ < 1) :
    eulerF Q (Q * w) = (1 - w) * eulerF Q w := by
  have hQw : ‖Q * w‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg Q, norm_nonneg w]
  have h1 := (summable_euler hQ hw).hasSum
  have h2 := (summable_euler hQ hQw).hasSum
  have d := ((hasSum_nat_add_iff' 1).2 h1).sub ((hasSum_nat_add_iff' 1).2 h2)
  have e : ∀ n : ℕ, w ^ (n + 1) / pochQ Q (n + 1) - (Q * w) ^ (n + 1) / pochQ Q (n + 1) =
      w * (w ^ n / pochQ Q n) := fun n ↦ by
    rw [pochQ_succ]
    have := pochQ_ne hQ n
    have := one_sub_pow_ne hQ n
    field_simp
    ring
  simp only [e, range_one, sum_singleton, pow_zero] at d
  have d' := h1.mul_left w
  have := d.unique d'
  simp only [eulerF] at this ⊢
  linear_combination -this

lemma norm_eulerF_sub_one_le {Q v : ℂ} (hQ : ‖Q‖ < 1) (hv : ‖v‖ < 1) :
    ‖eulerF Q v - 1‖ ≤ Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2) * (‖v‖ / (1 - ‖v‖)) := by
  have h1 := (summable_euler hQ hv).hasSum
  have h := (hasSum_nat_add_iff' 1).2 h1
  simp only [range_one, sum_singleton, pow_zero, pochQ, prod_range_zero, div_one] at h
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hb : HasSum (fun n : ℕ ↦ B * ‖v‖ * ‖v‖ ^ n) (B * (‖v‖ / (1 - ‖v‖))) := by
    have := (hasSum_geometric_of_lt_one (norm_nonneg v) hv).mul_left (B * ‖v‖)
    convert this using 1; field_simp
  refine h.norm_le_of_bounded hb fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow, pow_succ]
  have := norm_inv_pochQ_le hQ (n + 1)
  calc ‖v‖ ^ n * ‖v‖ * ‖(∏ k ∈ range (n + 1), (1 - Q ^ (k + 1)))⁻¹‖
      ≤ ‖v‖ ^ n * ‖v‖ * B := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **Euler**: `Σ_n wⁿ/(Q; Q)_n = 1/(w; Q)_∞` for `|w| < 1`, `|Q| < 1`. -/
theorem hasSum_euler {Q w P : ℂ} (hQ : ‖Q‖ < 1) (hw : ‖w‖ < 1)
    (hP : HasProd (fun k : ℕ ↦ 1 - w * Q ^ k) P) :
    HasSum (fun n : ℕ ↦ w ^ n / pochQ Q n) P⁻¹ := by
  have hwQ : ∀ N : ℕ, ‖w * Q ^ N‖ < 1 := fun N ↦ by
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖Q‖ ^ N ≤ ‖w‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hw
  have iter : ∀ N : ℕ, eulerF Q w * ∏ k ∈ range N, (1 - w * Q ^ k) = eulerF Q (w * Q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ, ← mul_assoc, ih, show w * Q ^ (N + 1) = Q * (w * Q ^ N) by ring,
        eulerF_rec hQ (hwQ N)]
      ring
  -- `F(wQ^N) → 1`
  have hlim1 : Tendsto (fun N : ℕ ↦ eulerF Q (w * Q ^ N)) atTop (𝓝 1) := by
    have hv : Tendsto (fun N : ℕ ↦ w * Q ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).const_mul w
    have hb : Tendsto (fun N : ℕ ↦ Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2) *
        (‖w * Q ^ N‖ / (1 - ‖w * Q ^ N‖))) atTop (𝓝 0) := by
      have hn := hv.norm
      rw [norm_zero] at hn
      have := (hn.div (tendsto_const_nhds.sub hn) (by norm_num : (1 : ℝ) - 0 ≠ 0)).const_mul
        (Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2))
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ norm_eulerF_sub_one_le hQ (hwQ N)) hb
  have hlim2 := (hP.tendsto_prod_nat).const_mul (eulerF Q w)
  have heq : eulerF Q w * P = 1 :=
    tendsto_nhds_unique (hlim2.congr fun N ↦ iter N) hlim1
  rw [← eq_inv_of_mul_eq_one_left heq]
  exact (summable_euler hQ hw).hasSum

/-- `g_c(τ) = Σ_{n≥0} cⁿ·e^{−τn(n+1)/2}/(Q; Q)_n`, `Q = e^{−2τ}`. -/
def gc (c τ : ℂ) : ℂ :=
  ∑' n : ℕ, c ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) / pochQ (cexp (-2 * τ)) n

lemma norm_cexp_re (w : ℂ) (x : ℝ) : ‖cexp (-w * x)‖ = Real.exp (-w.re * x) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- The Gaussian: `(2πτ)^{−1/2}·∫ e^{−u²/(2τ)}·e^{inu} du = e^{−τn²/2}`. -/
lemma gauss_fourier {τ : ℂ} (hτ : 0 < τ.re) (n : ℕ) :
    (2 * π * τ) ^ (-(1 / 2 : ℂ)) *
      ∫ u : ℝ, cexp (-(1 / (2 * τ)) * u ^ 2 + (I * n) * u + 0) =
      cexp (-τ * (n : ℂ) ^ 2 / 2) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  rw [integral_cexp_quadratic hb]
  have h2 : (π : ℂ) / -(-(1 / (2 * τ))) = 2 * π * τ := by field_simp
  have hx : (2 * π * τ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  rw [h2, ← mul_assoc, ← cpow_add _ _ hx]
  norm_num
  congr 1
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma norm_z_lt {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) : ‖c * cexp (-τ / 2)‖ < 1 := by
  rw [norm_mul, hc, one_mul, Complex.norm_exp]
  calc Real.exp (-τ / 2).re < Real.exp 0 := Real.exp_lt_exp.2 (by simp; linarith)
    _ = 1 := Real.exp_zero

lemma norm_Q_lt {τ : ℂ} (hτ : 0 < τ.re) : ‖cexp (-2 * τ)‖ < 1 := by
  rw [Complex.norm_exp]
  calc Real.exp (-2 * τ).re < Real.exp 0 := Real.exp_lt_exp.2 (by simp; linarith)
    _ = 1 := Real.exp_zero

/-- The formula of Lemma P184: `g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du`. -/
theorem gc_eq_integral {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    gc c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹ := by
  set Q := cexp (-2 * τ)
  set z := c * cexp (-τ / 2)
  have hQ : ‖Q‖ < 1 := norm_Q_lt hτ
  have hz : ‖z‖ < 1 := norm_z_lt hc hτ
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hw : ∀ u : ℝ, c * cexp (-τ / 2 + I * u) = z * cexp (I * u) := fun u ↦ by
    rw [Complex.exp_add]; ring
  have hwn : ∀ u : ℝ, ‖z * cexp (I * u)‖ = ‖z‖ := fun u ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- the inner sum by Euler
  have hin : ∀ u : ℝ, (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * Q ^ k))⁻¹ =
      ∑' n : ℕ, (z * cexp (I * u)) ^ n / pochQ Q n := fun u ↦ by
    have hz' : ‖z * cexp (I * u)‖ < 1 := by rw [hwn]; exact hz
    have hp := MockTheta.V210.hasProd_q hz' hQ
    simp_rw [hw u]
    rw [hp.tprod_eq]
    exact (hasSum_euler hQ hz' hp).tsum_eq.symm
  simp_rw [hin]
  -- the terms
  set a : ℕ → ℂ := fun n ↦ z ^ n / pochQ Q n
  set F : ℕ → ℝ → ℂ := fun n u ↦ a n * cexp (-(1 / (2 * τ)) * u ^ 2 + (I * n) * u + 0)
  have hF : ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      ∑' n : ℕ, (z * cexp (I * u)) ^ n / pochQ Q n = ∑' n, F n u := fun u ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F, a]
    rw [mul_pow, ← Complex.exp_nat_mul, add_zero, Complex.exp_add]
    field_simp
  simp_rw [hF]
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    (integrable_cexp_quadratic' hb (I * n) 0).const_mul (a n)
  set G : ℝ → ℂ := fun u ↦ cexp (-(1 / (2 * τ)) * u ^ 2 + 0 * u + 0)
  have hGi : Integrable G := integrable_cexp_quadratic' hb 0 0
  have hnF : ∀ n u, ‖F n u‖ = ‖a n‖ * ‖G u‖ := fun n u ↦ by
    simp only [F, G, norm_mul, Complex.norm_exp]
    congr 2
    simp
  have ha : ∀ n, ‖a n‖ ≤ ‖z‖ ^ n * B := fun n ↦ by
    simp only [a]; rw [div_eq_mul_inv, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_inv_pochQ_le hQ n) (by positivity)
  have hsa : Summable fun n ↦ ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha
      ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right B)
  have hsum : Summable fun n ↦ ∫ u, ‖F n u‖ := by
    simp_rw [hnF, integral_const_mul]
    exact hsa.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum, gc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [F]
  rw [integral_const_mul, mul_left_comm, gauss_fourier hτ n]
  simp only [a, z]
  rw [mul_pow, ← Complex.exp_nat_mul]
  field_simp
  rw [mul_assoc (c ^ n), ← Complex.exp_add]
  congr 3 <;> ring

/-- The remark after Lemma P184: with `ũ = u + iτ/2` the integrand is
`e^{τ/8}·e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; Q)_∞`. -/
lemma integrand_shift (c : ℂ) {τ : ℂ} (hτ : τ ≠ 0) (u : ℝ) :
    cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹ =
      cexp (τ / 8) * (cexp (I * (u + I * τ / 2) / 2) * cexp (-(u + I * τ / 2) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (u + I * τ / 2)) * cexp (-2 * τ) ^ k))⁻¹) := by
  have e1 : -τ / 2 + I * u = I * (u + I * τ / 2) := by ring_nf; rw [I_sq]; ring
  rw [e1, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **Lemma P184**: for `Re τ > 0` and `|c| = 1`,
`g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du`, and (the remark) with
`ũ = u + iτ/2` the integrand is `e^{τ/8}·e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; Q)_∞`.

Scope: `g_c` is the series `Σ_n cⁿe^{−τn(n+1)/2}/(Q; Q)_n` (`gc`), `(Q; Q)_n` the finite product
(`pochQ`), `(w; Q)_∞` the infinite product `Π_{k≥0}(1 − wQ^k)` as a `tprod` (it converges,
`hasProd_q`), and the root is the principal power `(2πτ)^{−1/2}` (`cpow`). The remark is stated
pointwise, for the parametrisation `ũ = u + iτ/2` of the line `ℝ + iτ/2`, `u` real.

[formalises: v189 Lemma P184] -/
theorem lemmaP184 {c τ : ℂ} (hc : ‖c‖ = 1) (hτ : 0 < τ.re) :
    gc c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * ∫ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
      (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹ ∧
    ∀ u : ℝ, cexp (-(u : ℂ) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (-τ / 2 + I * u) * cexp (-2 * τ) ^ k))⁻¹ =
      cexp (τ / 8) * (cexp (I * (u + I * τ / 2) / 2) * cexp (-(u + I * τ / 2) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (u + I * τ / 2)) * cexp (-2 * τ) ^ k))⁻¹) :=
  ⟨gc_eq_integral hc hτ, integrand_shift c (fun h ↦ by simp [h] at hτ)⟩

end MockTheta.V189
