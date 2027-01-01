module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic

/-!
# `ψ(−e^{−w})` near `w = 0`

`ψ(p) = Σ_{n≥0} p^{n(n+1)/2}`. At `p = −e^{−w}` (so `p → −1` as `w → 0`) we write
`2ψ(p) = θ(τ/2, τ)` with `τ = 1/2 + iw/(2π)` (Mathlib's `jacobiTheta₂`), apply the theta
functional equation, the period `τ ↦ τ + 2`, and the functional equation once more. Since
`2τ − 1 = iw/π`, the final modular variable is `τ'' = iπ/(2w) − 1/2`, whose imaginary part is
`(π/2) Re w/|w|²`; the last exponential factor has modulus `e^{−π² Re w/(8|w|²)}`.

* `two_mul_tsum_psi_neg_exp_eq_jacobiTheta₂`: `2 Σ_n (−e^{−w})^{n(n+1)/2} = θ(τ/2, τ)`
  for `Re w > 0`;
* `exists_norm_psi_neg_exp_le`: for `Re w > 0`, `|w| ≤ 1`, `2|w|² ≤ π Re w`,
  `|ψ(−e^{−w})| ≤ K (Re w)^{−1/2} e^{−π² Re w/(8|w|²)}`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex
open scoped Real

/-- The theta summand at `z = τ/2` is `e^{πiτ(n² + n)}`. -/
lemma jacobiTheta₂_term_half_self (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term n (τ / 2) τ = cexp (π * I * τ * ((n : ℂ) ^ 2 + n)) := by
  rw [jacobiTheta₂_term]; congr 1; ring

/-- For `τ = 1/2 + iw/(2π)` and `m = 2k`, `e^{πiτm} = (−e^{−w})^k`. -/
lemma cexp_pi_I_tau_two_mul (w : ℂ) (k : ℕ) :
    cexp (π * I * (1 / 2 + I * w / (2 * π)) * (2 * (k : ℂ))) = (-cexp (-w)) ^ k := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : π * I * (1 / 2 + I * w / (2 * π)) * (2 * (k : ℂ)) = k * (π * I + -w) := by
    field_simp; ring_nf; rw [I_sq]; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- `n² + n = 2 · (n(n+1)/2)` for `n : ℕ`, cast to `ℂ`. -/
lemma natCast_sq_add_eq_two_mul (n : ℕ) :
    ((n : ℂ) ^ 2 + n) = 2 * ((n * (n + 1) / 2 : ℕ) : ℂ) := by
  have h : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have h2 : ((n * (n + 1) / 2 : ℕ) : ℂ) * 2 = ((n * (n + 1) : ℕ) : ℂ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) (Nat.div_mul_cancel h)
  push_cast at h2
  linear_combination -h2

/-- `2 Σ_{n≥0} (−e^{−w})^{n(n+1)/2} = θ(τ/2, τ)` for `τ = 1/2 + iw/(2π)`, `Re w > 0`. -/
theorem two_mul_tsum_psi_neg_exp_eq_jacobiTheta₂ {w : ℂ} (hw : 0 < w.re) :
    2 * ∑' n : ℕ, (-cexp (-w)) ^ (n * (n + 1) / 2) =
      jacobiTheta₂ ((1 / 2 + I * w / (2 * π)) / 2) (1 / 2 + I * w / (2 * π)) := by
  set τ : ℂ := 1 / 2 + I * w / (2 * π) with hτ
  have hτim : 0 < τ.im := by
    have : τ = 1 / 2 + (I * w) / ((2 * π : ℝ) : ℂ) := by rw [hτ]; push_cast; ring
    rw [this, add_im, div_ofReal_im, mul_im, I_re, I_im]
    norm_num
    positivity
  have hS := (summable_jacobiTheta₂_term_iff (τ / 2) τ).2 hτim
  have hpos : ∀ n : ℕ, jacobiTheta₂_term (n : ℤ) (τ / 2) τ = (-cexp (-w)) ^ (n * (n + 1) / 2) := by
    intro n
    rw [jacobiTheta₂_term_half_self, Int.cast_natCast, natCast_sq_add_eq_two_mul, hτ,
      cexp_pi_I_tau_two_mul]
  have hneg : ∀ n : ℕ,
      jacobiTheta₂_term (-((n : ℤ) + 1)) (τ / 2) τ = (-cexp (-w)) ^ (n * (n + 1) / 2) := by
    intro n
    rw [← hpos, jacobiTheta₂_term_half_self, jacobiTheta₂_term_half_self]
    congr 2
    push_cast; ring
  have h1 : Summable fun n : ℕ ↦ jacobiTheta₂_term (n : ℤ) (τ / 2) τ :=
    hS.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ jacobiTheta₂_term (-((n : ℤ) + 1)) (τ / 2) τ :=
    hS.comp_injective fun a b h ↦ by simpa using h
  rw [jacobiTheta₂, tsum_of_nat_of_neg_add_one h1 h2]
  simp_rw [hpos, hneg]
  ring

/-- `‖1 / z^{1/2}‖ = 1 / √‖z‖`. -/
lemma norm_one_div_cpow_half (z : ℂ) : ‖1 / z ^ (1 / 2 : ℂ)‖ = 1 / √‖z‖ := by
  rw [norm_div, norm_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_real, Real.sqrt_eq_rpow]

/-- For `Im τ ≥ 1`, `‖θ(−τ/2, τ)‖ ≤ Σ_{n∈ℤ} e^{−π(n² + n)}` (written as `Σ‖θ-term n (i/2) i‖`). -/
lemma norm_jacobiTheta₂_neg_half_self_le {τ : ℂ} (h : 1 ≤ τ.im) :
    ‖jacobiTheta₂ (-(τ / 2)) τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖ := by
  rw [jacobiTheta₂_neg_left]
  refine tsum_of_norm_bounded
    ((summable_jacobiTheta₂_term_iff (I / 2) I).2 (by simp)).norm.hasSum fun n ↦ ?_
  rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term, Real.exp_le_exp]
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n := by
    have : (0 : ℤ) ≤ n ^ 2 + n := by rcases le_or_gt 0 n with h0 | h0 <;> nlinarith
    exact_mod_cast this
  have hI : (I / 2).im = 1 / 2 := by simp
  have hτ2 : (τ / 2).im = τ.im / 2 := by simp
  rw [hI, hτ2, I_im]
  nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.2 h) hn]

/-- Real and imaginary parts of `τ = 1/2 + iw/(2π)`. -/
lemma re_im_half_add_I_mul_div (w : ℂ) :
    (1 / 2 + I * w / (2 * π)).re = 1 / 2 - w.im / (2 * π) ∧
      (1 / 2 + I * w / (2 * π)).im = w.re / (2 * π) := by
  have : (1 / 2 + I * w / (2 * π) : ℂ) = 1 / 2 + (I * w) / ((2 * π : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, add_re, add_im, div_ofReal_re, div_ofReal_im, mul_re, mul_im, I_re, I_im]
  exact ⟨by norm_num; ring, by norm_num⟩

/-- `ψ(−e^{−w}) = Σ_{n≥0} (−e^{−w})^{n(n+1)/2}` is `O((Re w)^{−1/2} e^{−π² Re w/(8|w|²)})` for
`Re w > 0`, `|w| ≤ 1`, `2|w|² ≤ π Re w`. -/
theorem exists_norm_psi_neg_exp_le : ∃ K : ℝ, ∀ w : ℂ, 0 < w.re → ‖w‖ ≤ 1 →
    2 * ‖w‖ ^ 2 ≤ π * w.re →
    ‖∑' n : ℕ, (-cexp (-w)) ^ (n * (n + 1) / 2)‖ ≤
      K * w.re ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 * w.re / (8 * ‖w‖ ^ 2))) := by
  set K₀ : ℝ := ∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖
  have hK₀ : 0 ≤ K₀ := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨2 * Real.exp 1 * √π * K₀, fun w ha hr hc ↦ ?_⟩
  set a := w.re with ha_def
  set r := ‖w‖ with hr_def
  have hw0 : w ≠ 0 := by rintro rfl; simp [ha_def] at ha
  have har : a ≤ r := re_le_norm w
  have hr0 : 0 < r := ha.trans_le har
  have hwim : |w.im| ≤ 1 := (abs_im_le_norm w).trans hr
  set τ : ℂ := 1 / 2 + I * w / (2 * π) with hτ
  obtain ⟨hτre, hτim⟩ := re_im_half_add_I_mul_div w
  rw [← hτ] at hτre hτim
  have hτre4 : 1 / 4 ≤ τ.re := by
    rw [hτre]
    have : w.im / (2 * π) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.two_le_pi, (abs_le.1 hwim).2]
    linarith
  have hτlo : 1 / 4 ≤ ‖τ‖ := hτre4.trans (re_le_norm τ)
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hτlo; norm_num at hτlo
  have hτhi : ‖τ‖ ≤ 1 := by
    have h1 : ‖I * w / (2 * π)‖ = r / (2 * π) := by
      rw [norm_div, norm_mul, norm_I, one_mul, norm_mul, Complex.norm_two, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have h2 : r / (2 * π) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
    calc ‖τ‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖I * w / (2 * π)‖ := norm_add_le _ _
      _ ≤ 1 := by rw [h1]; norm_num; linarith
  set σ : ℂ := -1 / τ + 2 with hσ_def
  have hσ : σ = I * w / (π * τ) := by
    rw [hσ_def]; field_simp; rw [hτ]; field_simp; ring
  have hσ0 : σ ≠ 0 := by rw [hσ]; exact div_ne_zero (mul_ne_zero I_ne_zero hw0) (by simp [hτ0])
  set τ₂ : ℂ := I * π / (2 * w) - 1 / 2 with hτ₂
  have h1 : -1 / σ = τ₂ := by
    rw [hσ, hτ₂, hτ]; field_simp; ring_nf; rw [I_sq]; ring
  have h2 : (1 / 2) / σ = -(τ₂ / 2) := by
    rw [← h1]; field_simp
  -- the two functional equations
  have hFE : jacobiTheta₂ (τ / 2) τ =
      1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * (τ / 2) ^ 2 / τ) *
        (1 / (-I * σ) ^ (1 / 2 : ℂ) * cexp (-π * I * (1 / 2) ^ 2 / σ) *
          jacobiTheta₂ (-(τ₂ / 2)) τ₂) := by
    rw [jacobiTheta₂_functional_equation (τ / 2) τ, show τ / 2 / τ = 1 / 2 by field_simp,
      ← jacobiTheta₂_add_right, ← hσ_def, jacobiTheta₂_functional_equation (1 / 2) σ, h1, h2]
  -- norm bounds of the factors
  have hA : ‖1 / (-I * τ) ^ (1 / 2 : ℂ)‖ ≤ 2 := by
    rw [norm_one_div_cpow_half, norm_mul, norm_neg, norm_I, one_mul]
    have hs : (1 / 2 : ℝ) ≤ √‖τ‖ := by
      rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    rw [div_le_iff₀ (by linarith)]; linarith
  have hB : ‖cexp (-π * I * (τ / 2) ^ 2 / τ)‖ ≤ Real.exp 1 := by
    have he : -π * I * (τ / 2) ^ 2 / τ = w / 8 + ((-π / 8 : ℝ) : ℂ) * I := by
      field_simp; rw [hτ]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [he, Complex.norm_exp, Real.exp_le_exp, add_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have : (w / 8).re = a / 8 := by simp [ha_def]
    rw [this]; linarith
  have hσn : ‖σ‖ = r / (π * ‖τ‖) := by
    rw [hσ, norm_div, norm_mul, norm_I, one_mul, norm_mul, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hC : ‖1 / (-I * σ) ^ (1 / 2 : ℂ)‖ ≤ √π / √a := by
    rw [norm_one_div_cpow_half, norm_mul, norm_neg, norm_I, one_mul]
    have hσpos : 0 < ‖σ‖ := norm_pos_iff.2 hσ0
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hσpos) (Real.sqrt_pos.2 ha), one_mul,
      ← Real.sqrt_mul Real.pi_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have hτpos : 0 < ‖τ‖ := by linarith
    rw [hσn, show π * (r / (π * ‖τ‖)) = r / ‖τ‖ by field_simp, le_div_iff₀ hτpos]
    nlinarith
  have hinv : (w⁻¹).re = a / r ^ 2 := by rw [inv_re, normSq_eq_norm_sq]
  have hτ₂eq : τ₂ = I * (((π / 2 : ℝ) : ℂ) * w⁻¹) - 1 / 2 := by
    rw [hτ₂]; push_cast; field_simp
  have hτ₂im : 1 ≤ τ₂.im := by
    rw [hτ₂eq, sub_im, I_mul_im, re_ofReal_mul, hinv]
    have : (1 / 2 : ℂ).im = 0 := by simp
    rw [this, sub_zero, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
  set E := Real.exp (-(π ^ 2 * a / (8 * r ^ 2)))
  have hD : ‖cexp (-π * I * (1 / 2) ^ 2 / σ)‖ = E := by
    have he : -π * I * (1 / 2) ^ 2 / σ = ((-(π ^ 2 / 8) : ℝ) : ℂ) * w⁻¹ +
        ((-π / 8 : ℝ) : ℂ) * I := by
      rw [show -π * I * (1 / 2) ^ 2 / σ = π * I / 4 * (-1 / σ) by ring, h1, hτ₂]
      push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [he, Complex.norm_exp, add_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, add_zero,
      hinv]
    congr 1; ring
  have hΘ := norm_jacobiTheta₂_neg_half_self_le hτ₂im
  have hθ : ‖jacobiTheta₂ (τ / 2) τ‖ ≤ 2 * Real.exp 1 * √π * K₀ * a ^ (-(1 / 2 : ℝ)) * E := by
    have hpow : a ^ (-(1 / 2 : ℝ)) = 1 / √a := by
      rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hFE, norm_mul, norm_mul, norm_mul, norm_mul, hD, hpow]
    calc _ ≤ 2 * Real.exp 1 * (√π / √a * E * K₀) := by gcongr
      _ = _ := by ring
  have h2ψ := two_mul_tsum_psi_neg_exp_eq_jacobiTheta₂ ha
  rw [← hτ] at h2ψ
  rw [← h2ψ, norm_mul, Complex.norm_two] at hθ
  have hn := norm_nonneg (∑' n : ℕ, (-cexp (-w)) ^ (n * (n + 1) / 2))
  linarith

end QSeries.Analytic
