module

public import Mathlib
import Mathlib.Tactic

/-!
# The kernel `1/(1 + e^s)` on lines through `0`, and the integrand of v262 Lemma P356

* `n45_exp_cos_ge`: `e^{−y}·cos y ≥ −0.0697` for `y ≥ 0` (the minimum is
  `−e^{−3π/4}/√2 = −0.0670…` at `y = 3π/4`; `e^{−y}cos y` decreases on `[0, 3π/4]` and increases
  on `[3π/4, 7π/4]`);
* `n45_kernel_le`: for `c ≥ 1`, `y ≥ 0`: `|1 + e^{−cy}e^{iy}| ≥ 1/1.075`;
* v256 Lemma P346 (2) (`n45_lemmaP346_two`): `|σ(s)| ≤ 1.075·e^{min(Re s, 0)}` on
  `ℓ = e^{−iπ/4}ℝ`, `σ(s) = e^s/(1 + e^s)`;
* v263 Lemma P357 (3) (`n45_lemmaP357_three`): `|1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)}` on
  `ℓ_θ = e^{−iθ}ℝ`, `0 < θ ≤ π/4`;
* v262 Lemma P356, the two identities (`n45_sin_gamma`, `n45_kernel_value`) with
  `γ = log 2/(2π)`: `2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa` and
  `i·e^{−πia}/(2√2·sin(π(a − iγ))) = 1/(1 − 2z)`, `z = e^{2πia}`; and the bounds of the integrand
  `e^{(a − iγ)s}σ(s)` on the two halves of `ℓ` (`n45_P356_bounds`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N45

lemma n45_hasDerivAt_expcos (y : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-y) * Real.cos y)
      (-(Real.exp (-y) * (Real.cos y + Real.sin y))) y := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
    (hasDerivAt_neg y).exp
  convert h1.mul (Real.hasDerivAt_cos y) using 1; ring

lemma n45_cos_add_sin (y : ℝ) : Real.cos y + Real.sin y = √2 * Real.sin (y + π / 4) := by
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Real.sin y) / 2 - Real.cos y / 2) * this

lemma n45_exp_three_pi_four : (10.15 : ℝ) ≤ Real.exp (3 * π / 4) := by
  have he := Real.exp_one_gt_d9
  have hq := Real.quadratic_le_exp_of_nonneg (x := 0.35) (by norm_num)
  have h2 : Real.exp 2.35 = Real.exp 1 * Real.exp 1 * Real.exp 0.35 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hπ : (2.35 : ℝ) ≤ 3 * π / 4 := by linarith [Real.pi_gt_d2]
  have h3 := Real.exp_le_exp.2 hπ
  have : (2.7182818283 : ℝ) * 2.7182818283 * (1 + 0.35 + 0.35 ^ 2 / 2) ≤
      Real.exp 1 * Real.exp 1 * Real.exp 0.35 := by gcongr
  norm_num at this; linarith

/-- `e^{−y}·cos y ≥ −0.0697` for `y ≥ 0`. -/
theorem n45_exp_cos_ge {y : ℝ} (hy : 0 ≤ y) : -0.0697 ≤ Real.exp (-y) * Real.cos y := by
  set f : ℝ → ℝ := fun y ↦ Real.exp (-y) * Real.cos y with hf
  have hd : ∀ y, deriv f y = -(Real.exp (-y) * (Real.cos y + Real.sin y)) :=
    fun y ↦ (n45_hasDerivAt_expcos y).deriv
  have hdiff : Differentiable ℝ f := fun y ↦ (n45_hasDerivAt_expcos y).differentiableAt
  have hmin : -0.0697 ≤ f (3 * π / 4) := by
    have hc : Real.cos (3 * π / 4) = -(√2 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    simp only [hf, hc]
    have he := n45_exp_three_pi_four
    have hs : √2 ≤ 1.4143 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpos := Real.exp_pos (3 * π / 4)
    rw [Real.exp_neg]
    have h1 : (Real.exp (3 * π / 4))⁻¹ ≤ 1 / 10.15 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; norm_num; linarith
    have h2 : (Real.exp (3 * π / 4))⁻¹ * √2 ≤ 1 / 10.15 * 1.4143 :=
      mul_le_mul h1 hs (Real.sqrt_nonneg 2) (by norm_num)
    have : (Real.exp (3 * π / 4))⁻¹ * -(√2 / 2) = -((Real.exp (3 * π / 4))⁻¹ * √2) / 2 := by
      ring
    rw [this]; norm_num at h2 ⊢; linarith
  have hanti : AntitoneOn f (Icc 0 (3 * π / 4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    rw [hd, n45_cos_add_sin]
    have : 0 ≤ Real.sin (x + π / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2])
    have h3 := mul_nonneg (Real.exp_pos (-x)).le (mul_nonneg (Real.sqrt_nonneg 2) this)
    linarith
  have hmono : MonotoneOn f (Icc (3 * π / 4) (7 * π / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro x hx
    rw [interior_Icc] at hx
    rw [hd, n45_cos_add_sin]
    have : Real.sin (x + π / 4) ≤ 0 := by
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := x + π / 4 - 2 * π)
        (by linarith [hx.2]) (by linarith [hx.1])
      rwa [show x + π / 4 - 2 * π = x + π / 4 + (-1 : ℤ) * (2 * π) by push_cast; ring,
        Real.sin_add_int_mul_two_pi] at this
    have h3 := mul_nonneg (Real.exp_pos (-x)).le
      (mul_nonneg (Real.sqrt_nonneg 2) (neg_nonneg.2 this))
    nlinarith
  have hπ := Real.pi_gt_three
  by_cases h1 : y ≤ 3 * π / 4
  · exact hmin.trans (hanti ⟨hy, h1⟩ ⟨by positivity, le_rfl⟩ h1)
  by_cases h2 : y ≤ 7 * π / 4
  · exact hmin.trans (hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, h2⟩ (by linarith))
  · -- `e^{−y} ≤ e^{−5} < 0.0697`
    rw [not_le] at h1 h2
    have h5 : Real.exp (-y) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
    have h5' : Real.exp (-5) ≤ 0.0697 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 5) (by norm_num)
      norm_num at this ⊢; linarith
    have hc := Real.neg_one_le_cos y
    have := Real.exp_pos (-y)
    nlinarith

/-- For `c ≥ 1` and `y ≥ 0`: `Re(1 + e^{−cy}e^{iy}) ≥ 0.9303`, hence
`1 ≤ 1.075·|1 + e^{−cy}e^{iy}|`. -/
theorem n45_kernel_le {c y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) :
    1 ≤ 1.075 * ‖1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I)‖ := by
  have hre : (1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I)).re =
      1 + Real.exp (-(c * y)) * Real.cos y := by
    rw [add_re, one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hb : -0.0697 ≤ Real.exp (-(c * y)) * Real.cos y := by
    rcases le_or_gt 0 (Real.cos y) with h | h
    · have := Real.exp_pos (-(c * y)); nlinarith
    · have h1 : Real.exp (-(c * y)) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by nlinarith)
      have := n45_exp_cos_ge hy
      nlinarith
  have := Complex.re_le_norm (1 + (Real.exp (-(c * y)) : ℂ) * cexp (y * I))
  rw [hre] at this; linarith

/-- `σ(s) = e^s/(1 + e^s)`. -/
def n45_sigma (s : ℂ) : ℂ := cexp s / (1 + cexp s)

lemma n45_exp_line (r : ℝ) (θ : ℝ) :
    cexp (-(r * cexp (-(θ * I)))) =
      (Real.exp (-(r * Real.cos θ)) : ℂ) * cexp ((r * Real.sin θ : ℝ) * I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma n45_re_line (r θ : ℝ) : ((r : ℂ) * cexp (-(θ * I))).re = r * Real.cos θ := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- On `ℓ_θ = e^{−iθ}ℝ`, `0 < θ ≤ π/4`: `|1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)}`. -/
theorem n45_inv_one_add_exp_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (r : ℝ) :
    ‖1 / (1 + cexp (r * cexp (-(θ * I))))‖ ≤
      1.075 * Real.exp (-max (r * Real.cos θ) 0) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcot : 1 ≤ Real.cos θ / Real.sin θ := by
    rw [le_div_iff₀ hs, one_mul]
    have h1 : 0 ≤ Real.cos (θ + π / 4) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
    have h2 : 0 < √2 / 2 := by positivity
    nlinarith
  rcases le_or_gt 0 r with hr | hr
  · -- `1/(1 + e^s) = e^{−s}/(1 + e^{−s})`
    set s : ℂ := r * cexp (-(θ * I))
    have hy : 0 ≤ r * Real.sin θ := mul_nonneg hr hs.le
    have hk := n45_kernel_le hcot hy
    have he : cexp (-s) = (Real.exp (-((Real.cos θ / Real.sin θ) * (r * Real.sin θ))) : ℂ) *
        cexp ((r * Real.sin θ : ℝ) * I) := by
      rw [n45_exp_line]; congr 3; field_simp
    have hne : 1 + cexp (-s) ≠ 0 := by
      intro h; rw [he] at h; rw [h, norm_zero] at hk; norm_num at hk
    have hne' : 1 + cexp s ≠ 0 := by
      have : 1 + cexp s = cexp s * (1 + cexp (-s)) := by
        rw [mul_add, ← Complex.exp_add]; simp [add_comm]
      rw [this]; exact mul_ne_zero (Complex.exp_ne_zero _) hne
    have heq : 1 / (1 + cexp s) = cexp (-s) / (1 + cexp (-s)) := by
      rw [div_eq_div_iff hne' hne, Complex.exp_neg]
      field_simp; ring
    rw [heq, norm_div, max_eq_left (mul_nonneg hr hcos.le), Complex.norm_exp, Complex.neg_re,
      n45_re_line, div_le_iff₀ (norm_pos_iff.2 hne)]
    have : Real.exp (-(r * Real.cos θ)) * 1 ≤
        Real.exp (-(r * Real.cos θ)) * (1.075 * ‖1 + cexp (-s)‖) := by
      gcongr; rw [he]; exact hk
    linarith
  · set s : ℂ := r * cexp (-(θ * I))
    have hy : 0 ≤ -r * Real.sin θ := mul_nonneg (by linarith) hs.le
    have hk := n45_kernel_le hcot hy
    have he : cexp s = (Real.exp (-((Real.cos θ / Real.sin θ) * (-r * Real.sin θ))) : ℂ) *
        cexp ((-r * Real.sin θ : ℝ) * I) := by
      rw [show s = -(((-r : ℝ) : ℂ) * cexp (-(θ * I))) by simp [s], n45_exp_line]
      congr 3; field_simp
    rw [max_eq_right (by nlinarith), neg_zero, Real.exp_zero, mul_one, norm_div, norm_one,
      div_le_iff₀, he]
    · linarith
    · rw [norm_pos_iff]; intro h; rw [he] at h; rw [h, norm_zero] at hk
      norm_num at hk

/-- **v263 Lemma P357 (3).** For `0 < θ ≤ 45°` and `s ∈ ℓ_θ = e^{−iθ}ℝ`:
`|1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)}`.

[formalises: v263 Lemma P357 (3)]

Scope: `s = r·e^{−iθ}`, `r ∈ ℝ`. -/
theorem n45_lemmaP357_three {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (r : ℝ) :
    ‖1 / (1 + cexp (r * cexp (-(θ * I))))‖ ≤
      1.075 * Real.exp (-max ((r : ℂ) * cexp (-(θ * I))).re 0) := by
  rw [n45_re_line]; exact n45_inv_one_add_exp_le hθ0 hθ r

/-- **v256 Lemma P346 (2).** For `s ∈ ℓ = e^{−iπ/4}ℝ`: `|σ(s)| ≤ 1.075·e^{min(Re s, 0)}`.

[formalises: v256 Lemma P346 (2)]

Scope: `s = r·e^{−iπ/4}`, `r ∈ ℝ`; `σ = n45_sigma`. -/
theorem n45_lemmaP346_two (r : ℝ) :
    ‖n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
      1.075 * Real.exp (min ((r : ℂ) * cexp (-(π / 4 * I))).re 0) := by
  have hθ0 : (0 : ℝ) < π / 4 := by positivity
  have h := n45_inv_one_add_exp_le hθ0 le_rfl r
  push_cast at h
  set s : ℂ := r * cexp (-(π / 4 * I))
  have hre : s.re = r * Real.cos (π / 4) := by
    have := n45_re_line r (π / 4); push_cast at this; exact this
  have hσ : n45_sigma s = cexp s * (1 / (1 + cexp s)) := by rw [n45_sigma]; ring
  rw [hσ, norm_mul, Complex.norm_exp, hre]
  rcases le_or_gt 0 (r * Real.cos (π / 4)) with h0 | h0
  · rw [min_eq_right h0, Real.exp_zero, mul_one]
    rw [max_eq_left h0] at h
    calc Real.exp (r * Real.cos (π / 4)) * ‖1 / (1 + cexp s)‖ ≤
        Real.exp (r * Real.cos (π / 4)) * (1.075 * Real.exp (-(r * Real.cos (π / 4)))) := by
          gcongr
      _ = 1.075 := by rw [mul_left_comm, ← Real.exp_add]; simp
  · rw [min_eq_left h0.le]
    rw [max_eq_right h0.le, neg_zero, Real.exp_zero, mul_one] at h
    calc Real.exp (r * Real.cos (π / 4)) * ‖1 / (1 + cexp s)‖ ≤
        Real.exp (r * Real.cos (π / 4)) * 1.075 := by gcongr
      _ = _ := by ring

/-! ### v262 Lemma P356 -/

/-- `γ = log 2/(2π)`. -/
def n45_gamma : ℝ := Real.log 2 / (2 * π)

lemma n45_exp_pi_gamma : Real.exp (π * n45_gamma) = √2 := by
  rw [n45_gamma, show π * (Real.log 2 / (2 * π)) = Real.log 2 / 2 by field_simp,
    Real.sqrt_eq_rpow, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_mul]
  simp; ring_nf

lemma n45_cosh_sinh_pi_gamma : Real.cosh (π * n45_gamma) = 3 / (2 * √2) ∧
    Real.sinh (π * n45_gamma) = 1 / (2 * √2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √2 := by positivity
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, n45_exp_pi_gamma]
  constructor <;> field_simp <;> linarith

/-- `2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa` (v262 Lemma P356), for every complex `a`. -/
theorem n45_sin_gamma (a : ℂ) :
    2 * (√2 : ℝ) * Complex.sin (π * (a - n45_gamma * I)) =
      3 * Complex.sin (π * a) - I * Complex.cos (π * a) := by
  obtain ⟨hc, hs⟩ := n45_cosh_sinh_pi_gamma
  have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : (√2 : ℝ) ≠ 0 := by positivity
  rw [show (π : ℂ) * (a - n45_gamma * I) = π * a - ((π * n45_gamma : ℝ) : ℂ) * I by
    push_cast; ring, Complex.sin_sub, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, hc, hs]
  push_cast
  field_simp

/-- `i·e^{−πia}/(3·sin πa − i·cos πa) = 1/(1 − 2z)`, `z = e^{2πia}`, for real `a`. -/
theorem n45_kernel_value (a : ℝ) :
    I * cexp (-(π * a * I)) / (3 * Complex.sin (π * a) - I * Complex.cos (π * a)) =
      1 / (1 - 2 * cexp (2 * π * a * I)) := by
  set u := cexp (π * a * I) with hu
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hz : cexp (2 * π * a * I) = u ^ 2 := by
    rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hn : ‖u‖ = 1 := by
    rw [hu, show (π : ℂ) * a * I = ((π * a : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hd : 1 - 2 * u ^ 2 ≠ 0 := by
    intro h
    have h' : 2 * u ^ 2 = 1 := by linear_combination -h
    have : ‖(2 : ℂ) * u ^ 2‖ = 1 := by rw [h', norm_one]
    rw [norm_mul, norm_pow, hn] at this; norm_num at this
  have es : Complex.sin (π * a) = (u⁻¹ - u) * I / 2 := by
    rw [Complex.sin, hu, ← Complex.exp_neg]; ring_nf
  have ec : Complex.cos (π * a) = (u + u⁻¹) / 2 := by
    rw [Complex.cos, hu, ← Complex.exp_neg]; ring_nf
  have hden : 3 * Complex.sin (π * a) - I * Complex.cos (π * a) = -I * (2 * u - u⁻¹) := by
    rw [es, ec]; ring_nf
  have h2 : 2 * u - u⁻¹ ≠ 0 := by
    intro h; apply hd; field_simp at h; linear_combination -h
  rw [hden, hz, Complex.exp_neg, ← hu]
  field_simp
  ring_nf
  rw [show (1 : ℂ) - u ^ 2 * 2 = -(-1 + u ^ 2 * 2) by ring, inv_neg]

lemma n45_gamma_lt_half : n45_gamma < 1 / 2 := by
  rw [n45_gamma, div_lt_iff₀ (by positivity)]
  have := Real.log_two_lt_d9; linarith [Real.pi_gt_three]

lemma n45_re_mul_line (a r : ℝ) :
    (((a : ℂ) - n45_gamma * I) * (r * cexp (-(π / 4 * I)))).re =
      r * (a - n45_gamma) * (√2 / 2) := by
  rw [show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp [Complex.mul_re, Complex.mul_im]; ring

/-- **v262 Lemma P356**, without the value of the integral. With `γ = log 2/(2π)`, `ℓ = e^{−iπ/4}ℝ`
and `σ(s) = e^s/(1 + e^s)`: (i) `2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa` and
`i·e^{−πia}/(2√2·sin(π(a − iγ))) = 1/(1 − 2z)`, `z = e^{2πia}`; (ii) for `a ≤ a₁ < γ`,
`η = (γ − a₁)/√2`: `|e^{(a − iγ)s}σ(s)| ≤ 1.075·e^{−η|s|}` on the right half of `ℓ`, and
for `0 ≤ a`: `≤ 1.075·e^{−|s|/(2√2)}` on the left half.

[formalises: v262 Lemma P356 (the two identities and the bounds of the integrand)]

Scope: `s = r·e^{−iπ/4}` with `r ≥ 0` (right half) or `r ≤ 0` (left half), `|s| = |r|`. Not
formalised: the value `A_a = −π/sin(π(a − iγ))` of the integral (the rotation of `ℝ` to `ℓ` and
the analytic continuation in `μ`); its absolute convergence follows from (ii). -/
theorem n45_lemmaP356 (a : ℝ) :
    2 * (√2 : ℝ) * Complex.sin (π * (a - n45_gamma * I)) =
      3 * Complex.sin (π * a) - I * Complex.cos (π * a) ∧
    I * cexp (-(π * a * I)) / (2 * (√2 : ℝ) * Complex.sin (π * (a - n45_gamma * I))) =
      1 / (1 - 2 * cexp (2 * π * a * I)) ∧
    (∀ a₁ : ℝ, a ≤ a₁ → a₁ < n45_gamma → ∀ r : ℝ, 0 ≤ r →
      ‖cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
        1.075 * Real.exp (-((n45_gamma - a₁) / √2 * |r|))) ∧
    (0 ≤ a → ∀ r : ℝ, r ≤ 0 →
      ‖cexp ((a - n45_gamma * I) * (r * cexp (-(π / 4 * I)))) *
        n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤ 1.075 * Real.exp (-(|r| / (2 * √2)))) := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hre : ∀ r : ℝ, ((r : ℂ) * cexp (-(π / 4 * I))).re = r * (√2 / 2) := by
    intro r; have := n45_re_line r (π / 4); push_cast at this
    rw [this, Real.cos_pi_div_four]
  refine ⟨n45_sin_gamma a, by rw [n45_sin_gamma]; exact n45_kernel_value a, ?_, ?_⟩
  · intro a₁ ha ha₁ r hr
    have hσ := n45_lemmaP346_two r
    rw [hre, min_eq_right (by positivity), Real.exp_zero, mul_one] at hσ
    rw [norm_mul, Complex.norm_exp, n45_re_mul_line, abs_of_nonneg hr]
    calc Real.exp (r * (a - n45_gamma) * (√2 / 2)) * ‖n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
        Real.exp (-((n45_gamma - a₁) / √2 * r)) * 1.075 := by
          gcongr
          rw [show -((n45_gamma - a₁) / √2 * r) = r * (a₁ - n45_gamma) * (√2 / 2) by
            have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp; linear_combination (-r * (a₁ - n45_gamma)) * h2]
          have : r * (a - n45_gamma) ≤ r * (a₁ - n45_gamma) := by nlinarith
          nlinarith
      _ = _ := by ring
  · intro ha r hr
    have hσ := n45_lemmaP346_two r
    rw [hre, min_eq_left (by nlinarith)] at hσ
    rw [norm_mul, Complex.norm_exp, n45_re_mul_line, abs_of_nonpos hr]
    have hg := n45_gamma_lt_half
    calc Real.exp (r * (a - n45_gamma) * (√2 / 2)) * ‖n45_sigma (r * cexp (-(π / 4 * I)))‖ ≤
        Real.exp (r * (a - n45_gamma) * (√2 / 2)) * (1.075 * Real.exp (r * (√2 / 2))) := by
          gcongr
      _ = 1.075 * Real.exp (r * (√2 / 2) * (1 + a - n45_gamma)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ 1.075 * Real.exp (-(-r / (2 * √2))) := by
          gcongr
          rw [show -(-r / (2 * √2)) = r * (√2 / 2) * (1 / 2) by
            have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp; linear_combination (-r) * h2]
          have : r * (√2 / 2) ≤ 0 := by nlinarith
          nlinarith

end MockTheta.N45
