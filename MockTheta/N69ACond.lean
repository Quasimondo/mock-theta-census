module

public import MockTheta.N62SDefs
public import MockTheta.N62SShift
import Mathlib.Tactic

/-!
# v17 Proposition 2: the text's condition `(N − ½)|t|cos γ < π cos α`

Notation of `MockTheta.N62SDefs`: `x = b²`, `t = −2πix`, `β = arg x/2`, `α = β − δ`,
`γ = β + δ`. Between the lines `L_0` and `L_N` of the shift the condition excludes the zeros
`−i((m + ½)/b + (n + ½)b)` of `Φ_b` and the zeros of the factors `1 + e^{ωⱼ}` of `D_N`.

* `n69_a_cond`: the condition;
* `n69_a_cond_of`: it holds whenever `N|t| ≤ 1` and `π cos α ≥ 26/25` (so for `|α| ≤ 70°`);
* `n69_a_strip_tail`: the arithmetic core of "no zero of `Φ_b` on the strip";
* `n69_a_fac_ne_gen`: the factors `1 + e^{w + t(j + ½)}`, `j < N`, `w ∈ e^{iα}ℝ`, do not vanish.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N69

open scoped Real
open MockTheta.N62

/-- The condition of v17 Proposition 2: `(N − ½)·|t|·cos γ < π·cos α`, `γ = arg x/2 + δ`,
`α = arg x/2 − δ`. -/
def n69_a_cond (x : ℂ) (δ : ℝ) (N : ℕ) : Prop :=
  ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) < π * Real.cos (arg x / 2 - δ)

/-- `N|t| ≤ 1` implies the condition when `π cos α ≥ 26/25` and `0 ≤ cos γ ≤ 1`. -/
lemma n69_a_cond_of {x : ℂ} {δ : ℝ} {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1)
    (hca : 26 / 25 ≤ π * Real.cos (arg x / 2 - δ)) (hcg : 0 ≤ Real.cos (arg x / 2 + δ)) :
    n69_a_cond x δ N := by
  have hcg1 := Real.cos_le_one (arg x / 2 + δ)
  have ht := norm_nonneg (n62_s_t x)
  unfold n69_a_cond
  have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ ≤ 1 := by nlinarith
  rcases le_or_gt (((N : ℝ) - 1 / 2) * ‖n62_s_t x‖) 0 with h | h
  · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hcg
    linarith
  · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤ 1 := by nlinarith
    linarith

/-- The core of "no zero of `Φ_b` on the strip": `(l − n − ½)|x|cos γ = (m + ½)cos α` is
impossible for `l ≤ N` under the condition. -/
lemma n69_a_strip_tail {x : ℂ} {δ l : ℝ} {N m n : ℕ} (hcg : 0 < Real.cos (arg x / 2 + δ))
    (hca : 0 < Real.cos (arg x / 2 - δ)) (hN : n69_a_cond x δ N) (hlN : l ≤ N)
    (key : (l - n - 1 / 2) * ‖x‖ * Real.cos (arg x / 2 + δ) =
      (m + 1 / 2) * Real.cos (arg x / 2 - δ)) : False := by
  have hpi := Real.pi_pos
  unfold n69_a_cond at hN
  rw [n62_s_norm_t] at hN
  have hm : (1 / 2 : ℝ) ≤ m + 1 / 2 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 ≤ ‖x‖ * Real.cos (arg x / 2 + δ) := mul_nonneg (norm_nonneg _) hcg.le
  have h3 : (l - n - 1 / 2) * ‖x‖ * Real.cos (arg x / 2 + δ) ≤
      ((N : ℝ) - 1 / 2) * ‖x‖ * Real.cos (arg x / 2 + δ) := by
    have : l - n - 1 / 2 ≤ (N : ℝ) - 1 / 2 := by linarith
    have := mul_le_mul_of_nonneg_right this hx0
    linarith
  have h4 : 1 / 2 * Real.cos (arg x / 2 - δ) ≤ (m + 1 / 2) * Real.cos (arg x / 2 - δ) :=
    mul_le_mul_of_nonneg_right hm hca.le
  have h5 : π * (2 * (((N : ℝ) - 1 / 2) * ‖x‖ * Real.cos (arg x / 2 + δ))) <
      π * Real.cos (arg x / 2 - δ) := by linarith
  have h6 := lt_of_mul_lt_mul_left h5 hpi.le
  linarith

/-- `Im(t·e^{−iα}) = −|t|·cos γ`. -/
lemma n69_a_im_t (x : ℂ) (δ : ℝ) :
    (n62_s_t x * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I))).im =
      -(2 * π * ‖x‖ * Real.cos (arg x / 2 + δ)) := by
  have e : n62_s_t x * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
      ((-(2 * π * ‖x‖) : ℝ) : ℂ) * I * cexp (((arg x / 2 + δ : ℝ) : ℂ) * I) := by
    have hx := Complex.norm_mul_exp_arg_mul_I x
    have : cexp (arg x * I) * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
        cexp (((arg x / 2 + δ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc n62_s_t x * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
        -2 * π * I * (‖x‖ * cexp (arg x * I)) * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) := by
          rw [hx, n62_s_t]
      _ = _ := by rw [← this]; push_cast; ring
  rw [e]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- **The factors of `D_N` do not vanish**: if `w·e^{−iα}` is real and the condition holds,
then `1 + e^{w + t(j + ½)} ≠ 0` for `j < N`. -/
lemma n69_a_fac_ne_gen {x w : ℂ} {δ c : ℝ} {N j : ℕ} (hcg : 0 ≤ Real.cos (arg x / 2 + δ))
    (hca : 0 < Real.cos (arg x / 2 - δ)) (hN : n69_a_cond x δ N)
    (hw : w * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) = (c : ℂ)) (hj : j < N) :
    1 + cexp (w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) ≠ 0 := by
  intro h0
  set τ := n62_s_t x * ((j : ℂ) + 1 - 1 / 2)
  have hpi := Real.pi_pos
  have h1 : cexp (w + τ - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right h0, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  have hω : w + τ = π * I * (2 * k + 1) := by linear_combination hk
  set E := cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I))
  have h2 : ((w + τ) * E).im = (π * I * (2 * k + 1) * E).im := by rw [hω]
  have hτ : (τ * E).im = ((j : ℝ) + 1 / 2) * -(2 * π * ‖x‖ * Real.cos (arg x / 2 + δ)) := by
    rw [show τ * E = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) * (n62_s_t x * E) by
      simp only [τ]; push_cast; ring, Complex.im_ofReal_mul, n69_a_im_t]
  have e3 : (π * I * (2 * k + 1) * E).im = π * (2 * k + 1) * Real.cos (arg x / 2 - δ) := by
    simp only [E]
    rw [show (π : ℂ) * I * (2 * k + 1) = ((π * (2 * k + 1) : ℝ) : ℂ) * I by push_cast; ring,
      show -(((arg x / 2 - δ : ℝ) : ℂ) * I) = ((-(arg x / 2 - δ) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg]
    ring
  rw [add_mul, add_im, hw, ofReal_im, zero_add, hτ, e3] at h2
  unfold n69_a_cond at hN
  rw [n62_s_norm_t] at hN
  have hjN : (j : ℝ) + 1 / 2 ≤ (N : ℝ) - 1 / 2 := by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith
  have hX : 0 ≤ 2 * π * ‖x‖ * Real.cos (arg x / 2 + δ) := by positivity
  have hb : ((j : ℝ) + 1 / 2) * (2 * π * ‖x‖ * Real.cos (arg x / 2 + δ)) <
      π * Real.cos (arg x / 2 - δ) := by
    have := mul_le_mul_of_nonneg_right hjN hX
    nlinarith
  have hl : 0 ≤ ((j : ℝ) + 1 / 2) * (2 * π * ‖x‖ * Real.cos (arg x / 2 + δ)) := by positivity
  have hpc : 0 < π * Real.cos (arg x / 2 - δ) := mul_pos hpi hca
  rcases le_or_gt 0 k with hk0 | hk0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have : π * Real.cos (arg x / 2 - δ) ≤ π * (2 * k + 1) * Real.cos (arg x / 2 - δ) := by
      nlinarith
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have : π * (2 * k + 1) * Real.cos (arg x / 2 - δ) ≤ -(π * Real.cos (arg x / 2 - δ)) := by
      nlinarith
    nlinarith

end MockTheta.N69
