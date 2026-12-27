module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Geometry of the one-bend right contour off the contour (for v280 Lemma P386 (3)(b))

`R₁: w = ρe^{iθ₁}` (`0 ≤ ρ ≤ r_c`), `R₂: w = r_c e^{iθ₁} + ue^{iψ}` (`u ≥ 0`), `θ₁ = ε − γ₀`.
The region swept when the straight ray `ue^{iψ}` is translated to `R₂` is
`W = {c r_c e^{iθ₁} + ue^{iψ} : c ∈ [0, 1], u ≥ 0}`; it contains every segment `[0, w]`,
`w ∈ R₁ ∪ R₂`.

* `n77_q12_BRg`: the conditions on `(θ₁, ψ, r_c, u_c, X₀)` (`Im w ≥ −(π − ½)` up to `u_c`,
  `Re w ≥ X₀` from `u_c` on);
* `n77_q12_good_W`: every point of `W` has `Im ≤ 0` and (`Im ≥ −(π − ½)` or `Re ≥ X₀`);
* `n77_q12_dist_good`: such points are at distance `≥ X₀` from `iπ(2ℤ + 1)`;
* `n77_q12_cone`: `Re v ≥ |v| cos θ_m` on the cone spanned by `e^{ia}`, `e^{ib}`, `|a|,|b| ≤ θ_m`;
* `n77_q12_arg_lt`: `arg w < φ` from `Im(we^{−iφ}) < 0`, `Re w > 0`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `e^{iθ}`. -/
abbrev n77_q12_E (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

@[simp] lemma n77_q12_E_re (θ : ℝ) : (n77_q12_E θ).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

@[simp] lemma n77_q12_E_im (θ : ℝ) : (n77_q12_E θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

lemma n77_q12_E_norm (θ : ℝ) : ‖n77_q12_E θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma n77_q12_E_mul (a b : ℝ) : n77_q12_E a * n77_q12_E b = n77_q12_E (a + b) := by
  unfold n77_q12_E; rw [← Complex.exp_add]; push_cast; ring_nf

lemma n77_q12_lin_re (p q a b : ℝ) :
    ((p : ℂ) * n77_q12_E a + q * n77_q12_E b).re = p * Real.cos a + q * Real.cos b := by
  simp [Complex.add_re]

lemma n77_q12_lin_im (p q a b : ℝ) :
    ((p : ℂ) * n77_q12_E a + q * n77_q12_E b).im = p * Real.sin a + q * Real.sin b := by
  simp [Complex.add_im]

/-- The conditions on a one-bend right contour. -/
def n77_q12_BRg (θ1 ψ rc uc X0 : ℝ) : Prop :=
  Real.sin θ1 ≤ 0 ∧ Real.sin ψ < 0 ∧ 0 < Real.cos ψ ∧ 0 < rc ∧ 0 ≤ uc ∧ 0 < X0 ∧ X0 ≤ 1 / 2 ∧
    -(π - 1 / 2) ≤ rc * Real.sin θ1 + uc * Real.sin ψ ∧
    X0 ≤ rc * Real.cos θ1 + uc * Real.cos ψ ∧
    X0 * (-Real.sin ψ) ≤ (π - 1 / 2) * Real.cos ψ

/-- Points with `Im ≤ 0` and (`Im ≥ −(π − ½)` or `Re ≥ X₀`). -/
def n77_q12_Good (X0 : ℝ) (z : ℂ) : Prop :=
  z.im ≤ 0 ∧ (-(π - 1 / 2) ≤ z.im ∨ X0 ≤ z.re)

/-- **Every point of `W` is good.** -/
theorem n77_q12_good_W {θ1 ψ rc uc X0 : ℝ} (h : n77_q12_BRg θ1 ψ rc uc X0) {c u : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) :
    n77_q12_Good X0 ((c * rc : ℝ) * n77_q12_E θ1 + u * n77_q12_E ψ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hpi := Real.pi_gt_three
  rw [n77_q12_Good, n77_q12_lin_re, n77_q12_lin_im]
  have hcr : 0 ≤ c * rc := by positivity
  refine ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos hcr h1], ?_⟩
  by_cases hY : -(π - 1 / 2) ≤ c * rc * Real.sin θ1 + u * Real.sin ψ
  · exact Or.inl hY
  right
  push Not at hY
  set k := X0 / (π - 1 / 2) with hk
  have hpk : 0 < π - 1 / 2 := by linarith
  have hk0 : 0 ≤ k := by positivity
  have hkX : k * (π - 1 / 2) = X0 := by rw [hk, div_mul_cancel₀ _ hpk.ne']
  have hC : 0 ≤ Real.cos ψ + k * Real.sin ψ := by
    have : k * (-Real.sin ψ) ≤ Real.cos ψ := by
      rw [hk, div_mul_eq_mul_div, div_le_iff₀ hpk]; linarith
    linarith
  -- `u ≥ c·u_c`
  have hu' : c * uc ≤ u := by
    by_contra hlt; push Not at hlt
    have : -(c * rc * Real.sin θ1 + u * Real.sin ψ) ≤ c * (π - 1 / 2) := by
      have e1 : -(u * Real.sin ψ) ≤ -(c * uc * Real.sin ψ) := by nlinarith
      nlinarith
    nlinarith
  have hA : rc * Real.cos θ1 + k * (rc * Real.sin θ1) ≥
      -(uc * (Real.cos ψ + k * Real.sin ψ)) := by
    have : k * (rc * Real.sin θ1 + uc * Real.sin ψ) ≥ -X0 := by nlinarith
    nlinarith
  have key : c * rc * Real.cos θ1 + u * Real.cos ψ -
      k * (-(c * rc * Real.sin θ1 + u * Real.sin ψ)) ≥ (u - c * uc) *
        (Real.cos ψ + k * Real.sin ψ) := by nlinarith
  have hkY : k * (π - 1 / 2) ≤ k * (-(c * rc * Real.sin θ1 + u * Real.sin ψ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk0
  nlinarith [mul_nonneg (sub_nonneg.2 hu') hC]

/-- **Good points are at distance `≥ X₀` from `iπ(2ℤ + 1)`.** -/
theorem n77_q12_dist_good {X0 : ℝ} (hX : X0 ≤ 1 / 2) {z : ℂ} (hz : n77_q12_Good X0 z) (m : ℤ) :
    X0 ≤ ‖z - I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_gt_three
  obtain ⟨h0, h1 | h1⟩ := hz
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have e : (z - I * π * (2 * m + 1)).im = z.im - π * (2 * m + 1) := by simp
    rw [e]
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have e : (z - I * π * (2 * m + 1)).re = z.re := by simp
    rw [e]; exact h1.trans (le_abs_self _)

/-- **The cone bound**: `Re v ≥ |v| cos θ_m` for `v = pe^{ia} + qe^{ib}`, `p, q ≥ 0`,
`|a|, |b| ≤ θ_m ≤ π/2`. -/
theorem n77_q12_cone {p q a b θm : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : |a| ≤ θm) (hb : |b| ≤ θm)
    (hθ : θm ≤ π / 2) :
    ‖(p : ℂ) * n77_q12_E a + q * n77_q12_E b‖ * Real.cos θm ≤
      ((p : ℂ) * n77_q12_E a + q * n77_q12_E b).re := by
  set v := (p : ℂ) * n77_q12_E a + q * n77_q12_E b
  have hre : v.re = p * Real.cos a + q * Real.cos b := n77_q12_lin_re p q a b
  have him : v.im = p * Real.sin a + q * Real.sin b := n77_q12_lin_im p q a b
  have hpi := Real.pi_pos
  have aa := abs_le.1 ha; have bb := abs_le.1 hb
  have s1 : 0 ≤ Real.sin (θm - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 0 ≤ Real.sin (θm + a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s3 : 0 ≤ Real.sin (θm - b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s4 : 0 ≤ Real.sin (θm + b) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at s1 s3; rw [Real.sin_add] at s2 s4
  have hc0 : 0 ≤ Real.cos θm := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
  have hs0 : 0 ≤ Real.sin θm := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hca : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcb : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hv0 : 0 ≤ v.re := by rw [hre]; positivity
  -- `|Im v| cos θ_m ≤ Re v sin θ_m`
  have k1 : v.im * Real.cos θm ≤ v.re * Real.sin θm := by
    rw [hre, him]; nlinarith [mul_nonneg hp s1, mul_nonneg hq s3]
  have k2 : -(v.im * Real.cos θm) ≤ v.re * Real.sin θm := by
    rw [hre, him]; nlinarith [mul_nonneg hp s2, mul_nonneg hq s4]
  have hsq : (‖v‖ * Real.cos θm) ^ 2 ≤ v.re ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsc := Real.sin_sq_add_cos_sq θm
    have : (v.im * Real.cos θm) ^ 2 ≤ (v.re * Real.sin θm) ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hv0 two_ne_zero).1 hsq

/-- **`arg w < φ`** from `Re w > 0`, `Im(we^{−iφ}) < 0`, `|φ| ≤ π/2`. -/
theorem n77_q12_arg_lt {w : ℂ} (hre : 0 < w.re) {φ : ℝ} (hφ : |φ| ≤ π / 2)
    (him : (w * n77_q12_E (-φ)).im < 0) : arg w < φ := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hre; simp at hre
  have hpi := Real.pi_pos
  have ha := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have hpol := Complex.norm_mul_exp_arg_mul_I w
  have e : (w * n77_q12_E (-φ)).im = ‖w‖ * Real.sin (arg w - φ) := by
    conv_lhs => rw [← hpol, mul_assoc]
    change ((‖w‖ : ℂ) * (n77_q12_E (arg w) * n77_q12_E (-φ))).im = _
    rw [n77_q12_E_mul, Complex.im_ofReal_mul, n77_q12_E_im]; ring_nf
  rw [e] at him
  have hn := norm_pos_iff.2 hw0
  by_contra hc; push Not at hc
  have aa := abs_lt.1 ha; have pp := abs_le.1 hφ
  have : 0 ≤ Real.sin (arg w - φ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  nlinarith

end MockTheta.N77
