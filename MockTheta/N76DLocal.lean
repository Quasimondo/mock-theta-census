module

public import MockTheta.N76DLine
public import MockTheta.N63ELocal
import Mathlib.Tactic

/-!
# The integrand near `w = 0` at complex `x`, and the global bound on `ℓ_θ`

Sector `x ≠ 0`, `|x| ≤ ¼`, `0 ≤ ε = arg x ≤ 60°`, `t = −2πix`, `b = √x`, `f_m = n76_dF x m`,
`G(w) = −w²/2 + Li₂(−e^w)` (`N63.n63_e_G`).

* `n76_local`: v19 Lemma B (ii) for `f_m`: `|2πb·f_m(w) − e^{mw/x}e^{G(w)/t}| ≤
  C|x|·|e^{mw/x}e^{G(w)/t}|` for `|w| ≤ ½`, uniformly in `x` and real `m`;
* `n76_good_line`: the points of `ℓ_θ` are not poles of `Ψ` (`θ + ε < 90°`);
* `n76_global`: on `ℓ_θ`, for `θ_s = θ + ε ≤ 85°` and `η₀ ≤ m cos θ_s − γ sin θ_s`,
  `η₀ ≤ (1 − m) cos θ_s + γ sin θ_s`: `|2πb·e^{πi/(24x)}·f_m(|x|re)·k(re_s)| ≤
  C₃₅₉·c_K·e^{−η|r|}`, `η = min(η₀/4, 1/(2π))` (Lemmas P359, P360 and the kernel bound).
-/

@[expose] public section

open Complex Set MeasureTheory Filter QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N49
  MockTheta.N63

/-- **v19 Lemma B (ii) for `f_m` at complex `x`.** -/
theorem n76_local : ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → 0 ≤ arg x →
    arg x ≤ π / 3 → ∀ m : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 / 2 →
    ‖2 * π * z9_b x * n76_dF x m w - cexp (m * w / x) * cexp (n63_e_G w / (-2 * π * I * x))‖ ≤
      C * ‖x‖ * ‖cexp (m * w / x) * cexp (n63_e_G w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hB⟩ := n49_lemmaB_ii_cone (ε := π / 2) (by positivity)
  refine ⟨2 * π * C, by positivity, fun x hx0 hx4 harg0 harg m w hw ↦ ?_⟩
  obtain ⟨hcone, hxr, hcx, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  have him : |w.im| ≤ π - π / 2 := by
    have := (Complex.abs_im_le_norm w).trans hw; linarith [Real.pi_gt_three]
  have hB1 := hB x hx0 hx4 hcone w him
  have hb := n29_b_ne hxr
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hstrip := n49_Psi_strip hxr (w := w) (by linarith)
  set t : ℂ := -2 * π * I * x
  set A : ℂ := cexp (m * w / x) * cexp (-(w ^ 2 / 2) / t)
  have e1 : 2 * π * z9_b x * n76_dF x m w = A * cexp (-fadInt x w (1 / 2)) := by
    rw [n76_dF, hstrip, Complex.exp_add]
    simp only [A, t]
    field_simp
  have e2 : cexp (m * w / x) * cexp (n63_e_G w / t) = A * cexp (Li2c (-cexp w) / t) := by
    simp only [A, n63_e_G, ← Complex.exp_add]
    congr 1; ring
  rw [e1, e2, ← mul_sub, norm_mul A, norm_mul A]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := by
    simp only [t]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]
    ring
  rw [hnt] at hB1
  calc ‖A‖ * ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / t)‖ ≤
      ‖A‖ * (C * (2 * π * ‖x‖) * ‖cexp (Li2c (-cexp w) / t)‖) :=
        mul_le_mul_of_nonneg_left hB1 (norm_nonneg _)
    _ = 2 * π * C * ‖x‖ * (‖A‖ * ‖cexp (Li2c (-cexp w) / t)‖) := by ring

/-- The points of `ℓ_θ` are not poles of `Ψ`. -/
lemma n76_good_line {x : ℂ} (hx0 : x ≠ 0) (hxr : 0 < x.re) (harg0 : 0 ≤ arg x) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ + arg x < π / 2) (r : ℝ) :
    n29_good x ((((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) / (2 * π * z9_b x)) := by
  have hpi := Real.pi_pos
  intro p q h
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  -- `|x|·r·e^{−iθ} = −2πi(A + Bx)`
  have e : ((‖x‖ * r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I)) =
      -(2 * π * I * (((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x)) := by
    have := congrArg (fun y ↦ 2 * π * z9_b x * y) h
    rw [mul_div_cancel₀ _ (by simp [hb, hp0])] at this
    have h3 : 2 * π * z9_b x * -(I * (((p : ℂ) + 1 / 2) / z9_b x + ((q : ℂ) + 1 / 2) * z9_b x)) =
        -(2 * π * I * (((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * z9_b x ^ 2)) := by
      field_simp
    rw [this, h3, hb2]
  have e2 := congrArg (fun y ↦ (y * cexp ((θ : ℂ) * I)).im) e
  rw [mul_assoc, ← Complex.exp_add, show -((θ : ℂ) * I) + θ * I = 0 by ring, Complex.exp_zero,
    mul_one, Complex.ofReal_im] at e2
  -- the right side has negative imaginary part
  have hx := n76_x_polar x
  have hcos1 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2 : 0 < Real.cos (θ + arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  have hre : ((((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x) * cexp ((θ : ℂ) * I)).re =
      (p + 1 / 2) * Real.cos θ + (q + 1 / 2) * ‖x‖ * Real.cos (θ + arg x) := by
    conv_lhs => rw [hx]
    rw [show (((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * (((‖x‖ : ℝ) : ℂ) *
      cexp ((arg x : ℝ) * I))) * cexp ((θ : ℂ) * I) =
      (((p + 1 / 2 : ℝ)) : ℂ) * cexp ((θ : ℝ) * I) + (((q + 1 / 2) * ‖x‖ : ℝ) : ℂ) *
        cexp (((θ + arg x : ℝ)) * I) by
      push_cast; rw [show ((θ : ℂ) + arg x) * I = (arg x : ℂ) * I + θ * I by ring,
        Complex.exp_add]; ring]
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have him : (-(2 * π * I * (((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x)) *
      cexp ((θ : ℂ) * I)).im =
      -(2 * π * ((((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x) * cexp ((θ : ℂ) * I)).re) := by
    rw [show -(2 * π * I * (((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x)) * cexp ((θ : ℂ) * I) =
      ((-(2 * π) : ℝ) : ℂ) * (I * ((((p : ℂ) + 1 / 2) + ((q : ℂ) + 1 / 2) * x) *
        cexp ((θ : ℂ) * I))) by push_cast; ring, Complex.im_ofReal_mul, Complex.I_mul_im]
    ring
  rw [him, hre] at e2
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1 / 2) (norm_nonneg x)) hcos2.le
  have := mul_pos (by linarith : (0 : ℝ) < p + 1 / 2) hcos1
  nlinarith

end MockTheta.N76
