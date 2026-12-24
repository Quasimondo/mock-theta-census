module

public import MockTheta.N63ELocal
public import MockTheta.N45Kernel
public import QSeries.Analytic.LogisticLine
import Mathlib.Tactic

/-!
# Pointwise bounds for the endpoint integral on `ℓ_θ`, in the variable `s = Xw`

Real `X ≥ 4`, `x = 1/X`, `b = √x`, `0 < θ ≤ π/4`, `e = e^{−iθ}`, `γ = log 2/(2π)`
(`N45.n45_gamma`), `F_m = n63_e_F x m` (`f_m(w)/(1 + e^{Xw})`), and for `m₀ ≤ m ≤ m₁`

  `η = min(m₀·cos θ − γ·sin θ, (1 − m₁)·cos θ + γ·sin θ) > 0`  (`n63_e_eta`).

* `n63_e_ker_bound`: `|e^{(m − iγ)se}/(1 + e^{se})| ≤ 1.075·e^{−η|s|}` (Lemma P357 (3));
* `n63_e_F_line_bound`: `|2πb·F_m(se/X)| ≤ 1.075·e^{63π+2}·e^{−η|s|/2}` once `ηX ≥ 2`
  (`n63_e_f_bound` and Lemma P357 (1), (2): `ψ₀ ≤ −γ sin θ·|w|` on the right half,
  `m₀·Re w + ψ₀ ≤ −(m₀ cos θ − γ sin θ)|w|` on the left half);
* `n63_e_D_bound`: the difference of `2πb·e^{iπX/24}·F_m(se/X)·e` and the logistic integrand
  `e^{(m − iγ)se}/(1 + e^{se})·e` is at most `(K/X)·e^{−η|s|/4}` for all real `s`, uniformly in
  `X ≥ X₀` and `m₀ ≤ m ≤ m₁` (Taylor at `w = 0` and v19 Lemma B (ii) for `|s| ≤ s₀X`, the global
  bounds beyond).
-/

@[expose] public section

open Complex Set QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N45 MockTheta.N46 MockTheta.N49
  MockTheta.N53

/-- `η = min(m₀ cos θ − γ sin θ, (1 − m₁) cos θ + γ sin θ)`. -/
def n63_e_eta (θ m₀ m₁ : ℝ) : ℝ :=
  min (m₀ * Real.cos θ - n45_gamma * Real.sin θ) ((1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ)

lemma n63_e_re_mu (m s θ : ℝ) :
    (((m : ℂ) - n45_gamma * I) * ((s : ℂ) * cexp (-(θ * I)))).re =
      s * (m * Real.cos θ - n45_gamma * Real.sin θ) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, n63_e_u_re, n63_e_u_im]
  ring

lemma n63_e_norm_e (θ : ℝ) : ‖cexp (-(θ * I))‖ = 1 := n29_norm_e θ

/-- `|e^{(m − iγ)se}/(1 + e^{se})| ≤ 1.075·e^{−η|s|}`. -/
lemma n63_e_ker_bound {θ m₀ m₁ m : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (hm0 : m₀ ≤ m)
    (hm1 : m ≤ m₁) (s : ℝ) :
    ‖cexp (((m : ℂ) - n45_gamma * I) * ((s : ℂ) * cexp (-(θ * I)))) *
        (1 + cexp ((s : ℂ) * cexp (-(θ * I))))⁻¹‖ ≤
      1.075 * Real.exp (-(n63_e_eta θ m₀ m₁ * |s|)) := by
  have hk := n45_inv_one_add_exp_le hθ0 hθ s
  rw [one_div] at hk
  rw [norm_mul, Complex.norm_exp, n63_e_re_mu]
  have hc := n46_cos_pos hθ0 hθ
  have hη1 := min_le_left (m₀ * Real.cos θ - n45_gamma * Real.sin θ)
    ((1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ)
  have hη2 := min_le_right (m₀ * Real.cos θ - n45_gamma * Real.sin θ)
    ((1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ)
  rw [← n63_e_eta] at hη1 hη2
  calc Real.exp (s * (m * Real.cos θ - n45_gamma * Real.sin θ)) *
        ‖(1 + cexp ((s : ℂ) * cexp (-(θ * I))))⁻¹‖ ≤
      Real.exp (s * (m * Real.cos θ - n45_gamma * Real.sin θ)) *
        (1.075 * Real.exp (-max (s * Real.cos θ) 0)) := by gcongr
    _ = 1.075 * Real.exp (s * (m * Real.cos θ - n45_gamma * Real.sin θ) +
        -max (s * Real.cos θ) 0) := by rw [Real.exp_add]; ring
    _ ≤ 1.075 * Real.exp (-(n63_e_eta θ m₀ m₁ * |s|)) := by
      gcongr
      rcases le_or_gt 0 s with hs | hs
      · rw [max_eq_left (mul_nonneg hs hc.le), abs_of_nonneg hs]
        have := mul_nonneg hs (mul_nonneg (sub_nonneg.2 hm1) hc.le)
        have := mul_le_mul_of_nonneg_left hη2 hs
        nlinarith
      · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hs.le hc.le), abs_of_neg hs]
        have := mul_nonneg (neg_nonneg.2 hs.le) (mul_nonneg (sub_nonneg.2 hm0) hc.le)
        have := mul_le_mul_of_nonneg_left hη1 (neg_nonneg.2 hs.le)
        nlinarith

lemma n63_e_x_of_X {X : ℝ} (hX : 4 ≤ X) : 0 < X⁻¹ ∧ X⁻¹ ≤ 1 / 4 := by
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hX

/-- **The global bound on `ℓ_θ`**: `|2πb·F_m(se/X)| ≤ 1.075·e^{63π+2}·e^{−η|s|/2}` for
`ηX ≥ 2`. -/
theorem n63_e_F_line_bound {θ m₀ m₁ m X : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4)
    (hL : 0 < m₀ * Real.cos θ - n45_gamma * Real.sin θ) (hm0 : m₀ ≤ m) (hm1 : m ≤ m₁)
    (hX : 4 ≤ X) (hXη : 2 ≤ n63_e_eta θ m₀ m₁ * X) (s : ℝ) :
    ‖((2 * π * Real.sqrt X⁻¹ : ℝ) : ℂ) * n63_e_F X⁻¹ m (((s / X : ℝ) : ℂ) * cexp (-(θ * I)))‖ ≤
      1.075 * Real.exp (63 * π + 2) * Real.exp (-(n63_e_eta θ m₀ m₁ / 2 * |s|)) := by
  have hpi := Real.pi_pos
  obtain ⟨hx, hx4⟩ := n63_e_x_of_X hX
  have hX0 : 0 < X := by linarith
  have hs := Real.sqrt_pos.2 hx
  have hc := n46_cos_pos hθ0 hθ
  have hsn := n46_sin_pos hθ0 hθ
  have hsc := n46_sin_le_cos hθ0 hθ
  set η := n63_e_eta θ m₀ m₁
  have hη1 : η ≤ m₀ * Real.cos θ - n45_gamma * Real.sin θ := min_le_left _ _
  have hη2 : η ≤ (1 - m₁) * Real.cos θ + n45_gamma * Real.sin θ := min_le_right _ _
  set e := cexp (-(θ * I))
  set w : ℂ := ((s / X : ℝ) : ℂ) * e with hw
  have hkarg : ((X⁻¹⁻¹ : ℝ) : ℂ) * w = (s : ℂ) * e := by
    have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    rw [hw, inv_inv]; push_cast; field_simp
  have hk := n45_inv_one_add_exp_le hθ0 hθ s
  rw [one_div] at hk
  have hnw : ‖w‖ = |s| / X := by
    rw [hw, norm_mul, n63_e_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hX0]
  have hwη : ‖w‖ ≤ η / 2 * |s| := by
    rw [hnw, div_le_iff₀ hX0]; nlinarith [abs_nonneg s]
  -- the exponent of `f_m`
  have hQ : (w.re ≤ 0 ∧ 0 ≤ w.im) ∨ (0 < w.re ∧ w.im ≤ 0 ∧ (-π ≤ w.im ∨ -w.im ≤ w.re)) := by
    have hre : w.re = s / X * Real.cos θ := n46_ray_re _ _
    have him : w.im = -(s / X * Real.sin θ) := n46_ray_im _ _
    rcases le_or_gt s 0 with h | h
    · left
      have : s / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hX0.le
      constructor <;> [rw [hre]; rw [him]] <;> nlinarith
    · right
      have : 0 < s / X := div_pos h hX0
      refine ⟨by rw [hre]; positivity, by rw [him]; nlinarith, Or.inr ?_⟩
      rw [hre, him]; nlinarith
  have hexp : (m * w.re + n46_psi0 w) / X⁻¹ - max (s * Real.cos θ) 0 ≤ -(η * |s|) := by
    rw [div_inv_eq_mul]
    rcases le_or_gt s 0 with h | h
    · set ρ := -s / X with hρ
      have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hX0.le
      have hwρ : w = -((ρ : ℂ) * e) := by rw [hw, hρ]; push_cast; ring
      have h2 := (n46_lemmaP357_two hθ0 hθ hρ0).2.2 m₀ hL
      rw [← hwρ] at h2
      have hre : w.re = -(ρ * Real.cos θ) := by rw [hwρ, Complex.neg_re, n46_ray_re]
      have hm : m * w.re ≤ m₀ * w.re := by
        rw [hre]; nlinarith [mul_nonneg hρ0 hc.le]
      rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hc.le), sub_zero, abs_of_nonpos h]
      have hXρ : ρ * X = -s := by rw [hρ]; field_simp
      have : (m * w.re + n46_psi0 w) * X ≤ -((m₀ * Real.cos θ - n45_gamma * Real.sin θ) * ρ) * X :=
        mul_le_mul_of_nonneg_right (by unfold n45_gamma at *; linarith) hX0.le
      have h5 : η * ρ * X ≤ (m₀ * Real.cos θ - n45_gamma * Real.sin θ) * ρ * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη1 hρ0) hX0.le
      nlinarith
    · have hr0 : 0 ≤ s / X := div_nonneg h.le hX0.le
      have h1 := (n46_lemmaP357_one hθ0 hθ hr0).2.2
      rw [← hw] at h1
      have hre : w.re = s / X * Real.cos θ := n46_ray_re _ _
      rw [max_eq_left (mul_nonneg h.le hc.le), abs_of_pos h]
      have hXr : s / X * X = s := by field_simp
      have : (m * w.re + n46_psi0 w) * X ≤
          (m * (s / X * Real.cos θ) - n45_gamma * Real.sin θ * (s / X)) * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX0.le
        rw [hre]; unfold n45_gamma; linarith
      have h6 : (m * (s / X * Real.cos θ) - n45_gamma * Real.sin θ * (s / X)) * X =
          s * (m * Real.cos θ - n45_gamma * Real.sin θ) := by field_simp
      have := mul_nonneg h.le (mul_nonneg (sub_nonneg.2 hm1) hc.le)
      have := mul_le_mul_of_nonneg_left hη2 h.le
      nlinarith
  have hf := n63_e_f_bound hx hx4 m hQ
  rw [n63_e_F, ← mul_assoc, norm_mul, norm_mul, hkarg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hf' : 2 * π * Real.sqrt X⁻¹ * ‖n53_p345_f X⁻¹ m w‖ ≤ Real.exp (63 * π) *
      Real.exp (2 + ‖w‖) * Real.exp ((m * w.re + n46_psi0 w) / X⁻¹) := by
    calc 2 * π * Real.sqrt X⁻¹ * ‖n53_p345_f X⁻¹ m w‖ ≤ 2 * π * Real.sqrt X⁻¹ *
        ((2 * π * Real.sqrt X⁻¹)⁻¹ * Real.exp (63 * π) * Real.exp (2 + ‖w‖) *
          Real.exp ((m * w.re + n46_psi0 w) / X⁻¹)) := by gcongr
      _ = _ := by field_simp
  calc 2 * π * Real.sqrt X⁻¹ * ‖n53_p345_f X⁻¹ m w‖ * ‖(1 + cexp ((s : ℂ) * e))⁻¹‖ ≤
      (Real.exp (63 * π) * Real.exp (2 + ‖w‖) * Real.exp ((m * w.re + n46_psi0 w) / X⁻¹)) *
        (1.075 * Real.exp (-max (s * Real.cos θ) 0)) := mul_le_mul hf' hk (norm_nonneg _)
          (by positivity)
    _ = 1.075 * Real.exp (63 * π + 2) * Real.exp (‖w‖ + ((m * w.re + n46_psi0 w) / X⁻¹ -
        max (s * Real.cos θ) 0)) := by
          rw [Real.exp_add (63 * π), Real.exp_add 2, Real.exp_add ‖w‖, sub_eq_add_neg,
            Real.exp_add]
          ring
    _ ≤ 1.075 * Real.exp (63 * π + 2) * Real.exp (-(η / 2 * |s|)) := by
          gcongr; linarith

/-- `s² ≤ (32/η²)·e^{η|s|/4}`. -/
lemma n63_e_sq_le_exp {η : ℝ} (hη : 0 < η) (s : ℝ) :
    s ^ 2 ≤ 32 / η ^ 2 * Real.exp (η / 4 * |s|) := by
  have hy : 0 ≤ η / 4 * |s| := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hy
  have h2 : s ^ 2 = 16 / η ^ 2 * (η / 4 * |s|) ^ 2 := by
    rw [mul_pow, ← sq_abs s]; field_simp; ring
  rw [h2]
  have : (η / 4 * |s|) ^ 2 ≤ 2 * Real.exp (η / 4 * |s|) := by nlinarith
  calc 16 / η ^ 2 * (η / 4 * |s|) ^ 2 ≤ 16 / η ^ 2 * (2 * Real.exp (η / 4 * |s|)) := by gcongr
    _ = _ := by ring

/-- `|s| ≤ (4/η)·e^{η|s|/4}`. -/
lemma n63_e_abs_le_exp {η : ℝ} (hη : 0 < η) (s : ℝ) :
    |s| ≤ 4 / η * Real.exp (η / 4 * |s|) := by
  have h := Real.add_one_le_exp (η / 4 * |s|)
  have h2 : |s| = 4 / η * (η / 4 * |s|) := by field_simp
  rw [h2]
  have : 0 ≤ η / 4 * |s| := by positivity
  calc 4 / η * (η / 4 * |s|) ≤ 4 / η * Real.exp (η / 4 * |s|) := by gcongr; linarith
    _ = 4 / η * Real.exp (η / 4 * (4 / η * (η / 4 * |s|))) := by rw [← h2]

/-- The exponent identity `iπX/24 + mXw + G(w)/t = (m − iγ)Xw + (iX/2π)(G + π²/12 + log 2·w)`. -/
lemma n63_e_alg {X : ℝ} (hX : X ≠ 0) (m s : ℝ) (e G : ℂ) :
    cexp (π * I * X / 24) * (cexp (((m / X⁻¹ : ℝ) : ℂ) * (((s / X : ℝ) : ℂ) * e)) *
        cexp (G / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)))) =
      cexp (((m : ℂ) - n45_gamma * I) * ((s : ℂ) * e)) *
        cexp (I * X / (2 * π) * (G + (π : ℂ) ^ 2 / 12 + Real.log 2 * (((s / X : ℝ) : ℂ) * e))) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold n45_gamma
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

end MockTheta.N63
