module

public import MockTheta.N71C2Vert
import Mathlib.Tactic

/-!
# Elementary fact (iv) after Lemma P269 of v218, given the inequality (e1)

For real `x ≤ x_♭ = −π/2 + 0.19` and `0.4 ≤ σ ≤ 8`, `φ = arctan σ`:
`Re(e^{−iφ}f(x)) ≥ γ(σ) + 0.016`, given (e1) (`n71_c2_E1`: the same at `x = x_♭`). Proof of the
text: on `(−π/2, x_♭]` both parts of `f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))` increase as
`x` decreases (and `cos φ, sin φ ≥ 0`); for `x ≤ −π/2`, `Re f(x) ≥ (3/8)(x − x₀)² ≥ π²/24` and
`Im f(x) = (V − Cl₂(x̂))/2` (Lemma P187 (a) of v189, valid on the whole real line since `Li2c`
is the series on the closed unit disc, also at `1`), with `Cl₂(x̂) ≤ 0` for
`−3π/2 ≤ x ≤ −π/2` and `Re f ≥ 6.5`, `Im f ≥ 0` for `x ≤ −3π/2`. The bound for `γ` used:
`(γ + 0.016)·m ≤ max(0, Vσ/2 − Vm²/16) + 0.036m`, `m = (1 + σ²)^{1/2} ≤ 9`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- The inequality (e1) of Lemma P269 (e) of v218 at `x_♭ = −π/2 + 0.19`. -/
def n71_c2_E1 : Prop := ∀ σ ∈ Set.Icc (0.4 : ℝ) 8, n71_gam σ + 0.016 ≤
  (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi ((-(π / 2) + 0.19 : ℝ) : ℂ)).re

/-- `Φ_i = PhiIc` is `PhiI` (the series) on the real line. -/
lemma n71_c2_PhiIc_real (x : ℝ) : PhiIc x = PhiI x := by
  rw [PhiIc, PhiI, N49.n49_Li2c_eq_Li2_disc]
  rw [I_mul_exp]; exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)

lemma n71_c2_fi_re_im_all (x : ℝ) :
    (n71_fi x).re = -(PhiI x).re ∧ (n71_fi x).im = V210.Vcl / 2 - Cl2 (x + π / 2) / 2 := by
  have h := ((lemmaP187_a).2.2.1 x).1
  rw [n71_fi, n71_c2_PhiIc_real, V211.A1]
  refine ⟨by simp, ?_⟩
  rw [sub_im, h]; simp

/-- Real and imaginary parts of `f(x)` for `x ≤ −π/2`. -/
lemma n71_c2_far (x : ℝ) (hx : x ≤ -(π / 2)) :
    π ^ 2 / 24 ≤ (n71_fi x).re ∧ 0 ≤ (n71_fi x).im ∧
      (-(3 * π / 2) ≤ x → V210.Vcl / 2 ≤ (n71_fi x).im) ∧
      (x ≤ -(3 * π / 2) → 6.5 ≤ (n71_fi x).re) := by
  have hp := Real.pi_gt_d2
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im_all x
  have hr := (lemmaP187_a).1 x
  have hCl := abs_le.1 (abs_Cl2_le (x + π / 2))
  rw [← V210.Vcl_eq] at hCl
  refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hre]
    have : π / 3 ≤ -(x + π / 6) := by linarith
    nlinarith
  · rw [him]; linarith [hCl.2]
  · rw [him]
    have := (Cl2_Icc (x := -(x + π / 2)) (by linarith) (by linarith)).1
    rw [Cl2_neg] at this
    linarith
  · rw [hre]
    have : 4 * π / 3 ≤ -(x + π / 6) := by linarith
    nlinarith

lemma n71_c2_rot_arctan (σ : ℝ) (z : ℂ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * z).re =
      1 / √(1 + σ ^ 2) * z.re + σ / √(1 + σ ^ 2) * z.im := by
  rw [n71_c2_re_rot, Real.cos_arctan, Real.sin_arctan]

/-- The bound for `x ≤ −π/2`. -/
lemma n71_c2_far_bound {σ : ℝ} (hσ : σ ∈ Icc (0.4 : ℝ) 8) {R J : ℝ}
    (hR : π ^ 2 / 24 ≤ R) (hJ : 0 ≤ J) (hRJ : V210.Vcl / 2 ≤ J ∨ 6.5 ≤ R) :
    n71_gam σ + 0.016 ≤ 1 / √(1 + σ ^ 2) * R + σ / √(1 + σ ^ 2) * J := by
  have hp := Real.pi_gt_d2
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le'
  obtain ⟨hσ0, hσ1⟩ := hσ
  set m := √(1 + σ ^ 2) with hm
  have hm2 : m ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm1 : 1 ≤ m := by nlinarith
  have hm9 : m ≤ 9 := by nlinarith
  have e : 1 / m * R + σ / m * J = (R + σ * J) / m := by field_simp
  rw [e, le_div_iff₀ hm0, n71_gam]
  rcases max_cases 0 (V210.Vcl * σ / (2 * m) - V210.Vcl * m / 16) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    rcases hRJ with h | h
    · nlinarith
    · nlinarith
  · rw [h1]
    have e2 : (V210.Vcl * σ / (2 * m) - V210.Vcl * m / 16 + 0.02 + 0.016) * m =
        V210.Vcl * σ / 2 - V210.Vcl * m ^ 2 / 16 + 0.036 * m := by
      field_simp; ring
    rw [e2]
    rcases hRJ with h | h
    · nlinarith
    · nlinarith

/-- Fact (iv), given (e1): for real `x ≤ −π/2 + 0.19` and `0.4 ≤ σ ≤ 8`,
`Re(e^{−iφ}f(x)) ≥ γ(σ) + 0.016`, `φ = arctan σ`. -/
theorem n71_c2_fact_iv (hE : n71_c2_E1) : ∀ x : ℝ, x ≤ -(π / 2) + 0.19 →
    ∀ σ ∈ Icc (0.4 : ℝ) 8,
      n71_gam σ + 0.016 ≤ (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_fi x).re := by
  intro x hx σ hσ
  have hp := Real.pi_gt_d2
  rw [n71_c2_rot_arctan]
  rcases le_or_gt x (-(π / 2)) with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := n71_c2_far x h
    refine n71_c2_far_bound hσ h1 h2 ?_
    rcases le_or_gt (-(3 * π / 2)) x with h' | h'
    · exact Or.inl (h3 h')
    · exact Or.inr (h4 h'.le)
  · have hE' := hE σ hσ
    rw [n71_c2_rot_arctan] at hE'
    obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) h (by linarith)
    obtain ⟨hre', him'⟩ := n71_c2_fi_re_im (x := -(π / 2) + 0.19) (by linarith) (by linarith)
    have hc : 0 < 1 / √(1 + σ ^ 2) := by positivity
    have hs : 0 ≤ σ / √(1 + σ ^ 2) := div_nonneg (by linarith [hσ.1]) (Real.sqrt_nonneg _)
    have hR : (n71_fi ((-(π / 2) + 0.19 : ℝ) : ℂ)).re ≤ (n71_fi x).re := by
      rw [hre, hre']; nlinarith
    have hJ : (n71_fi ((-(π / 2) + 0.19 : ℝ) : ℂ)).im ≤ (n71_fi x).im := by
      rw [him, him']
      have := Cl2_monotoneOn (a := x + π / 2) (b := -(π / 2) + 0.19 + π / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hR hc.le, mul_le_mul_of_nonneg_left hJ hs]

end MockTheta.N71
