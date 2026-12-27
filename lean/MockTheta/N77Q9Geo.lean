module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# v280 Lemma P386 (2)(a), (3)(a): geometry of the one-bend contours

With `s = w e^{−iε}/|t|` (from `w = |t|e^{iε}s`), the sign and sector claims for `s` are claims
for `σ := w e^{−iε}`.

* `n77_q9_geo_left`: on `L₁ ∪ L₂` (`w = −ρe^{iα₁}`, `w = −r_c e^{iα₁} − ue^{iα₂}`):
  `Re w < 0`, `−σ` lies in the closed sector between the arguments `−max(γ₁, γ₂)` and `0` with
  `Re σ < 0`, and `Im(w e^{−iα₁}) ≥ 0`;
* `n77_q9_geo_right`: on `R₁ ∪ R₂` (`w = ρe^{i(ε−γ₀)}`, `w = r_c e^{i(ε−γ₀)} + ue^{iψ_R}`):
  `σ` lies in the closed sector between the arguments `−γ₀` and `ψ_R − ε`, with `Re σ > 0`.
-/

@[expose] public section

open Complex
open scoped Real

namespace MockTheta.N77

/-- `Re(e^{iθ}) = cos θ`, `Im(e^{iθ}) = sin θ` for real `θ`. -/
lemma n77_q9_geo_e (θ : ℝ) :
    (cexp ((θ : ℂ) * I)).re = Real.cos θ ∧ (cexp ((θ : ℂ) * I)).im = Real.sin θ :=
  ⟨Complex.exp_ofReal_mul_I_re θ, Complex.exp_ofReal_mul_I_im θ⟩

lemma n77_q9_geo_mul (x y : ℝ) :
    cexp ((x : ℂ) * I) * cexp ((y : ℂ) * I) = cexp (((x + y : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

/-- Real and imaginary parts of `(pe^{iθ₁} + qe^{iθ₂})e^{iφ}`. -/
lemma n77_q9_geo_two (p q θ1 θ2 φ : ℝ) :
    (((p : ℂ) * cexp ((θ1 : ℂ) * I) + q * cexp ((θ2 : ℂ) * I)) * cexp ((φ : ℂ) * I)).re =
      p * Real.cos (θ1 + φ) + q * Real.cos (θ2 + φ) ∧
    (((p : ℂ) * cexp ((θ1 : ℂ) * I) + q * cexp ((θ2 : ℂ) * I)) * cexp ((φ : ℂ) * I)).im =
      p * Real.sin (θ1 + φ) + q * Real.sin (θ2 + φ) := by
  rw [add_mul, mul_assoc, mul_assoc, n77_q9_geo_mul, n77_q9_geo_mul]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    (n77_q9_geo_e _).1, (n77_q9_geo_e _).2]
  constructor <;> trivial

/-- **v280 Lemma P386 (2)(a)**: on the one-bend left contour `L₁ ∪ L₂ ∖ {0}`
(`L₁: w = −ρe^{iα₁}`, `0 < ρ ≤ r_c`; `L₂: w = −r_c e^{iα₁} − ue^{iα₂}`, `u ≥ 0`), with
`0 < α₂ < α₁ < 89°`, `γ₁ = ε − α₁ ∈ (0°, 88°)`, `α₂ < γ₂ = ε − α₂ < 88°`: `Re w < 0`;
`σ = we^{−iε}` (a positive multiple of `s`) has `Re σ < 0` and `−σ` lies in the sector
`−max(γ₁, γ₂) ≤ arg ≤ 0`; and `Im(we^{−iα₁}) ≥ 0`.
Scope: angles in radians; the sector claim `|arg(−s)| ≤ max(γ₁, γ₂)` is stated as the two
inequalities `Im σ ≥ 0`, `Im(σe^{iγ_m}) ≤ 0` (`γ_m = max(γ₁, γ₂)`).
[formalises: v280 Lemma P386 (2a)] -/
theorem n77_q9_geo_left {ε α1 α2 rc : ℝ} (hrc : 0 < rc) (ha2 : 0 < α2) (ha12 : α2 < α1)
    (ha1 : α1 < 89 * π / 180) (hg1 : 0 < ε - α1) (_hg1 : ε - α1 < 88 * π / 180)
    (hg2 : α2 < ε - α2) (hg2' : ε - α2 < 88 * π / 180) (w : ℂ)
    (hw : (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ rc ∧ w = -(ρ : ℂ) * cexp ((α1 : ℂ) * I)) ∨
      (∃ u : ℝ, 0 ≤ u ∧
        w = -(rc : ℂ) * cexp ((α1 : ℂ) * I) - u * cexp ((α2 : ℂ) * I))) :
    w.re < 0 ∧ (w * cexp ((-ε : ℝ) * I)).re < 0 ∧
      0 ≤ (w * cexp ((-ε : ℝ) * I)).im ∧
      (w * cexp ((-ε : ℝ) * I) * cexp ((max (ε - α1) (ε - α2) : ℝ) * I)).im ≤ 0 ∧
      0 ≤ (w * cexp ((-α1 : ℝ) * I)).im := by
  have hpi := Real.pi_pos
  obtain ⟨p, q, hp, hq, hpr, rfl⟩ : ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p ∧
      w = -((p : ℂ) * cexp ((α1 : ℂ) * I) + q * cexp ((α2 : ℂ) * I)) := by
    rcases hw with ⟨ρ, hρ, -, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨ρ, 0, hρ.le, le_rfl, hρ, by simp⟩
    · exact ⟨rc, u, hrc.le, hu, hrc, by ring⟩
  set m := max (ε - α1) (ε - α2) with hm
  have hm1 : ε - α1 ≤ m := le_max_left _ _
  have hm2 : ε - α2 ≤ m := le_max_right _ _
  have hm3 : m < π / 2 := max_lt (by linarith) (by linarith)
  have e0 : ∀ φ : ℝ, -((p : ℂ) * cexp ((α1 : ℂ) * I) + q * cexp ((α2 : ℂ) * I)) *
      cexp ((φ : ℂ) * I) =
      -(((p : ℂ) * cexp ((α1 : ℂ) * I) + q * cexp ((α2 : ℂ) * I)) * cexp ((φ : ℂ) * I)) :=
    fun φ ↦ by ring
  have e1 : -((p : ℂ) * cexp ((α1 : ℂ) * I) + q * cexp ((α2 : ℂ) * I)) *
      cexp ((-ε : ℝ) * I) * cexp ((m : ℂ) * I) =
      -(((p : ℂ) * cexp ((α1 : ℂ) * I) + q * cexp ((α2 : ℂ) * I)) *
        cexp (((-ε + m : ℝ) : ℂ) * I)) := by
    rw [mul_assoc, n77_q9_geo_mul]; ring
  have cpos : ∀ x : ℝ, -(π / 2) < x → x < π / 2 → 0 < Real.cos x :=
    fun x h1 h2 ↦ Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have spos : ∀ x : ℝ, 0 ≤ x → x ≤ π → 0 ≤ Real.sin x :=
    fun x h1 h2 ↦ Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (n77_q9_geo_two p q α1 α2 0).1
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
    rw [Complex.neg_re, h]
    have := cpos α1 (by linarith) (by linarith)
    have := cpos α2 (by linarith) (by linarith)
    nlinarith [mul_nonneg hq (cpos α2 (by linarith) (by linarith)).le]
  · rw [e0, Complex.neg_re, (n77_q9_geo_two p q α1 α2 (-ε)).1]
    have := cpos (α1 + -ε) (by linarith) (by linarith)
    nlinarith [mul_nonneg hq (cpos (α2 + -ε) (by linarith) (by linarith)).le]
  · rw [e0, Complex.neg_im, (n77_q9_geo_two p q α1 α2 (-ε)).2]
    have h1 : Real.sin (α1 + -ε) ≤ 0 := by
      rw [show α1 + -ε = -(ε - α1) by ring, Real.sin_neg]
      linarith [spos (ε - α1) (by linarith) (by linarith)]
    have h2 : Real.sin (α2 + -ε) ≤ 0 := by
      rw [show α2 + -ε = -(ε - α2) by ring, Real.sin_neg]
      linarith [spos (ε - α2) (by linarith) (by linarith)]
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hp, h1⟩), mul_nonpos_iff.2 (Or.inl ⟨hq, h2⟩)]
  · rw [e1, Complex.neg_im, (n77_q9_geo_two p q α1 α2 (-ε + m)).2]
    have h1 := spos (α1 + (-ε + m)) (by linarith) (by linarith)
    have h2 := spos (α2 + (-ε + m)) (by linarith) (by linarith)
    nlinarith [mul_nonneg hp h1, mul_nonneg hq h2]
  · rw [e0, Complex.neg_im, (n77_q9_geo_two p q α1 α2 (-α1)).2]
    rw [show α1 + -α1 = 0 by ring, Real.sin_zero, show α2 + -α1 = -(α1 - α2) by ring,
      Real.sin_neg]
    nlinarith [mul_nonneg hq (spos (α1 - α2) (by linarith) (by linarith))]

/-- **v280 Lemma P386 (3)(a)**: on the one-bend right contour `R₁ ∪ R₂ ∖ {0}`
(`R₁: w = ρe^{i(ε−γ₀)}`, `0 < ρ ≤ r_c`; `R₂: w = r_c e^{i(ε−γ₀)} + ue^{iψ_R}`, `u ≥ 0`), with
`0 < γ₀ < 88.5°` and `cos(ψ_R − ε) ≥ c_s > 0`: `σ = we^{−iε}` (a positive multiple of `s`) has
`Re σ > 0` and lies in the sector between the arguments `−γ₀` and `ψ_R − ε`, so that
`|arg s| ≤ max(γ₀, arccos c_s)`.
Scope: angles in radians, `ψ_R − ε ∈ (−π/2, π/2)` in place of `cos(ψ_R − ε) ≥ c_s > 0`; the
sector is stated as `Im(σe^{iγ₀}) ≥ 0` and `Im(σe^{−i(ψ_R−ε)}) ≤ 0` when `−γ₀ ≤ ψ_R − ε`
(as on all blocks of Lemma P387), and the bound `|arg σ| ≤ max(γ₀, |ψ_R − ε|)` follows.
[formalises: v280 Lemma P386 (3a)] -/
theorem n77_q9_geo_right {ε γ0 ψR rc : ℝ} (hrc : 0 < rc) (hg0 : 0 < γ0)
    (hg0' : γ0 < 177 / 2 * π / 180) (hb1 : -γ0 ≤ ψR - ε) (hb2 : ψR - ε < π / 2) (w : ℂ)
    (hw : (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ rc ∧ w = ρ * cexp (((ε - γ0 : ℝ) : ℂ) * I)) ∨
      (∃ u : ℝ, 0 ≤ u ∧
        w = rc * cexp (((ε - γ0 : ℝ) : ℂ) * I) + u * cexp ((ψR : ℂ) * I))) :
    0 < (w * cexp ((-ε : ℝ) * I)).re ∧
      0 ≤ (w * cexp ((-ε : ℝ) * I) * cexp ((γ0 : ℂ) * I)).im ∧
      (w * cexp ((-ε : ℝ) * I) * cexp (((-(ψR - ε) : ℝ) : ℂ) * I)).im ≤ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨p, q, hp, hq, hpr, rfl⟩ : ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p ∧
      w = (p : ℂ) * cexp (((ε - γ0 : ℝ) : ℂ) * I) + q * cexp ((ψR : ℂ) * I) := by
    rcases hw with ⟨ρ, hρ, -, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨ρ, 0, hρ.le, le_rfl, hρ, by simp⟩
    · exact ⟨rc, u, hrc.le, hu, hrc, rfl⟩
  have cpos : ∀ x : ℝ, -(π / 2) < x → x < π / 2 → 0 < Real.cos x :=
    fun x h1 h2 ↦ Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have spos : ∀ x : ℝ, 0 ≤ x → x ≤ π → 0 ≤ Real.sin x :=
    fun x h1 h2 ↦ Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  have e1 : ∀ φ : ℝ, ((p : ℂ) * cexp (((ε - γ0 : ℝ) : ℂ) * I) + q * cexp ((ψR : ℂ) * I)) *
      cexp ((-ε : ℝ) * I) * cexp ((φ : ℂ) * I) =
      ((p : ℂ) * cexp (((ε - γ0 : ℝ) : ℂ) * I) + q * cexp ((ψR : ℂ) * I)) *
        cexp (((-ε + φ : ℝ) : ℂ) * I) := by
    intro φ; rw [mul_assoc, n77_q9_geo_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [(n77_q9_geo_two p q (ε - γ0) ψR (-ε)).1]
    have := cpos (ε - γ0 + -ε) (by linarith) (by linarith)
    nlinarith [mul_nonneg hq (cpos (ψR + -ε) (by linarith) (by linarith)).le]
  · rw [e1, (n77_q9_geo_two p q (ε - γ0) ψR (-ε + γ0)).2]
    rw [show ε - γ0 + (-ε + γ0) = 0 by ring, Real.sin_zero]
    nlinarith [mul_nonneg hq (spos (ψR + (-ε + γ0)) (by linarith) (by linarith))]
  · rw [e1, (n77_q9_geo_two p q (ε - γ0) ψR (-ε + -(ψR - ε))).2]
    rw [show ψR + (-ε + -(ψR - ε)) = 0 by ring, Real.sin_zero,
      show ε - γ0 + (-ε + -(ψR - ε)) = -(γ0 + (ψR - ε)) by ring, Real.sin_neg]
    nlinarith [mul_nonneg hp (spos (γ0 + (ψR - ε)) (by linarith) (by linarith))]

end MockTheta.N77
