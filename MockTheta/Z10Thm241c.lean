module

public import MockTheta.Z10Thm241b
import Mathlib.Tactic

/-!
# v231 Theorem 241 with the hypothesis `A ≠ 0`

`𝔤(y) ≠ 0` for `y = e^{−X*/m}` (`|y| < 1`) and `(2π/(m²β))^{1/2} ≠ 0`, so
`|(2π/(m²β))^{1/2}𝔤(y)A| ≠ 0 ↔ A ≠ 0` (`z10_cL_ne_zero_iff`); with this, Theorem 241 (b) and the
whole Theorem 241 are restated with the hypothesis `A ≠ 0` of the text (`theorem241_b_text`,
`theorem241_text`).
-/

@[expose] public section

open Complex Finset Set
open scoped Real

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2

lemma z10_cpow_ne_zero {x : ℂ} (hx : x ≠ 0) (e : ℂ) : x ^ e ≠ 0 := fun h ↦
  hx ((Complex.cpow_eq_zero_iff x e).1 h).1

/-- `𝔤(y) ≠ 0` for `0 < |y| < 1`. -/
lemma z10_g_ne_zero {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℂ}
    (hy0 : y ≠ 0) (hy1 : ‖y‖ < 1) : zf_g m ζ y ≠ 0 := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hodd.pos.ne'
  refine mul_ne_zero (z10_cpow_ne_zero hy0 _) (prod_ne_zero_iff.2 fun ρ _ ↦
    z10_cpow_ne_zero (div_ne_zero ?_ (zf_one_add_root_ne hζ hodd _)) _)
  intro h
  have e : ζ ^ (ρ + 1) * y = -1 := by linear_combination h
  have := congrArg norm e
  rw [norm_mul, norm_pow, hn, one_pow, one_mul, norm_neg, norm_one] at this
  linarith

/-- `|(2π/(m²β))^{1/2}𝔤(y)A| ≠ 0 ↔ A ≠ 0` at the saddle. -/
lemma z10_cL_ne_zero_iff {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    (z : ℂ) : z10_cL m ζ z w ≠ 0 ↔ zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 ≠ 0 := by
  have hm := hodd.pos
  obtain ⟨hs, -⟩ := z10_Xs_facts hα hw hw1
  obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
  have hβ : (2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) ≠ 0 := by
    have h1 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
    have h2 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
    have h3 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact div_ne_zero (by simp [Real.pi_ne_zero]) (mul_ne_zero (pow_ne_zero _ h3)
      (div_ne_zero h1 h2))
  have hy1 : ‖cexp (-z10_Xs w / m)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have : (-z10_Xs w / (m : ℂ)).re = -(z10_Xs w).re / m := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re, neg_re]
    rw [this]
    exact div_neg_of_neg_of_pos (by linarith) (by exact_mod_cast hm)
  have hg := z10_g_ne_zero hodd hζ (Complex.exp_ne_zero _) hy1
  rw [z10_cL, ne_eq, norm_eq_zero, ← ne_eq, mul_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨z10_cpow_ne_zero hβ _, hg, h⟩⟩

/-- **Theorem 241 (b)** of v231 with the hypothesis `A ≠ 0`: as `theorem241_b`, with
`z10_cL ≠ 0` replaced by `A ≠ 0` (`A = zf_Wc m ζ z y 0`, `y = e^{−X*/m}`).

[formalises: v231 Theorem 241 (b)]

Scope: as `theorem241_b` (`m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`, `z = e^{2πia}`,
`α = m·a − N ∈ (−½, ½]`, `4π²κ₁(m·a)` written `Re V_α(X*)`, `𝔏(t)` is `z10_L`,
`F = 𝔏(1 + O(t))` as `|F − 𝔏| ≤ Ct|𝔏|`); the numerical value `a₀ = 0.1073658418` is not
formalised (only `0 < a₀ < ½` with `Φ*(a₀) = 0`), nor is the limit `Φ*(½⁻) = −π²/3` of
Lemma P302 (b), which the statement of Theorem 241 does not use. -/
theorem theorem241_b_text {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) :
    (StrictAntiOn z10_Phi (Ico 0 (1 / 2)) ∧ z10_Phi 0 = π ^ 2 / 60 ∧ 0 < z10_a0 ∧
      z10_a0 < 1 / 2 ∧ z10_Phi z10_a0 = 0) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      (z10_V (m * a - N) (z10_Xs w)).re = z10_Phi |m * a - N|) ∧
    (|m * a - N| < z10_a0 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0 ≠ 0 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * t * ‖z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ∧
        |Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
          ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
            Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w))| ≤ C * t) ∧
    (|m * a - N| = z10_a0 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C / √t) ∧
    (z10_a0 < |m * a - N| → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C) := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem241_b hodd hcop hζd hα1 hα2
  refine ⟨h1, h2, fun hlt w hw hw1 hA ↦ h3 hlt w hw hw1 ?_, h4, h5⟩
  have hα : |(m * a - N : ℝ)| < 1 / 2 := hlt.trans h1.2.2.2.1
  exact (z10_cL_ne_zero_iff hodd hζ hα hw hw1 _).2 hA

/-- **Theorem 241** of v231 with the hypothesis `A ≠ 0`: parts (a) (`theorem241_a`) and (b)
(`theorem241_b_text`).

[formalises: v231 Theorem 241]

Scope: as `theorem241_a` and `theorem241_b_text`: `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`,
`z = e^{2πia}`, `α = m·a − N ∈ (−½, ½]`; (a) for `|α| < ½` and every root `w` of
`w² + w = e^{−2πiα}` with `|w| < 1` (at `α = ½` there is none, `z10_no_root_half`); the case
`z = 1` is also `theorem241_a_one` (real form). The numerical value of `a₀` and the limit
`Φ*(½⁻) = −π²/3` are not formalised (see `theorem241_b_text`). -/
theorem theorem241_text {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) :
    (|m * a - N| < 1 / 2 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1)) ∧
    (StrictAntiOn z10_Phi (Ico 0 (1 / 2)) ∧ z10_Phi 0 = π ^ 2 / 60 ∧ 0 < z10_a0 ∧
      z10_a0 < 1 / 2 ∧ z10_Phi z10_a0 = 0) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      (z10_V (m * a - N) (z10_Xs w)).re = z10_Phi |m * a - N|) ∧
    (|m * a - N| < z10_a0 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0 ≠ 0 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * t * ‖z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ∧
        |Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
          ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
            Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w))| ≤ C * t) ∧
    (|m * a - N| = z10_a0 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C / √t) ∧
    (z10_a0 < |m * a - N| → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C) :=
  ⟨fun hα _ hw hw1 ↦ theorem241_a hodd hcop hζd hα hw hw1,
    theorem241_b_text hodd hcop hζd hα1 hα2⟩

end MockTheta.Z10
