module

public import MockTheta.N63CSmall
public import MockTheta.N53T284B
import Mathlib.Tactic

/-!
# v255 Theorem 284 (2) and Theorem 284

Notation of v255 §0–§1 and `N53T284B`: `X ≥ 1` a natural number, `x = 1/X` (`n46_xX X`),
`b = √x`, `P = n33_P x`, `z = e^{2πia}`, `I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`,
`Π = n53_Pi a X`, `T_dec = n53_Tdec a X`, `T_J = n53_TJ a X`, `S_X = n50_t282_S X`, and

* `n63_c_R1 a X = −iPe^{−πia}I((a − 1)/b)` (`= Π(1 + ρ₁)`),
* `n63_c_Rp a X = −iPe^{−πia}z^X I((a + 1)/b)` (`= Π(1 + ρ₊)`),
* `n63_c_E0 a X = iPe^{−πia}z^X I(a/b)` (`E₀`), `n63_c_EJ a X = iPe^{−πia}(1 − 2z^X)J(a/b)`,
* `n63_c_L0 a X = iPe^{−πia}z^X·M_dec` (`L₀`, the saddle-point expression of v19 Theorem 7).

Main results:
* `n63_c_t284_two`: **v255 Theorem 284 (2)**, for every `X ≥ 1` (either parity);
* `n63_c_t284`: **v255 Theorem 284** (parts (1)–(4) with one constant, odd `X`);
* `n63_c_R1_eq`: `Π(1 + ρ₁) = Π(1 + ρ₊) − e^{−πiX}E₀` for every `X ≥ 1` (Lemma P344 for odd `X`,
  Lemma P342 (2) for even `X`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N50 MockTheta.N51 MockTheta.N53 MockTheta.N56

/-- `Π(1 + ρ₁) = −iPe^{−πia}I((a − 1)/b)`. -/
def n63_c_R1 (a : ℝ) (X : ℕ) : ℂ :=
  -I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
    n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X))

/-- `Π(1 + ρ₊) = −iPe^{−πia}z^X I((a + 1)/b)`. -/
def n63_c_Rp (a : ℝ) (X : ℕ) : ℂ :=
  -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
    n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X))

/-- `E₀ = iPe^{−πia}z^X I(a/b)`. -/
def n63_c_E0 (a : ℝ) (X : ℕ) : ℂ :=
  I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
    n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))

/-- `E_J′ = iPe^{−πia}(1 − 2z^X)J(a/b)`. -/
def n63_c_EJ (a : ℝ) (X : ℕ) : ℂ :=
  I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (1 - 2 * cexp (2 * π * I * a) ^ X) *
    n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))

/-- `Π(1 + ρ₁) = Π(1 + ρ₊) − e^{−πiX}E₀` at every `X ≥ 1`. -/
lemma n63_c_R1_eq {X : ℕ} (hX : 0 < X) (a : ℝ) :
    n63_c_R1 a X = n63_c_Rp a X - cexp (-(π * I * X)) * n63_c_E0 a X := by
  rw [n63_c_R1, n63_c_Rp, n63_c_E0, n63_c_shift_X hX a]; ring

lemma n63_c_Tdec_pos (a : ℝ) (X : ℕ) : 0 < n53_Tdec a X := by
  have := n53_l_norm_W_ge a
  unfold n53_Tdec; have := Real.exp_pos (-(2 * n53_kappa a X)); positivity

/-- `|ρ₂| ≤ |ρ₂ᶜ|`: `| |E₀|/(|Π|T_dec) − 1 | ≤ |ρ₂ᶜ|` if `E₀ = L₀(1 + ρ₂ᶜ)`. -/
lemma n63_c_rho2_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℕ} (hX : 0 < X) {r : ℂ}
    (hE : n63_c_E0 a X = n63_c_L0 a X * (1 + r)) :
    |‖n63_c_E0 a X‖ / (‖n53_Pi a X‖ * n53_Tdec a X) - 1| ≤ ‖r‖ := by
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hP := norm_pos_iff.2 (n53_Pi_ne h0 h1 hXr)
  have hT := n63_c_Tdec_pos a X
  rw [hE, norm_mul, n63_c_L0_norm h0 h1 hX, mul_div_cancel_left₀ _ (by positivity)]
  have := abs_norm_sub_norm_le (1 + r) 1
  rwa [norm_one, add_sub_cancel_left] at this

/-- Scope: `X` is any natural number `≥ 1` (the text: odd `X ≥ 3`; the proof does not use the
parity, as v255 §1 notes). `ρ₁`, `ρ₊` are defined through the products `n63_c_R1 = Π(1 + ρ₁)`,
`n63_c_Rp = Π(1 + ρ₊)`; `ρ₂ᶜ` is the complex relative remainder `E₀ = L₀(1 + ρ₂ᶜ)` with
`L₀ = n63_c_L0 a X`, and `ρ₂ = |E₀|/(|Π|T_dec) − 1`. The integrals are the state integrals
`n29_FI (π/18)` at `x = 1/X`; the estimates are proved by v252 Theorem 279, Steps 1–3 (Cases A–D
on the `−45°` lines for `a ∈ (0, 0.01] ∪ [0.99, 1)`, `N56.n56_thm13_unif` and
`N53.n53_lemmaP351_one` on the middle interval, boundedness for small `X`).
[formalises: v255 Theorem 284 (2)] -/
theorem n63_c_t284_two :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
      (‖n63_c_L0 a X‖ = ‖n53_Pi a X‖ * n53_Tdec a X ∧
        ∃ ρ₂c : ℂ, n63_c_E0 a X = n63_c_L0 a X * (1 + ρ₂c) ∧
          |‖n63_c_E0 a X‖ / (‖n53_Pi a X‖ * n53_Tdec a X) - 1| ≤ ‖ρ₂c‖ ∧ ‖ρ₂c‖ ≤ C₀ / X) ∧
      (0.15 ≤ a → ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖) ∧
      (a ≤ 0.15 → ‖n63_c_Rp a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖) := by
  obtain ⟨C₀, hC₀, h⟩ := n63_c_all
  refine ⟨C₀, hC₀, fun X hX a h0 h1 ↦ ?_⟩
  obtain ⟨b1, b2, r, hr, hE⟩ := h X hX a h0 h1
  exact ⟨⟨n63_c_L0_norm h0 h1 hX, r, hE, n63_c_rho2_le h0 h1 hX hE, hr⟩,
    fun ha ↦ b1 (by linarith), b2⟩

/-- `ρ₂` in absolute form: `| |E₀| − |Π|T_dec | ≤ (C₀/X)·|Π|T_dec` for every `X ≥ 1` and
`0 < a < 1` (the hypothesis `n63_d_rho2 C₀ 1` of `N63D2`, with `n63_c_E0 = n63_d_E0`). -/
theorem n63_c_rho2_abs :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, 0 < X → ∀ a : ℝ, 0 < a → a < 1 →
      |‖n63_c_E0 a X‖ - ‖n53_Pi a X‖ * n53_Tdec a X| ≤
        C₀ / X * (‖n53_Pi a X‖ * n53_Tdec a X) := by
  obtain ⟨C₀, hC₀, h⟩ := n63_c_t284_two
  refine ⟨C₀, hC₀, fun X hX a h0 h1 ↦ ?_⟩
  obtain ⟨⟨hL, r, hE, -, hr⟩, -⟩ := h X hX a h0 h1
  have hT := n63_c_Tdec_pos a X
  rw [hE, norm_mul, hL]
  have h2 := abs_norm_sub_norm_le (1 + r) 1
  rw [norm_one, add_sub_cancel_left] at h2
  have hP0 : 0 ≤ ‖n53_Pi a X‖ * n53_Tdec a X := by positivity
  rw [show ‖n53_Pi a X‖ * n53_Tdec a X * ‖1 + r‖ - ‖n53_Pi a X‖ * n53_Tdec a X =
    ‖n53_Pi a X‖ * n53_Tdec a X * (‖1 + r‖ - 1) by ring, abs_mul, abs_of_nonneg hP0]
  rw [mul_comm (C₀ / X)]
  exact mul_le_mul_of_nonneg_left (h2.trans hr) hP0

/-- Scope: as in `n63_c_t284_two` for (2) and in `N53.n53_t284_one`, `N53.n53_t284_three_four`
for (1), (3), (4): odd `X ≥ 1` (the text: odd `X ≥ 3`), `0 < a < 1`, `S_X = n50_t282_S X`,
`T_J = n53_TJ a X`; (2) holds for every `X ≥ 1`. One absolute `C₀` serves (2)–(4).
[formalises: v255 Theorem 284] -/
theorem n63_c_t284 :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, Odd X → ∀ a : ℝ, 0 < a → a < 1 →
      -- (1)
      (n50_t282_S X (cexp (2 * π * I * a)) = n63_c_R1 a X + n63_c_E0 a X + n63_c_EJ a X ∧
        n50_t282_S X (cexp (2 * π * I * a)) = n63_c_Rp a X + 2 * n63_c_E0 a X + n63_c_EJ a X ∧
        ‖n63_c_EJ a X‖ ≤ ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X * ‖n53_Pi a X‖) ∧
      -- (2)
      (‖n63_c_L0 a X‖ = ‖n53_Pi a X‖ * n53_Tdec a X ∧
        (∃ ρ₂c : ℂ, n63_c_E0 a X = n63_c_L0 a X * (1 + ρ₂c) ∧
          |‖n63_c_E0 a X‖ / (‖n53_Pi a X‖ * n53_Tdec a X) - 1| ≤ ‖ρ₂c‖ ∧ ‖ρ₂c‖ ≤ C₀ / X) ∧
        (0.15 ≤ a → ‖n63_c_R1 a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖) ∧
        (a ≤ 0.15 → ‖n63_c_Rp a X - n53_Pi a X‖ ≤ C₀ / X * ‖n53_Pi a X‖)) ∧
      -- (3), (4)
      (0.15 ≤ a → ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
        C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
          (1 + C₀ / X) * n53_Tdec a X) ∧
      (a ≤ 0.15 → ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
        C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
          2 * (1 + C₀ / X) * n53_Tdec a X) ∧
      ‖n50_t282_S X (cexp (2 * π * I * a)) / n53_Pi a X - 1‖ ≤
        C₀ / X + ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X +
          2 * (1 + C₀) * n53_Tdec a X ∧
      (a ≤ 0.15 → ‖n63_c_R1 a X / n53_Pi a X - 1‖ ≤ C₀ / X + (1 + C₀ / X) * n53_Tdec a X) := by
  obtain ⟨C₀, hC₀, h2⟩ := n63_c_t284_two
  refine ⟨C₀, hC₀, fun X hX a h0 h1 ↦ ?_⟩
  have hX0 : 0 < X := hX.pos
  obtain ⟨⟨hL, r, hE, hρ, hr⟩, hρ₁, hρp⟩ := h2 X hX0 a h0 h1
  obtain ⟨d1, d2, dJ⟩ := n53_t284_one hX h0 h1
  have hρ₂ : ‖n63_c_E0 a X‖ ≤ ‖n53_Pi a X‖ * n53_Tdec a X * (1 + C₀ / X) := by
    rw [hE, norm_mul, hL]
    have hT := n63_c_Tdec_pos a X
    gcongr
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  obtain ⟨t1, t2, t3, t4⟩ := n53_t284_three_four hX h0 h1 hC₀ hρ₁ hρp hρ₂
  exact ⟨⟨d1, d2, dJ⟩, ⟨hL, ⟨r, hE, hρ, hr⟩, hρ₁, hρp⟩, t1, t2, t3, t4⟩

end MockTheta.N63
