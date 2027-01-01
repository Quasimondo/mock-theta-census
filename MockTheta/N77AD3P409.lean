module

public import MockTheta.N77AD2P409e
public import QSeries.AppellLerch.ZwegersMuHat
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3), the "Consequently" sentence: completed transformation laws

For `τ ∈ ℍ`, `q = e^{2πiτ}`, with `D̂ = (𝒞₁ − 𝒞₂) + 𝓡_D`, `𝒞̂₁ = (𝒞₁ − 1) + ½𝓡_D`,
`𝒞̂₂ = (𝒞₂ − 1) − ½𝓡_D` and the weight-`1/2` eta quotient
`E(q) = (−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`:

* `𝒞̂₁ = E + ½D̂`, `𝒞̂₂ = E − ½D̂` (from Lemma P409 (2));
* `𝒞̂₁ − (𝒞₁ − ½) = ½(𝓡_D − 1)` and `𝒞̂₂ − (𝒞₂ − 3/2) = −½(𝓡_D − 1)`, where
  `𝓡_D − 1 = −3√2∫₀^∞ g(−τ̄ + is)/√(2y + s) ds` is the Eichler integral of `g`: the
  non-holomorphic parts are `±½` times the same Eichler integral (shadows `±½g`);
* `T`: `D̂(τ + 1) = D̂(τ)`, `𝒞̂ⱼ(τ + 1) = 𝒞̂ⱼ(τ)`;
* `S` (Fricke type, from Zwegers' Theorem 1.11 at `2τ`):
  `D̂(τ) = −2i(−2iτ)^{−1/2}(e^{2πi/(9τ) − 2πi/3}μ̂(1/(3τ), ½; −1/(2τ)) −
  e^{πi/(18τ) − πi/3}μ̂(1/(6τ), ½; −1/(2τ)))`.
-/

@[expose] public section

open Finset Filter Topology Complex Real MeasureTheory Set
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Indefinite

/-- `D̂(τ) = (𝒞₁ − 𝒞₂)(q) + 𝓡_D(τ)`. -/
def n77_ad3_Dhat (τ : ℂ) : ℂ :=
  n77_ad1_C1 (cexp (2 * π * I * τ)) - n77_ad1_C2 (cexp (2 * π * I * τ)) + n77_ad2_RD τ

/-- `𝒞̂₁(τ) = (𝒞₁(q) − 1) + ½𝓡_D(τ)`. -/
def n77_ad3_C1hat (τ : ℂ) : ℂ := n77_ad1_C1 (cexp (2 * π * I * τ)) - 1 + n77_ad2_RD τ / 2

/-- `𝒞̂₂(τ) = (𝒞₂(q) − 1) − ½𝓡_D(τ)`. -/
def n77_ad3_C2hat (τ : ℂ) : ℂ := n77_ad1_C2 (cexp (2 * π * I * τ)) - 1 - n77_ad2_RD τ / 2

/-- The eta quotient `(−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`. -/
def n77_ad3_E (q : ℂ) : ℂ := (-q; q)_∞ * (q ^ 2; q ^ 2)_∞ ^ 3 / ((q; q)_∞ * (q ^ 6; q ^ 6)_∞)

lemma n77_ad3_zwOff_real {τ : ℂ} (hτ : 0 < τ.im) {r : ℝ} (hr : ∀ m : ℤ, r ≠ m) :
    ZwOff (2 * τ) (r : ℂ) := by
  intro m n h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  rcases him with hn | hy
  · rw [hn] at hre; simp at hre; exact hr m hre
  · linarith

lemma n77_ad3_zwOff_tau {τ : ℂ} (hτ : 0 < τ.im) : ZwOff (2 * τ) τ := by
  intro m n h
  have him := congrArg Complex.im h
  simp at him
  have h1 : τ.im * (1 - 2 * n) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h | h
  · linarith
  · have : (2 * n : ℝ) = 1 := by linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast this
    omega

lemma n77_ad3_two_thirds (m : ℤ) : (2 / 3 : ℝ) ≠ m := by
  intro h
  have : (3 * m : ℝ) = 2 := by rw [← h]; ring
  have : (3 * m : ℤ) = 2 := by exact_mod_cast this
  omega

lemma n77_ad3_one_third (m : ℤ) : (1 / 3 : ℝ) ≠ m := by
  intro h
  have : (3 * m : ℝ) = 1 := by rw [← h]; ring
  have : (3 * m : ℤ) = 1 := by exact_mod_cast this
  omega

theorem n77_ad3_Dhat_mu {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_Dhat τ = 2 * I * cexp (-(π * I * τ / 2)) *
      (zwMuHat (2 / 3) τ (2 * τ) - zwMuHat (1 / 3) τ (2 * τ)) := n77_ad2_Dhat hτ

/-- `μ̂(r, τ + 1; 2(τ + 1)) = −e^{−πi/2}μ̂(r, τ; 2τ)`. -/
lemma n77_ad3_muHat_T (r τ : ℂ) :
    zwMuHat r (τ + 1) (2 * (τ + 1)) = -cexp (-(π * I / 2)) * zwMuHat r τ (2 * τ) := by
  rw [show 2 * (τ + 1) = 2 * τ + 1 + 1 by ring, zwMuHat_T, zwMuHat_T, zwMuHat_add_one_right]
  have : cexp (-(π * I / 4)) * cexp (-(π * I / 4)) = cexp (-(π * I / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (-zwMuHat r τ (2 * τ)) * this

/-- `T`: `D̂(τ + 1) = D̂(τ)`. -/
theorem n77_ad3_Dhat_T {τ : ℂ} (hτ : 0 < τ.im) : n77_ad3_Dhat (τ + 1) = n77_ad3_Dhat τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  rw [n77_ad3_Dhat_mu hτ1, n77_ad3_Dhat_mu hτ, n77_ad3_muHat_T, n77_ad3_muHat_T]
  have e : cexp (-(π * I * (τ + 1) / 2)) * cexp (-(π * I / 2)) = -cexp (-(π * I * τ / 2)) := by
    rw [← Complex.exp_add, show -(π * I * (τ + 1) / 2) + -(π * I / 2) =
      -(π * I * τ / 2) - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  linear_combination (-2 * I * (zwMuHat (2 / 3) τ (2 * τ) - zwMuHat (1 / 3) τ (2 * τ))) * e

lemma n77_ad3_q_T (τ : ℂ) : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
  rw [show 2 * π * I * (τ + 1) = 2 * π * I * τ + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

lemma n77_ad3_RD_T {τ : ℂ} (hτ : 0 < τ.im) : n77_ad2_RD (τ + 1) = n77_ad2_RD τ := by
  have h := n77_ad3_Dhat_T hτ
  rw [n77_ad3_Dhat, n77_ad3_Dhat, n77_ad3_q_T] at h
  linear_combination h

/-- `S` (Fricke type): `D̂(τ)` in terms of `μ̂(·, ½; −1/(2τ))`, with weight-`1/2` factor. -/
theorem n77_ad3_Dhat_S {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_Dhat τ = -2 * I / (-I * (2 * τ)) ^ (1 / 2 : ℂ) *
      (cexp (2 * π * I / (9 * τ) - 2 * π * I / 3) * zwMuHat (1 / (3 * τ)) (1 / 2) (-1 / (2 * τ)) -
        cexp (π * I / (18 * τ) - π * I / 3) * zwMuHat (1 / (6 * τ)) (1 / 2) (-1 / (2 * τ))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h2 : 0 < (2 * τ).im := by simp; linarith
  have hv := n77_ad3_zwOff_tau hτ
  have hS2 := zwMuHat_S h2 (by exact_mod_cast n77_ad3_zwOff_real hτ n77_ad3_two_thirds) hv
  have hS1 := zwMuHat_S h2 (by exact_mod_cast n77_ad3_zwOff_real hτ n77_ad3_one_third) hv
  push_cast at hS2 hS1
  rw [show (2 / 3 : ℂ) / (2 * τ) = 1 / (3 * τ) by field_simp,
    show τ / (2 * τ) = 1 / 2 by field_simp] at hS2
  rw [show (1 / 3 : ℂ) / (2 * τ) = 1 / (6 * τ) by field_simp; ring,
    show τ / (2 * τ) = 1 / 2 by field_simp] at hS1
  have hs := zw_sqrt_ne_zero h2
  set s := (-I * (2 * τ)) ^ (1 / 2 : ℂ)
  have hss : s * (1 / s) = 1 := by field_simp
  have hB2 : cexp (2 * π * I / (9 * τ) - 2 * π * I / 3) *
      cexp (-(π * I * (2 / 3 - τ) ^ 2 / (2 * τ))) = cexp (-(π * I * τ / 2)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have hB1 : cexp (π * I / (18 * τ) - π * I / 3) *
      cexp (-(π * I * (1 / 3 - τ) ^ 2 / (2 * τ))) = cexp (-(π * I * τ / 2)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [n77_ad3_Dhat_mu hτ]
  set B2 := cexp (2 * π * I / (9 * τ) - 2 * π * I / 3)
  set B1 := cexp (π * I / (18 * τ) - π * I / 3)
  set E2 := cexp (-(π * I * (2 / 3 - τ) ^ 2 / (2 * τ)))
  set E1 := cexp (-(π * I * (1 / 3 - τ) ^ 2 / (2 * τ)))
  set M2 := zwMuHat (2 / 3) τ (2 * τ)
  set M1 := zwMuHat (1 / 3) τ (2 * τ)
  linear_combination (2 * I / s * B2) * hS2 - (2 * I / s * B1) * hS1 -
    (2 * I * (B2 * E2 * M2 - B1 * E1 * M1)) * hss - 2 * I * M2 * hB2 + 2 * I * M1 * hB1

/-- **v288 Lemma P409 (3)**, the "Consequently" sentence, as completed transformation laws.
For `τ ∈ ℍ`, `q = e^{2πiτ}`, `y = Im τ`, `D̂ = (𝒞₁ − 𝒞₂) + 𝓡_D`, `𝒞̂₁ = (𝒞₁ − 1) + ½𝓡_D`,
`𝒞̂₂ = (𝒞₂ − 1) − ½𝓡_D`, `E = (−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`:
* `𝒞̂₁ = E + ½D̂` and `𝒞̂₂ = E − ½D̂`;
* the non-holomorphic parts of `𝒞̂₁`, `𝒞̂₂` over `𝒞₁ − ½`, `𝒞₂ − 3/2` are `±½(𝓡_D − 1)`, with
  `𝓡_D − 1 = −3√2∫₀^∞ g(−τ̄ + is)/√(2y + s) ds` (shadows `±½g`, up to the normalisation of the
  Eichler integral in the text);
* `D̂(τ + 1) = D̂(τ)`, `𝒞̂₁(τ + 1) = 𝒞̂₁(τ)`, `𝒞̂₂(τ + 1) = 𝒞̂₂(τ)`;
* `D̂(τ) = −2i(−2iτ)^{−1/2}(e^{2πi/(9τ)−2πi/3}μ̂(1/(3τ), ½; −1/(2τ))
  − e^{πi/(18τ)−πi/3}μ̂(1/(6τ), ½; −1/(2τ)))` (Zwegers' Theorem 1.11 at `2τ`).

Scope: the text gives no group or multiplier. Formalised are the completion, the `T`-law and
the Fricke-type `S`-law of `D̂` into the completed Appell functions `μ̂(·, ½; −1/(2τ))`, with the
shadow as Eichler integral of `g`. Not formalised: the modularity of the eta quotient `E` (so the
`S`-law of `𝒞̂ⱼ` itself), the closure of `D̂` and its `S`-images into a vector-valued form on a
congruence subgroup, the modularity of `g`, and the identification `ξ_{1/2}𝒞̂ⱼ = ∓c·g`.
[formalises: v288 Lemma P409 (3, Consequently: completed T and S laws of D̂, shadows)] -/
theorem n77_ad3_lemmaP409_three_consequently {τ : ℂ} (hτ : 0 < τ.im) :
    n77_ad3_C1hat τ = n77_ad3_E (cexp (2 * π * I * τ)) + n77_ad3_Dhat τ / 2 ∧
    n77_ad3_C2hat τ = n77_ad3_E (cexp (2 * π * I * τ)) - n77_ad3_Dhat τ / 2 ∧
    n77_ad3_C1hat τ - (n77_ad1_C1 (cexp (2 * π * I * τ)) - 1 / 2) = (n77_ad2_RD τ - 1) / 2 ∧
    n77_ad3_C2hat τ - (n77_ad1_C2 (cexp (2 * π * I * τ)) - 3 / 2) = -((n77_ad2_RD τ - 1) / 2) ∧
    n77_ad2_RD τ - 1 = -3 * ((√2 : ℝ) : ℂ) * ∫ s in Ioi (0 : ℝ),
      n77_ad2_g (-(starRingEnd ℂ) τ + I * s) / ((√(2 * τ.im + s) : ℝ) : ℂ) ∧
    n77_ad3_Dhat (τ + 1) = n77_ad3_Dhat τ ∧
    n77_ad3_C1hat (τ + 1) = n77_ad3_C1hat τ ∧ n77_ad3_C2hat (τ + 1) = n77_ad3_C2hat τ ∧
    n77_ad3_Dhat τ = -2 * I / (-I * (2 * τ)) ^ (1 / 2 : ℂ) *
      (cexp (2 * π * I / (9 * τ) - 2 * π * I / 3) * zwMuHat (1 / (3 * τ)) (1 / 2) (-1 / (2 * τ)) -
        cexp (π * I / (18 * τ) - π * I / 3) * zwMuHat (1 / (6 * τ)) (1 / 2) (-1 / (2 * τ))) := by
  set q := cexp (2 * π * I * τ) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    rw [hq, norm_exp]
    have : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_re, mul_im]
    rw [this, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hsum := ((n77_ad1_lemmaP409_two hq0 hq1).2 _ n77_ad2_omega_root).2.2
  refine ⟨?_, ?_, ?_, ?_, n77_ad2_RD_eichler hτ, n77_ad3_Dhat_T hτ, ?_, ?_, n77_ad3_Dhat_S hτ⟩
  · rw [n77_ad3_C1hat, n77_ad3_Dhat, n77_ad3_E]; linear_combination hsum / 2
  · rw [n77_ad3_C2hat, n77_ad3_Dhat, n77_ad3_E]; linear_combination hsum / 2
  · rw [n77_ad3_C1hat]; ring
  · rw [n77_ad3_C2hat]; ring
  · rw [n77_ad3_C1hat, n77_ad3_C1hat, n77_ad3_q_T, n77_ad3_RD_T hτ]
  · rw [n77_ad3_C2hat, n77_ad3_C2hat, n77_ad3_q_T, n77_ad3_RD_T hτ]

end MockTheta.N77
