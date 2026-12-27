module

public import MockTheta.N77AF5P413b
public import MockTheta.N77AA1P400a
public import MockTheta.N77AA1P400b
import Mathlib.Tactic

/-!
# Whole tags for v290 Lemma P413 and v284 Lemma P400

* `n77_ak1_P413`: v290 Lemma P413 = parts (1) (`n77_af5_P413_one`) and (2) (`n77_af5_P413_two`).
* `n77_ak1_P400`: v284 Lemma P400 = parts (a) (`n77_aa1_P400a`) and (b) (`n77_aa1_P400b`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10 MockTheta.N44 MockTheta.N74
open MockTheta.V210 MockTheta.N48 MockTheta.N69 MockTheta.N76

/-- **Lemma P413** of v290 (uniform Gevrey-1 Laplace lemma on tilted lines and exact
coefficients of `K₋`): on every descent patch, `F₊ = I₊/((2/√3)^{1/2}e^{iV/(2τ)})` and
`F₋ = I₋/((2/√3)^{1/2}e^{−iV/(2τ)})` have uniform Gevrey-1 expansions, with coefficients
independent of the patch along common directions (part (1)); the coefficients are `β_j` for `F₊`
on sectors meeting `[π/12, π/2)` and `conj β_j` for `F₋` on sectors meeting `(−π/2, −π/12]`,
with `β₀ = 1` (part (2)).

Scope: the conjunction of `n77_af5_P413_one` and `n77_af5_P413_two`, with their scopes (the patch
hypothesis includes `cos(2θ − φ) > 0`; for `σ = +` the direction lies in `[π/12, π/2)`, for
`σ = −` one direction in `(−π/2, −π/12]` replaces the text's covering of `±30°`).
[formalises: v290 Lemma P413] -/
theorem n77_ak1_P413 :
    ((∀ θ φ₁ φ₂ κ : ℝ, n77_af5_Patch n77_af5_hp θ φ₁ φ₂ κ →
      ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ) ∧
    (∀ θ φ₁ φ₂ κ : ℝ, n77_af5_Patch n77_af5_hm θ φ₁ φ₂ κ →
      ∃ γ : ℕ → ℂ, n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ) ∧
    ∀ (F : ℂ → ℂ) (γ γ' : ℕ → ℂ) (φ₁ φ₂ ψ₁ ψ₂ φ : ℝ), n77_af3_Gev φ₁ φ₂ F γ →
      n77_af3_Gev ψ₁ ψ₂ F γ' → φ ∈ Icc φ₁ φ₂ → φ ∈ Icc ψ₁ ψ₂ → -(π / 2) < φ →
      φ < 3 * π / 2 → γ = γ') ∧
    ((∀ (φ₁ φ₂ φ : ℝ) (γ : ℕ → ℂ), n77_af3_Gev φ₁ φ₂ n77_af3_Fp γ → φ ∈ Icc φ₁ φ₂ →
      π / 12 ≤ φ → φ < π / 2 → γ = V190.bP) ∧
    (∀ (φ₁ φ₂ ψ : ℝ) (γ : ℕ → ℂ), n77_af3_Gev φ₁ φ₂ n77_af3_Fm γ → ψ ∈ Icc φ₁ φ₂ →
      -(π / 2) < ψ → ψ ≤ -(π / 12) → γ = starRingEnd ℂ ∘ V190.bP) ∧
    V190.bP 0 = 1) :=
  ⟨n77_af5_P413_one, n77_af5_P413_two⟩

/-- **Lemma P400** of v284: (a) the bilateral 3-integral summation formula on a horizontal strip;
(b) global concavity `∂²_s Re V_α(s + iy) ≤ −(3/2 − √3/3) < −3/4` on `ℝ × [−2π/3, 2π/3]`,
the saddle bounds `|y*(α)| ≤ 2π/3`, `X*(±½) = ±2πi/3`, `V_{±1/2}(X*(±½)) = −π²/3 ± iCl₂(π/3)`,
and `Re V_α(s + iy*) ≤ Φ*(|α|) − (3/8)(s − s*)²`.

Scope: the conjunction of `n77_aa1_P400a` and `n77_aa1_P400b`, with their scopes (in (a) `η₀` may
be any height in `[−η, η]`; in (b) `X*(α)` is the critical point `n77_aa1_Xs α`, its uniqueness in
the strip is not restated).
[formalises: v284 Lemma P400] -/
theorem n77_ak1_P400 :
    (∀ {f : ℂ → ℂ} {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ f U →
      ∀ {η C : ℝ}, (∀ x : ℂ, |x.im| ≤ η → x ∈ U) →
      (∀ x : ℂ, |x.im| ≤ η → ‖f x‖ ≤ C / (1 + x.re ^ 2)) →
      ∀ {η₀ ηp ηm : ℝ}, 0 < ηp → ηp ≤ η → 0 < ηm → ηm ≤ η → -η ≤ η₀ → η₀ ≤ η →
      HasSum (fun j : ℤ ↦ f j)
        ((∫ x : ℝ, f ((x : ℂ) + η₀ * I)) +
          (∫ x : ℝ, f ((x : ℂ) + ηp * I) * (cexp (2 * π * I * ((x : ℂ) + ηp * I)) /
            (1 - cexp (2 * π * I * ((x : ℂ) + ηp * I))))) +
          ∫ x : ℝ, f ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I) *
            (cexp (-(2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I))) /
              (1 - cexp (-(2 * π * I * ((x : ℂ) + ((-ηm : ℝ) : ℂ) * I))))))) ∧
    ((∀ α s y : ℝ, |y| ≤ 2 * π / 3 →
      HasDerivAt (fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
        ((2 * π * I * α + z8_U1 ((s : ℂ) + y * I)).re) s ∧
      HasDerivAt (fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
        (-(2 + 3 * Real.exp s * Real.cos y + Real.exp s ^ 2) /
          (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2)) s ∧
      -(2 + 3 * Real.exp s * Real.cos y + Real.exp s ^ 2) /
          (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2) ≤ -(3 / 2 - √3 / 3)) ∧
    -(3 / 2 - √3 / 3) < -(3 / 4) ∧
    (∀ α : ℝ, |α| ≤ 1 / 2 →
      HasDerivAt (z10_V α) 0 (n77_aa1_Xs α) ∧ |(n77_aa1_Xs α).im| ≤ 2 * π / 3 ∧
      (z10_V α (n77_aa1_Xs α)).re = n44_Phi |α| ∧
      ∀ s : ℝ, (z10_V α ((s : ℂ) + (n77_aa1_Xs α).im * I)).re ≤
        n44_Phi |α| - 3 / 8 * (s - (n77_aa1_Xs α).re) ^ 2) ∧
    n77_aa1_Xs (1 / 2) = 2 * π * I / 3 ∧ n77_aa1_Xs (-(1 / 2)) = -(2 * π * I / 3) ∧
    z10_V (1 / 2) (n77_aa1_Xs (1 / 2)) = -((π : ℂ) ^ 2 / 3) + Cl2 (π / 3) * I ∧
    z10_V (-(1 / 2)) (n77_aa1_Xs (-(1 / 2))) = -((π : ℂ) ^ 2 / 3) - Cl2 (π / 3) * I) :=
  ⟨fun {_ _} hU hf {_ _} hS hb {_ _ _} hp hp' hm hm' h0 h0' ↦
    n77_aa1_P400a hU hf hS hb hp hp' hm hm' h0 h0',
    n77_aa1_P400b⟩

end MockTheta.N77
