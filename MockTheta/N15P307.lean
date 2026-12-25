module

public import QSeries.Modular.RogersRamanujanMod5
import Mathlib.Tactic

/-!
# v233 Lemma P307: the Rogers–Ramanujan representation `ϱ` of `SL₂(ℤ)`

`ϱ` is `QSeries.Modular.rrRho : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ`, the homomorphism with
`(g(γz), h(γz)) = ϱ(γ)(g(z), h(z))` for the Rogers–Ramanujan functions `g = q^{−1/60}G`,
`h = q^{11/60}H` (`QSeries.Modular.rrW_smul`); `𝒮 = ϱ(S)` is `rrS`, `ϱ(T)` is `rrRhoT`.

* `n15_p307_a`: `𝒮² = 1`, `(𝒮ϱ(T))³ = 1`, and `ϱ` is the homomorphism of `PSL₂(ℤ)` with these
  values at `S`, `T`;
* `n15_p307_b`: `ϱ(T)⁵ = e(−1/12)`, and modulo scalars `ϱ` factors through `PSL₂(𝔽₅)`;
* `n15_p307_c`: the entries of `ϱ(γ)` by the lower row of `γ` modulo `5`;
* `n15_p307`: the whole lemma.

The proofs are in `QSeries/Modular/RogersRamanujanRep.lean` (the construction, from the two
laws and the linear independence of `g`, `h`), `QSeries/Modular/IcosahedralWord.lean` (the
normal form modulo `5` along a word in `S`, `T`) and `QSeries/Modular/RogersRamanujanMod5.lean`.
-/

@[expose] public section

open Complex Matrix ModularGroup QSeries.Modular
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N15

/-- `𝒮 = (2/√5)(s₂, s₁; s₁, −s₂)` with `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`. -/
lemma n15_rrS_val : (rrS : Matrix (Fin 2) (Fin 2) ℂ) =
    !![((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ), ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ);
      ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ), -((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ)] := by
  rw [← rrCosA_eq, ← rrCosB_eq]
  rfl

/-- **Lemma P307 (a)** (v233): for `ϱ(T) = diag(e(−1/60), e(11/60))` and
`ϱ(S) = 𝒮 = (2/√5)(s₂, s₁; s₁, −s₂)`, `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`: `𝒮² = 1` and
`(𝒮ϱ(T))³ = 1`, and `ϱ` extends to a homomorphism of `PSL₂(ℤ)` into the unitary `2 × 2`
matrices.

Scope: `ϱ` is `QSeries.Modular.rrRho`, a homomorphism `SL₂(ℤ) → U(2)` with `ϱ(−γ) = ϱ(γ)` (so
a homomorphism of `PSL₂(ℤ)`; it is an honest homomorphism into `U(2)`, which is more than one
modulo `±1`), with the stated values at `S`, `T`, and it is the only homomorphism with these
values. It is not obtained from the presentation `⟨S, T | S², (ST)³⟩` of `PSL₂(ℤ)`: `ϱ(γ)` is
the matrix with `(g(γz), h(γz)) = ϱ(γ)(g(z), h(z))` for the Rogers–Ramanujan functions
(`QSeries.Modular.rrW_smul`), and the two relations follow from that.

[formalises: v233 Lemma P307 (a)] -/
theorem n15_p307_a :
    ((rrS : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ), ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ);
        ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ), -((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ)] ∧
      (rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) =
        !![cexp (-(2 * π * I / 60)), 0; 0, cexp (2 * π * I * 11 / 60)]) ∧
    (rrS * rrS = 1 ∧ (rrS * rrRhoT) ^ 3 = 1) ∧
    (rrRho S = rrS ∧ rrRho T = rrRhoT ∧ (∀ γ : SL(2, ℤ), rrRho (-γ) = rrRho γ) ∧
      ∀ ϱ : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ, ϱ S = rrS → ϱ T = rrRhoT → ϱ = rrRho) :=
  ⟨⟨n15_rrS_val, rfl⟩, ⟨rrS_mul_self, rrS_mul_rrRhoT_pow_three⟩,
    rrRho_S, rrRho_T, rrRho_neg, rrRho_unique⟩

/-- **Lemma P307 (b)** (v233): `ϱ(T)⁵ = e(−1/12)·1`; so modulo scalars `ϱ` kills `T⁵`, and it
factors through the reduction `PSL₂(ℤ) → PSL₂(𝔽₅)`.

Scope: the factorisation is stated as: if `γ ≡ γ'` or `γ ≡ −γ' (mod 5)` entrywise, then
`ϱ(γ) = u·ϱ(γ')` with `|u| = 1`. The classical facts quoted in the text as the reason (the
triangle group `(2, 3, 5)` has order `60`, the reduction is onto `PSL₂(𝔽₅)`) are not used and
not formalised: the proof carries a normal form modulo `5` along a word in `S`, `T`
(`QSeries.Modular.IcoRel.map_eq_eval`), from `𝒮² = (𝒮ϱ(T))³ = 1`, `ϱ(T)⁵ ∼ 1` and
`𝒮ϱ(T)²𝒮 ∼ ϱ(T)²𝒮Eϱ(T)²`, `E = (0, 1; −1, 0)`.

[formalises: v233 Lemma P307 (b)] -/
theorem n15_p307_b :
    ((rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) ^ 5 =
        cexp (-(2 * π * I / 12)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (rrRho (T ^ 5) : Matrix (Fin 2) (Fin 2) ℂ) =
        cexp (-(2 * π * I / 12)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ∀ γ γ' : SL(2, ℤ),
      ((∀ i j, γ i j ≡ γ' i j [ZMOD 5]) ∨ (∀ i j, γ i j ≡ -γ' i j [ZMOD 5])) →
      ∃ u : ℂ, ‖u‖ = 1 ∧ (rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) =
        u • (rrRho γ' : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨rrRhoTMat_pow_five, ?_⟩, fun γ γ' h ↦ rrRho_congr h⟩
  rw [map_pow, rrRho_T, SubmonoidClass.coe_pow]
  exact rrRhoTMat_pow_five

/-- **Lemma P307 (c)** (v233): let `γ = (a b; c d) ∈ SL₂(ℤ)`. If `5 ∣ c`: `ϱ(γ)` is diagonal
for `d ≡ ±1 (mod 5)` and antidiagonal for `d ≡ ±2 (mod 5)`. If `5 ∤ c`:
`|ϱ(γ)₁₁| = |ϱ(γ)₂₂| = (2/√5)s₂` and `|ϱ(γ)₂₁| = |ϱ(γ)₁₂| = (2/√5)s₁` for `c ≡ ±1 (mod 5)`, and
the two values exchanged for `c ≡ ±2 (mod 5)`; `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`.

Scope: the indices of the text are `1, 2`, those of Lean `0, 1`. In the two cases with `5 ∣ c`
the absolute values `1` of the two nonzero entries are included.

[formalises: v233 Lemma P307 (c)] -/
theorem n15_p307_c (γ : SL(2, ℤ)) :
    ((5 : ℤ) ∣ γ 1 0 →
      (γ 1 1 % 5 = 1 ∨ γ 1 1 % 5 = 4 → rrRho γ 0 1 = 0 ∧ rrRho γ 1 0 = 0 ∧
        ‖rrRho γ 0 0‖ = 1 ∧ ‖rrRho γ 1 1‖ = 1) ∧
      (γ 1 1 % 5 = 2 ∨ γ 1 1 % 5 = 3 → rrRho γ 0 0 = 0 ∧ rrRho γ 1 1 = 0 ∧
        ‖rrRho γ 0 1‖ = 1 ∧ ‖rrRho γ 1 0‖ = 1)) ∧
    (γ 1 0 % 5 = 1 ∨ γ 1 0 % 5 = 4 →
      ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
      ‖rrRho γ 1 1‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
      ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (π / 5) ∧
      ‖rrRho γ 0 1‖ = 2 / √5 * Real.sin (π / 5)) ∧
    (γ 1 0 % 5 = 2 ∨ γ 1 0 % 5 = 3 →
      ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (π / 5) ∧
      ‖rrRho γ 1 1‖ = 2 / √5 * Real.sin (π / 5) ∧
      ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
      ‖rrRho γ 0 1‖ = 2 / √5 * Real.sin (2 * π / 5)) := by
  obtain ⟨h0, h1, h2⟩ := rrRho_entries γ
  rw [← rrCosA_eq, ← rrCosB_eq]
  exact ⟨fun hc ↦ h0 (Int.emod_eq_zero_of_dvd hc), h1, h2⟩

/-- **Lemma P307** (v233), (a)–(c): the statements of `n15_p307_a`, `n15_p307_b`,
`n15_p307_c` for the Rogers–Ramanujan representation `ϱ` with
`ϱ(T) = diag(e(−1/60), e(11/60))`, `ϱ(S) = 𝒮 = (2/√5)(s₂, s₁; s₁, −s₂)`.

Scope: as in `n15_p307_a`, `n15_p307_b`, `n15_p307_c`: `ϱ` is `QSeries.Modular.rrRho`, an
honest homomorphism `SL₂(ℤ) → U(2)` with `ϱ(−γ) = ϱ(γ)`, constructed from the transformation
laws of the Rogers–Ramanujan functions and not from the presentation of `PSL₂(ℤ)`; the
factorisation through `PSL₂(𝔽₅)` is: `γ ≡ ±γ' (mod 5)` gives `ϱ(γ) = u·ϱ(γ')`, `|u| = 1`; the
classical facts on the triangle group `(2, 3, 5)` quoted in (b) are not used.

[formalises: v233 Lemma P307] -/
theorem n15_p307 :
    (((rrS : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ), ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ);
        ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ), -((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ)] ∧
      (rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) =
        !![cexp (-(2 * π * I / 60)), 0; 0, cexp (2 * π * I * 11 / 60)]) ∧
    (rrS * rrS = 1 ∧ (rrS * rrRhoT) ^ 3 = 1) ∧
    (rrRho S = rrS ∧ rrRho T = rrRhoT ∧ (∀ γ : SL(2, ℤ), rrRho (-γ) = rrRho γ) ∧
      ∀ ϱ : SL(2, ℤ) →* unitaryGroup (Fin 2) ℂ, ϱ S = rrS → ϱ T = rrRhoT → ϱ = rrRho)) ∧
    (((rrRhoT : Matrix (Fin 2) (Fin 2) ℂ) ^ 5 =
        cexp (-(2 * π * I / 12)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (rrRho (T ^ 5) : Matrix (Fin 2) (Fin 2) ℂ) =
        cexp (-(2 * π * I / 12)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ∀ γ γ' : SL(2, ℤ),
      ((∀ i j, γ i j ≡ γ' i j [ZMOD 5]) ∨ (∀ i j, γ i j ≡ -γ' i j [ZMOD 5])) →
      ∃ u : ℂ, ‖u‖ = 1 ∧ (rrRho γ : Matrix (Fin 2) (Fin 2) ℂ) =
        u • (rrRho γ' : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ∀ γ : SL(2, ℤ),
      ((5 : ℤ) ∣ γ 1 0 →
        (γ 1 1 % 5 = 1 ∨ γ 1 1 % 5 = 4 → rrRho γ 0 1 = 0 ∧ rrRho γ 1 0 = 0 ∧
          ‖rrRho γ 0 0‖ = 1 ∧ ‖rrRho γ 1 1‖ = 1) ∧
        (γ 1 1 % 5 = 2 ∨ γ 1 1 % 5 = 3 → rrRho γ 0 0 = 0 ∧ rrRho γ 1 1 = 0 ∧
          ‖rrRho γ 0 1‖ = 1 ∧ ‖rrRho γ 1 0‖ = 1)) ∧
      (γ 1 0 % 5 = 1 ∨ γ 1 0 % 5 = 4 →
        ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
        ‖rrRho γ 1 1‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
        ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (π / 5) ∧
        ‖rrRho γ 0 1‖ = 2 / √5 * Real.sin (π / 5)) ∧
      (γ 1 0 % 5 = 2 ∨ γ 1 0 % 5 = 3 →
        ‖rrRho γ 0 0‖ = 2 / √5 * Real.sin (π / 5) ∧
        ‖rrRho γ 1 1‖ = 2 / √5 * Real.sin (π / 5) ∧
        ‖rrRho γ 1 0‖ = 2 / √5 * Real.sin (2 * π / 5) ∧
        ‖rrRho γ 0 1‖ = 2 / √5 * Real.sin (2 * π / 5)) :=
  ⟨n15_p307_a, n15_p307_b, n15_p307_c⟩

end MockTheta.N15
