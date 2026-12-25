module

public import MockTheta.N77DP298
public import MockTheta.N77DField
public import MockTheta.N77DExist
import Mathlib.Tactic

/-!
# v230 Lemma P298 (a) in general, and the whole lemma

`n77_lemP298_a`: `ϱ_j ∈ ℚ[y, (1 + y/2)^{−1}]`, `ϱ₀ = 1`, and `T_j = ϱ_j(y*)` for every saddle,
branch, `ℓ`, `c` and choice of `𝗌`. `n77_lemP298`: (a), (b), (c) together.
-/

@[expose] public section

open Complex Filter Topology Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76

/-- **Lemma P298 (a)** of v230: there are `ϱ_j ∈ 𝕂 = ℚ[y, (1 + y/2)^{−1}]`, `ϱ₀ = 1`, depending
only on `j`, with `T_j = 𝔟*_jΓ(j + ½)/(𝔟*_0Γ(½)) = ϱ_j(y*)` in every setting.

Scope: a setting is a phase `𝚽` and amplitude `𝐀` near `û*` given by the equations every
branch satisfies, `𝚽′(û*) = 0`, `𝚽″ = −1 − y/2`, `𝐀′ = (i/2)(1 + y)𝐀`, `𝐀(û*) ≠ 0`
(`n77_Sad`, `y = e^{iû}/(1 − e^{iû})`), and any `u` analytic at `0` with `u(0) = û*` and
`𝚽(u(𝗌)) = 𝚽(û*) − 𝗌²/2`; `𝔟*` is `n77_bB 𝐀 u` (`E` of Lemma P239 of v210), `ϱ_j = n76_rho · j`,
and `ϱ_j ∈ 𝕂` means `ϱ_j(y) = P_j(y, (1 + y/2)^{−1})` with `P_j ∈ ℚ[Y₀, Y₁]` for all `y`.
Such a setting exists at every `û*` with `e^{iû*} ≠ 1`, `1 + y*/2 ≠ 0` (`n77_sad_exists`,
last clause); the branches of `Li₂(e^{iû})`, `(1 − e^{iû})^{−1/2}` on `D` are not named.

[formalises: v230 Lemma P298 (a)] -/
theorem n77_lemP298_a :
    (∀ j, ∃ P : MvPolynomial (Fin 2) ℚ,
      ∀ y : ℂ, n76_rho y j = MvPolynomial.aeval ![y, (1 + y / 2)⁻¹] P) ∧
    (∀ y, n76_rho y 0 = 1) ∧
    (∀ {Φ Φ1 A U : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ}, n77_Sad Φ Φ1 A u0 V → AnalyticAt ℂ U 0 →
      U 0 = u0 → (∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2) →
        ∀ j, n77_T A U j = n76_rho (n77_y u0) j) ∧
    ∀ u0 : ℂ, cexp (I * u0) ≠ 1 → 1 + n77_y u0 / 2 ≠ 0 →
      ∃ (Φ Φ1 A U : ℂ → ℂ) (V : Set ℂ), n77_Sad Φ Φ1 A u0 V ∧ AnalyticAt ℂ U 0 ∧ U 0 = u0 ∧
        ∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2 :=
  ⟨n77_rho_mem, n76_rho_zero, fun h hU hU0 hΦU j ↦ n77_T_eq_rho h hU hU0 hΦU j,
    fun _ hz hβ ↦ n77_sad_exists hz hβ⟩

/-- **Lemma P298** of v230: (a) as in `n77_lemP298_a`; (b) `e^{τ/8}Σϱ_j(y)τ^j = Σc_j(y)τ^j`
(for every `y`, in particular `y = φ` and `y = −1/φ`); (c)
`Σϱ_j(−1/φ)τ^j = e^{−τ/4}Σϱ_j(φ)(−τ)^j`.

Scope: (a) as in `n77_lemP298_a`; (b), (c) as formal power series over `ℂ`, as in
`n76_lemP298_b`, `n76_lemP298_c`.

[formalises: v230 Lemma P298] -/
theorem n77_lemP298 :
    ((∀ j, ∃ P : MvPolynomial (Fin 2) ℚ,
      ∀ y : ℂ, n76_rho y j = MvPolynomial.aeval ![y, (1 + y / 2)⁻¹] P) ∧
    (∀ y, n76_rho y 0 = 1) ∧
    (∀ {Φ Φ1 A U : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ}, n77_Sad Φ Φ1 A u0 V → AnalyticAt ℂ U 0 →
      U 0 = u0 → (∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2) →
        ∀ j, n77_T A U j = n76_rho (n77_y u0) j) ∧
    ∀ u0 : ℂ, cexp (I * u0) ≠ 1 → 1 + n77_y u0 / 2 ≠ 0 →
      ∃ (Φ Φ1 A U : ℂ → ℂ) (V : Set ℂ), n77_Sad Φ Φ1 A u0 V ∧ AnalyticAt ℂ U 0 ∧ U 0 = u0 ∧
        ∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2) ∧
    (∀ y : ℂ, n76_eS (1 / 8) * n76_rhoSer y = n76_cSer y) ∧
    n76_rhoSer (-1 / goldenRatio) = n76_eS (-1 / 4) * PowerSeries.rescale (-1 : ℂ)
      (n76_rhoSer goldenRatio) :=
  ⟨n77_lemP298_a, fun y ↦ (n76_lemP298_b y).1, n76_lemP298_c⟩

end MockTheta.N77
