module

public import QSeries.Indefinite.ShadowModes
public import QSeries.Indefinite.ThetaLaws
import Mathlib.Tactic

/-!
# The multipliers of the two completed sides agree

Let `L̂ = ½(Û(τ/2) + e(−ε/10)Û((τ + 1)/2))`, `Û = θ₃Θ̂_u`, and `R̂ = θ₄F̂_{u′}` be the completed
sides of v247 Theorem 269 (`QSeries.Indefinite.ShadowCancel`), with the shadow relations
`Θ̂_u − Θ_u = θ₄H_{w₀}` and `F̂_{u′} − F_{u′} = θ₄G_{w₀}`, `10 ∣ w₀² + ε`, `w₀ ∈ {1, 3}`.

**`delta_moebius_of`**: suppose that for some holomorphic `g : ℍ → ℍ` (e.g. a Möbius
transformation) and some holomorphic nowhere vanishing `ψ` the three pieces transform with
constants, `Û(g(τ)/2) = C₁ψ(τ)Û(τ/2)`, `Û((g(τ) + 1)/2) = C₂ψ(τ)Û((τ + 1)/2)`,
`R̂(g(τ)) = C_Rψ(τ)R̂(τ)`, and that `Δ = L̂ − R̂` and the holomorphic parts are holomorphic.
Then `Δ(g(τ)) = C_Rψ(τ)Δ(τ)`.

Indeed `Δ(g(τ))/ψ(τ)` minus a holomorphic function equals
`θ₄(τ)²·(X·H_{w₀}(τ/2) + Y·H_{w₀}((τ + 1)/2))` with `X = (C₁ − C_R)/2`,
`Y = e(−ε/10)(C₂ − C_R)/2` (by `H5_dissect`), so this combination is holomorphic and
`H5_modes_holo` gives `X = Y = 0`. No Gauss sum has to be evaluated.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

lemma Uhat_eq_hol_add {u w0 : ℤ}
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z) {z : ℂ}
    (hz : 0 < z.im) : Uhat u z = Uhol u z + th4 (2 * z) ^ 2 * H5 w0 z := by
  have h := hsh5 z hz
  rw [Uhat, Uhol, ← th3_mul_th4 z hz]
  linear_combination th3 z * h

/-- **The multipliers of `L̂` and `R̂` agree** (holomorphy of `Δ`, `H5_modes_holo`). -/
theorem delta_moebius_of {u ε u' w0 : ℤ} (hw0 : w0 = 1 ∨ w0 = 3) (hdiv : 10 ∣ w0 ^ 2 + ε)
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z)
    (hsh10 : ∀ τ : ℂ, 0 < τ.im → F10hat u' τ - F10hol u' τ = th4 τ * G10 w0 τ)
    {g ψ : ℂ → ℂ} (hg : DifferentiableOn ℂ g {τ : ℂ | 0 < τ.im})
    (hgH : ∀ τ : ℂ, 0 < τ.im → 0 < (g τ).im) (hψ : DifferentiableOn ℂ ψ {τ : ℂ | 0 < τ.im})
    (hψ0 : ∀ τ : ℂ, 0 < τ.im → ψ τ ≠ 0) {C₁ C₂ CR : ℂ}
    (h1 : ∀ τ : ℂ, 0 < τ.im → Uhat u (g τ / 2) = ψ τ * C₁ * Uhat u (τ / 2))
    (h2 : ∀ τ : ℂ, 0 < τ.im → Uhat u ((g τ + 1) / 2) = ψ τ * C₂ * Uhat u ((τ + 1) / 2))
    (h3 : ∀ τ : ℂ, 0 < τ.im → Rhat u' (g τ) = ψ τ * CR * Rhat u' τ)
    (hΔ : DifferentiableOn ℂ (fun τ ↦ Lhat u ε τ - Rhat u' τ) {τ : ℂ | 0 < τ.im})
    (hU1 : DifferentiableOn ℂ (fun τ ↦ Uhol u (τ / 2)) {τ : ℂ | 0 < τ.im})
    (hU2 : DifferentiableOn ℂ (fun τ ↦ Uhol u ((τ + 1) / 2)) {τ : ℂ | 0 < τ.im})
    (hR : DifferentiableOn ℂ (Rhol u') {τ : ℂ | 0 < τ.im}) :
    ∀ τ : ℂ, 0 < τ.im →
      Lhat u ε (g τ) - Rhat u' (g τ) = CR * ψ τ * (Lhat u ε τ - Rhat u' τ) := by
  set e : ℂ := cexp (-(2 * π * I * (ε : ℂ) / 10)) with he
  set H : Set ℂ := {τ : ℂ | 0 < τ.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set X : ℂ := (C₁ - CR) / 2
  set Y : ℂ := e * (C₂ - CR) / 2
  -- the decomposition of `Δ ∘ g`
  have key : ∀ τ : ℂ, 0 < τ.im →
      (Lhat u ε (g τ) - Rhat u' (g τ)) / ψ τ -
        (C₁ / 2 * Uhol u (τ / 2) + e * C₂ / 2 * Uhol u ((τ + 1) / 2) - CR * Rhol u' τ) =
      th4 τ ^ 2 * (X * H5 w0 (τ / 2) + Y * H5 w0 ((τ + 1) / 2)) := by
    intro τ hτ
    have hτ2 : 0 < (τ / 2).im := by simp; linarith
    have hτ2' : 0 < ((τ + 1) / 2).im := by simp; linarith
    have a1 := Uhat_eq_hol_add hsh5 hτ2
    have a2 := Uhat_eq_hol_add hsh5 hτ2'
    rw [show 2 * (τ / 2) = τ by ring] at a1
    rw [show 2 * ((τ + 1) / 2) = τ + 1 by ring, th4_add_one] at a2
    have a3 : Rhat u' τ = Rhol u' τ + th4 τ ^ 2 * G10 w0 τ := by
      rw [Rhat, Rhol]; linear_combination th4 τ * hsh10 τ hτ
    have a4 := H5_dissect hdiv τ hτ
    have hL : Lhat u ε (g τ) - Rhat u' (g τ) =
        ψ τ * (C₁ / 2 * Uhat u (τ / 2) + e * C₂ / 2 * Uhat u ((τ + 1) / 2) - CR * Rhat u' τ) := by
      rw [Lhat, h1 τ hτ, h2 τ hτ, h3 τ hτ]; ring
    rw [hL, mul_div_cancel_left₀ _ (hψ0 τ hτ), a1, a2, a3, ← a4]
    simp only [X, Y]
    ring
  -- the combination of the `H₅` is holomorphic
  have hcomb : DifferentiableOn ℂ (fun τ ↦ X * H5 w0 (τ / 2) + Y * H5 w0 ((τ + 1) / 2)) H := by
    have hth4 : DifferentiableOn ℂ (fun τ ↦ th4 τ ^ 2) H := by
      intro τ hτ
      have : DifferentiableAt ℂ (fun τ ↦ jacobiTheta (2 * τ + 1)) τ := by
        have hτ' : 0 < τ.im := hτ
        have h' : 0 < (2 * τ + 1).im := by simp; linarith
        have hl : DifferentiableAt ℂ (fun τ : ℂ ↦ 2 * τ + 1) τ := by fun_prop
        exact (differentiableAt_jacobiTheta h').comp τ hl
      simp_rw [th4_eq_jacobiTheta]
      exact (this.pow 2).differentiableWithinAt
    have hΔg : DifferentiableOn ℂ (fun τ ↦ Lhat u ε (g τ) - Rhat u' (g τ)) H :=
      hΔ.comp hg fun τ hτ ↦ hgH τ hτ
    have hnum : DifferentiableOn ℂ (fun τ ↦ (Lhat u ε (g τ) - Rhat u' (g τ)) / ψ τ -
        (C₁ / 2 * Uhol u (τ / 2) + e * C₂ / 2 * Uhol u ((τ + 1) / 2) - CR * Rhol u' τ)) H :=
      (hΔg.div hψ hψ0).sub (((hU1.const_mul _).add (hU2.const_mul _)).sub (hR.const_mul _))
    refine (hnum.div hth4 fun τ hτ ↦ pow_ne_zero 2 (th4_ne_zero hτ)).congr fun τ hτ ↦ ?_
    simp only [Pi.div_apply]
    rw [key τ hτ, mul_div_cancel_left₀ _ (pow_ne_zero 2 (th4_ne_zero hτ))]
  obtain ⟨hX, hY⟩ := H5_modes_holo hw0 hcomb
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hC1 : C₁ = CR := by simp only [X] at hX; linear_combination 2 * hX
  have hC2 : C₂ = CR := by
    simp only [Y] at hY
    have : e * (C₂ - CR) = 0 := by linear_combination 2 * hY
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left he0)
  intro τ hτ
  rw [Lhat, Lhat, h1 τ hτ, h2 τ hτ, h3 τ hτ, hC1, hC2]
  ring

end QSeries.Indefinite
