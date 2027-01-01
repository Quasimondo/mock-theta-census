module

public import QSeries.Modular.EtaTransform
import Mathlib.Tactic

/-!
# `η(Mτ)` under `Γ₀(M)`

For `M ≥ 1` and `γ = (a b; c d) ∈ SL₂(ℤ)` with `M ∣ c` there is `κ` with `κ²⁴ = 1` and
`η(M·γτ) = κ (cτ + d)^{1/2} η(Mτ)` on `ℍ` (principal branch), from `eta_transform` applied to
`(a Mb; c/M d)` (`eta_mul_transform`).
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `(a Mb; c' d) ∈ SL₂(ℤ)` for `γ = (a b; Mc' d)`. -/
def sl2Scale (γ : SL(2, ℤ)) (M c' : ℤ) (hc : γ 1 0 = M * c') : SL(2, ℤ) :=
  ⟨!![γ 0 0, M * γ 0 1; c', γ 1 1], by
    rw [Matrix.det_fin_two_of]; have := det_entries γ; rw [hc] at this; linarith⟩

/-- **`η(Mτ)` on `Γ₀(M)`**: for `M ∣ c`, `η(M·γτ) = κ (cτ + d)^{1/2} η(Mτ)` with `κ²⁴ = 1`. -/
theorem eta_mul_transform {M : ℕ} (hM : 0 < M) (γ : SL(2, ℤ)) (hc : (M : ℤ) ∣ γ 1 0) :
    ∃ κ : ℂ, κ ^ 24 = 1 ∧ ∀ τ : ℂ, 0 < τ.im →
      ModularForm.eta (M * ((γ 0 0 * τ + γ 0 1) / dnm γ τ)) =
        κ * dnm γ τ ^ (1 / 2 : ℂ) * ModularForm.eta (M * τ) := by
  obtain ⟨c', hc'⟩ := hc
  set γ' := sl2Scale γ M c' hc'
  obtain ⟨κ, hκ, h⟩ := eta_transform γ'
  refine ⟨κ, hκ, fun τ hτ ↦ ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMτ : 0 < ((M : ℂ) * τ).im := by
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]; positivity
  have h1 := h ⟨(M : ℂ) * τ, hMτ⟩
  have hd : dnm γ' ((M : ℂ) * τ) = dnm γ τ := by
    simp only [dnm, γ', sl2Scale, hc']
    simp
    ring
  have hdτ : dnm γ τ ≠ 0 := dnm_ne_zero γ ⟨τ, hτ⟩
  have hs : (((γ' • (⟨(M : ℂ) * τ, hMτ⟩ : ℍ)) : ℍ) : ℂ) =
      M * ((γ 0 0 * τ + γ 0 1) / dnm γ τ) := by
    rw [coe_smul_eq]
    change ((γ' 0 0 : ℂ) * (M * τ) + γ' 0 1) / dnm γ' ((M : ℂ) * τ) = _
    rw [hd]
    simp only [γ', sl2Scale]
    simp
    field_simp
  rw [hs] at h1
  rw [h1]
  change κ * dnm γ' ((M : ℂ) * τ) ^ (1 / 2 : ℂ) * _ = _
  rw [hd]

end QSeries.Modular
