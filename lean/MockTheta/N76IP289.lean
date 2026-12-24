module

public import MockTheta.N76IP289a
import Mathlib.Tactic

/-!
# v227 Lemma P289 (whole): parts (a), (b), (c) combined

`n76_P289a` (part (a), `MockTheta.N76IP289a`), `n76_P289b` (part (b)) and `n76_P289c` (part (c)),
and the product formula of part (b) for the filled-in `𝔑` (`n76_Nt`) on all of `S_φ`
(`n76_ia_Nt_S`), which removes the restriction `(z; Q)_∞ ≠ 0` of `n76_P289b`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-- The product formula of Lemma P289 (b) for the filled-in `𝔑` on the whole strip `S_φ`. -/
lemma n76_ia_Nt_S {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ2 : φ < π / 2) {u : ℂ}
    (hu : u + π / 2 ∈ n76_Sphi φ) :
    n76_Nt (ρ * cexp (φ * I)) u = cexp (I * u / 2) * n76_sq (u + π / 2) *
      n48_fB (ρ * cexp (φ * I)) φ (u + π / 2) * cexp (n69_f_Psi u / (ρ * cexp (φ * I))) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  exact n76_gc_FG hρ hφ0 hφ2 rfl (n76_ia_Nt_diffOn hρ hφ0 hφ2)
    (fun v hv ↦ ((n76_P289a hτr).2.2.2 v hv).1) u hu

/-- **Lemma P289** of v227 (all parts): for `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `0 < φ < π/2`:
(a) `𝔐`, `𝔑` are meromorphic with simple poles exactly at `û = 2πk − 2jτi`, `k ≥ 1`, `j ≥ 0`,
which lie on `L₁` or to its right (`A(û) ≥ 2π`), all other singularities removable;
(b) the analytic continuations to `S_φ` and the product formula there (also for the filled-in
`𝔑` without the condition `(z; Q)_∞ ≠ 0`); (c) the bounds on `ℒ′`.

Scope: as in `n76_P289a`, `n76_P289b`, `n76_P289c`; `|τ| ≤ 1/2` is assumed throughout (the text
needs it in (c) only; (a), (b) hold without it, see the part theorems).

[formalises: v227 Lemma P289 (for |τ| ≤ 1/2 in all parts)] -/
theorem n76_P289 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    ((∀ u : ℂ, MeromorphicAt (n76_N (ρ * cexp (φ * I))) u ∧
      MeromorphicAt (n76_M (ρ * cexp (φ * I))) u) ∧
    (∀ u : ℂ, n76_ia_pole (ρ * cexp (φ * I)) u →
      meromorphicOrderAt (n76_N (ρ * cexp (φ * I))) u = -1 ∧
      meromorphicOrderAt (n76_M (ρ * cexp (φ * I))) u = -1 ∧
      2 * π ≤ n52_rot_A φ (u + π / 2)) ∧
    (∀ u : ℂ, ¬ n76_ia_pole (ρ * cexp (φ * I)) u →
      AnalyticAt ℂ (n76_Nt (ρ * cexp (φ * I))) u ∧ AnalyticAt ℂ (n76_Mt (ρ * cexp (φ * I))) u ∧
      0 ≤ meromorphicOrderAt (n76_N (ρ * cexp (φ * I))) u ∧
      0 ≤ meromorphicOrderAt (n76_M (ρ * cexp (φ * I))) u) ∧
    (∀ u : ℂ, qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      n76_Nt (ρ * cexp (φ * I)) u = n76_N (ρ * cexp (φ * I)) u ∧
      n76_Mt (ρ * cexp (φ * I)) u = n76_M (ρ * cexp (φ * I)) u)) ∧
    ((DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) φ) (n76_Sphi φ) ∧
     DifferentiableOn ℂ n69_f_L (n76_Sphi φ) ∧ DifferentiableOn ℂ n76_sq (n76_Sphi φ) ∧
     (∀ w ∈ n52_rot_Dphi φ,
       n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)) ∧
     (∀ w ∈ n76_Sphi φ, 0 ≤ w.im →
       n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)) ∧
     (∀ w : ℂ, w.im < 0 →
       n69_f_L w = -Li2c (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2 ∧
       n76_sq w = cexp (-(I * (w - π)) / 2) * (1 - cexp (-(I * w))) ^ (-1 / 2 : ℂ)) ∧
     (∀ w ∈ n76_Sphi φ,
       qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) w 0)
           (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
         qPochhammerInf (cexp (I * w)) (cexp (-2 * (ρ * cexp (φ * I)))) * n76_sq w *
           cexp (n69_f_L w / (2 * (ρ * cexp (φ * I)))) * n48_fB (ρ * cexp (φ * I)) φ w) ∧
     (∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ →
       qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
       n76_N (ρ * cexp (φ * I)) u = cexp (I * u / 2) * n76_sq (u + π / 2) *
         n48_fB (ρ * cexp (φ * I)) φ (u + π / 2) * cexp (n69_f_Psi u / (ρ * cexp (φ * I)))) ∧
     (∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ →
       HasDerivAt n69_f_Psi (n69_f_dPsi (u + π / 2)) u ∧
       HasDerivAt (fun v ↦ n69_f_dPsi (v + π / 2))
         (-1 / 2 - 1 / 2 * (1 - cexp (I * (u + π / 2)))⁻¹) u)) ∧
    (∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ →
      n76_Nt (ρ * cexp (φ * I)) u = cexp (I * u / 2) * n76_sq (u + π / 2) *
        n48_fB (ρ * cexp (φ * I)) φ (u + π / 2) * cexp (n69_f_Psi u / (ρ * cexp (φ * I))))) ∧
    (∀ ℓ₀ : ℝ, 0 < ℓ₀ → ℓ₀ ≤ π / 3 * Real.sin φ → ∀ l : ℝ,
      ‖n48_fB (ρ * cexp (φ * I)) φ (5 * π / 3 + l * cexp (φ * I)) - 1‖ ≤ n76_Cl ℓ₀ * ρ ∧
      ‖cexp (I * ((5 * π / 3 + l * cexp (φ * I)) - π / 2) / 2) *
        n76_sq (5 * π / 3 + l * cexp (φ * I))‖ ≤ n76_Cl ℓ₀) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  obtain ⟨a1, a2, a3, a4⟩ := n76_P289a hτr
  refine ⟨⟨a1, fun u hu ↦ ⟨(a2 u hu).1, (a2 u hu).2, n76_ia_A_ge hρ hφ0 hφ1 hu⟩, a3, a4⟩,
    ⟨n76_P289b hρ hφ0 hφ1, fun u hu ↦ n76_ia_Nt_S hρ hφ0 hφ1 hu⟩,
    fun ℓ₀ h1 h2 l ↦ n76_P289c hρ hρ2 hφ0 hφ1 h1 h2 l⟩

end MockTheta.N76
