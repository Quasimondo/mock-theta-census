module

public import QSeries.Borel.Sokal
import Mathlib.Tactic

/-!
# The Nevanlinna–Sokal theorem in a family of directions

If `f` has Gevrey-1 asymptotics `|f(x) − Σ_{k<N} cₖxᵏ| ≤ A·σᴺ·N!·|x|ᴺ` on the rotated discs
`e^{iθ}C_R` for every direction `θ` in a set `Θ`, with constants independent of `θ`, then one
function `B` (the Borel transform `Σ cₖζᵏ/k!`) is holomorphic on the union of the rotated strips
`e^{iθ}{dist(ζ, [0, ∞)) < 1/σ}`, `θ ∈ Θ`, is bounded by `K·e^{|ζ|/R}` on the union of the narrower
strips with one constant `K`, and `f = 𝒮_θ B` on every `e^{iθ}C_R` (`nevanlinna_sokal_sector`).
The Borel transforms of the single directions (`nevanlinna_sokal_rotated`) agree on the
intersections of their strips by the identity theorem (the intersections are convex and contain a
disc around `0`, where all are the sum of `Σ cₖζᵏ/k!`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory Topology Metric
open scoped Real

noncomputable section

namespace QSeries.Borel

/-- `e^{−iθ}ξ` lies in the strip of width `ρ` around `[0, ∞)` iff `ξ` lies within `ρ` of a point
`r·e^{iθ}`, `r ≥ 0`, of the ray in direction `θ`. -/
lemma mem_rot_borelStrip_iff (θ ρ : ℝ) (ξ : ℂ) :
    cexp (-(θ * I)) * ξ ∈ borelStrip ρ ↔ ∃ r : ℝ, 0 ≤ r ∧ ‖ξ - r * cexp (θ * I)‖ < ρ := by
  have e : ∀ r : ℝ, cexp (-(θ * I)) * ξ - r = cexp (-(θ * I)) * (ξ - r * cexp (θ * I)) := by
    intro r
    have h := cexp_mul_I_mul_neg θ
    linear_combination (r : ℂ) * h
  simp only [borelStrip, mem_ofPred_eq, e, norm_cexp_neg_mul_I_mul]

lemma isOpen_rot_borelStrip (θ ρ : ℝ) : IsOpen {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} :=
  (isOpen_borelStrip ρ).preimage (continuous_const.mul continuous_id)

lemma convex_rot_borelStrip (θ ρ : ℝ) : Convex ℝ {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
  change cexp (-(θ * I)) * (a • ξ₁ + b • ξ₂) ∈ borelStrip ρ
  rw [show cexp (-(θ * I)) * (a • ξ₁ + b • ξ₂) =
      a • (cexp (-(θ * I)) * ξ₁) + b • (cexp (-(θ * I)) * ξ₂) by
    simp only [Complex.real_smul]; ring]
  exact convex_borelStrip ρ h₁ h₂ ha hb hab

/-- **The Nevanlinna–Sokal theorem in a family of directions** `Θ`: Gevrey-1 asymptotics on all
`e^{iθ}C_R`, `θ ∈ Θ`, with the same `A`, `σ`, `R` give one Borel transform `B`, holomorphic on the
union of the strips `e^{iθ}{dist(ζ, [0, ∞)) < 1/σ}`, with `B(ζ) = Σ cₖζᵏ/k!` on `|ζ| < 1/σ`, the
bound `|B(ζ)| ≤ K(A, σ, σ′, R)·e^{|ζ|/R}` on the union of the strips of width `1/σ′`, `σ′ > σ`,
and `f = 𝒮_θ B` on `e^{iθ}C_R` for every `θ ∈ Θ`. -/
theorem nevanlinna_sokal_sector {f : ℂ → ℂ} {c : ℕ → ℂ} {A σ R : ℝ} {Θ : Set ℝ} {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hσ : 0 < σ) (hR : 0 < R)
    (hf : ∀ θ ∈ Θ, DifferentiableOn ℂ f {x : ℂ | cexp (-(θ * I)) * x ∈ borelDisc R})
    (hrem : ∀ θ ∈ Θ, ∀ N : ℕ, ∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc R →
      ‖f x - ∑ k ∈ Finset.range N, c k * x ^ k‖ ≤ A * σ ^ N * N.factorial * ‖x‖ ^ N) :
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k => c k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ θ ∈ Θ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
      (∀ θ ∈ Θ, ∀ x : ℂ, cexp (-(θ * I)) * x ∈ borelDisc R → f x = borelSum θ B x) := by
  have h := fun θ (hθ : θ ∈ Θ) => nevanlinna_sokal_rotated θ hσ hR (hf θ hθ) (hrem θ hθ)
  choose! Bf hBd hBs hBb hBe using h
  set St : ℝ → Set ℂ := fun θ => {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} with hSt
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  have hball : ∀ θ, ball (0 : ℂ) σ⁻¹ ⊆ St θ := fun θ ξ hξ => by
    refine ball_subset_borelStrip _ ?_
    rw [mem_ball_zero_iff, norm_cexp_neg_mul_I_mul]; exact mem_ball_zero_iff.1 hξ
  have hagree : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, EqOn (Bf θ₁) (Bf θ₂) (St θ₁ ∩ St θ₂) := by
    intro θ₁ h₁ θ₂ h₂
    have hU : IsOpen (St θ₁ ∩ St θ₂) :=
      (isOpen_rot_borelStrip _ _).inter (isOpen_rot_borelStrip _ _)
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (((hBd θ₁ h₁).mono inter_subset_left).analyticOnNhd hU)
      (((hBd θ₂ h₂).mono inter_subset_right).analyticOnNhd hU)
      ((convex_rot_borelStrip _ _).inter (convex_rot_borelStrip _ _)).isPreconnected
      (z₀ := 0) ⟨hball θ₁ (mem_ball_self hσi), hball θ₂ (mem_ball_self hσi)⟩ ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hσi] with ξ hξ
    exact (hBs θ₁ h₁ ξ hξ).unique (hBs θ₂ h₂ ξ hξ)
  classical
  let B : ℂ → ℂ := fun ξ => if h : ∃ θ ∈ Θ, ξ ∈ St θ then Bf h.choose ξ else 0
  have hBeq : ∀ θ ∈ Θ, ∀ ξ ∈ St θ, B ξ = Bf θ ξ := by
    intro θ hθ ξ hξ
    have hex : ∃ θ ∈ Θ, ξ ∈ St θ := ⟨θ, hθ, hξ⟩
    simp only [B, hex, ↓reduceDIte]
    exact hagree _ hex.choose_spec.1 _ hθ ⟨hex.choose_spec.2, hξ⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    have hn : St θ ∈ 𝓝 ξ := (isOpen_rot_borelStrip _ _).mem_nhds hξ
    have hd : DifferentiableAt ℂ (Bf θ) ξ := (hBd θ hθ ξ hξ).differentiableAt hn
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with ξ' hξ'
    exact hBeq θ hθ ξ' hξ'
  · intro ξ hξ
    rw [hBeq θ₀ hθ₀ ξ (hball θ₀ hξ)]
    exact hBs θ₀ hθ₀ ξ hξ
  · intro σ' hσ' θ hθ ξ hξ
    have hξ' : ξ ∈ St θ := borelStrip_mono (inv_anti₀ hσ hσ'.le) hξ
    rw [hBeq θ hθ ξ hξ']
    exact hBb θ hθ σ' hσ' ξ hξ
  · intro θ hθ x hx
    rw [hBe θ hθ x hx]
    unfold borelSum laplaceRay
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hmem : cexp (θ * I) * t ∈ St θ := by
      change cexp (-(θ * I)) * (cexp (θ * I) * t) ∈ borelStrip σ⁻¹
      rw [← mul_assoc, mul_comm (cexp (-(θ * I))), cexp_mul_I_mul_neg, one_mul]
      exact ⟨t, (mem_Ioi.1 ht).le, by simpa using hσi⟩
    simp only [hBeq θ hθ _ hmem]

end QSeries.Borel
