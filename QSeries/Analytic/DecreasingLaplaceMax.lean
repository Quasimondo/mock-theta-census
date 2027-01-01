module

public import QSeries.Analytic.DecreasingLaplaceSum
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The maximum of `Φ` for a density with an explicit antiderivative

Setting of `QSeries.Analytic.DecreasingLaplaceSum`: `G(ξ) = ∫₀^ξ g` (`lapG`),
`Φ(ξ) = −aξ² + G(βξ)/β` (`lapPhi`). If `F′ = g` on `(0, ∞)` with `F` continuous on `[0, ∞)`:

* `lapG_integrableOn_of_deriv`: `g ≥ 0` and `F → l` at `∞` give `∫₀^∞ g < ∞`;
* `lapG_eq_of_deriv`: `G(x) = F(x) − F(0)` for `x ≥ 0`;
* `lapPhi_le_of_root`: if `g` is decreasing and `g(βξ*) = 2aξ*` with `ξ* > 0`, then `ξ*` is a
  maximiser of `Φ` on `ξ ≥ 0` (`Φ′(ξ) = −2aξ + g(βξ)` changes sign at `ξ*`).
-/

@[expose] public section

open Set Filter MeasureTheory Topology

noncomputable section

namespace QSeries.Analytic

variable {g F : ℝ → ℝ}

/-- A nonnegative derivative of a function with a limit at `∞` is integrable on `(0, ∞)`. -/
theorem lapG_integrableOn_of_deriv {l : ℝ} (hF0 : ContinuousWithinAt F (Ici 0) 0)
    (hF : ∀ s, 0 < s → HasDerivAt F (g s) s) (hg : ∀ s, 0 < s → 0 ≤ g s)
    (hl : Tendsto F atTop (𝓝 l)) : IntegrableOn g (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg hF0 (fun s hs ↦ hF s hs) (fun s hs ↦ hg s hs) hl

/-- `G(x) = F(x) − F(0)`. -/
theorem lapG_eq_of_deriv (hint : IntegrableOn g (Ioi 0)) (hFc : ContinuousOn F (Ici 0))
    (hF : ∀ s, 0 < s → HasDerivAt F (g s) s) {x : ℝ} (hx : 0 ≤ x) :
    lapG g x = F x - F 0 := by
  rw [lapG]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (hFc.mono Icc_subset_Ici_self) (fun s hs ↦ hF s hs.1) ?_
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2 (hint.mono_set Ioc_subset_Ioi_self)

/-- **The maximiser**: if `g` is decreasing on `(0, ∞)` and `g(βξ*) = 2aξ*`, `ξ* > 0`, then
`Φ(ξ) ≤ Φ(ξ*)` for all `ξ ≥ 0`. -/
theorem lapPhi_le_of_root {a β ξs : ℝ} (ha : 0 < a) (hβ : 0 < β) (hint : IntegrableOn g (Ioi 0))
    (hFc : ContinuousOn F (Ici 0)) (hF : ∀ s, 0 < s → HasDerivAt F (g s) s)
    (hanti : AntitoneOn g (Ioi 0)) (hξs : 0 < ξs) (hroot : g (β * ξs) = 2 * a * ξs) :
    ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ ≤ lapPhi g a β ξs := by
  set Ψ : ℝ → ℝ := fun ξ ↦ -a * ξ ^ 2 + (F (β * ξ) - F 0) / β with hΨ
  have hΦ : ∀ ξ, 0 ≤ ξ → lapPhi g a β ξ = Ψ ξ := fun ξ hξ ↦ by
    rw [lapPhi, lapG_eq_of_deriv hint hFc hF (mul_nonneg hβ.le hξ)]
  have hc : ContinuousOn Ψ (Ici 0) := by
    refine (continuousOn_const.mul (continuous_pow 2).continuousOn).add
      (((hFc.comp (continuous_const.mul continuous_id).continuousOn fun ξ hξ ↦ ?_).sub
        continuousOn_const).div_const _)
    exact mul_nonneg hβ.le hξ
  have hd : ∀ ξ, 0 < ξ → HasDerivAt Ψ (-2 * a * ξ + g (β * ξ)) ξ := fun ξ hξ ↦ by
    have h1 := ((hasDerivAt_pow 2 ξ).const_mul (-a))
    have h2 := ((hF (β * ξ) (mul_pos hβ hξ)).comp ξ ((hasDerivAt_id ξ).const_mul β)).sub_const
      (F 0) |>.div_const β
    have h3 := h1.add h2
    have e : ((fun y ↦ -a * y ^ 2) + fun x ↦ ((F ∘ HMul.hMul β) x - F 0) / β) = Ψ := rfl
    rw [e] at h3
    convert h3 using 1
    field_simp
    ring
  have hdiff : ∀ D : Set ℝ, D ⊆ Ioi 0 → DifferentiableOn ℝ Ψ D := fun D hD ξ hξ ↦
    (hd ξ (hD hξ)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn Ψ (Icc 0 ξs) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ξs) (hc.mono Icc_subset_Ici_self) ?_ ?_
    · rw [interior_Icc]; exact hdiff _ fun ξ hξ ↦ hξ.1
    · intro ξ hξ
      rw [interior_Icc] at hξ
      rw [(hd ξ hξ.1).deriv]
      have hg := hanti (mul_pos hβ hξ.1) (mul_pos hβ hξs)
        (mul_le_mul_of_nonneg_left hξ.2.le hβ.le)
      nlinarith [hξ.2]
  have hanti' : AntitoneOn Ψ (Ici ξs) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici ξs)
      (hc.mono (Ici_subset_Ici.2 hξs.le)) ?_ ?_
    · rw [interior_Ici]; exact hdiff _ fun ξ hξ ↦ lt_trans hξs hξ
    · intro ξ hξ
      rw [interior_Ici] at hξ
      have hξ0 : 0 < ξ := lt_trans hξs hξ
      rw [(hd ξ hξ0).deriv]
      have hg := hanti (mul_pos hβ hξs) (mul_pos hβ hξ0)
        (mul_le_mul_of_nonneg_left (le_of_lt hξ) hβ.le)
      nlinarith [mem_Ioi.1 hξ]
  intro ξ hξ
  rw [hΦ ξ hξ, hΦ ξs hξs.le]
  rcases le_total ξ ξs with h | h
  · exact hmono ⟨hξ, h⟩ ⟨hξs.le, le_rfl⟩ h
  · exact hanti' (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

end QSeries.Analytic
