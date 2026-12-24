module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic

/-!
# Persistence of the sign after a positive one-sided derivative

* `pos_of_hasDerivWithinAt_of_ne_zero`: if `h : ℝ → ℝ` is continuous on `[a, b]`, `h(a) = 0`,
  `h` has a right derivative `d > 0` at `a`, and `h ≠ 0` on `(a, b]`, then `h > 0` on `(a, b]`
  (intermediate value theorem);
* `neg_of_hasDerivWithinAt_of_ne_zero`: the same with `d < 0` and `h < 0`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- A right derivative `d > 0` at `a` with `h(a) = 0` gives `h > 0` on some `(a, a + δ)`. -/
lemma eventually_pos_of_hasDerivWithinAt {h : ℝ → ℝ} {a d : ℝ} (h0 : h a = 0)
    (hd : HasDerivWithinAt h d (Ici a) a) (hdpos : 0 < d) :
    ∃ δ > 0, ∀ y ∈ Ioo a (a + δ), 0 < h y := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.1 hd)
  rw [Ici_sdiff_left] at ht
  have hev : ∀ᶠ y in 𝓝[>] a, 0 < slope h a y := ht.eventually (lt_mem_nhds hdpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨u - a, by linarith [mem_Ioi.1 hu], fun y hy ↦ ?_⟩
  have hy0 : 0 < y - a := by linarith [hy.1]
  have := hsub ⟨hy.1, by linarith [hy.2]⟩
  simp only [mem_ofPred_eq] at this
  rw [slope_def_field, h0, sub_zero] at this
  exact (div_pos_iff_of_pos_right hy0).1 this

/-- **Sign persistence**: `h` continuous on `[a, b]`, `h(a) = 0`, right derivative `d > 0` at
`a`, `h ≠ 0` on `(a, b]` imply `h > 0` on `(a, b]`. -/
theorem pos_of_hasDerivWithinAt_of_ne_zero {h : ℝ → ℝ} {a b d : ℝ}
    (hc : ContinuousOn h (Icc a b)) (h0 : h a = 0) (hd : HasDerivWithinAt h d (Ici a) a)
    (hdpos : 0 < d) (hne : ∀ y ∈ Ioc a b, h y ≠ 0) : ∀ y ∈ Ioc a b, 0 < h y := by
  obtain ⟨δ, hδ, hpos⟩ := eventually_pos_of_hasDerivWithinAt h0 hd hdpos
  intro y hy
  rcases lt_or_ge y (a + δ) with hlt | hge
  · exact hpos y ⟨hy.1, hlt⟩
  · by_contra hneg
    push Not at hneg
    have hneg' : h y < 0 := lt_of_le_of_ne hneg (hne y hy)
    set y1 := a + δ / 2 with hy1
    have hy1a : a < y1 := by linarith
    have hy1y : y1 ≤ y := by linarith
    have hp1 : 0 < h y1 := hpos y1 ⟨hy1a, by linarith⟩
    have hsub : Icc y1 y ⊆ Icc a b := Icc_subset_Icc hy1a.le hy.2
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy1y (hc.mono hsub)
      ⟨hneg'.le, hp1.le⟩
    exact hne z ⟨lt_of_lt_of_le hy1a hz.1, hz.2.trans hy.2⟩ hz0

/-- The negative version of `pos_of_hasDerivWithinAt_of_ne_zero`. -/
theorem neg_of_hasDerivWithinAt_of_ne_zero {h : ℝ → ℝ} {a b d : ℝ}
    (hc : ContinuousOn h (Icc a b)) (h0 : h a = 0) (hd : HasDerivWithinAt h d (Ici a) a)
    (hdneg : d < 0) (hne : ∀ y ∈ Ioc a b, h y ≠ 0) : ∀ y ∈ Ioc a b, h y < 0 := by
  have := pos_of_hasDerivWithinAt_of_ne_zero (h := fun y ↦ -h y) hc.neg (by simp [h0]) hd.neg
    (neg_pos.2 hdneg) (fun y hy ↦ neg_ne_zero.2 (hne y hy))
  exact fun y hy ↦ neg_pos.1 (this y hy)

end QSeries.Analytic
