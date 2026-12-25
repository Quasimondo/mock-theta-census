module

public import MockTheta.N71EP270
import Mathlib.Tactic

/-!
# Step 6 of the proof of Lemma P270 (v218): measurability of `E`

`V210.Econv : ℂ × ℂ → ℂ` is measurable on the whole of `ℂ × ℂ` (not only on `Ω`, where it is
holomorphic): `ρ̂` is a sum of measurable terms, the convolutions `ρ̂^{∗(n+1)}` are parametric
integrals of jointly measurable functions, and `E` is a sum of these. This is used for the
Laplace integrals `∫₀^∞ e^{−r/|τ|}E(û, re^{iφ}) dr` along the whole ray, which leaves `Ω`.
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N71

open V210 (Econv convP rhoP segConv convG rhoHat rhoTerm yf)

lemma n71_e2_measurable_rhoP : Measurable rhoP := by
  unfold rhoP rhoHat
  refine Measurable.tsum fun n ↦ ?_
  unfold rhoTerm yf
  fun_prop

lemma n71_e2_measurable_segConv {B : ℂ × ℂ → ℂ} (hB : Measurable B) :
    Measurable (segConv rhoP B) := by
  have hF : Measurable fun q : (ℂ × ℂ) × ℝ ↦ convG rhoP B (q.1, (q.2 : ℂ)) := by
    unfold convG
    refine (n71_e2_measurable_rhoP.comp ?_).mul (hB.comp ?_) <;> fun_prop
  have hI : Measurable fun p : ℂ × ℂ ↦ ∫ t in Ioc (0 : ℝ) 1, convG rhoP B (p, (t : ℂ)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have e : segConv rhoP B = fun p ↦ p.2 * ∫ t in Ioc (0 : ℝ) 1, convG rhoP B (p, (t : ℂ)) := by
    funext p
    rw [segConv, intervalIntegral.integral_of_le zero_le_one]
  rw [e]
  exact measurable_snd.mul hI

lemma n71_e2_measurable_convP (n : ℕ) : Measurable (convP n) := by
  induction n with
  | zero => exact n71_e2_measurable_rhoP
  | succ n ih => exact n71_e2_measurable_segConv ih

/-- `E = V210.Econv` is measurable on `ℂ × ℂ`. -/
lemma n71_e2_measurable_Econv : Measurable Econv := by
  unfold Econv
  exact Measurable.tsum fun n ↦ (n71_e2_measurable_convP n).div_const _

end MockTheta.N71
