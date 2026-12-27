module

public import QSeries.Indefinite.ErrorFunction
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The Laplace transform of `(b + s)^{−1/2}`: an erfc integral

For `b, c > 0`, with `E(x) = 2∫₀^x e^{−πu²}du` (`erfE`, so `1 − E(x) = erfc(√π x)`):

* `integral_exp_div_sqrt_add`:
  `∫₀^∞ e^{−πc²s}/√(b + s) ds = e^{πc²b}/c · (1 − E(c√b))`;
* `integrableOn_exp_div_sqrt_add`: the integrand is integrable on `(0, ∞)`.

Proof: `s ↦ e^{πc²b}/c · E(c√(b + s))` is a primitive with limit `e^{πc²b}/c` at `∞`.
This is the termwise Eichler integral turning a weight-`3/2` unary theta series into the
erfc series of a non-holomorphic Zwegers part.
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set

noncomputable section

namespace QSeries.Indefinite

lemma hasDerivAt_erfE_sqrt_add {b c s : ℝ} (hbs : 0 < b + s) :
    HasDerivAt (fun s : ℝ ↦ erfE (c * √(b + s)))
      (c * rexp (-π * c ^ 2 * (b + s)) / √(b + s)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ b + s) 1 s := (hasDerivAt_id s).const_add b
  have h2 := (HasDerivAt.sqrt h1 hbs.ne').const_mul c
  have h3 := (hasDerivAt_erfE (c * √(b + s))).comp s h2
  convert h3 using 1
  · rfl
  have hq : √(b + s) ≠ 0 := (Real.sqrt_pos.mpr hbs).ne'
  have hsq : (c * √(b + s)) ^ 2 = c ^ 2 * (b + s) := by
    rw [mul_pow, Real.sq_sqrt hbs.le]
  rw [hsq]
  field_simp

/-- The primitive. -/
def erfcPrim (b c : ℝ) (s : ℝ) : ℝ := rexp (π * c ^ 2 * b) / c * erfE (c * √(b + s))

lemma hasDerivAt_erfcPrim {b c s : ℝ} (hc : 0 < c) (hbs : 0 < b + s) :
    HasDerivAt (erfcPrim b c) (rexp (-π * c ^ 2 * s) / √(b + s)) s := by
  have := (hasDerivAt_erfE_sqrt_add (c := c) hbs).const_mul (rexp (π * c ^ 2 * b) / c)
  convert this using 1
  · rfl
  have he : rexp (-π * c ^ 2 * s) = rexp (π * c ^ 2 * b) * rexp (-π * c ^ 2 * (b + s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  field_simp

lemma tendsto_erfcPrim {b c : ℝ} (hc : 0 < c) :
    Tendsto (erfcPrim b c) atTop (𝓝 (rexp (π * c ^ 2 * b) / c)) := by
  have h : Tendsto (fun s : ℝ ↦ c * √(b + s)) atTop atTop := by
    refine Tendsto.const_mul_atTop hc ?_
    exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ b tendsto_id)
  have := (tendsto_erfE_atTop.comp h).const_mul (rexp (π * c ^ 2 * b) / c)
  rw [mul_one] at this
  exact this

lemma continuousWithinAt_erfcPrim {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ContinuousWithinAt (erfcPrim b c) (Ici 0) 0 :=
  (hasDerivAt_erfcPrim hc (by linarith : 0 < b + 0)).continuousAt.continuousWithinAt

/-- `e^{−πc²s}/√(b + s)` is integrable on `(0, ∞)` for `b, c > 0`. -/
theorem integrableOn_exp_div_sqrt_add {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ rexp (-π * c ^ 2 * s) / √(b + s)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_erfcPrim hb hc)
    (fun s hs ↦ hasDerivAt_erfcPrim hc (by have := hs.out; linarith))
    (fun s _ ↦ by positivity) (tendsto_erfcPrim hc)

/-- `∫₀^∞ e^{−πc²s}/√(b + s) ds = e^{πc²b}/c · (1 − E(c√b))` for `b, c > 0`. -/
theorem integral_exp_div_sqrt_add {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ s in Ioi 0, rexp (-π * c ^ 2 * s) / √(b + s) =
      rexp (π * c ^ 2 * b) / c * (1 - erfE (c * √b)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_erfcPrim hb hc)
    (fun s hs ↦ hasDerivAt_erfcPrim hc (by have := hs.out; linarith))
    (fun s _ ↦ by positivity) (tendsto_erfcPrim hc), erfcPrim, add_zero]
  ring

end QSeries.Indefinite
