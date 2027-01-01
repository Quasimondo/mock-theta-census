module

public import QSeries.Analytic.QPochhammerInf
public import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# Splitting infinite q-Pochhammer symbols over a complete normed field

For `‖q‖ < 1`: `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞` (`qPochhammerInf_mul_neg_an`) and
`(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞` (`qPochhammerInf_split_an`), the limits of the finite
identities of `QSeries/Identities/QPochhammerSplit.lean`.
-/

@[expose] public section

open Filter Topology
open scoped QTheory

namespace QSeries.Analytic

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
lemma norm_sq_lt_one_split (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)

/-- `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞`. -/
theorem qPochhammerInf_mul_neg_an (a : 𝕜) (hq : ‖q‖ < 1) :
    qPochhammerInf a q * qPochhammerInf (-a) q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).mul
    (tendsto_qPochhammer_qPochhammerInf (-a) hq)
  have h2 := tendsto_qPochhammer_qPochhammerInf (a ^ 2) (norm_sq_lt_one_split hq)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  exact (QSeries.Identities.qPochhammer_mul_neg a q n).symm

/-- `(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞`. -/
theorem qPochhammerInf_split_an (a : 𝕜) (hq : ‖q‖ < 1) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).comp
    (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
  have h2 := (tendsto_qPochhammer_qPochhammerInf a (norm_sq_lt_one_split hq)).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q) (norm_sq_lt_one_split hq))
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  exact (QSeries.Identities.qPochhammer_two_mul a q n).symm

end QSeries.Analytic
