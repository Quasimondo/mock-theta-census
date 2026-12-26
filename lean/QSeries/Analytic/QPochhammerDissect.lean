module

public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# `K`-dissection of the infinite `q`-Pochhammer symbol

For `‖q‖ < 1` in a complete normed field and `K ≥ 1`:
`(a; q)_∞ = ∏_{j < K} (aqʲ; q^K)_∞` (`qPochhammerInf_dissect`), the limit of the finite identity
`(a; q)_{Kn} = ∏_{j < K} (aqʲ; q^K)_n` (`qPochhammer_mul_dissect`).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset
open scoped QTheory

/-- `(a; q)_{Kn} = ∏_{j < K} (aqʲ; q^K)_n`. -/
theorem qPochhammer_mul_dissect {R : Type*} [CommRing R] (a q : R) (K n : ℕ) :
    qPochhammer a q (K * n) = ∏ j ∈ range K, qPochhammer (a * q ^ j) (q ^ K) n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [Nat.mul_succ, qPochhammer, prod_range_add, ← qPochhammer, ih]
    simp only [qPochhammer, prod_range_succ, prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, pow_add]; ring

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

/-- `(a; q)_∞ = ∏_{j < K} (aqʲ; q^K)_∞` for `‖q‖ < 1`, `K ≥ 1`. -/
theorem qPochhammerInf_dissect (a : 𝕜) (hq : ‖q‖ < 1) {K : ℕ} (hK : 0 < K) :
    qPochhammerInf a q = ∏ j ∈ range K, qPochhammerInf (a * q ^ j) (q ^ K) := by
  have hqK : ‖q ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hK.ne'
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).comp
    (tendsto_id.const_mul_atTop' hK)
  have h2 := tendsto_finsetProd (range K)
    (fun j _ ↦ tendsto_qPochhammer_qPochhammerInf (a * q ^ j) hqK)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  exact (qPochhammer_mul_dissect a q K n).symm

end QSeries.Analytic
