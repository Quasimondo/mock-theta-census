module

public import QSeries.Analytic.QPochhammerLower
import Mathlib.Tactic

/-!
# A lower bound for `(q; q)_n` at small `|q|`

* `qPochhammer_self_ge_real`: `1 − 2r ≤ (r; r)_n` for `0 ≤ r ≤ 1/2`;
* `norm_qPochhammer_self_ge`: `1 − 2‖q‖ ≤ ‖(q; q)_n‖` for `‖q‖ ≤ 1/2`.
-/

@[expose] public section

namespace QSeries.Analytic

open scoped QTheory

/-- `1 − 2r ≤ (r; r)_n` for `0 ≤ r ≤ 1/2` (by induction, `1 − 2r + 2r^{n+1} ≤ (r; r)_n`). -/
lemma qPochhammer_self_ge_real {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    1 - 2 * r ≤ qPochhammer r r n := by
  have key : 1 - 2 * r + 2 * r ^ (n + 1) ≤ qPochhammer r r n := by
    induction n with
    | zero => simp [qPochhammer]
    | succ n ih =>
      rw [qPochhammer, Finset.prod_range_succ, ← qPochhammer]
      have hm := qPochhammer_real_mem hr0 (by linarith) hr0 (by linarith) n
      have hp : 0 ≤ r ^ (n + 1) := by positivity
      have e : r * r ^ n = r ^ (n + 1) := by ring
      rw [e]
      have : qPochhammer r r n * r ^ (n + 1) ≤ r ^ (n + 1) := by nlinarith [hm.2]
      have : 2 * r ^ (n + 1 + 1) ≤ r ^ (n + 1) := by
        rw [pow_succ]; nlinarith
      nlinarith
  have : 0 ≤ 2 * r ^ (n + 1) := by positivity
  linarith

/-- `1 − 2‖q‖ ≤ ‖(q; q)_n‖` for `‖q‖ ≤ 1/2`. -/
lemma norm_qPochhammer_self_ge {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ ≤ 1 / 2)
    (n : ℕ) : 1 - 2 * ‖q‖ ≤ ‖qPochhammer q q n‖ :=
  (qPochhammer_self_ge_real (norm_nonneg q) hq n).trans
    (norm_qPochhammer_ge_of_norm_le (by linarith) le_rfl n)

end QSeries.Analytic
