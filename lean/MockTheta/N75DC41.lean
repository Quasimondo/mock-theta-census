module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v176 Corollary 41: the hypotheses of Theorems 176 and 177 for the 19 census forms

The two families of sign-twist functions of v176 (`(−, +; (−q)_m, (−q)_n)` and
`(−, +; (−q)_m, 1/(−q)_n)`) have the same 19 forms `(a, b, c)` (`n75_d_forms`). For each,
`ac − b² > 0`, `a ≥ 1`, and

* `log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1)` (the hypothesis of Theorem 176),
* `log²2·c/(2(ac − b²)) < π²/(2a + 1)` (the hypothesis of Theorem 177),

checked with `log 2 < 0.6931471808` and `π > 3.14`.
-/

@[expose] public section

open scoped Real

namespace MockTheta.N75

/-- The 19 forms `(a, b, c)` of the two families of v176 (table of Observation M52 (b)). -/
def n75_d_forms : List (ℤ × ℤ × ℤ) :=
  [(2, -1, 1), (3, -1, 1), (2, 1, 1), (3, 1, 1),
   (1, -1, 2), (2, -1, 2), (3, -1, 2), (1, 1, 2), (2, 1, 2), (3, 1, 2), (3, 2, 2),
   (1, -1, 3), (2, -1, 3), (3, -1, 3), (1, 1, 3), (2, 1, 3), (3, 1, 3), (2, 2, 3), (3, 2, 3)]

lemma n75_d_forms_length : n75_d_forms.length = 19 := rfl

lemma n75_d_hyp_of_rat {X D A : ℝ} (hX : 0 ≤ X) (hD : 0 < D) (hA : 0 < A)
    (h : X * 0.6931471808 ^ 2 * A < 2 * D * 3.14 ^ 2) :
    Real.log 2 ^ 2 * X / (2 * D) < π ^ 2 / A := by
  have hl0 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hl : Real.log 2 ^ 2 ≤ 0.6931471808 ^ 2 :=
    pow_le_pow_left₀ hl0 Real.log_two_lt_d9.le 2
  have hp : (3.14 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 2
  rw [div_lt_div_iff₀ (by positivity) hA]
  calc Real.log 2 ^ 2 * X * A ≤ 0.6931471808 ^ 2 * X * A := by gcongr
    _ = X * 0.6931471808 ^ 2 * A := by ring
    _ < 2 * D * 3.14 ^ 2 := h
    _ ≤ π ^ 2 * (2 * D) := by nlinarith

/-- **Corollary 41** of v176, the analytic part: both hypotheses hold for the 19 forms.

Scope: the 19 forms `(a, b, c)` of the census families of v176 (`n75_d_forms`, from the table of
Observation M52 (b)). Hypotheses that differ: none. Not formalised: the census counts
(`300 + 228 + 194 + 194 = 916`, the 166 "neither" functions), which are data of the census, and
the application of Theorems 176, 177 to the individual functions.
[formalises: v176 Corollary 41 (the hypotheses of Theorems 176 and 177)] -/
theorem n75_d_cor41_hyp : n75_d_forms.length = 19 ∧ ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms →
    1 ≤ a ∧ 0 < a * c - b ^ 2 ∧
    Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1) ∧
    Real.log 2 ^ 2 * c / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1) := by
  refine ⟨rfl, fun a b c h ↦ ?_⟩
  simp only [n75_d_forms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  refine ⟨by norm_num, by norm_num, n75_d_hyp_of_rat (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), n75_d_hyp_of_rat (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end MockTheta.N75
