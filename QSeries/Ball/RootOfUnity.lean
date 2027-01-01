module

public import QSeries.Ball.Pi128
import Mathlib.Tactic

/-!
# Balls of the roots of unity `e^{2πik/q}` at scale `2¹²⁸`

`rootB128 q` is a ball (scale `S128 = 2¹²⁸`) of `e^{2πi/q}` (`expB8S` on a ball of `2πi/q` built
from `piB128`), and `powLoop` runs a `Bool` check `f k z` over `k = i, i + 1, …, i + n − 1` with
`z` a ball of `e^{2πik/q}` (the powers by `mulS0`, one product per step), so a statement about
all `e^{2πik/q}`, `k < q`, becomes one `Bool` evaluated by `decide +kernel`
(`powLoop_spec`).
-/

@[expose] public section

open Complex
open scoped Real

namespace QSeries.Ball

open CBall

/-- A ball of `e^{2πi/q}` at scale `2¹²⁸`. -/
def rootB128 (q : ℕ) : Option CBall :=
  expB8S S128 128 (mulI (divInt (add piB128 piB128) q))

lemma mem_rootB128 {q : ℕ} (hq : 0 < q) {x : CBall} (h : rootB128 q = some x) :
    MemS S128 (cexp (2 * π * I / q)) x := by
  have h1 := mem_addS mem_piB128 mem_piB128
  have h2 := mem_divIntS S128_pos h1 (d := q) (by exact_mod_cast hq)
  have h3 := mem_mulIS h2
  have := mem_expB8S S128_pos h3 h
  convert this using 2
  push_cast; ring

/-- `f i z ∧ f (i + 1) (z w) ∧ ⋯` for `n` steps (`z w^k` by `mulS0`). -/
def powLoop (f : ℕ → CBall → Bool) (w : CBall) : ℕ → ℕ → CBall → Bool
  | 0, _, _ => true
  | n + 1, i, z => f i z && powLoop f w n (i + 1) (mulS0 S128 z w)

/-- If `powLoop f w n i z` holds, `z ∋ u^i` and `w ∋ u`, then `f k` holds on a ball of `u^k`
for every `i ≤ k < i + n`. -/
theorem powLoop_spec {f : ℕ → CBall → Bool} {w : CBall} {u : ℂ} (hw : MemS S128 u w) :
    ∀ (n i : ℕ) (z : CBall), MemS S128 (u ^ i) z → powLoop f w n i z = true →
      ∀ k, i ≤ k → k < i + n → ∃ x, MemS S128 (u ^ k) x ∧ f k x = true := by
  intro n
  induction n with
  | zero => intro i z _ _ k h1 h2; omega
  | succ n ih =>
    intro i z hz h k h1 h2
    simp only [powLoop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨z, hz, h.1⟩
    · refine ih (i + 1) _ ?_ h.2 k h1 (by omega)
      rw [pow_succ]
      exact mem_mulS0 S128_pos hz hw

end QSeries.Ball
