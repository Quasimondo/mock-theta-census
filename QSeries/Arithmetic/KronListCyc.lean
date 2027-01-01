module

public import QSeries.Arithmetic.KronList
import Mathlib.Tactic

/-!
# Helpers for Kronecker-list certificates

`cycAll`: the table check `cycOK` of `QSeries.KronList` for all odd `r ≤ M` as one Boolean
(`cyc_of_cycAll`); `lgcd`: the gcd of the entries of a list of integers, with `dvd_lgcd`.
-/

@[expose] public section

open Polynomial

namespace QSeries.KronList

/-- `cycOK` for all odd `r ≤ M`, as one Boolean. -/
def cycAll (B : ℕ) (tab : List (List ℤ)) (M : ℕ) : Bool :=
  (List.range (M + 1)).all fun r ↦ r % 2 == 0 || cycOK B tab r

theorem cyc_of_cycAll {B M : ℕ} {tab : List (List ℤ)} (h : cycAll B tab M = true) :
    ∀ r, r ≤ M → Odd r → lp (tab.getD r []) = cyclotomic r ℤ := by
  refine cyc_of_check (B := B) fun r hr ho ↦ ?_
  simp only [cycAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rcases h r (by omega) with h1 | h1
  · exact absurd h1 (by rcases ho with ⟨k, rfl⟩; omega)
  · exact h1

/-- The gcd of the entries of a list. -/
def lgcd : List ℤ → ℕ
  | [] => 0
  | a :: l => Nat.gcd a.natAbs (lgcd l)

lemma dvd_lgcd {m : ℕ} {l : List ℤ} (h : ∀ i, (m : ℤ) ∣ l.getD i 0) : m ∣ lgcd l := by
  induction l with
  | nil => simp [lgcd]
  | cons a l ih =>
    exact Nat.dvd_gcd (Int.natCast_dvd.1 (by simpa using h 0))
      (ih fun i ↦ by simpa using h (i + 1))

end QSeries.KronList
