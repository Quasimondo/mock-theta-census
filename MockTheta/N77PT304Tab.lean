module

public import MockTheta.N77PT304W1
public import MockTheta.N77PT304W2
public import MockTheta.N77PT304W3
public import MockTheta.N77PT304W4
public import MockTheta.N77PT304W5
public import MockTheta.N77PT304W6
public import MockTheta.N77PT304W7
import Mathlib.Tactic

/-!
# v273 Theorem 304: the table of `g_r`
-/

@[expose] public section

namespace MockTheta.N77

/-- The table of v273 Theorem 304: `g_r` for odd `3 ≤ r ≤ 99`. -/
def n77_pp_gtab (r : ℕ) : ℤ :=
  if r = 3 ∨ r = 7 then 2 else if r = 27 then 9 else if r = 81 then 27
  else if r = 9 ∨ r = 45 ∨ r = 63 ∨ r = 99 then 3 else if r = 25 ∨ r = 75 then 5
  else if r = 49 then 7 else 1

/-- The odd `3 ≤ r ≤ 99` other than `3, 7`. -/
def n77_pp_rlist : List ℕ :=
  [5, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53,
     55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99]

/-- **Theorem 304** (v273), the values of `g_r = gcd_i Tr(R_r ρ^{−i})` for odd `3 ≤ r ≤ 99` other
than `3, 7`: `g_r` is `3, 3², 3, 3, 3³, 3` for `r = 9, 27, 45, 63, 81, 99`, `5` for `r = 25, 75`,
`7` for `r = 49`, and `1` otherwise; that is `g_r = ∏_{p^v ∥ r} p^{v−1}`.

Scope: `g_r` is `n77_pp_g r`. Proved by `n77_pp_g_eq`: `∏ p^{v−1}` divides every Ramanujan sum
`c_r(k)`; `p^v ∤ g_r` for `p^v ∥ r` by `n77_pp_ppart` (a matrix certificate and the Bezout
certificate of `R_r`); no other prime divides `g_r` by `n77_pp_theorem304`. The values
`g_3 = g_7 = 2` are not included here.

[formalises: v273 Theorem 304 (the table for r ≠ 3, 7)] -/
theorem n77_pp_theorem304_table {r : ℕ} (hodd : Odd r) (h3 : 3 ≤ r) (h99 : r ≤ 99)
    (h37 : r ≠ 3 ∧ r ≠ 7) :
    n77_pp_g r = n77_pp_gtab r := by
  have hmem : r ∈ n77_pp_rlist := by
    have key : ∀ n ∈ List.range 100, n % 2 = 1 → 3 ≤ n → n ≠ 3 → n ≠ 7 →
        n ∈ n77_pp_rlist := by decide
    exact key r (List.mem_range.2 (by omega)) (Nat.odd_iff.1 hodd) h3 h37.1 h37.2
  simp only [n77_pp_rlist, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact (n77_pp_gval5).trans (by decide)
  · exact (n77_pp_gval9).trans (by decide)
  · exact (n77_pp_gval11).trans (by decide)
  · exact (n77_pp_gval13).trans (by decide)
  · exact (n77_pp_gval15).trans (by decide)
  · exact (n77_pp_gval17).trans (by decide)
  · exact (n77_pp_gval19).trans (by decide)
  · exact (n77_pp_gval21).trans (by decide)
  · exact (n77_pp_gval23).trans (by decide)
  · exact (n77_pp_gval25).trans (by decide)
  · exact (n77_pp_gval27).trans (by decide)
  · exact (n77_pp_gval29).trans (by decide)
  · exact (n77_pp_gval31).trans (by decide)
  · exact (n77_pp_gval33).trans (by decide)
  · exact (n77_pp_gval35).trans (by decide)
  · exact (n77_pp_gval37).trans (by decide)
  · exact (n77_pp_gval39).trans (by decide)
  · exact (n77_pp_gval41).trans (by decide)
  · exact (n77_pp_gval43).trans (by decide)
  · exact (n77_pp_gval45).trans (by decide)
  · exact (n77_pp_gval47).trans (by decide)
  · exact (n77_pp_gval49).trans (by decide)
  · exact (n77_pp_gval51).trans (by decide)
  · exact (n77_pp_gval53).trans (by decide)
  · exact (n77_pp_gval55).trans (by decide)
  · exact (n77_pp_gval57).trans (by decide)
  · exact (n77_pp_gval59).trans (by decide)
  · exact (n77_pp_gval61).trans (by decide)
  · exact (n77_pp_gval63).trans (by decide)
  · exact (n77_pp_gval65).trans (by decide)
  · exact (n77_pp_gval67).trans (by decide)
  · exact (n77_pp_gval69).trans (by decide)
  · exact (n77_pp_gval71).trans (by decide)
  · exact (n77_pp_gval73).trans (by decide)
  · exact (n77_pp_gval75).trans (by decide)
  · exact (n77_pp_gval77).trans (by decide)
  · exact (n77_pp_gval79).trans (by decide)
  · exact (n77_pp_gval81).trans (by decide)
  · exact (n77_pp_gval83).trans (by decide)
  · exact (n77_pp_gval85).trans (by decide)
  · exact (n77_pp_gval87).trans (by decide)
  · exact (n77_pp_gval89).trans (by decide)
  · exact (n77_pp_gval91).trans (by decide)
  · exact (n77_pp_gval93).trans (by decide)
  · exact (n77_pp_gval95).trans (by decide)
  · exact (n77_pp_gval97).trans (by decide)
  · exact (n77_pp_gval99).trans (by decide)

end MockTheta.N77
