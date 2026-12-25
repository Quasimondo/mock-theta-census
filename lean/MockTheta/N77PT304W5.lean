module

public import MockTheta.N77PT304V
public import MockTheta.N77PT304Red
public import MockTheta.N77PT304G
import Mathlib.Tactic

/-!
# v273 Theorem 304: the values of `g_r` for `77 ≤ r ≤ 79`

For each `r`: the Ramanujan sums `c_r(k)`, and for each `p^v ∥ r` the matrix `N` of
`MockTheta.N77.n77_pp_ppart`; then `g_r = ∏ p^{v−1}` by `MockTheta.N77.n77_pp_g_eq`.
-/

@[expose] public section

open Polynomial QSeries.KronList QSeries.RamanujanSum MockTheta.Z2

namespace MockTheta.N77


/-! ### `r = 77` -/

/-- The Ramanujan sums `c_{77}(k)`, `k < 77`. -/
def n77_pp_rt77 : List ℤ :=
  [60, 1, 1, 1, 1, 1, 1, -6, 1, 1, 1, -10, 1, 1, -6, 1, 1, 1, 1, 1, 1, -6, -10, 1, 1, 1, 1, 1, -6,
    1, 1, 1, 1, -10, 1, -6, 1, 1, 1, 1, 1, 1, -6, 1, -10, 1, 1, 1, 1, -6, 1, 1, 1, 1, 1, -10, -6,
    1, 1, 1, 1, 1, 1, -6, 1, 1, -10, 1, 1, 1, -6, 1, 1, 1, 1, 1, 1]

lemma n77_pp_rt77_eq : n77_pp_rt77 = (List.range 77).map (ram 77) := by decide +kernel

/-- The matrix `N` for `r = 77`, `p = 7`. -/
def n77_pp_N77_7 : List (List ℤ) :=
  [[3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 3, 5, 5, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5, 3, 5,
    5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5, 5, 3, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5, 5, 5, 3, 5, 5, 5,
    5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [5, 5, 5, 5, 5, 3, 5, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5, 5, 5, 5, 5, 3, 5, 5, 5, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [5, 5, 5, 5, 5, 5, 5, 3, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5, 5, 5, 5, 5, 5, 5, 3, 5, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [5, 5,
    5, 5, 5, 5, 5, 5, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `7^1` does not divide all traces `Tr(R_77 ρ^{−i})`. -/
lemma n77_pp_pp77_7 :
    ¬ ∀ i < 77, ((7 : ℕ) : ℤ) ^ 1 ∣ trZ 77 (zf_Rgen 77 * X ^ ((77 - 1) * i)) :=
  n77_pp_ppart (p := 7) (v := 1) (r1 := 11) (ph := 60) (ph1 := 10) (N := n77_pp_N77_7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA77 n77_pp_recB77
    n77_pp_main77 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc11_ok
    (by decide +kernel) n77_pp_rt77_eq (by decide +kernel)

/-- The matrix `N` for `r = 77`, `p = 11`. -/
def n77_pp_N77_11 : List (List ℤ) :=
  [[6, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 6, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 6, 3,
    3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 6, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 6, 3, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `11^1` does not divide all traces `Tr(R_77 ρ^{−i})`. -/
lemma n77_pp_pp77_11 :
    ¬ ∀ i < 77, ((11 : ℕ) : ℤ) ^ 1 ∣ trZ 77 (zf_Rgen 77 * X ^ ((77 - 1) * i)) :=
  n77_pp_ppart (p := 11) (v := 1) (r1 := 7) (ph := 60) (ph1 := 6) (N := n77_pp_N77_11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA77 n77_pp_recB77
    n77_pp_main77 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc7_ok
    (by decide +kernel) n77_pp_rt77_eq (by decide +kernel)

/-- `g_77 = 1`. -/
theorem n77_pp_gval77 : n77_pp_g 77 = 1 :=
  n77_pp_g_eq [(7,1),(11,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp77_7, n77_pp_pp77_11])

/-! ### `r = 79` -/

/-- The Ramanujan sums `c_{79}(k)`, `k < 79`. -/
def n77_pp_rt79 : List ℤ :=
  [78, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt79_eq : n77_pp_rt79 = (List.range 79).map (ram 79) := by decide +kernel

/-- The matrix `N` for `r = 79`, `p = 79`. -/
def n77_pp_N79_79 : List (List ℤ) :=
  [[78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `79^1` does not divide all traces `Tr(R_79 ρ^{−i})`. -/
lemma n77_pp_pp79_79 :
    ¬ ∀ i < 79, ((79 : ℕ) : ℤ) ^ 1 ∣ trZ 79 (zf_Rgen 79 * X ^ ((79 - 1) * i)) :=
  n77_pp_ppart (p := 79) (v := 1) (r1 := 1) (ph := 78) (ph1 := 1) (N := n77_pp_N79_79)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA79 n77_pp_recB79
    n77_pp_main79 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt79_eq (by decide +kernel)

/-- `g_79 = 1`. -/
theorem n77_pp_gval79 : n77_pp_g 79 = 1 :=
  n77_pp_g_eq [(79,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp79_79])
end MockTheta.N77
