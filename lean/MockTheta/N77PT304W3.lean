module

public import MockTheta.N77PT304V
public import MockTheta.N77PT304Red
public import MockTheta.N77PT304F
import Mathlib.Tactic

/-!
# v273 Theorem 304: the values of `g_r` for `71 ≤ r ≤ 75`

For each `r`: the Ramanujan sums `c_r(k)`, and for each `p^v ∥ r` the matrix `N` of
`MockTheta.N77.n77_pp_ppart`; then `g_r = ∏ p^{v−1}` by `MockTheta.N77.n77_pp_g_eq`.
-/

@[expose] public section

open Polynomial QSeries.KronList QSeries.RamanujanSum MockTheta.Z2

namespace MockTheta.N77


/-! ### `r = 71` -/

/-- The Ramanujan sums `c_{71}(k)`, `k < 71`. -/
def n77_pp_rt71 : List ℤ :=
  [70, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt71_eq : n77_pp_rt71 = (List.range 71).map (ram 71) := by decide +kernel

/-- The matrix `N` for `r = 71`, `p = 71`. -/
def n77_pp_N71_71 : List (List ℤ) :=
  [[70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]]

/-- `71^1` does not divide all traces `Tr(R_71 ρ^{−i})`. -/
lemma n77_pp_pp71_71 :
    ¬ ∀ i < 71, ((71 : ℕ) : ℤ) ^ 1 ∣ trZ 71 (zf_Rgen 71 * X ^ ((71 - 1) * i)) :=
  n77_pp_ppart (p := 71) (v := 1) (r1 := 1) (ph := 70) (ph1 := 1) (N := n77_pp_N71_71)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA71 n77_pp_recB71
    n77_pp_main71 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt71_eq (by decide +kernel)

/-- `g_71 = 1`. -/
theorem n77_pp_gval71 : n77_pp_g 71 = 1 :=
  n77_pp_g_eq [(71,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp71_71])

/-! ### `r = 73` -/

/-- The Ramanujan sums `c_{73}(k)`, `k < 73`. -/
def n77_pp_rt73 : List ℤ :=
  [72, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1]

lemma n77_pp_rt73_eq : n77_pp_rt73 = (List.range 73).map (ram 73) := by decide +kernel

/-- The matrix `N` for `r = 73`, `p = 73`. -/
def n77_pp_N73_73 : List (List ℤ) :=
  [[72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `73^1` does not divide all traces `Tr(R_73 ρ^{−i})`. -/
lemma n77_pp_pp73_73 :
    ¬ ∀ i < 73, ((73 : ℕ) : ℤ) ^ 1 ∣ trZ 73 (zf_Rgen 73 * X ^ ((73 - 1) * i)) :=
  n77_pp_ppart (p := 73) (v := 1) (r1 := 1) (ph := 72) (ph1 := 1) (N := n77_pp_N73_73)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA73 n77_pp_recB73
    n77_pp_main73 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt73_eq (by decide +kernel)

/-- `g_73 = 1`. -/
theorem n77_pp_gval73 : n77_pp_g 73 = 1 :=
  n77_pp_g_eq [(73,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp73_73])

/-! ### `r = 75` -/

/-- The Ramanujan sums `c_{75}(k)`, `k < 75`. -/
def n77_pp_rt75 : List ℤ :=
  [40, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, -10, 0, 0, 0, 0, 5, 0, 0, 0, 0, -20, 0, 0, 0, 0,
    -10, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0, -10, 0, 0, 0, 0, -20, 0, 0, 0, 0, 5, 0, 0, 0, 0,
    -10, 0, 0, 0, 0, 5, 0, 0, 0, 0, 5, 0, 0, 0, 0]

lemma n77_pp_rt75_eq : n77_pp_rt75 = (List.range 75).map (ram 75) := by decide +kernel

/-- The matrix `N` for `r = 75`, `p = 3`. -/
def n77_pp_N75_3 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 2,
    0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0,
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 2, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0,
    2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0,
    0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_75 ρ^{−i})`. -/
lemma n77_pp_pp75_3 :
    ¬ ∀ i < 75, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 75 (zf_Rgen 75 * X ^ ((75 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 25) (ph := 40) (ph1 := 20) (N := n77_pp_N75_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA75 n77_pp_recB75
    n77_pp_main75 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc25_ok
    (by decide +kernel) n77_pp_rt75_eq (by decide +kernel)

/-- The matrix `N` for `r = 75`, `p = 5`. -/
def n77_pp_N75_5 : List (List ℤ) :=
  [[3, 3, 4, 3, 3, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 2, 2, 1, 4, 3, 3, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^2` does not divide all traces `Tr(R_75 ρ^{−i})`. -/
lemma n77_pp_pp75_5 :
    ¬ ∀ i < 75, ((5 : ℕ) : ℤ) ^ 2 ∣ trZ 75 (zf_Rgen 75 * X ^ ((75 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 2) (r1 := 3) (ph := 40) (ph1 := 2) (N := n77_pp_N75_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA75 n77_pp_recB75
    n77_pp_main75 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt75_eq (by decide +kernel)

/-- `g_75 = 5`. -/
theorem n77_pp_gval75 : n77_pp_g 75 = 5 :=
  n77_pp_g_eq [(3,1),(5,2)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp75_3, n77_pp_pp75_5])
end MockTheta.N77
