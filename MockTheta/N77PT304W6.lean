module

public import MockTheta.N77PT304V
public import MockTheta.N77PT304Red
public import MockTheta.N77PT304H
import Mathlib.Tactic

/-!
# v273 Theorem 304: the values of `g_r` for `81 ≤ r ≤ 83`

For each `r`: the Ramanujan sums `c_r(k)`, and for each `p^v ∥ r` the matrix `N` of
`MockTheta.N77.n77_pp_ppart`; then `g_r = ∏ p^{v−1}` by `MockTheta.N77.n77_pp_g_eq`.
-/

@[expose] public section

open Polynomial QSeries.KronList QSeries.RamanujanSum MockTheta.Z2

namespace MockTheta.N77


/-! ### `r = 81` -/

/-- The Ramanujan sums `c_{81}(k)`, `k < 81`. -/
def n77_pp_rt81 : List ℤ :=
  [54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -27, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

lemma n77_pp_rt81_eq : n77_pp_rt81 = (List.range 81).map (ram 81) := by decide +kernel

/-- The matrix `N` for `r = 81`, `p = 3`. -/
def n77_pp_N81_3 : List (List ℤ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^4` does not divide all traces `Tr(R_81 ρ^{−i})`. -/
lemma n77_pp_pp81_3 :
    ¬ ∀ i < 81, ((3 : ℕ) : ℤ) ^ 4 ∣ trZ 81 (zf_Rgen 81 * X ^ ((81 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 4) (r1 := 1) (ph := 54) (ph1 := 1) (N := n77_pp_N81_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA81 n77_pp_recB81
    n77_pp_main81 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt81_eq (by decide +kernel)

/-- `g_81 = 27`. -/
theorem n77_pp_gval81 : n77_pp_g 81 = 27 :=
  n77_pp_g_eq [(3,4)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp81_3])

/-! ### `r = 83` -/

/-- The Ramanujan sums `c_{83}(k)`, `k < 83`. -/
def n77_pp_rt83 : List ℤ :=
  [82, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt83_eq : n77_pp_rt83 = (List.range 83).map (ram 83) := by decide +kernel

/-- The matrix `N` for `r = 83`, `p = 83`. -/
def n77_pp_N83_83 : List (List ℤ) :=
  [[82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `83^1` does not divide all traces `Tr(R_83 ρ^{−i})`. -/
lemma n77_pp_pp83_83 :
    ¬ ∀ i < 83, ((83 : ℕ) : ℤ) ^ 1 ∣ trZ 83 (zf_Rgen 83 * X ^ ((83 - 1) * i)) :=
  n77_pp_ppart (p := 83) (v := 1) (r1 := 1) (ph := 82) (ph1 := 1) (N := n77_pp_N83_83)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA83 n77_pp_recB83
    n77_pp_main83 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt83_eq (by decide +kernel)

/-- `g_83 = 1`. -/
theorem n77_pp_gval83 : n77_pp_g 83 = 1 :=
  n77_pp_g_eq [(83,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp83_83])
end MockTheta.N77
