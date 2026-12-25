module

public import MockTheta.N77PT304V
public import MockTheta.N77PT304Red
public import MockTheta.N77PT304C
public import MockTheta.N77PT304E
import Mathlib.Tactic

/-!
# v273 Theorem 304: the values of `g_r` for `47 ≤ r ≤ 69`

For each `r`: the Ramanujan sums `c_r(k)`, and for each `p^v ∥ r` the matrix `N` of
`MockTheta.N77.n77_pp_ppart`; then `g_r = ∏ p^{v−1}` by `MockTheta.N77.n77_pp_g_eq`.
-/

@[expose] public section

open Polynomial QSeries.KronList QSeries.RamanujanSum MockTheta.Z2

namespace MockTheta.N77


/-! ### `r = 47` -/

/-- The Ramanujan sums `c_{47}(k)`, `k < 47`. -/
def n77_pp_rt47 : List ℤ :=
  [46, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt47_eq : n77_pp_rt47 = (List.range 47).map (ram 47) := by decide +kernel

/-- The matrix `N` for `r = 47`, `p = 47`. -/
def n77_pp_N47_47 : List (List ℤ) :=
  [[46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `47^1` does not divide all traces `Tr(R_47 ρ^{−i})`. -/
lemma n77_pp_pp47_47 :
    ¬ ∀ i < 47, ((47 : ℕ) : ℤ) ^ 1 ∣ trZ 47 (zf_Rgen 47 * X ^ ((47 - 1) * i)) :=
  n77_pp_ppart (p := 47) (v := 1) (r1 := 1) (ph := 46) (ph1 := 1) (N := n77_pp_N47_47)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA47 n77_pp_recB47
    n77_pp_main47 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt47_eq (by decide +kernel)

/-- `g_47 = 1`. -/
theorem n77_pp_gval47 : n77_pp_g 47 = 1 :=
  n77_pp_g_eq [(47,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp47_47])

/-! ### `r = 49` -/

/-- The Ramanujan sums `c_{49}(k)`, `k < 49`. -/
def n77_pp_rt49 : List ℤ :=
  [42, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, -7, 0,
    0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 0, 0, 0]

lemma n77_pp_rt49_eq : n77_pp_rt49 = (List.range 49).map (ram 49) := by decide +kernel

/-- The matrix `N` for `r = 49`, `p = 7`. -/
def n77_pp_N49_7 : List (List ℤ) :=
  [[6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `7^2` does not divide all traces `Tr(R_49 ρ^{−i})`. -/
lemma n77_pp_pp49_7 :
    ¬ ∀ i < 49, ((7 : ℕ) : ℤ) ^ 2 ∣ trZ 49 (zf_Rgen 49 * X ^ ((49 - 1) * i)) :=
  n77_pp_ppart (p := 7) (v := 2) (r1 := 1) (ph := 42) (ph1 := 1) (N := n77_pp_N49_7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA49 n77_pp_recB49
    n77_pp_main49 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt49_eq (by decide +kernel)

/-- `g_49 = 7`. -/
theorem n77_pp_gval49 : n77_pp_g 49 = 7 :=
  n77_pp_g_eq [(7,2)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp49_7])

/-! ### `r = 51` -/

/-- The Ramanujan sums `c_{51}(k)`, `k < 51`. -/
def n77_pp_rt51 : List ℤ :=
  [32, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -16, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2,
    1, 1, -2, 1, 1, -2, -16, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1]

lemma n77_pp_rt51_eq : n77_pp_rt51 = (List.range 51).map (ram 51) := by decide +kernel

/-- The matrix `N` for `r = 51`, `p = 3`. -/
def n77_pp_N51_3 : List (List ℤ) :=
  [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]]

/-- `3^1` does not divide all traces `Tr(R_51 ρ^{−i})`. -/
lemma n77_pp_pp51_3 :
    ¬ ∀ i < 51, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 51 (zf_Rgen 51 * X ^ ((51 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 17) (ph := 32) (ph1 := 16) (N := n77_pp_N51_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA51 n77_pp_recB51
    n77_pp_main51 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc17_ok
    (by decide +kernel) n77_pp_rt51_eq (by decide +kernel)

/-- The matrix `N` for `r = 51`, `p = 17`. -/
def n77_pp_N51_17 : List (List ℤ) :=
  [[5, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [11, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]]

/-- `17^1` does not divide all traces `Tr(R_51 ρ^{−i})`. -/
lemma n77_pp_pp51_17 :
    ¬ ∀ i < 51, ((17 : ℕ) : ℤ) ^ 1 ∣ trZ 51 (zf_Rgen 51 * X ^ ((51 - 1) * i)) :=
  n77_pp_ppart (p := 17) (v := 1) (r1 := 3) (ph := 32) (ph1 := 2) (N := n77_pp_N51_17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA51 n77_pp_recB51
    n77_pp_main51 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt51_eq (by decide +kernel)

/-- `g_51 = 1`. -/
theorem n77_pp_gval51 : n77_pp_g 51 = 1 :=
  n77_pp_g_eq [(3,1),(17,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp51_3, n77_pp_pp51_17])

/-! ### `r = 53` -/

/-- The Ramanujan sums `c_{53}(k)`, `k < 53`. -/
def n77_pp_rt53 : List ℤ :=
  [52, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1]

lemma n77_pp_rt53_eq : n77_pp_rt53 = (List.range 53).map (ram 53) := by decide +kernel

/-- The matrix `N` for `r = 53`, `p = 53`. -/
def n77_pp_N53_53 : List (List ℤ) :=
  [[52, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `53^1` does not divide all traces `Tr(R_53 ρ^{−i})`. -/
lemma n77_pp_pp53_53 :
    ¬ ∀ i < 53, ((53 : ℕ) : ℤ) ^ 1 ∣ trZ 53 (zf_Rgen 53 * X ^ ((53 - 1) * i)) :=
  n77_pp_ppart (p := 53) (v := 1) (r1 := 1) (ph := 52) (ph1 := 1) (N := n77_pp_N53_53)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA53 n77_pp_recB53
    n77_pp_main53 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt53_eq (by decide +kernel)

/-- `g_53 = 1`. -/
theorem n77_pp_gval53 : n77_pp_g 53 = 1 :=
  n77_pp_g_eq [(53,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp53_53])

/-! ### `r = 55` -/

/-- The Ramanujan sums `c_{55}(k)`, `k < 55`. -/
def n77_pp_rt55 : List ℤ :=
  [40, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, -10, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, -10, 1, 1, -4, 1, 1, 1,
    1, -4, 1, 1, -10, 1, -4, 1, 1, 1, 1, -4, 1, 1, 1, -10, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1]

lemma n77_pp_rt55_eq : n77_pp_rt55 = (List.range 55).map (ram 55) := by decide +kernel

/-- The matrix `N` for `r = 55`, `p = 5`. -/
def n77_pp_N55_5 : List (List ℤ) :=
  [[3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 3, 4, 4, 4, 4, 4, 4,
    4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 4, 4, 3, 4,
    4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 4, 4, 4,
    4, 4, 4, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_55 ρ^{−i})`. -/
lemma n77_pp_pp55_5 :
    ¬ ∀ i < 55, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 55 (zf_Rgen 55 * X ^ ((55 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 11) (ph := 40) (ph1 := 10) (N := n77_pp_N55_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA55 n77_pp_recB55
    n77_pp_main55 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc11_ok
    (by decide +kernel) n77_pp_rt55_eq (by decide +kernel)

/-- The matrix `N` for `r = 55`, `p = 11`. -/
def n77_pp_N55_11 : List (List ℤ) :=
  [[4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `11^1` does not divide all traces `Tr(R_55 ρ^{−i})`. -/
lemma n77_pp_pp55_11 :
    ¬ ∀ i < 55, ((11 : ℕ) : ℤ) ^ 1 ∣ trZ 55 (zf_Rgen 55 * X ^ ((55 - 1) * i)) :=
  n77_pp_ppart (p := 11) (v := 1) (r1 := 5) (ph := 40) (ph1 := 4) (N := n77_pp_N55_11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA55 n77_pp_recB55
    n77_pp_main55 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc5_ok
    (by decide +kernel) n77_pp_rt55_eq (by decide +kernel)

/-- `g_55 = 1`. -/
theorem n77_pp_gval55 : n77_pp_g 55 = 1 :=
  n77_pp_g_eq [(5,1),(11,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp55_5, n77_pp_pp55_11])

/-! ### `r = 57` -/

/-- The Ramanujan sums `c_{57}(k)`, `k < 57`. -/
def n77_pp_rt57 : List ℤ :=
  [36, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -18, 1, -2, 1, 1, -2, 1, 1, -2,
    1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -18, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1,
    1]

lemma n77_pp_rt57_eq : n77_pp_rt57 = (List.range 57).map (ram 57) := by decide +kernel

/-- The matrix `N` for `r = 57`, `p = 3`. -/
def n77_pp_N57_3 : List (List ℤ) :=
  [[1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2,
    2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 1, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1,
    2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_57 ρ^{−i})`. -/
lemma n77_pp_pp57_3 :
    ¬ ∀ i < 57, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 57 (zf_Rgen 57 * X ^ ((57 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 19) (ph := 36) (ph1 := 18) (N := n77_pp_N57_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA57 n77_pp_recB57
    n77_pp_main57 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc19_ok
    (by decide +kernel) n77_pp_rt57_eq (by decide +kernel)

/-- The matrix `N` for `r = 57`, `p = 19`. -/
def n77_pp_N57_19 : List (List ℤ) :=
  [[12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 12, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `19^1` does not divide all traces `Tr(R_57 ρ^{−i})`. -/
lemma n77_pp_pp57_19 :
    ¬ ∀ i < 57, ((19 : ℕ) : ℤ) ^ 1 ∣ trZ 57 (zf_Rgen 57 * X ^ ((57 - 1) * i)) :=
  n77_pp_ppart (p := 19) (v := 1) (r1 := 3) (ph := 36) (ph1 := 2) (N := n77_pp_N57_19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA57 n77_pp_recB57
    n77_pp_main57 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt57_eq (by decide +kernel)

/-- `g_57 = 1`. -/
theorem n77_pp_gval57 : n77_pp_g 57 = 1 :=
  n77_pp_g_eq [(3,1),(19,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp57_3, n77_pp_pp57_19])

/-! ### `r = 59` -/

/-- The Ramanujan sums `c_{59}(k)`, `k < 59`. -/
def n77_pp_rt59 : List ℤ :=
  [58, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt59_eq : n77_pp_rt59 = (List.range 59).map (ram 59) := by decide +kernel

/-- The matrix `N` for `r = 59`, `p = 59`. -/
def n77_pp_N59_59 : List (List ℤ) :=
  [[58, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `59^1` does not divide all traces `Tr(R_59 ρ^{−i})`. -/
lemma n77_pp_pp59_59 :
    ¬ ∀ i < 59, ((59 : ℕ) : ℤ) ^ 1 ∣ trZ 59 (zf_Rgen 59 * X ^ ((59 - 1) * i)) :=
  n77_pp_ppart (p := 59) (v := 1) (r1 := 1) (ph := 58) (ph1 := 1) (N := n77_pp_N59_59)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA59 n77_pp_recB59
    n77_pp_main59 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt59_eq (by decide +kernel)

/-- `g_59 = 1`. -/
theorem n77_pp_gval59 : n77_pp_g 59 = 1 :=
  n77_pp_g_eq [(59,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp59_59])

/-! ### `r = 61` -/

/-- The Ramanujan sums `c_{61}(k)`, `k < 61`. -/
def n77_pp_rt61 : List ℤ :=
  [60, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt61_eq : n77_pp_rt61 = (List.range 61).map (ram 61) := by decide +kernel

/-- The matrix `N` for `r = 61`, `p = 61`. -/
def n77_pp_N61_61 : List (List ℤ) :=
  [[60, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `61^1` does not divide all traces `Tr(R_61 ρ^{−i})`. -/
lemma n77_pp_pp61_61 :
    ¬ ∀ i < 61, ((61 : ℕ) : ℤ) ^ 1 ∣ trZ 61 (zf_Rgen 61 * X ^ ((61 - 1) * i)) :=
  n77_pp_ppart (p := 61) (v := 1) (r1 := 1) (ph := 60) (ph1 := 1) (N := n77_pp_N61_61)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA61 n77_pp_recB61
    n77_pp_main61 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt61_eq (by decide +kernel)

/-- `g_61 = 1`. -/
theorem n77_pp_gval61 : n77_pp_g 61 = 1 :=
  n77_pp_g_eq [(61,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp61_61])

/-! ### `r = 63` -/

/-- The Ramanujan sums `c_{63}(k)`, `k < 63`. -/
def n77_pp_rt63 : List ℤ :=
  [36, 0, 0, 3, 0, 0, 3, 0, 0, -6, 0, 0, 3, 0, 0, 3, 0, 0, -6, 0, 0, -18, 0, 0, 3, 0, 0, -6, 0, 0,
    3, 0, 0, 3, 0, 0, -6, 0, 0, 3, 0, 0, -18, 0, 0, -6, 0, 0, 3, 0, 0, 3, 0, 0, -6, 0, 0, 3, 0, 0,
    3, 0, 0]

lemma n77_pp_rt63_eq : n77_pp_rt63 = (List.range 63).map (ram 63) := by decide +kernel

/-- The matrix `N` for `r = 63`, `p = 3`. -/
def n77_pp_N63_3 : List (List ℤ) :=
  [[2, 0, 2, 0, 0, 2, 1, 2, 2, 0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 2, 0, 0, 2, 1, 0, 1, 0, 0, 2, 0, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 0, 1, 0, 0, 2, 1, 0, 2, 2, 0, 2, 0, 1, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 0, 2, 2, 0, 2, 1, 0, 2, 0, 2, 2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [1, 0, 2, 1, 2, 2, 2, 0, 2, 1, 0, 1, 1, 1, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 1, 2, 0, 1, 1, 1, 1, 2, 0, 1, 2, 2, 2, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]]

/-- `3^2` does not divide all traces `Tr(R_63 ρ^{−i})`. -/
lemma n77_pp_pp63_3 :
    ¬ ∀ i < 63, ((3 : ℕ) : ℤ) ^ 2 ∣ trZ 63 (zf_Rgen 63 * X ^ ((63 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 2) (r1 := 7) (ph := 36) (ph1 := 6) (N := n77_pp_N63_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA63 n77_pp_recB63
    n77_pp_main63 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc7_ok
    (by decide +kernel) n77_pp_rt63_eq (by decide +kernel)

/-- The matrix `N` for `r = 63`, `p = 7`. -/
def n77_pp_N63_7 : List (List ℤ) :=
  [[6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 0, 6, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [3, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 3, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [0, 0, 3, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]]

/-- `7^1` does not divide all traces `Tr(R_63 ρ^{−i})`. -/
lemma n77_pp_pp63_7 :
    ¬ ∀ i < 63, ((7 : ℕ) : ℤ) ^ 1 ∣ trZ 63 (zf_Rgen 63 * X ^ ((63 - 1) * i)) :=
  n77_pp_ppart (p := 7) (v := 1) (r1 := 9) (ph := 36) (ph1 := 6) (N := n77_pp_N63_7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA63 n77_pp_recB63
    n77_pp_main63 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc9_ok
    (by decide +kernel) n77_pp_rt63_eq (by decide +kernel)

/-- `g_63 = 3`. -/
theorem n77_pp_gval63 : n77_pp_g 63 = 3 :=
  n77_pp_g_eq [(3,2),(7,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp63_3, n77_pp_pp63_7])

/-! ### `r = 65` -/

/-- The Ramanujan sums `c_{65}(k)`, `k < 65`. -/
def n77_pp_rt65 : List ℤ :=
  [48, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, 1, -12, 1, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, -12, 1, 1,
    1, -4, 1, 1, 1, 1, -4, 1, 1, 1, -12, -4, 1, 1, 1, 1, -4, 1, 1, 1, 1, -4, 1, -12, 1, 1, -4, 1,
    1, 1, 1, -4, 1, 1, 1, 1]

lemma n77_pp_rt65_eq : n77_pp_rt65 = (List.range 65).map (ram 65) := by decide +kernel

/-- The matrix `N` for `r = 65`, `p = 5`. -/
def n77_pp_N65_5 : List (List ℤ) :=
  [[1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 3, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
    3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_65 ρ^{−i})`. -/
lemma n77_pp_pp65_5 :
    ¬ ∀ i < 65, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 65 (zf_Rgen 65 * X ^ ((65 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 13) (ph := 48) (ph1 := 12) (N := n77_pp_N65_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA65 n77_pp_recB65
    n77_pp_main65 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc13_ok
    (by decide +kernel) n77_pp_rt65_eq (by decide +kernel)

/-- The matrix `N` for `r = 65`, `p = 13`. -/
def n77_pp_N65_13 : List (List ℤ) :=
  [[10, 5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0], [5, 10, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], [5, 5, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], [5, 5, 5, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]]

/-- `13^1` does not divide all traces `Tr(R_65 ρ^{−i})`. -/
lemma n77_pp_pp65_13 :
    ¬ ∀ i < 65, ((13 : ℕ) : ℤ) ^ 1 ∣ trZ 65 (zf_Rgen 65 * X ^ ((65 - 1) * i)) :=
  n77_pp_ppart (p := 13) (v := 1) (r1 := 5) (ph := 48) (ph1 := 4) (N := n77_pp_N65_13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA65 n77_pp_recB65
    n77_pp_main65 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc5_ok
    (by decide +kernel) n77_pp_rt65_eq (by decide +kernel)

/-- `g_65 = 1`. -/
theorem n77_pp_gval65 : n77_pp_g 65 = 1 :=
  n77_pp_g_eq [(5,1),(13,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp65_5, n77_pp_pp65_13])

/-! ### `r = 67` -/

/-- The Ramanujan sums `c_{67}(k)`, `k < 67`. -/
def n77_pp_rt67 : List ℤ :=
  [66, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt67_eq : n77_pp_rt67 = (List.range 67).map (ram 67) := by decide +kernel

/-- The matrix `N` for `r = 67`, `p = 67`. -/
def n77_pp_N67_67 : List (List ℤ) :=
  [[66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]]

/-- `67^1` does not divide all traces `Tr(R_67 ρ^{−i})`. -/
lemma n77_pp_pp67_67 :
    ¬ ∀ i < 67, ((67 : ℕ) : ℤ) ^ 1 ∣ trZ 67 (zf_Rgen 67 * X ^ ((67 - 1) * i)) :=
  n77_pp_ppart (p := 67) (v := 1) (r1 := 1) (ph := 66) (ph1 := 1) (N := n77_pp_N67_67)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA67 n77_pp_recB67
    n77_pp_main67 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt67_eq (by decide +kernel)

/-- `g_67 = 1`. -/
theorem n77_pp_gval67 : n77_pp_g 67 = 1 :=
  n77_pp_g_eq [(67,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp67_67])

/-! ### `r = 69` -/

/-- The Ramanujan sums `c_{69}(k)`, `k < 69`. -/
def n77_pp_rt69 : List ℤ :=
  [44, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -22, -2, 1, 1, -2,
    1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -22, 1, -2, 1, 1, -2, 1, 1, -2, 1,
    1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1]

lemma n77_pp_rt69_eq : n77_pp_rt69 = (List.range 69).map (ram 69) := by decide +kernel

/-- The matrix `N` for `r = 69`, `p = 3`. -/
def n77_pp_N69_3 : List (List ℤ) :=
  [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_69 ρ^{−i})`. -/
lemma n77_pp_pp69_3 :
    ¬ ∀ i < 69, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 69 (zf_Rgen 69 * X ^ ((69 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 23) (ph := 44) (ph1 := 22) (N := n77_pp_N69_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA69 n77_pp_recB69
    n77_pp_main69 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc23_ok
    (by decide +kernel) n77_pp_rt69_eq (by decide +kernel)

/-- The matrix `N` for `r = 69`, `p = 23`. -/
def n77_pp_N69_23 : List (List ℤ) :=
  [[7, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0], [15, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `23^1` does not divide all traces `Tr(R_69 ρ^{−i})`. -/
lemma n77_pp_pp69_23 :
    ¬ ∀ i < 69, ((23 : ℕ) : ℤ) ^ 1 ∣ trZ 69 (zf_Rgen 69 * X ^ ((69 - 1) * i)) :=
  n77_pp_ppart (p := 23) (v := 1) (r1 := 3) (ph := 44) (ph1 := 2) (N := n77_pp_N69_23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA69 n77_pp_recB69
    n77_pp_main69 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt69_eq (by decide +kernel)

/-- `g_69 = 1`. -/
theorem n77_pp_gval69 : n77_pp_g 69 = 1 :=
  n77_pp_g_eq [(3,1),(23,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp69_3, n77_pp_pp69_23])
end MockTheta.N77
