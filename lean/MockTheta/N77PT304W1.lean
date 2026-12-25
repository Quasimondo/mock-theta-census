module

public import MockTheta.N77PT304V
public import MockTheta.N77PT304Red
public import MockTheta.N77PT304A
public import MockTheta.N77PT304B
import Mathlib.Tactic

/-!
# v273 Theorem 304: the values of `g_r` for `5 ≤ r ≤ 45`

For each `r`: the Ramanujan sums `c_r(k)`, and for each `p^v ∥ r` the matrix `N` of
`MockTheta.N77.n77_pp_ppart`; then `g_r = ∏ p^{v−1}` by `MockTheta.N77.n77_pp_g_eq`.
-/

@[expose] public section

open Polynomial QSeries.KronList QSeries.RamanujanSum MockTheta.Z2

namespace MockTheta.N77


/-! ### `r = 5` -/

/-- The Ramanujan sums `c_{5}(k)`, `k < 5`. -/
def n77_pp_rt5 : List ℤ :=
  [4, -1, -1, -1, -1]

lemma n77_pp_rt5_eq : n77_pp_rt5 = (List.range 5).map (ram 5) := by decide +kernel

/-- The matrix `N` for `r = 5`, `p = 5`. -/
def n77_pp_N5_5 : List (List ℤ) :=
  [[4, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_5 ρ^{−i})`. -/
lemma n77_pp_pp5_5 :
    ¬ ∀ i < 5, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 5 (zf_Rgen 5 * X ^ ((5 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 1) (ph := 4) (ph1 := 1) (N := n77_pp_N5_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA5 n77_pp_recB5
    n77_pp_main5 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt5_eq (by decide +kernel)

/-- `g_5 = 1`. -/
theorem n77_pp_gval5 : n77_pp_g 5 = 1 :=
  n77_pp_g_eq [(5,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp5_5])

/-! ### `r = 9` -/

/-- The Ramanujan sums `c_{9}(k)`, `k < 9`. -/
def n77_pp_rt9 : List ℤ :=
  [6, 0, 0, -3, 0, 0, -3, 0, 0]

lemma n77_pp_rt9_eq : n77_pp_rt9 = (List.range 9).map (ram 9) := by decide +kernel

/-- The matrix `N` for `r = 9`, `p = 3`. -/
def n77_pp_N9_3 : List (List ℤ) :=
  [[2, 2, 2, 0, 0, 0, 0, 0, 0]]

/-- `3^2` does not divide all traces `Tr(R_9 ρ^{−i})`. -/
lemma n77_pp_pp9_3 :
    ¬ ∀ i < 9, ((3 : ℕ) : ℤ) ^ 2 ∣ trZ 9 (zf_Rgen 9 * X ^ ((9 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 2) (r1 := 1) (ph := 6) (ph1 := 1) (N := n77_pp_N9_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA9 n77_pp_recB9
    n77_pp_main9 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt9_eq (by decide +kernel)

/-- `g_9 = 3`. -/
theorem n77_pp_gval9 : n77_pp_g 9 = 3 :=
  n77_pp_g_eq [(3,2)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp9_3])

/-! ### `r = 11` -/

/-- The Ramanujan sums `c_{11}(k)`, `k < 11`. -/
def n77_pp_rt11 : List ℤ :=
  [10, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt11_eq : n77_pp_rt11 = (List.range 11).map (ram 11) := by decide +kernel

/-- The matrix `N` for `r = 11`, `p = 11`. -/
def n77_pp_N11_11 : List (List ℤ) :=
  [[10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `11^1` does not divide all traces `Tr(R_11 ρ^{−i})`. -/
lemma n77_pp_pp11_11 :
    ¬ ∀ i < 11, ((11 : ℕ) : ℤ) ^ 1 ∣ trZ 11 (zf_Rgen 11 * X ^ ((11 - 1) * i)) :=
  n77_pp_ppart (p := 11) (v := 1) (r1 := 1) (ph := 10) (ph1 := 1) (N := n77_pp_N11_11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA11 n77_pp_recB11
    n77_pp_main11 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt11_eq (by decide +kernel)

/-- `g_11 = 1`. -/
theorem n77_pp_gval11 : n77_pp_g 11 = 1 :=
  n77_pp_g_eq [(11,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp11_11])

/-! ### `r = 13` -/

/-- The Ramanujan sums `c_{13}(k)`, `k < 13`. -/
def n77_pp_rt13 : List ℤ :=
  [12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt13_eq : n77_pp_rt13 = (List.range 13).map (ram 13) := by decide +kernel

/-- The matrix `N` for `r = 13`, `p = 13`. -/
def n77_pp_N13_13 : List (List ℤ) :=
  [[12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `13^1` does not divide all traces `Tr(R_13 ρ^{−i})`. -/
lemma n77_pp_pp13_13 :
    ¬ ∀ i < 13, ((13 : ℕ) : ℤ) ^ 1 ∣ trZ 13 (zf_Rgen 13 * X ^ ((13 - 1) * i)) :=
  n77_pp_ppart (p := 13) (v := 1) (r1 := 1) (ph := 12) (ph1 := 1) (N := n77_pp_N13_13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA13 n77_pp_recB13
    n77_pp_main13 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt13_eq (by decide +kernel)

/-- `g_13 = 1`. -/
theorem n77_pp_gval13 : n77_pp_g 13 = 1 :=
  n77_pp_g_eq [(13,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp13_13])

/-! ### `r = 15` -/

/-- The Ramanujan sums `c_{15}(k)`, `k < 15`. -/
def n77_pp_rt15 : List ℤ :=
  [8, 1, 1, -2, 1, -4, -2, 1, 1, -2, -4, 1, -2, 1, 1]

lemma n77_pp_rt15_eq : n77_pp_rt15 = (List.range 15).map (ram 15) := by decide +kernel

/-- The matrix `N` for `r = 15`, `p = 3`. -/
def n77_pp_N15_3 : List (List ℤ) :=
  [[2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_15 ρ^{−i})`. -/
lemma n77_pp_pp15_3 :
    ¬ ∀ i < 15, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 15 (zf_Rgen 15 * X ^ ((15 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 5) (ph := 8) (ph1 := 4) (N := n77_pp_N15_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA15 n77_pp_recB15
    n77_pp_main15 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc5_ok
    (by decide +kernel) n77_pp_rt15_eq (by decide +kernel)

/-- The matrix `N` for `r = 15`, `p = 5`. -/
def n77_pp_N15_5 : List (List ℤ) :=
  [[1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_15 ρ^{−i})`. -/
lemma n77_pp_pp15_5 :
    ¬ ∀ i < 15, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 15 (zf_Rgen 15 * X ^ ((15 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 3) (ph := 8) (ph1 := 2) (N := n77_pp_N15_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA15 n77_pp_recB15
    n77_pp_main15 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt15_eq (by decide +kernel)

/-- `g_15 = 1`. -/
theorem n77_pp_gval15 : n77_pp_g 15 = 1 :=
  n77_pp_g_eq [(3,1),(5,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp15_3, n77_pp_pp15_5])

/-! ### `r = 17` -/

/-- The Ramanujan sums `c_{17}(k)`, `k < 17`. -/
def n77_pp_rt17 : List ℤ :=
  [16, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt17_eq : n77_pp_rt17 = (List.range 17).map (ram 17) := by decide +kernel

/-- The matrix `N` for `r = 17`, `p = 17`. -/
def n77_pp_N17_17 : List (List ℤ) :=
  [[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `17^1` does not divide all traces `Tr(R_17 ρ^{−i})`. -/
lemma n77_pp_pp17_17 :
    ¬ ∀ i < 17, ((17 : ℕ) : ℤ) ^ 1 ∣ trZ 17 (zf_Rgen 17 * X ^ ((17 - 1) * i)) :=
  n77_pp_ppart (p := 17) (v := 1) (r1 := 1) (ph := 16) (ph1 := 1) (N := n77_pp_N17_17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA17 n77_pp_recB17
    n77_pp_main17 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt17_eq (by decide +kernel)

/-- `g_17 = 1`. -/
theorem n77_pp_gval17 : n77_pp_g 17 = 1 :=
  n77_pp_g_eq [(17,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp17_17])

/-! ### `r = 19` -/

/-- The Ramanujan sums `c_{19}(k)`, `k < 19`. -/
def n77_pp_rt19 : List ℤ :=
  [18, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt19_eq : n77_pp_rt19 = (List.range 19).map (ram 19) := by decide +kernel

/-- The matrix `N` for `r = 19`, `p = 19`. -/
def n77_pp_N19_19 : List (List ℤ) :=
  [[18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `19^1` does not divide all traces `Tr(R_19 ρ^{−i})`. -/
lemma n77_pp_pp19_19 :
    ¬ ∀ i < 19, ((19 : ℕ) : ℤ) ^ 1 ∣ trZ 19 (zf_Rgen 19 * X ^ ((19 - 1) * i)) :=
  n77_pp_ppart (p := 19) (v := 1) (r1 := 1) (ph := 18) (ph1 := 1) (N := n77_pp_N19_19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA19 n77_pp_recB19
    n77_pp_main19 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt19_eq (by decide +kernel)

/-- `g_19 = 1`. -/
theorem n77_pp_gval19 : n77_pp_g 19 = 1 :=
  n77_pp_g_eq [(19,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp19_19])

/-! ### `r = 21` -/

/-- The Ramanujan sums `c_{21}(k)`, `k < 21`. -/
def n77_pp_rt21 : List ℤ :=
  [12, 1, 1, -2, 1, 1, -2, -6, 1, -2, 1, 1, -2, 1, -6, -2, 1, 1, -2, 1, 1]

lemma n77_pp_rt21_eq : n77_pp_rt21 = (List.range 21).map (ram 21) := by decide +kernel

/-- The matrix `N` for `r = 21`, `p = 3`. -/
def n77_pp_N21_3 : List (List ℤ) :=
  [[1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 1, 2, 2, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [2, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 1, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_21 ρ^{−i})`. -/
lemma n77_pp_pp21_3 :
    ¬ ∀ i < 21, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 21 (zf_Rgen 21 * X ^ ((21 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 7) (ph := 12) (ph1 := 6) (N := n77_pp_N21_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA21 n77_pp_recB21
    n77_pp_main21 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc7_ok
    (by decide +kernel) n77_pp_rt21_eq (by decide +kernel)

/-- The matrix `N` for `r = 21`, `p = 7`. -/
def n77_pp_N21_7 : List (List ℤ) :=
  [[4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 4, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `7^1` does not divide all traces `Tr(R_21 ρ^{−i})`. -/
lemma n77_pp_pp21_7 :
    ¬ ∀ i < 21, ((7 : ℕ) : ℤ) ^ 1 ∣ trZ 21 (zf_Rgen 21 * X ^ ((21 - 1) * i)) :=
  n77_pp_ppart (p := 7) (v := 1) (r1 := 3) (ph := 12) (ph1 := 2) (N := n77_pp_N21_7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA21 n77_pp_recB21
    n77_pp_main21 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt21_eq (by decide +kernel)

/-- `g_21 = 1`. -/
theorem n77_pp_gval21 : n77_pp_g 21 = 1 :=
  n77_pp_g_eq [(3,1),(7,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp21_3, n77_pp_pp21_7])

/-! ### `r = 23` -/

/-- The Ramanujan sums `c_{23}(k)`, `k < 23`. -/
def n77_pp_rt23 : List ℤ :=
  [22, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt23_eq : n77_pp_rt23 = (List.range 23).map (ram 23) := by decide +kernel

/-- The matrix `N` for `r = 23`, `p = 23`. -/
def n77_pp_N23_23 : List (List ℤ) :=
  [[22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `23^1` does not divide all traces `Tr(R_23 ρ^{−i})`. -/
lemma n77_pp_pp23_23 :
    ¬ ∀ i < 23, ((23 : ℕ) : ℤ) ^ 1 ∣ trZ 23 (zf_Rgen 23 * X ^ ((23 - 1) * i)) :=
  n77_pp_ppart (p := 23) (v := 1) (r1 := 1) (ph := 22) (ph1 := 1) (N := n77_pp_N23_23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA23 n77_pp_recB23
    n77_pp_main23 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt23_eq (by decide +kernel)

/-- `g_23 = 1`. -/
theorem n77_pp_gval23 : n77_pp_g 23 = 1 :=
  n77_pp_g_eq [(23,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp23_23])

/-! ### `r = 25` -/

/-- The Ramanujan sums `c_{25}(k)`, `k < 25`. -/
def n77_pp_rt25 : List ℤ :=
  [20, 0, 0, 0, 0, -5, 0, 0, 0, 0, -5, 0, 0, 0, 0, -5, 0, 0, 0, 0, -5, 0, 0, 0, 0]

lemma n77_pp_rt25_eq : n77_pp_rt25 = (List.range 25).map (ram 25) := by decide +kernel

/-- The matrix `N` for `r = 25`, `p = 5`. -/
def n77_pp_N25_5 : List (List ℤ) :=
  [[4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^2` does not divide all traces `Tr(R_25 ρ^{−i})`. -/
lemma n77_pp_pp25_5 :
    ¬ ∀ i < 25, ((5 : ℕ) : ℤ) ^ 2 ∣ trZ 25 (zf_Rgen 25 * X ^ ((25 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 2) (r1 := 1) (ph := 20) (ph1 := 1) (N := n77_pp_N25_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA25 n77_pp_recB25
    n77_pp_main25 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt25_eq (by decide +kernel)

/-- `g_25 = 5`. -/
theorem n77_pp_gval25 : n77_pp_g 25 = 5 :=
  n77_pp_g_eq [(5,2)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp25_5])

/-! ### `r = 27` -/

/-- The Ramanujan sums `c_{27}(k)`, `k < 27`. -/
def n77_pp_rt27 : List ℤ :=
  [18, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0]

lemma n77_pp_rt27_eq : n77_pp_rt27 = (List.range 27).map (ram 27) := by decide +kernel

/-- The matrix `N` for `r = 27`, `p = 3`. -/
def n77_pp_N27_3 : List (List ℤ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^3` does not divide all traces `Tr(R_27 ρ^{−i})`. -/
lemma n77_pp_pp27_3 :
    ¬ ∀ i < 27, ((3 : ℕ) : ℤ) ^ 3 ∣ trZ 27 (zf_Rgen 27 * X ^ ((27 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 3) (r1 := 1) (ph := 18) (ph1 := 1) (N := n77_pp_N27_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA27 n77_pp_recB27
    n77_pp_main27 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt27_eq (by decide +kernel)

/-- `g_27 = 9`. -/
theorem n77_pp_gval27 : n77_pp_g 27 = 9 :=
  n77_pp_g_eq [(3,3)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp27_3])

/-! ### `r = 29` -/

/-- The Ramanujan sums `c_{29}(k)`, `k < 29`. -/
def n77_pp_rt29 : List ℤ :=
  [28, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1]

lemma n77_pp_rt29_eq : n77_pp_rt29 = (List.range 29).map (ram 29) := by decide +kernel

/-- The matrix `N` for `r = 29`, `p = 29`. -/
def n77_pp_N29_29 : List (List ℤ) :=
  [[28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `29^1` does not divide all traces `Tr(R_29 ρ^{−i})`. -/
lemma n77_pp_pp29_29 :
    ¬ ∀ i < 29, ((29 : ℕ) : ℤ) ^ 1 ∣ trZ 29 (zf_Rgen 29 * X ^ ((29 - 1) * i)) :=
  n77_pp_ppart (p := 29) (v := 1) (r1 := 1) (ph := 28) (ph1 := 1) (N := n77_pp_N29_29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA29 n77_pp_recB29
    n77_pp_main29 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt29_eq (by decide +kernel)

/-- `g_29 = 1`. -/
theorem n77_pp_gval29 : n77_pp_g 29 = 1 :=
  n77_pp_g_eq [(29,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp29_29])

/-! ### `r = 31` -/

/-- The Ramanujan sums `c_{31}(k)`, `k < 31`. -/
def n77_pp_rt31 : List ℤ :=
  [30, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt31_eq : n77_pp_rt31 = (List.range 31).map (ram 31) := by decide +kernel

/-- The matrix `N` for `r = 31`, `p = 31`. -/
def n77_pp_N31_31 : List (List ℤ) :=
  [[30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `31^1` does not divide all traces `Tr(R_31 ρ^{−i})`. -/
lemma n77_pp_pp31_31 :
    ¬ ∀ i < 31, ((31 : ℕ) : ℤ) ^ 1 ∣ trZ 31 (zf_Rgen 31 * X ^ ((31 - 1) * i)) :=
  n77_pp_ppart (p := 31) (v := 1) (r1 := 1) (ph := 30) (ph1 := 1) (N := n77_pp_N31_31)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA31 n77_pp_recB31
    n77_pp_main31 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt31_eq (by decide +kernel)

/-- `g_31 = 1`. -/
theorem n77_pp_gval31 : n77_pp_g 31 = 1 :=
  n77_pp_g_eq [(31,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp31_31])

/-! ### `r = 33` -/

/-- The Ramanujan sums `c_{33}(k)`, `k < 33`. -/
def n77_pp_rt33 : List ℤ :=
  [20, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -10, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -10, 1, -2, 1, 1,
    -2, 1, 1, -2, 1, 1]

lemma n77_pp_rt33_eq : n77_pp_rt33 = (List.range 33).map (ram 33) := by decide +kernel

/-- The matrix `N` for `r = 33`, `p = 3`. -/
def n77_pp_N33_3 : List (List ℤ) :=
  [[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^1` does not divide all traces `Tr(R_33 ρ^{−i})`. -/
lemma n77_pp_pp33_3 :
    ¬ ∀ i < 33, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 33 (zf_Rgen 33 * X ^ ((33 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 11) (ph := 20) (ph1 := 10) (N := n77_pp_N33_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA33 n77_pp_recB33
    n77_pp_main33 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc11_ok
    (by decide +kernel) n77_pp_rt33_eq (by decide +kernel)

/-- The matrix `N` for `r = 33`, `p = 11`. -/
def n77_pp_N33_11 : List (List ℤ) :=
  [[3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [7, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0]]

/-- `11^1` does not divide all traces `Tr(R_33 ρ^{−i})`. -/
lemma n77_pp_pp33_11 :
    ¬ ∀ i < 33, ((11 : ℕ) : ℤ) ^ 1 ∣ trZ 33 (zf_Rgen 33 * X ^ ((33 - 1) * i)) :=
  n77_pp_ppart (p := 11) (v := 1) (r1 := 3) (ph := 20) (ph1 := 2) (N := n77_pp_N33_11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA33 n77_pp_recB33
    n77_pp_main33 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt33_eq (by decide +kernel)

/-- `g_33 = 1`. -/
theorem n77_pp_gval33 : n77_pp_g 33 = 1 :=
  n77_pp_g_eq [(3,1),(11,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp33_3, n77_pp_pp33_11])

/-! ### `r = 35` -/

/-- The Ramanujan sums `c_{35}(k)`, `k < 35`. -/
def n77_pp_rt35 : List ℤ :=
  [24, 1, 1, 1, 1, -4, 1, -6, 1, 1, -4, 1, 1, 1, -6, -4, 1, 1, 1, 1, -4, -6, 1, 1, 1, -4, 1, 1, -6,
    1, -4, 1, 1, 1, 1]

lemma n77_pp_rt35_eq : n77_pp_rt35 = (List.range 35).map (ram 35) := by decide +kernel

/-- The matrix `N` for `r = 35`, `p = 5`. -/
def n77_pp_N35_5 : List (List ℤ) :=
  [[4, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [2, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [2, 2, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 4, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_35 ρ^{−i})`. -/
lemma n77_pp_pp35_5 :
    ¬ ∀ i < 35, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 35 (zf_Rgen 35 * X ^ ((35 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 7) (ph := 24) (ph1 := 6) (N := n77_pp_N35_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA35 n77_pp_recB35
    n77_pp_main35 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc7_ok
    (by decide +kernel) n77_pp_rt35_eq (by decide +kernel)

/-- The matrix `N` for `r = 35`, `p = 7`. -/
def n77_pp_N35_7 : List (List ℤ) :=
  [[1, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], [4, 1, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [4, 4, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `7^1` does not divide all traces `Tr(R_35 ρ^{−i})`. -/
lemma n77_pp_pp35_7 :
    ¬ ∀ i < 35, ((7 : ℕ) : ℤ) ^ 1 ∣ trZ 35 (zf_Rgen 35 * X ^ ((35 - 1) * i)) :=
  n77_pp_ppart (p := 7) (v := 1) (r1 := 5) (ph := 24) (ph1 := 4) (N := n77_pp_N35_7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA35 n77_pp_recB35
    n77_pp_main35 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc5_ok
    (by decide +kernel) n77_pp_rt35_eq (by decide +kernel)

/-- `g_35 = 1`. -/
theorem n77_pp_gval35 : n77_pp_g 35 = 1 :=
  n77_pp_g_eq [(5,1),(7,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp35_5, n77_pp_pp35_7])

/-! ### `r = 37` -/

/-- The Ramanujan sums `c_{37}(k)`, `k < 37`. -/
def n77_pp_rt37 : List ℤ :=
  [36, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt37_eq : n77_pp_rt37 = (List.range 37).map (ram 37) := by decide +kernel

/-- The matrix `N` for `r = 37`, `p = 37`. -/
def n77_pp_N37_37 : List (List ℤ) :=
  [[36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]]

/-- `37^1` does not divide all traces `Tr(R_37 ρ^{−i})`. -/
lemma n77_pp_pp37_37 :
    ¬ ∀ i < 37, ((37 : ℕ) : ℤ) ^ 1 ∣ trZ 37 (zf_Rgen 37 * X ^ ((37 - 1) * i)) :=
  n77_pp_ppart (p := 37) (v := 1) (r1 := 1) (ph := 36) (ph1 := 1) (N := n77_pp_N37_37)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA37 n77_pp_recB37
    n77_pp_main37 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt37_eq (by decide +kernel)

/-- `g_37 = 1`. -/
theorem n77_pp_gval37 : n77_pp_g 37 = 1 :=
  n77_pp_g_eq [(37,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp37_37])

/-! ### `r = 39` -/

/-- The Ramanujan sums `c_{39}(k)`, `k < 39`. -/
def n77_pp_rt39 : List ℤ :=
  [24, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -12, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -12,
    -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1]

lemma n77_pp_rt39_eq : n77_pp_rt39 = (List.range 39).map (ram 39) := by decide +kernel

/-- The matrix `N` for `r = 39`, `p = 3`. -/
def n77_pp_N39_3 : List (List ℤ) :=
  [[1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 1, 2, 2, 2, 2,
    2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2,
    1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0], [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]]

/-- `3^1` does not divide all traces `Tr(R_39 ρ^{−i})`. -/
lemma n77_pp_pp39_3 :
    ¬ ∀ i < 39, ((3 : ℕ) : ℤ) ^ 1 ∣ trZ 39 (zf_Rgen 39 * X ^ ((39 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 1) (r1 := 13) (ph := 24) (ph1 := 12) (N := n77_pp_N39_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA39 n77_pp_recB39
    n77_pp_main39 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc13_ok
    (by decide +kernel) n77_pp_rt39_eq (by decide +kernel)

/-- The matrix `N` for `r = 39`, `p = 13`. -/
def n77_pp_N39_13 : List (List ℤ) :=
  [[8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], [4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `13^1` does not divide all traces `Tr(R_39 ρ^{−i})`. -/
lemma n77_pp_pp39_13 :
    ¬ ∀ i < 39, ((13 : ℕ) : ℤ) ^ 1 ∣ trZ 39 (zf_Rgen 39 * X ^ ((39 - 1) * i)) :=
  n77_pp_ppart (p := 13) (v := 1) (r1 := 3) (ph := 24) (ph1 := 2) (N := n77_pp_N39_13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA39 n77_pp_recB39
    n77_pp_main39 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc3_ok
    (by decide +kernel) n77_pp_rt39_eq (by decide +kernel)

/-- `g_39 = 1`. -/
theorem n77_pp_gval39 : n77_pp_g 39 = 1 :=
  n77_pp_g_eq [(3,1),(13,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp39_3, n77_pp_pp39_13])

/-! ### `r = 41` -/

/-- The Ramanujan sums `c_{41}(k)`, `k < 41`. -/
def n77_pp_rt41 : List ℤ :=
  [40, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt41_eq : n77_pp_rt41 = (List.range 41).map (ram 41) := by decide +kernel

/-- The matrix `N` for `r = 41`, `p = 41`. -/
def n77_pp_N41_41 : List (List ℤ) :=
  [[40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `41^1` does not divide all traces `Tr(R_41 ρ^{−i})`. -/
lemma n77_pp_pp41_41 :
    ¬ ∀ i < 41, ((41 : ℕ) : ℤ) ^ 1 ∣ trZ 41 (zf_Rgen 41 * X ^ ((41 - 1) * i)) :=
  n77_pp_ppart (p := 41) (v := 1) (r1 := 1) (ph := 40) (ph1 := 1) (N := n77_pp_N41_41)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA41 n77_pp_recB41
    n77_pp_main41 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt41_eq (by decide +kernel)

/-- `g_41 = 1`. -/
theorem n77_pp_gval41 : n77_pp_g 41 = 1 :=
  n77_pp_g_eq [(41,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp41_41])

/-! ### `r = 43` -/

/-- The Ramanujan sums `c_{43}(k)`, `k < 43`. -/
def n77_pp_rt43 : List ℤ :=
  [42, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

lemma n77_pp_rt43_eq : n77_pp_rt43 = (List.range 43).map (ram 43) := by decide +kernel

/-- The matrix `N` for `r = 43`, `p = 43`. -/
def n77_pp_N43_43 : List (List ℤ) :=
  [[42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `43^1` does not divide all traces `Tr(R_43 ρ^{−i})`. -/
lemma n77_pp_pp43_43 :
    ¬ ∀ i < 43, ((43 : ℕ) : ℤ) ^ 1 ∣ trZ 43 (zf_Rgen 43 * X ^ ((43 - 1) * i)) :=
  n77_pp_ppart (p := 43) (v := 1) (r1 := 1) (ph := 42) (ph1 := 1) (N := n77_pp_N43_43)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA43 n77_pp_recB43
    n77_pp_main43 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc1_ok
    (by decide +kernel) n77_pp_rt43_eq (by decide +kernel)

/-- `g_43 = 1`. -/
theorem n77_pp_gval43 : n77_pp_g 43 = 1 :=
  n77_pp_g_eq [(43,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl; norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl
        exacts [n77_pp_pp43_43])

/-! ### `r = 45` -/

/-- The Ramanujan sums `c_{45}(k)`, `k < 45`. -/
def n77_pp_rt45 : List ℤ :=
  [24, 0, 0, 3, 0, 0, 3, 0, 0, -6, 0, 0, 3, 0, 0, -12, 0, 0, -6, 0, 0, 3, 0, 0, 3, 0, 0, -6, 0, 0,
    -12, 0, 0, 3, 0, 0, -6, 0, 0, 3, 0, 0, 3, 0, 0]

lemma n77_pp_rt45_eq : n77_pp_rt45 = (List.range 45).map (ram 45) := by decide +kernel

/-- The matrix `N` for `r = 45`, `p = 3`. -/
def n77_pp_N45_3 : List (List ℤ) :=
  [[1, 0, 1, 0, 2, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 2, 1, 1, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 2, 2,
    2, 1, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `3^2` does not divide all traces `Tr(R_45 ρ^{−i})`. -/
lemma n77_pp_pp45_3 :
    ¬ ∀ i < 45, ((3 : ℕ) : ℤ) ^ 2 ∣ trZ 45 (zf_Rgen 45 * X ^ ((45 - 1) * i)) :=
  n77_pp_ppart (p := 3) (v := 2) (r1 := 5) (ph := 24) (ph1 := 4) (N := n77_pp_N45_3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA45 n77_pp_recB45
    n77_pp_main45 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc5_ok
    (by decide +kernel) n77_pp_rt45_eq (by decide +kernel)

/-- The matrix `N` for `r = 45`, `p = 5`. -/
def n77_pp_N45_5 : List (List ℤ) :=
  [[2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 2, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- `5^1` does not divide all traces `Tr(R_45 ρ^{−i})`. -/
lemma n77_pp_pp45_5 :
    ¬ ∀ i < 45, ((5 : ℕ) : ℤ) ^ 1 ∣ trZ 45 (zf_Rgen 45 * X ^ ((45 - 1) * i)) :=
  n77_pp_ppart (p := 5) (v := 1) (r1 := 9) (ph := 24) (ph1 := 6) (N := n77_pp_N45_5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel) (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_recA45 n77_pp_recB45
    n77_pp_main45 (n77_pp_tab_eq (by norm_num) (by decide)) n77_pp_Pc9_ok
    (by decide +kernel) n77_pp_rt45_eq (by decide +kernel)

/-- `g_45 = 3`. -/
theorem n77_pp_gval45 : n77_pp_g 45 = 3 :=
  n77_pp_g_eq [(3,2),(5,1)] (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl <;> norm_num)
    (fun i ↦ n77_pp_lower (by norm_num) (by decide +kernel) i)
    (by intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl
        exacts [n77_pp_pp45_3, n77_pp_pp45_5])
end MockTheta.N77
