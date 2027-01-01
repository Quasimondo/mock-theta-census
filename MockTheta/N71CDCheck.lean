module

public import MockTheta.N71CCCheck
import Mathlib.Tactic

/-!
# Lemma P269 (d) of v218: the quadtree certificate

The set `W = ⋃_σ (Y⁽¹⁾_σ ∪ Y⁽²⁾_σ)` (`0.4 ≤ σ ≤ 8`) is covered by forty triangles
`Q_j = {a ≥ 0, b ≥ s_j·a, a + σ_j·b ≤ G_j}` (`Ξ = a + bi`, `σ ∈ [σ_j, σ_{j+1}]`,
`s_j = min(σ_j, 1.732)`, `G_j = V⁺·max(0, 8σ_{j+1} − 1 − σ_j²)/16 + M_j/50`,
`M_j ≥ (1 + σ_{j+1}²)^{1/2}`); see `N71CD.lean`. Here: a quadtree on the rectangle
`[−1.42, 0.55] × [0.05, 1.0]` (in `u`) whose cells either lie below the line
`Im u = 0.36397·(Re u + π/2)` (so outside `Z`), or carry a ball of `f` (`n71_c_fiBk`) that
misses every `Q_j`, each by one of the half-planes `a < 0`, `b < 0`, `b < s_j a`,
`a + σ_j b > G_j`. Unlike the grid of the text (73 140 points × 1 067 values of `φ` with
Lipschitz allowances), the balls cover the cells, and `φ` enters only through the forty `Q_j`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall

/-- The intervals `[σ_j, σ_{j+1}]` with `s_j` and `M_j`. -/
def n71_c_Qlist : List (ℚ × ℚ × ℚ × ℚ) :=
  [(2/5, 4313/10000, 2/5, 2723/2500),
    (4313/10000, 579/1250, 4313/10000, 5511/5000),
    (579/1250, 62/125, 579/1250, 2791/2500),
    (62/125, 5297/10000, 62/125, 5659/5000),
    (5297/10000, 5643/10000, 5297/10000, 2871/2500),
    (5643/10000, 3/5, 5643/10000, 11663/10000),
    (3/5, 398/625, 3/5, 11857/10000),
    (398/625, 6749/10000, 398/625, 6033/5000),
    (6749/10000, 893/1250, 6749/10000, 12291/10000),
    (893/1250, 1511/2000, 893/1250, 2507/2000),
    (1511/2000, 3991/5000, 1511/2000, 12797/10000),
    (3991/5000, 2107/2500, 3991/5000, 13079/10000),
    (2107/2500, 4447/5000, 2107/2500, 1673/1250),
    (4447/5000, 9383/10000, 4447/5000, 6857/5000),
    (9383/10000, 9897/10000, 9383/10000, 14071/10000),
    (9897/10000, 10439/10000, 9897/10000, 14457/10000),
    (10439/10000, 2753/2500, 10439/10000, 3719/2500),
    (2753/2500, 581/500, 2753/2500, 3833/2500),
    (581/500, 6133/5000, 581/500, 15827/10000),
    (6133/5000, 3239/2500, 6133/5000, 1023/625),
    (3239/2500, 856/625, 3239/2500, 212/125),
    (856/625, 14491/10000, 856/625, 2201/1250),
    (14491/10000, 15351/10000, 14491/10000, 9161/5000),
    (15351/10000, 4071/2500, 15351/10000, 19111/10000),
    (4071/2500, 17301/10000, 4071/2500, 3997/2000),
    (17301/10000, 18417/10000, 17301/10000, 10479/5000),
    (18417/10000, 1228/625, 433/250, 1378/625),
    (1228/625, 4203/2000, 433/250, 11637/5000),
    (4203/2000, 4509/2000, 433/250, 4933/2000),
    (4509/2000, 2427/1000, 433/250, 26251/10000),
    (2427/1000, 26233/10000, 433/250, 7019/2500),
    (26233/10000, 7123/2500, 433/250, 30197/10000),
    (7123/2500, 15561/5000, 433/250, 32691/10000),
    (15561/5000, 8557/2500, 433/250, 1783/500),
    (8557/2500, 18979/5000, 433/250, 7851/2000),
    (18979/5000, 42527/10000, 433/250, 5461/1250),
    (42527/10000, 9653/2000, 433/250, 12323/2500),
    (9653/2000, 3481/625, 433/250, 14147/2500),
    (3481/625, 1643/250, 433/250, 33239/5000),
    (1643/250, 8, 433/250, 5039/625)]

/-- `V⁺ = 1.01494160642`. -/
def n71_c_Vhi : ℚ := 101494160642 / 10 ^ 11

/-- `G_j`. -/
def n71_c_G (q : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  n71_c_Vhi * max 0 (8 * q.2.1 - 1 - q.1 ^ 2) / 16 + q.2.2.2 / 50

/-- The ball `y` misses `Q_j`. -/
def n71_c_missQ (y : CBall) (q : ℚ × ℚ × ℚ × ℚ) : Bool :=
  decide ((y.re : ℚ) + y.rad < 0) || decide ((y.im : ℚ) + y.rad < 0) ||
    decide (0 < q.2.2.1 * y.re - y.im - (q.2.2.1 + 1) * y.rad) ||
    decide (n71_c_G q * S < y.re + q.1 * y.im - (1 + q.1) * y.rad)

/-- `tan 20° ≥ 0.36397`, `π ≥ 3.14159`: the cell lies below the line, outside `Z`. -/
def n71_c_below (x0 y1 : ℤ) : Bool :=
  decide ((y1 : ℚ) < 36397 / 100000 * (x0 + 314159 / 200000 * S))

/-- The radius of the ball about the cell. -/
def n71_c_cellR (x0 x1 y0 y1 : ℤ) : ℤ :=
  max ((x1 - x0) / 2 + 2) ((y1 - y0) / 2 + 2) * 14143 / 10000 + 1

/-- The ball about the cell `[x₀, x₁] × [y₀, y₁]`. -/
def n71_c_cellB (x0 x1 y0 y1 : ℤ) : CBall := ⟨(x0 + x1) / 2, (y0 + y1) / 2, n71_c_cellR x0 x1 y0 y1⟩

/-- The bound `ρ` of `|i·e^{iu}|` on the cell and the number of terms. -/
def n71_c_cellRho (y0 y1 : ℤ) : ℤ := S * S / (S + y0 - 2 * (y1 - y0)) + 1

def n71_c_cellN (y0 : ℤ) : ℕ := min 400 (12 * S / max y0 1).toNat

/-- The test of a leaf. -/
def n71_c_leafOK (x0 x1 y0 y1 : ℤ) : Bool :=
  decide (((x1 - x0) / 2 + 2) ^ 2 + ((y1 - y0) / 2 + 2) ^ 2 ≤ n71_c_cellR x0 x1 y0 y1 ^ 2) &&
  decide (0 ≤ n71_c_cellR x0 x1 y0 y1) &&
  decide (0 < S + y0 - 2 * (y1 - y0)) &&
  match n71_c_fiBk 0 (n71_c_cellB x0 x1 y0 y1) (n71_c_cellRho y0 y1) (n71_c_cellN y0) with
  | some y => n71_c_Qlist.all (n71_c_missQ y)
  | none => false

/-- The quadtree, at most `d` levels. -/
def n71_c_treeOK : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, x0, x1, y0, y1 => n71_c_below x0 y1 || n71_c_leafOK x0 x1 y0 y1
  | d + 1, x0, x1, y0, y1 => n71_c_below x0 y1 || n71_c_leafOK x0 x1 y0 y1 ||
      (n71_c_treeOK d x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
        n71_c_treeOK d ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
        n71_c_treeOK d x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
        n71_c_treeOK d ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1)

/-! ### Soundness -/

/-- The set `Z` (with the closed rectangle `Ḡ_i`). -/
def n71_c_Z : Set ℂ := {u | -1.42 ≤ u.re ∧ u.re ≤ 0.55 ∧ -1.1 ≤ u.im ∧ u.im ≤ 1 ∧
  Real.tan (Real.pi / 9) * (u.re + Real.pi / 2) ≤ u.im}

/-- The triangle `Q_j`. -/
def n71_c_Qset (q : ℚ × ℚ × ℚ × ℚ) : Set ℂ := {w | 0 ≤ w.re ∧ 0 ≤ w.im ∧
  (q.2.2.1 : ℝ) * w.re ≤ w.im ∧ w.re + (q.1 : ℝ) * w.im ≤ (n71_c_G q : ℝ)}

lemma n71_c_missQ_spec {w : ℂ} {y : CBall} (hw : Mem w y) {q : ℚ × ℚ × ℚ × ℚ}
    (hq1 : 0 ≤ q.1) (hq2 : 0 ≤ q.2.2.1) (h : n71_c_missQ y q = true) : w ∉ n71_c_Qset q := by
  rintro ⟨h1, h2, h3, h4⟩
  have hS := S_pos
  obtain ⟨r1, r2, i1, i2⟩ := n71_c_re_im_bounds hw
  push_cast at r1 r2 i1 i2
  have hq1' : (0 : ℝ) ≤ q.1 := by exact_mod_cast hq1
  have hq2' : (0 : ℝ) ≤ q.2.2.1 := by exact_mod_cast hq2
  have hr0 : (0 : ℝ) ≤ y.rad := rad_nonneg hw
  rw [div_le_iff₀ hS] at r1 i1
  rw [le_div_iff₀ hS] at r2 i2
  simp only [n71_c_missQ, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · have : ((y.re : ℚ) + y.rad : ℝ) < 0 := by exact_mod_cast h
    push_cast at this; nlinarith
  · have : ((y.im : ℚ) + y.rad : ℝ) < 0 := by exact_mod_cast h
    push_cast at this; nlinarith
  · have : (0 : ℝ) < ((q.2.2.1 * y.re - y.im - (q.2.2.1 + 1) * y.rad : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    have a := mul_le_mul_of_nonneg_left r2 hq2'
    nlinarith
  · have : ((n71_c_G q * S : ℚ) : ℝ) < ((y.re + q.1 * y.im - (1 + q.1) * y.rad : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    have a := mul_le_mul_of_nonneg_left i2 hq1'
    have b := mul_le_mul_of_nonneg_right h4 hS.le
    nlinarith

lemma n71_c_a9 : n71_c_eqB (n71_c_angB 1 9) 17334269283591052486 6309158051982071118 2092 =
    true := by decide +kernel

lemma n71_c_tan20 : (0.36397 : ℝ) ≤ Real.tan (Real.pi / 9) := by
  have h := n71_c_cos_sin_bounds (n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_a9))
  rw [show ((1 : ℤ) * Real.pi / (9 : ℤ) : ℝ) = Real.pi / 9 by push_cast; ring] at h
  obtain ⟨-, c2, s1, -⟩ := h
  simp only [S] at c2 s1
  push_cast at c2 s1
  have hc : 0 < Real.cos (Real.pi / 9) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc]
  nlinarith

lemma n71_c_below_spec {x0 y1 : ℤ} (h : n71_c_below x0 y1 = true) {u : ℂ}
    (hx : (x0 : ℝ) ≤ u.re * S) (hy : u.im * S ≤ y1) : u ∉ n71_c_Z := by
  rintro ⟨h1, -, -, -, h5⟩
  have hS := S_pos
  have ht := n71_c_tan20
  have hp := Real.pi_gt_d6
  simp only [n71_c_below, decide_eq_true_eq] at h
  have h' : ((y1 : ℚ) : ℝ) < ((36397 / 100000 * (x0 + 314159 / 200000 * S) : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  have hpos : 0 ≤ u.re + Real.pi / 2 := by linarith
  have a := mul_le_mul_of_nonneg_right ht hpos
  nlinarith

lemma n71_c_half {a b : ℤ} {t : ℝ} (ha : (a : ℝ) ≤ t * S) (hb : t * S ≤ b) :
    |t - (((a + b) / 2 : ℤ) : ℝ) / S| ≤ (((b - a) / 2 + 2 : ℤ) : ℝ) / S := by
  have hS := S_pos
  obtain ⟨d1, d2⟩ := fdiv_bounds (a + b) 2 (by norm_num)
  obtain ⟨e1, e2⟩ := fdiv_bounds (b - a) 2 (by norm_num)
  push_cast at d1 d2 e1 e2 ⊢
  rw [show t - (((a + b) / 2 : ℤ) : ℝ) / S = (t * S - ((a + b) / 2 : ℤ)) / S by field_simp,
    abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  rw [abs_le]; constructor <;> nlinarith

lemma n71_c_leaf_spec {x0 x1 y0 y1 : ℤ} (h : n71_c_leafOK x0 x1 y0 y1 = true) {u : ℂ}
    (hx0 : (x0 : ℝ) ≤ u.re * S) (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S)
    (hy1 : u.im * S ≤ y1) : ∀ q ∈ n71_c_Qlist, 0 ≤ q.1 → 0 ≤ q.2.2.1 →
      n71_fi u ∉ n71_c_Qset q := by
  simp only [n71_c_leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hr0⟩, -⟩, h⟩ := h
  have hm : Mem u (n71_c_cellB x0 x1 y0 y1) := by
    have h1 := n71_c_half hx0 hx1
    have h2 := n71_c_half hy0 hy1
    exact n71_c_mem_box (cx := (x0 + x1) / 2) (cy := (y0 + y1) / 2) h1 h2 hr hr0
  cases hy : n71_c_fiBk 0 (n71_c_cellB x0 x1 y0 y1) (n71_c_cellRho y0 y1) (n71_c_cellN y0) with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    have hw := n71_c_mem_fiBk hm hy
    intro q hq hq1 hq2
    exact n71_c_missQ_spec hw hq1 hq2 (List.all_eq_true.1 h q hq)

/-- **The quadtree**: a successful check excludes `f(u)` from every `Q_j` for `u ∈ Z` in the
rectangle. -/
lemma n71_c_tree_spec : ∀ (d : ℕ) {x0 x1 y0 y1 : ℤ}, n71_c_treeOK d x0 x1 y0 y1 = true →
    ∀ {u : ℂ}, u ∈ n71_c_Z → (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S →
      u.im * S ≤ y1 → ∀ q ∈ n71_c_Qlist, 0 ≤ q.1 → 0 ≤ q.2.2.1 → n71_fi u ∉ n71_c_Qset q := by
  intro d
  induction d with
  | zero =>
    intro x0 x1 y0 y1 h u hu hx0 hx1 hy0 hy1
    simp only [n71_c_treeOK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd hu (n71_c_below_spec h hx0 hy1)
    · exact n71_c_leaf_spec h hx0 hx1 hy0 hy1
  | succ d ih =>
    intro x0 x1 y0 y1 h u hu hx0 hx1 hy0 hy1
    simp only [n71_c_treeOK, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact absurd hu (n71_c_below_spec h hx0 hy1)
    · exact n71_c_leaf_spec h hx0 hx1 hy0 hy1
    · rcases le_total (u.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
      rcases le_total (u.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
      · exact ih h1 hu hx0 hx hy0 hy
      · exact ih h3 hu hx0 hx hy hy1
      · exact ih h2 hu hx hx1 hy0 hy
      · exact ih h4 hu hx hx1 hy hy1

end MockTheta.N71
