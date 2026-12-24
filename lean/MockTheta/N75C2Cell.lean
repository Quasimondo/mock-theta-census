module

public import MockTheta.N71BCell
import Mathlib.Tactic

/-!
# A quadtree check of the zeros of `f` (v222 Lemma P281)

As the quadtree of `N71BCell` without the condition near `u = −π/2`: each leaf either lies in
the disc `|u − x₀| ≤ 0.86` (where `f` has no zero but `x₀`, `n71_b_fi_ne_disc`) or carries a
check `|f| ≥ q/S ≥ 1/S` in ball arithmetic (`n71_b_cellOK`).
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N75

open MockTheta.Ball MockTheta.Ball.B MockTheta.N71

/-- A quadtree: a disc leaf, a checked leaf, or four children. -/
inductive n75_c2_QT where
  | d
  | l (mode N : ℕ) (par q : ℤ)
  | n (a b c d : n75_c2_QT)

/-- A leaf. -/
def n75_c2_leafOK : n75_c2_QT → ℤ → ℤ → ℤ → ℤ → Bool
  | .d, x0, x1, y0, y1 => rectOK x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1) &&
      n71_b_inDisc (rectB x0 x1 y0 y1 (n71_b_rad x0 x1 y0 y1))
  | .l mode N par q, x0, x1, y0, y1 => decide (1 ≤ q) && n71_b_cellOK x0 x1 y0 y1 mode N par q
  | .n _ _ _ _, _, _, _, _ => false

/-- The check of a quadtree on `[x₀, x₁] × [y₀, y₁]`. -/
def n75_c2_treeOK : n75_c2_QT → ℤ → ℤ → ℤ → ℤ → Bool
  | .n a b c e, x0, x1, y0, y1 =>
      n75_c2_treeOK a x0 ((x0 + x1) / 2) y0 ((y0 + y1) / 2) &&
      n75_c2_treeOK b ((x0 + x1) / 2) x1 y0 ((y0 + y1) / 2) &&
      n75_c2_treeOK c x0 ((x0 + x1) / 2) ((y0 + y1) / 2) y1 &&
      n75_c2_treeOK e ((x0 + x1) / 2) x1 ((y0 + y1) / 2) y1
  | t, x0, x1, y0, y1 => n75_c2_leafOK t x0 x1 y0 y1

/-- The conclusion at a point of a checked cell. -/
def n75_c2_Concl (u : ℂ) : Prop :=
  ‖u - (((-(Real.pi / 6)) : ℝ) : ℂ)‖ ≤ 0.86 ∨ 1 / (S : ℝ) ≤ ‖n71_fi u‖

lemma n75_c2_leaf_spec {t : n75_c2_QT} {x0 x1 y0 y1 : ℤ}
    (h : n75_c2_leafOK t x0 x1 y0 y1 = true) {u : ℂ} (hx0 : (x0 : ℝ) ≤ u.re * S)
    (hx1 : u.re * S ≤ x1) (hy0 : (y0 : ℝ) ≤ u.im * S) (hy1 : u.im * S ≤ y1) :
    n75_c2_Concl u := by
  have hS := S_pos
  cases t with
  | d =>
    simp only [n75_c2_leafOK, Bool.and_eq_true] at h
    obtain ⟨hr, hd⟩ := h
    have hu := mem_rectB hr hx0 hx1 hy0 hy1
    simp only [n71_b_inDisc, decide_eq_true_eq] at hd
    have := n71_b_dist_le hu n71_b_mem_x0 hd.1 hd.2
    have h2 : (n71_b_D86 : ℝ) / S ≤ 0.86 := by
      rw [div_le_iff₀ S_pos]; norm_num [n71_b_D86, S]
    exact Or.inl (by linarith)
  | l mode N par q =>
    simp only [n75_c2_leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hq, hc⟩ := h
    have hf := n71_b_cellOK_spec hc hx0 hx1 hy0 hy1
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact Or.inr ((div_le_div_of_nonneg_right hq' hS.le).trans hf)
  | n a b c e => simp [n75_c2_leafOK] at h

theorem n75_c2_tree_spec : ∀ (t : n75_c2_QT) {x0 x1 y0 y1 : ℤ},
    n75_c2_treeOK t x0 x1 y0 y1 = true →
    ∀ {u : ℂ}, (x0 : ℝ) ≤ u.re * S → u.re * S ≤ x1 → (y0 : ℝ) ≤ u.im * S → u.im * S ≤ y1 →
    n75_c2_Concl u
  | .d, _, _, _, _, h, _, hx0, hx1, hy0, hy1 => n75_c2_leaf_spec h hx0 hx1 hy0 hy1
  | .l _ _ _ _, _, _, _, _, h, _, hx0, hx1, hy0, hy1 => n75_c2_leaf_spec h hx0 hx1 hy0 hy1
  | .n a b c e, x0, x1, y0, y1, h, u, hx0, hx1, hy0, hy1 => by
    simp only [n75_c2_treeOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rcases le_total (u.re * S) (((x0 + x1) / 2 : ℤ) : ℝ) with hx | hx <;>
    rcases le_total (u.im * S) (((y0 + y1) / 2 : ℤ) : ℝ) with hy | hy
    · exact n75_c2_tree_spec a h1 hx0 hx hy0 hy
    · exact n75_c2_tree_spec c h3 hx0 hx hy hy1
    · exact n75_c2_tree_spec b h2 hx hx1 hy0 hy
    · exact n75_c2_tree_spec e h4 hx hx1 hy hy1

end MockTheta.N75
