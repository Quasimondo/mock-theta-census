module

public import MockTheta.N71CDQ000
public import MockTheta.N71CDQ001
public import MockTheta.N71CDQ002
public import MockTheta.N71CDQ003

/-!
# Lemma P269 (d) of v218: sub-quadrant 0 of quadrant 0 of the quadtree

Split once more into four rectangles, each checked by the kernel in its own file.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_tree00 : n71_c_treeOK 10
    n71_c_X0 ((n71_c_X0 + n71_c_Xm) / 2)
    n71_c_Y0 ((n71_c_Y0 + n71_c_Ym) / 2) = true := by
  have h := n71_c_tree000
  have h1 := n71_c_tree001
  have h2 := n71_c_tree002
  have h3 := n71_c_tree003
  simp only [n71_c_am, n71_c_bm, n71_c_a0, n71_c_a1, n71_c_b0, n71_c_b1] at h1 h2 h3
  simp only [n71_c_000x0, n71_c_000x1, n71_c_000y0, n71_c_000y1] at h
  rw [n71_c_treeOK]
  simp only [h, h1, h2, h3, Bool.and_self, Bool.or_true]

end MockTheta.N71
