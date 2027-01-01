module

public import MockTheta.N71CDQ00
public import MockTheta.N71CDQ01
public import MockTheta.N71CDQ02
public import MockTheta.N71CDQ03

/-!
# Lemma P269 (d) of v218: quadrant 0 of the quadtree

Split once more into four sub-quadrants (`N71CDQ00.lean`, …, `N71CDQ03.lean`), each checked by
the kernel in its own file.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_tree0 : n71_c_treeOK 11 n71_c_X0 n71_c_Xm n71_c_Y0 n71_c_Ym = true := by
  rw [n71_c_treeOK]
  simp only [n71_c_tree00, n71_c_tree01, n71_c_tree02, n71_c_tree03, Bool.and_self,
    Bool.or_true]

end MockTheta.N71
