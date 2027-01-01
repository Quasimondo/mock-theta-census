module

public import MockTheta.N71CDQ0000
public import MockTheta.N71CDQ0001
public import MockTheta.N71CDQ0002
public import MockTheta.N71CDQ0003

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `000`

Split into four rectangles, each checked by the kernel in its own file.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_tree000 : n71_c_treeOK 9 n71_c_000x0 n71_c_000x1 n71_c_000y0 n71_c_000y1 = true := by
  have h0 := n71_c_tree0000
  have h1 := n71_c_tree0001
  have h2 := n71_c_tree0002
  have h3 := n71_c_tree0003
  simp only [n71_c_000xm, n71_c_000ym] at h0 h1 h2 h3
  rw [n71_c_treeOK]
  simp only [h0, h1, h2, h3, Bool.and_self, Bool.or_true]

end MockTheta.N71
