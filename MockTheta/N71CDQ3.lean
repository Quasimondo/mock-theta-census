module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: quadrant 3 of the quadtree

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_tree3 : n71_c_treeOK 11 n71_c_Xm n71_c_X1 n71_c_Ym n71_c_Y1 = true := by
  decide +kernel

end MockTheta.N71
