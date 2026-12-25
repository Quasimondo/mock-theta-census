module

public import MockTheta.N71CDQ00R

/-!
# Lemma P269 (d) of v218: rectangle 1 of sub-quadrant 0 of quadrant 0

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_tree001 : n71_c_treeOK 9 n71_c_am n71_c_a1 n71_c_b0 n71_c_bm = true := by
  decide +kernel

end MockTheta.N71
