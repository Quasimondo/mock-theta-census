module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: sub-quadrant 3 of quadrant 0 of the quadtree

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_tree03 : n71_c_treeOK 10
    ((n71_c_X0 + n71_c_Xm) / 2) n71_c_Xm
    ((n71_c_Y0 + n71_c_Ym) / 2) n71_c_Ym = true := by
  decide +kernel

end MockTheta.N71
