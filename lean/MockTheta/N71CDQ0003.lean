module

public import MockTheta.N71CDQ000R

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0003`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_tree0003 : n71_c_treeOK 8 n71_c_000xm n71_c_000x1 n71_c_000ym n71_c_000y1 = true := by
  decide +kernel

end MockTheta.N71
