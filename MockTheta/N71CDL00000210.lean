module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00000210`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L00000210 : n71_c_treeOK 4
    (-25910469664158127228) (-25768516203903409194)
    1196156061029603736 1264610775365635275 = true := by
  decide +kernel

end MockTheta.N71
