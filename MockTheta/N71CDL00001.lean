module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00001`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L00001 : n71_c_treeOK 7
    (-25058748902629819024) (-23923121220592074753)
    922337203685477580 1469974918373729893 = true := by
  decide +kernel

end MockTheta.N71
