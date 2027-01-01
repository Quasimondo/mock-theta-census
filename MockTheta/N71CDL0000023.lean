module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0000023`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L0000023 : n71_c_treeOK 5
    (-25910469664158127228) (-25626562743648691160)
    1333065489701666814 1469974918373729893 = true := by
  decide +kernel

end MockTheta.N71
