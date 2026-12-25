module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00000213`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L00000213 : n71_c_treeOK 4
    (-25768516203903409194) (-25626562743648691160)
    1264610775365635275 1333065489701666814 = true := by
  decide +kernel

end MockTheta.N71
