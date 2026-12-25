module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `000033`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L000033 : n71_c_treeOK 6
    (-24490935061610946889) (-23923121220592074753)
    1743793775717856050 2017612633061982207 = true := by
  decide +kernel

end MockTheta.N71
