module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00000020`

A check in ball arithmetic evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace MockTheta.N71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem n71_c_L00000020 : n71_c_treeOK 4
    (-26194376584667563295) (-26052423124412845262)
    1059246632357540658 1127701346693572197 = true := by
  decide +kernel

end MockTheta.N71
