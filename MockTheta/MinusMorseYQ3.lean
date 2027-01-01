module

public import MockTheta.MinusMorseYCert

/-!
# v212: the quadtree of `MinusMorseYCert.lean` on the square `[0, 1]²`

A check in ball arithmetic evaluated by the kernel.
-/

@[expose] public section

namespace MockTheta.Ball.MY

set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem tree_ok3 : treeOK 11 0 S 0 S = true := by decide +kernel

end MockTheta.Ball.MY
