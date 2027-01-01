module

public import MockTheta.MinusMorseYCert

/-!
# v212: the quadtree of `MinusMorseYCert.lean` on the square `[−1, 0] × [0, 1]`

A check in ball arithmetic evaluated by the kernel.
-/

@[expose] public section

namespace MockTheta.Ball.MY

set_option maxHeartbeats 0 in
-- a long kernel evaluation (the quadtree), with no elaboration involved
theorem tree_ok2 : treeOK 11 (-S) 0 0 S = true := by decide +kernel

end MockTheta.Ball.MY
