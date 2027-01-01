module

public import MockTheta.N71CDL00000020
public import MockTheta.N71CDL00000021
public import MockTheta.N71CDL00000022
public import MockTheta.N71CDL00000023

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0000002`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L0000002 : n71_c_treeOK 5
    (-26194376584667563295) (-25910469664158127228)
    1059246632357540658 1196156061029603736 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L00000020,
    n71_c_L00000021,
    n71_c_L00000022,
    n71_c_L00000023,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
