module

public import MockTheta.N71CDL00000200
public import MockTheta.N71CDL00000201
public import MockTheta.N71CDL00000202
public import MockTheta.N71CDL00000203

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0000020`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L0000020 : n71_c_treeOK 5
    (-26194376584667563295) (-25910469664158127228)
    1196156061029603736 1333065489701666814 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L00000200,
    n71_c_L00000201,
    n71_c_L00000202,
    n71_c_L00000203,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
