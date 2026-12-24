module

public import MockTheta.N71CDL00000210
public import MockTheta.N71CDL00000211
public import MockTheta.N71CDL00000212
public import MockTheta.N71CDL00000213

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0000021`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L0000021 : n71_c_treeOK 5
    (-25910469664158127228) (-25626562743648691160)
    1196156061029603736 1333065489701666814 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L00000210,
    n71_c_L00000211,
    n71_c_L00000212,
    n71_c_L00000213,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
