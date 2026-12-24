module

public import MockTheta.N71CDL00000
public import MockTheta.N71CDL00001
public import MockTheta.N71CDL00002
public import MockTheta.N71CDL00003

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0000`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L0000 : n71_c_treeOK 8
    (-26194376584667563295) (-23923121220592074753)
    922337203685477580 2017612633061982207 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L00000,
    n71_c_L00001,
    n71_c_L00002,
    n71_c_L00003,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
