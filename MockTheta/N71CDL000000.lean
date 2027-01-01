module

public import MockTheta.N71CDL0000000
public import MockTheta.N71CDL0000001
public import MockTheta.N71CDL0000002
public import MockTheta.N71CDL0000003

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `000000`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L000000 : n71_c_treeOK 6
    (-26194376584667563295) (-25626562743648691160)
    922337203685477580 1196156061029603736 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L0000000,
    n71_c_L0000001,
    n71_c_L0000002,
    n71_c_L0000003,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
