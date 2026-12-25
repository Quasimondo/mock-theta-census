module

public import MockTheta.N71CDL000000
public import MockTheta.N71CDL000001
public import MockTheta.N71CDL000002
public import MockTheta.N71CDL000003

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00000`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L00000 : n71_c_treeOK 7
    (-26194376584667563295) (-25058748902629819024)
    922337203685477580 1469974918373729893 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L000000,
    n71_c_L000001,
    n71_c_L000002,
    n71_c_L000003,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
