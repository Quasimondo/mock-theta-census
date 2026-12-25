module

public import MockTheta.N71CDL000030
public import MockTheta.N71CDL000031
public import MockTheta.N71CDL000032
public import MockTheta.N71CDL000033

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00003`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L00003 : n71_c_treeOK 7
    (-25058748902629819024) (-23923121220592074753)
    1469974918373729893 2017612633061982207 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L000030,
    n71_c_L000031,
    n71_c_L000032,
    n71_c_L000033,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
