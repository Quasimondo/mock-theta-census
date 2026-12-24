module

public import MockTheta.N71CDL0000030
public import MockTheta.N71CDL0000031
public import MockTheta.N71CDL0000032
public import MockTheta.N71CDL0000033

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `000003`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L000003 : n71_c_treeOK 6
    (-25626562743648691160) (-25058748902629819024)
    1196156061029603736 1469974918373729893 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L0000030,
    n71_c_L0000031,
    n71_c_L0000032,
    n71_c_L0000033,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
