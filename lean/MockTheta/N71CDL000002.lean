module

public import MockTheta.N71CDL0000020
public import MockTheta.N71CDL0000021
public import MockTheta.N71CDL0000022
public import MockTheta.N71CDL0000023

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `000002`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L000002 : n71_c_treeOK 6
    (-26194376584667563295) (-25626562743648691160)
    1196156061029603736 1469974918373729893 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L0000020,
    n71_c_L0000021,
    n71_c_L0000022,
    n71_c_L0000023,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
