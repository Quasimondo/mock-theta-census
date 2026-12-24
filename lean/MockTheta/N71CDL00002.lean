module

public import MockTheta.N71CDL000020
public import MockTheta.N71CDL000021
public import MockTheta.N71CDL000022
public import MockTheta.N71CDL000023

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `00002`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L00002 : n71_c_treeOK 7
    (-26194376584667563295) (-25058748902629819024)
    1469974918373729893 2017612633061982207 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L000020,
    n71_c_L000021,
    n71_c_L000022,
    n71_c_L000023,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
