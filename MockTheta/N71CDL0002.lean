module

public import MockTheta.N71CDL00020
public import MockTheta.N71CDL00021
public import MockTheta.N71CDL00022
public import MockTheta.N71CDL00023

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0002`

Its four children are checked in their own files.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_L0002 : n71_c_treeOK 8
    (-26194376584667563295) (-23923121220592074753)
    2017612633061982207 3112888062438486834 = true := by
  rw [n71_c_treeOK]
  simp only [Int.reduceAdd, Int.reduceDiv, Int.reduceNeg,
    n71_c_L00020,
    n71_c_L00021,
    n71_c_L00022,
    n71_c_L00023,
    Bool.and_self, Bool.or_true]

end MockTheta.N71
