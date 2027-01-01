module

public import MockTheta.N71CDQ000R
public import MockTheta.N71CDL0002

/-!
# Lemma P269 (d) of v218: the quadtree rectangle `0002`

The corners in closed form (`N71CDQ000R.lean`) agree with the literals of `N71CDL0002.lean`.
-/

@[expose] public section

namespace MockTheta.N71

theorem n71_c_tree0002 : n71_c_treeOK 8 n71_c_000x0 n71_c_000xm n71_c_000ym n71_c_000y1 = true := by
  rw [show n71_c_000x0 = (-26194376584667563295) by decide +kernel,
    show n71_c_000xm = (-23923121220592074753) by decide +kernel,
    show n71_c_000ym = 2017612633061982207 by decide +kernel,
    show n71_c_000y1 = 3112888062438486834 by decide +kernel]
  exact n71_c_L0002

end MockTheta.N71
