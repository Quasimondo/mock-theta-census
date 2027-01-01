module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the corners of the quadtree rectangle `000`

Its four children are checked in `N71CDQ0000.lean`, …, `N71CDQ0003.lean`.
-/

@[expose] public section

namespace MockTheta.N71

def n71_c_000x0 : ℤ := n71_c_X0
def n71_c_000x1 : ℤ := (n71_c_X0 + (n71_c_X0 + n71_c_Xm) / 2) / 2
def n71_c_000y0 : ℤ := n71_c_Y0
def n71_c_000y1 : ℤ := (n71_c_Y0 + (n71_c_Y0 + n71_c_Ym) / 2) / 2
def n71_c_000xm : ℤ := (n71_c_000x0 + n71_c_000x1) / 2
def n71_c_000ym : ℤ := (n71_c_000y0 + n71_c_000y1) / 2

end MockTheta.N71
