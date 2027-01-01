module

public import MockTheta.N71CDRoot

/-!
# Lemma P269 (d) of v218: the corners of sub-quadrant 0 of quadrant 0

Split once more into four rectangles (`N71CDQ000.lean`, …, `N71CDQ003.lean`).
-/

@[expose] public section

namespace MockTheta.N71

def n71_c_a0 : ℤ := n71_c_X0
def n71_c_a1 : ℤ := (n71_c_X0 + n71_c_Xm) / 2
def n71_c_b0 : ℤ := n71_c_Y0
def n71_c_b1 : ℤ := (n71_c_Y0 + n71_c_Ym) / 2
def n71_c_am : ℤ := (n71_c_a0 + n71_c_a1) / 2
def n71_c_bm : ℤ := (n71_c_b0 + n71_c_b1) / 2

end MockTheta.N71
