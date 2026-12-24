module

public import MockTheta.N71CDCheck

/-!
# Lemma P269 (d) of v218: the root rectangle of the quadtree

`[X₀, X₁] × [Y₀, Y₁]` (in units `1/S`) contains `[−1.42, 0.55] × [0.05, 1]`; it is split once
into four rectangles, each checked in its own file (`N71CDQ0.lean`, …, `N71CDQ3.lean`).
-/

@[expose] public section

namespace MockTheta.N71

open QSeries.Ball

/-- The corners of the root rectangle and its centre (in units `1/S`). -/
def n71_c_X0 : ℤ := -(142 * S / 100 + 1)
def n71_c_X1 : ℤ := 55 * S / 100 + 1
def n71_c_Y0 : ℤ := 5 * S / 100
def n71_c_Y1 : ℤ := S
def n71_c_Xm : ℤ := (n71_c_X0 + n71_c_X1) / 2
def n71_c_Ym : ℤ := (n71_c_Y0 + n71_c_Y1) / 2

end MockTheta.N71
