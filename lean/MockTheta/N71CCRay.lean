module

public import MockTheta.N71CCCheck

/-!
# Lemma P269 (c) of v218: the kernel checks on `0 ≤ r ≤ 14`

Three runs of `n71_c_rayOK` (`decide +kernel`): `[0, 1]` (110 cells tested, `ρ = 0.74`,
100 terms), `[1, 3]` (`ρ = 0.46`, 45 terms) and `[3, 14]` (`ρ = 0.17`, 20 terms).
-/

@[expose] public section

namespace MockTheta.N71

open QSeries.Ball

set_option maxHeartbeats 0 in
-- a long kernel evaluation (bisection on the ray), with no elaboration involved
theorem n71_c_ray1 : n71_c_rayOK 0 (S * 74 / 100) 100 14 0 S = true := by decide +kernel

set_option maxHeartbeats 0 in
-- a long kernel evaluation
theorem n71_c_ray2 : n71_c_rayOK 1 (S * 46 / 100) 45 14 S (3 * S) = true := by decide +kernel

set_option maxHeartbeats 0 in
-- a long kernel evaluation
theorem n71_c_ray3 : n71_c_rayOK 3 (S * 17 / 100) 20 14 (3 * S) (14 * S) = true := by
  decide +kernel

end MockTheta.N71
