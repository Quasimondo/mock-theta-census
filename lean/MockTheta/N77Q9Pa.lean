module

public import MockTheta.N77Q9As
public import MockTheta.N77Q9C1
public import MockTheta.N77Q9C2
public import MockTheta.N77Q9C3
public import MockTheta.N77Q9C4
public import MockTheta.N77Q9C5
public import MockTheta.N77Q9C6
public import MockTheta.N77Q9C7
public import MockTheta.N77Q9C8
public import MockTheta.N77Q9C9
public import MockTheta.N77Q9C10
public import MockTheta.N77Q9C11
public import MockTheta.N77Q9C12
import Mathlib.Tactic

/-!
# v280 Lemma P387: the straight blocks of the 12-patch atlas

Each straight left (right) block of the atlas of v280 Lemma P387 as an `n77_q9_LRay` (`n77_q9_RRay`)
statement, from its half-block certificate `n77_q9_sOK` (files `N77Q9C1`–`N77Q9C12`).
-/

@[expose] public section

open scoped Real

namespace MockTheta.N77

open QSeries.Ball QSeries.Ball.CBall

theorem n77_q9_Jh_L0_blk : n77_q9_LRay (-153 / 2) (-164) (-155) (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L0_ok rfl (by norm_num [n77_q9_Jh_L0]) (by norm_num [n77_q9_Jh_L0])
    (by norm_num [n77_q9_Jh_L0]) (by norm_num [n77_q9_Jh_L0]) (by norm_num [n77_q9_Jh_L0])

theorem n77_q9_Jh_L1_blk : n77_q9_LRay (-137 / 2) (-156) (-139) (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L1_ok rfl (by norm_num [n77_q9_Jh_L1]) (by norm_num [n77_q9_Jh_L1])
    (by norm_num [n77_q9_Jh_L1]) (by norm_num [n77_q9_Jh_L1]) (by norm_num [n77_q9_Jh_L1])

theorem n77_q9_Jh_L2_blk : n77_q9_LRay (-105 / 2) (-140) (-107) (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L2_ok rfl (by norm_num [n77_q9_Jh_L2]) (by norm_num [n77_q9_Jh_L2])
    (by norm_num [n77_q9_Jh_L2]) (by norm_num [n77_q9_Jh_L2]) (by norm_num [n77_q9_Jh_L2])

theorem n77_q9_Jh_L3_blk : n77_q9_LRay (-41 / 2) (-108) (-43) (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L3_ok rfl (by norm_num [n77_q9_Jh_L3]) (by norm_num [n77_q9_Jh_L3])
    (by norm_num [n77_q9_Jh_L3]) (by norm_num [n77_q9_Jh_L3]) (by norm_num [n77_q9_Jh_L3])

theorem n77_q9_Jh_L4_blk : n77_q9_LRay (87 / 2) (-44) 85 (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L4_ok rfl (by norm_num [n77_q9_Jh_L4]) (by norm_num [n77_q9_Jh_L4])
    (by norm_num [n77_q9_Jh_L4]) (by norm_num [n77_q9_Jh_L4]) (by norm_num [n77_q9_Jh_L4])

theorem n77_q9_Jh_L5_blk : n77_q9_LRay (153 / 2) 82 151 (1 / 2) (3 / 100) :=
  n77_q9_LRay_of n77_q9_Jh_L5_ok rfl (by norm_num [n77_q9_Jh_L5]) (by norm_num [n77_q9_Jh_L5])
    (by norm_num [n77_q9_Jh_L5]) (by norm_num [n77_q9_Jh_L5]) (by norm_num [n77_q9_Jh_L5])

theorem n77_q9_Jh_R0_blk : n77_q9_RRay (-153 / 2) (-164) (-155) (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R0_ok rfl (by norm_num [n77_q9_Jh_R0]) (by norm_num [n77_q9_Jh_R0])
    (by norm_num [n77_q9_Jh_R0]) (by norm_num [n77_q9_Jh_R0]) (by norm_num [n77_q9_Jh_R0])

theorem n77_q9_Jh_R1_blk : n77_q9_RRay (-137 / 2) (-156) (-139) (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R1_ok rfl (by norm_num [n77_q9_Jh_R1]) (by norm_num [n77_q9_Jh_R1])
    (by norm_num [n77_q9_Jh_R1]) (by norm_num [n77_q9_Jh_R1]) (by norm_num [n77_q9_Jh_R1])

theorem n77_q9_Jh_R2_blk : n77_q9_RRay (-105 / 2) (-140) (-107) (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R2_ok rfl (by norm_num [n77_q9_Jh_R2]) (by norm_num [n77_q9_Jh_R2])
    (by norm_num [n77_q9_Jh_R2]) (by norm_num [n77_q9_Jh_R2]) (by norm_num [n77_q9_Jh_R2])

theorem n77_q9_Jh_R3_blk : n77_q9_RRay (-41 / 2) (-108) (-43) (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R3_ok rfl (by norm_num [n77_q9_Jh_R3]) (by norm_num [n77_q9_Jh_R3])
    (by norm_num [n77_q9_Jh_R3]) (by norm_num [n77_q9_Jh_R3]) (by norm_num [n77_q9_Jh_R3])

theorem n77_q9_Jh_R4_blk : n77_q9_RRay (87 / 2) (-44) 85 (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R4_ok rfl (by norm_num [n77_q9_Jh_R4]) (by norm_num [n77_q9_Jh_R4])
    (by norm_num [n77_q9_Jh_R4]) (by norm_num [n77_q9_Jh_R4]) (by norm_num [n77_q9_Jh_R4])

theorem n77_q9_Jh_R5_blk : n77_q9_RRay (153 / 2) 82 151 (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R5_ok rfl (by norm_num [n77_q9_Jh_R5]) (by norm_num [n77_q9_Jh_R5])
    (by norm_num [n77_q9_Jh_R5]) (by norm_num [n77_q9_Jh_R5]) (by norm_num [n77_q9_Jh_R5])

theorem n77_q9_Jh_R6_blk : n77_q9_RRay (163 / 2) (299 / 2) 161 (1 / 2) (3 / 100) :=
  n77_q9_RRay_of n77_q9_Jh_R6_ok rfl (by norm_num [n77_q9_Jh_R6]) (by norm_num [n77_q9_Jh_R6])
    (by norm_num [n77_q9_Jh_R6]) (by norm_num [n77_q9_Jh_R6]) (by norm_num [n77_q9_Jh_R6])

theorem n77_q9_JIh_L0_blk : n77_q9_LRay (3 / 2) (-16) 2 (3 / 2) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JIh_L0_ok rfl (by norm_num [n77_q9_JIh_L0]) (by norm_num [n77_q9_JIh_L0])
    (by norm_num [n77_q9_JIh_L0]) (by norm_num [n77_q9_JIh_L0]) (by norm_num [n77_q9_JIh_L0])

theorem n77_q9_JIh_L1_blk : n77_q9_LRay 85 (-1) 168 (3 / 2) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JIh_L1_ok rfl (by norm_num [n77_q9_JIh_L1]) (by norm_num [n77_q9_JIh_L1])
    (by norm_num [n77_q9_JIh_L1]) (by norm_num [n77_q9_JIh_L1]) (by norm_num [n77_q9_JIh_L1])

theorem n77_q9_JIh_L2_blk : n77_q9_LRay (171 / 2) 166 (339 / 2) (3 / 2) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JIh_L2_ok rfl (by norm_num [n77_q9_JIh_L2]) (by norm_num [n77_q9_JIh_L2])
    (by norm_num [n77_q9_JIh_L2]) (by norm_num [n77_q9_JIh_L2]) (by norm_num [n77_q9_JIh_L2])

theorem n77_q9_JIh_R1_blk : n77_q9_RRay (173 / 2) (-1 / 2) 5 (-1 / 2) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JIh_R1_ok rfl (by norm_num [n77_q9_JIh_R1]) (by norm_num [n77_q9_JIh_R1])
    (by norm_num [n77_q9_JIh_R1]) (by norm_num [n77_q9_JIh_R1]) (by norm_num [n77_q9_JIh_R1])

theorem n77_q9_JIh_R2a_blk : n77_q9_RRay 87 2 90 (-1 / 2) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JIh_R2a_ok rfl (by norm_num [n77_q9_JIh_R2a]) (by norm_num [n77_q9_JIh_R2a])
    (by norm_num [n77_q9_JIh_R2a]) (by norm_num [n77_q9_JIh_R2a]) (by norm_num [n77_q9_JIh_R2a])

theorem n77_q9_JIh_R2b_blk : n77_q9_RRay 87 (179 / 2) (339 / 2) (-1 / 2) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JIh_R2b_ok rfl (by norm_num [n77_q9_JIh_R2b]) (by norm_num [n77_q9_JIh_R2b])
    (by norm_num [n77_q9_JIh_R2b]) (by norm_num [n77_q9_JIh_R2b]) (by norm_num [n77_q9_JIh_R2b])

theorem n77_q9_J1_L0_blk : n77_q9_LRay (-163 / 2) (-169) (-165) (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L0_ok rfl (by norm_num [n77_q9_J1_L0]) (by norm_num [n77_q9_J1_L0])
    (by norm_num [n77_q9_J1_L0]) (by norm_num [n77_q9_J1_L0]) (by norm_num [n77_q9_J1_L0])

theorem n77_q9_J1_L1_blk : n77_q9_LRay (-157 / 2) (-166) (-159) (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L1_ok rfl (by norm_num [n77_q9_J1_L1]) (by norm_num [n77_q9_J1_L1])
    (by norm_num [n77_q9_J1_L1]) (by norm_num [n77_q9_J1_L1]) (by norm_num [n77_q9_J1_L1])

theorem n77_q9_J1_L2_blk : n77_q9_LRay (-145 / 2) (-160) (-147) (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L2_ok rfl (by norm_num [n77_q9_J1_L2]) (by norm_num [n77_q9_J1_L2])
    (by norm_num [n77_q9_J1_L2]) (by norm_num [n77_q9_J1_L2]) (by norm_num [n77_q9_J1_L2])

theorem n77_q9_J1_L3_blk : n77_q9_LRay (-121 / 2) (-148) (-123) (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L3_ok rfl (by norm_num [n77_q9_J1_L3]) (by norm_num [n77_q9_J1_L3])
    (by norm_num [n77_q9_J1_L3]) (by norm_num [n77_q9_J1_L3]) (by norm_num [n77_q9_J1_L3])

theorem n77_q9_J1_L4_blk : n77_q9_LRay (-73 / 2) (-124) (-75) (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L4_ok rfl (by norm_num [n77_q9_J1_L4]) (by norm_num [n77_q9_J1_L4])
    (by norm_num [n77_q9_J1_L4]) (by norm_num [n77_q9_J1_L4]) (by norm_num [n77_q9_J1_L4])

theorem n77_q9_J1_L5_blk : n77_q9_LRay (23 / 2) (-76) 21 (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L5_ok rfl (by norm_num [n77_q9_J1_L5]) (by norm_num [n77_q9_J1_L5])
    (by norm_num [n77_q9_J1_L5]) (by norm_num [n77_q9_J1_L5]) (by norm_num [n77_q9_J1_L5])

theorem n77_q9_J1_L6_blk : n77_q9_LRay 22 18 42 (1 / 20) (1 / 50) :=
  n77_q9_LRay_of n77_q9_J1_L6_ok rfl (by norm_num [n77_q9_J1_L6]) (by norm_num [n77_q9_J1_L6])
    (by norm_num [n77_q9_J1_L6]) (by norm_num [n77_q9_J1_L6]) (by norm_num [n77_q9_J1_L6])

theorem n77_q9_J1_R0_blk : n77_q9_RRay (-163 / 2) (-169) (-165) (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R0_ok rfl (by norm_num [n77_q9_J1_R0]) (by norm_num [n77_q9_J1_R0])
    (by norm_num [n77_q9_J1_R0]) (by norm_num [n77_q9_J1_R0]) (by norm_num [n77_q9_J1_R0])

theorem n77_q9_J1_R1_blk : n77_q9_RRay (-157 / 2) (-166) (-159) (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R1_ok rfl (by norm_num [n77_q9_J1_R1]) (by norm_num [n77_q9_J1_R1])
    (by norm_num [n77_q9_J1_R1]) (by norm_num [n77_q9_J1_R1]) (by norm_num [n77_q9_J1_R1])

theorem n77_q9_J1_R2_blk : n77_q9_RRay (-145 / 2) (-160) (-147) (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R2_ok rfl (by norm_num [n77_q9_J1_R2]) (by norm_num [n77_q9_J1_R2])
    (by norm_num [n77_q9_J1_R2]) (by norm_num [n77_q9_J1_R2]) (by norm_num [n77_q9_J1_R2])

theorem n77_q9_J1_R3_blk : n77_q9_RRay (-121 / 2) (-148) (-123) (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R3_ok rfl (by norm_num [n77_q9_J1_R3]) (by norm_num [n77_q9_J1_R3])
    (by norm_num [n77_q9_J1_R3]) (by norm_num [n77_q9_J1_R3]) (by norm_num [n77_q9_J1_R3])

theorem n77_q9_J1_R4_blk : n77_q9_RRay (-73 / 2) (-124) (-75) (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R4_ok rfl (by norm_num [n77_q9_J1_R4]) (by norm_num [n77_q9_J1_R4])
    (by norm_num [n77_q9_J1_R4]) (by norm_num [n77_q9_J1_R4]) (by norm_num [n77_q9_J1_R4])

theorem n77_q9_J1_R5_blk : n77_q9_RRay (23 / 2) (-76) 21 (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R5_ok rfl (by norm_num [n77_q9_J1_R5]) (by norm_num [n77_q9_J1_R5])
    (by norm_num [n77_q9_J1_R5]) (by norm_num [n77_q9_J1_R5]) (by norm_num [n77_q9_J1_R5])

theorem n77_q9_J1_R6_blk : n77_q9_RRay 22 18 42 (22 / 25) (1 / 50) :=
  n77_q9_RRay_of n77_q9_J1_R6_ok rfl (by norm_num [n77_q9_J1_R6]) (by norm_num [n77_q9_J1_R6])
    (by norm_num [n77_q9_J1_R6]) (by norm_num [n77_q9_J1_R6]) (by norm_num [n77_q9_J1_R6])

theorem n77_q9_J2_L0_blk : n77_q9_LRay (-159 / 2) (-167) (-161) (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L0_ok rfl (by norm_num [n77_q9_J2_L0]) (by norm_num [n77_q9_J2_L0])
    (by norm_num [n77_q9_J2_L0]) (by norm_num [n77_q9_J2_L0]) (by norm_num [n77_q9_J2_L0])

theorem n77_q9_J2_L1_blk : n77_q9_LRay (-149 / 2) (-162) (-151) (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L1_ok rfl (by norm_num [n77_q9_J2_L1]) (by norm_num [n77_q9_J2_L1])
    (by norm_num [n77_q9_J2_L1]) (by norm_num [n77_q9_J2_L1]) (by norm_num [n77_q9_J2_L1])

theorem n77_q9_J2_L2_blk : n77_q9_LRay (-129 / 2) (-152) (-131) (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L2_ok rfl (by norm_num [n77_q9_J2_L2]) (by norm_num [n77_q9_J2_L2])
    (by norm_num [n77_q9_J2_L2]) (by norm_num [n77_q9_J2_L2]) (by norm_num [n77_q9_J2_L2])

theorem n77_q9_J2_L3_blk : n77_q9_LRay (-89 / 2) (-132) (-91) (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L3_ok rfl (by norm_num [n77_q9_J2_L3]) (by norm_num [n77_q9_J2_L3])
    (by norm_num [n77_q9_J2_L3]) (by norm_num [n77_q9_J2_L3]) (by norm_num [n77_q9_J2_L3])

theorem n77_q9_J2_L4_blk : n77_q9_LRay (-9 / 2) (-92) (-11) (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L4_ok rfl (by norm_num [n77_q9_J2_L4]) (by norm_num [n77_q9_J2_L4])
    (by norm_num [n77_q9_J2_L4]) (by norm_num [n77_q9_J2_L4]) (by norm_num [n77_q9_J2_L4])

theorem n77_q9_J2_L5_blk : n77_q9_LRay 40 (-14) 78 (1 / 10) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J2_L5_ok rfl (by norm_num [n77_q9_J2_L5]) (by norm_num [n77_q9_J2_L5])
    (by norm_num [n77_q9_J2_L5]) (by norm_num [n77_q9_J2_L5]) (by norm_num [n77_q9_J2_L5])

theorem n77_q9_J2_R0_blk : n77_q9_RRay (-159 / 2) (-167) (-161) (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R0_ok rfl (by norm_num [n77_q9_J2_R0]) (by norm_num [n77_q9_J2_R0])
    (by norm_num [n77_q9_J2_R0]) (by norm_num [n77_q9_J2_R0]) (by norm_num [n77_q9_J2_R0])

theorem n77_q9_J2_R1_blk : n77_q9_RRay (-149 / 2) (-162) (-151) (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R1_ok rfl (by norm_num [n77_q9_J2_R1]) (by norm_num [n77_q9_J2_R1])
    (by norm_num [n77_q9_J2_R1]) (by norm_num [n77_q9_J2_R1]) (by norm_num [n77_q9_J2_R1])

theorem n77_q9_J2_R2_blk : n77_q9_RRay (-129 / 2) (-152) (-131) (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R2_ok rfl (by norm_num [n77_q9_J2_R2]) (by norm_num [n77_q9_J2_R2])
    (by norm_num [n77_q9_J2_R2]) (by norm_num [n77_q9_J2_R2]) (by norm_num [n77_q9_J2_R2])

theorem n77_q9_J2_R3_blk : n77_q9_RRay (-89 / 2) (-132) (-91) (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R3_ok rfl (by norm_num [n77_q9_J2_R3]) (by norm_num [n77_q9_J2_R3])
    (by norm_num [n77_q9_J2_R3]) (by norm_num [n77_q9_J2_R3]) (by norm_num [n77_q9_J2_R3])

theorem n77_q9_J2_R4_blk : n77_q9_RRay (-9 / 2) (-92) (-11) (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R4_ok rfl (by norm_num [n77_q9_J2_R4]) (by norm_num [n77_q9_J2_R4])
    (by norm_num [n77_q9_J2_R4]) (by norm_num [n77_q9_J2_R4]) (by norm_num [n77_q9_J2_R4])

theorem n77_q9_J2_R5_blk : n77_q9_RRay 40 (-14) 78 (39 / 50) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J2_R5_ok rfl (by norm_num [n77_q9_J2_R5]) (by norm_num [n77_q9_J2_R5])
    (by norm_num [n77_q9_J2_R5]) (by norm_num [n77_q9_J2_R5]) (by norm_num [n77_q9_J2_R5])

theorem n77_q9_J3_L0_blk : n77_q9_LRay (-153 / 2) (-164) (-155) (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L0_ok rfl (by norm_num [n77_q9_J3_L0]) (by norm_num [n77_q9_J3_L0])
    (by norm_num [n77_q9_J3_L0]) (by norm_num [n77_q9_J3_L0]) (by norm_num [n77_q9_J3_L0])

theorem n77_q9_J3_L1_blk : n77_q9_LRay (-137 / 2) (-156) (-139) (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L1_ok rfl (by norm_num [n77_q9_J3_L1]) (by norm_num [n77_q9_J3_L1])
    (by norm_num [n77_q9_J3_L1]) (by norm_num [n77_q9_J3_L1]) (by norm_num [n77_q9_J3_L1])

theorem n77_q9_J3_L2_blk : n77_q9_LRay (-105 / 2) (-140) (-107) (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L2_ok rfl (by norm_num [n77_q9_J3_L2]) (by norm_num [n77_q9_J3_L2])
    (by norm_num [n77_q9_J3_L2]) (by norm_num [n77_q9_J3_L2]) (by norm_num [n77_q9_J3_L2])

theorem n77_q9_J3_L3_blk : n77_q9_LRay (-41 / 2) (-108) (-43) (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L3_ok rfl (by norm_num [n77_q9_J3_L3]) (by norm_num [n77_q9_J3_L3])
    (by norm_num [n77_q9_J3_L3]) (by norm_num [n77_q9_J3_L3]) (by norm_num [n77_q9_J3_L3])

theorem n77_q9_J3_L4_blk : n77_q9_LRay (87 / 2) (-44) 85 (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L4_ok rfl (by norm_num [n77_q9_J3_L4]) (by norm_num [n77_q9_J3_L4])
    (by norm_num [n77_q9_J3_L4]) (by norm_num [n77_q9_J3_L4]) (by norm_num [n77_q9_J3_L4])

theorem n77_q9_J3_L5_blk : n77_q9_LRay 58 82 114 (1 / 5) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J3_L5_ok rfl (by norm_num [n77_q9_J3_L5]) (by norm_num [n77_q9_J3_L5])
    (by norm_num [n77_q9_J3_L5]) (by norm_num [n77_q9_J3_L5]) (by norm_num [n77_q9_J3_L5])

theorem n77_q9_J3_R0_blk : n77_q9_RRay (-153 / 2) (-164) (-155) (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R0_ok rfl (by norm_num [n77_q9_J3_R0]) (by norm_num [n77_q9_J3_R0])
    (by norm_num [n77_q9_J3_R0]) (by norm_num [n77_q9_J3_R0]) (by norm_num [n77_q9_J3_R0])

theorem n77_q9_J3_R1_blk : n77_q9_RRay (-137 / 2) (-156) (-139) (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R1_ok rfl (by norm_num [n77_q9_J3_R1]) (by norm_num [n77_q9_J3_R1])
    (by norm_num [n77_q9_J3_R1]) (by norm_num [n77_q9_J3_R1]) (by norm_num [n77_q9_J3_R1])

theorem n77_q9_J3_R2_blk : n77_q9_RRay (-105 / 2) (-140) (-107) (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R2_ok rfl (by norm_num [n77_q9_J3_R2]) (by norm_num [n77_q9_J3_R2])
    (by norm_num [n77_q9_J3_R2]) (by norm_num [n77_q9_J3_R2]) (by norm_num [n77_q9_J3_R2])

theorem n77_q9_J3_R3_blk : n77_q9_RRay (-41 / 2) (-108) (-43) (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R3_ok rfl (by norm_num [n77_q9_J3_R3]) (by norm_num [n77_q9_J3_R3])
    (by norm_num [n77_q9_J3_R3]) (by norm_num [n77_q9_J3_R3]) (by norm_num [n77_q9_J3_R3])

theorem n77_q9_J3_R4_blk : n77_q9_RRay (87 / 2) (-44) 85 (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R4_ok rfl (by norm_num [n77_q9_J3_R4]) (by norm_num [n77_q9_J3_R4])
    (by norm_num [n77_q9_J3_R4]) (by norm_num [n77_q9_J3_R4]) (by norm_num [n77_q9_J3_R4])

theorem n77_q9_J3_R5_blk : n77_q9_RRay 58 82 114 (3 / 5) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J3_R5_ok rfl (by norm_num [n77_q9_J3_R5]) (by norm_num [n77_q9_J3_R5])
    (by norm_num [n77_q9_J3_R5]) (by norm_num [n77_q9_J3_R5]) (by norm_num [n77_q9_J3_R5])

theorem n77_q9_J4_L0_blk : n77_q9_LRay (-137 / 2) (-156) (-139) (7 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J4_L0_ok rfl (by norm_num [n77_q9_J4_L0]) (by norm_num [n77_q9_J4_L0])
    (by norm_num [n77_q9_J4_L0]) (by norm_num [n77_q9_J4_L0]) (by norm_num [n77_q9_J4_L0])

theorem n77_q9_J4_L1_blk : n77_q9_LRay (-105 / 2) (-140) (-107) (7 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J4_L1_ok rfl (by norm_num [n77_q9_J4_L1]) (by norm_num [n77_q9_J4_L1])
    (by norm_num [n77_q9_J4_L1]) (by norm_num [n77_q9_J4_L1]) (by norm_num [n77_q9_J4_L1])

theorem n77_q9_J4_L2_blk : n77_q9_LRay (-41 / 2) (-108) (-43) (7 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J4_L2_ok rfl (by norm_num [n77_q9_J4_L2]) (by norm_num [n77_q9_J4_L2])
    (by norm_num [n77_q9_J4_L2]) (by norm_num [n77_q9_J4_L2]) (by norm_num [n77_q9_J4_L2])

theorem n77_q9_J4_L3_blk : n77_q9_LRay (87 / 2) (-44) 85 (7 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J4_L3_ok rfl (by norm_num [n77_q9_J4_L3]) (by norm_num [n77_q9_J4_L3])
    (by norm_num [n77_q9_J4_L3]) (by norm_num [n77_q9_J4_L3]) (by norm_num [n77_q9_J4_L3])

theorem n77_q9_J4_L4_blk : n77_q9_LRay 70 82 138 (7 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J4_L4_ok rfl (by norm_num [n77_q9_J4_L4]) (by norm_num [n77_q9_J4_L4])
    (by norm_num [n77_q9_J4_L4]) (by norm_num [n77_q9_J4_L4]) (by norm_num [n77_q9_J4_L4])

theorem n77_q9_J4_R0_blk : n77_q9_RRay (-137 / 2) (-156) (-139) (8 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J4_R0_ok rfl (by norm_num [n77_q9_J4_R0]) (by norm_num [n77_q9_J4_R0])
    (by norm_num [n77_q9_J4_R0]) (by norm_num [n77_q9_J4_R0]) (by norm_num [n77_q9_J4_R0])

theorem n77_q9_J4_R1_blk : n77_q9_RRay (-105 / 2) (-140) (-107) (8 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J4_R1_ok rfl (by norm_num [n77_q9_J4_R1]) (by norm_num [n77_q9_J4_R1])
    (by norm_num [n77_q9_J4_R1]) (by norm_num [n77_q9_J4_R1]) (by norm_num [n77_q9_J4_R1])

theorem n77_q9_J4_R2_blk : n77_q9_RRay (-41 / 2) (-108) (-43) (8 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J4_R2_ok rfl (by norm_num [n77_q9_J4_R2]) (by norm_num [n77_q9_J4_R2])
    (by norm_num [n77_q9_J4_R2]) (by norm_num [n77_q9_J4_R2]) (by norm_num [n77_q9_J4_R2])

theorem n77_q9_J4_R3_blk : n77_q9_RRay (87 / 2) (-44) 85 (8 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J4_R3_ok rfl (by norm_num [n77_q9_J4_R3]) (by norm_num [n77_q9_J4_R3])
    (by norm_num [n77_q9_J4_R3]) (by norm_num [n77_q9_J4_R3]) (by norm_num [n77_q9_J4_R3])

theorem n77_q9_J4_R4_blk : n77_q9_RRay 70 82 138 (8 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J4_R4_ok rfl (by norm_num [n77_q9_J4_R4]) (by norm_num [n77_q9_J4_R4])
    (by norm_num [n77_q9_J4_R4]) (by norm_num [n77_q9_J4_R4]) (by norm_num [n77_q9_J4_R4])

theorem n77_q9_J5_L0_blk : n77_q9_LRay (-81 / 2) (-128) (-83) (16 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J5_L0_ok rfl (by norm_num [n77_q9_J5_L0]) (by norm_num [n77_q9_J5_L0])
    (by norm_num [n77_q9_J5_L0]) (by norm_num [n77_q9_J5_L0]) (by norm_num [n77_q9_J5_L0])

theorem n77_q9_J5_L1_blk : n77_q9_LRay (7 / 2) (-84) 5 (16 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J5_L1_ok rfl (by norm_num [n77_q9_J5_L1]) (by norm_num [n77_q9_J5_L1])
    (by norm_num [n77_q9_J5_L1]) (by norm_num [n77_q9_J5_L1]) (by norm_num [n77_q9_J5_L1])

theorem n77_q9_J5_L2_blk : n77_q9_LRay 78 2 154 (16 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J5_L2_ok rfl (by norm_num [n77_q9_J5_L2]) (by norm_num [n77_q9_J5_L2])
    (by norm_num [n77_q9_J5_L2]) (by norm_num [n77_q9_J5_L2]) (by norm_num [n77_q9_J5_L2])

theorem n77_q9_J5_R0_blk : n77_q9_RRay (-81 / 2) (-128) (-83) (3 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J5_R0_ok rfl (by norm_num [n77_q9_J5_R0]) (by norm_num [n77_q9_J5_R0])
    (by norm_num [n77_q9_J5_R0]) (by norm_num [n77_q9_J5_R0]) (by norm_num [n77_q9_J5_R0])

theorem n77_q9_J5_R1_blk : n77_q9_RRay (7 / 2) (-84) 5 (3 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J5_R1_ok rfl (by norm_num [n77_q9_J5_R1]) (by norm_num [n77_q9_J5_R1])
    (by norm_num [n77_q9_J5_R1]) (by norm_num [n77_q9_J5_R1]) (by norm_num [n77_q9_J5_R1])

theorem n77_q9_J5_R2_blk : n77_q9_RRay 78 2 154 (3 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_J5_R2_ok rfl (by norm_num [n77_q9_J5_R2]) (by norm_num [n77_q9_J5_R2])
    (by norm_num [n77_q9_J5_R2]) (by norm_num [n77_q9_J5_R2]) (by norm_num [n77_q9_J5_R2])

theorem n77_q9_J6_L0_blk : n77_q9_LRay (7 / 2) (-84) 5 (17 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J6_L0_ok rfl (by norm_num [n77_q9_J6_L0]) (by norm_num [n77_q9_J6_L0])
    (by norm_num [n77_q9_J6_L0]) (by norm_num [n77_q9_J6_L0]) (by norm_num [n77_q9_J6_L0])

theorem n77_q9_J6_L1_blk : n77_q9_LRay 82 2 162 (17 / 20) (1 / 40) :=
  n77_q9_LRay_of n77_q9_J6_L1_ok rfl (by norm_num [n77_q9_J6_L1]) (by norm_num [n77_q9_J6_L1])
    (by norm_num [n77_q9_J6_L1]) (by norm_num [n77_q9_J6_L1]) (by norm_num [n77_q9_J6_L1])

theorem n77_q9_J6_R0_blk : n77_q9_RRay (7 / 2) (-84) 5 0 (1 / 40) :=
  n77_q9_RRay_of n77_q9_J6_R0_ok rfl (by norm_num [n77_q9_J6_R0]) (by norm_num [n77_q9_J6_R0])
    (by norm_num [n77_q9_J6_R0]) (by norm_num [n77_q9_J6_R0]) (by norm_num [n77_q9_J6_R0])

theorem n77_q9_J6_R1_blk : n77_q9_RRay 82 2 162 0 (1 / 40) :=
  n77_q9_RRay_of n77_q9_J6_R1_ok rfl (by norm_num [n77_q9_J6_R1]) (by norm_num [n77_q9_J6_R1])
    (by norm_num [n77_q9_J6_R1]) (by norm_num [n77_q9_J6_R1]) (by norm_num [n77_q9_J6_R1])

theorem n77_q9_JI1_L0_blk : n77_q9_LRay (3 / 2) (-30) 2 1 (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI1_L0_ok rfl (by norm_num [n77_q9_JI1_L0]) (by norm_num [n77_q9_JI1_L0])
    (by norm_num [n77_q9_JI1_L0]) (by norm_num [n77_q9_JI1_L0]) (by norm_num [n77_q9_JI1_L0])

theorem n77_q9_JI1_L1_blk : n77_q9_LRay 83 (-1) 164 1 (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI1_L1_ok rfl (by norm_num [n77_q9_JI1_L1]) (by norm_num [n77_q9_JI1_L1])
    (by norm_num [n77_q9_JI1_L1]) (by norm_num [n77_q9_JI1_L1]) (by norm_num [n77_q9_JI1_L1])

theorem n77_q9_JI1_R2_blk : n77_q9_RRay (167 / 2) (-1 / 2) 164 (-3 / 20) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JI1_R2_ok rfl (by norm_num [n77_q9_JI1_R2]) (by norm_num [n77_q9_JI1_R2])
    (by norm_num [n77_q9_JI1_R2]) (by norm_num [n77_q9_JI1_R2]) (by norm_num [n77_q9_JI1_R2])

theorem n77_q9_JI2_L0_blk : n77_q9_LRay (3 / 2) (-23) 2 (28 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI2_L0_ok rfl (by norm_num [n77_q9_JI2_L0]) (by norm_num [n77_q9_JI2_L0])
    (by norm_num [n77_q9_JI2_L0]) (by norm_num [n77_q9_JI2_L0]) (by norm_num [n77_q9_JI2_L0])

theorem n77_q9_JI2_L1_blk : n77_q9_LRay 84 (-1) 90 (28 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI2_L1_ok rfl (by norm_num [n77_q9_JI2_L1]) (by norm_num [n77_q9_JI2_L1])
    (by norm_num [n77_q9_JI2_L1]) (by norm_num [n77_q9_JI2_L1]) (by norm_num [n77_q9_JI2_L1])

theorem n77_q9_JI2_L2_blk : n77_q9_LRay 84 85 166 (28 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI2_L2_ok rfl (by norm_num [n77_q9_JI2_L2]) (by norm_num [n77_q9_JI2_L2])
    (by norm_num [n77_q9_JI2_L2]) (by norm_num [n77_q9_JI2_L2]) (by norm_num [n77_q9_JI2_L2])

theorem n77_q9_JI2_R1_blk : n77_q9_RRay 85 (-1 / 2) 166 (-3 / 10) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JI2_R1_ok rfl (by norm_num [n77_q9_JI2_R1]) (by norm_num [n77_q9_JI2_R1])
    (by norm_num [n77_q9_JI2_R1]) (by norm_num [n77_q9_JI2_R1]) (by norm_num [n77_q9_JI2_R1])

theorem n77_q9_JI3_L0_blk : n77_q9_LRay (3 / 2) (-18) 2 (32 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI3_L0_ok rfl (by norm_num [n77_q9_JI3_L0]) (by norm_num [n77_q9_JI3_L0])
    (by norm_num [n77_q9_JI3_L0]) (by norm_num [n77_q9_JI3_L0]) (by norm_num [n77_q9_JI3_L0])

theorem n77_q9_JI3_L1_blk : n77_q9_LRay (169 / 2) (-1) 167 (32 / 25) (1 / 40) :=
  n77_q9_LRay_of n77_q9_JI3_L1_ok rfl (by norm_num [n77_q9_JI3_L1]) (by norm_num [n77_q9_JI3_L1])
    (by norm_num [n77_q9_JI3_L1]) (by norm_num [n77_q9_JI3_L1]) (by norm_num [n77_q9_JI3_L1])

theorem n77_q9_JI3_R1_blk : n77_q9_RRay (173 / 2) (-1 / 2) 167 (-11 / 25) (1 / 40) :=
  n77_q9_RRay_of n77_q9_JI3_R1_ok rfl (by norm_num [n77_q9_JI3_R1]) (by norm_num [n77_q9_JI3_R1])
    (by norm_num [n77_q9_JI3_R1]) (by norm_num [n77_q9_JI3_R1]) (by norm_num [n77_q9_JI3_R1])

theorem n77_q9_JI4_L0_blk : n77_q9_LRay (3 / 2) (-13) 2 (71 / 50) (1 / 50) :=
  n77_q9_LRay_of n77_q9_JI4_L0_ok rfl (by norm_num [n77_q9_JI4_L0]) (by norm_num [n77_q9_JI4_L0])
    (by norm_num [n77_q9_JI4_L0]) (by norm_num [n77_q9_JI4_L0]) (by norm_num [n77_q9_JI4_L0])

theorem n77_q9_JI4_L1_blk : n77_q9_LRay 85 (-1) (337 / 2) (71 / 50) (1 / 50) :=
  n77_q9_LRay_of n77_q9_JI4_L1_ok rfl (by norm_num [n77_q9_JI4_L1]) (by norm_num [n77_q9_JI4_L1])
    (by norm_num [n77_q9_JI4_L1]) (by norm_num [n77_q9_JI4_L1]) (by norm_num [n77_q9_JI4_L1])

theorem n77_q9_JI4_R1_blk : n77_q9_RRay (173 / 2) (-1 / 2) 5 (-11 / 20) (1 / 50) :=
  n77_q9_RRay_of n77_q9_JI4_R1_ok rfl (by norm_num [n77_q9_JI4_R1]) (by norm_num [n77_q9_JI4_R1])
    (by norm_num [n77_q9_JI4_R1]) (by norm_num [n77_q9_JI4_R1]) (by norm_num [n77_q9_JI4_R1])

theorem n77_q9_JI4_R2_blk : n77_q9_RRay 87 2 (337 / 2) (-11 / 20) (1 / 50) :=
  n77_q9_RRay_of n77_q9_JI4_R2_ok rfl (by norm_num [n77_q9_JI4_R2]) (by norm_num [n77_q9_JI4_R2])
    (by norm_num [n77_q9_JI4_R2]) (by norm_num [n77_q9_JI4_R2]) (by norm_num [n77_q9_JI4_R2])

end MockTheta.N77
