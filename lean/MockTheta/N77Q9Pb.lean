module

public import MockTheta.N77Q9As
public import MockTheta.N77Q9D1
public import MockTheta.N77Q9D2
public import MockTheta.N77Q9D3
public import MockTheta.N77Q9D4
public import MockTheta.N77Q9D5
public import MockTheta.N77Q9D6
public import MockTheta.N77Q9D7
import Mathlib.Tactic

/-!
# v280 Lemma P387: the one-bend blocks of the 12-patch atlas

The one-bend left block of `J-half` and the one-bend right blocks of the `J − I` patches of the
atlas of v280 Lemma P387 as `n77_q9_BentL` / `n77_q9_BentR` statements, from their piece
certificates (files `N77Q9D1`–`N77Q9D7`).
-/

@[expose] public section

open scoped Real

namespace MockTheta.N77

open QSeries.Ball QSeries.Ball.CBall

/-- Pieces 1 of `n77_q9_Jh_L6`. -/
def n77_q9_Jh_L6_l1 : List n77_q9_RD :=
  [n77_q9_Jh_L6_a0, n77_q9_Jh_L6_a1, n77_q9_Jh_L6_a2, n77_q9_Jh_L6_a3, n77_q9_Jh_L6_a4,
      n77_q9_Jh_L6_a5, n77_q9_Jh_L6_a6, n77_q9_Jh_L6_a7, n77_q9_Jh_L6_a8, n77_q9_Jh_L6_a9,
      n77_q9_Jh_L6_a10, n77_q9_Jh_L6_a11, n77_q9_Jh_L6_a12, n77_q9_Jh_L6_a13, n77_q9_Jh_L6_a14,
      n77_q9_Jh_L6_a15, n77_q9_Jh_L6_a16, n77_q9_Jh_L6_a17, n77_q9_Jh_L6_a18, n77_q9_Jh_L6_a19,
      n77_q9_Jh_L6_a20, n77_q9_Jh_L6_a21, n77_q9_Jh_L6_a22]

theorem n77_q9_Jh_L6_l1_ok : ∀ p ∈ n77_q9_Jh_L6_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_Jh_L6_a0_ok, n77_q9_Jh_L6_a1_ok, n77_q9_Jh_L6_a2_ok,
      n77_q9_Jh_L6_a3_ok, n77_q9_Jh_L6_a4_ok, n77_q9_Jh_L6_a5_ok, n77_q9_Jh_L6_a6_ok,
      n77_q9_Jh_L6_a7_ok, n77_q9_Jh_L6_a8_ok, n77_q9_Jh_L6_a9_ok, n77_q9_Jh_L6_a10_ok,
      n77_q9_Jh_L6_a11_ok, n77_q9_Jh_L6_a12_ok, n77_q9_Jh_L6_a13_ok, n77_q9_Jh_L6_a14_ok,
      n77_q9_Jh_L6_a15_ok, n77_q9_Jh_L6_a16_ok, n77_q9_Jh_L6_a17_ok, n77_q9_Jh_L6_a18_ok,
      n77_q9_Jh_L6_a19_ok, n77_q9_Jh_L6_a20_ok, n77_q9_Jh_L6_a21_ok, n77_q9_Jh_L6_a22_ok⟩

/-- Pieces 2 of `n77_q9_Jh_L6`. -/
def n77_q9_Jh_L6_l2 : List n77_q9_TD :=
  [n77_q9_Jh_L6_b0, n77_q9_Jh_L6_b1, n77_q9_Jh_L6_b2, n77_q9_Jh_L6_b3, n77_q9_Jh_L6_b4,
      n77_q9_Jh_L6_b5, n77_q9_Jh_L6_b6, n77_q9_Jh_L6_b7, n77_q9_Jh_L6_b8, n77_q9_Jh_L6_b9,
      n77_q9_Jh_L6_b10, n77_q9_Jh_L6_b11]

theorem n77_q9_Jh_L6_l2_ok : ∀ p ∈ n77_q9_Jh_L6_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_Jh_L6_b0_ok, n77_q9_Jh_L6_b1_ok, n77_q9_Jh_L6_b2_ok,
      n77_q9_Jh_L6_b3_ok, n77_q9_Jh_L6_b4_ok, n77_q9_Jh_L6_b5_ok, n77_q9_Jh_L6_b6_ok,
      n77_q9_Jh_L6_b7_ok, n77_q9_Jh_L6_b8_ok, n77_q9_Jh_L6_b9_ok, n77_q9_Jh_L6_b10_ok,
      n77_q9_Jh_L6_b11_ok⟩

theorem n77_q9_Jh_L6_blk : n77_q9_BentL 87 2 (147 / 2) (299 / 2) 161 (1 / 2) (3 / 100) :=
  n77_q9_BentL_of n77_q9_Jh_L6_l1 n77_q9_Jh_L6_l2
    (N0 := 1224704) (N1 := 1318912) (g1 := -174) (gA := -147) (an := 500) (ad := 1000) (kn := 30)
    (kd := 1000) (r := 131072)
    n77_q9_Jh_L6_l1_ok n77_q9_Jh_L6_l2_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Pieces 1 of `n77_q9_JIh_R0`. -/
def n77_q9_JIh_R0_l1 : List n77_q9_RD :=
  [n77_q9_JIh_R0_a0, n77_q9_JIh_R0_a1, n77_q9_JIh_R0_a2, n77_q9_JIh_R0_a3, n77_q9_JIh_R0_a4,
      n77_q9_JIh_R0_a5, n77_q9_JIh_R0_a6, n77_q9_JIh_R0_a7, n77_q9_JIh_R0_a8, n77_q9_JIh_R0_a9,
      n77_q9_JIh_R0_a10, n77_q9_JIh_R0_a11, n77_q9_JIh_R0_a12, n77_q9_JIh_R0_a13,
      n77_q9_JIh_R0_a14, n77_q9_JIh_R0_a15, n77_q9_JIh_R0_a16, n77_q9_JIh_R0_a17,
      n77_q9_JIh_R0_a18, n77_q9_JIh_R0_a19, n77_q9_JIh_R0_a20, n77_q9_JIh_R0_a21,
      n77_q9_JIh_R0_a22, n77_q9_JIh_R0_a23, n77_q9_JIh_R0_a24, n77_q9_JIh_R0_a25,
      n77_q9_JIh_R0_a26, n77_q9_JIh_R0_a27, n77_q9_JIh_R0_a28, n77_q9_JIh_R0_a29,
      n77_q9_JIh_R0_a30, n77_q9_JIh_R0_a31]

theorem n77_q9_JIh_R0_l1_ok : ∀ p ∈ n77_q9_JIh_R0_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JIh_R0_a0_ok, n77_q9_JIh_R0_a1_ok, n77_q9_JIh_R0_a2_ok,
      n77_q9_JIh_R0_a3_ok, n77_q9_JIh_R0_a4_ok, n77_q9_JIh_R0_a5_ok, n77_q9_JIh_R0_a6_ok,
      n77_q9_JIh_R0_a7_ok, n77_q9_JIh_R0_a8_ok, n77_q9_JIh_R0_a9_ok, n77_q9_JIh_R0_a10_ok,
      n77_q9_JIh_R0_a11_ok, n77_q9_JIh_R0_a12_ok, n77_q9_JIh_R0_a13_ok, n77_q9_JIh_R0_a14_ok,
      n77_q9_JIh_R0_a15_ok, n77_q9_JIh_R0_a16_ok, n77_q9_JIh_R0_a17_ok, n77_q9_JIh_R0_a18_ok,
      n77_q9_JIh_R0_a19_ok, n77_q9_JIh_R0_a20_ok, n77_q9_JIh_R0_a21_ok, n77_q9_JIh_R0_a22_ok,
      n77_q9_JIh_R0_a23_ok, n77_q9_JIh_R0_a24_ok, n77_q9_JIh_R0_a25_ok, n77_q9_JIh_R0_a26_ok,
      n77_q9_JIh_R0_a27_ok, n77_q9_JIh_R0_a28_ok, n77_q9_JIh_R0_a29_ok, n77_q9_JIh_R0_a30_ok,
      n77_q9_JIh_R0_a31_ok⟩

/-- Pieces 2 of `n77_q9_JIh_R0`. -/
def n77_q9_JIh_R0_l2 : List n77_q9_TD :=
  [n77_q9_JIh_R0_b0, n77_q9_JIh_R0_b1, n77_q9_JIh_R0_b2, n77_q9_JIh_R0_b3, n77_q9_JIh_R0_b4,
      n77_q9_JIh_R0_b5, n77_q9_JIh_R0_b6, n77_q9_JIh_R0_b7, n77_q9_JIh_R0_b8, n77_q9_JIh_R0_b9,
      n77_q9_JIh_R0_b10, n77_q9_JIh_R0_b11, n77_q9_JIh_R0_b12, n77_q9_JIh_R0_b13,
      n77_q9_JIh_R0_b14, n77_q9_JIh_R0_b15]

theorem n77_q9_JIh_R0_l2_ok : ∀ p ∈ n77_q9_JIh_R0_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JIh_R0_b0_ok, n77_q9_JIh_R0_b1_ok, n77_q9_JIh_R0_b2_ok,
      n77_q9_JIh_R0_b3_ok, n77_q9_JIh_R0_b4_ok, n77_q9_JIh_R0_b5_ok, n77_q9_JIh_R0_b6_ok,
      n77_q9_JIh_R0_b7_ok, n77_q9_JIh_R0_b8_ok, n77_q9_JIh_R0_b9_ok, n77_q9_JIh_R0_b10_ok,
      n77_q9_JIh_R0_b11_ok, n77_q9_JIh_R0_b12_ok, n77_q9_JIh_R0_b13_ok, n77_q9_JIh_R0_b14_ok,
      n77_q9_JIh_R0_b15_ok⟩

/-- Pieces 3 of `n77_q9_JIh_R0`. -/
def n77_q9_JIh_R0_l3 : List n77_q9_TD :=
  [n77_q9_JIh_R0_c0, n77_q9_JIh_R0_c1, n77_q9_JIh_R0_c2, n77_q9_JIh_R0_c3, n77_q9_JIh_R0_c4,
      n77_q9_JIh_R0_c5, n77_q9_JIh_R0_c6, n77_q9_JIh_R0_c7, n77_q9_JIh_R0_c8, n77_q9_JIh_R0_c9,
      n77_q9_JIh_R0_c10, n77_q9_JIh_R0_c11, n77_q9_JIh_R0_c12, n77_q9_JIh_R0_c13,
      n77_q9_JIh_R0_c14, n77_q9_JIh_R0_c15]

theorem n77_q9_JIh_R0_l3_ok : ∀ p ∈ n77_q9_JIh_R0_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JIh_R0_c0_ok, n77_q9_JIh_R0_c1_ok, n77_q9_JIh_R0_c2_ok,
      n77_q9_JIh_R0_c3_ok, n77_q9_JIh_R0_c4_ok, n77_q9_JIh_R0_c5_ok, n77_q9_JIh_R0_c6_ok,
      n77_q9_JIh_R0_c7_ok, n77_q9_JIh_R0_c8_ok, n77_q9_JIh_R0_c9_ok, n77_q9_JIh_R0_c10_ok,
      n77_q9_JIh_R0_c11_ok, n77_q9_JIh_R0_c12_ok, n77_q9_JIh_R0_c13_ok, n77_q9_JIh_R0_c14_ok,
      n77_q9_JIh_R0_c15_ok⟩

theorem n77_q9_JIh_R0_blk :
    n77_q9_BentR (173 / 2) 2 (-20) (80491 / 65536) (-16) 0 (1 / 2) (1 / 40) :=
  n77_q9_BentR_of n77_q9_JIh_R0_l1 n77_q9_JIh_R0_l2 n77_q9_JIh_R0_l3
    (N0 := -131072) (N1 := 0) (g0 := 173) (gA := 40) (an := 500) (ad := 1000) (kn := 25) (kd :=
    1000) (r := 131072) (uc := 80491)
    n77_q9_JIh_R0_l1_ok n77_q9_JIh_R0_l2_ok n77_q9_JIh_R0_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pieces 1 of `n77_q9_JI1_R0`. -/
def n77_q9_JI1_R0_l1 : List n77_q9_RD :=
  [n77_q9_JI1_R0_a0, n77_q9_JI1_R0_a1, n77_q9_JI1_R0_a2, n77_q9_JI1_R0_a3, n77_q9_JI1_R0_a4,
      n77_q9_JI1_R0_a5, n77_q9_JI1_R0_a6, n77_q9_JI1_R0_a7, n77_q9_JI1_R0_a8, n77_q9_JI1_R0_a9,
      n77_q9_JI1_R0_a10, n77_q9_JI1_R0_a11, n77_q9_JI1_R0_a12, n77_q9_JI1_R0_a13,
      n77_q9_JI1_R0_a14, n77_q9_JI1_R0_a15, n77_q9_JI1_R0_a16, n77_q9_JI1_R0_a17,
      n77_q9_JI1_R0_a18, n77_q9_JI1_R0_a19, n77_q9_JI1_R0_a20, n77_q9_JI1_R0_a21,
      n77_q9_JI1_R0_a22, n77_q9_JI1_R0_a23, n77_q9_JI1_R0_a24, n77_q9_JI1_R0_a25,
      n77_q9_JI1_R0_a26, n77_q9_JI1_R0_a27, n77_q9_JI1_R0_a28, n77_q9_JI1_R0_a29,
      n77_q9_JI1_R0_a30, n77_q9_JI1_R0_a31]

theorem n77_q9_JI1_R0_l1_ok : ∀ p ∈ n77_q9_JI1_R0_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R0_a0_ok, n77_q9_JI1_R0_a1_ok, n77_q9_JI1_R0_a2_ok,
      n77_q9_JI1_R0_a3_ok, n77_q9_JI1_R0_a4_ok, n77_q9_JI1_R0_a5_ok, n77_q9_JI1_R0_a6_ok,
      n77_q9_JI1_R0_a7_ok, n77_q9_JI1_R0_a8_ok, n77_q9_JI1_R0_a9_ok, n77_q9_JI1_R0_a10_ok,
      n77_q9_JI1_R0_a11_ok, n77_q9_JI1_R0_a12_ok, n77_q9_JI1_R0_a13_ok, n77_q9_JI1_R0_a14_ok,
      n77_q9_JI1_R0_a15_ok, n77_q9_JI1_R0_a16_ok, n77_q9_JI1_R0_a17_ok, n77_q9_JI1_R0_a18_ok,
      n77_q9_JI1_R0_a19_ok, n77_q9_JI1_R0_a20_ok, n77_q9_JI1_R0_a21_ok, n77_q9_JI1_R0_a22_ok,
      n77_q9_JI1_R0_a23_ok, n77_q9_JI1_R0_a24_ok, n77_q9_JI1_R0_a25_ok, n77_q9_JI1_R0_a26_ok,
      n77_q9_JI1_R0_a27_ok, n77_q9_JI1_R0_a28_ok, n77_q9_JI1_R0_a29_ok, n77_q9_JI1_R0_a30_ok,
      n77_q9_JI1_R0_a31_ok⟩

/-- Pieces 2 of `n77_q9_JI1_R0`. -/
def n77_q9_JI1_R0_l2 : List n77_q9_TD :=
  [n77_q9_JI1_R0_b0, n77_q9_JI1_R0_b1, n77_q9_JI1_R0_b2, n77_q9_JI1_R0_b3, n77_q9_JI1_R0_b4,
      n77_q9_JI1_R0_b5, n77_q9_JI1_R0_b6, n77_q9_JI1_R0_b7, n77_q9_JI1_R0_b8, n77_q9_JI1_R0_b9,
      n77_q9_JI1_R0_b10, n77_q9_JI1_R0_b11, n77_q9_JI1_R0_b12, n77_q9_JI1_R0_b13,
      n77_q9_JI1_R0_b14, n77_q9_JI1_R0_b15]

theorem n77_q9_JI1_R0_l2_ok : ∀ p ∈ n77_q9_JI1_R0_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R0_b0_ok, n77_q9_JI1_R0_b1_ok, n77_q9_JI1_R0_b2_ok,
      n77_q9_JI1_R0_b3_ok, n77_q9_JI1_R0_b4_ok, n77_q9_JI1_R0_b5_ok, n77_q9_JI1_R0_b6_ok,
      n77_q9_JI1_R0_b7_ok, n77_q9_JI1_R0_b8_ok, n77_q9_JI1_R0_b9_ok, n77_q9_JI1_R0_b10_ok,
      n77_q9_JI1_R0_b11_ok, n77_q9_JI1_R0_b12_ok, n77_q9_JI1_R0_b13_ok, n77_q9_JI1_R0_b14_ok,
      n77_q9_JI1_R0_b15_ok⟩

/-- Pieces 3 of `n77_q9_JI1_R0`. -/
def n77_q9_JI1_R0_l3 : List n77_q9_TD :=
  [n77_q9_JI1_R0_c0, n77_q9_JI1_R0_c1, n77_q9_JI1_R0_c2, n77_q9_JI1_R0_c3, n77_q9_JI1_R0_c4,
      n77_q9_JI1_R0_c5, n77_q9_JI1_R0_c6, n77_q9_JI1_R0_c7, n77_q9_JI1_R0_c8, n77_q9_JI1_R0_c9,
      n77_q9_JI1_R0_c10, n77_q9_JI1_R0_c11, n77_q9_JI1_R0_c12, n77_q9_JI1_R0_c13,
      n77_q9_JI1_R0_c14, n77_q9_JI1_R0_c15]

theorem n77_q9_JI1_R0_l3_ok : ∀ p ∈ n77_q9_JI1_R0_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R0_c0_ok, n77_q9_JI1_R0_c1_ok, n77_q9_JI1_R0_c2_ok,
      n77_q9_JI1_R0_c3_ok, n77_q9_JI1_R0_c4_ok, n77_q9_JI1_R0_c5_ok, n77_q9_JI1_R0_c6_ok,
      n77_q9_JI1_R0_c7_ok, n77_q9_JI1_R0_c8_ok, n77_q9_JI1_R0_c9_ok, n77_q9_JI1_R0_c10_ok,
      n77_q9_JI1_R0_c11_ok, n77_q9_JI1_R0_c12_ok, n77_q9_JI1_R0_c13_ok, n77_q9_JI1_R0_c14_ok,
      n77_q9_JI1_R0_c15_ok⟩

theorem n77_q9_JI1_R0_blk :
    n77_q9_BentR (171 / 2) (117965 / 65536) (-28) (47507 / 32768) (-30) (-14) (3 / 20) (1 / 40) :=
  n77_q9_BentR_of n77_q9_JI1_R0_l1 n77_q9_JI1_R0_l2 n77_q9_JI1_R0_l3
    (N0 := -245760) (N1 := -114688) (g0 := 171) (gA := 56) (an := 150) (ad := 1000) (kn := 25) (kd
    := 1000) (r := 117965) (uc := 95014)
    n77_q9_JI1_R0_l1_ok n77_q9_JI1_R0_l2_ok n77_q9_JI1_R0_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pieces 1 of `n77_q9_JI1_R1`. -/
def n77_q9_JI1_R1_l1 : List n77_q9_RD :=
  [n77_q9_JI1_R1_a0, n77_q9_JI1_R1_a1, n77_q9_JI1_R1_a2, n77_q9_JI1_R1_a3, n77_q9_JI1_R1_a4,
      n77_q9_JI1_R1_a5, n77_q9_JI1_R1_a6, n77_q9_JI1_R1_a7, n77_q9_JI1_R1_a8, n77_q9_JI1_R1_a9,
      n77_q9_JI1_R1_a10, n77_q9_JI1_R1_a11, n77_q9_JI1_R1_a12, n77_q9_JI1_R1_a13,
      n77_q9_JI1_R1_a14, n77_q9_JI1_R1_a15, n77_q9_JI1_R1_a16, n77_q9_JI1_R1_a17,
      n77_q9_JI1_R1_a18, n77_q9_JI1_R1_a19, n77_q9_JI1_R1_a20, n77_q9_JI1_R1_a21,
      n77_q9_JI1_R1_a22, n77_q9_JI1_R1_a23, n77_q9_JI1_R1_a24, n77_q9_JI1_R1_a25,
      n77_q9_JI1_R1_a26, n77_q9_JI1_R1_a27, n77_q9_JI1_R1_a28, n77_q9_JI1_R1_a29,
      n77_q9_JI1_R1_a30, n77_q9_JI1_R1_a31]

theorem n77_q9_JI1_R1_l1_ok : ∀ p ∈ n77_q9_JI1_R1_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R1_a0_ok, n77_q9_JI1_R1_a1_ok, n77_q9_JI1_R1_a2_ok,
      n77_q9_JI1_R1_a3_ok, n77_q9_JI1_R1_a4_ok, n77_q9_JI1_R1_a5_ok, n77_q9_JI1_R1_a6_ok,
      n77_q9_JI1_R1_a7_ok, n77_q9_JI1_R1_a8_ok, n77_q9_JI1_R1_a9_ok, n77_q9_JI1_R1_a10_ok,
      n77_q9_JI1_R1_a11_ok, n77_q9_JI1_R1_a12_ok, n77_q9_JI1_R1_a13_ok, n77_q9_JI1_R1_a14_ok,
      n77_q9_JI1_R1_a15_ok, n77_q9_JI1_R1_a16_ok, n77_q9_JI1_R1_a17_ok, n77_q9_JI1_R1_a18_ok,
      n77_q9_JI1_R1_a19_ok, n77_q9_JI1_R1_a20_ok, n77_q9_JI1_R1_a21_ok, n77_q9_JI1_R1_a22_ok,
      n77_q9_JI1_R1_a23_ok, n77_q9_JI1_R1_a24_ok, n77_q9_JI1_R1_a25_ok, n77_q9_JI1_R1_a26_ok,
      n77_q9_JI1_R1_a27_ok, n77_q9_JI1_R1_a28_ok, n77_q9_JI1_R1_a29_ok, n77_q9_JI1_R1_a30_ok,
      n77_q9_JI1_R1_a31_ok⟩

/-- Pieces 2 of `n77_q9_JI1_R1`. -/
def n77_q9_JI1_R1_l2 : List n77_q9_TD :=
  [n77_q9_JI1_R1_b0, n77_q9_JI1_R1_b1, n77_q9_JI1_R1_b2, n77_q9_JI1_R1_b3, n77_q9_JI1_R1_b4,
      n77_q9_JI1_R1_b5, n77_q9_JI1_R1_b6, n77_q9_JI1_R1_b7, n77_q9_JI1_R1_b8, n77_q9_JI1_R1_b9,
      n77_q9_JI1_R1_b10, n77_q9_JI1_R1_b11, n77_q9_JI1_R1_b12, n77_q9_JI1_R1_b13,
      n77_q9_JI1_R1_b14, n77_q9_JI1_R1_b15]

theorem n77_q9_JI1_R1_l2_ok : ∀ p ∈ n77_q9_JI1_R1_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R1_b0_ok, n77_q9_JI1_R1_b1_ok, n77_q9_JI1_R1_b2_ok,
      n77_q9_JI1_R1_b3_ok, n77_q9_JI1_R1_b4_ok, n77_q9_JI1_R1_b5_ok, n77_q9_JI1_R1_b6_ok,
      n77_q9_JI1_R1_b7_ok, n77_q9_JI1_R1_b8_ok, n77_q9_JI1_R1_b9_ok, n77_q9_JI1_R1_b10_ok,
      n77_q9_JI1_R1_b11_ok, n77_q9_JI1_R1_b12_ok, n77_q9_JI1_R1_b13_ok, n77_q9_JI1_R1_b14_ok,
      n77_q9_JI1_R1_b15_ok⟩

/-- Pieces 3 of `n77_q9_JI1_R1`. -/
def n77_q9_JI1_R1_l3 : List n77_q9_TD :=
  [n77_q9_JI1_R1_c0, n77_q9_JI1_R1_c1, n77_q9_JI1_R1_c2, n77_q9_JI1_R1_c3, n77_q9_JI1_R1_c4,
      n77_q9_JI1_R1_c5, n77_q9_JI1_R1_c6, n77_q9_JI1_R1_c7, n77_q9_JI1_R1_c8, n77_q9_JI1_R1_c9,
      n77_q9_JI1_R1_c10, n77_q9_JI1_R1_c11, n77_q9_JI1_R1_c12, n77_q9_JI1_R1_c13,
      n77_q9_JI1_R1_c14, n77_q9_JI1_R1_c15]

theorem n77_q9_JI1_R1_l3_ok : ∀ p ∈ n77_q9_JI1_R1_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI1_R1_c0_ok, n77_q9_JI1_R1_c1_ok, n77_q9_JI1_R1_c2_ok,
      n77_q9_JI1_R1_c3_ok, n77_q9_JI1_R1_c4_ok, n77_q9_JI1_R1_c5_ok, n77_q9_JI1_R1_c6_ok,
      n77_q9_JI1_R1_c7_ok, n77_q9_JI1_R1_c8_ok, n77_q9_JI1_R1_c9_ok, n77_q9_JI1_R1_c10_ok,
      n77_q9_JI1_R1_c11_ok, n77_q9_JI1_R1_c12_ok, n77_q9_JI1_R1_c13_ok, n77_q9_JI1_R1_c14_ok,
      n77_q9_JI1_R1_c15_ok⟩

theorem n77_q9_JI1_R1_blk :
    n77_q9_BentR (169 / 2) 2 (-20) (39053 / 32768) (-16) 0 (3 / 20) (1 / 40) :=
  n77_q9_BentR_of n77_q9_JI1_R1_l1 n77_q9_JI1_R1_l2 n77_q9_JI1_R1_l3
    (N0 := -131072) (N1 := 0) (g0 := 169) (gA := 40) (an := 150) (ad := 1000) (kn := 25) (kd :=
    1000) (r := 131072) (uc := 78106)
    n77_q9_JI1_R1_l1_ok n77_q9_JI1_R1_l2_ok n77_q9_JI1_R1_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pieces 1 of `n77_q9_JI2_R0`. -/
def n77_q9_JI2_R0_l1 : List n77_q9_RD :=
  [n77_q9_JI2_R0_a0, n77_q9_JI2_R0_a1, n77_q9_JI2_R0_a2, n77_q9_JI2_R0_a3, n77_q9_JI2_R0_a4,
      n77_q9_JI2_R0_a5, n77_q9_JI2_R0_a6, n77_q9_JI2_R0_a7, n77_q9_JI2_R0_a8, n77_q9_JI2_R0_a9,
      n77_q9_JI2_R0_a10, n77_q9_JI2_R0_a11, n77_q9_JI2_R0_a12, n77_q9_JI2_R0_a13,
      n77_q9_JI2_R0_a14, n77_q9_JI2_R0_a15, n77_q9_JI2_R0_a16, n77_q9_JI2_R0_a17,
      n77_q9_JI2_R0_a18, n77_q9_JI2_R0_a19, n77_q9_JI2_R0_a20, n77_q9_JI2_R0_a21,
      n77_q9_JI2_R0_a22, n77_q9_JI2_R0_a23, n77_q9_JI2_R0_a24, n77_q9_JI2_R0_a25,
      n77_q9_JI2_R0_a26, n77_q9_JI2_R0_a27, n77_q9_JI2_R0_a28, n77_q9_JI2_R0_a29,
      n77_q9_JI2_R0_a30, n77_q9_JI2_R0_a31, n77_q9_JI2_R0_a32, n77_q9_JI2_R0_a33,
      n77_q9_JI2_R0_a34, n77_q9_JI2_R0_a35, n77_q9_JI2_R0_a36, n77_q9_JI2_R0_a37,
      n77_q9_JI2_R0_a38, n77_q9_JI2_R0_a39, n77_q9_JI2_R0_a40, n77_q9_JI2_R0_a41,
      n77_q9_JI2_R0_a42, n77_q9_JI2_R0_a43, n77_q9_JI2_R0_a44, n77_q9_JI2_R0_a45]

theorem n77_q9_JI2_R0_l1_ok : ∀ p ∈ n77_q9_JI2_R0_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI2_R0_a0_ok, n77_q9_JI2_R0_a1_ok, n77_q9_JI2_R0_a2_ok,
      n77_q9_JI2_R0_a3_ok, n77_q9_JI2_R0_a4_ok, n77_q9_JI2_R0_a5_ok, n77_q9_JI2_R0_a6_ok,
      n77_q9_JI2_R0_a7_ok, n77_q9_JI2_R0_a8_ok, n77_q9_JI2_R0_a9_ok, n77_q9_JI2_R0_a10_ok,
      n77_q9_JI2_R0_a11_ok, n77_q9_JI2_R0_a12_ok, n77_q9_JI2_R0_a13_ok, n77_q9_JI2_R0_a14_ok,
      n77_q9_JI2_R0_a15_ok, n77_q9_JI2_R0_a16_ok, n77_q9_JI2_R0_a17_ok, n77_q9_JI2_R0_a18_ok,
      n77_q9_JI2_R0_a19_ok, n77_q9_JI2_R0_a20_ok, n77_q9_JI2_R0_a21_ok, n77_q9_JI2_R0_a22_ok,
      n77_q9_JI2_R0_a23_ok, n77_q9_JI2_R0_a24_ok, n77_q9_JI2_R0_a25_ok, n77_q9_JI2_R0_a26_ok,
      n77_q9_JI2_R0_a27_ok, n77_q9_JI2_R0_a28_ok, n77_q9_JI2_R0_a29_ok, n77_q9_JI2_R0_a30_ok,
      n77_q9_JI2_R0_a31_ok, n77_q9_JI2_R0_a32_ok, n77_q9_JI2_R0_a33_ok, n77_q9_JI2_R0_a34_ok,
      n77_q9_JI2_R0_a35_ok, n77_q9_JI2_R0_a36_ok, n77_q9_JI2_R0_a37_ok, n77_q9_JI2_R0_a38_ok,
      n77_q9_JI2_R0_a39_ok, n77_q9_JI2_R0_a40_ok, n77_q9_JI2_R0_a41_ok, n77_q9_JI2_R0_a42_ok,
      n77_q9_JI2_R0_a43_ok, n77_q9_JI2_R0_a44_ok, n77_q9_JI2_R0_a45_ok⟩

/-- Pieces 2 of `n77_q9_JI2_R0`. -/
def n77_q9_JI2_R0_l2 : List n77_q9_TD :=
  [n77_q9_JI2_R0_b0, n77_q9_JI2_R0_b1, n77_q9_JI2_R0_b2, n77_q9_JI2_R0_b3, n77_q9_JI2_R0_b4,
      n77_q9_JI2_R0_b5, n77_q9_JI2_R0_b6, n77_q9_JI2_R0_b7, n77_q9_JI2_R0_b8, n77_q9_JI2_R0_b9,
      n77_q9_JI2_R0_b10, n77_q9_JI2_R0_b11, n77_q9_JI2_R0_b12, n77_q9_JI2_R0_b13,
      n77_q9_JI2_R0_b14, n77_q9_JI2_R0_b15, n77_q9_JI2_R0_b16, n77_q9_JI2_R0_b17,
      n77_q9_JI2_R0_b18, n77_q9_JI2_R0_b19, n77_q9_JI2_R0_b20, n77_q9_JI2_R0_b21, n77_q9_JI2_R0_b22]

theorem n77_q9_JI2_R0_l2_ok : ∀ p ∈ n77_q9_JI2_R0_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI2_R0_b0_ok, n77_q9_JI2_R0_b1_ok, n77_q9_JI2_R0_b2_ok,
      n77_q9_JI2_R0_b3_ok, n77_q9_JI2_R0_b4_ok, n77_q9_JI2_R0_b5_ok, n77_q9_JI2_R0_b6_ok,
      n77_q9_JI2_R0_b7_ok, n77_q9_JI2_R0_b8_ok, n77_q9_JI2_R0_b9_ok, n77_q9_JI2_R0_b10_ok,
      n77_q9_JI2_R0_b11_ok, n77_q9_JI2_R0_b12_ok, n77_q9_JI2_R0_b13_ok, n77_q9_JI2_R0_b14_ok,
      n77_q9_JI2_R0_b15_ok, n77_q9_JI2_R0_b16_ok, n77_q9_JI2_R0_b17_ok, n77_q9_JI2_R0_b18_ok,
      n77_q9_JI2_R0_b19_ok, n77_q9_JI2_R0_b20_ok, n77_q9_JI2_R0_b21_ok, n77_q9_JI2_R0_b22_ok⟩

/-- Pieces 3 of `n77_q9_JI2_R0`. -/
def n77_q9_JI2_R0_l3 : List n77_q9_TD :=
  [n77_q9_JI2_R0_c0, n77_q9_JI2_R0_c1, n77_q9_JI2_R0_c2, n77_q9_JI2_R0_c3, n77_q9_JI2_R0_c4,
      n77_q9_JI2_R0_c5, n77_q9_JI2_R0_c6, n77_q9_JI2_R0_c7, n77_q9_JI2_R0_c8, n77_q9_JI2_R0_c9,
      n77_q9_JI2_R0_c10, n77_q9_JI2_R0_c11, n77_q9_JI2_R0_c12, n77_q9_JI2_R0_c13,
      n77_q9_JI2_R0_c14, n77_q9_JI2_R0_c15, n77_q9_JI2_R0_c16, n77_q9_JI2_R0_c17,
      n77_q9_JI2_R0_c18, n77_q9_JI2_R0_c19, n77_q9_JI2_R0_c20, n77_q9_JI2_R0_c21, n77_q9_JI2_R0_c22]

theorem n77_q9_JI2_R0_l3_ok : ∀ p ∈ n77_q9_JI2_R0_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI2_R0_c0_ok, n77_q9_JI2_R0_c1_ok, n77_q9_JI2_R0_c2_ok,
      n77_q9_JI2_R0_c3_ok, n77_q9_JI2_R0_c4_ok, n77_q9_JI2_R0_c5_ok, n77_q9_JI2_R0_c6_ok,
      n77_q9_JI2_R0_c7_ok, n77_q9_JI2_R0_c8_ok, n77_q9_JI2_R0_c9_ok, n77_q9_JI2_R0_c10_ok,
      n77_q9_JI2_R0_c11_ok, n77_q9_JI2_R0_c12_ok, n77_q9_JI2_R0_c13_ok, n77_q9_JI2_R0_c14_ok,
      n77_q9_JI2_R0_c15_ok, n77_q9_JI2_R0_c16_ok, n77_q9_JI2_R0_c17_ok, n77_q9_JI2_R0_c18_ok,
      n77_q9_JI2_R0_c19_ok, n77_q9_JI2_R0_c20_ok, n77_q9_JI2_R0_c21_ok, n77_q9_JI2_R0_c22_ok⟩

theorem n77_q9_JI2_R0_blk :
    n77_q9_BentR 86 2 (-22) (41799 / 32768) (-23) 0 (3 / 10) (1 / 40) :=
  n77_q9_BentR_of n77_q9_JI2_R0_l1 n77_q9_JI2_R0_l2 n77_q9_JI2_R0_l3
    (N0 := -188416) (N1 := 0) (g0 := 172) (gA := 44) (an := 300) (ad := 1000) (kn := 25) (kd :=
    1000) (r := 131072) (uc := 83598)
    n77_q9_JI2_R0_l1_ok n77_q9_JI2_R0_l2_ok n77_q9_JI2_R0_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pieces 1 of `n77_q9_JI3_R0`. -/
def n77_q9_JI3_R0_l1 : List n77_q9_RD :=
  [n77_q9_JI3_R0_a0, n77_q9_JI3_R0_a1, n77_q9_JI3_R0_a2, n77_q9_JI3_R0_a3, n77_q9_JI3_R0_a4,
      n77_q9_JI3_R0_a5, n77_q9_JI3_R0_a6, n77_q9_JI3_R0_a7, n77_q9_JI3_R0_a8, n77_q9_JI3_R0_a9,
      n77_q9_JI3_R0_a10, n77_q9_JI3_R0_a11, n77_q9_JI3_R0_a12, n77_q9_JI3_R0_a13,
      n77_q9_JI3_R0_a14, n77_q9_JI3_R0_a15, n77_q9_JI3_R0_a16, n77_q9_JI3_R0_a17,
      n77_q9_JI3_R0_a18, n77_q9_JI3_R0_a19, n77_q9_JI3_R0_a20, n77_q9_JI3_R0_a21,
      n77_q9_JI3_R0_a22, n77_q9_JI3_R0_a23, n77_q9_JI3_R0_a24, n77_q9_JI3_R0_a25,
      n77_q9_JI3_R0_a26, n77_q9_JI3_R0_a27, n77_q9_JI3_R0_a28, n77_q9_JI3_R0_a29,
      n77_q9_JI3_R0_a30, n77_q9_JI3_R0_a31, n77_q9_JI3_R0_a32, n77_q9_JI3_R0_a33,
      n77_q9_JI3_R0_a34, n77_q9_JI3_R0_a35]

theorem n77_q9_JI3_R0_l1_ok : ∀ p ∈ n77_q9_JI3_R0_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI3_R0_a0_ok, n77_q9_JI3_R0_a1_ok, n77_q9_JI3_R0_a2_ok,
      n77_q9_JI3_R0_a3_ok, n77_q9_JI3_R0_a4_ok, n77_q9_JI3_R0_a5_ok, n77_q9_JI3_R0_a6_ok,
      n77_q9_JI3_R0_a7_ok, n77_q9_JI3_R0_a8_ok, n77_q9_JI3_R0_a9_ok, n77_q9_JI3_R0_a10_ok,
      n77_q9_JI3_R0_a11_ok, n77_q9_JI3_R0_a12_ok, n77_q9_JI3_R0_a13_ok, n77_q9_JI3_R0_a14_ok,
      n77_q9_JI3_R0_a15_ok, n77_q9_JI3_R0_a16_ok, n77_q9_JI3_R0_a17_ok, n77_q9_JI3_R0_a18_ok,
      n77_q9_JI3_R0_a19_ok, n77_q9_JI3_R0_a20_ok, n77_q9_JI3_R0_a21_ok, n77_q9_JI3_R0_a22_ok,
      n77_q9_JI3_R0_a23_ok, n77_q9_JI3_R0_a24_ok, n77_q9_JI3_R0_a25_ok, n77_q9_JI3_R0_a26_ok,
      n77_q9_JI3_R0_a27_ok, n77_q9_JI3_R0_a28_ok, n77_q9_JI3_R0_a29_ok, n77_q9_JI3_R0_a30_ok,
      n77_q9_JI3_R0_a31_ok, n77_q9_JI3_R0_a32_ok, n77_q9_JI3_R0_a33_ok, n77_q9_JI3_R0_a34_ok,
      n77_q9_JI3_R0_a35_ok⟩

/-- Pieces 2 of `n77_q9_JI3_R0`. -/
def n77_q9_JI3_R0_l2 : List n77_q9_TD :=
  [n77_q9_JI3_R0_b0, n77_q9_JI3_R0_b1, n77_q9_JI3_R0_b2, n77_q9_JI3_R0_b3, n77_q9_JI3_R0_b4,
      n77_q9_JI3_R0_b5, n77_q9_JI3_R0_b6, n77_q9_JI3_R0_b7, n77_q9_JI3_R0_b8, n77_q9_JI3_R0_b9,
      n77_q9_JI3_R0_b10, n77_q9_JI3_R0_b11, n77_q9_JI3_R0_b12, n77_q9_JI3_R0_b13,
      n77_q9_JI3_R0_b14, n77_q9_JI3_R0_b15, n77_q9_JI3_R0_b16, n77_q9_JI3_R0_b17]

theorem n77_q9_JI3_R0_l2_ok : ∀ p ∈ n77_q9_JI3_R0_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI3_R0_b0_ok, n77_q9_JI3_R0_b1_ok, n77_q9_JI3_R0_b2_ok,
      n77_q9_JI3_R0_b3_ok, n77_q9_JI3_R0_b4_ok, n77_q9_JI3_R0_b5_ok, n77_q9_JI3_R0_b6_ok,
      n77_q9_JI3_R0_b7_ok, n77_q9_JI3_R0_b8_ok, n77_q9_JI3_R0_b9_ok, n77_q9_JI3_R0_b10_ok,
      n77_q9_JI3_R0_b11_ok, n77_q9_JI3_R0_b12_ok, n77_q9_JI3_R0_b13_ok, n77_q9_JI3_R0_b14_ok,
      n77_q9_JI3_R0_b15_ok, n77_q9_JI3_R0_b16_ok, n77_q9_JI3_R0_b17_ok⟩

/-- Pieces 3 of `n77_q9_JI3_R0`. -/
def n77_q9_JI3_R0_l3 : List n77_q9_TD :=
  [n77_q9_JI3_R0_c0, n77_q9_JI3_R0_c1, n77_q9_JI3_R0_c2, n77_q9_JI3_R0_c3, n77_q9_JI3_R0_c4,
      n77_q9_JI3_R0_c5, n77_q9_JI3_R0_c6, n77_q9_JI3_R0_c7, n77_q9_JI3_R0_c8, n77_q9_JI3_R0_c9,
      n77_q9_JI3_R0_c10, n77_q9_JI3_R0_c11, n77_q9_JI3_R0_c12, n77_q9_JI3_R0_c13,
      n77_q9_JI3_R0_c14, n77_q9_JI3_R0_c15, n77_q9_JI3_R0_c16, n77_q9_JI3_R0_c17]

theorem n77_q9_JI3_R0_l3_ok : ∀ p ∈ n77_q9_JI3_R0_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI3_R0_c0_ok, n77_q9_JI3_R0_c1_ok, n77_q9_JI3_R0_c2_ok,
      n77_q9_JI3_R0_c3_ok, n77_q9_JI3_R0_c4_ok, n77_q9_JI3_R0_c5_ok, n77_q9_JI3_R0_c6_ok,
      n77_q9_JI3_R0_c7_ok, n77_q9_JI3_R0_c8_ok, n77_q9_JI3_R0_c9_ok, n77_q9_JI3_R0_c10_ok,
      n77_q9_JI3_R0_c11_ok, n77_q9_JI3_R0_c12_ok, n77_q9_JI3_R0_c13_ok, n77_q9_JI3_R0_c14_ok,
      n77_q9_JI3_R0_c15_ok, n77_q9_JI3_R0_c16_ok, n77_q9_JI3_R0_c17_ok⟩

theorem n77_q9_JI3_R0_blk :
    n77_q9_BentR 86 2 (-20) (82267 / 65536) (-18) 0 (11 / 25) (1 / 40) :=
  n77_q9_BentR_of n77_q9_JI3_R0_l1 n77_q9_JI3_R0_l2 n77_q9_JI3_R0_l3
    (N0 := -147456) (N1 := 0) (g0 := 172) (gA := 40) (an := 440) (ad := 1000) (kn := 25) (kd :=
    1000) (r := 131072) (uc := 82267)
    n77_q9_JI3_R0_l1_ok n77_q9_JI3_R0_l2_ok n77_q9_JI3_R0_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Pieces 1 of `n77_q9_JI4_R0`. -/
def n77_q9_JI4_R0_l1 : List n77_q9_RD :=
  [n77_q9_JI4_R0_a0, n77_q9_JI4_R0_a1, n77_q9_JI4_R0_a2, n77_q9_JI4_R0_a3, n77_q9_JI4_R0_a4,
      n77_q9_JI4_R0_a5, n77_q9_JI4_R0_a6, n77_q9_JI4_R0_a7, n77_q9_JI4_R0_a8, n77_q9_JI4_R0_a9,
      n77_q9_JI4_R0_a10, n77_q9_JI4_R0_a11, n77_q9_JI4_R0_a12, n77_q9_JI4_R0_a13,
      n77_q9_JI4_R0_a14, n77_q9_JI4_R0_a15, n77_q9_JI4_R0_a16, n77_q9_JI4_R0_a17,
      n77_q9_JI4_R0_a18, n77_q9_JI4_R0_a19, n77_q9_JI4_R0_a20, n77_q9_JI4_R0_a21,
      n77_q9_JI4_R0_a22, n77_q9_JI4_R0_a23, n77_q9_JI4_R0_a24, n77_q9_JI4_R0_a25]

theorem n77_q9_JI4_R0_l1_ok : ∀ p ∈ n77_q9_JI4_R0_l1, n77_q9_rOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI4_R0_a0_ok, n77_q9_JI4_R0_a1_ok, n77_q9_JI4_R0_a2_ok,
      n77_q9_JI4_R0_a3_ok, n77_q9_JI4_R0_a4_ok, n77_q9_JI4_R0_a5_ok, n77_q9_JI4_R0_a6_ok,
      n77_q9_JI4_R0_a7_ok, n77_q9_JI4_R0_a8_ok, n77_q9_JI4_R0_a9_ok, n77_q9_JI4_R0_a10_ok,
      n77_q9_JI4_R0_a11_ok, n77_q9_JI4_R0_a12_ok, n77_q9_JI4_R0_a13_ok, n77_q9_JI4_R0_a14_ok,
      n77_q9_JI4_R0_a15_ok, n77_q9_JI4_R0_a16_ok, n77_q9_JI4_R0_a17_ok, n77_q9_JI4_R0_a18_ok,
      n77_q9_JI4_R0_a19_ok, n77_q9_JI4_R0_a20_ok, n77_q9_JI4_R0_a21_ok, n77_q9_JI4_R0_a22_ok,
      n77_q9_JI4_R0_a23_ok, n77_q9_JI4_R0_a24_ok, n77_q9_JI4_R0_a25_ok⟩

/-- Pieces 2 of `n77_q9_JI4_R0`. -/
def n77_q9_JI4_R0_l2 : List n77_q9_TD :=
  [n77_q9_JI4_R0_b0, n77_q9_JI4_R0_b1, n77_q9_JI4_R0_b2, n77_q9_JI4_R0_b3, n77_q9_JI4_R0_b4,
      n77_q9_JI4_R0_b5, n77_q9_JI4_R0_b6, n77_q9_JI4_R0_b7, n77_q9_JI4_R0_b8, n77_q9_JI4_R0_b9,
      n77_q9_JI4_R0_b10, n77_q9_JI4_R0_b11, n77_q9_JI4_R0_b12]

theorem n77_q9_JI4_R0_l2_ok : ∀ p ∈ n77_q9_JI4_R0_l2, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI4_R0_b0_ok, n77_q9_JI4_R0_b1_ok, n77_q9_JI4_R0_b2_ok,
      n77_q9_JI4_R0_b3_ok, n77_q9_JI4_R0_b4_ok, n77_q9_JI4_R0_b5_ok, n77_q9_JI4_R0_b6_ok,
      n77_q9_JI4_R0_b7_ok, n77_q9_JI4_R0_b8_ok, n77_q9_JI4_R0_b9_ok, n77_q9_JI4_R0_b10_ok,
      n77_q9_JI4_R0_b11_ok, n77_q9_JI4_R0_b12_ok⟩

/-- Pieces 3 of `n77_q9_JI4_R0`. -/
def n77_q9_JI4_R0_l3 : List n77_q9_TD :=
  [n77_q9_JI4_R0_c0, n77_q9_JI4_R0_c1, n77_q9_JI4_R0_c2, n77_q9_JI4_R0_c3, n77_q9_JI4_R0_c4,
      n77_q9_JI4_R0_c5, n77_q9_JI4_R0_c6, n77_q9_JI4_R0_c7, n77_q9_JI4_R0_c8, n77_q9_JI4_R0_c9,
      n77_q9_JI4_R0_c10, n77_q9_JI4_R0_c11, n77_q9_JI4_R0_c12]

theorem n77_q9_JI4_R0_l3_ok : ∀ p ∈ n77_q9_JI4_R0_l3, n77_q9_tOK p = true :=
  List.forall_iff_forall_mem.mp ⟨n77_q9_JI4_R0_c0_ok, n77_q9_JI4_R0_c1_ok, n77_q9_JI4_R0_c2_ok,
      n77_q9_JI4_R0_c3_ok, n77_q9_JI4_R0_c4_ok, n77_q9_JI4_R0_c5_ok, n77_q9_JI4_R0_c6_ok,
      n77_q9_JI4_R0_c7_ok, n77_q9_JI4_R0_c8_ok, n77_q9_JI4_R0_c9_ok, n77_q9_JI4_R0_c10_ok,
      n77_q9_JI4_R0_c11_ok, n77_q9_JI4_R0_c12_ok⟩

theorem n77_q9_JI4_R0_blk :
    n77_q9_BentR 87 2 (-20) (77509 / 65536) (-13) 0 (11 / 20) (1 / 50) :=
  n77_q9_BentR_of n77_q9_JI4_R0_l1 n77_q9_JI4_R0_l2 n77_q9_JI4_R0_l3
    (N0 := -106496) (N1 := 0) (g0 := 174) (gA := 40) (an := 550) (ad := 1000) (kn := 20) (kd :=
    1000) (r := 131072) (uc := 77509)
    n77_q9_JI4_R0_l1_ok n77_q9_JI4_R0_l2_ok n77_q9_JI4_R0_l3_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num [n77_q9_Dp]) (by norm_num [n77_q9_Dp])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [n77_q9_Dp]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MockTheta.N77
