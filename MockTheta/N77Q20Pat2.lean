module

public import MockTheta.N77Q20Pdef
import Mathlib.Tactic

/-!
# v280 Lemma P387 on the patches `J2`, `J3`, `J4`

The half-block lists of each patch are Q9's certified blocks (`MockTheta.N77Q9Pt`); the patch
function is that of Theorem 316 (`n77_q10_Fp` over the straight blocks of `MockTheta.N77Q10J`,
`MockTheta.N77Q13JI`, `MockTheta.N77Q13JIh`, `MockTheta.N77Q14Jh`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62

/-- Half-blocks `n77_q20_LJ2` (Q9's certified blocks, in order). -/
def n77_q20_LJ2 : List n77_q20_HB :=
  [.ray (-159 / 2) (-167) (-161), .ray (-149 / 2) (-162) (-151), .ray (-129 / 2) (-152) (-131),
    .ray (-89 / 2) (-132) (-91), .ray (-9 / 2) (-92) (-11), .ray 40 (-14) 78]
/-- Half-blocks `n77_q20_RJ2` (Q9's certified blocks, in order). -/
def n77_q20_RJ2 : List n77_q20_HB :=
  [.ray (-159 / 2) (-167) (-161), .ray (-149 / 2) (-162) (-151), .ray (-129 / 2) (-152) (-131),
    .ray (-89 / 2) (-132) (-91), .ray (-9 / 2) (-92) (-11), .ray 40 (-14) 78]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-2`.** -/
theorem n77_q20_pJ2 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ2 n77_q20_RJ2 n77_q10_bJ2
      {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a)
      n77_m9_tgtJ (-334) 156 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ2,
    by norm_num [n77_q20_chain, n77_q20_LJ2, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ2, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ2 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J2_L5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ2, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J2_R5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJ3` (Q9's certified blocks, in order). -/
def n77_q20_LJ3 : List n77_q20_HB :=
  [.ray (-153 / 2) (-164) (-155), .ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107),
    .ray (-41 / 2) (-108) (-43), .ray (87 / 2) (-44) 85, .ray 58 82 114]
/-- Half-blocks `n77_q20_RJ3` (Q9's certified blocks, in order). -/
def n77_q20_RJ3 : List n77_q20_HB :=
  [.ray (-153 / 2) (-164) (-155), .ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107),
    .ray (-41 / 2) (-108) (-43), .ray (87 / 2) (-44) 85, .ray 58 82 114]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-3`.** -/
theorem n77_q20_pJ3 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ3 n77_q20_RJ3 n77_q10_bJ3
      {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a)
      n77_m9_tgtJ (-328) 228 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ3,
    by norm_num [n77_q20_chain, n77_q20_LJ3, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ3, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ3 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ3, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J3_L5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ3, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J3_R5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJ4` (Q9's certified blocks, in order). -/
def n77_q20_LJ4 : List n77_q20_HB :=
  [.ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107), .ray (-41 / 2) (-108) (-43),
    .ray (87 / 2) (-44) 85, .ray 70 82 138]
/-- Half-blocks `n77_q20_RJ4` (Q9's certified blocks, in order). -/
def n77_q20_RJ4 : List n77_q20_HB :=
  [.ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107), .ray (-41 / 2) (-108) (-43),
    .ray (87 / 2) (-44) 85, .ray 70 82 138]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-4`.** -/
theorem n77_q20_pJ4 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ4 n77_q20_RJ4 n77_q10_bJ4
      {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a)
      n77_m9_tgtJ (-312) 276 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ4,
    by norm_num [n77_q20_chain, n77_q20_LJ4, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ4, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ4 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ4, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J4_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J4_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J4_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J4_L3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J4_L4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ4, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J4_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J4_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J4_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J4_R3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J4_R4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

end MockTheta.N77
