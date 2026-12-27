module

public import MockTheta.N77Q20Pdef
import Mathlib.Tactic

/-!
# v280 Lemma P387 on the patches `Jh`, `JIh`, `J1`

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

/-- Half-blocks `n77_q20_LJh` (Q9's certified blocks, in order). -/
def n77_q20_LJh : List n77_q20_HB :=
  [.ray (-153 / 2) (-164) (-155), .ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107),
    .ray (-41 / 2) (-108) (-43), .ray (87 / 2) (-44) 85, .ray (153 / 2) 82 151,
    .bentL 87 2 (147 / 2) (299 / 2) 161]
/-- Half-blocks `n77_q20_RJh` (Q9's certified blocks, in order). -/
def n77_q20_RJh : List n77_q20_HB :=
  [.ray (-153 / 2) (-164) (-155), .ray (-137 / 2) (-156) (-139), .ray (-105 / 2) (-140) (-107),
    .ray (-41 / 2) (-108) (-43), .ray (87 / 2) (-44) 85, .ray (153 / 2) 82 151,
    .ray (163 / 2) (299 / 2) 161]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-half`.** -/
theorem n77_q20_pJh : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJh n77_q20_RJh n77_q14_PJ
      n77_q13_Sh (fun a ↦ a)
      n77_m9_tgtJ (-328) 322 (3 / 100) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hBL := (n77_q14_KB_pos hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A + n77_q14_KB n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q14_T307FJh,
    by norm_num [n77_q20_chain, n77_q20_LJh, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJh, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q14_okPJ (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJh, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_Jh_L5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_bentLJh hC0 hΦ (by linarith [ha.1, ha.2]) (by linarith) hx hxs hx8 hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJh, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_Jh_R6_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJIh` (Q9's certified blocks, in order). -/
def n77_q20_LJIh : List n77_q20_HB :=
  [.ray (3 / 2) (-16) 2, .ray 85 (-1) 168, .ray (171 / 2) 166 (339 / 2)]
/-- Half-blocks `n77_q20_RJIh` (Q9's certified blocks, in order). -/
def n77_q20_RJIh : List n77_q20_HB :=
  [.bentR (173 / 2) 2 (-20) (-16) 0, .ray (173 / 2) (-1 / 2) 5, .ray 87 2 90,
    .ray 87 (179 / 2) (339 / 2)]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `JI-half`.** -/
theorem n77_q20_pJIh : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJIh n77_q20_RJIh (n77_q13_P (-32) 339)
      n77_q13_Sh (fun a ↦ a + 1)
      n77_m9_tgtJI (-32) 339 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hB0 := (n77_q12_KB_pos (rc := 2) (uc := 80491 / 65536) hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A +
      n77_q12_KB 2 (80491 / 65536) n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q13_T307FJIh,
    by norm_num [n77_q20_chain, n77_q20_LJIh, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJIh, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ (by decide) (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJIh, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_JIh_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JIh_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JIh_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJIh, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JIh_R0_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JIh_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JIh_R2a_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JIh_R2b_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJ1` (Q9's certified blocks, in order). -/
def n77_q20_LJ1 : List n77_q20_HB :=
  [.ray (-163 / 2) (-169) (-165), .ray (-157 / 2) (-166) (-159), .ray (-145 / 2) (-160) (-147),
    .ray (-121 / 2) (-148) (-123), .ray (-73 / 2) (-124) (-75), .ray (23 / 2) (-76) 21,
    .ray 22 18 42]
/-- Half-blocks `n77_q20_RJ1` (Q9's certified blocks, in order). -/
def n77_q20_RJ1 : List n77_q20_HB :=
  [.ray (-163 / 2) (-169) (-165), .ray (-157 / 2) (-166) (-159), .ray (-145 / 2) (-160) (-147),
    .ray (-121 / 2) (-148) (-123), .ray (-73 / 2) (-124) (-75), .ray (23 / 2) (-76) 21,
    .ray 22 18 42]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-1`.** -/
theorem n77_q20_pJ1 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ1 n77_q20_RJ1 n77_q10_bJ1
      {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a)
      n77_m9_tgtJ (-338) 84 (1 / 50) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ1,
    by norm_num [n77_q20_chain, n77_q20_LJ1, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ1, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ1 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J1_L6_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ1, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R3_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R4_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R5_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J1_R6_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

end MockTheta.N77
