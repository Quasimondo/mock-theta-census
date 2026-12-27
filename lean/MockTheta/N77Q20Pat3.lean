module

public import MockTheta.N77Q20Pdef
import Mathlib.Tactic

/-!
# v280 Lemma P387 on the patches `J5`, `J6`, `JI1`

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

/-- Half-blocks `n77_q20_LJ5` (Q9's certified blocks, in order). -/
def n77_q20_LJ5 : List n77_q20_HB :=
  [.ray (-81 / 2) (-128) (-83), .ray (7 / 2) (-84) 5, .ray 78 2 154]
/-- Half-blocks `n77_q20_RJ5` (Q9's certified blocks, in order). -/
def n77_q20_RJ5 : List n77_q20_HB :=
  [.ray (-81 / 2) (-128) (-83), .ray (7 / 2) (-84) 5, .ray 78 2 154]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-5`.** -/
theorem n77_q20_pJ5 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ5 n77_q20_RJ5 n77_q10_bJ5
      {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a)
      n77_m9_tgtJ (-256) 308 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ5,
    by norm_num [n77_q20_chain, n77_q20_LJ5, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ5, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ5 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ5, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J5_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J5_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J5_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ5, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J5_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J5_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J5_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJ6` (Q9's certified blocks, in order). -/
def n77_q20_LJ6 : List n77_q20_HB :=
  [.ray (7 / 2) (-84) 5, .ray 82 2 162]
/-- Half-blocks `n77_q20_RJ6` (Q9's certified blocks, in order). -/
def n77_q20_RJ6 : List n77_q20_HB :=
  [.ray (7 / 2) (-84) 5, .ray 82 2 162]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `J-6`.** -/
theorem n77_q20_pJ6 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJ6 n77_q20_RJ6 n77_q10_bJ6
      {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a)
      n77_m9_tgtJ (-168) 324 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  refine ⟨C0 * n77_m9_cK n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q10_T307FJ6,
    by norm_num [n77_q20_chain, n77_q20_LJ6, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJ6, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ n77_q10_okJ6 (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJ6, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_J6_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_J6_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJ6, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact n77_q20_rayR hC0 hΦ n77_q9_J6_R0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_J6_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJI1` (Q9's certified blocks, in order). -/
def n77_q20_LJI1 : List n77_q20_HB :=
  [.ray (3 / 2) (-30) 2, .ray 83 (-1) 164]
/-- Half-blocks `n77_q20_RJI1` (Q9's certified blocks, in order). -/
def n77_q20_RJI1 : List n77_q20_HB :=
  [.bentR (171 / 2) (117965 / 65536) (-28) (-30) (-14), .bentR (169 / 2) 2 (-20) (-16) 0,
    .ray (167 / 2) (-1 / 2) 164]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `JI-1`.** -/
theorem n77_q20_pJI1 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJI1 n77_q20_RJI1 (n77_q13_P (-60) 328)
      n77_q13_S1 (fun a ↦ a + 1)
      n77_m9_tgtJI (-60) 328 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hB0 := (n77_q12_KB_pos (rc := 117965 / 65536) (uc := 47507 / 32768) hAc).le
  have hB1 := (n77_q12_KB_pos (rc := 2) (uc := 39053 / 32768) hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A +
      n77_q12_KB (117965 / 65536) (47507 / 32768) n77_q10_A +
      n77_q12_KB 2 (39053 / 32768) n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q13_T307FJI1,
    by norm_num [n77_q20_chain, n77_q20_LJI1, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJI1, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ (by decide) (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJI1, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI1_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI1_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJI1, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JI1_R0_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JI1_R1_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JI1_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR

end MockTheta.N77
