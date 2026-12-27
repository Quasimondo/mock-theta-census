module

public import MockTheta.N77Q20Pdef
import Mathlib.Tactic

/-!
# v280 Lemma P387 on the patches `JI2`, `JI3`, `JI4`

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

/-- Half-blocks `n77_q20_LJI2` (Q9's certified blocks, in order). -/
def n77_q20_LJI2 : List n77_q20_HB :=
  [.ray (3 / 2) (-23) 2, .ray 84 (-1) 90, .ray 84 85 166]
/-- Half-blocks `n77_q20_RJI2` (Q9's certified blocks, in order). -/
def n77_q20_RJI2 : List n77_q20_HB :=
  [.bentR 86 2 (-22) (-23) 0, .ray 85 (-1 / 2) 166]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `JI-2`.** -/
theorem n77_q20_pJI2 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJI2 n77_q20_RJI2 (n77_q13_P (-46) 332)
      n77_q13_S2 (fun a ↦ a + 1)
      n77_m9_tgtJI (-46) 332 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hB0 := (n77_q12_KB_pos (rc := 2) (uc := 41799 / 32768) hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A +
      n77_q12_KB 2 (41799 / 32768) n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q13_T307FJI2,
    by norm_num [n77_q20_chain, n77_q20_LJI2, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJI2, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ (by decide) (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJI2, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI2_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI2_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI2_L2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJI2, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JI2_R0_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JI2_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJI3` (Q9's certified blocks, in order). -/
def n77_q20_LJI3 : List n77_q20_HB :=
  [.ray (3 / 2) (-18) 2, .ray (169 / 2) (-1) 167]
/-- Half-blocks `n77_q20_RJI3` (Q9's certified blocks, in order). -/
def n77_q20_RJI3 : List n77_q20_HB :=
  [.bentR 86 2 (-20) (-18) 0, .ray (173 / 2) (-1 / 2) 167]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `JI-3`.** -/
theorem n77_q20_pJI3 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJI3 n77_q20_RJI3 (n77_q13_P (-36) 334)
      n77_q13_S3 (fun a ↦ a + 1)
      n77_m9_tgtJI (-36) 334 (1 / 40) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hB0 := (n77_q12_KB_pos (rc := 2) (uc := 82267 / 65536) hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A +
      n77_q12_KB 2 (82267 / 65536) n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q13_T307FJI3,
    by norm_num [n77_q20_chain, n77_q20_LJI3, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJI3, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ (by decide) (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJI3, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI3_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI3_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJI3, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JI3_R0_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JI3_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR

/-- Half-blocks `n77_q20_LJI4` (Q9's certified blocks, in order). -/
def n77_q20_LJI4 : List n77_q20_HB :=
  [.ray (3 / 2) (-13) 2, .ray 85 (-1) (337 / 2)]
/-- Half-blocks `n77_q20_RJI4` (Q9's certified blocks, in order). -/
def n77_q20_RJI4 : List n77_q20_HB :=
  [.bentR 87 2 (-20) (-13) 0, .ray (173 / 2) (-1 / 2) 5, .ray 87 2 (337 / 2)]
set_option maxHeartbeats 1600000 in
-- many numerical side conditions in one declaration
/-- **v280 Lemma P387 on the patch `JI-4`.** -/
theorem n77_q20_pJI4 : ∃ C t0 : ℝ, 0 < C ∧ 0 < t0 ∧
    n77_q20_Patch n77_q20_LJI4 n77_q20_RJI4 (n77_q13_P (-26) 337)
      n77_q13_S4 (fun a ↦ a + 1)
      n77_m9_tgtJI (-26) 337 (1 / 50) C t0 := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  have hAc : 0 < Real.cos n77_q10_A :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1, Real.pi_pos], n77_q10_A_lt⟩
  have hK := n77_m9_cK_pos hAc
  have hCK : 0 < C0 * n77_m9_cK n77_q10_A := by positivity
  have hB0 := (n77_q12_KB_pos (rc := 2) (uc := 77509 / 65536) hAc).le
  refine ⟨C0 * n77_m9_cK n77_q10_A +
      n77_q12_KB 2 (77509 / 65536) n77_q10_A,
    2 * π * min x0 (1 / 800), by positivity, by positivity, n77_q13_T307FJI4,
    by norm_num [n77_q20_chain, n77_q20_LJI4, n77_q20_lo, n77_q20_hi],
    by norm_num [n77_q20_chain, n77_q20_RJI4, n77_q20_lo, n77_q20_hi], ?_⟩
  refine n77_q20_PB_of hC0 hΦ (by decide) (by decide)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_ ?_
  · intro a ha x hx ht L hL hxL
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_LJI4, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI4_L0_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
    · exact n77_q20_rayL hC0 hΦ n77_q9_JI4_L1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxL
  · intro a ha x hx ht R hR hxR
    obtain ⟨hxs, hx8⟩ := n77_q20_small ht
    simp only [n77_q20_RJI4, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact n77_q20_bentR hC0 hΦ (by norm_num) n77_q9_JI4_R0_blk (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := a) (by linarith [ha.1, ha.2])
        (by linarith) hx hxs (by linarith) hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JI4_R1_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR
    · exact n77_q20_rayR hC0 hΦ n77_q9_JI4_R2_blk (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := a + 1)
        (by linarith [ha.1, ha.2]) (by linarith) hx hxs hxR

end MockTheta.N77
