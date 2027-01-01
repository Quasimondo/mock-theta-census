module

public import MockTheta.N77Q13Bent
public import MockTheta.N77Q9Pt
import Mathlib.Tactic

/-!
# v280 Theorem 316 (2) on the patches `JI-1`–`JI-4`

The patch function of `JI-k` is `F(a; ·) = n77_q10_Fp (n77_q13_P e₁ e₂) (a + 1)`, the integral of
`H̃_a = H_{a+1}` over a straight symmetric block of the two-block list `n77_q13_P e₁ e₂` covering
the `ε`-sector `[e₁, e₂]` (half degrees); it is the continuation of `iPe^{−πia}(J(a/b) − I(a/b))`
from the real axis.  The Gevrey bound on the closed sector comes from the remainder bound
`n77_q13_SecRem`, assembled from Q9's certified blocks: the one-bend right contours
`n77_q9_JI*_R0_blk` (and `n77_q9_JI1_R1_blk`) on `ε ≤ 0` (`n77_q13_sec_bent`) and the straight
left/right half-blocks on the rest (`n77_q13_sec_V`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33

/-- The two straight symmetric blocks (half degrees `(2γ, 2α₁, 2α₂)`) covering `[e₁, e₂]`:
`γ = 50°` on `[e₁, 99°]` and `γ = 87°` on `[92°, e₂]`. -/
def n77_q13_P (e1 e2 : ℤ) : List (ℤ × ℤ × ℤ) := [(100, e1 - 100, 98), (174, 10, e2 - 174)]

lemma n77_q13_hd_two {e : ℤ} {r : ℝ} (h : (e : ℝ) = 2 * r) : n77_q10_hd e = r * π / 180 := by
  unfold n77_q10_hd; rw [h]; ring

/-- **Theorem 307 (3) for `F` on a `J − I` patch** from the remainder bound on `[e₁, e₂]`. -/
theorem n77_q13_T307F_of {S : Set ℝ} {κ : ℝ} (hκ : 0 < κ) {e1 e2 : ℤ} (h1 : -76 ≤ e1)
    (h1' : e1 < 0) (h2 : 198 ≤ e2) (h2' : e2 ≤ 340)
    (hR : n77_q13_SecRem S (fun a ↦ a + 1) κ (n77_q10_hd e1) (n77_q10_hd e2)) :
    n77_q10_T307F (n77_q13_P e1 e2) S (fun a ↦ a + 1) n77_m9_tgtJI e1 e2 := by
  have hok : ∀ b ∈ n77_q13_P e1 e2, n77_q10_blkOK b := by
    intro b hb
    simp only [n77_q13_P, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  have hP : ∀ b ∈ n77_q13_P e1 e2, n77_q10_hd e1 ≤ n77_q10_hd (b.1 + b.2.1) ∧
      n77_q10_hd (b.1 + b.2.2) ≤ n77_q10_hd e2 := by
    intro b hb
    simp only [n77_q13_P, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact ⟨n77_q10_hd_le (by simp only; omega),
      n77_q10_hd_le (by simp only; omega)⟩
  have hT := n77_q13_T307_of hok hκ hR hP fun a _ ↦ n77_q13_exp_succ a
  refine n77_q10_T307F_of hok (by omega) h1' (by omega) (by omega) ?_ hT (g0 := 100)
    (lo0 := e1 - 100) (hi0 := 98) (by simp [n77_q13_P]) (by omega) (by omega)
    fun a _ x hx _ ↦ n77_m9_tgt_Ht a hx
  simp only [n77_q13_P, n77_q10_chain, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma n77_q13_deg_le {u v : ℝ} (h : u ≤ v) : u * π / 180 ≤ v * π / 180 := n77_q13_mono h

/-! ### Patch `JI-1`: `a ∈ [0, 0.15]`, `ε ∈ [−30°, 164°]` -/

/-- The parameter set of `JI-1` (the text's `(0, 0.15]`, closed at `0`). -/
abbrev n77_q13_S1 : Set ℝ := {a : ℝ | 0 ≤ a ∧ a ≤ 3 / 20}

lemma n77_q13_rem1 : n77_q13_SecRem n77_q13_S1 (fun a ↦ a + 1) (1 / 40)
    ((-30) * π / 180) (164 * π / 180) := by
  have b1 := n77_q13_sec_bent (S := n77_q13_S1) (by norm_num) n77_q9_JI1_L0_blk n77_q9_JI1_R0_blk
    (e0 := -30) (e1 := -14) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have b2 := n77_q13_sec_bent (S := n77_q13_S1) (by norm_num) n77_q9_JI1_L0_blk n77_q9_JI1_R1_blk
    (e0 := -16) (e1 := 0) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have v := n77_q13_sec_V (S := n77_q13_S1) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI1_L1_blk
    n77_q9_JI1_R2_blk (e0 := -1 / 2) (e1 := 164)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact n77_q13_SecRem_union (n77_q13_SecRem_union b1 b2 (n77_q13_deg_le (by norm_num))) v
    (n77_q13_deg_le (by norm_num))

lemma n77_q13_T307FJI1 :
    n77_q10_T307F (n77_q13_P (-60) 328) n77_q13_S1 (fun a ↦ a + 1) n77_m9_tgtJI (-60) 328 := by
  refine n77_q13_T307F_of (κ := 1 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [n77_q13_hd_two (r := -30) (by norm_num), n77_q13_hd_two (r := 164) (by norm_num)]
  exact n77_q13_rem1

/-- **Theorem 316 (2) on patch `JI-1`** (`a ∈ [0, 3/20]`, directions `[−30°, −16°]`). -/
theorem n77_q13_T308FJI1 : n77_q10_T308F (n77_q13_P (-60) 328) n77_q13_S1 (fun a ↦ a + 1)
    n77_m9_tgtJI (n77_m9_deg (-30)) (n77_m9_deg (-16)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q13_T307FJI1
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-! ### Patch `JI-2`: `a ∈ [0.12, 0.30]`, `ε ∈ [−23°, 166°]` -/

abbrev n77_q13_S2 : Set ℝ := {a : ℝ | 3 / 25 ≤ a ∧ a ≤ 3 / 10}

lemma n77_q13_rem2 : n77_q13_SecRem n77_q13_S2 (fun a ↦ a + 1) (1 / 40)
    ((-23) * π / 180) (166 * π / 180) := by
  have b1 := n77_q13_sec_bent (S := n77_q13_S2) (by norm_num) n77_q9_JI2_L0_blk n77_q9_JI2_R0_blk
    (e0 := -23) (e1 := 0) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have v1 := n77_q13_sec_V (S := n77_q13_S2) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI2_L1_blk
    n77_q9_JI2_R1_blk (e0 := -1 / 2) (e1 := 90)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q13_sec_V (S := n77_q13_S2) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI2_L2_blk
    n77_q9_JI2_R1_blk (e0 := 85) (e1 := 166)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact n77_q13_SecRem_union (n77_q13_SecRem_union b1 v1 (n77_q13_deg_le (by norm_num))) v2
    (n77_q13_deg_le (by norm_num))

lemma n77_q13_T307FJI2 :
    n77_q10_T307F (n77_q13_P (-46) 332) n77_q13_S2 (fun a ↦ a + 1) n77_m9_tgtJI (-46) 332 := by
  refine n77_q13_T307F_of (κ := 1 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [n77_q13_hd_two (r := -23) (by norm_num), n77_q13_hd_two (r := 166) (by norm_num)]
  exact n77_q13_rem2

/-- **Theorem 316 (2) on patch `JI-2`** (`a ∈ [3/25, 3/10]`, directions `[−23°, −14°]`). -/
theorem n77_q13_T308FJI2 : n77_q10_T308F (n77_q13_P (-46) 332) n77_q13_S2 (fun a ↦ a + 1)
    n77_m9_tgtJI (n77_m9_deg (-23)) (n77_m9_deg (-14)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q13_T307FJI2
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-! ### Patch `JI-3`: `a ∈ [0.28, 0.44]`, `ε ∈ [−18°, 167°]` -/

abbrev n77_q13_S3 : Set ℝ := {a : ℝ | 7 / 25 ≤ a ∧ a ≤ 11 / 25}

lemma n77_q13_rem3 : n77_q13_SecRem n77_q13_S3 (fun a ↦ a + 1) (1 / 40)
    ((-18) * π / 180) (167 * π / 180) := by
  have b1 := n77_q13_sec_bent (S := n77_q13_S3) (by norm_num) n77_q9_JI3_L0_blk n77_q9_JI3_R0_blk
    (e0 := -18) (e1 := 0) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have v1 := n77_q13_sec_V (S := n77_q13_S3) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI3_L1_blk
    n77_q9_JI3_R1_blk (e0 := -1 / 2) (e1 := 167)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact n77_q13_SecRem_union b1 v1 (n77_q13_deg_le (by norm_num))

lemma n77_q13_T307FJI3 :
    n77_q10_T307F (n77_q13_P (-36) 334) n77_q13_S3 (fun a ↦ a + 1) n77_m9_tgtJI (-36) 334 := by
  refine n77_q13_T307F_of (κ := 1 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [n77_q13_hd_two (r := -18) (by norm_num), n77_q13_hd_two (r := 167) (by norm_num)]
  exact n77_q13_rem3

/-- **Theorem 316 (2) on patch `JI-3`** (`a ∈ [7/25, 11/25]`, directions `[−18°, −13°]`). -/
theorem n77_q13_T308FJI3 : n77_q10_T308F (n77_q13_P (-36) 334) n77_q13_S3 (fun a ↦ a + 1)
    n77_m9_tgtJI (n77_m9_deg (-18)) (n77_m9_deg (-13)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q13_T307FJI3
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-! ### Patch `JI-4`: `a ∈ [0.42, 0.55]`, `ε ∈ [−13°, 168.5°]` -/

abbrev n77_q13_S4 : Set ℝ := {a : ℝ | 21 / 50 ≤ a ∧ a ≤ 11 / 20}

lemma n77_q13_rem4 : n77_q13_SecRem n77_q13_S4 (fun a ↦ a + 1) (1 / 50)
    ((-13) * π / 180) ((337 / 2) * π / 180) := by
  have b1 := n77_q13_sec_bent (S := n77_q13_S4) (by norm_num) n77_q9_JI4_L0_blk n77_q9_JI4_R0_blk
    (e0 := -13) (e1 := 0) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have v1 := n77_q13_sec_V (S := n77_q13_S4) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI4_L1_blk
    n77_q9_JI4_R1_blk (e0 := -1 / 2) (e1 := 5)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q13_sec_V (S := n77_q13_S4) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JI4_L1_blk
    n77_q9_JI4_R2_blk (e0 := 2) (e1 := 337 / 2)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact n77_q13_SecRem_union (n77_q13_SecRem_union b1 v1 (n77_q13_deg_le (by norm_num))) v2
    (n77_q13_deg_le (by norm_num))

lemma n77_q13_T307FJI4 :
    n77_q10_T307F (n77_q13_P (-26) 337) n77_q13_S4 (fun a ↦ a + 1) n77_m9_tgtJI (-26) 337 := by
  refine n77_q13_T307F_of (κ := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [n77_q13_hd_two (r := -13) (by norm_num), n77_q13_hd_two (r := 337 / 2) (by norm_num)]
  exact n77_q13_rem4

/-- **Theorem 316 (2) on patch `JI-4`** (`a ∈ [21/50, 11/20]`, directions `[−13°, −11.5°]`). -/
theorem n77_q13_T308FJI4 : n77_q10_T308F (n77_q13_P (-26) 337) n77_q13_S4 (fun a ↦ a + 1)
    n77_m9_tgtJI (n77_m9_deg (-13)) (n77_q10_hd (-23)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q13_T307FJI4
    (by rw [← n77_q10_hd_deg]; exact n77_q10_hd_le (by norm_num))
    (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

end MockTheta.N77
