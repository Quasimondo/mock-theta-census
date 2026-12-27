module

public import MockTheta.N77Q10Sec
public import MockTheta.N77Q9Pa
import Mathlib.Tactic

/-!
# v280 Theorem 316 (2) on the patches `J-1`–`J-6`

The straight symmetric blocks of the patches `J-1`–`J-6` of v280 Lemma P387 (descent inequalities
from Q9's certificates `n77_q9_J*_L*_blk`, `n77_q9_J*_R*_blk`), the patch function
`F(a; ·) = n77_q10_Fp` and Theorem 308 (1), (2) on the direction interval `[ε₋, ε₊ − 180°]` of each
patch (`MockTheta.N77Q10Sec`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- The blocks of patch `J-1` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ1 : List (ℤ × ℤ × ℤ) :=
  [(-163, -175, -167), (-157, -175, -161), (-145, -175, -149), (-121, -175, -125), (-73, -175, -77),
    (23, -175, 19), (44, -8, 40)]

lemma n77_q10_okJ1 : ∀ b ∈ n77_q10_bJ1, n77_q10_blkOK b := by decide

lemma n77_q10_descJ1 : n77_q10_Desc n77_q10_bJ1
    {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a) (1 / 50) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ1, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L0_blk
      n77_q9_J1_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L1_blk
      n77_q9_J1_R1_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L2_blk
      n77_q9_J1_R2_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L3_blk
      n77_q9_J1_R3_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L4_blk
      n77_q9_J1_R4_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L5_blk
      n77_q9_J1_R5_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J1_L6_blk
      n77_q9_J1_R6_blk ha1 (by linarith)

lemma n77_q10_T307FJ1 : n77_q10_T307F n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a)
    n77_m9_tgtJ (-338) 84 :=
  n77_q10_T307F_of n77_q10_okJ1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ1 (by norm_num) n77_q10_descJ1 fun _ _ ↦ rfl)
    (g0 := 23) (lo0 := -175) (hi0 := 19) (by simp [n77_q10_bJ1]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-1`** (`a ∈ [1 / 20, 3 / 25]`, directions `[-169°, -138°]`). -/
theorem n77_q10_T308FJ1 : n77_q10_T308F n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-169)) (n77_m9_deg (-138)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ1
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- The blocks of patch `J-2` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ2 : List (ℤ × ℤ × ℤ) :=
  [(-159, -175, -163), (-149, -175, -153), (-129, -175, -133), (-89, -175, -93), (-9, -175, -13),
    (80, -108, 76)]

lemma n77_q10_okJ2 : ∀ b ∈ n77_q10_bJ2, n77_q10_blkOK b := by decide

lemma n77_q10_descJ2 : n77_q10_Desc n77_q10_bJ2
    {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a) (1 / 40) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L0_blk
      n77_q9_J2_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L1_blk
      n77_q9_J2_R1_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L2_blk
      n77_q9_J2_R2_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L3_blk
      n77_q9_J2_R3_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L4_blk
      n77_q9_J2_R4_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J2_L5_blk
      n77_q9_J2_R5_blk ha1 (by linarith)

lemma n77_q10_T307FJ2 : n77_q10_T307F n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a)
    n77_m9_tgtJ (-334) 156 :=
  n77_q10_T307F_of n77_q10_okJ2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ2 (by norm_num) n77_q10_descJ2 fun _ _ ↦ rfl)
    (g0 := 80) (lo0 := -108) (hi0 := 76) (by simp [n77_q10_bJ2]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-2`** (`a ∈ [1 / 10, 11 / 50]`, directions `[-167°, -102°]`). -/
theorem n77_q10_T308FJ2 : n77_q10_T308F n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-167)) (n77_m9_deg (-102)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ2
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- The blocks of patch `J-3` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ3 : List (ℤ × ℤ × ℤ) :=
  [(-153, -175, -157), (-137, -175, -141), (-105, -175, -109), (-41, -175, -45), (87, -175, 83),
    (116, 48, 112)]

lemma n77_q10_okJ3 : ∀ b ∈ n77_q10_bJ3, n77_q10_blkOK b := by decide

lemma n77_q10_descJ3 : n77_q10_Desc n77_q10_bJ3
    {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a) (1 / 40) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ3, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L0_blk
      n77_q9_J3_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L1_blk
      n77_q9_J3_R1_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L2_blk
      n77_q9_J3_R2_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L3_blk
      n77_q9_J3_R3_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L4_blk
      n77_q9_J3_R4_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J3_L5_blk
      n77_q9_J3_R5_blk ha1 (by linarith)

lemma n77_q10_T307FJ3 : n77_q10_T307F n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a)
    n77_m9_tgtJ (-328) 228 :=
  n77_q10_T307F_of n77_q10_okJ3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ3 (by norm_num) n77_q10_descJ3 fun _ _ ↦ rfl)
    (g0 := 87) (lo0 := -175) (hi0 := 83) (by simp [n77_q10_bJ3]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-3`** (`a ∈ [1 / 5, 2 / 5]`, directions `[-164°, -66°]`). -/
theorem n77_q10_T308FJ3 : n77_q10_T308F n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-164)) (n77_m9_deg (-66)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ3
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- The blocks of patch `J-4` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ4 : List (ℤ × ℤ × ℤ) :=
  [(-137, -175, -141), (-105, -175, -109), (-41, -175, -45), (87, -175, 83), (140, 24, 136)]

lemma n77_q10_okJ4 : ∀ b ∈ n77_q10_bJ4, n77_q10_blkOK b := by decide

lemma n77_q10_descJ4 : n77_q10_Desc n77_q10_bJ4
    {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a) (1 / 40) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ4, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl,
    rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J4_L0_blk
      n77_q9_J4_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J4_L1_blk
      n77_q9_J4_R1_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J4_L2_blk
      n77_q9_J4_R2_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J4_L3_blk
      n77_q9_J4_R3_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J4_L4_blk
      n77_q9_J4_R4_blk ha1 (by linarith)

lemma n77_q10_T307FJ4 : n77_q10_T307F n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a)
    n77_m9_tgtJ (-312) 276 :=
  n77_q10_T307F_of n77_q10_okJ4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ4 (by norm_num) n77_q10_descJ4 fun _ _ ↦ rfl)
    (g0 := 87) (lo0 := -175) (hi0 := 83) (by simp [n77_q10_bJ4]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-4`** (`a ∈ [7 / 20, 17 / 25]`, directions `[-156°, -42°]`). -/
theorem n77_q10_T308FJ4 : n77_q10_T308F n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-156)) (n77_m9_deg (-42)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ4
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- The blocks of patch `J-5` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ5 : List (ℤ × ℤ × ℤ) :=
  [(-81, -175, -85), (7, -175, 3), (156, -152, 152)]

lemma n77_q10_okJ5 : ∀ b ∈ n77_q10_bJ5, n77_q10_blkOK b := by decide

lemma n77_q10_descJ5 : n77_q10_Desc n77_q10_bJ5
    {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a) (1 / 40) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ5, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J5_L0_blk
      n77_q9_J5_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J5_L1_blk
      n77_q9_J5_R1_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J5_L2_blk
      n77_q9_J5_R2_blk ha1 (by linarith)

lemma n77_q10_T307FJ5 : n77_q10_T307F n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a)
    n77_m9_tgtJ (-256) 308 :=
  n77_q10_T307F_of n77_q10_okJ5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ5 (by norm_num) n77_q10_descJ5 fun _ _ ↦ rfl)
    (g0 := 7) (lo0 := -175) (hi0 := 3) (by simp [n77_q10_bJ5]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-5`** (`a ∈ [16 / 25, 22 / 25]`, directions `[-128°, -26°]`). -/
theorem n77_q10_T308FJ5 : n77_q10_T308F n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-128)) (n77_m9_deg (-26)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ5
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

/-- The blocks of patch `J-6` (half degrees `(2γ, 2α₁, 2α₂)`). -/
def n77_q10_bJ6 : List (ℤ × ℤ × ℤ) :=
  [(7, -175, 3), (164, -160, 160)]

lemma n77_q10_okJ6 : ∀ b ∈ n77_q10_bJ6, n77_q10_blkOK b := by decide

lemma n77_q10_descJ6 : n77_q10_Desc n77_q10_bJ6
    {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a) (1 / 40) := by
  rintro a ⟨ha1, ha2⟩ g lo hi hb
  simp only [n77_q10_bJ6, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J6_L0_blk
      n77_q9_J6_R0_blk ha1 (by linarith)
  · exact n77_q10_desc_of (by norm_num) (by norm_num) (by norm_num) n77_q9_J6_L1_blk
      n77_q9_J6_R1_blk ha1 (by linarith)

lemma n77_q10_T307FJ6 : n77_q10_T307F n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a)
    n77_m9_tgtJ (-168) 324 :=
  n77_q10_T307F_of n77_q10_okJ6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (n77_q10_T307_of n77_q10_okJ6 (by norm_num) n77_q10_descJ6 fun _ _ ↦ rfl)
    (g0 := 7) (lo0 := -175) (hi0 := 3) (by simp [n77_q10_bJ6]) (by norm_num) (by norm_num)
    fun _ _ _ _ _ ↦ rfl

/-- **Theorem 316 (2) on patch `J-6`** (`a ∈ [17 / 20, 1]`, directions `[-84°, -18°]`). -/
theorem n77_q10_T308FJ6 : n77_q10_T308F n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a)
    n77_m9_tgtJ (n77_m9_deg (-84)) (n77_m9_deg (-18)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q10_T307FJ6
    (n77_m9_deg_le (by norm_num)) (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_deg, ← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

end MockTheta.N77
