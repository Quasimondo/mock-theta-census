module

public import MockTheta.N77M9PatchG
public import MockTheta.N77M9Blocks
import Mathlib.Tactic

/-!
# v276 Lemma P377 (3): the integrand bounds on the four patches

Patches (blocks `(γ, α₁, α₂)` in degrees):
* A (`0 < a ≤ 0.11`, `H̃_a`, `κ = 0.035`): A-1 `(47, −83, 31)`, A-2 `(83, −60, 62)`;
* B (`0.10 ≤ a ≤ 0.16`, `κ = 0.019`): B/C-1..3 `(−36, −76, −50)`, `(−20, −84, −30)`,
  `(0, −84, −2)`, B-4 `(41, −84, 29)`;
* C (`0.15 ≤ a ≤ 0.88`, `κ = 0.034`): B/C-1..3, C-4 `(52, −84, 40)`;
* D (`0.85 ≤ a ≤ 1`, `κ = 0.120`): D-1 `(10, −82, 6)`, D-2 `(80, −68, 58)`;
* E = C5-5 (`a = ½`, `κ = 0.143`): `(75, −65, 64)`.

The linear margins `κ ≤ 2πc cos γ + σ log 2 |sin γ|` at the end `c` of the `a`-range of each
patch (`c = a`, `1 − a` for `H_a`; `1 + a`, `−a` for `H̃_a = H_{a+1}`) are checked in ball
arithmetic.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N49 MockTheta.N62

/-- The blocks of Patch A. -/
def n77_m9_blocksA : List (ℤ × ℤ × ℤ) :=
  [(47, -83, 31),
    (83, -60, 62)]

/-- The descent inequalities on the blocks of Patch A (0 < a ≤ 0.11). -/
theorem n77_m9_descA {a : ℝ} (ha1 : 0 < a) (ha2 : a ≤ 11 / 100) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_m9_blocksA) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ (a + 1) ≤
        -(35 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - (a + 1)) ≤
        -(35 / 1000 * ρ)) := by
    simp only [n77_m9_blocksA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_A1_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 1) (cd := 1) (σ := -1) (kn := 35) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 47) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_A1_R (le_trans (by norm_num)
          (n77_m9_lin (cn := -11) (cd := 100) (σ := 1) (kn := 35) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 47) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_A2_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 1) (cd := 1) (σ := -1) (kn := 35) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 83) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_A2_R (le_trans (by norm_num)
          (n77_m9_lin (cn := -11) (cd := 100) (σ := 1) (kn := 35) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 83) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩

/-- **v276 Lemma P377 (3), Patch A** (0 < a ≤ 0.11): `|H̃_a(s)| ≤ C_U·e^{−κ|s|}`
on every block. -/
theorem n77_m9_lemP377_threeA : ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a : ℝ, 0 < a → a ≤ 11 / 100 →
    ∀ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksA → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ r : ℝ,
        ‖n77_m9_Ht x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
          C * Real.exp (-(35 / 1000 * |r|)) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha1 ha2 g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksA, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_m9_descA ha1 ha2 hb
  rw [n77_m9_Ht_eq]
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

/-- The blocks of Patch B. -/
def n77_m9_blocksB : List (ℤ × ℤ × ℤ) :=
  [(-36, -76, -50),
    (-20, -84, -30),
    (0, -84, -2),
    (41, -84, 29)]

/-- The descent inequalities on the blocks of Patch B (0.10 ≤ a ≤ 0.16). -/
theorem n77_m9_descB {a : ℝ} (ha1 : 10 / 100 ≤ a) (ha2 : a ≤ 16 / 100) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_m9_blocksB) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤
        -(19 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤
        -(19 / 1000 * ρ)) := by
    simp only [n77_m9_blocksB, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC1_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 10) (cd := 100) (σ := 0) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-36)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC1_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 84) (cd := 100) (σ := -1) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-36)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC2_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 10) (cd := 100) (σ := 0) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-20)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC2_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 84) (cd := 100) (σ := -1) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-20)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC3_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 10) (cd := 100) (σ := -1) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 0) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC3_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 84) (cd := 100) (σ := -1) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 0) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_B4_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 10) (cd := 100) (σ := -1) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 41) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_B4_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 84) (cd := 100) (σ := 0) (kn := 19) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 41) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩

/-- **v276 Lemma P377 (3), Patch B** (0.10 ≤ a ≤ 0.16): `|H_a(s)| ≤ C_U·e^{−κ|s|}`
on every block. -/
theorem n77_m9_lemP377_threeB : ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a : ℝ, 10 / 100 ≤ a → a ≤ 16 / 100 →
    ∀ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksB → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ r : ℝ,
        ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
          C * Real.exp (-(19 / 1000 * |r|)) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha1 ha2 g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksB, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_m9_descB ha1 ha2 hb
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

/-- The blocks of Patch C. -/
def n77_m9_blocksC : List (ℤ × ℤ × ℤ) :=
  [(-36, -76, -50),
    (-20, -84, -30),
    (0, -84, -2),
    (52, -84, 40)]

/-- The descent inequalities on the blocks of Patch C (0.15 ≤ a ≤ 0.88). -/
theorem n77_m9_descC {a : ℝ} (ha1 : 15 / 100 ≤ a) (ha2 : a ≤ 88 / 100) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_m9_blocksC) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤
        -(34 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤
        -(34 / 1000 * ρ)) := by
    simp only [n77_m9_blocksC, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC1_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 15) (cd := 100) (σ := 0) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-36)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC1_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 12) (cd := 100) (σ := -1) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-36)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC2_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 15) (cd := 100) (σ := 0) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-20)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC2_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 12) (cd := 100) (σ := -1) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := (-20)) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_BC3_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 15) (cd := 100) (σ := -1) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 0) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_BC3_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 12) (cd := 100) (σ := -1) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 0) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_C4_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 15) (cd := 100) (σ := -1) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 52) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_C4_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 12) (cd := 100) (σ := 0) (kn := 34) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 52) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩

/-- **v276 Lemma P377 (3), Patch C** (0.15 ≤ a ≤ 0.88): `|H_a(s)| ≤ C_U·e^{−κ|s|}`
on every block. -/
theorem n77_m9_lemP377_threeC : ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a : ℝ, 15 / 100 ≤ a → a ≤ 88 / 100 →
    ∀ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksC → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ r : ℝ,
        ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
          C * Real.exp (-(34 / 1000 * |r|)) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha1 ha2 g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksC, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_m9_descC ha1 ha2 hb
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

/-- The blocks of Patch D. -/
def n77_m9_blocksD : List (ℤ × ℤ × ℤ) :=
  [(10, -82, 6),
    (80, -68, 58)]

/-- The descent inequalities on the blocks of Patch D (0.85 ≤ a ≤ 1). -/
theorem n77_m9_descD {a : ℝ} (ha1 : 85 / 100 ≤ a) (ha2 : a ≤ 1) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_m9_blocksD) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤
        -(120 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤
        -(120 / 1000 * ρ)) := by
    simp only [n77_m9_blocksD, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_D1_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 85) (cd := 100) (σ := -1) (kn := 120) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 10) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_D1_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 0) (cd := 1) (σ := 1) (kn := 120) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 10) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_D2_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 85) (cd := 100) (σ := -1) (kn := 120) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 80) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_D2_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 0) (cd := 1) (σ := 1) (kn := 120) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 80) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩

/-- **v276 Lemma P377 (3), Patch D** (0.85 ≤ a ≤ 1): `|H_a(s)| ≤ C_U·e^{−κ|s|}`
on every block. -/
theorem n77_m9_lemP377_threeD : ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a : ℝ, 85 / 100 ≤ a → a ≤ 1 →
    ∀ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksD → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ r : ℝ,
        ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
          C * Real.exp (-(120 / 1000 * |r|)) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha1 ha2 g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksD, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_m9_descD ha1 ha2 hb
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

/-- The blocks of Patch E. -/
def n77_m9_blocksE : List (ℤ × ℤ × ℤ) :=
  [(75, -65, 64)]

/-- The descent inequalities on the blocks of Patch E (a = 1/2). -/
theorem n77_m9_descE {a : ℝ} (ha1 : 1 / 2 ≤ a) (ha2 : a ≤ 1 / 2) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_m9_blocksE) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤
        -(143 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤
        -(143 / 1000 * ρ)) := by
    simp only [n77_m9_blocksE, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    · exact ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_EL
        exact n77_m9_blk_C55_L (le_trans (by norm_num)
          (n77_m9_lin (cn := 1) (cd := 2) (σ := -1) (kn := 143) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 75) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ,
      fun β δ hadm hγ h1 h2 ρ hρ ↦ by
        unfold n77_m9_ER
        exact n77_m9_blk_C55_R (le_trans (by norm_num)
          (n77_m9_lin (cn := 1) (cd := 2) (σ := 0) (kn := 143) (kd := 1000)
            (by decide +kernel)
            (by push_cast; linarith) (n77_m9_trig_g (g := 75) (by decide) (by decide)).1.le))
          hadm hγ h1 h2 hρ⟩

/-- **v276 Lemma P377 (3), Patch E** (a = 1/2): `|H_a(s)| ≤ C_U·e^{−κ|s|}`
on every block. -/
theorem n77_m9_lemP377_threeE : ∃ C x0 : ℝ, 0 < C ∧ 0 < x0 ∧ ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 / 2 →
    ∀ g lo hi : ℤ, (g, lo, hi) ∈ n77_m9_blocksE → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 →
      n77_m9_deg lo ≤ arg x - n77_m9_deg g → arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ r : ℝ,
        ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_m9_deg g - arg x / 2))‖ ≤
          C * Real.exp (-(143 / 1000 * |r|)) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha1 ha2 g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksE, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_m9_descE ha1 ha2 hb
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

end MockTheta.N77
