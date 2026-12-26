module

public import MockTheta.N77M9P377c
public import MockTheta.N77M9T307W
public import MockTheta.N77M9T307
import Mathlib.Tactic

/-!
# v276 Theorem 307 (3) without hypotheses, and Theorem 307

On every block of the patches of Lemma P377 (3) (`MockTheta.N77M9P377c`) the integrand bound
holds, so `MockTheta.N77M9T307W.n77_m9_thm307_threeW` applies with the constants of the patch.
-/

@[expose] public section

open Complex Set
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N49 MockTheta.N62

/-- `cos 84° ≥ 1/10`. -/
lemma n77_m9_cos84 : 1 / 10 ≤ Real.cos (n77_m9_deg 84) := by
  have e : Real.cos (n77_m9_deg 84) = Real.sin (π / 30) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; unfold n77_m9_deg; push_cast; ring
  rw [e]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have h := Real.sin_gt_sub_cube (x := π / 30) (by positivity)
  have hx : π / 30 ≤ 11 / 100 := by linarith
  have := pow_le_pow_left₀ (by positivity) hx 3
  norm_num at this
  linarith

/-- The contour of a good block: `x` in the cut plane, `δ` admissible, `cos α ≥ 1/10`. -/
lemma n77_m9_blk_contour {g lo hi : ℤ} (hb : n77_m9_blkOK (g, lo, hi)) {x : ℂ} (hx0 : x ≠ 0)
    (h1 : n77_m9_deg lo ≤ arg x - n77_m9_deg g) (h2 : arg x - n77_m9_deg g ≤ n77_m9_deg hi) :
    x ∈ slitPlane ∧ 0 < n77_m9_deg g - arg x / 2 ∧
      n77_m9_deg g - arg x / 2 < π / 2 - |arg x / 2| ∧
      1 / 10 ≤ Real.cos (arg x / 2 - (n77_m9_deg g - arg x / 2)) := by
  obtain ⟨⟨hδ, hδ'⟩, hε, hα, -, -⟩ := n77_m9_blk_geom hb h1 h2
  have h150 : n77_m9_deg 150 < π := by
    have := n77_m9_deg_lt (show (150 : ℤ) < 180 by norm_num); rwa [n77_m9_deg_180] at this
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨fun h ↦ ?_, hx0⟩, hδ, by linarith, ?_⟩
  · rw [h, abs_of_pos Real.pi_pos] at hε; linarith
  · refine n77_m9_cos84.trans ?_
    rw [← Real.cos_abs (arg x / 2 - _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos, n77_m9_deg84]) hα

/-- The conclusion of Theorem 307 (3) on the blocks `P` for `a ∈ S` and the integrand `G a`:
`|e^{t/8}∫_{Γ_γ} G_a − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for `0 < |t| ≤ t₀`. -/
def n77_m9_T307 (G : ℝ → ℂ → ℂ → ℂ) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) : Prop :=
  ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ g lo hi : ℤ, (g, lo, hi) ∈ P →
    ∀ x : ℂ, x ≠ 0 → ‖n62_s_t x‖ ≤ t₀ → n77_m9_deg lo ≤ arg x - n77_m9_deg g →
      arg x - n77_m9_deg g ≤ n77_m9_deg hi → ∀ K : ℕ,
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, G a x (r * n62_s_eg x (n77_m9_deg g - arg x / 2)) *
            n62_s_eg x (n77_m9_deg g - arg x / 2)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K

/-- **v276 Theorem 307 (3), Patch A** (0 < a ≤ 0.11). -/
theorem n77_m9_thm307_threeA :
    n77_m9_T307 (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_m9_lemP377_threeA
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 35 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ⟨ha1, ha2⟩ g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksA, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).2
    (hU a ha1 ha2 g lo hi hb x hx hxs h1 h2)

/-- **v276 Theorem 307 (3), Patch B** (0.10 ≤ a ≤ 0.16). -/
theorem n77_m9_thm307_threeB :
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_m9_lemP377_threeB
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 19 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ⟨ha1, ha2⟩ g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksB, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).1
    (hU a ha1 ha2 g lo hi hb x hx hxs h1 h2)

/-- **v276 Theorem 307 (3), Patch C** (0.15 ≤ a ≤ 0.88). -/
theorem n77_m9_thm307_threeC :
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_m9_lemP377_threeC
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 34 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ⟨ha1, ha2⟩ g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksC, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).1
    (hU a ha1 ha2 g lo hi hb x hx hxs h1 h2)

/-- **v276 Theorem 307 (3), Patch D** (0.85 ≤ a ≤ 1). -/
theorem n77_m9_thm307_threeD :
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_m9_lemP377_threeD
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 120 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ⟨ha1, ha2⟩ g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksD, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).1
    (hU a ha1 ha2 g lo hi hb x hx hxs h1 h2)

/-- **v276 Theorem 307 (3), Patch E** (a = 1/2). -/
theorem n77_m9_thm307_threeE :
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_m9_lemP377_threeE
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 143 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ⟨ha1, ha2⟩ g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_m9_blocksE, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).1
    (hU a ha1 ha2 g lo hi hb x hx hxs h1 h2)

/-- **v276 Theorem 307 (3)**: on each of the patches A, B, C, D of Lemma P377 (3) and on the
extended Patch C at `a = ½` (block C5-5) there are `A, B, t₀ > 0`, uniform in `a` and `ε` on the
patch, such that for all `a` in the patch, every block `(γ, α₁, α₂)` of the patch, every `x ≠ 0`
with `α = arg x − γ ∈ [α₁, α₂]` and `0 < |t| ≤ t₀`, and every `K ≥ 0`, the block integral
`F = e^{t/8}∫_{Γ_γ} H_a` (`H̃_a` on Patch A) satisfies `|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ`.

Scope: `F(a; t)` is the integral over the contour `Γ_γ` of a block containing `ε`; the bound
holds for each such block, so it does not use their agreement on overlaps (Lemma P377 (3)).
[formalises: v276 Theorem 307 (3 for the block integrals)] -/
theorem n77_m9_thm307_threeP :
    n77_m9_T307 (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} ∧
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} ∧
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} ∧
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} ∧
    n77_m9_T307 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} :=
  ⟨n77_m9_thm307_threeA, n77_m9_thm307_threeB, n77_m9_thm307_threeC, n77_m9_thm307_threeD,
    n77_m9_thm307_threeE⟩


end MockTheta.N77
