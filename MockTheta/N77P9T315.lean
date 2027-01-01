module

public import MockTheta.N77M9Whole
public import MockTheta.N77P9P385
import Mathlib.Tactic

/-!
# v279 Lemma P385 and Theorem 315: block `A-2` on `0 < a ≤ 0.16`

* `n77_p9_lemmaP385`: on the block `A-2` (`γ = 83°`, `α ∈ [−60°, 62°]`) the integrand `H̃_a`
  satisfies `|H̃_a(s)| ≤ C_U e^{−0.077|s|}` for `0 < a ≤ 0.16` (v276 Lemma P377 (3) machinery of
  `N77M9*` with the linear margins of `n77_p9_lemmaP385_margins`);
* `n77_p9_T315_A2`: the Gevrey-1 expansion of the block integral of `H̃_a` on `A-2` uniformly on
  `0 < a ≤ 0.16`, and its value `iPe^{−πi(a+1)}J_δ((a+1)/b)` (`n77_p9_T315_A2_J`);
* `n77_p9_thm315`: Theorem 315, with Patches A–D of v276 Theorem 307 (3).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N62

/-- The block `A-2` of v276 Lemma P377 (3): `γ = 83°`, `α ∈ [−60°, 62°]`. -/
def n77_p9_blkA2 : List (ℤ × ℤ × ℤ) := [(83, -60, 62)]

lemma n77_p9_deg83 : n77_m9_deg 83 = 83 / 180 * π := by unfold n77_m9_deg; push_cast; ring

/-- The descent inequalities on `A-2` with `κ = 0.077` for `0 < a ≤ 0.16`. -/
theorem n77_p9_descA2 {a : ℝ} (ha1 : 0 < a) (ha2 : a ≤ 16 / 100) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ n77_p9_blkA2) :
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ (a + 1) ≤
        -(77 / 1000 * ρ)) ∧
    (∀ β δ : ℝ, n49_adm β δ → β + δ = n77_m9_deg g → n77_m9_deg lo ≤ β - δ →
      β - δ ≤ n77_m9_deg hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - (a + 1)) ≤
        -(77 / 1000 * ρ)) := by
  simp only [n77_p9_blkA2, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hb
  obtain ⟨rfl, rfl, rfl⟩ := hb
  obtain ⟨m1, m2⟩ := n77_p9_lemmaP385_margins ha1.le (by norm_num at ha2 ⊢; linarith)
  have hs : 0 ≤ Real.sin (n77_m9_deg 83) :=
    (n77_m9_trig_g (g := 83) (by decide) (by decide)).2.1 (by norm_num)
  rw [n77_p9_deg83] at hs
  refine ⟨fun β δ hadm hγ h1 h2 ρ hρ ↦ ?_, fun β δ hadm hγ h1 h2 ρ hρ ↦ ?_⟩
  · unfold n77_m9_EL
    refine n77_m9_blk_A2_L ?_ hadm hγ h1 h2 hρ
    rw [n77_p9_deg83, abs_of_nonneg hs]
    push_cast
    have : 2 * π * (1 + a) * Real.cos (83 / 180 * π) = 2 * π * (a + 1) * Real.cos (83 / 180 * π) :=
      by ring
    norm_num at m1 ⊢; linarith
  · unfold n77_m9_ER
    refine n77_m9_blk_A2_R ?_ hadm hγ h1 h2 hρ
    rw [n77_p9_deg83, abs_of_nonneg hs]
    push_cast
    have : 2 * π * (1 - (a + 1)) * Real.cos (83 / 180 * π) =
        -(2 * π * a * Real.cos (83 / 180 * π)) := by ring
    norm_num at m2 ⊢; linarith

/-- **v279 Lemma P385.** On the block `A-2` of v276 Lemma P377 (3) (`γ = 83°`,
`α ∈ [−60°, +62°]`, so `ε = α + γ ∈ [23°, 145°]`), `|H̃_a(s)| ≤ C_U·e^{−κ|s|}` with
`κ = 0.077`, uniformly on the enlarged range `0 < a ≤ 0.16` and `0 < |x| ≤ x₀`.

Scope: `H̃_a = n77_m9_Ht x a = H_{a+1}`, `s = r·e^{−iγ}` on `Γ_γ`, `t₀` given through `|x| ≤ x₀`;
the margins are `n77_p9_lemmaP385_margins` (`0.0776`, `0.5654`), the quadratic margins those
of v276 block `A-2` (`n77_m9_blk_A2_L`, `n77_m9_blk_A2_R`, independent of `a` and `κ`).
[formalises: v279 Lemma P385] -/
theorem n77_p9_lemmaP385 :
    n77_m9_UProp (fun a x s ↦ n77_m9_Ht x a s) n77_p9_blkA2 {a | 0 < a ∧ a ≤ 16 / 100}
      (77 / 1000) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_m9_PhiProp_ex
  have h83 := n77_m9_deg_pos (show (0 : ℤ) < 83 by norm_num) (by norm_num)
  have hK := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h83.2⟩)
  refine ⟨C0 * n77_m9_cK (n77_m9_deg 83), x0, by positivity, hx0,
    fun a ha g lo hi hb x hx hxs h1 h2 r ↦ ?_⟩
  have hok : ∀ b ∈ n77_p9_blkA2, n77_m9_blkOK b := by decide
  obtain ⟨hL, hR⟩ := n77_p9_descA2 ha.1 ha.2 hb
  simp only
  rw [n77_m9_Ht_eq]
  exact n77_m9_patch_bound hC0 hΦ (hok _ hb) hL hR hx hxs h1 h2 r

/-- Theorem 307 (3) on the block `A-2` for `0 < a ≤ 0.16`. -/
theorem n77_p9_T315_A2 :
    n77_m9_T307 (fun a x s ↦ n77_m9_Ht x a s) n77_p9_blkA2 {a | 0 < a ∧ a ≤ 16 / 100} := by
  obtain ⟨C, x0, -, hx0, hU⟩ := n77_p9_lemmaP385
  obtain ⟨A, B, t1, hA, hB, ht1, h307⟩ :=
    n77_m9_thm307_threeW (C := C) (κ := 77 / 1000) (by norm_num)
  have hpi := Real.pi_pos
  refine ⟨A, B, min t1 (min (2 * π * x0) (π / 2)), hA, hB, by positivity,
    fun a ha g lo hi hb x hx ht h1 h2 K ↦ ?_⟩
  have hok : ∀ b ∈ n77_p9_blkA2, n77_m9_blkOK b := by decide
  obtain ⟨hsl, hδ, hδ', hα⟩ := n77_m9_blk_contour (hok _ hb) hx h1 h2
  rw [n62_s_norm_t] at ht
  have hxs : ‖x‖ ≤ x0 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  have ht' : ‖n62_s_t x‖ ≤ t1 := by rw [n62_s_norm_t]; exact ht.trans (min_le_left _ _)
  exact (h307 a x _ hsl hx4 hδ hδ' hα ht' K).2 (hU a ha g lo hi hb x hx hxs h1 h2)

/-- The block integral of `A-2` is `iPe^{−πi(a+1)}J_δ((a+1)/b)` (`δ = 83° − ε/2`), and its
Gevrey-1 expansion holds uniformly on `0 < a ≤ 0.16`, `23° ≤ ε ≤ ε_max < 90°`. -/
theorem n77_p9_T315_A2_J {εm : ℝ} (hεm0 : 0 ≤ εm) (hεm : εm < π / 2) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a : ℝ, 0 < a → a ≤ 16 / 100 → ∀ x : ℂ, x ≠ 0 →
      ‖n62_s_t x‖ ≤ t₀ → 23 * π / 180 ≤ arg x → arg x ≤ εm → ∀ K : ℕ,
        ‖I * n33_P x * cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) *
            n29_FJ (83 * π / 180 - arg x / 2) x (((a + 1 : ℝ) : ℂ) / z9_b x) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A, B, t1, hA, hB, ht1, h⟩ := n77_p9_T315_A2
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  refine ⟨A, B, min t1 (2 * π * min (Real.cos εm) (1 / 4)), hA, hB, by positivity,
    fun a ha1 ha2 x hx ht h1 h2 K ↦ ?_⟩
  have hb : ((83 : ℤ), (-60 : ℤ), (62 : ℤ)) ∈ n77_p9_blkA2 := by simp [n77_p9_blkA2]
  have hd1 : n77_m9_deg (-60) ≤ arg x - n77_m9_deg 83 := by
    unfold n77_m9_deg; push_cast; linarith
  have hd2 : arg x - n77_m9_deg 83 ≤ n77_m9_deg 62 := by
    unfold n77_m9_deg; push_cast; linarith
  have hT := h a ⟨ha1, ha2⟩ 83 (-60) 62 hb x hx (ht.trans (min_le_left _ _)) hd1 hd2 K
  have hxs : ‖x‖ ≤ min (Real.cos εm) (1 / 4) := by
    have := ht.trans (min_le_right _ _)
    rw [n62_s_norm_t] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_right _ _)
  have hxc : ‖x‖ ≤ Real.cos εm := hxs.trans (min_le_left _ _)
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hok : n77_m9_blkOK (83, -60, 62) := by decide
  obtain ⟨-, hδ, hδ', -⟩ := n77_m9_blk_contour hok hx hd1 hd2
  have hδe : n77_m9_deg 83 - arg x / 2 = 83 * π / 180 - arg x / 2 := by
    unfold n77_m9_deg; push_cast; ring
  rw [hδe] at hδ hδ'
  -- admissibility of the contour `δ = 83° − ε/2`
  have hcx : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
  have hre : x.re = ‖x‖ * Real.cos (arg x) := by
    rw [← Complex.norm_mul_cos_arg]
  have hxre : 0 < x.re := by rw [hre]; exact mul_pos hn (hc.trans_le hcx)
  have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
    rw [Complex.inv_re, hre, Complex.normSq_eq_norm_sq]
    rw [show ‖x‖ * Real.cos (arg x) / ‖x‖ ^ 2 = Real.cos (arg x) / ‖x‖ by field_simp]
    rw [lt_div_iff₀ hn]
    have : ‖x‖ < 2 * Real.cos (arg x) := by linarith
    linarith
  have hadm : n62_s_adm x (83 * π / 180 - arg x / 2) := by
    refine ⟨hxre, hinv, hx4, hδ, hδ', ?_⟩
    rw [abs_le]; constructor <;> linarith
  have hJ := n77_m9_H_FJ_r hadm (a + 1)
  simp only [n77_m9_Ht_eq, hδe] at hT
  rw [← hJ]; exact hT

/-- **v279 Theorem 315.** There are `A, B, t₀ > 0` such that for `0 < |t| ≤ t₀`, `K ≥ 0`:
(1) on `(0, 0.11] × [0°, 90°]` (Patch A of v276 Theorem 307 (3)) and on `(0, 0.16] × [23°, 90°)`
(block `A-2`, by Lemma P385) the function `iPe^{−πia}(J(a/b) − I(a/b))` has the Gevrey-1
expansion `|… − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ`; (2) on `[0.10, 0.16] × [0°, 70°]` (Patch B)
and `[0.15, 1] × [0°, 90°]` (Patches C, D) the same holds for `iPe^{−πia}J(a/b)`.

Scope: Patches A–D are v276 Theorem 307 (3) as formalised (`n77_m9_thm307F_A` … `_D`, for the
holomorphic `F(a; ·) = n77_m9_Fp`, which is `iPe^{−πia}(J − I)` resp. `iPe^{−πia}J` at real
`x`). On block `A-2` the expansion is stated for the block integral of `H̃_a = H_{a+1}`
(`n77_p9_T315_A2`) and for its value `iPe^{−πi(a+1)}J_δ((a+1)/b)` with the block contour
`δ = 83° − ε/2` (`n77_p9_T315_A2_J`, for `ε ≤ ε_max < 90°`), which is the text's
`iPe^{−πia}(J − I)(a/b)` by v276 (`n63_e_JmI_line` at real `x`); the constants of the parts are
not merged into one `(A, B, t₀)`.
[formalises: v279 Theorem 315] -/
theorem n77_p9_thm315 :
    n77_m9_T307 (fun a x s ↦ n77_m9_Ht x a s) n77_p9_blkA2 {a | 0 < a ∧ a ≤ 16 / 100} ∧
    (∀ εm : ℝ, 0 ≤ εm → εm < π / 2 →
      ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a : ℝ, 0 < a → a ≤ 16 / 100 → ∀ x : ℂ, x ≠ 0 →
        ‖n62_s_t x‖ ≤ t₀ → 23 * π / 180 ≤ arg x → arg x ≤ εm → ∀ K : ℕ,
          ‖I * n33_P x * cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) *
              n29_FJ (83 * π / 180 - arg x / 2) x (((a + 1 : ℝ) : ℂ) / z9_b x) -
            ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
          A * K ! * (B * ‖n62_s_t x‖) ^ K) ∧
    n77_m9_T307F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} (fun a ↦ a + 1) n77_m9_tgtJI
      (-36) 145 ∧
    n77_m9_T307F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 70 ∧
    n77_m9_T307F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} (fun a ↦ a) n77_m9_tgtJ
      (-112) 92 ∧
    n77_m9_T307F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ (-72) 138 :=
  ⟨n77_p9_T315_A2, fun _ h0 h ↦ n77_p9_T315_A2_J h0 h, n77_m9_thm307F_A, n77_m9_thm307F_B,
    n77_m9_thm307F_C, n77_m9_thm307F_D⟩

end MockTheta.N77
