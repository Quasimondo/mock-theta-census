module

public import MockTheta.N77P9T315
public import MockTheta.N21AThm
public import MockTheta.N33EGlobal
import Mathlib.Tactic

/-!
# Corollary 147, bridges: the Gevrey expansions of Theorem 315 for `J` and `J − I` at complex `x`

* `n77_p9_JmI`: `J(a/b) − I(a/b) = −J((a+1)/b)` for `Im x > 0` (Theorem A, lower half-plane
  version `n21_thmA_down`, applied at `a/b` and `(a+1)/b`);
* `n77_p9_blockJ`: on a block of v276 Theorem 307 (3) whose contour `δ = γ − ε/2` is admissible,
  the block integral is `iPe^{−πic}J_δ(c/b)`, with its Gevrey-1 expansion;
* `n77_p9_gevJI`: the Gevrey-1 expansion of `iPe^{−πia}(J − I)(a/b)` (any admissible line) on
  `(0, 0.11] × (0°, ε_max]` and on `(0, 0.16] × [23°, ε_max]` (Patch A and block `A-2`);
* `n77_p9_gevJ`: the same for `iPe^{−πia}J(a/b)` on `[0.10, 0.16] × (0°, 70°]` and
  `[0.15, 1] × (0°, ε_max]` (Patches B, C, D).
-/

@[expose] public section

open Complex Set MeasureTheory
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N49 MockTheta.N54
  MockTheta.N62

/-- **`J(a/b) − I(a/b) = −J((a+1)/b)`** for `Im x > 0`. -/
theorem n77_p9_JmI {x : ℂ} (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b x)) (a : ℝ) :
    n21_J x δ ((a : ℂ) / z9_b x) - n21_I x δ ((a : ℂ) / z9_b x) =
      -n21_J x δ (((a + 1 : ℝ) : ℂ) / z9_b x) := by
  have hb : z9_b x ≠ 0 := z9_b_ne_zero hx
  obtain ⟨hs1, h1⟩ := n21_thmA_down hx hδ hδ' ((a : ℂ) / z9_b x)
  obtain ⟨-, h2⟩ := n21_thmA_down hx hδ hδ' (((a + 1 : ℝ) : ℂ) / z9_b x)
  have e1 : cexp (-(π * I * ((a : ℂ) / z9_b x) * z9_b x)) = cexp (-(π * I * a)) := by
    congr 1; field_simp
  have e2 : cexp (-(π * I * (((a + 1 : ℝ) : ℂ) / z9_b x) * z9_b x)) = -cexp (-(π * I * a)) := by
    rw [show -(π * I * (((a + 1 : ℝ) : ℂ) / z9_b x) * z9_b x) = -(π * I * a) + -(π * I) by
      push_cast; field_simp; ring, Complex.exp_add, Complex.exp_neg (π * I),
      Complex.exp_pi_mul_I]
    ring
  have e3 : cexp (-(2 * π * I * ((a : ℂ) / z9_b x) * z9_b x)) = cexp (-(2 * π * I * a)) := by
    congr 1; field_simp
  have e4 : cexp (-(2 * π * I * (((a + 1 : ℝ) : ℂ) / z9_b x) * z9_b x)) =
      cexp (-(2 * π * I * a)) := by
    rw [show -(2 * π * I * (((a + 1 : ℝ) : ℂ) / z9_b x) * z9_b x) =
      -(2 * π * I * a) + -(2 * π * I) by push_cast; field_simp; ring, Complex.exp_add,
      Complex.exp_neg (2 * π * I), Complex.exp_two_pi_mul_I]
    simp
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  set f : ℕ → ℂ := fun m ↦ (-1) ^ m * n21_I x δ ((a : ℂ) / z9_b x + m / z9_b x) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    simpa [f, norm_mul, norm_pow] using hs1
  have hS1 := hfs.tsum_eq_zero_add
  have hf0 : f 0 = n21_I x δ ((a : ℂ) / z9_b x) := by simp [f]
  have hS2 : ∑' m : ℕ, (-1) ^ m * n21_I x δ (((a + 1 : ℝ) : ℂ) / z9_b x + m / z9_b x) =
      -∑' m : ℕ, f (m + 1) := by
    rw [← tsum_neg]
    congr 1; funext m
    simp only [f]
    rw [show ((a : ℂ) / z9_b x + ((m + 1 : ℕ) : ℂ) / z9_b x) =
      ((a + 1 : ℝ) : ℂ) / z9_b x + m / z9_b x by push_cast; ring]
    ring
  rw [hf0] at hS1
  rw [h1, h2, hS1, hS2]
  ring

/-- `e^{−πi(a+1)} = −e^{−πia}`. -/
lemma n77_p9_phase (a : ℝ) : cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) = -cexp (-(π * I * a)) := by
  rw [show -(π * I * ((a + 1 : ℝ) : ℂ)) = -(π * I * a) + -(π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring

/-- **A block of Theorem 307 (3) with admissible contour**: its block integral is
`iPe^{−πic}J_δ(c/b)` with `δ = γ − ε/2`, and the Gevrey-1 expansion holds for it. -/
theorem n77_p9_blockJ {c : ℝ → ℝ} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    (hT : n77_m9_T307 (fun a x s ↦ n77_m9_H x (c a) s) P S) {g lo hi : ℤ}
    (hb : (g, lo, hi) ∈ P) (hok : n77_m9_blkOK (g, lo, hi)) {ε1 ε2 : ℝ}
    (hlo : n77_m9_deg lo ≤ ε1 - n77_m9_deg g) (hhi : ε2 - n77_m9_deg g ≤ n77_m9_deg hi)
    (hg1 : n77_m9_deg g - 7 * π / 18 ≤ ε1)
    (h0 : 0 ≤ ε1) (h12 : ε1 ≤ ε2) (hε2 : ε2 < π / 2) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a ∈ S, ∀ x : ℂ, x ≠ 0 →
      ‖n62_s_t x‖ ≤ t₀ → ε1 ≤ arg x → arg x ≤ ε2 → ∀ K : ℕ,
        ‖I * n33_P x * cexp (-(π * I * ((c a : ℝ) : ℂ))) *
            n29_FJ (n77_m9_deg g - arg x / 2) x (((c a : ℝ) : ℂ) / z9_b x) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  obtain ⟨A, B, t1, hA, hB, ht1, h⟩ := hT
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos ε2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε2⟩
  refine ⟨A, B, min t1 (2 * π * min (Real.cos ε2) (1 / 4)), hA, hB, by positivity,
    fun a ha x hx ht h1 h2 K ↦ ?_⟩
  have hd1 : n77_m9_deg lo ≤ arg x - n77_m9_deg g := by linarith
  have hd2 : arg x - n77_m9_deg g ≤ n77_m9_deg hi := by linarith
  have hTa := h a ha g lo hi hb x hx (ht.trans (min_le_left _ _)) hd1 hd2 K
  have hxs : ‖x‖ ≤ min (Real.cos ε2) (1 / 4) := by
    have := ht.trans (min_le_right _ _)
    rw [n62_s_norm_t] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_right _ _)
  have hxc : ‖x‖ ≤ Real.cos ε2 := hxs.trans (min_le_left _ _)
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨-, hδ, hδ', -⟩ := n77_m9_blk_contour hok hx hd1 hd2
  have hcx : Real.cos ε2 ≤ Real.cos (arg x) :=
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
  have hadm : n62_s_adm x (n77_m9_deg g - arg x / 2) := by
    refine ⟨hxre, hinv, hx4, hδ, hδ', ?_⟩
    rw [abs_le]; constructor <;> linarith
  have hJ := n77_m9_H_FJ_r hadm (c a)
  rw [← hJ]; exact hTa

/-- Converting the block value to `J` at another admissible line, for `Im x > 0`. -/
lemma n77_p9_FJ_upper {x : ℂ} (hx : 0 < x.im) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h1' : δ₁ < π / 2 - arg (z9_b x)) (h2 : 0 < δ₂) (h2' : δ₂ < π / 2 - arg (z9_b x)) (u : ℂ) :
    n29_FJ δ₁ x u = n21_J x δ₂ u := by
  simp only [n29_FJ, hx, ↓reduceIte]; exact (n33_indep_upper hx h1 h1' h2 h2' u).2

lemma n77_p9_gev_mono {X t A B A' B' : ℝ} {K : ℕ} (hB : 0 ≤ B) (ht : 0 ≤ t) (hA' : 0 ≤ A')
    (hA : A ≤ A') (hBB : B ≤ B') (h : X ≤ A * K ! * (B * t) ^ K) :
    X ≤ A' * K ! * (B' * t) ^ K := by
  refine h.trans ?_
  have h1 : (B * t) ^ K ≤ (B' * t) ^ K :=
    pow_le_pow_left₀ (mul_nonneg hB ht) (mul_le_mul_of_nonneg_right hBB ht) K
  have h2 : 0 ≤ (B * t) ^ K := pow_nonneg (mul_nonneg hB ht) K
  have h3 : (0 : ℝ) ≤ K ! := by positivity
  calc A * K ! * (B * t) ^ K ≤ A' * K ! * (B * t) ^ K := by gcongr
    _ ≤ A' * K ! * (B' * t) ^ K := by gcongr

/-- The block value `iPe^{−πi(a+1)}·J_{γ−ε/2}((a+1)/b)` is `iPe^{−πia}(J − I)(a/b)` on any
admissible line, for `Im x > 0` and `0° < γ < 90°`, `γ > ε/2`. -/
lemma n77_p9_blk_JI {x : ℂ} (hx : 0 < x.im) {g : ℤ} (hg1 : arg x / 2 < n77_m9_deg g)
    (hg2 : n77_m9_deg g < π / 2) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - arg x / 2) (a : ℝ) :
    I * n33_P x * cexp (-(π * I * ((a + 1 : ℝ) : ℂ))) *
        n29_FJ (n77_m9_deg g - arg x / 2) x (((a + 1 : ℝ) : ℂ) / z9_b x) =
      I * n33_P x * cexp (-(π * I * a)) *
        (n21_J x δ ((a : ℂ) / z9_b x) - n21_I x δ ((a : ℂ) / z9_b x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hab := n54_s_arg_b hx0
  rw [n77_p9_FJ_upper hx (δ₂ := δ) (by linarith) (by rw [hab]; linarith) hδ
      (by rw [hab]; exact hδ'),
    n77_p9_JmI hx hδ (by rw [hab]; exact hδ') a, n77_p9_phase]
  ring

/-- The block value `iPe^{−πia}·J_{γ−ε/2}(a/b)` is `iPe^{−πia}J(a/b)` on any admissible line. -/
lemma n77_p9_blk_J {x : ℂ} (hx : 0 < x.im) {g : ℤ} (hg1 : arg x / 2 < n77_m9_deg g)
    (hg2 : n77_m9_deg g < π / 2) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - arg x / 2) (a : ℝ) :
    I * n33_P x * cexp (-(π * I * ((a : ℝ) : ℂ))) *
        n29_FJ (n77_m9_deg g - arg x / 2) x (((a : ℝ) : ℂ) / z9_b x) =
      I * n33_P x * cexp (-(π * I * a)) * n21_J x δ ((a : ℂ) / z9_b x) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hab := n54_s_arg_b hx0
  rw [n77_p9_FJ_upper hx (δ₂ := δ) (by linarith) (by rw [hab]; linarith) hδ
    (by rw [hab]; exact hδ')]

/-- **Gevrey-1 expansion of `iPe^{−πia}(J − I)(a/b)` at complex `x`** (Theorem 315 (1)): on
`(0, 0.11] × (0°, ε_max]` (Patch A) and `(0, 0.16] × [23°, ε_max]` (block `A-2`), for every
admissible line `0 < δ < 90° − ε/2`. -/
theorem n77_p9_gevJI {εm : ℝ} (hεm : εm < π / 2) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a : ℝ, ∀ x : ℂ, 0 < x.im → ‖n62_s_t x‖ ≤ t₀ →
      arg x ≤ εm → ((0 < a ∧ a ≤ 11 / 100) ∨ (0 < a ∧ a ≤ 16 / 100 ∧ 23 * π / 180 ≤ arg x)) →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 - arg x / 2 → ∀ K : ℕ,
        ‖I * n33_P x * cexp (-(π * I * a)) *
            (n21_J x δ ((a : ℂ) / z9_b x) - n21_I x δ ((a : ℂ) / z9_b x)) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  have hTA := n77_m9_thm307_threeA
  rw [n77_m9_Ht_fun] at hTA
  have hT2 := n77_p9_T315_A2
  rw [n77_m9_Ht_fun] at hT2
  set ε2 := max εm (23 * π / 180) with hε2
  have hε2l : ε2 < π / 2 := max_lt hεm (by linarith)
  have d47 : n77_m9_deg 47 = 47 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  have d83 : n77_m9_deg 83 = 83 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  obtain ⟨A1, B1, t1, hA1, hB1, ht1, h1⟩ := n77_p9_blockJ hTA (g := 47) (lo := -83) (hi := 31)
    (by simp [n77_m9_blocksA]) (by decide) (ε1 := 0) (ε2 := 23 * π / 180)
    (by unfold n77_m9_deg; push_cast; linarith) (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith) le_rfl (by positivity) (by linarith)
  obtain ⟨A2, B2, t2, hA2, hB2, ht2, h2⟩ := n77_p9_blockJ hTA (g := 83) (lo := -60) (hi := 62)
    (by simp [n77_m9_blocksA]) (by decide) (ε1 := 23 * π / 180) (ε2 := ε2)
    (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith [le_max_left εm (23 * π / 180)])
    (by unfold n77_m9_deg; push_cast; linarith) (by positivity) (le_max_right _ _) hε2l
  obtain ⟨A3, B3, t3, hA3, hB3, ht3, h3⟩ := n77_p9_blockJ hT2 (g := 83) (lo := -60) (hi := 62)
    (by simp [n77_p9_blkA2]) (by decide) (ε1 := 23 * π / 180) (ε2 := ε2)
    (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith [le_max_left εm (23 * π / 180)])
    (by unfold n77_m9_deg; push_cast; linarith) (by positivity) (le_max_right _ _) hε2l
  refine ⟨max A1 (max A2 A3), max B1 (max B2 B3), min t1 (min t2 t3), by positivity,
    by positivity, lt_min ht1 (lt_min ht2 ht3), fun a x hx ht hε hreg δ hδ hδ' K ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have h0 : 0 ≤ arg x := arg_nonneg_iff.2 hx.le
  have htn := norm_nonneg (n62_s_t x)
  have ht1' := ht.trans (min_le_left _ _)
  have ht2' := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3' := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεx2 : arg x ≤ ε2 := hε.trans (le_max_left _ _)
  rcases hreg with ⟨ha0, ha1⟩ | ⟨ha0, ha1, h23⟩
  · rcases le_or_gt (arg x) (23 * π / 180) with h23 | h23
    · have e := n77_p9_blk_JI hx (g := 47) (by rw [d47]; linarith) (by rw [d47]; linarith)
        hδ hδ' a
      have := h1 a ⟨ha0, ha1⟩ x hx0 ht1' h0 h23 K
      rw [e] at this
      exact n77_p9_gev_mono hB1.le htn (by positivity) (le_max_left _ _) (le_max_left _ _) this
    · have e := n77_p9_blk_JI hx (g := 83) (by rw [d83]; linarith) (by rw [d83]; linarith)
        hδ hδ' a
      have := h2 a ⟨ha0, ha1⟩ x hx0 ht2' h23.le hεx2 K
      rw [e] at this
      exact n77_p9_gev_mono hB2.le htn (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) this
  · have e := n77_p9_blk_JI hx (g := 83) (by rw [d83]; linarith) (by rw [d83]; linarith)
      hδ hδ' a
    have := h3 a ⟨ha0, ha1⟩ x hx0 ht3' h23 hεx2 K
    rw [e] at this
    exact n77_p9_gev_mono hB3.le htn (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) this

/-- **Gevrey-1 expansion of `iPe^{−πia}J(a/b)` at complex `x`** (Theorem 315 (2)): on
`[0.10, 0.16] × (0°, 70°]` (Patch B) and `[0.15, 1] × (0°, ε_max]` (Patches C, D), for every
admissible line `0 < δ < 90° − ε/2`. -/
theorem n77_p9_gevJ {εm : ℝ} (hεm : εm < π / 2) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ a : ℝ, ∀ x : ℂ, 0 < x.im → ‖n62_s_t x‖ ≤ t₀ →
      arg x ≤ εm →
      ((10 / 100 ≤ a ∧ a ≤ 16 / 100 ∧ arg x ≤ 70 * π / 180) ∨ (15 / 100 ≤ a ∧ a ≤ 1)) →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 - arg x / 2 → ∀ K : ℕ,
        ‖I * n33_P x * cexp (-(π * I * a)) * n21_J x δ ((a : ℂ) / z9_b x) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  set ε2 := max εm (12 * π / 180) with hε2
  have hε2l : ε2 < π / 2 := max_lt hεm (by linarith)
  set ε3 := max εm 0 with hε3
  have hε3l : ε3 < π / 2 := max_lt hεm (by linarith)
  have d41 : n77_m9_deg 41 = 41 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  have d52 : n77_m9_deg 52 = 52 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  have d10 : n77_m9_deg 10 = 10 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  have d80 : n77_m9_deg 80 = 80 * π / 180 := by unfold n77_m9_deg; push_cast; ring
  obtain ⟨A1, B1, t1, hA1, hB1, ht1, h1⟩ := n77_p9_blockJ n77_m9_thm307_threeB (c := fun a ↦ a)
    (g := 41) (lo := -84) (hi := 29) (by simp [n77_m9_blocksB]) (by decide) (ε1 := 0)
    (ε2 := 70 * π / 180) (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith) (by unfold n77_m9_deg; push_cast; linarith)
    le_rfl (by positivity) (by linarith)
  obtain ⟨A2, B2, t2, hA2, hB2, ht2, h2⟩ := n77_p9_blockJ n77_m9_thm307_threeC (c := fun a ↦ a)
    (g := 52) (lo := -84) (hi := 40) (by simp [n77_m9_blocksC]) (by decide) (ε1 := 0)
    (ε2 := ε3) (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith) (by unfold n77_m9_deg; push_cast; linarith)
    le_rfl (le_max_right _ _) hε3l
  obtain ⟨A3, B3, t3, hA3, hB3, ht3, h3⟩ := n77_p9_blockJ n77_m9_thm307_threeD (c := fun a ↦ a)
    (g := 10) (lo := -82) (hi := 6) (by simp [n77_m9_blocksD]) (by decide) (ε1 := 0)
    (ε2 := 12 * π / 180) (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith) (by unfold n77_m9_deg; push_cast; linarith)
    le_rfl (by positivity) (by linarith)
  obtain ⟨A4, B4, t4, hA4, hB4, ht4, h4⟩ := n77_p9_blockJ n77_m9_thm307_threeD (c := fun a ↦ a)
    (g := 80) (lo := -68) (hi := 58) (by simp [n77_m9_blocksD]) (by decide)
    (ε1 := 12 * π / 180) (ε2 := ε2) (by unfold n77_m9_deg; push_cast; linarith)
    (by unfold n77_m9_deg; push_cast; linarith [le_max_left εm (12 * π / 180)])
    (by unfold n77_m9_deg; push_cast; linarith) (by positivity) (le_max_right _ _) hε2l
  refine ⟨max (max A1 A2) (max A3 A4), max (max B1 B2) (max B3 B4),
    min (min t1 t2) (min t3 t4), by positivity, by positivity,
    lt_min (lt_min ht1 ht2) (lt_min ht3 ht4), fun a x hx ht hε hreg δ hδ hδ' K ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have h0 : 0 ≤ arg x := arg_nonneg_iff.2 hx.le
  have htn := norm_nonneg (n62_s_t x)
  have ht1' := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2' := ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3' := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4' := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA1' : A1 ≤ max (max A1 A2) (max A3 A4) := (le_max_left _ _).trans (le_max_left _ _)
  have hA2' : A2 ≤ max (max A1 A2) (max A3 A4) := (le_max_right _ _).trans (le_max_left _ _)
  have hA3' : A3 ≤ max (max A1 A2) (max A3 A4) := (le_max_left _ _).trans (le_max_right _ _)
  have hA4' : A4 ≤ max (max A1 A2) (max A3 A4) := (le_max_right _ _).trans (le_max_right _ _)
  have hB1' : B1 ≤ max (max B1 B2) (max B3 B4) := (le_max_left _ _).trans (le_max_left _ _)
  have hB2' : B2 ≤ max (max B1 B2) (max B3 B4) := (le_max_right _ _).trans (le_max_left _ _)
  have hB3' : B3 ≤ max (max B1 B2) (max B3 B4) := (le_max_left _ _).trans (le_max_right _ _)
  have hB4' : B4 ≤ max (max B1 B2) (max B3 B4) := (le_max_right _ _).trans (le_max_right _ _)
  rcases hreg with ⟨ha0, ha1, h70⟩ | ⟨ha0, ha1⟩
  · have e := n77_p9_blk_J hx (g := 41) (by rw [d41]; linarith) (by rw [d41]; linarith) hδ hδ' a
    have := h1 a ⟨ha0, ha1⟩ x hx0 ht1' h0 h70 K
    rw [e] at this
    exact n77_p9_gev_mono hB1.le htn (by positivity) hA1' hB1' this
  · rcases le_or_gt a (88 / 100) with ha88 | ha88
    · have e := n77_p9_blk_J hx (g := 52) (by rw [d52]; linarith) (by rw [d52]; linarith)
        hδ hδ' a
      have := h2 a ⟨ha0, ha88⟩ x hx0 ht2' h0 (hε.trans (le_max_left _ _)) K
      rw [e] at this
      exact n77_p9_gev_mono hB2.le htn (by positivity) hA2' hB2' this
    · rcases le_or_gt (arg x) (12 * π / 180) with h12 | h12
      · have e := n77_p9_blk_J hx (g := 10) (by rw [d10]; linarith) (by rw [d10]; linarith)
          hδ hδ' a
        have := h3 a ⟨by linarith, ha1⟩ x hx0 ht3' h0 h12 K
        rw [e] at this
        exact n77_p9_gev_mono hB3.le htn (by positivity) hA3' hB3' this
      · have e := n77_p9_blk_J hx (g := 80) (by rw [d80]; linarith) (by rw [d80]; linarith)
          hδ hδ' a
        have := h4 a ⟨by linarith, ha1⟩ x hx0 ht4' h12.le (hε.trans (le_max_left _ _)) K
        rw [e] at this
        exact n77_p9_gev_mono hB4.le htn (by positivity) hA4' hB4' this

end MockTheta.N77
