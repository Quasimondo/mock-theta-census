module

public import MockTheta.N77M9T307C
public import MockTheta.N77M9P375W
import Mathlib.Tactic

/-!
# v276 Theorem 307 (3) on blocks with `|α| ≤ 84°`

As `MockTheta.N77M9T307C`, with the shift identity for every admissible contour
(`n77_m9_shiftW`): the Gevrey bound on every block with `cos α ≥ 1/10` (this includes all blocks
of Patches A–D, `|α| ≤ 84°`), from the integrand bound of Lemma P377 (3).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N62 MockTheta.N69

/-- The constants of `n77_m9_gevrey_blockW`. -/
def n77_m9_gAW (C κ : ℝ) : ℝ := (2 * (4 * |C| / κ)) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)

/-- **The Gevrey-1 bound on one block**, for `H_a`. -/
theorem n77_m9_gevrey_blockW {C κ : ℝ} (hκ : 0 < κ) (a : ℝ) {x : ℂ} {δ : ℝ}
    (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|)
    (hα : 1 / 10 ≤ Real.cos (arg x / 2 - δ)) (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 4) κ / 4)
    (hH : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) (K : ℕ) :
    ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
      n77_m9_gAW C κ * K ! * (10 / n77_m9_c1 (1 / 4) κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, -, -⟩ := n77_m9_c1_props (d := 1 / 4) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 4) κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  have hπ := Real.pi_gt_three
  have hα' : 1 / 4 ≤ π * |Real.cos (arg x / 2 - δ)| - c₁ := by
    rw [abs_of_pos (by linarith)]; nlinarith
  have hH' : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ |C| * Real.exp (-(κ * |r|)) :=
    fun r ↦ (hH r).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN : (N : ℝ) * ‖n62_s_t x‖ ≤ 1 := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rw [le_div_iff₀ htp] at this; linarith
  have hcond : n69_a_cond x δ N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δ) ≤ 1 := Real.cos_le_one _
    have hN' : (N : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
      have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
      rwa [le_div_iff₀ htp] at this
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤ 0 := by
        have hcg0 : 0 ≤ Real.cos (arg x / 2 + δ) := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
        have := mul_nonpos_of_nonpos_of_nonneg h0 htp.le
        exact mul_nonpos_of_nonpos_of_nonneg this hcg0
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ :=
        mul_le_of_le_one_right (mul_nonneg h0.le htp.le) hcg
      nlinarith
  have hS := n77_m9_shiftW hx hx4 hδ hδ' hcond a
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hζ : ‖(cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8)‖ ≤ 2 := by
    rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    have h1 : ‖n62_s_t x / 8‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    calc Real.exp ‖n62_s_t x / 8‖ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
      _ ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have h := n77_m9_unified hxne hz (by norm_num) (by norm_num) hκ (by norm_num) hH' ht hα' hζ
    (hS.trans (by ring)) K
  refine h.trans_eq ?_
  unfold n77_m9_gAW; ring

/-- **v276 Theorem 307 (3)** on blocks: there are `A, B, t₀ > 0`, depending only on `C_U` and
`κ`, such that for every real `a`, every `x` in the cut plane with `|x| ≤ ¼`, `0 < |t| ≤ t₀`,
and every admissible contour `Γ_γ` with `cos α ≥ 1/10` on which `|H_a(s)| ≤ C_U·e^{−κ|s|}` (resp.
`|H̃_a(s)| ≤ C_U·e^{−κ|s|}`), `F = e^{t/8}∫_Γ H_a` (resp. `e^{t/8}∫_Γ H̃_a`) satisfies
`|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for all `K ≥ 0`.

Scope: the integrand bound of Lemma P377 (3) is the hypothesis (Lemma P377 is not formalised);
blocks with `cos α ≥ 1/10` are covered (all blocks of Patches A–D have `|α| ≤ 84°`,
`cos 84° > 0.104`); the identification of the block integrals with
`iPe^{−πia}(J − I)` (Patch A) and `iPe^{−πia}J` (Patches B–D) and their independence of the
block are part of Lemma P377 (3) and are not used. `B = 10/c₁` with `c₁` from `κ`.
[formalises: v276 Theorem 307 (3 on blocks, given Lemma P377)] -/
theorem n77_m9_thm307_threeW {C κ : ℝ} (hκ : 0 < κ) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ (a : ℝ) (x : ℂ) (δ : ℝ), x ∈ slitPlane →
      ‖x‖ ≤ 1 / 4 → 0 < δ → δ < π / 2 - |arg x / 2| → 1 / 10 ≤ Real.cos (arg x / 2 - δ) →
      ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ((∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) →
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K) ∧
      ((∀ r : ℝ, ‖n77_m9_Ht x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) →
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K) := by
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1 / 4) (by norm_num) (by norm_num) hκ
  refine ⟨n77_m9_gAW C κ, 10 / n77_m9_c1 (1 / 4) κ, n77_m9_c1 (1 / 4) κ / 4,
    by unfold n77_m9_gAW; positivity, by positivity, by positivity,
    fun a x δ hx hx4 hδ hδ' hα ht K ↦ ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩⟩
  · exact n77_m9_gevrey_blockW hκ a hx hx4 hδ hδ' hα ht hH K
  · have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
      rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [n77_m9_Ht_eq] at hH ⊢
    have := n77_m9_gevrey_blockW hκ (a + 1) hx hx4 hδ hδ' hα ht hH K
    rwa [hz] at this

end MockTheta.N77
