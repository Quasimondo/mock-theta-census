module

public import MockTheta.N77M9Rem
import Mathlib.Tactic

/-!
# v276 Theorem 307 (3): the Gevrey-1 bound on complex-`t` blocks

Notation of `MockTheta.N77M9P375`. On every admissible contour `Γ_γ` (`γ = arg x/2 + δ`,
`α = arg x/2 − δ`, `|α| ≤ 70°`, `|x| ≤ ¼`) on which the integrand obeys the bound of v276 Lemma
P377 (3), `|H_a(s)| ≤ C_U·e^{−κ|s|}` (resp. `|H̃_a(s)| ≤ C_U·e^{−κ|s|}`), the block integral
`F = e^{t/8}∫_Γ H_a` (resp. `e^{t/8}∫_Γ H̃_a`) satisfies `|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ`
for `0 < |t| ≤ t₀`, with `A, B, t₀` depending only on `C_U` and `κ`.

* `n77_m9_gevrey_block`: the bound for `H_a`, for every real `a`;
* `n77_m9_thm307_three` (tagged): both integrands.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N62 MockTheta.N69

/-- The constants of `n77_m9_gevrey_block`. -/
def n77_m9_gA (C κ : ℝ) : ℝ := (2 * (4 * |C| / κ)) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)

/-- **The Gevrey-1 bound on one block**, for `H_a`. -/
theorem n77_m9_gevrey_block {C κ : ℝ} (hκ : 0 < κ) (a : ℝ) {x : ℂ} {δ : ℝ}
    (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|)
    (hα : |arg x / 2 - δ| ≤ 7 * π / 18) (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 1 κ / 4)
    (hH : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) (K : ℕ) :
    ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
      n77_m9_gA C κ * K ! * (10 / n77_m9_c1 1 κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, -, -⟩ := n77_m9_c1_props (d := 1) one_pos le_rfl hκ
  set c₁ := n77_m9_c1 1 κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  have hca := n43_pi_cos70
  have hcos : Real.cos (7 * π / 18) ≤ Real.cos (arg x / 2 - δ) := by
    rw [← Real.cos_abs (arg x / 2 - δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hα
  have hα' : 1 ≤ π * |Real.cos (arg x / 2 - δ)| - c₁ := by
    have h0 : 0 ≤ Real.cos (arg x / 2 - δ) := by
      have : 0 < π * Real.cos (7 * π / 18) := by linarith
      have := pos_of_mul_pos_right this hpi.le
      linarith
    rw [abs_of_nonneg h0]; nlinarith
  have hH' : ∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ |C| * Real.exp (-(κ * |r|)) :=
    fun r ↦ (hH r).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN : (N : ℝ) * ‖n62_s_t x‖ ≤ 1 := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rw [le_div_iff₀ htp] at this; linarith
  have hcond := (n69_a_prop2_whole hx hx4 hδ hδ' hα).1 N hN
  have hS := n77_m9_shift hx hx4 hδ hδ' hα hcond a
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
  have h := n77_m9_unified hxne hz one_pos le_rfl hκ (by norm_num) hH' ht hα' hζ
    (hS.trans (by ring)) K
  refine h.trans_eq ?_
  unfold n77_m9_gA; ring

/-- **v276 Theorem 307 (3)** on blocks: there are `A, B, t₀ > 0`, depending only on `C_U` and
`κ`, such that for every real `a`, every `x` in the cut plane with `|x| ≤ ¼`, `0 < |t| ≤ t₀`,
and every admissible contour `Γ_γ` with `|α| ≤ 70°` on which `|H_a(s)| ≤ C_U·e^{−κ|s|}` (resp.
`|H̃_a(s)| ≤ C_U·e^{−κ|s|}`), `F = e^{t/8}∫_Γ H_a` (resp. `e^{t/8}∫_Γ H̃_a`) satisfies
`|F − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(B|t|)ᴷ` for all `K ≥ 0`.

Scope: the integrand bound of Lemma P377 (3) is the hypothesis (Lemma P377 is not formalised);
only blocks with `|α| ≤ 70°` (the range of `n77_m9_lemP375_one`) are covered, while the blocks of
Patches A–D reach `α = −84°`; the identification of the block integrals with
`iPe^{−πia}(J − I)` (Patch A) and `iPe^{−πia}J` (Patches B–D) and their independence of the
block are part of Lemma P377 (3) and are not used. `B = 10/c₁` with `c₁` from `κ`.
[formalises: v276 Theorem 307 (3 on blocks with |α| ≤ 70°, given Lemma P377)] -/
theorem n77_m9_thm307_three {C κ : ℝ} (hκ : 0 < κ) :
    ∃ A B t₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < t₀ ∧ ∀ (a : ℝ) (x : ℂ) (δ : ℝ), x ∈ slitPlane →
      ‖x‖ ≤ 1 / 4 → 0 < δ → δ < π / 2 - |arg x / 2| → |arg x / 2 - δ| ≤ 7 * π / 18 →
      ‖n62_s_t x‖ ≤ t₀ → ∀ K : ℕ,
      ((∀ r : ℝ, ‖n77_m9_H x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) →
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K) ∧
      ((∀ r : ℝ, ‖n77_m9_Ht x a (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) →
        ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
          ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
        A * K ! * (B * ‖n62_s_t x‖) ^ K) := by
  obtain ⟨hc0, -, -, -, -⟩ := n77_m9_c1_props (d := 1) one_pos le_rfl hκ
  refine ⟨n77_m9_gA C κ, 10 / n77_m9_c1 1 κ, n77_m9_c1 1 κ / 4,
    by unfold n77_m9_gA; positivity, by positivity, by positivity,
    fun a x δ hx hx4 hδ hδ' hα ht K ↦ ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩⟩
  · exact n77_m9_gevrey_block hκ a hx hx4 hδ hδ' hα ht hH K
  · have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
      rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp_rw [n77_m9_Ht_eq] at hH ⊢
    have := n77_m9_gevrey_block hκ (a + 1) hx hx4 hδ hδ' hα ht hH K
    rwa [hz] at this

end MockTheta.N77
