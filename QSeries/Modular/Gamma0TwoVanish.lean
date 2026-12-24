module

public import QSeries.Modular.ProjLevelOne
import Mathlib.Tactic

/-!
# Vanishing of forms on `Γ₀(2)` that decay at `∞` and are bounded at `0`

`eq_zero_of_gamma0Two`: let `G` be holomorphic on `Im τ > 0` with `G(τ + 1) = G(τ)` and
`G(τ/(1 − 2τ)) = (1 − 2τ)^k G(τ)` (`k` even), `G = O(e^{−2πB Im τ})` at `∞`, and
`G|S = τ^{−k}G(−1/τ)` bounded at `∞`. If `3k < 12B`, then `G = 0`.

Proof: with `G₁ = G|S`, `G₂(τ) = G₁(τ + 1)` the product `F = G·G₁·G₂` is invariant in weight `3k`
under `T` and `S` (the three functions are permuted; only the two generators of `Γ₀(2)` are
used, not the fact that they generate it), and `F = O(e^{−2πB Im τ})`; so `F = 0`
(`eq_zero_of_projInv_levelOne`), and one of the three factors vanishes identically
(identity theorem). Each of them vanishing forces `G = 0`.
-/

@[expose] public section

open Complex Set Filter Asymptotics
open scoped Real Manifold Topology MatrixGroups ModularForm

noncomputable section

namespace QSeries.Modular

private lemma g2v_ne_zero {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma g2v_neg_inv_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 (g2v_ne_zero hz))

lemma im_div_one_sub_two_mul_pos {z : ℂ} (hz : 0 < z.im) : 0 < (z / (1 - 2 * z)).im := by
  have h : 1 - 2 * z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  rw [div_im]
  have : (1 - 2 * z).re = 1 - 2 * z.re := by simp
  have : (1 - 2 * z).im = -(2 * z.im) := by simp
  rw [show z.im * (1 - 2 * z).re / Complex.normSq (1 - 2 * z) -
      z.re * (1 - 2 * z).im / Complex.normSq (1 - 2 * z) = z.im / Complex.normSq (1 - 2 * z) by
    rw [‹(1 - 2 * z).re = _›, ‹(1 - 2 * z).im = _›]; field_simp; ring]
  exact div_pos hz (Complex.normSq_pos.2 h)

private lemma g2v_mdiff_of {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    MDiff (fun τ : UpperHalfPlane ↦ f (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine hf.congr fun z hz ↦ ?_
  simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- `G|S(τ) = τ^{−k}G(−1/τ)`. -/
def g2vS (k : ℕ) (G : ℂ → ℂ) (τ : ℂ) : ℂ := (τ ^ k)⁻¹ * G (-1 / τ)

private lemma g2v_differentiableOn_S {k : ℕ} {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (g2vS k G) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hz0 := g2v_ne_zero hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((differentiableAt_id.pow k).inv (pow_ne_zero _ hz0)).mul ?_
  refine (hG.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds
    (g2v_neg_inv_im hz))).comp z ?_
  exact (differentiableAt_const _).div differentiableAt_id hz0

/-- `G₁(τ + 2) = G₁(τ)`. -/
private lemma g2v_S_add_two {k : ℕ} {G : ℂ → ℂ}
    (hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ k * G τ)
    {τ : ℂ} (hτ : 0 < τ.im) : g2vS k G (τ + 2) = g2vS k G τ := by
  have hτ0 := g2v_ne_zero hτ
  have hτ2 : τ + 2 ≠ 0 := g2v_ne_zero (by simpa using hτ)
  have h1 : 1 - 2 * (-1 / τ) = (τ + 2) / τ := by field_simp; ring
  have e : -1 / (τ + 2) = (-1 / τ) / (1 - 2 * (-1 / τ)) := by rw [h1]; field_simp
  rw [g2vS, g2vS, e, hU _ (g2v_neg_inv_im hτ), h1, div_pow]
  field_simp

/-- `G₂(−1/τ) = τ^k G₂(τ)` with `G₂(τ) = G₁(τ + 1)`. -/
private lemma g2v_S2 {k : ℕ} (hk : Even k) {G : ℂ → ℂ}
    (hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = G τ)
    (hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ k * G τ)
    {τ : ℂ} (hτ : 0 < τ.im) : g2vS k G (-1 / τ + 1) = τ ^ k * g2vS k G (τ + 1) := by
  have hτ0 := g2v_ne_zero hτ
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  have hτ10 := g2v_ne_zero hτ1
  set w := -1 / (τ + 1) with hw
  have hwi : 0 < w.im := g2v_neg_inv_im hτ1
  have hw1 : 0 < (w + 1).im := by simpa using hwi
  have hτm : τ - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have e2 : 1 - 2 * (w + 1) = -((τ - 1) / (τ + 1)) := by rw [hw]; field_simp; ring
  have e3 : w + 1 = τ / (τ + 1) := by rw [hw]; field_simp; ring
  have e4 : -1 / τ + 1 = (τ - 1) / τ := by field_simp; ring
  have e1 : -1 / (-1 / τ + 1) = (w + 1) / (1 - 2 * (w + 1)) := by
    rw [e2, e3, e4, div_neg, neg_div]
    congr 1
    field_simp
  rw [g2vS, g2vS, e1, hU _ hw1, hT _ hwi, e2, neg_pow, ← hw,
    show -1 / τ + 1 = (τ - 1) / τ by field_simp; ring, div_pow, div_pow]
  rw [hk.neg_one_pow, one_mul]
  field_simp

/-- **Vanishing on `Γ₀(2)`.** `G` holomorphic on `Im τ > 0`, invariant in weight `k` (even) under
`τ ↦ τ + 1` and `τ ↦ τ/(1 − 2τ)`, `O(e^{−2πB Im τ})` at `∞`, with `τ^{−k}G(−1/τ)` bounded at
`∞`, and `3k < 12B`: then `G = 0`. -/
theorem eq_zero_of_gamma0Two {k : ℕ} (hk : Even k) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = G τ)
    (hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ k * G τ)
    {B : ℝ} (hdec : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖G τ‖ ≤ C * Real.exp (-(2 * π * B * τ.im)))
    (hS : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖g2vS k G τ‖ ≤ C)
    (hB : (3 * k : ℝ) < 12 * B) :
    ∀ τ : ℂ, 0 < τ.im → G τ = 0 := by
  set G₁ := g2vS k G
  set G₂ : ℂ → ℂ := fun τ ↦ G₁ (τ + 1)
  set F : ℂ → ℂ := fun τ ↦ G τ * G₁ τ * G₂ τ with hF
  have hU' : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hd₁ : DifferentiableOn ℂ G₁ {z : ℂ | 0 < z.im} := g2v_differentiableOn_S hG
  have hd₂ : DifferentiableOn ℂ G₂ {z : ℂ | 0 < z.im} := by
    refine hd₁.comp (differentiableOn_id.add_const 1) fun z hz ↦ ?_
    simpa using hz
  have hdF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := (hG.mul hd₁).mul hd₂
  have hFT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = F τ := by
    intro τ hτ
    simp only [hF, G₂]
    rw [hT _ hτ, show τ + 1 + 1 = τ + 2 by ring,
      show G₁ (τ + 2) = G₁ τ from g2v_S_add_two hU hτ]; ring
  have hFS : ∀ τ : ℂ, 0 < τ.im → F (-1 / τ) = τ ^ (3 * k) * F τ := by
    intro τ hτ
    have hτ0 := g2v_ne_zero hτ
    simp only [hF, G₂]
    have h0 : G (-1 / τ) = τ ^ k * G₁ τ := by
      simp only [G₁, g2vS]; field_simp
    have h1 : G₁ (-1 / τ) = τ ^ k * G τ := by
      simp only [G₁, g2vS]
      rw [show -1 / (-1 / τ) = τ by field_simp, div_pow, hk.neg_one_pow]
      field_simp
    rw [h0, h1, show G₁ (-1 / τ + 1) = τ ^ k * G₁ (τ + 1) from g2v_S2 hk hT hU hτ]; ring
  set Fh : UpperHalfPlane → ℂ := fun τ ↦ F τ with hFh
  have hsT : ∃ e : ℂ, Fh ∣[((3 * k : ℕ) : ℤ)] ModularGroup.T = e • Fh := by
    refine ⟨1, funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply]
    have hden : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
      simp [UpperHalfPlane.denom, ModularGroup.T]
    rw [hden, one_zpow, mul_one]
    simp only [hFh, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    rw [show ((1 : ℝ) : ℂ) + (τ : ℂ) = τ + 1 by push_cast; ring]
    exact hFT _ τ.im_pos
  have hsS : ∃ e : ℂ, Fh ∣[((3 * k : ℕ) : ℤ)] ModularGroup.S = e • Fh := by
    refine ⟨1, funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    simp only [hFh, Pi.smul_apply, smul_eq_mul, one_mul]
    have hc : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, inv_neg]
    rw [hc, hFS _ τ.im_pos, zpow_neg, zpow_natCast]
    have := g2v_ne_zero τ.im_pos
    field_simp
  have hhol : MDiff Fh := g2v_mdiff_of hdF
  have hdecF : Fh =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * B)) := by
    obtain ⟨C, Y₀, hC⟩ := hdec
    obtain ⟨C₁, Y₁, hC₁⟩ := hS
    refine IsBigO.of_bound (C * C₁ * C₁) ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (max Y₀ Y₁))] with τ hτ
    have hY : max Y₀ Y₁ ≤ (τ : ℂ).im := hτ
    have hY0 : Y₀ ≤ (τ : ℂ).im := (le_max_left _ _).trans hY
    have hY1 : Y₁ ≤ (τ : ℂ).im := (le_max_right _ _).trans hY
    have hY1' : Y₁ ≤ ((τ : ℂ) + 1).im := by simpa using hY1
    have a := hC _ hY0
    have b := hC₁ _ hY1
    have c := hC₁ _ hY1'
    have hE := Real.exp_pos (-(2 * π * B * (τ : ℂ).im))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [hFh, hF, G₂, norm_mul]
    have e : Real.exp (-(2 * π * τ.im * B)) = Real.exp (-(2 * π * B * (τ : ℂ).im)) := by
      congr 1; simp only [UpperHalfPlane.coe_im]; ring
    rw [e]
    have hC0 : 0 ≤ C * Real.exp (-(2 * π * B * (τ : ℂ).im)) := (norm_nonneg _).trans a
    have hC10 : 0 ≤ C₁ := (norm_nonneg _).trans b
    calc ‖G τ‖ * ‖G₁ τ‖ * ‖G₁ (τ + 1)‖
        ≤ (C * Real.exp (-(2 * π * B * (τ : ℂ).im))) * C₁ * C₁ := by
          gcongr
      _ = _ := by ring
  have hF0 := eq_zero_of_projInv_levelOne hhol hsS hsT hdecF (by push_cast; linarith)
  have hFz : ∀ z ∈ {z : ℂ | 0 < z.im}, (G z * G₁ z) * G₂ z = 0 := by
    intro z hz
    have := congrFun hF0 ⟨z, hz⟩
    simpa [hFh, hF] using this
  have hpc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have an : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
      AnalyticOnNhd ℂ f {z : ℂ | 0 < z.im} := fun hf ↦ hf.analyticOnNhd hU'
  -- `G₁ = 0` forces `G = 0`
  have from1 : (∀ z ∈ {z : ℂ | 0 < z.im}, G₁ z = 0) → ∀ τ : ℂ, 0 < τ.im → G τ = 0 := by
    intro h τ hτ
    have hτ' := g2v_neg_inv_im hτ
    have := h _ hτ'
    simp only [G₁, g2vS] at this
    rw [show -1 / (-1 / τ) = τ by field_simp [g2v_ne_zero hτ]] at this
    exact (mul_eq_zero.1 this).resolve_left
      (inv_ne_zero (pow_ne_zero _ (g2v_ne_zero hτ')))
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an (hG.mul hd₁)) (an hd₂) hFz hpc with
    h | h
  · rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (an hG) (an hd₁) h hpc with h' | h'
    · exact fun τ hτ ↦ h' τ hτ
    · exact from1 h'
  · refine from1 fun z hz ↦ ?_
    have hz' : 0 < (z - 1).im := by simpa using hz
    have := h _ hz'
    simpa [G₂] using this

end QSeries.Modular
