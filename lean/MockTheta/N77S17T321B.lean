module

public import MockTheta.N77S17T321
import Mathlib.Tactic

/-!
# v281 Theorem 321 (whole): `G(±1)` and the two-regime law of `G′(±1)` on `[6°, 90°)`

Part (1) (`n77_s17_T321_1`) written as `G(ε) = 𝔄_ε exp(−i·Cl₂/t)(1 + u)` with `|u| ≤ K|t|`, and
part (2): `G′ = G − α_εℋ(ε) − β_εℋ(ε/p)` (v114 Lemma P95 (iv)) with Theorem 318 (2a), (2b) at
`k = 2` (`n77_r9_minus_k2`, `n77_r9_plus_k2`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic MockTheta.N74 MockTheta.V118C MockTheta.V189

lemma n77_s17_p_pk (x : ℂ) : n74_d_p x = n77_r9_pk (n74_d_t x) := by
  rw [n74_d_p, n77_r9_pk, n74_d_t]; congr 2; ring

lemma n77_s17_t_re (x : ℂ) : (n74_d_t x).re = 2 * π * x.im := by
  simp [n74_d_t]

lemma n77_s17_im_pos {x : ℂ} (hx0 : x ≠ 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h1 : ε₀ ≤ arg x)
    (h2 : arg x < π) : 0 < x.im := by
  have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi (hε₀.trans_le h1) h2
  rw [Complex.sin_arg] at hs
  exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hx0)).1 hs

/-- Theorem 321 (1) in the multiplicative form `G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + u)`,
`|u| ≤ K|t|`. -/
theorem n77_s17_T321_1m {ε₀ εm : ℝ} (hε₀ : π / 30 ≤ ε₀) (hεm : εm < π / 2) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∃ u : ℂ, ‖u‖ ≤ K * ‖n74_d_t x‖ ∧
        n74_d_G ε (n74_d_p x) = n74_d_A ε * n74_d_fC x * (1 + u) := by
  obtain ⟨K, r₀, hK, hr₀, h⟩ := n77_s17_T321_1 hε₀ hεm hε
  have hA := n74_d_A_ne hε
  have hAn : 0 < ‖n74_d_A ε‖ := norm_pos_iff.2 hA
  refine ⟨K / ‖n74_d_A ε‖, r₀, by positivity, hr₀, fun x hx0 h1 h2 hx ↦ ?_⟩
  refine ⟨(n74_d_G ε (n74_d_p x) * n74_d_eC x - n74_d_A ε) / n74_d_A ε, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hAn]
    calc _ ≤ K * ‖n74_d_t x‖ := h x hx0 h1 h2 hx
      _ = _ := by field_simp
  · have hfe := n74_m_fC_eC x
    field_simp
    linear_combination (-(n74_d_G ε (n74_d_p x))) * hfe

/-- Theorem 321 (2), the `G′(−1)` law from part (1). -/
theorem n77_s17_T321_2m :
    ∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ x : ℂ, 0 < x.im →
      n74_d_Gp (-1) (n74_d_p x) = n74_d_G (-1) (n74_d_p x) +
        4 * cexp (π ^ 2 / (12 * n74_d_t x)) * g (n74_d_t x) := by
  obtain ⟨g0, hg0, he⟩ := n77_r9_minus_k2
  refine ⟨g0, hg0, fun x him ↦ ?_⟩
  have hre : 0 < (n74_d_t x).re := by rw [n77_s17_t_re]; positivity
  have hE := he _ hre
  rw [← n77_s17_p_pk] at hE
  have hp := n77_s17_p_lt him
  have hp0 : n74_d_p x ≠ 0 := n77_gg_p_ne _
  have hP := n74_n_P95_iv (ε := -1) (Or.inr rfl) hp0 hp
  rw [n74_n_H_neg_one hp0 hp, mul_zero, zero_add] at hP
  rw [← hE]; linear_combination -hP

/-- Theorem 321 (2), the `G′(+1)` law from part (1). -/
theorem n77_s17_T321_2p :
    ∃ g : ℂ → ℂ, OnePlusO g ∧ ∀ x : ℂ, 0 < x.im →
      n74_d_Gp 1 (n74_d_p x) = n74_d_G 1 (n74_d_p x) +
        -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * n74_d_t x)) ^ (1 / 2 : ℂ) *
          cexp (5 * π ^ 2 / (84 * n74_d_t x)) * g (n74_d_t x) := by
  obtain ⟨g0, hg0, he⟩ := n77_r9_plus_k2
  refine ⟨g0, hg0, fun x him ↦ ?_⟩
  have hre : 0 < (n74_d_t x).re := by rw [n77_s17_t_re]; positivity
  have hE := he _ hre
  rw [← n77_s17_p_pk] at hE
  have hp := n77_s17_p_lt him
  have hp0 : n74_d_p x ≠ 0 := n77_gg_p_ne _
  have hP := n74_n_P95_iv (ε := 1) (Or.inl rfl) hp0 hp
  rw [← hE]; linear_combination -hP

/-- **v281 Theorem 321.** Let `π/30 ≤ ε₀` (`6°`) and `ε_max < π/2`; write `t = −2πix`,
`p = −e^{πix}` (`k = 2`), `𝔄_±` (`n74_d_A`) and `exp(−i·Cl₂/t)` (`n74_d_fC`).
(1) For `ε = ±1` there are `K`, `r₀` such that for `ε₀ ≤ arg x ≤ ε_max`, `0 < |x| ≤ r₀`,
`G(ε) = 𝔄_ε exp(−i·Cl₂/t)(1 + u)` with `|u| ≤ K|t|`.
(2) There are `g₋`, `g₊` with `g(t) = 1 + O(|t|)` uniformly on every sector `κ|t| ≤ Re t`
(`OnePlusO`) such that, with the same `u` as in (1),
`G′(−1) = 𝔄₋ exp(−i·Cl₂/t)(1 + u) + 4 e^{π²/(12t)} g₋(t)` and
`G′(+1) = 𝔄₊ exp(−i·Cl₂/t)(1 + u) − 4√(2π/(7t)) sin(3π/7) e^{5π²/(84t)} g₊(t)`
(principal square root); on `ε₀ ≤ arg x` one has `Re t ≥ sin ε₀·|t|`.

Scope: the head of the proof uses `R = ⌊0.01/|t|⌋` in place of the text's `⌈4 log₂(1/ρ)⌉`
(for which Theorem 319 (2) would need `C₀ ≈ 5.77`, not `C₀ = 5`); the middle region uses
Lemma P389 (3a), (3b) up to `rh ≤ a₁(ε)` and the bulk Lemma P390, both formalised.
[formalises: v281 Theorem 321] -/
theorem n77_s17_T321 {ε₀ εm : ℝ} (hε₀ : π / 30 ≤ ε₀) (hεm : εm < π / 2) :
    (∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
        ∃ u : ℂ, ‖u‖ ≤ K * ‖n74_d_t x‖ ∧
          n74_d_G ε (n74_d_p x) = n74_d_A ε * n74_d_fC x * (1 + u)) ∧
    (∃ gm gp : ℂ → ℂ, OnePlusO gm ∧ OnePlusO gp ∧ ∃ K r₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧
      ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
        (∃ u : ℂ, ‖u‖ ≤ K * ‖n74_d_t x‖ ∧
          n74_d_Gp (-1) (n74_d_p x) = n74_d_A (-1) * n74_d_fC x * (1 + u) +
            4 * cexp (π ^ 2 / (12 * n74_d_t x)) * gm (n74_d_t x)) ∧
        (∃ u : ℂ, ‖u‖ ≤ K * ‖n74_d_t x‖ ∧
          n74_d_Gp 1 (n74_d_p x) = n74_d_A 1 * n74_d_fC x * (1 + u) +
            -4 * (Real.sin (3 * π / 7) : ℂ) * (2 * π / (7 * n74_d_t x)) ^ (1 / 2 : ℂ) *
              cexp (5 * π ^ 2 / (84 * n74_d_t x)) * gp (n74_d_t x))) := by
  have hpi := Real.pi_pos
  refine ⟨fun ε hε ↦ n77_s17_T321_1m hε₀ hεm hε, ?_⟩
  obtain ⟨g1, hg1, hm⟩ := n77_s17_T321_2m
  obtain ⟨g2, hg2, hp⟩ := n77_s17_T321_2p
  obtain ⟨K₁, r₁, hK₁, hr₁, h₁⟩ := n77_s17_T321_1m hε₀ hεm (ε := -1) (Or.inr rfl)
  obtain ⟨K₂, r₂, hK₂, hr₂, h₂⟩ := n77_s17_T321_1m hε₀ hεm (ε := 1) (Or.inl rfl)
  have hε₀0 : 0 < ε₀ := lt_of_lt_of_le (by positivity) hε₀
  refine ⟨g1, g2, hg1, hg2, max K₁ K₂, min r₁ r₂, le_max_of_le_left hK₁, lt_min hr₁ hr₂,
    fun x hx0 h1 h2 hx ↦ ⟨?_, ?_⟩⟩
  · have him := n77_s17_im_pos hx0 hε₀0 h1 (by linarith)
    obtain ⟨u, hu, he⟩ := h₁ x hx0 h1 h2 (hx.trans (min_le_left _ _))
    refine ⟨u, hu.trans (by gcongr; exact le_max_left _ _), ?_⟩
    rw [hm x him, he]
  · have him := n77_s17_im_pos hx0 hε₀0 h1 (by linarith)
    obtain ⟨u, hu, he⟩ := h₂ x hx0 h1 h2 (hx.trans (min_le_right _ _))
    refine ⟨u, hu.trans (by gcongr; exact le_max_right _ _), ?_⟩
    rw [hp x him, he]

end MockTheta.N77
