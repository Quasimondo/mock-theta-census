module

public import MockTheta.N77L9NAB
public import MockTheta.N77L9MT124
public import MockTheta.N74DM23
import Mathlib.Tactic

/-!
# v121 Theorem 124 for `G′` on the ray `α = 9/10`

A copy of the first part of `MockTheta.N74NT124` for the ray `x = ρe^{iε}`, `ε = π/2 − 9/10`. By
Lemma P95 (iv) analytically (`n74_n_P95_iv`), `G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p)`; with the
bounds of `MockTheta.N77L9NH` and `MockTheta.N77L9NAB` (`ℋ(−1) = 0`),

  `|G(ε) − G′(ε)|·|exp(i·Cl₂/t)| ≤ 8·h^{−7C}·e^{−0.0098/h}·(1 − e^{−0.0001h})^{−2}`

(`n77_l9_n_diff_le`; here `J₁ + V ≤ 0.7813` and `J₂ − 8V ≤ −2.08` against `Cl₂·sin(9/10) ≥ 0.7911`),
which tends to `0` (`n77_l9_n_diff_tendsto`). With Theorem 124 for `G` on this ray
(`n77_l9_m_thm124_G`) this gives Theorem 124 for `G′` there (`n77_l9_n_thm124_Gp`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V118C MockTheta.N65 QSeries.Analytic MockTheta.V189

/-- `|α₊| ≤ e^{0.27/h + 2B}/(1 − |p|)`, `|β₋| ≤ e^{0.27/h + 2B}/(1 − |p|)²`,
`|β₊| ≤ e^{2/h + 2B}/(1 − |p|)²` on the ray. -/
theorem n77_l9_n_ab_bounds {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) :
    let p := n74_d_p (n77_l9_xr ρ)
    let h := 2 * π * ρ
    let B := n74_k_C n77_l9_k_z * Real.log (1 / h)
    ‖n74_n_α 1 p‖ ≤ Real.exp (0.27 / h + 2 * B) * (1 - ‖p‖)⁻¹ ∧
    ‖n74_n_β (-1) p‖ ≤ Real.exp (0.27 / h + 2 * B) * (1 - ‖p‖)⁻¹ ^ 2 ∧
    ‖n74_n_β 1 p‖ ≤ Real.exp (2 / h + 2 * B) * (1 - ‖p‖)⁻¹ ^ 2 := by
  intro p h B
  have hp := n77_l9_n_p_lt hρ
  have hg := hasSum_geometric_of_lt_one (norm_nonneg p) hp
  have hT := n77_l9_n_abT_bounds hρ hh1
  refine ⟨?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded (((hg.mul_left (Real.exp (0.27 / h + 2 * B))).div_const 1).congr_fun
      fun l ↦ rfl) (fun l ↦ (hT l).1) |>.trans (le_of_eq ?_)
    ring
  · refine tsum_of_norm_bounded ((hg.mul_left (Real.exp (0.27 / h + 2 * B))).div_const
      (1 - ‖p‖)) (fun l ↦ (hT l).2.1) |>.trans (le_of_eq ?_)
    ring
  · refine tsum_of_norm_bounded ((hg.mul_left (Real.exp (2 / h + 2 * B))).div_const
      (1 - ‖p‖)) (fun l ↦ (hT l).2.2) |>.trans (le_of_eq ?_)
    ring

lemma n77_l9_n_V_le : π ^ 2 / 12 * n77_l9_k_s ≤ 0.5113 := by
  have h1 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  have hs := n77_l9_k_s_tight
  have hs0 := n77_l9_k_s_pos
  have : π ^ 2 ≤ 3.1416 ^ 2 := by nlinarith
  nlinarith

lemma n77_l9_n_V_ge : 4.08 ≤ 8 * (π ^ 2 / 12 * n77_l9_k_s) := by
  have h1 := Real.pi_gt_d4
  have hs := n77_l9_k_s_num
  have : 3.1415 ^ 2 ≤ π ^ 2 := by nlinarith
  nlinarith

/-- **Step 5 of Theorem 124**: `|G(ε) − G′(ε)|·|exp(i·Cl₂/t)| ≤
8·e^{2·(7C/2)·log(1/h)}·e^{−0.0098/h}·(1 − e^{−0.0001h})^{−2}` on the ray, `h = 2πρ ≤ e^{−1}`. -/
theorem n77_l9_n_diff_le {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ‖(n74_d_G ε (n74_d_p (n77_l9_xr ρ)) - n74_d_Gp ε (n74_d_p (n77_l9_xr ρ))) *
      n74_d_eC (n77_l9_xr ρ)‖ ≤
      8 * (Real.exp (2 * (7 / 2 * n74_k_C n77_l9_k_z) * Real.log (1 / (2 * π * ρ))) *
        Real.exp (-(0.0098 / (2 * π * ρ))) *
          ((1 - Real.exp (-(0.0001 * (2 * π * ρ))))⁻¹) ^ 2) := by
  have hpi := Real.pi_pos
  set p := n74_d_p (n77_l9_xr ρ)
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  set B := n74_k_C n77_l9_k_z * Real.log (1 / h)
  set V := π ^ 2 / 12 * n77_l9_k_s
  have hp := n77_l9_n_p_lt hρ
  have hp0 := n77_l9_n_p_ne ρ
  set u := (1 - ‖p‖)⁻¹
  set q₀ := Real.exp (-(0.0001 * h))
  set U := (1 - q₀)⁻¹
  have hq₀ : q₀ < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hpq : ‖p‖ ≤ q₀ := by
    rw [n77_l9_m_p_norm_xr, Real.exp_le_exp, neg_le_neg_iff]
    have := n77_l9_k_s_num
    rw [hh]; nlinarith
  have hu1 : 1 ≤ u := by
    rw [one_le_inv₀ (by linarith)]; linarith [norm_nonneg p]
  have huU : u ≤ U := inv_anti₀ (by linarith) (by linarith)
  have hu2 : u ≤ U ^ 2 := huU.trans (by nlinarith)
  have hu22 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) huU 2
  have heC := n77_l9_m_eC_le hρ
  have heC0 := norm_nonneg (n74_d_eC (n77_l9_xr ρ))
  have hE7 : Real.exp (2 * (7 / 2 * n74_k_C n77_l9_k_z) * Real.log (1 / h)) = Real.exp (7 * B) := by
    congr 1; simp only [B]; ring
  rw [hE7]
  -- one product `‖α or β‖·‖ℋ‖·‖eC‖`
  have key : ∀ {J₀ W uu a b : ℝ}, J₀ + W - 0.7911 ≤ -0.0098 → 0 ≤ uu → uu ≤ U ^ 2 →
      0 ≤ a → a ≤ Real.exp (J₀ / h + 2 * B) * uu → 0 ≤ b → b ≤ 4 * Real.exp (W / h + 5 * B) →
      a * b * ‖n74_d_eC (n77_l9_xr ρ)‖ ≤
        4 * (Real.exp (7 * B) * Real.exp (-(0.0098 / h)) * U ^ 2) := by
    intro J₀ W uu a b hJ huu huuU ha hab hb hbb
    have hex : Real.exp (J₀ / h + 2 * B) * Real.exp (W / h + 5 * B) * Real.exp (-(0.7911 / h)) ≤
        Real.exp (7 * B) * Real.exp (-(0.0098 / h)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have : (J₀ + W - 0.7911) / h ≤ -0.0098 / h := div_le_div_of_nonneg_right hJ hh0.le
      have e : J₀ / h + 2 * B + (W / h + 5 * B) + -(0.7911 / h) =
          (J₀ + W - 0.7911) / h + 7 * B := by
        field_simp; ring
      rw [e]; linarith [neg_div h (0.0098 : ℝ)]
    calc a * b * ‖n74_d_eC (n77_l9_xr ρ)‖
        ≤ (Real.exp (J₀ / h + 2 * B) * uu) * (4 * Real.exp (W / h + 5 * B)) *
          Real.exp (-(0.7911 / h)) := by gcongr
      _ = 4 * uu * (Real.exp (J₀ / h + 2 * B) * Real.exp (W / h + 5 * B) *
          Real.exp (-(0.7911 / h))) := by ring
      _ ≤ 4 * U ^ 2 * (Real.exp (7 * B) * Real.exp (-(0.0098 / h))) := by gcongr
      _ = _ := by ring
  have hV1 : V ≤ 0.5113 := n77_l9_n_V_le
  have hV2 : 4.08 ≤ 8 * V := n77_l9_n_V_ge
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨hH1, hHi, hHni⟩ := n77_l9_n_H_bounds hρ hh1
  obtain ⟨hα, hβm, hβp⟩ := n77_l9_n_ab_bounds hρ hh1
  rw [n74_n_P95_iv hε hp0 hp]
  have hn := fun (z : ℂ) ↦ norm_nonneg z
  rcases hε with rfl | rfl
  · -- `ε = 1`
    have h1 := key (J₀ := 0.27) (W := V) (by linarith) (by linarith) hu2 (hn _) hα (hn _) hH1
    have h2 := key (J₀ := 2) (W := -(8 * V)) (by linarith) (by positivity) hu22 (hn _) hβp
      (hn _) (by rw [neg_div]; exact hHi)
    calc ‖(n74_n_α 1 p * n74_n_H p 1 + n74_n_β 1 p * n74_n_H p (1 / p)) *
          n74_d_eC (n77_l9_xr ρ)‖
        ≤ ‖n74_n_α 1 p‖ * ‖n74_n_H p 1‖ * ‖n74_d_eC (n77_l9_xr ρ)‖ +
          ‖n74_n_β 1 p‖ * ‖n74_n_H p (1 / p)‖ * ‖n74_d_eC (n77_l9_xr ρ)‖ := by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) heC0).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul]; ring
      _ ≤ _ := by linarith
  · -- `ε = −1`: `ℋ(−1) = 0`
    have h2 := key (J₀ := 0.27) (W := V) (by linarith) (by positivity) hu22 (hn _) hβm (hn _)
      hHni
    rw [n77_l9_n_H_neg_one hp0 hp, mul_zero, zero_add, norm_mul, norm_mul]
    have : 0 ≤ Real.exp (7 * B) * Real.exp (-(0.0098 / h)) * U ^ 2 := by positivity
    linarith

/-- `(G(ε) − G′(ε))·exp(i·Cl₂/t) → 0` on the ray. -/
theorem n77_l9_n_diff_tendsto {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ (n74_d_G ε (n74_d_p (n77_l9_xr ρ)) - n74_d_Gp ε (n74_d_p (n77_l9_xr ρ))) *
      n74_d_eC (n77_l9_xr ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hb⟩ := n77_l9_m_bulk_small (7 / 2 * n74_k_C n77_l9_k_z) (by positivity : 0 < η / 8)
  refine ⟨min δ (Real.exp (-1) / (2 * π)), by positivity, fun ρ hρ hρd ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hρd
  have hρ1 : ρ < δ := hρd.trans_le (min_le_left _ _)
  have hρ2 : ρ < Real.exp (-1) / (2 * π) := hρd.trans_le (min_le_right _ _)
  have hh1 : 2 * π * ρ ≤ Real.exp (-1) := by
    rw [lt_div_iff₀ (by positivity)] at hρ2; linarith
  rw [dist_zero_right]
  have := n77_l9_n_diff_le hρ0 hh1 hε
  have := hb ρ hρ0 hρ1
  linarith

/-- **v121 Theorem 124 for `G′`**: on the ray `arg x = π/2 − 9/10`, for `ε = ±1`,
`G′(ε)·exp(i·Cl₂/t) → 𝔄_ε` as `x → 0`. -/
theorem n77_l9_n_thm124_Gp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_Gp ε (n74_d_p (n77_l9_xr ρ)) * n74_d_eC (n77_l9_xr ρ))
      (𝓝[>] 0) (𝓝 (n74_d_A ε)) := by
  have h := (n77_l9_m_thm124_G hε).sub (n77_l9_n_diff_tendsto hε)
  rw [sub_zero] at h
  exact h.congr fun ρ ↦ by ring

end MockTheta.N77

end
