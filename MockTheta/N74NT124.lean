module

public import MockTheta.N74NAB
public import MockTheta.N74MT124
public import MockTheta.N74DM23
import Mathlib.Tactic

/-!
# v121 Theorem 124 for `G′`, the whole Theorem 124, and its consequences

Step 5 of the proof of Theorem 124 of v121: on the ray `x = ρe^{i·arctan ½}`, by Lemma P95 (iv)
analytically (`n74_n_P95_iv`), `G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p)`; with the bounds of
`MockTheta.N74NH` and `MockTheta.N74NAB` (`ℋ(−1) = 0`),

  `|G(ε) − G′(ε)|·|exp(i·Cl₂/t)| ≤ 8·h^{−7C}·e^{−0.0177/h}·(1 − e^{−0.0004h})^{−2}`

(`n74_n_diff_le`; v121 has `ρ^{−C}e^{0.64/ρ}` against `e^{0.9077/ρ}`), which tends to `0`
(`n74_n_diff_tendsto`). With Theorem 124 for `G` (`n74_m_thm124_G`) this gives Theorem 124 for
`G′` (`n74_n_thm124_Gp`) and the whole theorem (`n74_n_thm124`), hence Corollary 14 and
Observation M23 (b), (c) on the ray without hypotheses.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.N65 QSeries.Analytic MockTheta.V189

/-- `|α₊| ≤ e^{0.27/h + 2B}/(1 − |p|)`, `|β₋| ≤ e^{0.27/h + 2B}/(1 − |p|)²`,
`|β₊| ≤ e^{1.6/h + 2B}/(1 − |p|)²` on the ray. -/
theorem n74_n_αβ_bounds {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) :
    let p := n74_d_p (n74_d_xr ρ)
    let h := 2 * π * ρ
    let B := n74_k_C n74_k_z * Real.log (1 / h)
    ‖n74_n_α 1 p‖ ≤ Real.exp (0.27 / h + 2 * B) * (1 - ‖p‖)⁻¹ ∧
    ‖n74_n_β (-1) p‖ ≤ Real.exp (0.27 / h + 2 * B) * (1 - ‖p‖)⁻¹ ^ 2 ∧
    ‖n74_n_β 1 p‖ ≤ Real.exp (1.6 / h + 2 * B) * (1 - ‖p‖)⁻¹ ^ 2 := by
  intro p h B
  have hp := n74_n_p_lt hρ
  have hg := hasSum_geometric_of_lt_one (norm_nonneg p) hp
  have hT := n74_n_αβT_bounds hρ hh1
  refine ⟨?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded (((hg.mul_left (Real.exp (0.27 / h + 2 * B))).div_const 1).congr_fun
      fun l ↦ rfl) (fun l ↦ (hT l).1) |>.trans (le_of_eq ?_)
    ring
  · refine tsum_of_norm_bounded ((hg.mul_left (Real.exp (0.27 / h + 2 * B))).div_const
      (1 - ‖p‖)) (fun l ↦ (hT l).2.1) |>.trans (le_of_eq ?_)
    ring
  · refine tsum_of_norm_bounded ((hg.mul_left (Real.exp (1.6 / h + 2 * B))).div_const
      (1 - ‖p‖)) (fun l ↦ (hT l).2.2) |>.trans (le_of_eq ?_)
    ring

lemma n74_n_V_le : π ^ 2 / 12 * n74_k_s ≤ 0.368 := by
  have h1 := Real.pi_lt_d4
  have h0 := Real.pi_pos
  have hs := n74_k_s_num
  have : π ^ 2 ≤ 3.1416 ^ 2 := by nlinarith
  nlinarith

lemma n74_n_V_ge : 2.94 ≤ 8 * (π ^ 2 / 12 * n74_k_s) := by
  have h1 := Real.pi_gt_d4
  have hs := n74_k_s_num
  have : 3.1415 ^ 2 ≤ π ^ 2 := by nlinarith
  nlinarith

/-- **Step 5 of Theorem 124**: `|G(ε) − G′(ε)|·|exp(i·Cl₂/t)| ≤
8·e^{2·(7C/2)·log(1/h)}·e^{−0.0177/h}·(1 − e^{−0.0004h})^{−2}` on the ray, `h = 2πρ ≤ e^{−1}`. -/
theorem n74_n_diff_le {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) :
    ‖(n74_d_G ε (n74_d_p (n74_d_xr ρ)) - n74_d_Gp ε (n74_d_p (n74_d_xr ρ))) *
      n74_d_eC (n74_d_xr ρ)‖ ≤
      8 * (Real.exp (2 * (7 / 2 * n74_k_C n74_k_z) * Real.log (1 / (2 * π * ρ))) *
        Real.exp (-(0.0177 / (2 * π * ρ))) *
          ((1 - Real.exp (-(0.0004 * (2 * π * ρ))))⁻¹) ^ 2) := by
  have hpi := Real.pi_pos
  set p := n74_d_p (n74_d_xr ρ)
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  set B := n74_k_C n74_k_z * Real.log (1 / h)
  set V := π ^ 2 / 12 * n74_k_s
  have hp := n74_n_p_lt hρ
  have hp0 := n74_n_p_ne ρ
  set u := (1 - ‖p‖)⁻¹
  set q₀ := Real.exp (-(0.0004 * h))
  set U := (1 - q₀)⁻¹
  have hq₀ : q₀ < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hpq : ‖p‖ ≤ q₀ := by
    rw [n74_m_p_norm_xr, Real.exp_le_exp, neg_le_neg_iff]
    have := n74_k_s_num
    rw [hh]; nlinarith
  have hu1 : 1 ≤ u := by
    rw [one_le_inv₀ (by linarith)]; linarith [norm_nonneg p]
  have huU : u ≤ U := inv_anti₀ (by linarith) (by linarith)
  have hu2 : u ≤ U ^ 2 := huU.trans (by nlinarith)
  have hu22 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) huU 2
  have heC := n74_m_eC_le hρ
  have heC0 := norm_nonneg (n74_d_eC (n74_d_xr ρ))
  have hE7 : Real.exp (2 * (7 / 2 * n74_k_C n74_k_z) * Real.log (1 / h)) = Real.exp (7 * B) := by
    congr 1; simp only [B]; ring
  rw [hE7]
  -- one product `‖α or β‖·‖ℋ‖·‖eC‖`
  have key : ∀ {J₀ W uu a b : ℝ}, J₀ + W - 0.9033 ≤ -0.0177 → 0 ≤ uu → uu ≤ U ^ 2 →
      0 ≤ a → a ≤ Real.exp (J₀ / h + 2 * B) * uu → 0 ≤ b → b ≤ 4 * Real.exp (W / h + 5 * B) →
      a * b * ‖n74_d_eC (n74_d_xr ρ)‖ ≤
        4 * (Real.exp (7 * B) * Real.exp (-(0.0177 / h)) * U ^ 2) := by
    intro J₀ W uu a b hJ huu huuU ha hab hb hbb
    have hex : Real.exp (J₀ / h + 2 * B) * Real.exp (W / h + 5 * B) * Real.exp (-(0.9033 / h)) ≤
        Real.exp (7 * B) * Real.exp (-(0.0177 / h)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have : (J₀ + W - 0.9033) / h ≤ -0.0177 / h := div_le_div_of_nonneg_right hJ hh0.le
      have e : J₀ / h + 2 * B + (W / h + 5 * B) + -(0.9033 / h) =
          (J₀ + W - 0.9033) / h + 7 * B := by
        field_simp; ring
      rw [e]; linarith [neg_div h (0.0177 : ℝ)]
    calc a * b * ‖n74_d_eC (n74_d_xr ρ)‖
        ≤ (Real.exp (J₀ / h + 2 * B) * uu) * (4 * Real.exp (W / h + 5 * B)) *
          Real.exp (-(0.9033 / h)) := by gcongr
      _ = 4 * uu * (Real.exp (J₀ / h + 2 * B) * Real.exp (W / h + 5 * B) *
          Real.exp (-(0.9033 / h))) := by ring
      _ ≤ 4 * U ^ 2 * (Real.exp (7 * B) * Real.exp (-(0.0177 / h))) := by gcongr
      _ = _ := by ring
  have hV1 : V ≤ 0.368 := n74_n_V_le
  have hV2 : 2.94 ≤ 8 * V := n74_n_V_ge
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨hH1, hHi, hHni⟩ := n74_n_H_bounds hρ hh1
  obtain ⟨hα, hβm, hβp⟩ := n74_n_αβ_bounds hρ hh1
  rw [n74_n_P95_iv hε hp0 hp]
  have hn := fun (z : ℂ) ↦ norm_nonneg z
  rcases hε with rfl | rfl
  · -- `ε = 1`
    have h1 := key (J₀ := 0.27) (W := V) (by linarith) (by linarith) hu2 (hn _) hα (hn _) hH1
    have h2 := key (J₀ := 1.6) (W := -(8 * V)) (by linarith) (by positivity) hu22 (hn _) hβp
      (hn _) (by rw [neg_div]; exact hHi)
    calc ‖(n74_n_α 1 p * n74_n_H p 1 + n74_n_β 1 p * n74_n_H p (1 / p)) *
          n74_d_eC (n74_d_xr ρ)‖
        ≤ ‖n74_n_α 1 p‖ * ‖n74_n_H p 1‖ * ‖n74_d_eC (n74_d_xr ρ)‖ +
          ‖n74_n_β 1 p‖ * ‖n74_n_H p (1 / p)‖ * ‖n74_d_eC (n74_d_xr ρ)‖ := by
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) heC0).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul]; ring
      _ ≤ _ := by linarith
  · -- `ε = −1`: `ℋ(−1) = 0`
    have h2 := key (J₀ := 0.27) (W := V) (by linarith) (by positivity) hu22 (hn _) hβm (hn _)
      hHni
    rw [n74_n_H_neg_one hp0 hp, mul_zero, zero_add, norm_mul, norm_mul]
    have : 0 ≤ Real.exp (7 * B) * Real.exp (-(0.0177 / h)) * U ^ 2 := by positivity
    linarith

/-- `(G(ε) − G′(ε))·exp(i·Cl₂/t) → 0` on the ray. -/
theorem n74_n_diff_tendsto {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ (n74_d_G ε (n74_d_p (n74_d_xr ρ)) - n74_d_Gp ε (n74_d_p (n74_d_xr ρ))) *
      n74_d_eC (n74_d_xr ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hb⟩ := n74_m_bulk_small (7 / 2 * n74_k_C n74_k_z) (by positivity : 0 < η / 8)
  refine ⟨min δ (Real.exp (-1) / (2 * π)), by positivity, fun ρ hρ hρd ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hρd
  have hρ1 : ρ < δ := hρd.trans_le (min_le_left _ _)
  have hρ2 : ρ < Real.exp (-1) / (2 * π) := hρd.trans_le (min_le_right _ _)
  have hh1 : 2 * π * ρ ≤ Real.exp (-1) := by
    rw [lt_div_iff₀ (by positivity)] at hρ2; linarith
  rw [dist_zero_right]
  have := n74_n_diff_le hρ0 hh1 hε
  have := hb ρ hρ0 hρ1
  linarith

/-- **v121 Theorem 124 for `G′`**: on the ray `arg x = arctan ½`, for `ε = ±1`,
`G′(ε)·exp(i·Cl₂/t) → 𝔄_ε` as `x → 0`. -/
theorem n74_n_thm124_Gp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_Gp ε (n74_d_p (n74_d_xr ρ)) * n74_d_eC (n74_d_xr ρ))
      (𝓝[>] 0) (𝓝 (n74_d_A ε)) := by
  have h := (n74_m_thm124_G hε).sub (n74_n_diff_tendsto hε)
  rw [sub_zero] at h
  exact h.congr fun ρ ↦ by ring

/-- **v121 Theorem 124.** Let `x → 0` on the ray `arg x = arctan ½` and `ε = ±1`. Then
`G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1))` and `G′(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1))`, i.e.
`G(ε)·exp(i·Cl₂/t) → 𝔄_ε` and `G′(ε)·exp(i·Cl₂/t) → 𝔄_ε`.

Scope: `x = ρ·e^{i·arctan ½}` (`n74_d_xr`), `ρ → 0⁺`, `p = −e^{πix}`, `t = −2πix`, `G`, `G′` as in
v113–v121 (`n74_d_G`, `n74_d_Gp`), `𝔄_ε = n74_d_A ε`; the statement is `n74_d_thm124`. No
hypotheses: Corollary 13, Lemma P102 (i), (ii), Lemma P103 and Lemma P95 (iii), (iv) enter as the
Lean theorems `n74_f_cor13`, `n74_k_P102_i`, `n74_m_P102_ii`, `n74_k_P103`, `n65e_F_sub_Ft` and
`n74_n_P95_iv` (P95 (iv) proved here as an identity of analytic functions, with Lemma P96 (ii)
in the form `QSeries.Analytic.pochPow_hasSum`). In Step 5 the terms of `α_ε`, `β_ε` carry the
factor `|p|^l`, which replaces the tail estimate for `a ≥ 6`. The moduli `|𝔄_±|` are not computed.
[formalises: v121 Theorem 124] -/
theorem n74_n_thm124 : n74_d_thm124 := fun _ hε ↦ ⟨n74_m_thm124_G hε, n74_n_thm124_Gp hε⟩

/-- **v121 Corollary 14 (the growth statement).** The functions `S₊ = G(1)`, `S₋ = −G(−1)`,
`G′(1)`, `G′(−1)` of `p` on the unit disc do not have modular growth at the cusp `p = −1`.

Scope: as `n74_d_cor14` (modular growth in the variable `x`, `p = −e^{πix}`; the exponent `2` in
place of `11π²/60` on the radius for `G′`), with Theorem 124 proved (`n74_n_thm124`). Not
formalised: the conclusion about the classes of functions, which needs the Lemma of v28.
[formalises: v121 Corollary 14 (the growth statement)] -/
theorem n74_n_cor14 :
    ¬ n74_d_modGrowth (fun x ↦ n74_d_G 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ -n74_d_G (-1) (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp 1 (n74_d_p x)) ∧
    ¬ n74_d_modGrowth (fun x ↦ n74_d_Gp (-1) (n74_d_p x)) :=
  n74_d_cor14 n74_n_thm124

/-- **v116 Observation M23 (b), (c) on the ray `α = 1.107` with `o(1)`.** On the ray
`arg x = arctan ½` (`α = arctan 2`, `σ = −1`), for `ε = ±1`:
`G′(ε)/(𝔄_ε·(1 + p₀)/2·exp(−i·Cl₂/T)) → 1` and `G(ε)/(𝔄_ε·exp(−i·Cl₂/T)) → 1`.

Scope: as `n74_d_M23bc` (`T = t = −2πix`, `p₀ = e^{πix}`), with Theorem 124 proved
(`n74_n_thm124`); the error is `o(1)`, not the measured `O(t)`; the other rays and the numerical
tables are not formalised.
[formalises: v116 Observation M23 (b and c on the ray α = 1.107 with o(1))] -/
theorem n74_n_M23bc {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun ρ : ℝ ↦ n74_d_Gp ε (n74_d_p (n74_d_xr ρ)) /
      (n74_d_A ε * ((1 + cexp (π * I * n74_d_xr ρ)) / 2) * n74_d_fC (n74_d_xr ρ)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ : ℝ ↦ n74_d_G ε (n74_d_p (n74_d_xr ρ)) /
      (n74_d_A ε * n74_d_fC (n74_d_xr ρ))) (𝓝[>] 0) (𝓝 1) :=
  n74_d_M23bc n74_n_thm124 hε

end MockTheta.N74
