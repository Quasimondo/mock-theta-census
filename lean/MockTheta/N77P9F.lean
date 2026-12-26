module

public import MockTheta.N49F
public import QSeries.Analytic.FaddeevConeAngle
import Mathlib.Tactic

/-!
# v279 Lemma P382 (2): v16 Lemma F on every sector `|arg x| ≤ ε_max < 90°`

Notation of v16 §1–§2 and `N49F`: `Λ(w) = fadInt x w (1/2)`, `t = −2πix`, `Li₂` principal.
The sector is written as `2 ≤ κ`, `2κ‖x‖ ≤ 1`, `‖x‖ ≤ κ·Re x` (`κ = 1/cos ε_max`), and in the
form of the text with `n77_p9_kap ε_max = max 2 (1/cos ε_max)` (`n77_p9_sector`).

* `n77_p9_fad_small`: `|Λ(w) + Li₂(−e^w)/t| ≤ (20κ + 2)π|x|·e^{Re w/2}/ε` for `|Im w| ≤ π − ε`;
* `n77_p9_lemmaF_sector`: `|Λ(w) + Li₂(−e^w)/t| ≤ (10κ + 1)π·e^{Re w/2}` for `Re w ≤ 0`,
  `|Im w| ≤ π`;
* `n77_p9_lemmaP382_2` (tagged): the same for `|arg x| ≤ ε_max`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49

/-- The cone constant `κ = max(2, 1/cos ε_max)` of the sector `|arg x| ≤ ε_max`. -/
def n77_p9_kap (εm : ℝ) : ℝ := max 2 (1 / Real.cos εm)

lemma n77_p9_kap_ge (εm : ℝ) : 2 ≤ n77_p9_kap εm := le_max_left _ _

/-- The sector `|arg x| ≤ ε_max < 90°`, `|x| ≤ min(¼, ½cos ε_max)` in the form `2κ|x| ≤ 1`,
`|x| ≤ κ·Re x`. -/
lemma n77_p9_sector {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (harg : |arg x| ≤ εm)
    (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) :
    2 * n77_p9_kap εm * ‖x‖ ≤ 1 ∧ ‖x‖ ≤ n77_p9_kap εm * x.re := by
  have hpi := Real.pi_pos
  have hε0 : 0 ≤ εm := (abs_nonneg _).trans harg
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  have hca : Real.cos εm ≤ Real.cos (arg x) := by
    rw [← Real.cos_abs (arg x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) harg
  have hxn := norm_nonneg x
  have hre : ‖x‖ * Real.cos εm ≤ x.re := by
    rw [← Complex.norm_mul_cos_arg x]; exact mul_le_mul_of_nonneg_left hca hxn
  have h1 : ‖x‖ ≤ 1 / 4 := hx.trans (min_le_left _ _)
  have h2 : ‖x‖ ≤ Real.cos εm / 2 := hx.trans (min_le_right _ _)
  have hk1 : 1 / Real.cos εm ≤ n77_p9_kap εm := le_max_right _ _
  constructor
  · unfold n77_p9_kap
    rcases le_total 2 (1 / Real.cos εm) with h | h
    · rw [max_eq_right h, mul_one_div, div_mul_eq_mul_div, div_le_one hc]; linarith
    · rw [max_eq_left h]; linarith
  · have hxr : 0 ≤ x.re := le_trans (by positivity) hre
    calc ‖x‖ = ‖x‖ * Real.cos εm * (1 / Real.cos εm) := by field_simp
      _ ≤ x.re * (1 / Real.cos εm) := by gcongr
      _ ≤ x.re * n77_p9_kap εm := by gcongr
      _ = _ := mul_comm _ _

/-- **The remainder is `O(|x|)` away from the edges**, on the sector `‖x‖ ≤ κ·Re x`:
`|Λ(w) + Li₂(−e^w)/t| ≤ (20κ + 2)π|x|·e^{Re w/2}/ε` for `|Im w| ≤ π − ε`. -/
theorem n77_p9_fad_small {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : |w.im| ≤ π - ε) :
    ‖fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)‖ ≤
      (20 * κ + 2) * π * ‖x‖ * Real.exp (w.re / 2) / ε := by
  rw [n49_fad_eq hx0 (by linarith)]
  have h := norm_fadInt_sub_fadLi_le_small_sector hx0 hκ hx hcone hε hw
  rwa [show (2 * (10 * κ) + 2 : ℝ) = 20 * κ + 2 by ring] at h

lemma n77_p9_lemmaF_open {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) {w : ℂ} (hre : w.re ≤ 0) (him : |w.im| < π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      (10 * κ + 1) * π * Real.exp (w.re / 2) := by
  have hnorm : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [← n49_Li2c_eq_Li2_disc hnorm, n49_fad_eq hx0 him]
  exact norm_fadInt_sub_fadLi_le_sector hx0 hκ hx hcone him.le

/-- Lemma F on the sector `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`:
`|Λ(w) + Li₂(−e^w)/t| ≤ (10κ + 1)π·e^{Re w/2}` for `Re w ≤ 0`, `|Im w| ≤ π`. -/
theorem n77_p9_lemmaF_sector {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ)
    (hx : 2 * κ * ‖x‖ ≤ 1) (hcone : ‖x‖ ≤ κ * x.re) {w : ℂ} (hre : w.re ≤ 0) (him : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      (10 * κ + 1) * π * Real.exp (w.re / 2) := by
  rcases him.lt_or_eq with h | h
  · exact n77_p9_lemmaF_open hx0 hκ hx hcone hre h
  set ws : ℝ → ℂ := fun s ↦ (w.re : ℂ) + (s * w.im : ℝ) * I
  have hws1 : ws 1 = w := by simp [ws, Complex.re_add_im]
  have hwsc : Continuous ws := by fun_prop
  have hlimw : Tendsto ws (𝓝[<] 1) (𝓝 w) := by
    rw [← hws1]; exact hwsc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ s < 1 := by
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h2, self_mem_nhdsWithin] with s hs1 hs2 using ⟨hs1.le, hs2⟩
  have hre_s : ∀ s : ℝ, (ws s).re = w.re := fun s ↦ by simp [ws]
  have him_s : ∀ s : ℝ, (ws s).im = s * w.im := fun s ↦ by simp [ws]
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hF : ContinuousAt (fun z : ℂ ↦ fadInt x z (1 / 2)) w := by
    have hmem : (x, w) ∈ fadDom (1 / 2) := by
      refine ⟨hxr, half_lt_inv_re_sector hx0 hκ hx hcone, ?_⟩
      simp only; rw [h]; nlinarith
    have hd := (differentiableOn_fadInt (c := 1 / 2) (by norm_num) (by norm_num)).differentiableAt
      ((isOpen_fadDom _).mem_nhds hmem)
    exact hd.continuousAt.comp (f := fun z : ℂ ↦ (x, z)) (by fun_prop)
  have hLi : Tendsto (fun s ↦ V210.Li2 (-cexp (ws s))) (𝓝[<] 1) (𝓝 (V210.Li2 (-cexp w))) := by
    have hin : ∀ s, -cexp (ws s) ∈ Metric.closedBall (0 : ℂ) 1 := fun s ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_exp, hre_s]
      exact Real.exp_le_one_iff.2 hre
    have hw0 : -cexp w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [← hws1]; exact hin 1
    refine (continuousOn_Li2 _ hw0).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s ↦ hin s⟩
    exact ((continuous_exp.tendsto w).comp hlimw).neg
  have hlim : Tendsto (fun s ↦ ‖fadInt x (ws s) (1 / 2) + V210.Li2 (-cexp (ws s)) /
      (-2 * π * I * x)‖) (𝓝[<] 1)
      (𝓝 ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖) :=
    ((hF.tendsto.comp hlimw).add (hLi.div_const _)).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [hev] with s ⟨hs0, hs1⟩
  have hb := n77_p9_lemmaF_open hx0 hκ hx hcone (w := ws s) (by rw [hre_s]; exact hre) (by
    rw [him_s, abs_mul, abs_of_nonneg hs0, h]
    nlinarith)
  rwa [hre_s] at hb

/-- **v279 Lemma P382 (2)** (v16 Lemma F on `|arg x| ≤ ε_max`): for `0 ≤ ε_max < 90°`, `x ≠ 0`,
`|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)`, `Re w ≤ 0`, `|Im w| ≤ π`:
`|Λ(w) + Li₂(−e^w)/t| ≤ C₁·e^{Re w/2}` with `C₁ = (10κ + 1)π`, `κ = max(2, 1/cos ε_max)`.

Scope: `Λ(w) = fadInt x w (1/2)` as in `N49.n49_lemmaF`; the range of `|x|` is
`min(¼, ½cos ε_max)` (the text: `½cos ε_max`, larger than `¼` for `ε_max < 60°`).
[formalises: v279 Lemma P382 (2)] -/
theorem n77_p9_lemmaP382_2 {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {w : ℂ} (hre : w.re ≤ 0)
    (him : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      (10 * n77_p9_kap εm + 1) * π * Real.exp (w.re / 2) := by
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hx
  exact n77_p9_lemmaF_sector hx0 (n77_p9_kap_ge εm) h1 h2 hre him

end MockTheta.N77
