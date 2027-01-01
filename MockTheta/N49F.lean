module

public import MockTheta.N49Li2
public import QSeries.Analytic.FaddeevCone
import Mathlib.Tactic

/-!
# v16 Lemma F on the whole sector `|arg x| ≤ 60°`

Notation of v16 §1–§2: `Λ(w) = log Φ_b(w/(2πb))` is Faddeev's integral
`∫ e^{−iwσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ`, here over the line `Im σ = ½`
(`QSeries.Analytic.fadInt x w (1/2)`; the text takes `ℝ + i0` and moves to `Im σ = ½` in its
proof), `t = −2πix`, and `Li₂` is the principal dilogarithm (`V210.Li2` on the closed unit disc,
`V189.Li2c` on `ℂ`).

* `n49_lemmaF` (Lemma F): for `0 < |x| ≤ ¼`, `|arg x| ≤ 60°`, `Re w ≤ 0`, `|Im w| ≤ π`:
  `|Λ(w) + Li₂(−e^w)/t| ≤ 21π·e^{Re w/2}` (real `x` with `5π`: `N47.n47_lemmaF`);
* `n49_fad_small`: for `|Im w| ≤ π − ε` and every `Re w`,
  `|Λ(w) + Li₂(−e^w)/t| ≤ 42π|x|·e^{Re w/2}/ε` (the first step of Lemma S of v16, used for
  Lemma B (ii) of v19);
* `n49_Li2c_eq_Li2_disc`: `Li2c = V210.Li2` on the whole closed unit disc.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N49

open MockTheta.V189 MockTheta.N47

/-- `|arg x| ≤ 60°` gives `‖x‖ ≤ 2·Re x`. -/
lemma n49_cone_of_arg {x : ℂ} (h : |arg x| ≤ π / 3) : ‖x‖ ≤ 2 * x.re := by
  have hc : 1 / 2 ≤ Real.cos (arg x) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  have e := Complex.norm_mul_cos_arg x
  nlinarith [norm_nonneg x]

lemma n49_re_pos {x : ℂ} (hx0 : x ≠ 0) (hcone : ‖x‖ ≤ 2 * x.re) : 0 < x.re := by
  have := norm_pos_iff.2 hx0; linarith

/-- `Li2c = V210.Li2` on the closed unit disc (also at `1`). -/
lemma n49_Li2c_eq_Li2_disc {z : ℂ} (hz : ‖z‖ ≤ 1) : Li2c z = V210.Li2 z := by
  rcases eq_or_ne z 1 with h | h
  · rw [h, n49_Li2c_one]
  · exact Li2c_eq_Li2 hz h

lemma n49_Li2c_eq_fadLi {w : ℂ} (hw : |w.im| < π) : Li2c (-cexp w) = 2 * I * fadLi w := by
  rw [n47_fadLi_eq hw]; ring_nf; rw [I_sq]; ring

lemma n49_fad_eq {x w : ℂ} (hx0 : x ≠ 0) (hw : |w.im| < π) :
    fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x) =
      fadInt x w (1 / 2) - fadLi w / (π * x) := by
  rw [n49_Li2c_eq_fadLi hw]
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

/-- **The remainder is `O(|x|)` away from the edges**: for `0 < |x| ≤ ¼`, `|x| ≤ 2·Re x`,
`0 < ε`, `|Im w| ≤ π − ε` and every `Re w`,
`|Λ(w) + Li₂(−e^w)/t| ≤ 42π|x|·e^{Re w/2}/ε`. -/
theorem n49_fad_small {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : |w.im| ≤ π - ε) :
    ‖fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)‖ ≤
      42 * π * ‖x‖ * Real.exp (w.re / 2) / ε := by
  rw [n49_fad_eq hx0 (by linarith)]
  exact norm_fadInt_sub_fadLi_le_small hx0 hx hcone hε hw

lemma n49_lemmaF_open {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : w.re ≤ 0) (him : |w.im| < π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      21 * π * Real.exp (w.re / 2) := by
  have hnorm : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [← n49_Li2c_eq_Li2_disc hnorm, n49_fad_eq hx0 him]
  exact norm_fadInt_sub_fadLi_le_cone hx0 hx hcone him.le

/-- Lemma F with `‖x‖ ≤ 2·Re x` in place of `|arg x| ≤ 60°`. -/
theorem n49_lemmaF_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : w.re ≤ 0) (him : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      21 * π * Real.exp (w.re / 2) := by
  rcases him.lt_or_eq with h | h
  · exact n49_lemmaF_open hx0 hx hcone hre h
  -- the edge `|Im w| = π`: a limit along `w_s = Re w + s·i·Im w`, `s → 1⁻`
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
  have hxr := n49_re_pos hx0 hcone
  have hF : ContinuousAt (fun z : ℂ ↦ fadInt x z (1 / 2)) w := by
    have hmem : (x, w) ∈ fadDom (1 / 2) := by
      refine ⟨hxr, half_lt_inv_re_cone hx0 hx hcone, ?_⟩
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
  have hb := n49_lemmaF_open hx0 hx hcone (w := ws s) (by rw [hre_s]; exact hre) (by
    rw [him_s, abs_mul, abs_of_nonneg hs0, h]
    nlinarith)
  rwa [hre_s] at hb

/-- **Lemma F** of v16: for `0 < |x| ≤ ¼` with `|arg x| ≤ 60°`, `Re w ≤ 0` and `|Im w| ≤ π`,
`|Λ(w) + Li₂(−e^w)/t| ≤ C₁·e^{Re w/2}` with `C₁ = 21π`, `t = −2πix`.

Scope: the whole sector of the text (`x ≠ 0`); `Λ(w) = fadInt x w (1/2)`, Faddeev's integral over
`Im σ = ½` (the line to which the text's proof moves the contour `ℝ + i0`), `Li₂ = V210.Li2`
(principal on the closed disc). The constant `C₁ = 21π` is explicit and uniform in `x` (v26 §4
measures the best constant as `0.511`).
[formalises: v16 Lemma F] -/
theorem n49_lemmaF {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    {w : ℂ} (hre : w.re ≤ 0) (him : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      21 * π * Real.exp (w.re / 2) :=
  n49_lemmaF_cone hx0 hx (n49_cone_of_arg harg) hre him

end MockTheta.N49
