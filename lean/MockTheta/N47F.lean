module

public import MockTheta.Clausen
public import MockTheta.LemmaP185
public import QSeries.Analytic.FaddeevLeading
import Mathlib.Tactic

/-!
# v16 Lemma F at real `x`: the leading term of `log Φ_b` up to the edge of the strip

Notation of v16 §1: for `Re x > 0`, `Λ(w) = log Φ_b(w/(2πb))` is Faddeev's integral
`∫ e^{−iwσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ` over a horizontal line `Im σ = c` with
`0 < c < min(1, Re(1/x))` (`QSeries.Analytic.fadInt x w c`; the text takes `ℝ + i0` and moves to
`Im σ = ½` in the proof), and `t = −2πix`. `Li₂` is the principal dilogarithm, on the closed unit
disc the series `Σ zᵏ/k²` (`V210.Li2`), on `ℂ ∖ [1, ∞)` the integral `V189.Li2c`.

* `n47_fadLi_eq`: `L(w) = ∫ e^{−iwσ}/(4σ² sinh πσ) dσ` over `Im σ = ½` equals
  `−(i/2)·Li₂(−e^w)` for `|Im w| < π` (equal derivatives, `(i/2)·log(1 + e^w)`, and both tend
  to `0` as `w → −∞`);
* `n47_lemmaF` (Lemma F at real `x`): for real `0 < x ≤ ¼`, `Re w ≤ 0` and `|Im w| ≤ π`,
  `|Λ(w) + Li₂(−e^w)/t| ≤ 5π·e^{Re w/2}`, with `Λ(w) = fadInt x w (1/2)`. The constant `5π` does
  not depend on `x` (numerically the best constant is `0.347`, v16 §6).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N47

open MockTheta.V189

lemma n47_neg_exp_mem_Ud {w : ℂ} (hw : |w.im| < π) : -cexp w ∈ Uslit := by
  change 1 - -cexp w ∈ slitPlane
  rw [sub_neg_eq_add]; exact one_add_exp_mem_slitPlane hw

/-- **`L(w) = −(i/2)·Li₂(−e^w)`** for `|Im w| < π`. -/
theorem n47_fadLi_eq {w : ℂ} (hw : |w.im| < π) : fadLi w = -(I / 2) * Li2c (-cexp w) := by
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-π) π
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUc : Convex ℝ U := (convex_Ioo (-π) π).linear_preimage Complex.imLm
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < π := fun z ↦ by simp [U, abs_lt]
  set D : ℂ → ℂ := fun z ↦ fadLi z + I / 2 * Li2c (-cexp z)
  have hD : ∀ z ∈ U, HasDerivAt D 0 z := by
    intro z hz
    have hz' := (hmem z).1 hz
    have h1 := hasDerivAt_fadLi hz'
    have h2 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hz')).comp z (hasDerivAt_exp z).neg
    have hG := sinhG_one_eq_log hz'
    have hne : -cexp z ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero z)
    rw [fL_eq hne, sub_neg_eq_add] at h2
    refine (h1.add (h2.const_mul (I / 2))).congr_deriv ?_
    rw [hG]
    field_simp
    ring
  have hdiff : DifferentiableOn ℂ D U := fun z hz ↦
    (hD z hz).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv D) 0 := fun z hz ↦ (hD z hz).deriv
  have hconst : ∀ s : ℝ, D w = D s := fun s ↦
    hU.is_const_of_deriv_eq_zero hUc.isPreconnected hdiff hderiv ((hmem w).2 hw)
      ((hmem s).2 (by simpa using Real.pi_pos))
  have hE : Tendsto (fun s : ℝ ↦ -cexp s) atBot (𝓝 0) := by
    have : Tendsto (fun s : ℝ ↦ cexp s) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Complex.norm_exp] using Real.tendsto_exp_atBot
    simpa using this.neg
  have hL : Tendsto (fun s : ℝ ↦ Li2c (-cexp s)) atBot (𝓝 0) := by
    have := (hasDerivAt_Li2c zero_mem_Ud).continuousAt.tendsto.comp hE
    rwa [Li2c_zero] at this
  have hlim : Tendsto (fun s : ℝ ↦ D s) atBot (𝓝 0) := by
    have := tendsto_fadLi_atBot.add (hL.const_mul (I / 2))
    rw [mul_zero, add_zero] at this; exact this
  have h0 : D w = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hlim
  simp only [D] at h0
  linear_combination h0

/-- Lemma F in the open strip `|Im w| < π`. -/
lemma n47_lemmaF_open {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) {w : ℂ} (hre : w.re ≤ 0)
    (him : |w.im| < π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      5 * π * Real.exp (w.re / 2) := by
  have hmemU := n47_neg_exp_mem_Ud him
  have hnorm : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  have hne1 : -cexp w ≠ 1 := fun h ↦ by
    have : (1 : ℂ) - -cexp w ∈ slitPlane := hmemU
    rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl
  rw [← Li2c_eq_Li2 hnorm hne1]
  have hL : Li2c (-cexp w) = 2 * I * fadLi w := by
    rw [n47_fadLi_eq him]; ring_nf; rw [I_sq]; ring
  have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x) =
      fadInt x w (1 / 2) - fadLi w / (π * x) := by
    rw [hL]; field_simp; ring
  rw [e]
  exact norm_fadInt_sub_fadLi_le hx0 hx him.le

/-- **Lemma F** of v16 at real `x`: for real `0 < x ≤ ¼`, `Re w ≤ 0` and `|Im w| ≤ π`,
`|Λ(w) + Li₂(−e^w)/t| ≤ C₁·e^{Re w/2}` with `C₁ = 5π`, `t = −2πix`.

Scope: real `x` only (the text: `|arg x| ≤ 60°`, `|x| ≤ ¼`); `Λ(w) = fadInt x w (1/2)`,
Faddeev's integral over `Im σ = ½` (the text's contour after its shift), and
`Li₂ = V210.Li2`. The constant `C₁ = 5π` is explicit and uniform in `x`.
[formalises: v16 Lemma F (at real x)] -/
theorem n47_lemmaF {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) {w : ℂ} (hre : w.re ≤ 0)
    (him : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)‖ ≤
      5 * π * Real.exp (w.re / 2) := by
  rcases him.lt_or_eq with h | h
  · exact n47_lemmaF_open hx0 hx hre h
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
  -- continuity of the left side along the path
  have hpi := Real.pi_pos
  have hF : ContinuousAt (fun z : ℂ ↦ fadInt x z (1 / 2)) w := by
    have hmem : ((x : ℂ), w) ∈ fadDom (1 / 2) := by
      refine ⟨by simpa using hx0, ?_, ?_⟩
      · rw [← ofReal_inv, ofReal_re, lt_inv_comm₀ (by norm_num) hx0]; linarith
      · simp only [ofReal_re]; rw [h]; nlinarith
    have hd := (differentiableOn_fadInt (c := 1 / 2) (by norm_num) (by norm_num)).differentiableAt
      ((isOpen_fadDom _).mem_nhds hmem)
    exact hd.continuousAt.comp (f := fun z : ℂ ↦ ((x : ℂ), z)) (by fun_prop)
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
  have hb := n47_lemmaF_open hx0 hx (w := ws s) (by rw [hre_s]; exact hre) (by
    rw [him_s, abs_mul, abs_of_nonneg hs0, h]
    nlinarith)
  rwa [hre_s] at hb

/-- **Lemma B (i)** of v19 for `Re w ≤ 0` at real `x`: with `Φ_b = exp Λ`,
`1/|Φ_b| ≤ C·|exp(Li₂(−e^w)/t)|` for `Re w ≤ 0`, `|Im w| ≤ π`, real `0 < x ≤ ¼`, with
`C = e^{5π}` independent of `x`.

Scope: real `x` and `Re w ≤ 0` only (the text: `0 ≤ arg x ≤ 60°`, `|x| ≤ ¼`, and every `Re w`,
the half `Re w ≥ 0` by the inversion relation, which is not formalised for `fadInt`);
`1/Φ_b = exp(−fadInt x w (1/2))`. This half is Lemma F of v16, as the text says.
[formalises: v19 Lemma B (i for Re w ≤ 0 at real x)] -/
theorem n47_lemmaB_i {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) {w : ℂ} (hre : w.re ≤ 0)
    (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp (5 * π) * ‖cexp (V210.Li2 (-cexp w) / (-2 * π * I * x))‖ := by
  set A := V210.Li2 (-cexp w) / (-2 * π * I * x)
  set E := fadInt x w (1 / 2) + A
  have hE : ‖E‖ ≤ 5 * π * Real.exp (w.re / 2) := n47_lemmaF hx0 hx hre him
  have hE1 : ‖E‖ ≤ 5 * π := by
    have : Real.exp (w.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.pi_pos]
  have e : -fadInt x w (1 / 2) = A + -E := by simp only [E]; ring
  rw [e, Complex.exp_add, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have := Complex.re_le_norm (-E)
  rw [norm_neg] at this
  linarith

end MockTheta.N47
