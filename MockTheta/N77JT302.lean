module

public import MockTheta.N77JP365
import Mathlib.Tactic

/-!
# v270 Theorem 302 for `0 ≤ arg x ≤ 60°`

`n76_h_thm302` (with Lemma P365 now proved, `n77_jj_P365_prop`) covers `0 < arg x ≤ 60°` with one
constant `C` and one `x₁`. At real `x = r > 0` both sides are continuous in `x`: `I(u)` near `r`
is a holomorphic function of `(x, u)` (`N29.n29_local`), `u = (a − 1)/b` and `b = √x` are
holomorphic at `r`, and in `n67_u_M` the base `2πt/V″(w₀) = 4π²r·i·(1 + W₀)/(1 + 2W₀)` of the
square root has positive imaginary part (`Re((1 + W₀)/(1 + 2W₀)) = ½ + ½·Re(1/S) > 0` for
`S = 1 + 2W₀ = (1 + 4e^{−2πia})^{1/2}`, `Re S > 0`). So the inequality at `x_θ = re^{iθ}`,
`θ → 0⁺`, passes to `x = r`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N76 MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- `I(u(x))` is continuous at a real point `r > 0` when `u` is. -/
lemma n77_jj_FI_contAt {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) {r : ℝ} (hr : 0 < r)
    {u : ℂ → ℂ} (hu : ContinuousAt u (r : ℂ)) :
    ContinuousAt (fun x ↦ n29_FI δ x (u x)) (r : ℂ) := by
  obtain ⟨ρ, hρ, hdI, -, heq⟩ := n29_local hr hδ hδ2
  set G : ℂ × ℂ → ℂ := fun p ↦ ∫ s, n29_gI p.1 (n29_c r) δ p.2 s * 1
  have hG : ContinuousAt G ((r : ℂ), u r) :=
    (hdI.differentiableAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨mem_ball_self hρ, mem_univ _⟩)).continuousAt
  have hc : ContinuousAt (fun x ↦ G (x, u x)) (r : ℂ) :=
    hG.comp (f := fun x ↦ (x, u x)) (continuousAt_id.prodMk hu)
  refine hc.congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with x hx
  exact ((heq x hx (u x)).1).symm

/-- `Re(1 + 2W₀) > 0` for the analytic branch `W₀`, `0.95 ≤ a ≤ 1`. -/
lemma n77_jj_S_re {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) : 0 < (1 + 2 * n76_h_W1 a).re := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set z : ℂ := 1 + 4 * cexp (-(2 * π * I * a)) with hz
  have hW : 1 + 2 * n76_h_W1 a = z ^ (1 / 2 : ℂ) := by
    simp only [n76_h_W1, z]; ring
  set θ : ℝ := 2 * π * (1 - a) with hθ
  have hθ0 : 0 ≤ θ := by simp only [θ]; nlinarith
  have hθ1 : θ ≤ π / 10 := by simp only [θ]; nlinarith
  have he : cexp (-(2 * π * I * a)) = cexp (θ * I) := by
    rw [show (θ : ℂ) * I = -(2 * π * I * a) + 2 * π * I by simp only [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hzre : 1 < z.re := by
    simp only [z, he]
    rw [add_re, one_re, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  rw [hW, one_div, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.2
  have := Complex.re_le_norm z
  linarith

/-- The main term `n67_u_M a W₀ x` is continuous in `x` at a real point `r > 0`. -/
lemma n77_jj_M_contAt {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (n67_u_M a (n76_h_W1 a)) (r : ℂ) := by
  have hpi := Real.pi_pos
  obtain ⟨hW0, -, h1W, h2W, -⟩ := n76_h_W1_facts h0 h1
  set W := n76_h_W1 a
  have hrre : 0 < (r : ℂ).re := by simpa using hr
  have hb := n29_differentiableAt_b hrre
  have hb0 := n29_b_ne hrre
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  -- the base of the square root at `r`
  have hS := n77_jj_S_re h0 h1
  have hq : 0 < ((1 + W) / (1 + 2 * W)).re := by
    have e : (1 + W) / (1 + 2 * W) = 1 / 2 + 1 / 2 * (1 + 2 * W)⁻¹ := by
      rw [div_eq_iff h2W, add_mul, mul_assoc, inv_mul_cancel₀ h2W]; ring
    rw [e, add_re, mul_re, inv_re]
    have h2 : 0 < Complex.normSq (1 + 2 * W) := Complex.normSq_pos.2 h2W
    have hS' : 0 < 1 + 2 * W.re := by simpa using hS
    have : 0 < (1 + 2 * W.re) / Complex.normSq (1 + 2 * W) := div_pos hS' h2
    norm_num
    linarith
  have hbase : (2 * π * (-2 * π * I * (r : ℂ)) / (-(1 + 2 * W) / (1 + W))).im ≠ 0 := by
    have e : 2 * π * (-2 * π * I * (r : ℂ)) / (-(1 + 2 * W) / (1 + W)) =
        ((4 * π ^ 2 * r : ℝ) : ℂ) * (I * ((1 + W) / (1 + 2 * W))) := by
      push_cast; field_simp; ring
    rw [e, Complex.im_ofReal_mul, Complex.I_mul_im]
    have : 0 < 4 * π ^ 2 * r := by positivity
    positivity
  unfold n67_u_M
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ continuousAt_const) ?_) ?_
  · refine continuousAt_const.div (continuousAt_const.mul hb.continuousAt) ?_
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi0) hb0
  · have hc : ContinuousAt (fun x : ℂ ↦ 2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W)))
        (r : ℂ) := by fun_prop
    exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
      (continuousAt_cpow_const_of_re_pos (Or.inr hbase) (by norm_num)) hc
  · refine (continuousAt_const.div (by fun_prop) ?_).cexp
    simp [hpi0, hr0, I_ne_zero]

/-- **Theorem 302** of v270. Uniformly for `0.95 ≤ a ≤ 1`, `0 ≤ arg x ≤ 60°`, `0 < |x| ≤ x₁`:
`I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))` with the analytic branch `W₀`.

Scope: the second ("equivalently") form, as `n76_h_thm302`, now with Lemma P365 proved
(`n77_jj_P365_prop`) and real `x` (`arg x = 0`) included: at real `x` the bound is the limit of
the bound at `re^{iθ}`, `θ → 0⁺` (continuity of both sides), not the text's direct argument with
the rate `2/|t|`. Supersedes `n76_r_thm302`.
[formalises: v270 Theorem 302 (second form)] -/
theorem n77_jj_thm302 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h⟩ := n76_h_thm302 n77_jj_P365_prop
  refine ⟨C, x₁, hx₁, fun a ha x hx0 h0 h1 hxx δ hδ hδ3 ↦ ?_⟩
  rcases n76_h_upper_or_real hx0 h0 h1 with hxi | ⟨r, hr, rfl⟩
  · exact h a ha x hxi h1 hxx δ hδ hδ3
  -- real `x = r`: the limit along `re^{iθ}`, `θ → 0⁺`
  set F : ℂ → ℝ := fun x ↦ ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ -
    C * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖ with hFdef
  have hrre : 0 < (r : ℂ).re := by simpa using hr
  have hu : ContinuousAt (fun x : ℂ ↦ ((a : ℂ) - 1) / z9_b x) (r : ℂ) :=
    continuousAt_const.div (n29_differentiableAt_b hrre).continuousAt (n29_b_ne hrre)
  have hM := n77_jj_M_contAt ha.1 ha.2 hr
  have hF : ContinuousAt F (r : ℂ) := by
    refine ContinuousAt.sub ((n77_jj_FI_contAt hδ (by linarith) hr hu).sub hM).norm ?_
    exact (continuousAt_const.mul continuousAt_id.norm).mul hM.norm
  set xθ : ℝ → ℂ := fun θ ↦ (r : ℂ) * cexp (θ * I) with hxθ
  have hxc : ContinuousAt xθ 0 := by fun_prop
  have hx00 : xθ 0 = r := by simp [xθ]
  have hlim : Tendsto (fun θ ↦ F (xθ θ)) (𝓝[>] 0) (𝓝 (F r)) := by
    have := (hF.comp_of_eq hxc hx00).tendsto
    rw [Function.comp_apply, hx00] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), F (xθ θ) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with θ hθ
    have hn : ‖xθ θ‖ = r := by
      simp only [xθ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : arg (xθ θ) = θ := by
      simp only [xθ]
      rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hθ.1, hθ.2]
    have him : 0 < (xθ θ).im := by
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
      simp only [xθ]
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      positivity
    have hk := h a ha (xθ θ) him (by rw [harg]; exact hθ.2.le)
      (by rw [hn]; rwa [Complex.norm_real, Real.norm_of_nonneg hr.le] at hxx) δ hδ hδ3
    simp only [hFdef]; linarith
  have := le_of_tendsto hlim hev
  simp only [hFdef] at this; linarith

end MockTheta.N77
