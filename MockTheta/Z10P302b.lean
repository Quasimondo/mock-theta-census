module

public import MockTheta.Z10Saddle
import Mathlib.Tactic

/-!
# v231 Lemma P302 (b): the critical value `Φ*(α) = Re V_α(X*)`

For `|α| < ½` the root `w` of `w² + w = e^{−2πiα}` with `|w| < 1` exists and is unique
(`z10_w_exists`, `z10_w_unique`); `Φ*(α) = Re V_α(−log w)` (`z10_Phi`). It is even
(`z10_Phi_neg`), has derivative `−2π·Im X*` (`z10_hasDerivAt_Phi`), so it is strictly decreasing
on `[0, ½)` (`z10_Phi_strictAntiOn`), with `Φ*(0) = π²/60` and `Φ*(9/20) < 0`; its zero `a₀`
in `(0, 9/20)` is `z10_a0`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.Z10

open MockTheta.V189 MockTheta.Z8 MockTheta.Z2

/-- Uniqueness: a root `w′` with `Re(1 + 2w′) > 0` is the root with `|w| < 1`. -/
lemma z10_w_unique {α : ℝ} {w w' : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) (hw' : w' ^ 2 + w' = cexp (-(2 * π * I * α))) (hre : 0 < (1 + 2 * w').re) :
    w' = w := by
  obtain ⟨-, -, -, -, hre2, -⟩ := z10_w_facts hw hw1
  have h : (w' - w) * (w' + w + 1) = 0 := by linear_combination hw' - hw
  rcases mul_eq_zero.1 h with h | h
  · linear_combination h
  · exfalso
    have : 1 + 2 * w' = -(1 + 2 * w) := by linear_combination 2 * h
    rw [this, neg_re] at hre
    linarith

/-- Existence of the root with `|w| < 1` for `|α| < ½`. -/
lemma z10_w_exists {α : ℝ} (hα : |α| < 1 / 2) :
    ∃ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) ∧ ‖w‖ < 1 := by
  set E := cexp (-(2 * π * I * α)) with hE
  obtain ⟨S, hS⟩ := IsAlgClosed.isSquare (1 + 4 * E)
  set w₀ := (-1 + S) / 2
  set w₁ := (-1 - S) / 2
  have h0 : w₀ ^ 2 + w₀ = E := by simp only [w₀]; linear_combination -hS / 4
  have h1 : w₁ ^ 2 + w₁ = E := by simp only [w₁]; linear_combination -hS / 4
  have hp : w₀ * w₁ = -E := by simp only [w₀, w₁]; linear_combination hS / 4
  have hEn : ‖E‖ = 1 := z10_norm_exp_alpha α
  have hn : ‖w₀‖ * ‖w₁‖ = 1 := by rw [← norm_mul, hp, norm_neg, hEn]
  by_cases h₀ : ‖w₀‖ < 1
  · exact ⟨w₀, h0, h₀⟩
  by_cases h₁ : ‖w₁‖ < 1
  · exact ⟨w₁, h1, h₁⟩
  exfalso
  push Not at h₀ h₁
  have e0 : ‖w₀‖ = 1 := by nlinarith [norm_nonneg w₀, norm_nonneg w₁]
  have e1 : ‖w₁‖ = 1 := by nlinarith [norm_nonneg w₀, norm_nonneg w₁]
  have hsum : w₁ = -1 - w₀ := by simp only [w₀, w₁]; ring
  -- `|w₀| = |1 + w₀| = 1` forces `Re w₀ = −½` and then `E = −1`
  have hsq0 : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
    have := Complex.sq_norm w₀; rw [e0, Complex.normSq_apply] at this; nlinarith
  have hsq1 : (1 + w₀.re) ^ 2 + w₀.im ^ 2 = 1 := by
    have := Complex.sq_norm w₁
    rw [e1, Complex.normSq_apply, hsum] at this
    simp only [sub_re, neg_re, one_re, sub_im, neg_im, one_im] at this
    nlinarith
  have hre : w₀.re = -(1 / 2) := by nlinarith
  have hEre : E.re = -1 := by
    rw [← h0]; simp only [add_re, sq, mul_re]; nlinarith
  have hcos : E.re = Real.cos (2 * π * α) := by
    rw [hE, show -(2 * π * I * (α : ℂ)) = ((-(2 * π * α)) : ℝ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hc : -1 < Real.cos (2 * π * α) := by
    have h2 : |2 * π * α| < π := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [Real.pi_pos]
    rw [← Real.cos_abs]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h2
    rwa [Real.cos_pi] at this
  linarith

/-- The root `w(α)` (`0` for `|α| ≥ ½`). -/
def z10_wα (α : ℝ) : ℂ := if h : |α| < 1 / 2 then Classical.choose (z10_w_exists h) else 0

lemma z10_wα_spec {α : ℝ} (hα : |α| < 1 / 2) :
    z10_wα α ^ 2 + z10_wα α = cexp (-(2 * π * I * α)) ∧ ‖z10_wα α‖ < 1 := by
  simp only [z10_wα, hα, ↓reduceDIte]; exact Classical.choose_spec (z10_w_exists hα)

/-- **`Φ*(α) = Re V_α(X*)`**, `X* = −log w(α)`. -/
def z10_Phi (α : ℝ) : ℝ := (z10_V α (z10_Xs (z10_wα α))).re

lemma z10_Phi_eq {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) : (z10_V α (z10_Xs w)).re = z10_Phi α := by
  obtain ⟨h1, h2⟩ := z10_wα_spec hα
  rw [z10_Phi, z10_w_unique hw hw1 h1 (z10_w_facts h1 h2).2.2.2.2.1]

/-! ### Evenness -/

lemma z10_Li2_conj (z : ℂ) : V210.Li2 (conj z) = conj (V210.Li2 z) := by
  rw [V210.Li2, V210.Li2, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [map_div₀, map_pow, map_pow]; congr 2; simp

lemma z10_U_conj {X : ℂ} (hX : 0 ≤ X.re) (hXi : |X.im| < π) :
    z8_U (conj X) = conj (z8_U X) := by
  have hn : ‖-cexp (-X)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff, neg_re]; linarith
  have h1 : -cexp (-X) ≠ 1 := fun h ↦ by
    have := z10_one_add_ne (X := X) (by simpa [z10_St] using hXi)
    apply this; linear_combination -h
  have hc : -cexp (-conj X) = conj (-cexp (-X)) := by
    rw [map_neg, ← Complex.exp_conj, map_neg]
  have hn' : ‖conj (-cexp (-X))‖ ≤ 1 := by rwa [Complex.norm_conj]
  have h1' : conj (-cexp (-X)) ≠ 1 := fun h ↦ h1 (by
    rw [← map_one (starRingEnd ℂ)] at h; exact (starRingEnd ℂ).injective h)
  rw [z8_U, z8_U, hc, Li2c_eq_Li2 hn' h1', Li2c_eq_Li2 hn h1, z10_Li2_conj]
  simp [map_div₀, map_pow, map_ofNat]

lemma z10_w_not_neg {α : ℝ} {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) : w.arg ≠ π := by
  intro h
  have hw0 := (z10_w_facts hw hw1).1
  have him : w.im = 0 := by
    have := Complex.sin_arg w; rw [h, Real.sin_pi] at this
    field_simp at this; linarith [this]
  have hre : w.re < 0 := by
    have := Complex.cos_arg hw0; rw [h, Real.cos_pi] at this
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [eq_div_iff hp.ne'] at this; linarith
  set r := w.re
  have hwr : w = (r : ℂ) := Complex.ext (by simp [r]) (by simp [him])
  have hn : ‖w ^ 2 + w‖ = 1 := by rw [hw]; exact z10_norm_exp_alpha α
  rw [hwr] at hn hw1
  rw [show (r : ℂ) ^ 2 + r = ((r ^ 2 + r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs] at hn
  rw [Complex.norm_real, Real.norm_eq_abs] at hw1
  have := abs_lt.1 hw1
  rw [abs_of_nonpos (by nlinarith)] at hn
  nlinarith

/-- `Φ*` is even. -/
theorem z10_Phi_neg {α : ℝ} (hα : |α| < 1 / 2) : z10_Phi (-α) = z10_Phi α := by
  obtain ⟨hw, hw1⟩ := z10_wα_spec hα
  set w := z10_wα α
  have hα' : |-α| < 1 / 2 := by rwa [abs_neg]
  have hcw : conj w ^ 2 + conj w = cexp (-(2 * π * I * ((-α : ℝ) : ℂ))) := by
    rw [← map_pow, ← map_add, hw, ← Complex.exp_conj]; congr 1; apply Complex.ext <;> simp
  have hcw1 : ‖conj w‖ < 1 := by rwa [Complex.norm_conj]
  rw [← z10_Phi_eq hα' hcw hcw1, ← z10_Phi_eq hα hw hw1]
  obtain ⟨hs, -, hy, -, -, -⟩ := z10_Xs_facts hα hw hw1
  have hX : z10_Xs (conj w) = conj (z10_Xs w) := by
    rw [z10_Xs, z10_Xs, Complex.log_conj w (z10_w_not_neg hw hw1), map_neg]
  rw [hX, z10_V, z10_V, z10_U_conj hs.le (by linarith [Real.pi_pos])]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, conj_re, conj_im, re_ofNat, im_ofNat, I_re,
    I_im, mul_im]
  ring

/-! ### The derivative -/

/-- `g(β) = 1 + 4e^{−2πiβ}`. -/
def z10_g (β : ℝ) : ℂ := 1 + 4 * cexp (-(2 * π * I * (β : ℂ)))

lemma z10_g_slit {β : ℝ} (hβ : |β| < 1 / 2) : z10_g β ∈ slitPlane := by
  have him : (z10_g β).im = -(4 * Real.sin (2 * π * β)) := by
    rw [z10_g, show -(2 * π * I * (β : ℂ)) = ((-(2 * π * β)) : ℝ) * I by push_cast; ring]
    simp only [add_im, one_im, zero_add, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  rw [mem_slitPlane_iff]
  by_cases hs : Real.sin (2 * π * β) = 0
  · left
    have h2 : |2 * π * β| < π := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]; nlinarith [Real.pi_pos]
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.1 h2).1])
      (abs_lt.1 h2).2).1 hs
    have hb : (β : ℂ) = 0 := by
      have : β = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exfalso; have := Real.pi_pos; linarith
        · exact h
      simp [this]
    rw [z10_g, hb]; norm_num
  · right; rw [him]; simpa using hs

lemma z10_re_cpow_half_pos {g : ℂ} (hg : g ∈ slitPlane) : 0 < (g ^ (1 / 2 : ℂ)).re := by
  have hg0 : g ≠ 0 := slitPlane_ne_zero hg
  rw [Complex.cpow_def_of_ne_zero hg0, Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  have him : (Complex.log g * (1 / 2)).im = arg g / 2 := by
    simp [Complex.log_im, div_eq_mul_inv]
  rw [him]
  have h1 := neg_pi_lt_arg g
  have h2 : arg g < π := lt_of_le_of_ne (arg_le_pi g) (mem_slitPlane_iff_arg.1 hg).1
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

/-- `w(β) = (−1 + g(β)^{1/2})/2` for `|β| < ½`. -/
lemma z10_wα_eq {β : ℝ} (hβ : |β| < 1 / 2) :
    z10_wα β = (-1 + z10_g β ^ (1 / 2 : ℂ)) / 2 := by
  obtain ⟨hw, hw1⟩ := z10_wα_spec hβ
  refine (z10_w_unique hw hw1 ?_ ?_).symm
  · have hsq : (z10_g β ^ (1 / 2 : ℂ)) ^ 2 = z10_g β := by
      rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
    have hg : z10_g β = 1 + 4 * cexp (-(2 * π * I * (β : ℂ))) := rfl
    linear_combination hsq / 4 + hg / 4
  · rw [show (1 : ℂ) + 2 * ((-1 + z10_g β ^ (1 / 2 : ℂ)) / 2) = z10_g β ^ (1 / 2 : ℂ) by ring]
    exact z10_re_cpow_half_pos (z10_g_slit hβ)

/-- **`dΦ*/dα = −2π·Im X*`** for `|α| < ½`. -/
theorem z10_hasDerivAt_Phi {α : ℝ} (hα : |α| < 1 / 2) :
    HasDerivAt z10_Phi (-(2 * π * (z10_Xs (z10_wα α)).im)) α := by
  set W : ℝ → ℂ := fun β ↦ (-1 + z10_g β ^ (1 / 2 : ℂ)) / 2 with hWd
  set X : ℝ → ℂ := fun β ↦ -Complex.log (W β) with hXd
  obtain ⟨hw, hw1⟩ := z10_wα_spec hα
  have hWα : W α = z10_wα α := (z10_wα_eq hα).symm
  have h1 : HasDerivAt (fun β : ℝ ↦ (β : ℂ)) 1 α := by
    simpa using (hasDerivAt_id α).ofReal_comp
  have hG : HasDerivAt z10_g _ α :=
    (((h1.const_mul (2 * π * I)).neg.cexp).const_mul 4).const_add 1
  have hS := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ))
    (z10_g_slit hα)).hasDerivAt.comp α hG
  have hW : HasDerivAt W _ α := (hS.const_add (-1)).div_const 2
  have hWs : W α ∈ slitPlane := by
    rw [hWα, mem_slitPlane_iff_arg]
    exact ⟨z10_w_not_neg hw hw1, (z10_w_facts hw hw1).1⟩
  obtain ⟨X', hX⟩ : ∃ X', HasDerivAt X X' α := ⟨_, ((Complex.hasDerivAt_log hWs).comp α hW).neg⟩
  have hXα : X α = z10_Xs (z10_wα α) := by
    change -Complex.log (W α) = _; rw [hWα]; rfl
  obtain ⟨-, -, hy, -, -, -⟩ := z10_Xs_facts hα hw hw1
  have hXSt : X α ∈ z10_St := by
    rw [hXα]; change |(z10_Xs (z10_wα α)).im| < π; linarith [Real.pi_pos]
  have hU := (z10_hasDerivAt_U hXSt).comp α hX
  have hV := ((h1.const_mul (2 * π * I)).mul hX).add hU
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt α hV
  have hev : z10_Phi =ᶠ[𝓝 α] fun β ↦ (z10_V β (X β)).re := by
    have : ∀ᶠ β in 𝓝 α, |β| < 1 / 2 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hα
    filter_upwards [this] with β hβ
    rw [z10_Phi, z10_wα_eq hβ]
    rfl
  have key : z8_U1 (X α) = -(2 * π * I * α) := by rw [hXα]; exact z10_U1_Xs hα hw hw1
  refine (HasDerivAt.congr_of_eventuallyEq ?_ hev)
  convert hRe using 1
  · rfl
  · simp only [Complex.reCLM_apply]
    rw [key, ← hXα]
    simp

/-! ### Monotonicity, the values at `0` and `9/20`, the zero `a₀` -/

lemma z10_Phi_abs {α : ℝ} (hα : |α| < 1 / 2) : z10_Phi α = z10_Phi |α| := by
  rcases le_total 0 α with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, z10_Phi_neg hα]

lemma z10_im_Xs_pos {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    -w.im ≤ (z10_Xs w).im ∧ 0 < -w.im * (1 + 2 * w.re) := by
  have key := z10_im_w_eq hw
  obtain ⟨hw0, -, -, -, hre2, -⟩ := z10_w_facts hw hw1
  have hre2' : 0 < 1 + 2 * w.re := by simpa using hre2
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin (2 * π * α) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hα0) (by nlinarith)
  have him : w.im < 0 := by
    by_contra h; replace h := not_lt.1 h; nlinarith [mul_nonneg hre2'.le h]
  refine ⟨?_, by nlinarith⟩
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have harg : arg w < 0 := arg_neg_iff.2 him
  have h1 : Real.sin (-arg w) ≤ -arg w := Real.sin_le (by linarith)
  rw [Real.sin_neg, Complex.sin_arg] at h1
  have h2 : w.im / ‖w‖ ≤ w.im := by
    rw [div_le_iff₀ hp]; nlinarith
  have : (z10_Xs w).im = -arg w := by simp [z10_Xs, Complex.log_im]
  rw [this]; linarith

/-- `Φ*` is strictly decreasing on `[0, ½)`. -/
theorem z10_Phi_strictAntiOn : StrictAntiOn z10_Phi (Ico 0 (1 / 2)) := by
  have hab : ∀ x ∈ Ico (0 : ℝ) (1 / 2), |x| < 1 / 2 := fun x hx ↦
    abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 (1 / 2))
    (fun x hx ↦ (z10_hasDerivAt_Phi (hab x hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx' : |x| < 1 / 2 := abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  rw [(z10_hasDerivAt_Phi hx').deriv]
  obtain ⟨hw, hw1⟩ := z10_wα_spec hx'
  obtain ⟨h1, h2⟩ := z10_im_Xs_pos hx.1 hx.2 hw hw1
  have : 0 < -(z10_wα x).im := by
    have := (z10_w_facts hw hw1).2.2.2.2.1; simp at this; nlinarith
  have := Real.pi_pos
  nlinarith

lemma z10_wφ_spec : ((zf_wφ : ℝ) : ℂ) ^ 2 + (zf_wφ : ℂ) = cexp (-(2 * π * I * ((0 : ℝ) : ℂ))) ∧
    ‖((zf_wφ : ℝ) : ℂ)‖ < 1 := by
  refine ⟨by rw [MockTheta.Z2.zf_wφ_eq 1]; simp, ?_⟩
  rw [Complex.norm_real, z8_wφ_eq, Real.norm_of_nonneg (inv_pos.2 Real.goldenRatio_pos).le]
  exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

/-- `Φ*(0) = π²/60`. -/
theorem z10_Phi_zero : z10_Phi 0 = π ^ 2 / 60 := by
  obtain ⟨h1, h2⟩ := z10_wφ_spec
  rw [← z10_Phi_eq (by norm_num) h1 h2]
  have hX : z10_Xs ((zf_wφ : ℝ) : ℂ) = (z8_Xs : ℂ) := by
    rw [z10_Xs, ← Complex.ofReal_log (by rw [z8_wφ_eq]; positivity), z8_wφ_eq, Real.log_inv,
      z8_Xs]
    push_cast; ring
  rw [hX, z10_V, z8_U_Xs, add_re, ofReal_re]; simp

/-- `Φ*(9/20) < 0`. -/
theorem z10_Phi_neg_at : z10_Phi (9 / 20) < 0 := by
  have hα : |(9 / 20 : ℝ)| < 1 / 2 := by rw [abs_of_pos (by norm_num)]; norm_num
  obtain ⟨hw, hw1⟩ := z10_wα_spec hα
  set w := z10_wα (9 / 20)
  obtain ⟨hs0, -, hy, -, -, -⟩ := z10_Xs_facts hα hw hw1
  obtain ⟨hy1, hpos⟩ := z10_im_Xs_pos (by norm_num) (by norm_num) hw hw1
  have key := z10_im_w_eq hw
  set X := z10_Xs w
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  -- `sin(9π/10) > 3/10`
  have hsin : 3 / 10 < Real.sin (2 * π * (9 / 20)) := by
    rw [show 2 * π * (9 / 20) = π - π / 10 by ring, Real.sin_pi_sub]
    have := Real.sin_gt_sub_cube (x := π / 10) (by positivity)
    have h3 : (π / 10) ^ 3 < (63 / 200) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    norm_num at h3 ⊢
    linarith
  have hre : w.re < 1 := lt_of_le_of_lt (Complex.re_le_norm w) hw1
  have hre2' : 0 < 1 + 2 * w.re := by
    have := (z10_w_facts hw hw1).2.2.2.2.1; simpa using this
  have hneg : 0 < -w.im := by
    by_contra h; replace h := not_lt.1 h; nlinarith [mul_nonneg (by linarith : 0 ≤ w.im) hre2'.le]
  have him : 1 / 10 ≤ -w.im := by
    have h4 : -w.im * (1 + 2 * w.re) < -w.im * 3 := mul_lt_mul_of_pos_left (by linarith) hneg
    nlinarith
  have hy0 : 1 / 10 ≤ X.im := le_trans him hy1
  have hy2 : X.im < 21 / 10 := by
    have := (abs_lt.1 hy).2; nlinarith
  rw [← z10_Phi_eq hα hw hw1, z10_V_re]
  have hXs : X = (X.re : ℂ) + (X.im : ℂ) * I := (Complex.re_add_im X).symm
  have h1 := z10_re_U_le (s := X.re) hs0.le (y := X.im) (by linarith [(abs_lt.1 hy).1])
  rw [← hXs] at h1
  have h2 := z8_re_U_real_le X.re
  have h3 : (X.im - 1 / 10) * (X.im - 21 / 10) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith [sq_nonneg (X.re - z8_Xs)]

/-- The zero `a₀ ∈ (0, 9/20)` of `Φ*`. -/
theorem z10_a0_exists : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 9 / 20 ∧ z10_Phi a₀ = 0 := by
  have hc : ContinuousOn z10_Phi (Icc 0 (9 / 20)) := fun x hx ↦
    (z10_hasDerivAt_Phi (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt
      |>.continuousWithinAt
  obtain ⟨a, ha, hz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 9 / 20) hc
    ⟨z10_Phi_neg_at.le, by rw [z10_Phi_zero]; positivity⟩
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, hz⟩
  · rintro rfl; rw [z10_Phi_zero] at hz; have := Real.pi_pos; nlinarith
  · rintro rfl; have := z10_Phi_neg_at; linarith

/-- The threshold `a₀` (numerically `0.1073658418`). -/
def z10_a0 : ℝ := Classical.choose z10_a0_exists

lemma z10_a0_spec : 0 < z10_a0 ∧ z10_a0 < 9 / 20 ∧ z10_Phi z10_a0 = 0 :=
  Classical.choose_spec z10_a0_exists

/-- The sign of `Φ*(α)` against `|α|` versus `a₀`. -/
theorem z10_Phi_sign {α : ℝ} (hα : |α| < 1 / 2) :
    (0 < z10_Phi α ↔ |α| < z10_a0) ∧ (z10_Phi α = 0 ↔ |α| = z10_a0) ∧
      (z10_Phi α < 0 ↔ z10_a0 < |α|) := by
  obtain ⟨h0, h1, h2⟩ := z10_a0_spec
  have hA : |α| ∈ Ico (0 : ℝ) (1 / 2) := ⟨abs_nonneg α, hα⟩
  have hB : z10_a0 ∈ Ico (0 : ℝ) (1 / 2) := ⟨h0.le, by linarith⟩
  rw [z10_Phi_abs hα, ← h2]
  exact ⟨z10_Phi_strictAntiOn.lt_iff_gt hB hA, (z10_Phi_strictAntiOn.eq_iff_eq hA hB).trans eq_comm,
    z10_Phi_strictAntiOn.lt_iff_gt hA hB⟩

end MockTheta.Z10
