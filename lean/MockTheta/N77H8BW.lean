module

public import MockTheta.Clausen
public import QSeries.Analytic.BlochWigner
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# The five-term relation of the Bloch–Wigner function

`D = QSeries.Analytic.blochWigner`. On `ℂ ∖ [1, ∞)` it is `D̃(z) = Im Li₂(z) + arg(1 − z)·log|z|`
with the continued dilogarithm `Li₂ = V189.Li2c` (`n77_h8_bw_eq_Dt`; outside the closed disc
through the inversion relation `D̃(z) + D̃(1/z) = 0`, `n77_h8_Dt_inv`, itself proved from the
derivative). At every `z ≠ 0, 1` it is real differentiable with
`dD_z(h) = −Im(W(z)·h)`, `W(z) = log|1 − z|/z + log|z|/(1 − z)` (`n77_h8_hasFDerivAt_bw`), a
formula without branches. For `x, y ≠ 0, 1`, `xy ≠ 1`:

  `D(x) + D(y) + D((1 − x)/(1 − xy)) + D(1 − xy) + D((1 − y)/(1 − xy)) = 0`

(`n77_h8_bw_five`): in `x` the sum has derivative `0` on the connected set `ℂ ∖ {0, 1, 1/y}`, it
is symmetric in `x, y`, and at real arguments every term is `0`.
-/

@[expose] public section

open Complex Set Filter Topology
open MockTheta.V189 QSeries.Analytic

noncomputable section

namespace MockTheta.N77

/-- `D̃(z) = Im Li₂(z) + arg(1 − z)·log|z|`. -/
def n77_h8_Dt (z : ℂ) : ℝ := (Li2c z).im + arg (1 - z) * Real.log ‖z‖

/-- `W(z) = log|1 − z|/z + log|z|/(1 − z)`. -/
def n77_h8_W (z : ℂ) : ℂ := (Real.log ‖1 - z‖ : ℂ) / z + (Real.log ‖z‖ : ℂ) / (1 - z)

/-- The real-linear map `h ↦ −Im(W·h)`. -/
def n77_h8_dD (W : ℂ) : ℂ →L[ℝ] ℝ :=
  -(Complex.imCLM.comp ((ContinuousLinearMap.mul ℂ ℂ W).restrictScalars ℝ))

@[simp] lemma n77_h8_dD_apply (W h : ℂ) : n77_h8_dD W h = -(W * h).im := by
  simp [n77_h8_dD]

lemma n77_h8_W_inv {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) :
    n77_h8_W z⁻¹ * (z ^ 2)⁻¹ = n77_h8_W z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn1 : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have e1 : 1 - z⁻¹ = -(1 - z) / z := by field_simp; ring
  have l1 : Real.log ‖1 - z⁻¹‖ = Real.log ‖1 - z‖ - Real.log ‖z‖ := by
    rw [e1, norm_div, norm_neg, Real.log_div hn1 hn]
  have l2 : Real.log ‖z⁻¹‖ = -Real.log ‖z‖ := by rw [norm_inv, Real.log_inv]
  have h1' : 1 - z⁻¹ ≠ 0 := by rw [e1]; exact div_ne_zero (neg_ne_zero.2 h1) hz
  rw [n77_h8_W, n77_h8_W, l1, l2]
  push_cast
  rw [e1]
  field_simp
  ring

/-- `D̃` is real differentiable on `ℂ ∖ [1, ∞)` minus `0`, with `dD̃_z(h) = −Im(W(z)h)`. -/
theorem n77_h8_hasFDerivAt_Dt {z : ℂ} (hz : z ∈ Uslit) (hz0 : z ≠ 0) :
    HasFDerivAt n77_h8_Dt (n77_h8_dD (n77_h8_W z)) z := by
  have h1 : 1 - z ∈ slitPlane := hz
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero h1
  -- `Im Li₂`
  have hA : HasFDerivAt (fun w ↦ (Li2c w).im)
      (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (fL z)).restrictScalars
        ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z ((hasDerivAt_Li2c hz).hasFDerivAt.restrictScalars ℝ)
  -- `arg(1 − w)`
  have hlog1 : HasDerivAt (fun w ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (hasDerivAt_log h1).comp z ((hasDerivAt_id z).const_sub 1)
  have hB : HasFDerivAt (fun w ↦ arg (1 - w))
      (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((1 - z)⁻¹ * (-1))).restrictScalars ℝ)) z :=
    (Complex.imCLM.hasFDerivAt.comp z (hlog1.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [Complex.log_im])
  -- `log |w|`
  have hC : HasFDerivAt (fun w ↦ Real.log ‖w‖)
      (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars
        ℝ)) z := by
    by_cases hs : z ∈ slitPlane
    · exact (Complex.reCLM.hasFDerivAt.comp z
        ((hasDerivAt_log hs).hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [Complex.log_re])
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push Not at hs
        left
        have : z.re ≠ 0 := fun h ↦ hz0 (Complex.ext h hs.2)
        simp only [neg_re, Left.neg_pos_iff]
        exact lt_of_le_of_ne hs.1 this
      have hd : HasDerivAt (fun w ↦ Complex.log (-w)) ((-z)⁻¹ * (-1)) z :=
        (hasDerivAt_log hs').comp z (hasDerivAt_neg z)
      have e : (-z)⁻¹ * (-1) = z⁻¹ := by rw [inv_neg]; ring
      rw [e] at hd
      exact (Complex.reCLM.hasFDerivAt.comp z
        (hd.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [Complex.log_re])
  have hsum := hA.add (hB.mul hC)
  refine hsum.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, Complex.imCLM_apply, Complex.reCLM_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, n77_h8_dD_apply,
    n77_h8_W, map_add, ContinuousLinearMap.coe_smul', ContinuousLinearMap.toSpanSingleton_apply]
  rw [fL_eq hz0]
  have eL : Complex.log (1 - z) = (Real.log ‖1 - z‖ : ℂ) + (arg (1 - z) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [eL]
  set a := Real.log ‖1 - z‖
  set b := arg (1 - z)
  set c := Real.log ‖z‖
  have ex : -((a : ℂ) + (b : ℂ) * I) / z = -((a : ℂ) + (b : ℂ) * I) * z⁻¹ := by
    rw [div_eq_mul_inv]
  rw [ex]
  have e2 : ((a : ℂ) / z + (c : ℂ) / (1 - z)) * h = a * (h * z⁻¹) + c * (h * (1 - z)⁻¹) := by
    field_simp
  rw [e2]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  ring

/-- `bwDisc = D̃` on the closed disc without `1`. -/
lemma n77_h8_bwDisc_eq {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : bwDisc z = n77_h8_Dt z := by
  rw [bwDisc, n77_h8_Dt, Li2c_eq_Li2 hz hz1]
  rfl

lemma n77_h8_Dt_neg_one : n77_h8_Dt (-1) = 0 := by
  have h := n77_h8_bwDisc_eq (z := -1) (by simp) (by norm_num)
  rw [← h, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; ring]
  exact bwDisc_ofReal (by norm_num)

lemma n77_h8_inv_mem {z : ℂ} (hz : z ∈ slitPlane) : z⁻¹ ∈ slitPlane := by
  have h0 := slitPlane_ne_zero hz
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
  rw [mem_slitPlane_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im]
  rcases hz with h | h
  · left; exact div_pos h hn
  · right; exact div_ne_zero (neg_ne_zero.2 h) hn.ne'

/-- `{z : −z ∈ slitPlane} = ℂ ∖ [0, ∞)`. -/
def n77_h8_S : Set ℂ := {z | -z ∈ slitPlane}

lemma n77_h8_S_open : IsOpen n77_h8_S := isOpen_slitPlane.preimage continuous_neg

lemma n77_h8_S_preconn : IsPreconnected n77_h8_S := by
  have h := ((starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected
    |>.isPreconnected).image (fun z : ℂ ↦ -z) continuous_neg.continuousOn
  convert h using 1
  ext z
  simp only [n77_h8_S, mem_setOf_eq, mem_image]
  exact ⟨fun hz ↦ ⟨-z, hz, neg_neg z⟩, fun ⟨w, hw, e⟩ ↦ by rw [← e, neg_neg]; exact hw⟩

lemma n77_h8_S_props {z : ℂ} (hz : z ∈ n77_h8_S) :
    z ∈ Uslit ∧ z ≠ 0 ∧ z⁻¹ ∈ n77_h8_S := by
  have hz' : -z ∈ slitPlane := hz
  have h0 : z ≠ 0 := by rintro rfl; simp at hz'
  refine ⟨?_, h0, ?_⟩
  · rw [mem_Ud]
    rw [mem_slitPlane_iff] at hz'
    rcases hz' with h | h
    · left; simp at h; linarith
    · right; simpa using h
  · show -z⁻¹ ∈ slitPlane
    rw [← inv_neg]; exact n77_h8_inv_mem hz'

/-- **Inversion**: `D̃(z) + D̃(1/z) = 0` on `ℂ ∖ [0, ∞)`. -/
theorem n77_h8_Dt_inv {z : ℂ} (hz : z ∈ n77_h8_S) : n77_h8_Dt z + n77_h8_Dt z⁻¹ = 0 := by
  have hderiv : ∀ w ∈ n77_h8_S,
      HasFDerivAt (fun w ↦ n77_h8_Dt w + n77_h8_Dt w⁻¹) (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    obtain ⟨hU, h0, hi⟩ := n77_h8_S_props hw
    obtain ⟨hU', h0', -⟩ := n77_h8_S_props hi
    have hw1 : w ≠ 1 := by
      rintro rfl; have := hw
      rw [n77_h8_S, mem_setOf_eq, mem_slitPlane_iff] at this; norm_num at this
    have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv h0
    have := (n77_h8_hasFDerivAt_Dt hU h0).add
      ((n77_h8_hasFDerivAt_Dt hU' h0').comp w (hinv.hasFDerivAt.restrictScalars ℝ))
    refine this.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, n77_h8_dD_apply, smul_eq_mul, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    rw [← n77_h8_W_inv h0 hw1]
    rw [show n77_h8_W w⁻¹ * (h * -(w ^ 2)⁻¹) = -(n77_h8_W w⁻¹ * (w ^ 2)⁻¹ * h) by ring,
      Complex.neg_im]
    ring
  have hm1 : (-1 : ℂ) ∈ n77_h8_S := by
    show -(-1 : ℂ) ∈ slitPlane; rw [neg_neg]; exact one_mem_slitPlane
  have hc := n77_h8_S_open.is_const_of_fderiv_eq_zero n77_h8_S_preconn
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).fderiv) hz hm1
  rw [hc, inv_neg, inv_one, n77_h8_Dt_neg_one, add_zero]

/-- `D = D̃` on `ℂ ∖ [1, ∞)`. -/
theorem n77_h8_bw_eq_Dt {z : ℂ} (hz : z ∈ Uslit) : blochWigner z = n77_h8_Dt z := by
  have hz1 : z ≠ 1 := by rintro rfl; simp [mem_Ud] at hz
  rw [blochWigner]
  split_ifs with h
  · exact n77_h8_bwDisc_eq h hz1
  · push Not at h
    have h0 : z ≠ 0 := by rintro rfl; simp at h; linarith
    have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
    have hi1 : z⁻¹ ≠ 1 := by
      intro e; rw [inv_eq_one] at e; rw [e, norm_one] at h; exact lt_irrefl _ h
    rw [n77_h8_bwDisc_eq hi hi1]
    have hS : z ∈ n77_h8_S := by
      show -z ∈ slitPlane
      rw [mem_slitPlane_iff]
      rw [mem_Ud] at hz
      by_cases him : z.im = 0
      · left
        rcases hz with hr | hr
        · simp
          by_contra hc
          push Not at hc
          have e : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
          have : ‖z‖ = z.re := by
            calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [e]
              _ = z.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
          linarith [h, this]
        · exact absurd him hr
      · right; simpa using him
    linarith [n77_h8_Dt_inv hS]

lemma n77_h8_bw_eq_neg_Dt_inv {z : ℂ} (h : 1 < ‖z‖) : blochWigner z = -n77_h8_Dt z⁻¹ := by
  have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le
  have hi1 : z⁻¹ ≠ 1 := by
    intro e; rw [inv_eq_one] at e; rw [e, norm_one] at h; exact lt_irrefl _ h
  rw [blochWigner, if_neg (not_le.2 h), n77_h8_bwDisc_eq hi hi1]

/-- **`D` is real differentiable on `ℂ ∖ {0, 1}`** with `dD_z(h) = −Im(W(z)h)`. -/
theorem n77_h8_hasFDerivAt_bw {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    HasFDerivAt blochWigner (n77_h8_dD (n77_h8_W z)) z := by
  by_cases hU : z ∈ Uslit
  · refine (n77_h8_hasFDerivAt_Dt hU hz0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ud.mem_nhds hU] with w hw
    exact n77_h8_bw_eq_Dt hw
  · -- `z ∈ (1, ∞)`
    rw [mem_Ud] at hU
    push Not at hU
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hU.2])
    have hn : 1 < ‖z‖ := by
      rw [hzr, Complex.norm_real, Real.norm_eq_abs]
      have : z.re ≠ 1 := fun e ↦ hz1 (by rw [hzr, e]; simp)
      rw [abs_of_pos (by linarith [hU.1])]
      exact lt_of_le_of_ne hU.1 (Ne.symm this)
    have hin : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn.le
    have hin1 : z⁻¹ ≠ 1 := by
      intro e; rw [inv_eq_one] at e; rw [e, norm_one] at hn; exact lt_irrefl _ hn
    have hiU : z⁻¹ ∈ Uslit := mem_Ud_of_norm_le hin hin1
    have hinv : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz0
    have := ((n77_h8_hasFDerivAt_Dt hiU (inv_ne_zero hz0)).comp z
      (hinv.hasFDerivAt.restrictScalars ℝ)).neg
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext h
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_comp',
        Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, n77_h8_dD_apply,
        smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply]
      rw [← n77_h8_W_inv hz0 hz1,
        show n77_h8_W z⁻¹ * (h * -(z ^ 2)⁻¹) = -(n77_h8_W z⁻¹ * (z ^ 2)⁻¹ * h) by ring,
        Complex.neg_im, neg_neg]
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn] with w hw
      exact n77_h8_bw_eq_neg_Dt_inv hw

/-- The logarithmic identity behind the five-term relation. -/
lemma n77_h8_five_W {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 1 - x ≠ 0) (hy1 : 1 - y ≠ 0)
    (hxy : 1 - x * y ≠ 0) :
    n77_h8_W x * 1 + n77_h8_W ((1 - x) / (1 - x * y)) * ((y - 1) / (1 - x * y) ^ 2) +
      n77_h8_W (1 - x * y) * (-y) +
      n77_h8_W ((1 - y) / (1 - x * y)) * (y * (1 - y) / (1 - x * y) ^ 2) = 0 := by
  have nx := norm_ne_zero_iff.2 hx
  have ny := norm_ne_zero_iff.2 hy
  have na := norm_ne_zero_iff.2 hx1
  have nb := norm_ne_zero_iff.2 hy1
  have ne := norm_ne_zero_iff.2 hxy
  have e3 : 1 - (1 - x) / (1 - x * y) = x * (1 - y) / (1 - x * y) := by
    rw [eq_div_iff hxy, sub_mul, div_mul_cancel₀ _ hxy]; ring
  have e5 : 1 - (1 - y) / (1 - x * y) = y * (1 - x) / (1 - x * y) := by
    rw [eq_div_iff hxy, sub_mul, div_mul_cancel₀ _ hxy]; ring
  have e4 : 1 - (1 - x * y) = x * y := by ring
  have l3 : Real.log ‖(1 - x) / (1 - x * y)‖ = Real.log ‖1 - x‖ - Real.log ‖1 - x * y‖ := by
    rw [norm_div, Real.log_div na ne]
  have l3' : Real.log ‖x * (1 - y) / (1 - x * y)‖ =
      Real.log ‖x‖ + Real.log ‖1 - y‖ - Real.log ‖1 - x * y‖ := by
    rw [norm_div, norm_mul, Real.log_div (mul_ne_zero nx nb) ne, Real.log_mul nx nb]
  have l4 : Real.log ‖x * y‖ = Real.log ‖x‖ + Real.log ‖y‖ := by
    rw [norm_mul, Real.log_mul nx ny]
  have l5 : Real.log ‖(1 - y) / (1 - x * y)‖ = Real.log ‖1 - y‖ - Real.log ‖1 - x * y‖ := by
    rw [norm_div, Real.log_div nb ne]
  have l5' : Real.log ‖y * (1 - x) / (1 - x * y)‖ =
      Real.log ‖y‖ + Real.log ‖1 - x‖ - Real.log ‖1 - x * y‖ := by
    rw [norm_div, norm_mul, Real.log_div (mul_ne_zero ny na) ne, Real.log_mul ny na]
  have q3 : 1 - (1 - x) / (1 - x * y) ≠ 0 := by
    rw [e3]; exact div_ne_zero (mul_ne_zero hx hy1) hxy
  have q5 : 1 - (1 - y) / (1 - x * y) ≠ 0 := by
    rw [e5]; exact div_ne_zero (mul_ne_zero hy hx1) hxy
  have q4 : 1 - (1 - x * y) ≠ 0 := by rw [e4]; exact mul_ne_zero hx hy
  simp only [n77_h8_W]
  rw [e3, e4, e5, l3, l3', l4, l5, l5']
  rw [e3] at q3; rw [e4] at q4; rw [e5] at q5
  push_cast
  set Lx := (Real.log ‖x‖ : ℂ)
  set Ly := (Real.log ‖y‖ : ℂ)
  set La := (Real.log ‖1 - x‖ : ℂ)
  set Lb := (Real.log ‖1 - y‖ : ℂ)
  set Le := (Real.log ‖1 - x * y‖ : ℂ)
  field_simp
  ring

/-- The five-term sum `D(x) + D(y) + D((1 − x)/(1 − xy)) + D(1 − xy) + D((1 − y)/(1 − xy))`. -/
def n77_h8_fsum (x y : ℂ) : ℝ :=
  blochWigner x + blochWigner y + blochWigner ((1 - x) / (1 - x * y)) + blochWigner (1 - x * y) +
    blochWigner ((1 - y) / (1 - x * y))

lemma n77_h8_fsum_symm (x y : ℂ) : n77_h8_fsum x y = n77_h8_fsum y x := by
  simp only [n77_h8_fsum, mul_comm y x]; ring

lemma n77_h8_fsum_real (r t : ℝ) : n77_h8_fsum r t = 0 := by
  have e3 : (1 - (r : ℂ)) / (1 - r * t) = ((1 - r) / (1 - r * t) : ℝ) := by push_cast; ring
  have e4 : (1 - (r : ℂ) * t) = ((1 - r * t : ℝ) : ℂ) := by push_cast; ring
  have e5 : (1 - (t : ℂ)) / (1 - r * t) = ((1 - t) / (1 - r * t) : ℝ) := by push_cast; ring
  rw [n77_h8_fsum, e3, e5, e4]
  simp only [blochWigner_ofReal]; ring

/-- The admissible `x` for a fixed `y`: `x ≠ 0, 1`, `xy ≠ 1`. -/
def n77_h8_U (y : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x * y ≠ 1}

lemma n77_h8_U_eq {y : ℂ} (hy : y ≠ 0) : n77_h8_U y = ({0, 1, y⁻¹} : Set ℂ)ᶜ := by
  ext x
  simp only [n77_h8_U, mem_setOf_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [not_iff_not]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel₀ hy]⟩

lemma n77_h8_U_open {y : ℂ} (hy : y ≠ 0) : IsOpen (n77_h8_U y) := by
  rw [n77_h8_U_eq hy]
  exact (Set.toFinite _).isClosed.isOpen_compl

lemma n77_h8_U_preconn {y : ℂ} (hy : y ≠ 0) : IsPreconnected (n77_h8_U y) := by
  rw [n77_h8_U_eq hy]
  exact ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

/-- In `x`, the five-term sum has derivative `0` on `U_y`. -/
lemma n77_h8_fsum_deriv {x y : ℂ} (hy : y ≠ 0) (hy1 : y ≠ 1) (hx : x ∈ n77_h8_U y) :
    HasFDerivAt (fun x ↦ n77_h8_fsum x y) (0 : ℂ →L[ℝ] ℝ) x := by
  obtain ⟨hx0, hx1, hxy⟩ := hx
  have ha : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hb : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have he : 1 - x * y ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have e3 : 1 - (1 - x) / (1 - x * y) = x * (1 - y) / (1 - x * y) := by
    rw [eq_div_iff he, sub_mul, div_mul_cancel₀ _ he]; ring
  have e5 : 1 - (1 - y) / (1 - x * y) = y * (1 - x) / (1 - x * y) := by
    rw [eq_div_iff he, sub_mul, div_mul_cancel₀ _ he]; ring
  -- the arguments avoid `0` and `1`
  have n3 : (1 - x) / (1 - x * y) ≠ 0 := div_ne_zero ha he
  have m3 : (1 - x) / (1 - x * y) ≠ 1 := by
    intro h; have := e3; rw [h, sub_self] at this
    exact div_ne_zero (mul_ne_zero hx0 hb) he this.symm
  have m4 : 1 - x * y ≠ 1 := by
    intro h; have : x * y = 0 := by linear_combination -h
    exact mul_ne_zero hx0 hy this
  have n5 : (1 - y) / (1 - x * y) ≠ 0 := div_ne_zero hb he
  have m5 : (1 - y) / (1 - x * y) ≠ 1 := by
    intro h; have := e5; rw [h, sub_self] at this
    exact div_ne_zero (mul_ne_zero hy ha) he this.symm
  -- derivatives of the arguments
  have d3 : HasDerivAt (fun x ↦ (1 - x) / (1 - x * y)) ((y - 1) / (1 - x * y) ^ 2) x := by
    have := ((hasDerivAt_id x).const_sub 1).div (((hasDerivAt_id x).mul_const y).const_sub 1) he
    exact this.congr_deriv (by simp only [id]; field_simp; ring)
  have d4 : HasDerivAt (fun x ↦ 1 - x * y) (-y) x := by
    have := ((hasDerivAt_id x).mul_const y).const_sub 1
    exact this.congr_deriv (by simp)
  have d5 : HasDerivAt (fun x ↦ (1 - y) / (1 - x * y)) (y * (1 - y) / (1 - x * y) ^ 2) x := by
    have := (hasDerivAt_const x (1 - y)).div (((hasDerivAt_id x).mul_const y).const_sub 1) he
    exact this.congr_deriv (by simp only [id]; field_simp; ring)
  have F1 := n77_h8_hasFDerivAt_bw hx0 hx1
  have F3 := (n77_h8_hasFDerivAt_bw n3 m3).comp x (d3.hasFDerivAt.restrictScalars ℝ)
  have F4 := (n77_h8_hasFDerivAt_bw he m4).comp x (d4.hasFDerivAt.restrictScalars ℝ)
  have F5 := (n77_h8_hasFDerivAt_bw n5 m5).comp x (d5.hasFDerivAt.restrictScalars ℝ)
  have hsum := (((F1.add (hasFDerivAt_const (blochWigner y) x)).add F3).add F4).add F5
  refine hsum.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', n77_h8_dD_apply, smul_eq_mul,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have key := n77_h8_five_W hx0 hy ha hb he
  have k2 : n77_h8_W x * h + n77_h8_W ((1 - x) / (1 - x * y)) * (h * ((y - 1) / (1 - x * y) ^ 2)) +
      n77_h8_W (1 - x * y) * (h * -y) +
      n77_h8_W ((1 - y) / (1 - x * y)) * (h * (y * (1 - y) / (1 - x * y) ^ 2)) = 0 := by
    linear_combination h * key
  have k3 := congrArg Complex.im k2
  simp only [Complex.add_im, Complex.zero_im] at k3
  linarith

/-- **The five-term relation of the Bloch–Wigner function**: for `x, y ≠ 0, 1` with `xy ≠ 1`,
`D(x) + D(y) + D((1 − x)/(1 − xy)) + D(1 − xy) + D((1 − y)/(1 − xy)) = 0`. -/
theorem n77_h8_bw_five {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hxy : x * y ≠ 1) : n77_h8_fsum x y = 0 := by
  have hconst : ∀ {y : ℂ}, y ≠ 0 → y ≠ 1 → ∀ {x x' : ℂ}, x ∈ n77_h8_U y → x' ∈ n77_h8_U y →
      n77_h8_fsum x y = n77_h8_fsum x' y := fun hy hy1 _ _ hx hx' ↦
    (n77_h8_U_open hy).is_const_of_fderiv_eq_zero (n77_h8_U_preconn hy)
      (fun w hw ↦ (n77_h8_fsum_deriv hy hy1 hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (n77_h8_fsum_deriv hy hy1 hw).fderiv) hx hx'
  have main : ∀ r : ℝ, (r : ℂ) ≠ 0 → (r : ℂ) ≠ 1 → (r : ℂ) * r ≠ 1 → (r : ℂ) * y ≠ 1 →
      n77_h8_fsum x y = 0 := by
    intro r h0 h1 hrr hry
    have hyr : y * r ≠ 1 := by rwa [mul_comm]
    rw [hconst hy hy1 ⟨hx, hx1, hxy⟩ ⟨h0, h1, hry⟩, n77_h8_fsum_symm,
      hconst h0 h1 ⟨hy, hy1, hyr⟩ ⟨h0, h1, hrr⟩, n77_h8_fsum_real]
  by_cases h2 : (2 : ℂ) * y = 1
  · refine main 3 (by norm_num) (by norm_num) (by norm_num) ?_
    intro h3
    push_cast at h3
    have : (1 : ℂ) = 0 := by linear_combination 2 * h3 - 3 * h2
    exact one_ne_zero this
  · exact main 2 (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h2)

end MockTheta.N77
