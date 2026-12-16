module

public import MockTheta.LemmaP189bd
import Mathlib.Tactic

/-!
# Lemma P189 (a) of v189, and the whole lemma

`g_i(τ) = e^{iV/(2τ)}((2/√3)^{1/2} + O(t))` for `0 ≤ σ ≤ λ`. Lemma P184 on the real line:
the integrand at `u = −π/6 + v` is `e^{iV/(2τ)}·A(v, τ)·e^{Ψ(v)/τ}`, with
`Ψ(v) = Φ_i(−π/6 + v) − iV/2` (the continuation of `Li₂` near the saddle) and the amplitude
`A = exp(log 1/(w; Q)_∞ − Li₂(z)/(2τ))`, `w = e^{−τ/2}z`, which tends to `(1 − z)^{−1/4}` at the
rate `|τ|` (Lemma P185 (b), a Taylor bound of `Li₂` on the disc of radius `4/5` about `e^{iπ/3}`).
Lemma P188 on `|v| ≤ 1/2`; the tail by Lemma P187 (a); the constant
`β^{−1/2}·e^{iπ/12} = (2/√3)^{1/2}` with `β = (√3/2)e^{iπ/6}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.V189

/-! ### The objects at the saddle `−π/6` -/

/-- `z(x) = i·e^{i(−π/6 + x)}`. -/
def zA (x : ℂ) : ℂ := I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + x))

/-- `Ψ(x) = Φ_i(−π/6 + x) − iV/2`, with the continuation of `Li₂`. -/
def PsiA (x : ℂ) : ℂ := PhiIc (((-(π / 6) : ℝ) : ℂ) + x) - V210.Vcl / 2 * I

/-- `a(x) = (1 − z(x))^{−1/4}`. -/
def aA (x : ℂ) : ℂ := cexp (-Complex.log (1 - zA x) / 4)

/-- `A(v, τ) = exp(log 1/(w; Q)_∞ − Li₂(z)/(2τ))`, `w = e^{−τ/2}z`, `z = z(v)`. -/
def AA (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (V210.logPoch (cexp (-τ / 2) * zA v) τ - V210.Li2 (zA v) / (2 * τ))

/-- `e^{iπ/3}`. -/
def ePi3 : ℂ := cexp (((π / 3 : ℝ) : ℂ) * I)

/-- The closed disc about `e^{iπ/3}` of radius `4/5`. -/
def Bd : Set ℂ := closedBall ePi3 (4 / 5)

lemma norm_ePi3 : ‖ePi3‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_one_sub_ePi3 : ‖1 - ePi3‖ = 1 := by
  rw [ePi3, norm_one_sub_exp, show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num

lemma mem_Bd {ξ : ℂ} (h : ξ ∈ Bd) : ξ ∈ Uslit ∧ 1 / 5 ≤ ‖ξ‖ ∧ 1 / 5 ≤ ‖1 - ξ‖ := by
  have hd : ‖ξ - ePi3‖ ≤ 4 / 5 := by simpa [Bd, dist_eq_norm] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_Ud]; right
    have him : |ξ.im - ePi3.im| ≤ 4 / 5 := by
      have := abs_im_le_norm (ξ - ePi3); rw [sub_im] at this; linarith
    have he : ePi3.im = √3 / 2 := by
      rw [ePi3, exp_pi_div_three]; simp
    have hs : 1.7 ≤ √3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [he] at him
    have := (abs_le.1 him).1
    intro h0; rw [h0] at this; linarith
  · have := norm_sub_norm_le ePi3 ξ
    rw [norm_ePi3, norm_sub_rev] at this; linarith
  · have := norm_sub_norm_le (1 - ePi3) (1 - ξ)
    rw [norm_one_sub_ePi3, show 1 - ePi3 - (1 - ξ) = ξ - ePi3 by ring] at this; linarith

lemma convex_Bd : Convex ℝ Bd := convex_closedBall _ _

lemma isCompact_Bd : IsCompact Bd := isCompact_closedBall _ _

lemma zA_real (v : ℝ) : zA v = cexp (((π / 3 + v : ℝ) : ℂ) * I) := by
  rw [zA, show ((-(π / 6) : ℝ) : ℂ) + (v : ℂ) = ((-(π / 6) + v : ℝ) : ℂ) by push_cast; ring,
    I_mul_exp]
  congr 3; ring

lemma norm_zA (v : ℝ) : ‖zA v‖ = 1 := by rw [zA_real]; exact Complex.norm_exp_ofReal_mul_I _

lemma zA_near {v : ℝ} (hv : |v| ≤ 1 / 2) : ‖zA v - ePi3‖ ≤ 1 / 2 := by
  have e : zA v - ePi3 = -(ePi3 * (1 - cexp ((v : ℂ) * I))) := by
    rw [zA_real, ePi3, mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, norm_neg, norm_mul, norm_ePi3, one_mul, norm_one_sub_exp]
  have := Real.abs_sin_le_abs (x := v / 2)
  rw [abs_div, abs_two] at this; linarith

lemma w_near {τ : ℂ} (hτ : ‖τ‖ ≤ 1 / 5) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cexp (-τ / 2) * z - z‖ ≤ ‖τ‖ := by
  rw [← sub_one_mul, norm_mul, hz, mul_one]
  have h : ‖-τ / 2‖ ≤ 1 := by rw [norm_div, norm_neg, Complex.norm_ofNat]; linarith
  have := Complex.norm_exp_sub_one_le h
  rw [norm_div, norm_neg, Complex.norm_ofNat] at this; linarith

lemma norm_w_le (τ : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cexp (-τ / 2) * z‖ = Real.exp (-(τ.re / 2)) := by
  rw [norm_mul, hz, mul_one, Complex.norm_exp]; congr 1; simp [neg_div]

/-! ### The amplitude: `|A(v, τ) − a(v)| ≤ K|τ|` for `|v| ≤ 1/2` -/

lemma continuousOn_log_one_sub : ContinuousOn (fun ξ : ℂ ↦ Complex.log (1 - ξ)) Bd :=
  fun ξ hξ ↦ ((continuousAt_clog (mem_Bd hξ).1).comp (by fun_prop)).continuousWithinAt

lemma hasDerivAt_fL {ξ : ℂ} (hξ : ξ ∈ Uslit) : HasDerivAt fL (deriv fL ξ) ξ :=
  (differentiableOn_fL.differentiableAt (isOpen_Ud.mem_nhds hξ)).hasDerivAt

lemma continuousOn_deriv_fL : ContinuousOn (deriv fL) Bd :=
  ((differentiableOn_fL.analyticOnNhd isOpen_Ud).deriv.continuousOn).mono
    fun _ h ↦ (mem_Bd h).1

lemma amp_boundA : ∃ K, ∀ τ : ℂ, τ ∈ Sec → ‖τ‖ ≤ 1 / 5 → ∀ v : ℝ, |v| ≤ 1 / 2 →
    ‖AA v τ - aA v‖ ≤ K * ‖τ‖ := by
  obtain ⟨M0', hM0'⟩ := isCompact_Bd.exists_bound_of_continuousOn continuousOn_log_one_sub
  obtain ⟨M2', hM2'⟩ := isCompact_Bd.exists_bound_of_continuousOn continuousOn_deriv_fL
  set M0 := max M0' 0
  set M2 := max M2' 0
  have hM0 : ∀ ξ ∈ Bd, ‖Complex.log (1 - ξ)‖ ≤ M0 := fun ξ h ↦ (hM0' ξ h).trans (le_max_left _ _)
  have hM2 : ∀ ξ ∈ Bd, ‖deriv fL ξ‖ ≤ M2 := fun ξ h ↦ (hM2' ξ h).trans (le_max_left _ _)
  set K1 := (M2 + M0 / 4) / 2 + 5 / 2 + 80 / 3
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨Real.exp (M0 / 4) * (K1 * Real.exp K1), fun τ hSec hτ v hv ↦ ?_⟩
  have hτ0 : τ ≠ 0 := fun h ↦ by have := hSec.1; rw [h, Complex.zero_re] at this; linarith
  have hnτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  set z := zA v with hzdef
  set w := cexp (-τ / 2) * z with hwdef
  have hz1 : ‖z‖ = 1 := norm_zA v
  have hzB : z ∈ Bd := by
    simp only [Bd, mem_closedBall, dist_eq_norm]; linarith [zA_near hv]
  have hwz : ‖w - z‖ ≤ ‖τ‖ := w_near hτ hz1
  have hwB : w ∈ Bd := by
    simp only [Bd, mem_closedBall, dist_eq_norm]
    have := norm_add_le (w - z) (z - ePi3)
    rw [sub_add_sub_cancel] at this; linarith [zA_near hv]
  obtain ⟨hzU, hz0, hz1'⟩ := mem_Bd hzB
  obtain ⟨hwU, hw0, hw1'⟩ := mem_Bd hwB
  have hwn : ‖w‖ < 1 := by
    rw [hwdef, norm_w_le τ hz1]; exact Real.exp_lt_one_iff.2 (by linarith [hSec.1])
  have hzne : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hz1'; linarith
  have hwne : w ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at hw1'; linarith
  have hzne0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz0; linarith
  -- second-order Taylor bound for `Li₂`
  have hE2 : ‖Li2c w - Li2c z - fL z * (w - z)‖ ≤ M2 * ‖w - z‖ * ‖w - z‖ := by
    have hseg : segment ℝ z w ⊆ Bd := convex_Bd.segment_subset hzB hwB
    have hfl : ∀ ξ ∈ segment ℝ z w, ‖fL ξ - fL z‖ ≤ M2 * ‖w - z‖ := fun ξ hξ ↦ by
      have h1 := convex_Bd.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (hasDerivAt_fL (mem_Bd hx).1).hasDerivWithinAt) hM2 hzB (hseg hξ)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      rw [segment_eq_image'] at hξ
      obtain ⟨θ, hθ, rfl⟩ := hξ
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have h := (convex_segment z w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ξ ↦ Li2c ξ - fL z * ξ) (f' := fun ξ ↦ fL ξ - fL z)
      (fun x hx ↦ (((hasDerivAt_Li2c (mem_Bd (hseg hx)).1).sub
        ((hasDerivAt_id x).const_mul (fL z))).congr_deriv (by simp)).hasDerivWithinAt)
      hfl (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
    convert h using 2; ring
  have hLi : V210.Li2 w - V210.Li2 z = Li2c w - Li2c z := by
    rw [Li2c_eq_Li2 hwn.le hwne, Li2c_eq_Li2 hz1.le hzne]
  -- `e^{−τ/2} − 1 = −τ/2 + E3`
  set E3 := cexp (-τ / 2) - 1 - (-τ / 2)
  have hE3 : ‖E3‖ ≤ ‖τ‖ ^ 2 / 4 := by
    have h : ‖-τ / 2‖ ≤ 1 := by rw [norm_div, norm_neg, Complex.norm_ofNat]; linarith
    have := Complex.norm_exp_sub_one_sub_id_le h
    rw [norm_div, norm_neg, Complex.norm_ofNat] at this; linarith
  have hfz : fL z * (w - z) = -Complex.log (1 - z) * E3 + τ / 2 * Complex.log (1 - z) := by
    rw [fL_eq hzne0, hwdef]; simp only [E3]; field_simp; ring
  -- the three terms
  set D := (V210.Li2 w - V210.Li2 z) / (2 * τ) - Complex.log (1 - z) / 4 +
    (Complex.log (1 - z) - Complex.log (1 - w)) / 2 + Rrem w τ with hDdef
  have hT1 : ‖(V210.Li2 w - V210.Li2 z) / (2 * τ) - Complex.log (1 - z) / 4‖ ≤
      (M2 + M0 / 4) / 2 * ‖τ‖ := by
    have e : (V210.Li2 w - V210.Li2 z) / (2 * τ) - Complex.log (1 - z) / 4 =
        ((Li2c w - Li2c z - fL z * (w - z)) - Complex.log (1 - z) * E3) / (2 * τ) := by
      rw [hLi, show Li2c w - Li2c z = (Li2c w - Li2c z - fL z * (w - z)) + fL z * (w - z) by ring,
        hfz]
      field_simp; ring
    rw [e, norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    have h1 := norm_sub_le (Li2c w - Li2c z - fL z * (w - z)) (Complex.log (1 - z) * E3)
    rw [norm_mul] at h1
    have h2 : M2 * ‖w - z‖ * ‖w - z‖ ≤ M2 * ‖τ‖ * ‖τ‖ := by gcongr
    have h3 : ‖Complex.log (1 - z)‖ * ‖E3‖ ≤ M0 * (‖τ‖ ^ 2 / 4) :=
      mul_le_mul (hM0 z hzB) hE3 (norm_nonneg _) (le_max_right _ _)
    nlinarith
  have hT2 : ‖(Complex.log (1 - z) - Complex.log (1 - w)) / 2‖ ≤ 5 / 2 * ‖τ‖ := by
    have h := convex_Bd.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun ξ ↦ Complex.log (1 - ξ)) (f' := fun ξ ↦ -(1 - ξ)⁻¹) (C := 5)
      (fun x hx ↦ ((((hasDerivAt_id x).const_sub 1).clog (mem_Bd hx).1).congr_deriv
        (by simp; ring)).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [norm_neg, norm_inv, inv_le_comm₀ (by linarith [(mem_Bd hx).2.2]) (by norm_num)]
        linarith [(mem_Bd hx).2.2]) hwB hzB
    rw [norm_div, Complex.norm_ofNat]
    have : ‖z - w‖ ≤ ‖τ‖ := by rw [norm_sub_rev]; exact hwz
    nlinarith
  have hT3 : ‖Rrem w τ‖ ≤ 80 / 3 * ‖τ‖ := by
    refine (norm_Rrem_le hSec hwn.le hwne).trans ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hD : ‖D‖ ≤ K1 * ‖τ‖ := by
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le ((V210.Li2 w - V210.Li2 z) / (2 * τ) - Complex.log (1 - z) / 4)
      ((Complex.log (1 - z) - Complex.log (1 - w)) / 2)
    simp only [K1]; nlinarith
  -- `A = a·e^D`
  have hAa : AA v τ = aA v * cexp D := by
    rw [AA, aA, ← Complex.exp_add, logPoch_formula hSec hwn]
    congr 1; simp only [hDdef, hzdef, hwdef]; ring
  rw [hAa, show aA v * cexp D - aA v = aA v * (cexp D - 1) by ring, norm_mul]
  have ha : ‖aA v‖ ≤ Real.exp (M0 / 4) := by
    rw [aA, Complex.norm_exp]; apply Real.exp_le_exp.2
    have := hM0 z hzB
    calc (-Complex.log (1 - zA v) / 4).re ≤ ‖-Complex.log (1 - zA v) / 4‖ := Complex.re_le_norm _
      _ = ‖Complex.log (1 - z)‖ / 4 := by rw [norm_div, norm_neg, Complex.norm_ofNat]
      _ ≤ M0 / 4 := by linarith
  have hexp : ‖cexp D - 1‖ ≤ K1 * ‖τ‖ * Real.exp K1 := by
    refine (norm_exp_sub_one_le' D).trans ?_
    have h1 : ‖D‖ ≤ K1 := hD.trans (by nlinarith)
    gcongr
  calc _ ≤ Real.exp (M0 / 4) * (K1 * ‖τ‖ * Real.exp K1) := by gcongr
    _ = _ := by ring

/-! ### The hypotheses of Lemma P188 -/

/-- The sector part used: `0 ≤ σ ≤ λ`, `t ≤ 1/20`. -/
def TA : Set ℂ := {τ | 0 < τ.re ∧ 0 ≤ τ.im ∧ τ.im ≤ √15 * τ.re ∧ τ.re ≤ 1 / 20}

lemma TA_sec {τ : ℂ} (h : τ ∈ TA) : τ ∈ Sec :=
  ⟨h.1, by rw [abs_of_nonneg h.2.1]; exact h.2.2.1⟩

lemma TA_norm_le {τ : ℂ} (h : τ ∈ TA) : ‖τ‖ ≤ 4 * τ.re := by
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have him : τ.im ^ 2 ≤ 15 * τ.re ^ 2 := by
    have := pow_le_pow_left₀ h.2.1 h.2.2.1 2; nlinarith
  rw [← Real.sqrt_sq (by linarith [h.1] : 0 ≤ 4 * τ.re), Complex.norm_def]
  exact Real.sqrt_le_sqrt (by rw [Complex.normSq_apply]; nlinarith)

lemma TA_norm_le' {τ : ℂ} (h : τ ∈ TA) : ‖τ‖ ≤ 1 / 5 := by
  have := TA_norm_le h; linarith [h.2.2.2]

lemma TA_ne {τ : ℂ} (h : τ ∈ TA) : τ ≠ 0 := fun h0 ↦ by
  have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this

lemma continuous_zA : Continuous zA := by unfold zA; fun_prop

lemma zA_zero : zA 0 = ePi3 := by
  have := zA_real 0; push_cast at this; rw [this, ePi3]; congr 2; push_cast; ring

lemma ePi3_mem : ePi3 ∈ Bd := mem_closedBall_self (by norm_num)

lemma ev_zA : ∀ᶠ x in 𝓝 (0 : ℂ), zA x ∈ Uslit :=
  continuous_zA.continuousAt.preimage_mem_nhds (by
    rw [zA_zero]; exact isOpen_Ud.mem_nhds (mem_Bd ePi3_mem).1)

lemma zA_mem_Bd {v : ℝ} (hv : |v| ≤ 1 / 2) : zA v ∈ Bd := by
  simp only [Bd, mem_closedBall, dist_eq_norm]; linarith [zA_near hv]

lemma hasDerivAt_PsiA {x : ℂ} (hx : zA x ∈ Uslit) :
    HasDerivAt PsiA (PhiI' (((-(π / 6) : ℝ) : ℂ) + x)) x :=
  ((hasDerivAt_PhiIc hx).comp_const_add _ x).sub_const _

lemma differentiableAt_aA {x : ℂ} (hx : zA x ∈ Uslit) : DifferentiableAt ℂ aA x := by
  have hz : DifferentiableAt ℂ zA x := by unfold zA; fun_prop
  exact (((differentiableAt_const _).sub hz).clog hx).neg.div_const 4 |>.cexp

lemma analyticAt_PsiA : AnalyticAt ℂ PsiA 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    (ev_zA.mono fun _ hx ↦ (hasDerivAt_PsiA hx).differentiableAt)

lemma analyticAt_aA : AnalyticAt ℂ aA 0 :=
  analyticAt_iff_eventually_differentiableAt.2 (ev_zA.mono fun _ hx ↦ differentiableAt_aA hx)

lemma continuousOn_PsiA : ContinuousOn (fun v : ℝ ↦ PsiA v) (Icc (-(1 / 2)) (1 / 2)) :=
  fun _ hv ↦ ((hasDerivAt_PsiA (mem_Bd (zA_mem_Bd (abs_le.2 hv))).1).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

lemma continuousOn_aA : ContinuousOn (fun v : ℝ ↦ aA v) (Icc (-(1 / 2)) (1 / 2)) :=
  fun _ hv ↦ ((differentiableAt_aA (mem_Bd (zA_mem_Bd (abs_le.2 hv))).1).continuousAt.comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

lemma PsiA_zero : PsiA 0 = 0 := by
  obtain ⟨-, -, -, hval, -, -⟩ := lemmaP187_a
  rw [PsiA, add_zero, hval, sub_self]

lemma deriv_PsiA_zero : deriv PsiA 0 = 0 := by
  obtain ⟨-, -, -, -, hd1, -⟩ := lemmaP187_a
  have h0 : zA 0 ∈ Uslit := by rw [zA_zero]; exact (mem_Bd ePi3_mem).1
  have h1 := hasDerivAt_PsiA h0
  rw [add_zero] at h1
  rw [h1.deriv]
  have h0' : I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) ∈ Uslit := by
    have e : zA 0 = I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) := by simp only [zA, add_zero]
    rw [← e]; exact h0
  exact (hasDerivAt_PhiIc h0').unique hd1

/-- `β = (√3/2)·e^{iπ/6}`. -/
def βA : ℂ := ((√3 / 2 : ℝ) : ℂ) * cexp (((π / 6 : ℝ) : ℂ) * I)

lemma deriv2_PsiA_zero : deriv (deriv PsiA) 0 = -βA := by
  obtain ⟨-, -, -, -, -, hd2⟩ := lemmaP187_a
  have h' : HasDerivAt PhiI' (-βA) (((-(π / 6) : ℝ) : ℂ) + 0) := by
    rw [add_zero, βA, ← neg_mul]; exact hd2
  have he : deriv PsiA =ᶠ[𝓝 0] fun x ↦ PhiI' (((-(π / 6) : ℝ) : ℂ) + x) :=
    ev_zA.mono fun x hx ↦ (hasDerivAt_PsiA hx).deriv
  rw [he.deriv_eq]
  exact (h'.comp_const_add _ 0).deriv

lemma PhiI_shift_re (v : ℝ) :
    (PhiI (((-(π / 6) : ℝ) : ℂ) + v)).re ≤ -(3 / 8) * v ^ 2 ∧
    ((PhiI (((-(π / 6) : ℝ) : ℂ) + v)).im - V210.Vcl / 2 ≤ 0) := by
  obtain ⟨h1, -, h3, -⟩ := lemmaP187_a
  rw [← Complex.ofReal_add]
  refine ⟨by have := h1 (-(π / 6) + v); ring_nf at this ⊢; linarith, ?_⟩
  linarith [(abs_le.1 (h3 (-(π / 6) + v)).2).2]

/-- `Re((Φ_i(−π/6 + v) − iV/2)/τ) ≤ −(3/32)v²/|τ|` on the sector part. -/
lemma re_shift_le {τ : ℂ} (hτ : τ ∈ TA) (v : ℝ) :
    ((PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I) / τ).re ≤
      -(3 / 32) * v ^ 2 / ‖τ‖ := by
  obtain ⟨h1, h2⟩ := PhiI_shift_re v
  set z := PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I
  have e1 : ((V210.Vcl : ℂ) / 2 * I).re = 0 := by simp
  have e2 : ((V210.Vcl : ℂ) / 2 * I).im = V210.Vcl / 2 := by simp
  have hzr : z.re ≤ -(3 / 8) * v ^ 2 := by simp only [z]; rw [sub_re, e1]; linarith
  have hzi : z.im ≤ 0 := by simp only [z]; rw [sub_im, e2]; linarith
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 (TA_ne hτ)
  have hre := TA_norm_le hτ
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div, div_le_div_iff₀ (by positivity) hN]
  have : z.re * τ.re ≤ -(3 / 8) * v ^ 2 * (‖τ‖ / 4) := by
    have : z.re * τ.re ≤ -(3 / 8) * v ^ 2 * τ.re := mul_le_mul_of_nonneg_right hzr hτ.1.le
    nlinarith [sq_nonneg v]
  have : z.im * τ.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hzi hτ.2.1
  nlinarith

lemma PsiA_real {v : ℝ} (hv : |v| ≤ 1 / 2) :
    PsiA v = PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I := by
  have hB := mem_Bd (zA_mem_Bd hv)
  have hne : zA v ≠ 1 := fun h ↦ by have := hB.2.2; rw [h, sub_self, norm_zero] at this; linarith
  rw [PsiA, PhiIc_eq (by simp) hne]

lemma re_PsiA {τ : ℂ} (hτ : τ ∈ TA) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    (PsiA v / τ).re ≤ -(3 / 32) * v ^ 2 / ‖τ‖ := by
  rw [PsiA_real hv]; exact re_shift_le hτ v

/-! ### Continuity of the amplitude -/

lemma norm_Li2_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
  rw [norm_div, norm_pow, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma continuous_AA {τ : ℂ} (hτ : 0 < τ.re) : Continuous fun v : ℝ ↦ AA v τ := by
  have h1 : Continuous fun v : ℝ ↦ V210.logPoch (cexp (-τ / 2) * zA v) τ := by
    have := continuousOn_logPoch hτ (ρ := Real.exp (-(τ.re / 2))) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))
    exact this.comp_continuous
      (continuous_const.mul (continuous_zA.comp Complex.continuous_ofReal)) fun v ↦ by
      simp only [mem_closedBall, dist_zero_right]; rw [norm_w_le τ (norm_zA v)]
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (zA v) :=
    continuousOn_Li2.comp_continuous (continuous_zA.comp Complex.continuous_ofReal) fun v ↦ by
      simp only [mem_closedBall, dist_zero_right]; rw [norm_zA]
  unfold AA; fun_prop

/-! ### The integrand of Lemma P184 at the saddle -/

lemma integrand_eqA {τ : ℂ} (hτ : 0 < τ.re) (v : ℝ) :
    cexp (-(((-(π / 6) + v : ℝ) : ℂ)) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - I * cexp (-τ / 2 + I * ((-(π / 6) + v : ℝ) : ℂ)) *
          cexp (-2 * τ) ^ k))⁻¹ =
      cexp (V210.Vcl / 2 * I / τ) *
        (AA v τ * cexp ((PhiI (((-(π / 6) : ℝ) : ℂ) + v) - V210.Vcl / 2 * I) / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw : I * cexp (-τ / 2 + I * ((-(π / 6) + v : ℝ) : ℂ)) = cexp (-τ / 2) * zA v := by
    rw [zA, Complex.exp_add]; push_cast; ring
  have hwn : ‖cexp (-τ / 2) * zA v‖ < 1 := by
    rw [norm_w_le τ (norm_zA v)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hwn (norm_Q_lt hτ)
  simp_rw [hw]
  rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]
  change _ * cexp (V210.logPoch _ τ) = _
  simp only [AA, PhiI, ← Complex.exp_add]
  congr 1
  simp only [zA]
  push_cast
  field_simp
  ring

/-! ### The tail `|v| ≥ 1/2` -/

/-- A sum bounded termwise by `1/(m + 1)²` and by `a/(m + 1)`. -/
lemma tsum_le_of_two_bounds {f : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hf0 : ∀ m, 0 ≤ f m) (hf1 : ∀ m, f m ≤ 1 / ((m : ℝ) + 1) ^ 2)
    (hfa : ∀ m, f m ≤ a / ((m : ℝ) + 1)) : ∑' m, f m ≤ a * (3 + Real.log (1 / a)) := by
  have hs : Summable f := Summable.of_nonneg_of_le hf0 hf1 summable_inv_sq'
  set N := ⌊1 / a⌋₊
  rw [← hs.sum_add_tsum_nat_add N]
  have h1 : ∑ m ∈ Finset.range N, f m ≤ a * (1 + Real.log (1 / a)) := by
    calc ∑ m ∈ Finset.range N, f m ≤ ∑ m ∈ Finset.range N, a / ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun m _ ↦ hfa m
      _ = a * (harmonic N : ℝ) := by
          rw [harmonic]; push_cast; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [div_eq_mul_inv]
      _ ≤ a * (1 + Real.log (1 / a)) := by
          refine mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log N).trans ?_) ha.le
          refine add_le_add le_rfl ?_
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · rw [h0, Nat.cast_zero, Real.log_zero]
            exact Real.log_nonneg (by rw [le_div_iff₀ ha]; linarith)
          · exact Real.log_le_log (by exact_mod_cast h0) (Nat.floor_le (by positivity))
  have h2 : ∑' m : ℕ, f (m + N) ≤ 2 * a := by
    refine (hs.comp_injective (add_left_injective N)).tsum_le_tsum (f := fun m ↦ f (m + N))
      (fun m ↦ (hf1 (m + N)).trans_eq (by push_cast; rfl)) ?_ |>.trans
      ((tail_inv_sq_le N).trans ?_)
    · exact (summable_inv_sq'.comp_injective (add_left_injective N)).congr fun m ↦ by
        simp only [Function.comp]
    · have hN : 1 / a < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ ha] at hN; nlinarith
  linarith

lemma norm_exp_sub_one_le_two {x : ℂ} (hx : x.re ≤ 0) : ‖cexp x - 1‖ ≤ 2 * ‖x‖ := by
  by_cases h : ‖x‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  · push Not at h
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    have : Real.exp x.re ≤ 1 := Real.exp_le_one_iff.2 hx
    linarith

lemma norm_Li2_sub_le' {τ : ℂ} (hτ : 0 < τ.re) (hτ1 : ‖τ‖ ≤ 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖V210.Li2 (cexp (-τ / 2) * z) - V210.Li2 z‖ ≤
      2 * (‖τ‖ / 2 * (3 + Real.log (1 / (‖τ‖ / 2)))) := by
  have hτ0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h ↦ by simp [h] at hτ
  have hr : ‖cexp (-τ / 2) * z‖ ≤ 1 := by
    rw [norm_w_le τ hz]; exact Real.exp_le_one_iff.2 (by linarith)
  have hs1 := summable_Li2_circle hr
  have hs2 := summable_Li2_circle hz.le
  rw [V210.Li2, V210.Li2, ← hs1.tsum_sub hs2]
  set g : ℕ → ℝ := fun m ↦ ‖cexp (-((m : ℂ) + 1) * τ / 2) - 1‖ / ((m : ℝ) + 1) ^ 2
  have hterm : ∀ m : ℕ, ‖(cexp (-τ / 2) * z) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
      z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ = g m := fun m ↦ by
    simp only [g]
    rw [mul_pow, ← Complex.exp_nat_mul, ← sub_div, ← sub_one_mul, norm_div, norm_mul, norm_pow,
      hz, one_pow, mul_one, show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    push_cast; ring_nf
  have hsn : Summable fun m : ℕ ↦ ‖(cexp (-τ / 2) * z) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
      z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ := (hs1.sub hs2).norm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  simp_rw [hterm]
  have hre : ∀ m : ℕ, (-((m : ℂ) + 1) * τ / 2).re ≤ 0 := fun m ↦ by
    have : (-((m : ℂ) + 1) * τ / 2).re = -(((m : ℝ) + 1) * τ.re) / 2 := by simp; ring
    rw [this]; have : 0 < ((m : ℝ) + 1) * τ.re := by positivity
    linarith
  have hb := tsum_le_of_two_bounds (f := fun m ↦ g m / 2) (a := ‖τ‖ / 2) (by positivity)
    (by linarith) (fun m ↦ by positivity) (fun m ↦ by
      simp only [g]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := norm_sub_le (cexp (-((m : ℂ) + 1) * τ / 2)) 1
      rw [norm_one, Complex.norm_exp] at this
      have : Real.exp (-((m : ℂ) + 1) * τ / 2).re ≤ 1 := Real.exp_le_one_iff.2 (hre m)
      nlinarith [sq_nonneg ((m : ℝ) + 1)]) (fun m ↦ by
      simp only [g]
      have h1 := norm_exp_sub_one_le_two (hre m)
      have h2 : ‖-((m : ℂ) + 1) * τ / 2‖ = ((m : ℝ) + 1) * ‖τ‖ / 2 := by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat,
          show ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h2] at h1
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hτ0])
  have e : ∑' m, g m = 2 * ∑' m, g m / 2 := by rw [tsum_div_const]; ring
  rw [e]; linarith

/-- `|A(v, τ)| ≤ B₀/|τ|²` on the whole line. -/
lemma norm_AA_le {τ : ℂ} (hτ : τ ∈ TA) (v : ℝ) :
    ‖AA v τ‖ ≤ Real.exp (41 / 6) * 32 / ‖τ‖ ^ 2 := by
  have hN : 0 < ‖τ‖ := norm_pos_iff.2 (TA_ne hτ)
  have hN5 := TA_norm_le' hτ
  have hN4 := TA_norm_le hτ
  have hSec := TA_sec hτ
  set z := zA v
  set w := cexp (-τ / 2) * z with hwdef
  have hz1 : ‖z‖ = 1 := norm_zA v
  have hwn : ‖w‖ = Real.exp (-(τ.re / 2)) := norm_w_le τ hz1
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith [hτ.1])
  have h1w : ‖τ‖ / 16 ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hwn] at this
    have := one_sub_exp_neg_ge (L := τ.re / 2) (by linarith [hτ.1]) (by linarith [hτ.2.2.2])
    linarith
  have e : AA v τ = cexp ((V210.Li2 w - V210.Li2 z) / (2 * τ) - Complex.log (1 - w) / 2 +
      Rrem w τ) := by
    rw [AA, logPoch_formula hSec hw1]; congr 1; ring
  rw [e, Complex.norm_exp]
  simp only [add_re, sub_re]
  have hA : ((V210.Li2 w - V210.Li2 z) / (2 * τ)).re ≤ 3 / 2 + Real.log (2 / ‖τ‖) := by
    have hL := norm_Li2_sub_le' hτ.1 (by linarith) hz1
    have h2 : 1 / (‖τ‖ / 2) = 2 / ‖τ‖ := by field_simp
    rw [h2] at hL
    calc _ ≤ ‖(V210.Li2 w - V210.Li2 z) / (2 * τ)‖ := Complex.re_le_norm _
      _ = ‖V210.Li2 w - V210.Li2 z‖ / (2 * ‖τ‖) := by
          rw [norm_div, norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * (‖τ‖ / 2 * (3 + Real.log (2 / ‖τ‖))) / (2 * ‖τ‖) := by gcongr
      _ = (3 + Real.log (2 / ‖τ‖)) / 2 := by field_simp
      _ ≤ _ := by
          have : 0 ≤ Real.log (2 / ‖τ‖) := Real.log_nonneg (by rw [le_div_iff₀ hN]; linarith)
          linarith
  have hB : (Complex.log (1 - w) / 2).re ≥ -Real.log (16 / ‖τ‖) := by
    have : (Complex.log (1 - w) / 2).re = Real.log ‖1 - w‖ / 2 := by simp [Complex.log_re]
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (‖τ‖ / 16) = -Real.log (16 / ‖τ‖) := by
      rw [← Real.log_inv]; congr 1; field_simp
    have : 0 ≤ Real.log (16 / ‖τ‖) := Real.log_nonneg (by rw [le_div_iff₀ hN]; linarith)
    linarith
  have hC : (Rrem w τ).re ≤ 16 / 3 :=
    (Complex.re_le_norm _).trans (norm_Rrem_le_const hSec (by rw [hwn]))
  calc Real.exp _ ≤ Real.exp (41 / 6 + Real.log (2 / ‖τ‖) + Real.log (16 / ‖τ‖)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (41 / 6) * (2 / ‖τ‖) * (16 / ‖τ‖) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
          Real.exp_log (by positivity)]
    _ = _ := by field_simp; ring

/-- The part of the integral outside `[−1/2, 1/2]`. -/
lemma tail_half {h : ℝ → ℂ} {B c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hT1 : T ≤ 1)
    (hcont : Continuous h) (hb : ∀ v, ‖h v‖ ≤ B / T ^ 2 * Real.exp (-(c * v ^ 2) / T)) :
    Integrable h ∧ ‖(∫ v, h v) - ∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v‖ ≤
      B * (24 * 8 ^ 4 / c ^ 4) * √(2 * π / c) * (T * √T) := by
  have h0 : 0 ≤ B / T ^ 2 :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (Real.exp_pos _)
  have hB : 0 ≤ B := by
    have := mul_nonneg h0 (sq_nonneg T); rwa [div_mul_cancel₀ _ (by positivity)] at this
  set B' := B / T ^ 2
  have hB' : 0 ≤ B' := by positivity
  have hgi : Integrable fun v : ℝ ↦ B' * Real.exp (-(c / T) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul B'
  have hi : Integrable h := hgi.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ (hb v).trans_eq (by congr 2; ring))
  refine ⟨hi, ?_⟩
  set e0 := Real.exp (-(c / (8 * T)))
  have hg2 : Integrable fun v : ℝ ↦ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsplit : (∫ v, h v) - ∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v =
      ∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, h v := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit]
  have hpt : ∀ v ∈ (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ,
      ‖h v‖ ≤ B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) := by
    intro v hv
    have hv1 : 1 / 4 ≤ v ^ 2 := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h <;> nlinarith
    refine (hb v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_le_iff₀ hT]
    have : -(c / (8 * T)) * T = -(c / 8) := by field_simp
    have : -(c / (2 * T)) * v ^ 2 * T = -(c / 2) * v ^ 2 := by field_simp
    nlinarith
  have hx0 : 0 < c / (8 * T) := by positivity
  have he0 : e0 ≤ 24 * 8 ^ 4 / c ^ 4 * T ^ 4 := by
    have h4 := Real.pow_div_factorial_le_exp _ hx0.le 4
    simp only [Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one] at h4
    have he : e0 * Real.exp (c / (8 * T)) = 1 := by rw [← Real.exp_add]; simp
    have hx : (c / (8 * T)) ^ 4 * (24 * 8 ^ 4 / c ^ 4 * T ^ 4) = 24 := by field_simp
    have hx4 : 0 < (c / (8 * T)) ^ 4 := by positivity
    have : (c / (8 * T)) ^ 4 * e0 ≤ 24 := by
      have := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(c / (8 * T)))).le
      norm_num at this ⊢; nlinarith
    nlinarith
  calc ‖∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, h v‖
      ≤ ∫ v in (Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        norm_integral_le_of_norm_le hg2.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, B' * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        setIntegral_le_integral hg2 (ae_of_all _ fun _ ↦ by positivity)
    _ = B' * e0 * √(2 * π / c * T) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
    _ ≤ B / T ^ 2 * (24 * 8 ^ 4 / c ^ 4 * T ^ 4) * (√(2 * π / c) * √T) := by
        rw [Real.sqrt_mul (by positivity)]; gcongr
    _ = B * (24 * 8 ^ 4 / c ^ 4) * √(2 * π / c) * (T * √T) * T := by field_simp
    _ ≤ B * (24 * 8 ^ 4 / c ^ 4) * √(2 * π / c) * (T * √T) := by
        have : 0 ≤ B * (24 * 8 ^ 4 / c ^ 4) * √(2 * π / c) * (T * √T) := by positivity
        nlinarith

/-! ### The constant -/

lemma aA_zero : aA 0 = cexp (((π / 12 : ℝ) : ℂ) * I) := by
  have hp := Real.pi_pos
  rw [aA, zA_zero, ePi3, one_sub_w0, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  congr 1; push_cast; ring

lemma βA_eq : βA = cexp (((Real.log (√3 / 2) : ℝ) : ℂ) + ((π / 6 : ℝ) : ℂ) * I) := by
  rw [βA, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]

lemma log_βA : Complex.log βA = ((Real.log (√3 / 2) : ℝ) : ℂ) + ((π / 6 : ℝ) : ℂ) * I := by
  have hp := Real.pi_pos
  rw [βA_eq, Complex.log_exp (by simp; linarith) (by simp; linarith)]

/-- `x^{−1/2}·(x/β)^{1/2}·a(0) = (2/√3)^{1/2}` for `x` in the closed first quadrant. -/
lemma main_constA {x : ℂ} (hx0 : x ≠ 0) (hre : 0 ≤ x.re) (him : 0 ≤ x.im) :
    x ^ (-(1 / 2 : ℂ)) * ((x / βA) ^ (1 / 2 : ℂ) * aA 0) = ((√(2 / √3) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hβ0 : βA ≠ 0 := by rw [βA_eq]; exact Complex.exp_ne_zero _
  have ha0 : 0 ≤ Complex.arg x := Complex.arg_nonneg_iff.2 him
  have ha1 : Complex.arg x ≤ π / 2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl hre)
  have hlog : Complex.log (x / βA) = Complex.log x - Complex.log βA := by
    have e : x / βA = cexp (Complex.log x - Complex.log βA) := by
      rw [Complex.exp_sub, Complex.exp_log hx0, Complex.exp_log hβ0]
    rw [e, Complex.log_exp]
    · rw [sub_im, Complex.log_im, log_βA]; simp; linarith
    · rw [sub_im, Complex.log_im, log_βA]; simp; linarith
  rw [Complex.cpow_def_of_ne_zero hx0, Complex.cpow_def_of_ne_zero (div_ne_zero hx0 hβ0), hlog,
    aA_zero, ← Complex.exp_add, ← Complex.exp_add, log_βA]
  have e2 : √(2 / √3) = Real.exp (-(Real.log (√3 / 2)) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
      show 2 / √3 = (√3 / 2)⁻¹ by rw [inv_div], Real.log_inv]
    congr 1; ring
  rw [e2, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-! ### Lemma P189 (a) -/

lemma continuous_PhiI_shift : Continuous fun v : ℝ ↦ PhiI (((-(π / 6) : ℝ) : ℂ) + v) := by
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (zA v) :=
    continuousOn_Li2.comp_continuous (continuous_zA.comp Complex.continuous_ofReal) fun v ↦ by
      simp only [mem_closedBall, dist_zero_right]; rw [norm_zA]
  change Continuous fun v : ℝ ↦ -(((-(π / 6) : ℝ) : ℂ) + v) ^ 2 / 2 + V210.Li2 (zA v) / 2
  fun_prop

/-- **Lemma P189 (a)** of v189.

[formalises: v189 Lemma P189 (a)]

Scope: `t₀ = 1/20`; for `τ = t(1 + iσ)` with `0 < t ≤ 1/20` and `0 ≤ σ ≤ λ = √15`,
`g_i(τ) = e^{iV/(2τ)}·((2/√3)^{1/2} + ε)` with `|ε| ≤ Ct`, `g_i = gc i` the series, `V = Cl₂(π/3)`
(`Vcl`). The proof uses Lemma P184 on the real line, where `w = i·e^{−τ/2+iu}` (the factor
`e^{−τ/2}` is the shift `ℝ + iτ/2` of the text), so no contour is moved: the integrand is
`e^{iV/(2τ)}·A(v, τ)·e^{Ψ(v)/τ}` with `Ψ(v) = Φ_i(−π/6 + v) − iV/2` and
`A = exp(log 1/(w; Q)_∞ − Li₂(z)/(2τ))`, `z = i·e^{i(−π/6+v)}`, and `A → a = (1 − z)^{−1/4}`
(`|A − a| ≤ K|τ|` for `|v| ≤ 1/2`, from Lemma P185 (b) and a second-order Taylor bound of `Li₂`
on a disc about `e^{iπ/3}`; `a(0) = e^{iπ/12}` as in the text). Lemma P188 on `|v| ≤ 1/2` with
`β = (√3/2)e^{iπ/6}`, `κ = 3/32`; the rest of the line by Lemma P187 (a) and `|A| ≤ C|τ|^{−2}`. -/
theorem lemmaP189_a : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 20 → 0 ≤ σ → σ ≤ √15 → ∃ ε : ℂ,
    ‖ε‖ ≤ C * t ∧ gc I (t * (1 + σ * I)) =
      cexp (I * V210.Vcl / (2 * (t * (1 + σ * I)))) * (((√(2 / √3) : ℝ) : ℂ) + ε) := by
  obtain ⟨K, hK⟩ := amp_boundA
  obtain ⟨C1, hC1⟩ := laplace_bound (Ψ := PsiA) (a := aA) (A := AA) (β := βA) (δ := 1 / 2)
    (κ := 3 / 32) (K := K) (T := TA) (by norm_num) (by norm_num) continuousOn_PsiA
    continuousOn_aA analyticAt_PsiA analyticAt_aA PsiA_zero deriv_PsiA_zero deriv2_PsiA_zero
    (fun _ h ↦ TA_ne h) (fun _ h _ hv ↦ re_PsiA h hv) (fun _ h ↦ (continuous_AA h.1).continuousOn)
    (fun τ h v hv ↦ hK τ (TA_sec h) (TA_norm_le' h) v hv)
  set Ct := Real.exp (41 / 6) * 32 * (24 * 8 ^ 4 / (3 / 32) ^ 4) * √(2 * π / (3 / 32))
  refine ⟨4 * ((|C1| + Ct) / √(2 * π)), fun t σ ht ht20 hσ0 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hτT : τ ∈ TA := ⟨by rw [hre]; exact ht, by rw [him]; positivity,
    by rw [him, hre]; nlinarith, by rw [hre]; exact ht20⟩
  have hτ0 := TA_ne hτT
  set N := ‖τ‖ with hNdef
  have hN : 0 < N := norm_pos_iff.2 hτ0
  have hN4 : N ≤ 4 * t := hre ▸ TA_norm_le hτT
  have hN1 : N ≤ 1 := by linarith [TA_norm_le' hτT]
  obtain ⟨-, hL⟩ := hC1 τ hτT hN1
  rw [← hNdef] at hL
  set h : ℝ → ℂ := fun v ↦ AA v τ * cexp ((PhiI (((-(π / 6) : ℝ) : ℂ) + v) -
    V210.Vcl / 2 * I) / τ) with hh
  have hcont : Continuous h :=
    (continuous_AA hτT.1).mul (((continuous_PhiI_shift.sub continuous_const).div_const τ).cexp)
  have hb : ∀ v, ‖h v‖ ≤ Real.exp (41 / 6) * 32 / N ^ 2 * Real.exp (-((3 / 32) * v ^ 2) / N) :=
    fun v ↦ by
      rw [hh, norm_mul, Complex.norm_exp]
      gcongr
      · exact norm_AA_le hτT v
      · rw [show -((3 / 32) * v ^ 2) / N = -(3 / 32) * v ^ 2 / ‖τ‖ by rw [hNdef]; ring]
        exact re_shift_le hτT v
  obtain ⟨-, htail⟩ := tail_half (by norm_num) hN hN1 hcont hb
  have hg : gc I τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * (cexp (V210.Vcl / 2 * I / τ) * ∫ v, h v) := by
    rw [(lemmaP184 (c := I) (by simp) hτT.1).1]
    congr 1
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_add_left_eq_self _ (-(π / 6))]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    exact integrand_eqA hτT.1 v
  have hint : (∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v) =
      ∫ v in (-(1 / 2) : ℝ)..(1 / 2), AA v τ * cexp (PsiA v / τ) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hv
    simp only [hh]; rw [PsiA_real (abs_le.2 hv)]
  set P := (2 * π * τ / βA) ^ (1 / 2 : ℂ)
  set err := (∫ v, h v) - P * aA 0 with herrdef
  have herr : ‖err‖ ≤ (|C1| + Ct) * (N * √N) := by
    have e : err = ((∫ v, h v) - ∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v) +
        ((∫ v in (-(1 / 2) : ℝ)..(1 / 2), h v) - P * aA 0) := by rw [herrdef]; ring
    rw [← hint] at hL
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C1 * (N * √N) ≤ |C1| * (N * √N) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hCt : Real.exp (41 / 6) * 32 * (24 * 8 ^ 4 / (3 / 32) ^ 4) * √(2 * π / (3 / 32)) *
        (N * √N) = Ct * (N * √N) := rfl
    rw [hCt] at htail
    linarith
  have hx0 : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hxre : (2 * (π : ℂ) * τ).re = 2 * π * t := by simp [hre]
  have hxim : (2 * (π : ℂ) * τ).im = 2 * π * (t * σ) := by simp [him]
  have hm := main_constA hx0 (by rw [hxre]; positivity) (by rw [hxim]; positivity)
  refine ⟨(2 * π * τ) ^ (-(1 / 2 : ℂ)) * err, ?_, ?_⟩
  · have h3 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √N)⁻¹ := by
      rw [norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hsN : 0 < √N := Real.sqrt_pos.2 hN
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    rw [norm_mul, h3]
    calc (√(2 * π) * √N)⁻¹ * ‖err‖ ≤ (√(2 * π) * √N)⁻¹ * ((|C1| + Ct) * (N * √N)) := by
          gcongr
      _ = (|C1| + Ct) / √(2 * π) * N := by field_simp
      _ ≤ (|C1| + Ct) / √(2 * π) * (4 * t) := by gcongr
      _ = _ := by ring
  · rw [hg, show ∫ v, h v = err + P * aA 0 by rw [herrdef]; ring]
    have e : cexp (V210.Vcl / 2 * I / τ) = cexp (I * V210.Vcl / (2 * τ)) := by
      congr 1; ring_nf
    rw [e]
    linear_combination cexp (I * V210.Vcl / (2 * τ)) * hm

/-- **Lemma P189** of v189, whole.

[formalises: v189 Lemma P189]

Scope: the conjunction of `lemmaP189_a` (`t₀ = 1/20`), `lemmaP189_b`, `lemmaP189_d`
(`t₀ = 1/2`, power `t^{−2}`) and `lemmaP189_c` (`t₀ = 1/2`); see their scope lines. -/
theorem lemmaP189 :
    type_of% lemmaP189_a ∧ type_of% lemmaP189_b ∧ type_of% lemmaP189_c ∧
      type_of% lemmaP189_d :=
  ⟨lemmaP189_a, lemmaP189_b, lemmaP189_c, lemmaP189_d⟩

end MockTheta.V189
