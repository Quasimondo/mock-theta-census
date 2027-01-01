module

public import MockTheta.MinusMorseX
public import MockTheta.LemmaP187
public import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic

/-!
# v211 Lemma P245: the saddle of `Φ_i` at `x₀ = −π/6`

The explicit Morse map of v212 (`MockTheta/MinusMorseX.lean`, in the variable `û = u + π/2`)
gives, in the variable `u`, the map `u(𝗌) = x₀ + h(𝗌)` (`n48_fu`), `h(𝗌)` the fixed point of
`h ↦ 𝗌·c⁻¹(2Q(h)/c²)^{−1/2}`, on the disc `|𝗌| < 0.4`, with the explicit inverse
`𝗌(u) = (u − x₀)·c·(2Q(u − x₀)/c²)^{1/2}` (`n48_fs`); here `c² = f″(û₀) = (√3/2)e^{iπ/6}` and
`Q(0) = c²/2` (`n48_fQf_zero`), so `u′(0) = c⁻¹ = (2/√3)^{1/2}e^{−iπ/12}`. On the real line
`A₁ − Φ_i(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x + π/2))` (Lemma P187 (a) of v189), and the
quotient of the imaginary by the real part is `Im Q(h)/Re Q(h) → 1/√3`. The two points `x^±`
come from the intermediate value theorem, the angles from `tan(arg 𝗌²) = Im 𝗌²/Re 𝗌²`.
Parts (d), (e) are elementary inequalities.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V211

/-! ### The map and its inverse -/

/-- `x₀ = −π/6`. -/
def n48_fx0 : ℂ := ((-(π / 6) : ℝ) : ℂ)

/-- The Morse map `u(𝗌) = x₀ + h(𝗌)`. -/
def n48_fu (s : ℂ) : ℂ := n48_fx0 + FPData.fpL phiM s

/-- The inverse `𝗌(u) = (u − x₀)·c·(2Q(u − x₀)/c²)^{1/2}`. -/
def n48_fs (u : ℂ) : ℂ := (u - n48_fx0) * (cc * wQ (u - n48_fx0) ^ (1 / 2 : ℂ))

/-- `U₀`, the image of the disc `|𝗌| < 0.4` under `u(·)`. -/
def n48_fU0 : Set ℂ := n48_fu '' ball 0 0.4

lemma n48_fPhiIc_eq (h : ℂ) : V189.PhiIc (n48_fx0 + h) = PhiW (w0 + h) := by
  rw [PhiW, n48_fx0, w0]; congr 1; push_cast; ring

lemma n48_fpsiF_eq (h : ℂ) : psiF h = A1 - V189.PhiIc (n48_fx0 + h) := by
  rw [psiF, V189.PsiA, A1, n48_fx0]; ring

lemma n48_fphiM_norm {x : ℂ} (hx : ‖x‖ ≤ 0.7) : ‖phiM x‖ ≤ 0.7 / 0.57 := by
  have := fpData.bound x (mem_closedBall_zero_iff.2 hx)
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma n48_ffpL_norm {z : ℂ} (hz : ‖z‖ ≤ 0.57) :
    ‖FPData.fpL phiM z‖ ≤ ‖z‖ * (0.7 / 0.57) := by
  have hz' : z ∈ closedBall (0 : ℂ) 0.57 := mem_closedBall_zero_iff.2 hz
  have hm := mem_closedBall_zero_iff.1 (fpData.fpL_mem hz')
  rw [← fpData.fixed hz', norm_mul]
  exact mul_le_mul_of_nonneg_left (n48_fphiM_norm hm) (norm_nonneg _)

lemma n48_fwQ_sqrt_ne {h : ℂ} (hh : ‖h‖ ≤ 0.7) : wQ h ^ (1 / 2 : ℂ) ≠ 0 := by
  have hw0 : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slit hh)
  intro e; apply hw0; rw [← cpow_half_sq (wQ h), e]; ring

/-- `𝗌(u(𝗌)) = 𝗌`. -/
lemma n48_fs_fu {s : ℂ} (hs : ‖s‖ ≤ 0.57) : n48_fs (n48_fu s) = s := by
  have hs' : s ∈ closedBall (0 : ℂ) 0.57 := mem_closedBall_zero_iff.2 hs
  have hm := mem_closedBall_zero_iff.1 (fpData.fpL_mem hs')
  have hfix := fpData.fixed hs'
  have hu := n48_fwQ_sqrt_ne hm
  rw [n48_fs, n48_fu, add_sub_cancel_left]
  generalize FPData.fpL phiM s = h at hfix hu ⊢
  rw [phiM, cpow_neg] at hfix
  generalize wQ h ^ (1 / 2 : ℂ) = u at hfix hu ⊢
  rw [← hfix]; field_simp [cc_ne, hu]

lemma n48_ffpL_zero : FPData.fpL phiM 0 = 0 :=
  (fpData.unique (mem_closedBall_self (by norm_num)) (mem_closedBall_self (by norm_num))
    (zero_mul _)).symm

/-- `Q(0) = f″(û₀)/2`. -/
lemma n48_fQf_zero : Qf 0 = F2 0 / 2 := by
  have hB : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hQa := differentiableOn_Qf.analyticOnNhd isOpen_ball
  have hk : ∀ h : ℂ, ‖h‖ < 1 →
      HasDerivAt psiF (2 * h * Qf h + h ^ 2 * deriv Qf h) h := fun h hh ↦ by
    have hQ := (hQa h (mem_ball_zero_iff.2 hh)).differentiableAt.hasDerivAt
    have hp : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
    have := hp.mul hQ
    rw [show psiF = fun x ↦ x ^ 2 * Qf x from funext psiF_eq]
    exact this
  have hev : psi1 =ᶠ[𝓝 0] fun h ↦ 2 * h * Qf h + h ^ 2 * deriv Qf h := by
    filter_upwards [hB] with h hh
    exact (hasDerivAt_psiF (mem_ball_zero_iff.1 hh)).unique (hk h (mem_ball_zero_iff.1 hh))
  have hd1 := (hQa 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
  have hd2 := (hQa.deriv 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
  have hK := (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul hd1).add (hp.mul hd2)
  have hK' : HasDerivAt psi1 (2 * Qf 0) 0 := by
    refine (hK.congr_of_eventuallyEq hev).congr_deriv ?_
    simp
  have := (hasDerivAt_psi1 (h := 0) (by simp)).unique hK'
  linear_combination (-1 / 2 : ℂ) * this

lemma n48_fwQ_zero : wQ 0 = 1 := by
  have hc0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
  rw [wQ, n48_fQf_zero]; field_simp

/-- The square root `(√3/2)^{1/2}e^{iπ/12}` of `f″(û₀)`. -/
lemma n48_fcc_eq : cc = ((√(√3 / 2) : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
  set b : ℂ := ((√(√3 / 2) : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I)
  have hcos : 0 < Real.cos (π / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hbre : 0 < b.re := by
    simp only [b, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_re, ofReal_re, ofReal_im,
      add_re, I_re, I_im, add_im, mul_im]
    simp only [mul_zero, sub_zero, zero_mul, mul_one, zero_add]
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (by rw [add_zero]; exact hcos)
  have hb2 : b ^ 2 = F2 0 := by
    rw [F2_zero]
    simp only [b, mul_pow, ← Complex.exp_nat_mul]
    rw [← ofReal_pow, Real.sq_sqrt (by positivity),
      show ((2 : ℕ) : ℂ) * (((π / 12 : ℝ) : ℂ) * I) = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast
    have : ((√3 : ℝ) : ℂ) ^ 2 = 3 := sqrt3_sq
    linear_combination (1 / 4 : ℂ) * this
  have hcre : 0 < cc.re := by
    have := cc_bounds.1; change 0 < ca; linarith
  have h0 : (cc - b) * (cc + b) = 0 := by
    rw [show (cc - b) * (cc + b) = cc ^ 2 - b ^ 2 by ring, cc_sq, hb2, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg Complex.re h
    rw [add_re, zero_re] at this; linarith

lemma n48_fcc_inv :
    cc⁻¹ = ((√(2 / √3) : ℝ) : ℂ) * cexp (-((π / 12 : ℝ) : ℂ) * I) := by
  rw [n48_fcc_eq, mul_inv, ← Complex.exp_neg, show (2 / √3 : ℝ) = (√3 / 2)⁻¹ by
    rw [inv_div], Real.sqrt_inv, ofReal_inv, neg_mul]

lemma n48_fphiM_zero : phiM 0 = ((√(2 / √3) : ℝ) : ℂ) * cexp (-((π / 12 : ℝ) : ℂ) * I) := by
  rw [phiM, n48_fwQ_zero, one_cpow, mul_one, n48_fcc_inv]

lemma n48_fdiff : DifferentiableOn ℂ n48_fu (ball 0 0.57) :=
  (differentiableOn_const _).add fpData.differentiableOn_fpL

lemma n48_fhasDerivAt :
    HasDerivAt n48_fu (((√(2 / √3) : ℝ) : ℂ) * cexp (-((π / 12 : ℝ) : ℂ) * I)) 0 := by
  have hB : ball (0 : ℂ) 0.57 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (by norm_num)
  have hL := (fpData.differentiableOn_fpL.differentiableAt hB).hasDerivAt
  have hφ := hasDerivAt_phiM (h := FPData.fpL phiM 0) (by rw [n48_ffpL_zero]; norm_num)
  have hP := (hasDerivAt_id (0 : ℂ)).mul (hφ.comp (0 : ℂ) hL)
  have hev : FPData.fpL phiM =ᶠ[𝓝 0] fun z ↦ id z * (phiM ∘ FPData.fpL phiM) z := by
    filter_upwards [hB] with z hz
    exact (fpData.fixed (ball_subset_closedBall hz)).symm
  have h2 := (hP.congr_of_eventuallyEq hev).const_add n48_fx0
  refine h2.congr_deriv ?_
  simp [n48_ffpL_zero, n48_fphiM_zero]

lemma n48_fu_mem {s : ℂ} (hs : ‖s‖ < 0.4) : n48_fu s ∈ ball n48_fx0 (1 / 2) := by
  rw [mem_ball, dist_eq_norm, n48_fu, add_sub_cancel_left]
  have := n48_ffpL_norm (z := s) (by linarith)
  have h0 := norm_nonneg s
  calc ‖FPData.fpL phiM s‖ ≤ ‖s‖ * (0.7 / 0.57) := this
    _ < 1 / 2 := by nlinarith

lemma n48_fphi {s : ℂ} (hs : ‖s‖ ≤ 0.57) : V189.PhiIc (n48_fu s) = A1 - s ^ 2 / 2 := by
  rw [n48_fu, n48_fPhiIc_eq]; exact phiW_fpL (mem_closedBall_zero_iff.2 hs)

lemma n48_finjOn : InjOn n48_fu (ball 0 0.4) := fun a ha b hb e ↦ by
  have ha' : ‖a‖ ≤ 0.57 := by have := mem_ball_zero_iff.1 ha; linarith
  have hb' : ‖b‖ ≤ 0.57 := by have := mem_ball_zero_iff.1 hb; linarith
  rw [← n48_fs_fu ha', ← n48_fs_fu hb', e]

lemma n48_fU0_open : IsOpen n48_fU0 := by
  have hd : DifferentiableOn ℂ n48_fu (ball 0 0.4) :=
    n48_fdiff.mono (ball_subset_ball (by norm_num))
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 0.4).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h1 : (0.1 : ℂ) ∈ ball (0 : ℂ) 0.4 := by
      rw [mem_ball_zero_iff]; norm_num
    have := n48_finjOn (mem_ball_self (by norm_num)) h1 ((hw 0 (mem_ball_self (by norm_num))).trans
      (hw _ h1).symm)
    norm_num at this
  · exact h _ subset_rfl isOpen_ball

/-- **Lemma P245 (a)** of v211: the Morse map at the saddle `x₀ = −π/6` of `Φ_i`.

[formalises: v211 Lemma P245 (a)]

Scope: `Φ_i` is `V189.PhiIc` (`−u²/2 + ½Li₂(i·e^{iu})` with the continuation of `Li₂` to
`ℂ ∖ [1, ∞)`), `A₁ = iV/2` (`V211.A1`), `x₀ = −π/6`. The map is the explicit `n48_fu` built from
the fixed point of v212 (`MinusMorseX`), with `𝗌₀ = 0.4`; it is holomorphic and one-to-one on
`|𝗌| < 0.4`, its image `U₀` (`n48_fU0`) is open and lies in `|u − x₀| < 1/2` (so inside
`U = {|u − x₀| ≤ ½}`), `u(0) = x₀`, `Φ_i(u(𝗌)) = A₁ − 𝗌²/2`, and
`u′(0) = (2/√3)^{1/2}e^{−iπ/12}`. The inverse `𝗌(u)` is the explicit `n48_fs`
(`𝗌(u(𝗌)) = 𝗌` on the disc, `u(𝗌(u)) = u` on `U₀`). -/
theorem n48_fP245_a :
    DifferentiableOn ℂ n48_fu (ball 0 0.4) ∧ InjOn n48_fu (ball 0 0.4) ∧ IsOpen n48_fU0 ∧
    n48_fU0 ⊆ ball n48_fx0 (1 / 2) ∧ n48_fu 0 = n48_fx0 ∧
    (∀ s ∈ ball (0 : ℂ) 0.4, V189.PhiIc (n48_fu s) = A1 - s ^ 2 / 2) ∧
    HasDerivAt n48_fu (((√(2 / √3) : ℝ) : ℂ) * cexp (-((π / 12 : ℝ) : ℂ) * I)) 0 ∧
    (∀ s ∈ ball (0 : ℂ) 0.4, n48_fs (n48_fu s) = s) ∧
    (∀ u ∈ n48_fU0, n48_fu (n48_fs u) = u) := by
  have h57 : ∀ s ∈ ball (0 : ℂ) 0.4, ‖s‖ ≤ 0.57 := fun s hs ↦ by
    have := mem_ball_zero_iff.1 hs; linarith
  refine ⟨n48_fdiff.mono (ball_subset_ball (by norm_num)), n48_finjOn, n48_fU0_open, ?_, ?_,
    fun s hs ↦ n48_fphi (h57 s hs), n48_fhasDerivAt, fun s hs ↦ n48_fs_fu (h57 s hs), ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact n48_fu_mem (mem_ball_zero_iff.1 hs)
  · rw [n48_fu, n48_ffpL_zero, add_zero]
  · rintro _ ⟨s, hs, rfl⟩; rw [n48_fs_fu (h57 s hs)]

/-! ### The real line (part (b)) -/

lemma n48_fIexp_ne {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    I * cexp (I * (x : ℂ)) ≠ 1 := by
  rw [V189.I_mul_exp]; exact V189.exp_ne_one (by linarith) (by linarith)

lemma n48_fPhiIc_real {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    V189.PhiIc x = V189.PhiI x :=
  V189.PhiIc_eq (by simp) (n48_fIexp_ne h1 h2)

lemma n48_fform {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    A1 - V189.PhiIc x = ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I := by
  rw [n48_fPhiIc_real h1 h2]
  apply Complex.ext
  · simp only [A1, sub_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
      V189.PhiI_re_eq h1.le h2.le]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, ofReal_re, ofReal_im]
    ring
  · simp only [A1, sub_im, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im,
      (V189.PhiI_re_im x).2]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, ofReal_re, ofReal_im]
    ring

lemma n48_fre_im {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    (A1 - V189.PhiIc x).re = 3 / 8 * (x + π / 6) ^ 2 ∧
      (A1 - V189.PhiIc x).im = (V210.Vcl - V189.Cl2 (x + π / 2)) / 2 := by
  rw [n48_fform h1 h2]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  constructor <;> ring

lemma n48_fCl2_strictMonoOn : StrictMonoOn V189.Cl2 (Icc 0 (π / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) V189.continuous_Cl2.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hp := Real.pi_pos
  rw [(V189.hasDerivAt_Cl2 hx.1 (by linarith [hx.2])).deriv, neg_pos]
  apply Real.log_neg (V189.two_sin_half_pos hx.1 (by linarith [hx.2]))
  have : Real.sin (x / 2) < Real.sin (π / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) (by linarith) (by linarith [hx.2])
  rw [Real.sin_pi_div_six] at this; linarith

lemma n48_fCl2_strictAntiOn : StrictAntiOn V189.Cl2 (Icc (π / 3) (5 * π / 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) V189.continuous_Cl2.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hp := Real.pi_pos
  rw [(V189.hasDerivAt_Cl2 (by linarith [hx.1]) (by linarith [hx.2])).deriv, neg_neg_iff_pos]
  apply Real.log_pos
  have : Real.sin (π / 6) < Real.sin (x / 2) := by
    rcases le_or_gt (x / 2) (π / 2) with h | h
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h (by linarith [hx.1])
    · rw [← Real.sin_pi_sub (x / 2)]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith)
        (by linarith [hx.2])
  rw [Real.sin_pi_div_six] at this; linarith

lemma n48_fcast (x : ℝ) : n48_fx0 + (((x + π / 6 : ℝ)) : ℂ) = (x : ℂ) := by
  rw [n48_fx0]; push_cast; ring

/-- `A₁ − Φ_i(x) = h²Q(h)`, `h = x − x₀`. -/
lemma n48_fsub_eq (x : ℝ) :
    A1 - V189.PhiIc x = (((x + π / 6 : ℝ)) : ℂ) ^ 2 * Qf (((x + π / 6 : ℝ)) : ℂ) := by
  rw [← psiF_eq, n48_fpsiF_eq, n48_fcast]

lemma n48_fQf_zero_re_im : (Qf 0).re = 3 / 8 ∧ (Qf 0).im = √3 / 8 := by
  rw [n48_fQf_zero, F2_zero]
  constructor
  · simp; norm_num
  · simp; ring

lemma n48_fratio_tendsto :
    Tendsto (fun x : ℝ ↦ (A1 - V189.PhiIc x).im / (A1 - V189.PhiIc x).re) (𝓝[≠] (-(π / 6)))
      (𝓝 (1 / √3)) := by
  have hc : Tendsto (fun x : ℝ ↦ (((x + π / 6 : ℝ)) : ℂ)) (𝓝 (-(π / 6))) (𝓝 0) := by
    have hc' : Continuous fun x : ℝ ↦ (((x + π / 6 : ℝ)) : ℂ) := by fun_prop
    have := hc'.tendsto (-(π / 6))
    simpa using this
  have hQ := continuousAt_Qf.tendsto.comp hc
  have hi := (Complex.continuous_im.tendsto _).comp hQ
  have hr := (Complex.continuous_re.tendsto _).comp hQ
  obtain ⟨h1, h2⟩ := n48_fQf_zero_re_im
  have hdiv := hi.div hr (by rw [h1]; norm_num)
  have hval : (Qf 0).im / (Qf 0).re = 1 / √3 := by
    rw [h1, h2]
    have h3 : (0 : ℝ) < √3 := by positivity
    have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  rw [hval] at hdiv
  refine (hdiv.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x + π / 6 ≠ 0 := by
    intro h; apply hx; simp only [mem_singleton_iff]; linarith
  simp only [Pi.div_apply, Function.comp_apply]
  rw [n48_fsub_eq, ← ofReal_pow, re_ofReal_mul, im_ofReal_mul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hx')]

/-- **Lemma P245 (b)** of v211: `Φ_i` on the real line near the saddle.

[formalises: v211 Lemma P245 (b)]

Scope: `Φ_i = V189.PhiIc` (equal to `V189.PhiI` on the real interval, `n48_fPhiIc_real`),
`A₁ = iV/2`, `V = Cl₂(π/3)` (`V210.Vcl`), `x₀ = −π/6`. For real `−π/2 < x < 7π/6`:
`A₁ − Φ_i(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x + π/2))`; both parts are `≥ 0`; "each increases
strictly with `|x − x₀|`" is read on each side of `x₀`: strictly decreasing on `(−π/2, x₀]` and
strictly increasing on `[x₀, 7π/6)` (across the two sides it is false for the imaginary part:
`Cl₂(π/3 − h) < Cl₂(π/3 + h)`). The quotient tends to `1/√3` for `x → x₀`, `x ≠ x₀`. -/
theorem n48_fP245_b :
    (∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 → A1 - V189.PhiIc x =
      ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
        (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I) ∧
    (∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 →
      0 ≤ (A1 - V189.PhiIc x).re ∧ 0 ≤ (A1 - V189.PhiIc x).im) ∧
    StrictAntiOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).re) (Ioc (-(π / 2)) (-(π / 6))) ∧
    StrictMonoOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).re) (Ico (-(π / 6)) (7 * π / 6)) ∧
    StrictAntiOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).im) (Ioc (-(π / 2)) (-(π / 6))) ∧
    StrictMonoOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).im) (Ico (-(π / 6)) (7 * π / 6)) ∧
    Tendsto (fun x : ℝ ↦ (A1 - V189.PhiIc x).im / (A1 - V189.PhiIc x).re)
      (𝓝[≠] (-(π / 6))) (𝓝 (1 / √3)) := by
  have hp := Real.pi_pos
  have hRI : ∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 → _ := fun x h1 h2 ↦
    n48_fre_im (x := x) h1 (by linarith)
  refine ⟨fun x h1 h2 ↦ n48_fform h1 (by linarith), fun x h1 h2 ↦ ?_, ?_, ?_, ?_, ?_,
    n48_fratio_tendsto⟩
  · rw [(hRI x h1 h2).1, (hRI x h1 h2).2]
    refine ⟨by positivity, ?_⟩
    have := (abs_le.1 (V189.abs_Cl2_le (x + π / 2))).2
    rw [← V210.Vcl_eq] at this; linarith
  · intro a ha b hb hab
    simp only
    rw [(hRI a ha.1 (by linarith [ha.2])).1, (hRI b hb.1 (by linarith [hb.2])).1]
    nlinarith [ha.2, hb.2]
  · intro a ha b hb hab
    simp only
    rw [(hRI a (by linarith [ha.1]) ha.2).1, (hRI b (by linarith [hb.1]) hb.2).1]
    nlinarith [ha.1, hb.1]
  · intro a ha b hb hab
    simp only
    rw [(hRI a ha.1 (by linarith [ha.2])).2, (hRI b hb.1 (by linarith [hb.2])).2]
    have := n48_fCl2_strictMonoOn (show a + π / 2 ∈ Icc 0 (π / 3) from
      ⟨by linarith [ha.1], by linarith [ha.2]⟩) (show b + π / 2 ∈ Icc 0 (π / 3) from
      ⟨by linarith [hb.1], by linarith [hb.2]⟩) (by linarith)
    linarith
  · intro a ha b hb hab
    simp only
    rw [(hRI a (by linarith [ha.1]) ha.2).2, (hRI b (by linarith [hb.1]) hb.2).2]
    have := n48_fCl2_strictAntiOn (show a + π / 2 ∈ Icc (π / 3) (5 * π / 3) from
      ⟨by linarith [ha.1], by linarith [ha.2]⟩) (show b + π / 2 ∈ Icc (π / 3) (5 * π / 3) from
      ⟨by linarith [hb.1], by linarith [hb.2]⟩) (by linarith)
    linarith

/-! ### The two points `x^±` (part (c)) -/

lemma n48_fnorm_lt {z w : ℂ} (h1 : 0 ≤ z.re) (h2 : 0 ≤ z.im) (h3 : z.re < w.re)
    (h4 : z.im ≤ w.im) : ‖z‖ < ‖w‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

/-- An angle bound: `0 < 2·arg w < π/5` if `w` is in the open first quadrant, `Re w² > 0` and
`Im w²/Re w² < tan(π/5)`. -/
lemma n48_fangle {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im) (h2re : 0 < (w ^ 2).re)
    (hr : (w ^ 2).im / (w ^ 2).re < Real.tan (π / 5)) : 0 < 2 * arg w ∧ 2 * arg w ≤ π / 5 := by
  have hp := Real.pi_pos
  set α := arg w with hαdef
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 him.le) (Ne.symm ?_)
    intro h; rw [arg_eq_zero_iff] at h; linarith [h.2]
  have hα1 : α < π / 2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).2
  have hw : w = ((‖w‖ : ℝ) : ℂ) * (Complex.cos α + Complex.sin α * I) :=
    (norm_mul_cos_add_sin_mul_I w).symm
  have hw2 : w ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) *
      (Complex.cos ((2 * α : ℝ) : ℂ) + Complex.sin ((2 * α : ℝ) : ℂ) * I) := by
    conv_lhs => rw [hw]
    push_cast
    rw [Complex.cos_two_mul, Complex.sin_two_mul]
    have := Complex.sin_sq_add_cos_sq (α : ℂ)
    linear_combination (-((‖w‖ : ℝ) : ℂ) ^ 2) * this +
      (((‖w‖ : ℝ) : ℂ) ^ 2 * Complex.sin α ^ 2) * Complex.I_sq
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (fun h ↦ by rw [h] at hre; simp at hre)
  have harg : arg (w ^ 2) = 2 * α := by
    rw [hw2]
    exact arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩
  have htan : Real.tan (2 * α) < Real.tan (π / 5) := by
    rw [← harg, tan_arg]; exact hr
  have h2 : 2 * α < π / 2 := by
    have := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h2re))).2
    rwa [harg] at this
  refine ⟨by linarith, ?_⟩
  by_contra hcon
  push Not at hcon
  have := Real.strictMonoOn_tan.le_iff_le (a := π / 5) (b := 2 * α) ⟨by linarith, by linarith⟩
    ⟨by linarith, h2⟩
  linarith [this.2 hcon.le]

lemma n48_fs_real (x : ℝ) : n48_fs x = spX (x + π / 6) := by
  rw [n48_fs, spX, show (x : ℂ) - n48_fx0 = (((x + π / 6 : ℝ)) : ℂ) by
    rw [n48_fx0]; push_cast; ring]

lemma n48_freal_mem {x : ℝ} (hx : |x + π / 6| ≤ 0.38) : (x : ℂ) ∈ n48_fU0 := by
  refine ⟨spX (x + π / 6), ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have := norm_spX (x := x + π / 6) (by linarith)
    nlinarith [abs_nonneg (x + π / 6)]
  · rw [n48_fu, fpL_spX (by linarith), n48_fcast]

lemma n48_fsq_eq {u : ℂ} (hu : u ∈ n48_fU0) : n48_fs u ^ 2 = 2 * (A1 - V189.PhiIc u) := by
  obtain ⟨s, hs, rfl⟩ := hu
  have hs' : ‖s‖ ≤ 0.57 := by have := mem_ball_zero_iff.1 hs; linarith
  rw [n48_fs_fu hs', n48_fphi hs']; ring

lemma n48_fU0_real {x : ℝ} (hx : (x : ℂ) ∈ n48_fU0) : |x + π / 6| < 1 / 2 := by
  obtain ⟨s, hs, e⟩ := hx
  have := n48_fu_mem (mem_ball_zero_iff.1 hs)
  rw [e, mem_ball, dist_eq_norm, n48_fx0, ← ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at this
  rwa [show x - -(π / 6) = x + π / 6 by ring] at this

/-- The norm `N(x) = |A₁ − Φ_i(x)|` on the real line. -/
def n48_fN (x : ℝ) : ℝ := ‖A1 - V189.PhiIc x‖

lemma n48_fN_mono : StrictMonoOn n48_fN (Ico (-(π / 6)) (7 * π / 6)) := by
  obtain ⟨-, hnn, -, hre, -, him, -⟩ := n48_fP245_b
  intro a ha b hb hab
  have hp := Real.pi_pos
  exact n48_fnorm_lt (hnn a (by linarith [ha.1]) ha.2).1 (hnn a (by linarith [ha.1]) ha.2).2
    (hre ha hb hab) (him ha hb hab).le

lemma n48_fN_anti : StrictAntiOn n48_fN (Ioc (-(π / 2)) (-(π / 6))) := by
  obtain ⟨-, hnn, hre, -, him, -, -⟩ := n48_fP245_b
  intro a ha b hb hab
  have hp := Real.pi_pos
  exact n48_fnorm_lt (hnn b hb.1 (by linarith [hb.2])).1 (hnn b hb.1 (by linarith [hb.2])).2
    (hre ha hb hab) (him ha hb hab).le

lemma n48_fN_cont : ContinuousOn n48_fN (Ioo (-(π / 2)) (3 * π / 2)) := by
  have hC := V189.continuous_Cl2
  have hg : Continuous fun x : ℝ ↦ ‖((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I‖ := by fun_prop
  refine hg.continuousOn.congr fun x hx ↦ ?_
  simp only [n48_fN]; rw [n48_fform hx.1 hx.2]

lemma n48_fN_x0 : n48_fN (-(π / 6)) = 0 := by
  have hp := Real.pi_pos
  rw [n48_fN, n48_fform (by linarith) (by linarith), show -(π / 6) + π / 2 = π / 3 by ring,
    ← V210.Vcl_eq]
  simp

/-- **Lemma P245 (c)** of v211: the two real points `x^± ∈ U₀` with `|A₁ − Φ_i(x^±)| = σ₁`.

[formalises: v211 Lemma P245 (c)]

Scope: `Φ_i = V189.PhiIc`, `U₀ = n48_fU0`, `𝗌(·) = n48_fs` as in `n48_fP245_a`.
"For every sufficiently small `σ₁ > 0`" is: there is `σ₀ > 0` such that for all
`0 < σ₁ ≤ σ₀` there are real `x⁻ < x₀ < x⁺` in `U₀` with `|A₁ − Φ_i(x^±)| = σ₁`, these are the only
real points of `U₀` with this value, and `𝗌(x⁺) = 𝗌₁e^{iα⁺}`, `𝗌(x⁻) = −𝗌₁e^{iα⁻}`,
`𝗌₁ = (2σ₁)^{1/2}`, with `0 < 2α^± ≤ π/5`. `σ₀` is not explicit. -/
theorem n48_fP245_c : ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ₁ : ℝ, 0 < σ₁ → σ₁ ≤ σ₀ →
    ∃ xm xp : ℝ, xm < -(π / 6) ∧ -(π / 6) < xp ∧ (xm : ℂ) ∈ n48_fU0 ∧ (xp : ℂ) ∈ n48_fU0 ∧
    ‖A1 - V189.PhiIc xm‖ = σ₁ ∧ ‖A1 - V189.PhiIc xp‖ = σ₁ ∧
    (∀ x : ℝ, (x : ℂ) ∈ n48_fU0 → ‖A1 - V189.PhiIc x‖ = σ₁ → x = xm ∨ x = xp) ∧
    ∃ αm αp : ℝ, n48_fs xp = ((√(2 * σ₁) : ℝ) : ℂ) * cexp (αp * I) ∧
      n48_fs xm = -(((√(2 * σ₁) : ℝ) : ℂ) * cexp (αm * I)) ∧
      0 < 2 * αp ∧ 2 * αp ≤ π / 5 ∧ 0 < 2 * αm ∧ 2 * αm ≤ π / 5 := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  -- the ratio condition near `x₀`
  have htan : 1 / √3 < Real.tan (π / 5) := by
    rw [← Real.tan_pi_div_six]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have hev := n48_fratio_tendsto.eventually_lt_const htan
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min (ε / 2) 0.38 with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ38 : δ ≤ 0.38 := min_le_right _ _
  have hratio : ∀ x : ℝ, x ≠ -(π / 6) → |x + π / 6| ≤ δ →
      (A1 - V189.PhiIc x).im / (A1 - V189.PhiIc x).re < Real.tan (π / 5) := fun x hx hd ↦
    hεs ⟨by rw [mem_ball, Real.dist_eq, show x - -(π / 6) = x + π / 6 by ring]; linarith, hx⟩
  have hNp : 0 < n48_fN ((-(π / 6)) + δ) := by
    rw [← n48_fN_x0]
    exact n48_fN_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hNm : 0 < n48_fN ((-(π / 6)) - δ) := by
    rw [← n48_fN_x0]
    exact n48_fN_anti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  refine ⟨min (n48_fN ((-(π / 6)) + δ)) (n48_fN ((-(π / 6)) - δ)), lt_min hNp hNm,
    fun σ₁ hσ1 hσ0 ↦ ?_⟩
  have hcp : ContinuousOn n48_fN (Icc (-(π / 6)) ((-(π / 6)) + δ)) :=
    n48_fN_cont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcm : ContinuousOn n48_fN (Icc ((-(π / 6)) - δ) (-(π / 6))) :=
    n48_fN_cont.mono fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨xp, hxp, hNxp⟩ := intermediate_value_Icc (by linarith) hcp
    ⟨by rw [n48_fN_x0]; exact hσ1.le, hσ0.trans (min_le_left _ _)⟩
  obtain ⟨xm, hxm, hNxm⟩ := intermediate_value_Icc' (by linarith) hcm
    ⟨by rw [n48_fN_x0]; exact hσ1.le, hσ0.trans (min_le_right _ _)⟩
  have hxp0 : xp ≠ (-(π / 6)) := by rintro rfl; rw [n48_fN_x0] at hNxp; linarith
  have hxm0 : xm ≠ (-(π / 6)) := by rintro rfl; rw [n48_fN_x0] at hNxm; linarith
  have hxp1 : (-(π / 6)) < xp := lt_of_le_of_ne hxp.1 (Ne.symm hxp0)
  have hxm1 : xm < (-(π / 6)) := lt_of_le_of_ne hxm.2 hxm0
  have hdp : |xp + π / 6| ≤ δ := by
    rw [abs_le]; constructor <;> linarith [hxp.1, hxp.2]
  have hdm : |xm + π / 6| ≤ δ := by
    rw [abs_le]; constructor <;> linarith [hxm.1, hxm.2]
  have hUp := n48_freal_mem (hdp.trans hδ38)
  have hUm := n48_freal_mem (hdm.trans hδ38)
  refine ⟨xm, xp, hxm1, hxp1, hUm, hUp, hNxm, hNxp, ?_, ?_⟩
  · intro x hx hNx
    have hx5 := abs_lt.1 (n48_fU0_real hx)
    rcases le_or_gt (-(π / 6)) x with h | h
    · right
      exact n48_fN_mono.injOn ⟨h, by linarith⟩ ⟨hxp1.le, by linarith [hxp.2]⟩
        (hNx.trans hNxp.symm)
    · left
      exact n48_fN_anti.injOn ⟨by linarith, h.le⟩ ⟨by linarith [hxm.1], hxm1.le⟩
        (hNx.trans hNxm.symm)
  -- the angles
  have hsq : ∀ x : ℝ, (x : ℂ) ∈ n48_fU0 → n48_fN x = σ₁ → ‖n48_fs x‖ = √(2 * σ₁) := by
    intro x hx hN
    have h1 := congrArg norm (n48_fsq_eq hx)
    rw [norm_pow, norm_mul, Complex.norm_ofNat] at h1
    rw [← hN, n48_fN, ← h1, Real.sqrt_sq (norm_nonneg _)]
  have htwo : ∀ z : ℂ, (2 * z).re = 2 * z.re ∧ (2 * z).im = 2 * z.im := fun z ↦ by simp
  have hre2 : ∀ x : ℝ, x ≠ (-(π / 6)) → |x + π / 6| ≤ δ → 0 < (n48_fs x ^ 2).re := by
    intro x hx hd
    have hx' : x + π / 6 ≠ 0 := fun h ↦ hx (by linarith)
    rw [n48_fsq_eq (n48_freal_mem (hd.trans hδ38)), (htwo _).1,
      (n48_fre_im (x := x) (by linarith [(abs_le.1 hd).1]) (by linarith [(abs_le.1 hd).2])).1]
    have := pow_pos (abs_pos.2 hx') 2
    rw [sq_abs] at this; positivity
  have hrat2 : ∀ x : ℝ, x ≠ (-(π / 6)) → |x + π / 6| ≤ δ →
      (n48_fs x ^ 2).im / (n48_fs x ^ 2).re < Real.tan (π / 5) := by
    intro x hx hd
    rw [n48_fsq_eq (n48_freal_mem (hd.trans hδ38)), (htwo _).1, (htwo _).2,
      mul_div_mul_left _ _ two_ne_zero]
    exact hratio x hx hd
  have hb : ∀ x : ℝ, |x| ≤ 0.38 → 0 < (cc * wQ x ^ (1 / 2 : ℂ)).re ∧
      0 < (cc * wQ x ^ (1 / 2 : ℂ)).im := fun x hx ↦ by
    obtain ⟨h1, h2, -, -⟩ := spX_bounds (x := x) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- `x⁺`
  obtain ⟨bp1, bp2⟩ := hb (xp + π / 6) (hdp.trans hδ38)
  have hpos : 0 < xp + π / 6 := by linarith
  have hsp_re : 0 < (n48_fs xp).re := by
    rw [n48_fs_real, (spX_re_im _).1]; positivity
  have hsp_im : 0 < (n48_fs xp).im := by
    rw [n48_fs_real, (spX_re_im _).2]; positivity
  obtain ⟨ap1, ap2⟩ := n48_fangle hsp_re hsp_im (hre2 xp hxp0 hdp) (hrat2 xp hxp0 hdp)
  -- `x⁻`
  obtain ⟨bm1, bm2⟩ := hb (xm + π / 6) (hdm.trans hδ38)
  have hneg : 0 < -(xm + π / 6) := by linarith
  have hsm_re : 0 < (-n48_fs xm).re := by
    rw [neg_re, n48_fs_real, (spX_re_im _).1, ← neg_mul]; positivity
  have hsm_im : 0 < (-n48_fs xm).im := by
    rw [neg_im, n48_fs_real, (spX_re_im _).2, ← neg_mul]; positivity
  have hsq' : (-n48_fs xm) ^ 2 = n48_fs xm ^ 2 := neg_sq _
  obtain ⟨am1, am2⟩ := n48_fangle hsm_re hsm_im (by rw [hsq']; exact hre2 xm hxm0 hdm)
    (by rw [hsq']; exact hrat2 xm hxm0 hdm)
  refine ⟨arg (-n48_fs xm), arg (n48_fs xp), ?_, ?_, ap1, ap2, am1, am2⟩
  · rw [← hsq xp hUp hNxp, norm_mul_exp_arg_mul_I]
  · rw [← hsq xm hUm hNxm, ← norm_neg, norm_mul_exp_arg_mul_I, neg_neg]

/-! ### Parts (d) and (e) -/

/-- `Re(w/τ) = (Re w + σ·Im w)/(t(1 + σ²))` for `τ = t(1 + iσ)`. -/
lemma n48_fre_div (w : ℂ) {t σ : ℝ} (ht : 0 < t) :
    (w / ((t : ℂ) * (1 + σ * I))).re = (w.re + σ * w.im) / (t * (1 + σ ^ 2)) := by
  have key : (t : ℂ) * (1 + σ * I) = ⟨t, t * σ⟩ := by apply Complex.ext <;> simp
  rw [key, Complex.div_re, Complex.normSq_mk]
  simp only
  have h0 : t * t + t * σ * (t * σ) ≠ 0 := by
    nlinarith [mul_self_nonneg (t * σ), mul_pos ht ht]
  rw [← add_div, div_eq_div_iff h0 (by positivity)]
  ring

/-- **Lemma P245 (d)** of v211: on the arcs `𝗌 = ±𝗌₁e^{iα}`, `0 ≤ 2α ≤ π/5`, the integrand is
smaller than at the saddle by `e^{−0.8σ₁ϰ}`.

[formalises: v211 Lemma P245 (d)]

Scope: `Φ_i = V189.PhiIc`, `u(·) = n48_fu` of `n48_fP245_a`, `τ = t(1 + iσ)`,
`ϰ = 1/(t(1 + σ²))`. Stated for every `σ₁ > 0` and every `α` with `0 ≤ 2α ≤ π/5` such that
`|𝗌| < 0.4` (the disc of `n48_fP245_a`); with `α^±` from `n48_fP245_c` this covers
`0 ≤ α ≤ α^±`. The bound holds for every `σ ≥ 0` (the text has `0 ≤ σ ≤ λ`). -/
theorem n48_fP245_d (σ₁ α : ℝ) (hσ1 : 0 < σ₁) (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ π / 5)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hs : ‖ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I)‖ < 0.4) (t σ : ℝ) (ht : 0 < t)
    (hσ : 0 ≤ σ) :
    ((V189.PhiIc (n48_fu (ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I))) - A1) /
      ((t : ℂ) * (1 + σ * I))).re ≤ -0.8 * σ₁ * (1 / (t * (1 + σ ^ 2))) := by
  have hp := Real.pi_pos
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs2 : (ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I)) ^ 2 =
      ((2 * σ₁ : ℝ) : ℂ) * (Complex.cos ((2 * α : ℝ) : ℂ) + Complex.sin ((2 * α : ℝ) : ℂ) * I) := by
    rw [mul_pow, mul_pow, hε2, one_mul, ← ofReal_pow, Real.sq_sqrt (by positivity),
      ← Complex.exp_nat_mul, ← Complex.exp_mul_I]
    push_cast; ring_nf
  rw [n48_fphi (by linarith), show A1 - (ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I)) ^ 2 / 2 - A1 =
    -((ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I)) ^ 2 / 2) by ring, hs2, n48_fre_div _ ht]
  rw [← ofReal_cos, ← ofReal_sin]
  simp only [neg_re, neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, mul_re, mul_im,
    ofReal_re, ofReal_im, add_re, add_im, I_re, I_im]
  simp only [mul_zero, sub_zero, zero_mul, mul_one, zero_add, add_zero]
  have hc : 0.8 ≤ Real.cos (2 * α) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hα1
    rw [Real.cos_pi_div_five] at h1
    have h5 : (2.2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hsn : 0 ≤ Real.sin (2 * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  have hd : 0 < t * (1 + σ ^ 2) := by positivity
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith [mul_nonneg hσ hsn, mul_nonneg hσ1.le (mul_nonneg hσ hsn)]

/-- **Lemma P245 (e)** of v211: `Φ_i` on the real line outside `(x⁻, x⁺)`.

[formalises: v211 Lemma P245 (e)]

Scope: `Φ_i` on the whole real line is `V189.PhiI` (the series of `Li₂`, as in Lemma P187 (a) of
v189; it equals `V189.PhiIc` away from the points where `i·e^{ix} = 1`), `A₁ = iV/2`,
`τ = t(1 + iσ)`. Stated for any real `x⁻ < x₀ < x⁺` (not only those of part (c)),
`δ = min(x⁺ − x₀, x₀ − x⁻)`, and every `σ ≥ 0` (the text has `0 ≤ σ ≤ λ`). -/
theorem n48_fP245_e :
    (∀ xm xp : ℝ, xm < -(π / 6) → -(π / 6) < xp → ∀ x : ℝ, x ≤ xm ∨ xp ≤ x →
      ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      t * (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
        t * (A1 / ((t : ℂ) * (1 + σ * I))).re -
          3 / 8 * min (xp + π / 6) (-(π / 6) - xm) ^ 2 / (1 + σ ^ 2)) ∧
    (∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      (A1 / ((t : ℂ) * (1 + σ * I))).re = V210.Vcl * σ / (2 * t * (1 + σ ^ 2)) ∧
      (A1 / ((t : ℂ) * (1 + σ * I))).re ≤ V210.Vcl / (4 * t)) := by
  have hA : ∀ t σ : ℝ, 0 < t →
      (A1 / ((t : ℂ) * (1 + σ * I))).re = V210.Vcl * σ / (2 * t * (1 + σ ^ 2)) := by
    intro t σ ht
    rw [n48_fre_div _ ht, A1]
    simp only [mul_re, mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, ofReal_re, ofReal_im,
      I_re, I_im]
    field_simp
    ring
  refine ⟨fun xm xp hm hp x hx t σ ht hσ ↦ ?_, fun t σ ht hσ ↦ ⟨hA t σ ht, ?_⟩⟩
  · rw [hA t σ ht, n48_fre_div _ ht]
    have h1 := V189.PhiI_re_le x
    have h2 := (abs_le.1 (V189.abs_PhiI_im_le x)).2
    set d := min (xp + π / 6) (-(π / 6) - xm)
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdx : d ^ 2 ≤ (x + π / 6) ^ 2 := by
      rcases hx with h | h
      · have : d ≤ -(π / 6) - xm := min_le_right _ _
        nlinarith
      · have : d ≤ xp + π / 6 := min_le_left _ _
        nlinarith
    have hs : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    rw [show t * (((V189.PhiI x).re + σ * (V189.PhiI x).im) / (t * (1 + σ ^ 2))) =
      ((V189.PhiI x).re + σ * (V189.PhiI x).im) / (1 + σ ^ 2) by field_simp,
      show t * (V210.Vcl * σ / (2 * t * (1 + σ ^ 2))) = V210.Vcl * σ / (2 * (1 + σ ^ 2)) by
        field_simp]
    have hlin : (V189.PhiI x).re + σ * (V189.PhiI x).im ≤ V210.Vcl * σ / 2 - 3 / 8 * d ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hσ]
    rw [show V210.Vcl * σ / (2 * (1 + σ ^ 2)) - 3 / 8 * d ^ 2 / (1 + σ ^ 2) =
      (V210.Vcl * σ / 2 - 3 / 8 * d ^ 2) / (1 + σ ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right hlin hs.le
  · rw [hA t σ ht]
    have hV := V210.Vcl_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ V210.Vcl) ht.le)
      (sq_nonneg (σ - 1))]

/-- **Lemma P245** of v211: the saddle of `Φ_i` (parts (a) to (e)).

[formalises: v211 Lemma P245]

Scope: the conjunction of `n48_fP245_a`, `n48_fP245_b`, `n48_fP245_c`, `n48_fP245_d` and
`n48_fP245_e`, with their scope notes (`Φ_i = PhiIc`, explicit map `n48_fu` on `|𝗌| < 0.4` with
inverse `n48_fs`; per-side monotonicity in (b); non-explicit `σ₀` in (c); (d), (e) for all
`σ ≥ 0`, (e) with `Φ_i = PhiI` on the whole real line). -/
theorem n48_fP245 :
    (DifferentiableOn ℂ n48_fu (ball 0 0.4) ∧ InjOn n48_fu (ball 0 0.4) ∧ IsOpen n48_fU0 ∧
      n48_fU0 ⊆ ball n48_fx0 (1 / 2) ∧ n48_fu 0 = n48_fx0 ∧
      (∀ s ∈ ball (0 : ℂ) 0.4, V189.PhiIc (n48_fu s) = A1 - s ^ 2 / 2) ∧
      HasDerivAt n48_fu (((√(2 / √3) : ℝ) : ℂ) * cexp (-((π / 12 : ℝ) : ℂ) * I)) 0 ∧
      (∀ s ∈ ball (0 : ℂ) 0.4, n48_fs (n48_fu s) = s) ∧
      (∀ u ∈ n48_fU0, n48_fu (n48_fs u) = u)) ∧
    ((∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 → A1 - V189.PhiIc x =
      ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
        (((V210.Vcl - V189.Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I) ∧
      (∀ x : ℝ, -(π / 2) < x → x < 7 * π / 6 →
        0 ≤ (A1 - V189.PhiIc x).re ∧ 0 ≤ (A1 - V189.PhiIc x).im) ∧
      StrictAntiOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).re) (Ioc (-(π / 2)) (-(π / 6))) ∧
      StrictMonoOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).re) (Ico (-(π / 6)) (7 * π / 6)) ∧
      StrictAntiOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).im) (Ioc (-(π / 2)) (-(π / 6))) ∧
      StrictMonoOn (fun x : ℝ ↦ (A1 - V189.PhiIc x).im) (Ico (-(π / 6)) (7 * π / 6)) ∧
      Tendsto (fun x : ℝ ↦ (A1 - V189.PhiIc x).im / (A1 - V189.PhiIc x).re)
        (𝓝[≠] (-(π / 6))) (𝓝 (1 / √3))) ∧
    (∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ₁ : ℝ, 0 < σ₁ → σ₁ ≤ σ₀ →
      ∃ xm xp : ℝ, xm < -(π / 6) ∧ -(π / 6) < xp ∧ (xm : ℂ) ∈ n48_fU0 ∧ (xp : ℂ) ∈ n48_fU0 ∧
      ‖A1 - V189.PhiIc xm‖ = σ₁ ∧ ‖A1 - V189.PhiIc xp‖ = σ₁ ∧
      (∀ x : ℝ, (x : ℂ) ∈ n48_fU0 → ‖A1 - V189.PhiIc x‖ = σ₁ → x = xm ∨ x = xp) ∧
      ∃ αm αp : ℝ, n48_fs xp = ((√(2 * σ₁) : ℝ) : ℂ) * cexp (αp * I) ∧
        n48_fs xm = -(((√(2 * σ₁) : ℝ) : ℂ) * cexp (αm * I)) ∧
        0 < 2 * αp ∧ 2 * αp ≤ π / 5 ∧ 0 < 2 * αm ∧ 2 * αm ≤ π / 5) ∧
    (∀ σ₁ α : ℝ, 0 < σ₁ → 0 ≤ α → 2 * α ≤ π / 5 → ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
      ‖ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I)‖ < 0.4 → ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      ((V189.PhiIc (n48_fu (ε * ((√(2 * σ₁) : ℝ) : ℂ) * cexp (α * I))) - A1) /
        ((t : ℂ) * (1 + σ * I))).re ≤ -0.8 * σ₁ * (1 / (t * (1 + σ ^ 2)))) ∧
    ((∀ xm xp : ℝ, xm < -(π / 6) → -(π / 6) < xp → ∀ x : ℝ, x ≤ xm ∨ xp ≤ x →
      ∀ t σ : ℝ, 0 < t → 0 ≤ σ →
      t * (V189.PhiI x / ((t : ℂ) * (1 + σ * I))).re ≤
        t * (A1 / ((t : ℂ) * (1 + σ * I))).re -
          3 / 8 * min (xp + π / 6) (-(π / 6) - xm) ^ 2 / (1 + σ ^ 2)) ∧
      (∀ t σ : ℝ, 0 < t → 0 ≤ σ →
        (A1 / ((t : ℂ) * (1 + σ * I))).re = V210.Vcl * σ / (2 * t * (1 + σ ^ 2)) ∧
        (A1 / ((t : ℂ) * (1 + σ * I))).re ≤ V210.Vcl / (4 * t))) :=
  ⟨n48_fP245_a, n48_fP245_b, n48_fP245_c,
    fun σ₁ α h1 h2 h3 ε hε hs t σ ht hσ ↦ n48_fP245_d σ₁ α h1 h2 h3 ε hε hs t σ ht hσ,
    n48_fP245_e⟩

end MockTheta.N48
