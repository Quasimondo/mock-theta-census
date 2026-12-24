module

public import MockTheta.N51GrowDefs
public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a): the heights `Im V` on the contour `C` (condition (L1) at real `x`)

Notation of v22 §1–§2 (`N51GrowDefs`): `r₀ = log|W|`, `η₀ = arg W ∈ (0, π)`,
`η* = 2π(1 − a)`, `V = n51_gV a`, the contour `γ = n51_gGam r₀ η₀` with `γ(0) = w₀ = Log W`.

* `n51_gh_Li2c_im_real`: `Li₂(x)` is real for real `x ≤ 1`; `n51_gh_Li2c_im_exp`:
  `Im Li₂(e^r) = −πr` for `r > 0` (the cut value from below, via the reflection formula and
  `n49_tendsto_Li2c_cut`);
* closed forms of `Im V` on the pieces: `C₁` `n51_gh_imV_top` (`−2πa·r`), `C₂`
  `n51_gh_imV_axis` (`Cl₂(η − π)`), `C₃` `n51_gh_imV_pi_nonpos` (`(η* − π)·r`),
  `n51_gh_imV_pi_pos` (`−2πa·r`), `n51_gh_imV_pi_lin` (linear in `λ`), `C₅` `n51_gh_imV_real`
  (`η*·r`);
* `C₄`: `n51_gh_phi_deriv` (`d/dη Im V(r + iη) = −r − ½·log(1 + 2e^r cos η + e^{2r})`),
  `n51_gh_phi_cont_pi` (left continuity at the corner `r + iπ`), and `n51_gh_C4`:
  `Im V(r₀ + iη) − Im V(w₀) ≥ (k/2)(η − η₀)²` on `[0, π]` (`log y ≤ y − 1` and Jordan);
* `n51_grow_imV0_neg`: `Im V(w₀) < 0`;
* `n51_grow_L1`: `Im V(γ(s)) − Im V(w₀) ≥ c·min(s², |s|)` for all real `s`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-- `Li₂(x)` is real for real `x ≤ 1`. -/
lemma n51_gh_Li2c_im_real {x : ℝ} (hx : x ≤ 1) : (Li2c x).im = 0 := by
  rw [Li2c]
  by_cases hI : IntervalIntegrable (fun t : ℝ ↦ (x : ℂ) * fL ((t : ℂ) * x)) volume 0 1
  · have h := intervalIntegral.intervalIntegral_im hI
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    have : ∫ t in (0 : ℝ)..1, ((x : ℂ) * fL ((t : ℂ) * x)).im = ∫ t in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rcases eq_or_ne ((t : ℂ) * x) 0 with h0 | h0
      · rw [h0, fL_zero]; simp
      have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
      have htx : t * x ≤ 1 := by nlinarith [ht.1, ht.2]
      rw [fL_eq h0]
      have e : (x : ℂ) * (-Complex.log (1 - (t : ℂ) * x) / ((t : ℂ) * x)) =
          -Complex.log (1 - (t : ℂ) * x) / (t : ℂ) := by
        have hx0 : (x : ℂ) ≠ 0 := right_ne_zero_of_mul h0
        field_simp
      rw [e, show (1 : ℂ) - (t : ℂ) * x = ((1 - t * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (by linarith)]
      rw [show -((Real.log (1 - t * x) : ℝ) : ℂ) / (t : ℂ) =
        ((-Real.log (1 - t * x) / t : ℝ) : ℂ) by push_cast; ring, ofReal_im]
    rw [this]; simp
  · rw [intervalIntegral.integral_undef hI]; simp

lemma n51_gh_exp_rot (r θ : ℝ) :
    -cexp ((r : ℂ) + ((π - θ : ℝ) : ℂ) * I) = ((Real.exp r : ℝ) : ℂ) * cexp (-(θ * I)) := by
  rw [ofReal_exp, ← Complex.exp_add]
  have : (r : ℂ) + ((π - θ : ℝ) : ℂ) * I = ((r : ℂ) + -(θ * I)) + π * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma n51_gh_exp_neg_pi (r : ℝ) :
    -cexp (-((r : ℂ) + π * I)) = ((Real.exp (-r) : ℝ) : ℂ) := by
  rw [ofReal_exp, neg_add, Complex.exp_add, Complex.exp_neg ((π : ℂ) * I), Complex.exp_pi_mul_I]
  push_cast; ring

/-- On the cut: `Im Li₂(e^r) = −πr` for `r > 0` (the value from below). -/
lemma n51_gh_Li2c_im_exp {r : ℝ} (hr : 0 < r) : (Li2c (Real.exp r)).im = -(π * r) := by
  have h1 := n49_tendsto_Li2c_cut (X := Real.exp r) (by linarith [Real.add_one_le_exp r])
  set w : ℝ → ℂ := fun θ ↦ (r : ℂ) + ((π - θ : ℝ) : ℂ) * I with hw
  set F : ℂ → ℂ := fun z ↦ -((π : ℂ) ^ 2 / 6) - z ^ 2 / 2 - Li2c (-cexp (-z)) with hF
  have hw0 : w 0 = (r : ℂ) + π * I := by simp [w]
  have hmem : -cexp (-((r : ℂ) + π * I)) ∈ Uslit := by
    rw [n51_gh_exp_neg_pi]
    refine mem_Ud.2 (Or.inl ?_)
    simp only [ofReal_re]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hFc : ContinuousAt F ((r : ℂ) + π * I) := by
    have hL : ContinuousAt (fun z : ℂ ↦ Li2c (-cexp (-z))) ((r : ℂ) + π * I) :=
      ContinuousAt.comp (g := Li2c) (hasDerivAt_Li2c hmem).continuousAt (by fun_prop)
    exact (continuousAt_const.sub (by fun_prop)).sub hL
  have hwc : Continuous w := by fun_prop
  have h2 : Tendsto (fun θ ↦ F (w θ)) (𝓝[>] 0) (𝓝 (F ((r : ℂ) + π * I))) := by
    rw [← hw0]
    exact ((hw0 ▸ hFc).tendsto.comp (hwc.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ),
      Li2c (((Real.exp r : ℝ) : ℂ) * cexp (-((θ : ℂ) * I))) = F (w θ) := by
    have h : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < π := nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
    filter_upwards [h, self_mem_nhdsWithin] with θ hθ hθ0
    have hθ0' : (0 : ℝ) < θ := hθ0
    have him : |(w θ).im| < π := by
      simp only [w, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, zero_add,
        mul_one]
      rw [abs_lt]; constructor <;> linarith
    have := n49_Li2c_reflect him
    rw [show -cexp (w θ) = ((Real.exp r : ℝ) : ℂ) * cexp (-(θ * I)) from n51_gh_exp_rot r θ]
      at this
    simp only [F]; linear_combination this
  have := tendsto_nhds_unique h1 (h2.congr' (hev.mono fun θ h ↦ h.symm))
  rw [this]
  simp only [F, n51_gh_exp_neg_pi, sub_im, neg_im, div_ofNat_im, n51_gh_Li2c_im_real
    (Real.exp_le_one_iff.2 (by linarith : -r ≤ 0))]
  simp [sq]
  ring

/-! ### Closed forms of `Im V` -/

/-- `Im V(w) = Re w·η* − Re w·Im w + Im Li₂(−e^w)`, `η* = 2π(1 − a)`. -/
lemma n51_gh_imV (a : ℝ) (w : ℂ) :
    (n51_gV a w).im = 2 * π * (1 - a) * w.re - w.re * w.im + (Li2c (-cexp w)).im := by
  simp only [n51_gV, sub_im, add_im, neg_im, div_ofNat_im, sq, mul_im, mul_re, I_re, I_im,
    ofReal_re, ofReal_im, re_ofNat, im_ofNat, sub_re, one_re, one_im]
  ring

/-- `C₅` (and `C₄` at `η = 0`): `Im V(r) = η*·r` for real `r`. -/
lemma n51_gh_imV_real (a r : ℝ) : (n51_gV a r).im = 2 * π * (1 - a) * r := by
  have h : -cexp (r : ℂ) = ((-Real.exp r : ℝ) : ℂ) := by push_cast [ofReal_exp]; ring
  rw [n51_gh_imV, h, n51_gh_Li2c_im_real (by linarith [Real.exp_pos r])]
  simp

/-- `C₁`: `Im V(2πi + r) = −2πa·r`. -/
lemma n51_gh_imV_top (a r : ℝ) : (n51_gV a (2 * π * I + r)).im = -(2 * π * a * r) := by
  have h : -cexp (2 * π * I + r) = ((-Real.exp r : ℝ) : ℂ) := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I]; push_cast [ofReal_exp]; ring
  rw [n51_gh_imV, h, n51_gh_Li2c_im_real (by linarith [Real.exp_pos r])]
  simp; ring

/-- `C₂`: `Im V(iη) = Cl₂(η − π)` for `π ≤ η ≤ 2π`. -/
lemma n51_gh_imV_axis (a : ℝ) {η : ℝ} (h1 : π ≤ η) (h2 : η ≤ 2 * π) :
    (n51_gV a ((η : ℂ) * I)).im = Cl2 (η - π) := by
  have h : -cexp ((η : ℂ) * I) = cexp (((η - π : ℝ) : ℂ) * I) := by
    rw [show (((η - π : ℝ) : ℂ) * I) = (η : ℂ) * I - π * I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]; ring
  rw [n51_gh_imV, h]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    mul_zero, zero_add]
  rcases h1.lt_or_eq with h1 | h1
  · exact (Cl2_eq_im (by linarith) (by linarith [Real.pi_pos])).symm
  · subst h1
    rw [sub_self, Cl2_zero, ofReal_zero, zero_mul, Complex.exp_zero, ← ofReal_one,
      n51_gh_Li2c_im_real le_rfl]

/-- `C₃`, `r ≤ 0`: `Im V(iπ + r) = (η* − π)·r`. -/
lemma n51_gh_imV_pi_nonpos (a : ℝ) {r : ℝ} (hr : r ≤ 0) :
    (n51_gV a (π * I + r)).im = (2 * π * (1 - a) - π) * r := by
  have h : -cexp (π * I + r) = ((Real.exp r : ℝ) : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; push_cast [ofReal_exp]; ring
  rw [n51_gh_imV, h, n51_gh_Li2c_im_real (Real.exp_le_one_iff.2 hr)]
  simp; ring

/-- `C₃`, `r > 0`: `Im V(iπ + r) = −2πa·r` (`Li₂` on the cut, value from below). -/
lemma n51_gh_imV_pi_pos (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (n51_gV a (π * I + r)).im = -(2 * π * a * r) := by
  have h : -cexp (π * I + r) = ((Real.exp r : ℝ) : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; push_cast [ofReal_exp]; ring
  rw [n51_gh_imV, h, n51_gh_Li2c_im_exp hr]
  simp; ring

/-- `C₃` is linear: `Im V(iπ + r₀λ) = λ·Im V(iπ + r₀)` for `0 ≤ λ`. -/
lemma n51_gh_imV_pi_lin (a r₀ : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (n51_gV a (π * I + ((r₀ * l : ℝ) : ℂ))).im = l * (n51_gV a (π * I + r₀)).im := by
  rcases le_or_gt r₀ 0 with h | h
  · rw [n51_gh_imV_pi_nonpos a h, n51_gh_imV_pi_nonpos a (mul_nonpos_of_nonpos_of_nonneg h hl)]
    ring
  · rcases hl.lt_or_eq with hl | hl
    · rw [n51_gh_imV_pi_pos a h, n51_gh_imV_pi_pos a (mul_pos h hl)]; ring
    · subst hl
      rw [mul_zero, n51_gh_imV_pi_nonpos a le_rfl]; ring

/-! ### `C₄`: the vertical line `Re w = r₀` -/

/-- `d/dη Im F(r + iη) = Re F′(r + iη)`. -/
lemma n51_gh_im_vert {F : ℂ → ℂ} {D : ℂ} {r η : ℝ} (h : HasDerivAt F D ((r : ℂ) + η * I)) :
    HasDerivAt (fun σ : ℝ ↦ (F ((r : ℂ) + σ * I)).im) D.re η := by
  have h1 : HasDerivAt (fun z : ℂ ↦ F ((r : ℂ) + z * I)) (D * I) (η : ℂ) := by
    have := h.comp (η : ℂ) (((hasDerivAt_id (η : ℂ)).mul_const I).const_add (r : ℂ))
    simp only [id, one_mul] at this
    convert this using 1
    funext z; simp [Function.comp]
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt η h1.comp_ofReal
  convert this using 1
  · funext σ; simp [Function.comp]
  · simp

lemma n51_gh_normSq (r η : ℝ) :
    normSq (1 + cexp ((r : ℂ) + η * I)) =
      1 + 2 * Real.exp r * Real.cos η + Real.exp r ^ 2 := by
  have e : 1 + cexp ((r : ℂ) + η * I) = ((1 + Real.exp r * Real.cos η : ℝ) : ℂ) +
      ((Real.exp r * Real.sin η : ℝ) : ℂ) * I := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  rw [e, normSq_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq η]

/-- `Re V′(r + iη) = −r − ½·log(1 + 2e^r cos η + e^{2r})`. -/
lemma n51_gh_reV1 (a r η : ℝ) :
    (n51_gV1 a ((r : ℂ) + η * I)).re =
      -r - Real.log (1 + 2 * Real.exp r * Real.cos η + Real.exp r ^ 2) / 2 := by
  simp only [n51_gV1, sub_re, neg_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
    re_ofNat, im_ofNat, log_re]
  rw [Complex.norm_def, n51_gh_normSq, Real.log_sqrt (by
    rw [← n51_gh_normSq]; exact normSq_nonneg _)]
  simp

lemma n51_gh_B_pos (r : ℝ) {η : ℝ} (hη : |η| < π) :
    0 < 1 + 2 * Real.exp r * Real.cos η + Real.exp r ^ 2 := by
  rw [← n51_gh_normSq]
  refine normSq_pos.2 (slitPlane_ne_zero (one_add_exp_mem_slitPlane ?_))
  simpa using hη

/-- Jordan: `y·sin y ≥ (2/π)·y²` for `|y| ≤ π/2`. -/
lemma n51_gh_jordan {y : ℝ} (hy : |y| ≤ π / 2) : 2 / π * y ^ 2 ≤ y * Real.sin y := by
  rw [abs_le] at hy
  rcases le_total 0 y with h | h
  · have := Real.mul_le_sin h hy.2
    nlinarith
  · have := Real.mul_le_sin (neg_nonneg.2 h) (by linarith)
    rw [Real.sin_neg] at this
    nlinarith

/-- `(cos η₀ − cos η)(η − η₀) ≥ (2δ/π²)(η − η₀)²` on `[0, π]`, `δ = min(η₀, π − η₀)`. -/
lemma n51_gh_cos_quad {η₀ η : ℝ} (h0 : 0 ≤ η₀) (h1 : η₀ ≤ π) (h2 : 0 ≤ η) (h3 : η ≤ π) :
    2 * min η₀ (π - η₀) / π ^ 2 * (η - η₀) ^ 2 ≤ (Real.cos η₀ - Real.cos η) * (η - η₀) := by
  have hpi := Real.pi_pos
  set x := (η + η₀) / 2
  set y := (η - η₀) / 2
  have hxd : x = (η + η₀) / 2 := rfl
  have hc : Real.cos η₀ - Real.cos η = 2 * Real.sin x * Real.sin y := by
    rw [Real.cos_sub_cos]
    rw [show (η₀ - η) / 2 = -y by simp only [y]; ring, Real.sin_neg,
      show (η₀ + η) / 2 = x by simp only [x]; ring]
    ring
  have hx : min η₀ (π - η₀) / π ≤ Real.sin x := by
    rcases le_total x (π / 2) with h | h
    · have hj := Real.mul_le_sin (by simp only [x]; linarith) h
      have : min η₀ (π - η₀) ≤ η₀ := min_le_left _ _
      rw [div_le_iff₀ hpi]
      have : 2 / π * x * π = 2 * x := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hj hpi.le]
    · have hj := Real.mul_le_sin (x := π - x) (by simp only [x]; linarith) (by linarith)
      rw [Real.sin_pi_sub] at hj
      have : min η₀ (π - η₀) ≤ π - η₀ := min_le_right _ _
      rw [div_le_iff₀ hpi]
      have : 2 / π * (π - x) * π = 2 * (π - x) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hj hpi.le]
  have hy := n51_gh_jordan (y := y) (by rw [abs_le]; simp only [y]; constructor <;> linarith)
  have hd0 : 0 ≤ min η₀ (π - η₀) / π := by
    have : 0 ≤ min η₀ (π - η₀) := le_min h0 (by linarith)
    positivity
  rw [hc]
  have e1 : (2 * Real.sin x * Real.sin y) * (η - η₀) = 4 * Real.sin x * (y * Real.sin y) := by
    simp only [y]; ring
  have e2 : 2 * min η₀ (π - η₀) / π ^ 2 * (η - η₀) ^ 2 =
      4 * (min η₀ (π - η₀) / π) * (2 / π * y ^ 2) := by
    simp only [y]; field_simp; ring
  rw [e1, e2]
  have hy0 : 0 ≤ 2 / π * y ^ 2 := by positivity
  have := mul_le_mul hx hy hy0 (by linarith)
  linarith

/-- `log A − log B` against `(A − B)/M` when `A − B` and `t` have the same sign. -/
lemma n51_gh_log_diff {A B M t : ℝ} (hA : 0 < A) (hB : 0 < B) (hAM : A ≤ M) (hBM : B ≤ M)
    (h : 0 ≤ (A - B) * t) : (A - B) / M * t ≤ (Real.log A - Real.log B) * t := by
  have hM : 0 < M := lt_of_lt_of_le hA hAM
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hAB : A - B ≤ 0 := by nlinarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hA hB)
    rw [Real.log_div hA.ne' hB.ne'] at hl
    have : (A - B) / M ≥ A / B - 1 := by
      rw [ge_iff_le, div_sub_one hB.ne', div_le_div_iff₀ hB hM]
      nlinarith
    nlinarith
  · simp [ht]
  · have hAB : 0 ≤ A - B := by nlinarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hB hA)
    rw [Real.log_div hB.ne' hA.ne'] at hl
    have : (A - B) / M ≤ 1 - B / A := by
      rw [one_sub_div hA.ne', div_le_div_iff₀ hM hA]
      nlinarith
    nlinarith

/-- `ψ′ = g ≥ k(x − x₀)` on `(x₀, x₁)`: `ψ(x) − ψ(x₀) ≥ (k/2)(x − x₀)²` on `[x₀, x₁]`. -/
lemma n51_gh_quad_right {φ g : ℝ → ℝ} {x₀ x₁ k : ℝ} (hc : ContinuousOn φ (Icc x₀ x₁))
    (hd : ∀ x ∈ Ioo x₀ x₁, HasDerivAt φ (g x) x) (hg : ∀ x ∈ Ioo x₀ x₁, k * (x - x₀) ≤ g x)
    {x : ℝ} (hx : x ∈ Icc x₀ x₁) : k / 2 * (x - x₀) ^ 2 ≤ φ x - φ x₀ := by
  have hmo : MonotoneOn (fun x ↦ φ x - k / 2 * (x - x₀) ^ 2) (Icc x₀ x₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ g x - k * (x - x₀))
      (convex_Icc _ _) (hc.sub (by fun_prop)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have := (hd x hx).sub ((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (k / 2))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp; ring
    · rw [interior_Icc] at hx; linarith [hg x hx]
  have := hmo ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at this
  linarith

lemma n51_gh_quad_left {φ g : ℝ → ℝ} {x₀ x₁ k : ℝ} (hc : ContinuousOn φ (Icc x₁ x₀))
    (hd : ∀ x ∈ Ioo x₁ x₀, HasDerivAt φ (g x) x) (hg : ∀ x ∈ Ioo x₁ x₀, g x ≤ k * (x - x₀))
    {x : ℝ} (hx : x ∈ Icc x₁ x₀) : k / 2 * (x - x₀) ^ 2 ≤ φ x - φ x₀ := by
  have hmo : AntitoneOn (fun x ↦ φ x - k / 2 * (x - x₀) ^ 2) (Icc x₁ x₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ g x - k * (x - x₀))
      (convex_Icc _ _) (hc.sub (by fun_prop)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have := (hd x hx).sub ((((hasDerivAt_id x).sub_const x₀).pow 2).const_mul (k / 2))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      simp; ring
    · rw [interior_Icc] at hx; linarith [hg x hx]
  have := hmo hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at this
  linarith

/-- `φ′(η) = −r − ½·log(1 + 2e^r cos η + e^{2r})` for `φ(η) = Im V(r + iη)`, `|η| < π`. -/
lemma n51_gh_phi_deriv (a r : ℝ) {η : ℝ} (hη : |η| < π) :
    HasDerivAt (fun σ : ℝ ↦ (n51_gV a ((r : ℂ) + σ * I)).im)
      (-r - Real.log (1 + 2 * Real.exp r * Real.cos η + Real.exp r ^ 2) / 2) η := by
  rw [← n51_gh_reV1]
  exact n51_gh_im_vert (n51_gV_hasDeriv a (by simpa using hη))

/-- `φ` is continuous from the left at the corner `η = π` (for `r ≥ 0` the cut is approached
from below, `n49_tendsto_Li2c_cut`). -/
lemma n51_gh_phi_cont_pi (a r : ℝ) :
    ContinuousWithinAt (fun σ : ℝ ↦ (n51_gV a ((r : ℂ) + σ * I)).im) (Iic π) π := by
  refine Complex.continuous_im.continuousAt.comp_continuousWithinAt ?_
  have hP : Continuous (fun σ : ℝ ↦
      -(((r : ℂ) + σ * I) ^ 2 / 2) - 2 * π * I * (a - 1) * ((r : ℂ) + σ * I)) := by fun_prop
  suffices hL : ContinuousWithinAt (fun σ : ℝ ↦ Li2c (-cexp ((r : ℂ) + σ * I))) (Iic π) π from
    hP.continuousWithinAt.add hL
  have hf : ∀ σ : ℝ, -cexp ((r : ℂ) + σ * I) =
      ((Real.exp r : ℝ) : ℂ) * cexp (-(((π - σ : ℝ) : ℂ) * I)) := by
    intro σ; rw [← n51_gh_exp_rot r (π - σ)]; congr 3; push_cast; ring
  have hpi : -cexp ((r : ℂ) + (π : ℝ) * I) = ((Real.exp r : ℝ) : ℂ) := by
    rw [hf π]; simp
  rcases lt_or_ge r 0 with hr | hr
  · have hmem : -cexp ((r : ℂ) + (π : ℝ) * I) ∈ Uslit := by
      rw [hpi]; exact mem_Ud.2 (Or.inl (by rw [ofReal_re]; exact Real.exp_lt_one_iff.2 hr))
    exact (ContinuousAt.comp (g := Li2c) (x := π)
      (f := fun σ : ℝ ↦ -cexp ((r : ℂ) + σ * I)) (hasDerivAt_Li2c hmem).continuousAt
      (by fun_prop)).continuousWithinAt
  · rw [← continuousWithinAt_Iio_iff_Iic]
    have hG := n49_tendsto_Li2c_cut (X := Real.exp r) (Real.one_le_exp hr)
    have hm : Tendsto (fun σ : ℝ ↦ π - σ) (𝓝[<] π) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun σ : ℝ ↦ π - σ) (𝓝 π) (𝓝 (π - π)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simp only [mem_Iio] at hσ; simp only [mem_Ioi]; linarith
    change Tendsto _ _ (𝓝 (Li2c (-cexp ((r : ℂ) + (π : ℝ) * I))))
    rw [hpi]
    refine (hG.comp hm).congr (fun σ ↦ ?_)
    simp only [Function.comp, hf σ]

section W

variable {a : ℝ} {W : ℂ}

lemma n51_gh_log_W (W : ℂ) : Complex.log W = ((Real.log ‖W‖ : ℝ) : ℂ) + (arg W : ℂ) * I := rfl

/-- **`C₄`**: `Im V(r₀ + iη) − Im V(w₀) ≥ (k/2)(η − η₀)²` for `0 ≤ η ≤ π`. -/
theorem n51_gh_C4 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) : ∃ k > 0, ∀ η ∈ Icc 0 π,
      k / 2 * (η - arg W) ^ 2 ≤ (n51_gV a ((Real.log ‖W‖ : ℂ) + η * I)).im -
        (n51_gV a (Complex.log W)).im := by
  set r₀ := Real.log ‖W‖ with hr₀
  set η₀ := arg W with hη₀
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hpi := Real.pi_pos
  set ρ := Real.exp r₀ with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set B : ℝ → ℝ := fun η ↦ 1 + 2 * ρ * Real.cos η + ρ ^ 2 with hB
  set φ : ℝ → ℝ := fun σ ↦ (n51_gV a ((r₀ : ℂ) + σ * I)).im with hφ
  set g : ℝ → ℝ := fun η ↦ -r₀ - Real.log (B η) / 2 with hg
  have hg0 : g η₀ = 0 := by
    have h := (n51_gcrit_re_im ha0 ha1 hW hWi).2
    have hB0 : B η₀ = ‖1 + W‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.exp_log (n51_gW_ne hWi), n51_gh_log_W,
        n51_gh_normSq]
    have : Real.log (B η₀) = 2 * Real.log ‖1 + W‖ := by rw [hB0, Real.log_pow]; norm_num
    simp only [g, this]; linarith
  have hBpos : ∀ η, 0 ≤ η → η < π → 0 < B η := fun η h0 h1 ↦
    n51_gh_B_pos r₀ (by rw [abs_lt]; constructor <;> linarith)
  have hBM : ∀ η, B η ≤ (1 + ρ) ^ 2 := fun η ↦ by
    simp only [B]; nlinarith [Real.cos_le_one η]
  set κ := 2 * min η₀ (π - η₀) / π ^ 2 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < min η₀ (π - η₀) := lt_min hη0 (by linarith)
    positivity
  set k := ρ / (1 + ρ) ^ 2 * κ with hk
  have hk0 : 0 < k := by positivity
  have hgk : ∀ η, 0 ≤ η → η < π → k * (η - η₀) ^ 2 ≤ g η * (η - η₀) := by
    intro η h0 h1
    have hq := n51_gh_cos_quad hη0.le hη1.le h0 h1.le
    have hAB : B η₀ - B η = 2 * ρ * (Real.cos η₀ - Real.cos η) := by simp only [B]; ring
    have hsq : 0 ≤ κ * (η - η₀) ^ 2 := by positivity
    have hl := n51_gh_log_diff (hBpos η₀ hη0.le hη1) (hBpos η h0 h1) (hBM η₀) (hBM η)
      (t := η - η₀) (by rw [hAB]; nlinarith)
    have hge : g η = (Real.log (B η₀) - Real.log (B η)) / 2 := by
      have : g η = g η - g η₀ := by rw [hg0, sub_zero]
      rw [this]; simp only [g]; ring
    rw [hge, hAB] at *
    have hM : 0 < (1 + ρ) ^ 2 := by positivity
    have e : 2 * ρ * (Real.cos η₀ - Real.cos η) / (1 + ρ) ^ 2 * (η - η₀) =
        2 * (ρ / (1 + ρ) ^ 2) * ((Real.cos η₀ - Real.cos η) * (η - η₀)) := by
      field_simp
    rw [e] at hl
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * (ρ / (1 + ρ) ^ 2))
    simp only [k]
    nlinarith
  have hd : ∀ x, 0 ≤ x → x < π → HasDerivAt φ (g x) x := fun x h0 h1 ↦
    n51_gh_phi_deriv a r₀ (by rw [abs_lt]; constructor <;> linarith)
  refine ⟨k, hk0, fun η hη ↦ ?_⟩
  change k / 2 * (η - η₀) ^ 2 ≤ φ η - φ η₀
  rcases le_total η₀ η with h | h
  · refine n51_gh_quad_right (g := g) (x₁ := π) ?_ (fun x hx ↦ hd x (by linarith [hx.1])
      hx.2) (fun x hx ↦ ?_) ⟨h, hη.2⟩
    · intro x hx
      rcases hx.2.lt_or_eq with hx2 | hx2
      · exact (hd x (by linarith [hx.1]) hx2).continuousAt.continuousWithinAt
      · subst hx2
        exact (n51_gh_phi_cont_pi a r₀).mono fun y hy ↦ hy.2
    · have h1 := hgk x (by linarith [hx.1]) hx.2
      have h2 : 0 < x - η₀ := by linarith [hx.1]
      nlinarith
  · refine n51_gh_quad_left (g := g) (x₁ := 0) ?_ (fun x hx ↦ hd x hx.1.le (by linarith [hx.2]))
      (fun x hx ↦ ?_) ⟨hη.1, h⟩
    · intro x hx
      exact (hd x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · have h1 := hgk x hx.1.le (by linarith [hx.2])
      have h2 : x - η₀ < 0 := by linarith [hx.2]
      nlinarith

/-- **`Im V(w₀) < 0`** (`= −Vol(z)`): below `η*·r₀` (if `r₀ ≤ 0`) or below the corner value
`−2πa·r₀` (if `r₀ > 0`). -/
theorem n51_grow_imV0_neg (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) :
    (n51_gV a (Complex.log W)).im < 0 := by
  obtain ⟨k, hk, hC4⟩ := n51_gh_C4 ha0 ha1 hW hWi
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hpi := Real.pi_pos
  rcases le_or_gt (Real.log ‖W‖) 0 with hr | hr
  · have h := hC4 0 ⟨le_rfl, hpi.le⟩
    rw [ofReal_zero, zero_mul, add_zero, n51_gh_imV_real] at h
    have : 0 < k / 2 * (0 - arg W) ^ 2 := by
      have : 0 - arg W ≠ 0 := by linarith
      positivity
    have : 2 * π * (1 - a) * Real.log ‖W‖ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hr
    linarith
  · have h := hC4 π ⟨hpi.le, le_rfl⟩
    rw [add_comm, n51_gh_imV_pi_pos a hr] at h
    have : 0 < k / 2 * (π - arg W) ^ 2 := by
      have : π - arg W ≠ 0 := by linarith
      positivity
    have : 0 < 2 * π * a * Real.log ‖W‖ := by positivity
    linarith

/-- **(L1) at real `x`** (v22 Theorem 13 (a), §2): along the contour `C`,
`Im V(γ(s)) − Im V(w₀) ≥ c·min(s², |s|)`. -/
theorem n51_grow_L1 (ha0 : 0 < a) (ha1 : a < 1) (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : 0 < W.im) :
    ∃ c > 0, ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_gV a (n51_gGam (Real.log ‖W‖) (arg W) s) - n51_gV a (Complex.log W)).im := by
  obtain ⟨k, hk, hC4⟩ := n51_gh_C4 ha0 ha1 hW hWi
  have hneg := n51_grow_imV0_neg ha0 ha1 hW hWi
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  have hpi := Real.pi_pos
  set r₀ := Real.log ‖W‖ with hr₀
  set η₀ := arg W with hη₀
  set H0 := (n51_gV a (Complex.log W)).im with hH0
  set es := 2 * π * (1 - a) with hes
  have hes0 : 0 < es := by simp only [es]; nlinarith
  set c₁ := (n51_gV a (π * I + (r₀ : ℂ))).im with hc₁
  have hc1 : k / 2 * (π - η₀) ^ 2 ≤ c₁ - H0 := by
    have := hC4 π ⟨hpi.le, le_rfl⟩
    rwa [add_comm] at this
  have hC5 : k / 2 * η₀ ^ 2 ≤ es * r₀ - H0 := by
    have := hC4 0 ⟨le_rfl, hpi.le⟩
    rw [ofReal_zero, zero_mul, add_zero, n51_gh_imV_real] at this
    simpa using this
  set m₃ := min (-H0) (k / 2 * (π - η₀) ^ 2) with hm₃
  have hm₃0 : 0 < m₃ := lt_min (by linarith) (by
    have : π - η₀ ≠ 0 := by linarith
    positivity)
  have hm₃a : m₃ ≤ -H0 := min_le_left _ _
  have hm₃b : m₃ ≤ k / 2 * (π - η₀) ^ 2 := min_le_right _ _
  set c := min (min (k / 2) (k / 2 * η₀)) (min (min es (2 * π * a)) (m₃ / (2 * π + 2)))
    with hc
  have hc_k : c ≤ k / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_kη : c ≤ k / 2 * η₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_es : c ≤ es := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc_a : c ≤ 2 * π * a :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc_m : c ≤ m₃ / (2 * π + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min hes0 (by positivity)) (by positivity))
  refine ⟨c, hc0, fun s ↦ ?_⟩
  have hmin0 : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg _) (abs_nonneg _)
  have hmin_abs : min (s ^ 2) |s| ≤ |s| := min_le_right _ _
  have hmin_sq : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
  have hcm : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * π + 1 → c * t ≤ m₃ := by
    intro t ht0 ht1
    calc c * t ≤ m₃ / (2 * π + 2) * (2 * π + 1) := mul_le_mul hc_m ht1 ht0 (by positivity)
      _ ≤ m₃ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hbd : |s| ≤ 2 * π + 1 → c * min (s ^ 2) |s| ≤ m₃ := fun h ↦
    (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans (hcm _ (abs_nonneg _) h)
  rw [sub_im, ← hH0]
  unfold n51_gGam
  split_ifs with h1 h2 h3 h4
  · -- `C₁`
    rw [n51_gh_imV_top]
    have hs : |s| = -s := abs_of_neg (by linarith)
    have e1 := hcm (-(η₀ - 2 * π - 1)) (by linarith) (by linarith)
    have e2 := mul_le_mul_of_nonneg_right hc_a (by linarith : 0 ≤ η₀ - 2 * π - 1 - s)
    have e3 : c * min (s ^ 2) |s| ≤ c * -s :=
      (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans_eq (by rw [hs])
    nlinarith
  · -- `C₂`
    push Not at h1
    rw [n51_gh_imV_axis a (by linarith) (by linarith)]
    have := (Cl2_Icc (x := η₀ - 1 - s - π) (by linarith) (by linarith)).1
    have := hbd (by rw [abs_le]; constructor <;> linarith)
    linarith
  · -- `C₃`
    push Not at h2
    rw [n51_gh_imV_pi_lin a r₀ (by linarith)]
    have := hbd (by rw [abs_le]; constructor <;> linarith)
    rcases le_total 0 c₁ with hc | hc
    · have : 0 ≤ (s - (η₀ - π - 1)) * c₁ := mul_nonneg (by linarith) hc
      linarith
    · have : c₁ ≤ (s - (η₀ - π - 1)) * c₁ := by nlinarith
      linarith
  · -- `C₄`
    push Not at h3
    have h := hC4 (η₀ - s) ⟨by linarith, by linarith⟩
    rw [show η₀ - s - η₀ = -s by ring, neg_sq] at h
    have := mul_le_mul hc_k hmin_sq hmin0 (by positivity)
    linarith
  · -- `C₅`
    push Not at h4
    rw [← ofReal_add, n51_gh_imV_real]
    have hs : |s| = s := abs_of_pos (by linarith)
    have e1 : c * min (s ^ 2) |s| ≤ c * s :=
      (mul_le_mul_of_nonneg_left hmin_abs hc0.le).trans_eq (by rw [hs])
    have e2 := mul_le_mul_of_nonneg_right hc_es (by linarith : 0 ≤ s - η₀)
    have e3 := mul_le_mul_of_nonneg_right hc_kη hη0.le
    nlinarith

end W

end MockTheta.N51
