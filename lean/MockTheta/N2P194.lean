module

public import MockTheta.N1P194
public import QSeries.Analytic.HankelLift
import Mathlib.Tactic

/-!
# v190 Lemma P194 (a) for contours that cross the negative real axis

`(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` for every contour `H` in `ℂ ∖ {0}` from `−∞` to `−∞`
once around `0` in the positive sense on which the integral converges absolutely
(`n2_IsHankelWind`): a path `γ : ℝ → ℂ`, continuous, with derivative `γ'` off a countable set,
`Re γ(s) → −∞` as `s → ±∞`, with a continuous logarithm `ℓ` (`e^ℓ = γ`; one always exists,
`QSeries.Analytic.exists_continuous_log`) whose argument `Im ℓ` lies in `(−3π/2, −π/2)` near
`s = −∞` and in `(π/2, 3π/2)` near `s = +∞`: the argument grows by one turn along the path.

The proof, with a primitive `Φ` of `w ↦ g(e^w)e^w` (`g = e^{A/τ+nτ}τ^j`):

* along the path, `∫_a^b g(γ)γ' = Φ(ℓ(b)) − Φ(ℓ(a))`
  (`QSeries.Analytic.integral_eq_logPrim_lift_sub_of_countable`);
* near `s = ±∞`, `ℓ = log(−γ) ± πi`, so `Φ(ℓ(s)) = Ψ_±(γ(s))` with the primitives
  `Ψ_±(z) = Φ(log(−z) ± πi)` of `g` on the half-plane `Re z < 0`;
* for a primitive `Ψ` of `g` on `Re z < 0`: `|Ψ(z) − V(Ψ)| ≤ K|z|^j e^{n Re z}` for `Re z ≤ −1`,
  `V(Ψ) = lim_{X→∞} Ψ(−X + i)`, and since the path has infinite length, the limits of `Ψ_±(γ(s))`
  are `V(Ψ_±)`;
* `V(Ψ₊) − V(Ψ₋) = Φ(w + 2πi) − Φ(w) = ∮_{|z|=1} g = 2πi·𝔅_j(A, n)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric QSeries.Analytic
open scoped Interval Nat

noncomputable section

namespace MockTheta.N2

open MockTheta.V210 MockTheta.Z7 MockTheta.N1

/-- A contour from `−∞` to `−∞` once around `0` in the positive sense, in `ℂ ∖ {0}`: `γ`
continuous, with derivative `γ'` off a countable set, `Re γ(s) → −∞` as `s → ±∞`, and a
continuous logarithm `ℓ` of `γ` with `Im ℓ ∈ (−3π/2, −π/2)` near `−∞` and
`Im ℓ ∈ (π/2, 3π/2)` near `+∞`. -/
def n2_IsHankelWind (γ γ' : ℝ → ℂ) : Prop :=
  Continuous γ ∧ (∃ C : Set ℝ, C.Countable ∧ ∀ s ∉ C, HasDerivAt γ (γ' s) s) ∧
    Tendsto (fun s ↦ (γ s).re) atTop atBot ∧ Tendsto (fun s ↦ (γ s).re) atBot atBot ∧
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ s, cexp (ℓ s) = γ s) ∧
      (∀ᶠ s in atTop, (ℓ s).im ∈ Ioo (π / 2) (3 * π / 2)) ∧
      (∀ᶠ s in atBot, (ℓ s).im ∈ Ioo (-(3 * π / 2)) (-(π / 2)))

/-- The contours of `n1_IsHankelGen` (in the slit plane) are of this kind, with `ℓ = log γ`. -/
lemma n2_of_slit {γ γ' : ℝ → ℂ} (h : n1_IsHankelGen γ γ') : n2_IsHankelWind γ γ' := by
  obtain ⟨hγ, hd, hslit, hreT, hreB, himT, himB⟩ := h
  refine ⟨hγ, hd, hreT, hreB, fun s ↦ Complex.log (γ s), ?_, fun s ↦ exp_log
    (slitPlane_ne_zero (hslit s)), ?_, ?_⟩
  · exact continuous_iff_continuousAt.2 fun s ↦
      (continuousAt_clog (hslit s)).comp hγ.continuousAt
  · filter_upwards [himT, hreT.eventually (eventually_lt_atBot 0)] with s him hre
    rw [log_im]
    have h1 : π / 2 < |arg (γ s)| := by
      by_contra hc; exact absurd (abs_arg_le_pi_div_two_iff.1 (not_lt.1 hc)) (not_le.2 hre)
    have h2 : 0 ≤ arg (γ s) := arg_nonneg_iff.2 him.le
    rw [abs_of_nonneg h2] at h1
    exact ⟨h1, (arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · filter_upwards [himB, hreB.eventually (eventually_lt_atBot 0)] with s him hre
    rw [log_im]
    have h1 : π / 2 < |arg (γ s)| := by
      by_contra hc; exact absurd (abs_arg_le_pi_div_two_iff.1 (not_lt.1 hc)) (not_le.2 hre)
    have h2 : arg (γ s) < 0 := arg_neg_iff.2 him
    rw [abs_of_neg h2] at h1
    exact ⟨by linarith [neg_pi_lt_arg (γ s), Real.pi_pos], by linarith⟩

/-! ### Primitives on the left half-plane -/

section Half

variable (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {Ψ : ℂ → ℂ}
  (hΨ : ∀ z : ℂ, z.re < 0 → HasDerivAt Ψ (bI A n j z) z)
include hn hΨ

omit hn hΨ in
lemma n2_cont_bI {z : ℂ} (hz : z.re < 0) : ContinuousAt (bI A n j) z :=
  z7_continuousAt_bI A n j fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl _ hz

omit hn in
/-- The horizontal segment: `∫_a^b g(t + ic) dt = Ψ(b + ic) − Ψ(a + ic)` for `a, b < 0`. -/
lemma n2_horiz (c : ℝ) {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ∫ t in a..b, bI A n j (t + c * I) = Ψ (b + c * I) - Ψ (a + c * I) := by
  have hm : ∀ t ∈ [[a, b]], ((t : ℂ) + c * I).re < 0 := fun t ht ↦ by
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero]
    exact lt_of_le_of_lt ht.2 (max_lt ha hb)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Ψ (t + c * I))
    (fun t ht ↦ ((hΨ _ (hm t ht)).comp_add_const (t : ℂ) (c * I)).comp_ofReal) ?_
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  exact ((n2_cont_bI A j (hm t ht)).comp
    (f := fun t : ℝ ↦ (t : ℂ) + c * I) (by fun_prop)).continuousWithinAt

/-- The vertical segment: `Ψ(−X + iy) − Ψ(−X + ic) → 0` as `X → ∞`. -/
lemma n2_tendsto_vert (y c : ℝ) :
    Tendsto (fun X : ℝ ↦ Ψ (-X + y * I) - Ψ (-X + c * I)) atTop (𝓝 0) := by
  have h0 := (z7_tendsto_segment A hn j (-c) y).const_mul I
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hm : ∀ t : ℝ, (-(X : ℂ) + t * I).re < 0 := fun t ↦ by simpa using hX
  have hd : ∀ t ∈ [[c, y]], HasDerivAt (fun t : ℝ ↦ Ψ (-(X : ℂ) + t * I))
      (bI A n j (-(X : ℂ) + t * I) * I) t := fun t _ ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ -(X : ℂ) + t * I) I t := by
      simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (-(X : ℂ))
    exact (hΨ _ (hm t)).comp t hl
  have hcont : ContinuousOn (fun t : ℝ ↦ bI A n j (-(X : ℂ) + t * I) * I) [[c, y]] :=
    fun t _ ↦ ((n2_cont_bI A j (hm t)).comp (f := fun t : ℝ ↦ -(X : ℂ) + t * I)
      (by fun_prop)).continuousWithinAt.mul continuousWithinAt_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [← h, intervalIntegral.integral_mul_const, neg_neg, mul_comm]

/-- `V(Ψ) = Ψ(−1 + i) − ∫_{−∞}^{−1} g(x + i) dx = lim_{X→∞} Ψ(−X + i)`. -/
def n2_VLim (A : ℂ) (n : ℝ) (j : ℕ) (Ψ : ℂ → ℂ) : ℂ :=
  Ψ (-1 + (1 : ℝ) * I) - ∫ x in Iic (-1 : ℝ), bI A n j (x + (1 : ℝ) * I)

omit hn hΨ in
lemma n2_V_sub (Ψ₁ Ψ₂ : ℂ → ℂ) :
    n2_VLim A n j Ψ₁ - n2_VLim A n j Ψ₂ = Ψ₁ (-1 + (1 : ℝ) * I) - Ψ₂ (-1 + (1 : ℝ) * I) := by
  simp only [n2_VLim]; ring

lemma n2_tendsto_V : Tendsto (fun X : ℝ ↦ Ψ (-X + (1 : ℝ) * I)) atTop (𝓝 (n2_VLim A n j Ψ)) := by
  have hlim := intervalIntegral_tendsto_integral_Iic (-1)
    ((z7_integrableOn_ray A hn j one_ne_zero 1).mono_set (Iic_subset_Iic.2 (by norm_num)))
    tendsto_neg_atTop_atBot
  refine (tendsto_const_nhds.sub hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [n2_horiz A j hΨ 1 (by linarith) (by norm_num)]
  push_cast; ring

/-- `|Ψ(z) − Ψ(−X + i Im z)| ≤ K|z|^j e^{n Re z}` for `Re z ≤ −1`, `−X ≤ Re z`. -/
lemma n2_F_sub_le {z : ℂ} (hzre : z.re ≤ -1) {X : ℝ} (hX : -X ≤ z.re) :
    ‖Ψ z - Ψ (-X + z.im * I)‖ ≤ n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
  have h := n2_horiz A j hΨ z.im (a := -X) (b := z.re) (by linarith) (by linarith)
  simp only [Complex.re_add_im] at h
  rw [show (((-X : ℝ) : ℂ) + z.im * I) = -X + z.im * I by push_cast; ring] at h
  rw [← h]
  set B := Real.exp ‖A‖ * (j ! * (2 / n) ^ j) * Real.exp (n / 2) * ‖z‖ ^ j *
    Real.exp (n * z.re / 2)
  have hB : 0 ≤ B := by positivity
  have hle := intervalIntegral.norm_integral_le_of_norm_le hX
    (ae_of_all _ fun t ht ↦ n1_norm_bI_line A hn j hzre ht.2)
    ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable
      (μ := volume) (-X) z.re)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hX]
  have hI : ∫ t in Ioc (-X) z.re, Real.exp (n * t / 2) ≤ Real.exp (n / 2 * z.re) / (n / 2) := by
    rw [← integral_exp_mul_Iic (half_pos hn) z.re]
    have e : (fun t : ℝ ↦ Real.exp (n * t / 2)) = fun t ↦ Real.exp (n / 2 * t) := by
      funext t; ring_nf
    rw [e]
    exact setIntegral_mono_set (integrableOn_exp_mul_Iic (half_pos hn) z.re)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun t ht ↦ Ioc_subset_Iic_self ht)
  calc B * ∫ t in Ioc (-X) z.re, Real.exp (n * t / 2)
      ≤ B * (Real.exp (n / 2 * z.re) / (n / 2)) := by gcongr
    _ = n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
        have e1 : Real.exp (n * z.re) = Real.exp (n * z.re / 2) * Real.exp (n / 2 * z.re) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1]; simp only [B, n1_K]; field_simp

/-- `|Ψ(z) − V(Ψ)| ≤ K|z|^j e^{n Re z}` for `Re z ≤ −1`. -/
lemma n2_F_V_le {z : ℂ} (hzre : z.re ≤ -1) :
    ‖Ψ z - n2_VLim A n j Ψ‖ ≤ n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) := by
  set e : ℝ → ℂ := fun X ↦ (Ψ (-X + z.im * I) - Ψ (-X + (1 : ℝ) * I)) +
    (Ψ (-X + (1 : ℝ) * I) - n2_VLim A n j Ψ)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (n2_tendsto_vert A hn j hΨ z.im 1).add
      ((n2_tendsto_V A hn j hΨ).sub_const (n2_VLim A n j Ψ))
    rw [sub_self, add_zero] at h
    exact h
  have hlim : Tendsto (fun X ↦ n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re) + ‖e X‖) atTop
      (𝓝 (n1_K A n j * ‖z‖ ^ j * Real.exp (n * z.re))) := by
    simpa using tendsto_const_nhds.add he.norm
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (-z.re)] with X hX
  have h1 := n2_F_sub_le A hn j hΨ hzre (X := X) (by linarith)
  calc ‖Ψ z - n2_VLim A n j Ψ‖
      = ‖(Ψ z - Ψ (-X + z.im * I)) + e X‖ := by simp only [e]; ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by gcongr)

/-- The end of a path: if `Ψ(γ(s)) → L` and `Re γ(s) → −∞`, then `L = V(Ψ)`. -/
lemma n2_end_eq {γ γ' : ℝ → ℂ} (hγ : Continuous γ) {C : Set ℝ} (hC : C.Countable)
    (hd : ∀ s ∉ C, HasDerivAt γ (γ' s) s) (hre : Tendsto (fun s ↦ (γ s).re) atTop atBot)
    (hi : Integrable (fun s ↦ bI A n j (γ s) * γ' s)) {L : ℂ}
    (hL : Tendsto (fun s ↦ Ψ (γ s)) atTop (𝓝 L)) : L = n2_VLim A n j Ψ := by
  by_contra hne
  set ε := ‖L - n2_VLim A n j Ψ‖
  have hε : 0 < ε := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hK := n1_K_pos A hn j
  set δ := ε / 2 / (n1_K A n j * Real.exp ‖A‖)
  have hδ : 0 < δ := by positivity
  have hinf : Tendsto (fun s ↦ ‖γ s‖) atTop atTop := by
    refine tendsto_atTop_mono (fun s ↦ ?_) (tendsto_neg_atBot_atTop.comp hre)
    have := (abs_le.1 (Complex.abs_re_le_norm (γ s))).1
    simp only [Function.comp]; linarith
  have hev : ∀ᶠ s in atTop, δ ≤ ‖bI A n j (γ s)‖ := by
    filter_upwards [(hL.eventually (Metric.ball_mem_nhds L (half_pos hε))),
      hre.eventually (eventually_le_atBot (-1))] with s hs1 hs3
    rw [dist_eq_norm] at hs1
    have hz1 : 1 ≤ ‖γ s‖ := by
      have := (abs_le.1 (Complex.abs_re_le_norm (γ s))).1; linarith
    have h1 := n2_F_V_le A hn j hΨ hs3
    have h2 := n1_norm_bI_ge A n j hz1
    have h3 : ε ≤ ‖Ψ (γ s) - n2_VLim A n j Ψ‖ + ‖Ψ (γ s) - L‖ := by
      have := norm_sub_le (Ψ (γ s) - n2_VLim A n j Ψ) (Ψ (γ s) - L)
      simp only [ε]
      calc ‖L - n2_VLim A n j Ψ‖
          = ‖(Ψ (γ s) - n2_VLim A n j Ψ) - (Ψ (γ s) - L)‖ := by ring_nf
        _ ≤ _ := this
    have h5 : ‖γ s‖ ^ j * Real.exp (n * (γ s).re) ≤ Real.exp ‖A‖ * ‖bI A n j (γ s)‖ := by
      have e : ‖γ s‖ ^ j * Real.exp (n * (γ s).re) = Real.exp ‖A‖ *
          (Real.exp (-‖A‖) * (‖γ s‖ ^ j * Real.exp (n * (γ s).re))) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [e]; gcongr
    have h4 : n1_K A n j * ‖γ s‖ ^ j * Real.exp (n * (γ s).re) ≤
        n1_K A n j * Real.exp ‖A‖ * ‖bI A n j (γ s)‖ := by
      rw [mul_assoc (n1_K A n j), mul_assoc (n1_K A n j)]
      exact mul_le_mul_of_nonneg_left h5 hK.le
    simp only [δ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hev
  exact false_of_le_norm_of_integrable hγ hC hd hinf hi hδ hs₀

end Half

/-! ### The two primitives `Φ(log(−z) ± πi)` -/

lemma n2_hasDerivAt_Ψ (A : ℂ) (n : ℝ) (j : ℕ) {Φ : ℂ → ℂ}
    (hΦ : ∀ w, HasDerivAt Φ (bI A n j (cexp w) * cexp w) w) (c : ℂ) (hc : cexp c = -1)
    (z : ℂ) (hz : z.re < 0) :
    HasDerivAt (fun z ↦ Φ (Complex.log (-z) + c)) (bI A n j z) z := by
  have hs : -z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simpa using hz))
  have h0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hl := ((hasDerivAt_log hs).comp z (hasDerivAt_neg z)).add_const c
  have h := (hΦ _).comp z hl
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  rw [Complex.exp_add, exp_log (neg_ne_zero.2 h0), hc]
  field_simp

/-- `ℓ = log(−γ) + c` where `e^c = −1` and `Im ℓ`, `Im c` differ by less than `π/2`, `Re γ < 0`. -/
lemma n2_lift_eq {z ℓ c : ℂ} (hexp : cexp ℓ = z) (hz : z.re < 0) (hc : cexp c = -1)
    (him : |ℓ.im - c.im| < π / 2) : ℓ = Complex.log (-z) + c := by
  have h0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  refine eq_of_exp_eq_of_abs_im_sub_lt ?_ ?_
  · rw [hexp, Complex.exp_add, exp_log (neg_ne_zero.2 h0), hc]; ring
  · have ha : |arg (-z)| < π / 2 :=
      abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hz))
    rw [add_im, log_im]
    have : |ℓ.im - (arg (-z) + c.im)| ≤ |ℓ.im - c.im| + |arg (-z)| := by
      rw [show ℓ.im - (arg (-z) + c.im) = (ℓ.im - c.im) - arg (-z) by ring]
      exact abs_sub _ _
    linarith [Real.pi_pos]

/-! ### Lemma P194 (a) -/

/-- **Lemma P194 (a)** of v190, for contours in `ℂ ∖ {0}`:
`(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` for every contour `H` of `n2_IsHankelWind` on which
the integral converges absolutely. -/
theorem n2_hankelWind (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {γ γ' : ℝ → ℂ}
    (hH : n2_IsHankelWind γ γ') (hi : Integrable (fun s ↦ bI A n j (γ s) * γ' s)) :
    (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j := by
  obtain ⟨hγ, ⟨C, hC, hd⟩, hreT, hreB, ℓ, hℓ, hexp, himT, himB⟩ := hH
  have hg := differentiableOn_Bj_integrand A n j
  obtain ⟨Φ, hΦ⟩ := exists_logPrim hg
  have hΦ' : ∀ w, HasDerivAt Φ (bI A n j (cexp w) * cexp w) w := hΦ
  have hftc : ∀ a b : ℝ, ∫ s in a..b, bI A n j (γ s) * γ' s = Φ (ℓ b) - Φ (ℓ a) := fun a b ↦
    integral_eq_logPrim_lift_sub_of_countable hΦ' hℓ hexp hC hd hi.intervalIntegrable
  -- the two primitives on the left half-plane
  have hcp : cexp (π * I) = -1 := exp_pi_mul_I
  have hcm : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, exp_pi_mul_I]; norm_num
  set Ψp : ℂ → ℂ := fun z ↦ Φ (Complex.log (-z) + π * I)
  set Ψm : ℂ → ℂ := fun z ↦ Φ (Complex.log (-z) + -(π * I))
  have hΨp := n2_hasDerivAt_Ψ A n j hΦ' _ hcp
  have hΨm := n2_hasDerivAt_Ψ A n j hΦ' _ hcm
  -- the limits at `±∞`
  have hLp : Tendsto (fun S ↦ Φ (ℓ S)) atTop
      (𝓝 (Φ (ℓ 0) + ∫ s in Ioi 0, bI A n j (γ s) * γ' s)) := by
    refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      tendsto_id)).congr fun S ↦ ?_
    simp only [id, hftc]; ring
  have hLm : Tendsto (fun S ↦ Φ (ℓ (-S))) atTop
      (𝓝 (Φ (ℓ 0) - ∫ s in Iic 0, bI A n j (γ s) * γ' s)) := by
    refine (tendsto_const_nhds.sub (intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      tendsto_neg_atTop_atBot)).congr fun S ↦ ?_
    simp only [hftc]; ring
  -- near `+∞`, `Φ(ℓ) = Ψ₊(γ)`
  have hUp : Φ (ℓ 0) + ∫ s in Ioi 0, bI A n j (γ s) * γ' s = n2_VLim A n j Ψp := by
    refine n2_end_eq A hn j hΨp hγ hC hd hreT hi (hLp.congr' ?_)
    filter_upwards [himT, hreT.eventually (eventually_lt_atBot 0)] with s hs hre
    have h := n2_lift_eq (hexp s) hre hcp (by
      rw [show (π * I : ℂ).im = π by simp, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    exact congrArg Φ h
  -- near `−∞`, `Φ(ℓ) = Ψ₋(γ)`, along the reversed path
  have hUm : Φ (ℓ 0) - ∫ s in Iic 0, bI A n j (γ s) * γ' s = n2_VLim A n j Ψm := by
    refine n2_end_eq A hn j hΨm (γ' := fun s ↦ -γ' (-s)) (C := Neg.neg ⁻¹' C)
      (hγ.comp continuous_neg) (hC.preimage neg_injective) (fun s hs ↦ ?_)
      (hreB.comp tendsto_neg_atTop_atBot) ?_ (hLm.congr' ?_)
    · have h := (hd (-s) hs).scomp s (hasDerivAt_neg s)
      simpa using h
    · refine (hi.comp_neg.neg).congr (ae_of_all _ fun s ↦ ?_)
      simp only [Function.comp, Pi.neg_apply]; ring
    · filter_upwards [tendsto_neg_atTop_atBot.eventually himB,
        tendsto_neg_atTop_atBot.eventually (hreB.eventually (eventually_lt_atBot 0))]
        with s hs hre
      have h := n2_lift_eq (hexp (-s)) hre hcm (by
        rw [show (-(π * I) : ℂ).im = -π by simp, abs_lt]; constructor <;> linarith [hs.1, hs.2])
      exact congrArg Φ h
  -- the integral is `V(Ψ₊) − V(Ψ₋) = ∮ g`
  have hint : ∫ s, bI A n j (γ s) * γ' s = n2_VLim A n j Ψp - n2_VLim A n j Ψm := by
    have h1 := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
    have h2 : Tendsto (fun S : ℝ ↦ ∫ s in (-S)..id S, bI A n j (γ s) * γ' s) atTop
        (𝓝 (n2_VLim A n j Ψp - n2_VLim A n j Ψm)) := by
      rw [← hUp, ← hUm]
      refine (hLp.sub hLm).congr fun S ↦ ?_
      simp only [id, hftc]
    exact tendsto_nhds_unique h1 h2
  have hP : n2_VLim A n j Ψp - n2_VLim A n j Ψm =
      ∮ z in C(0, 1), cexp (A / z + n * z) * z ^ j := by
    rw [n2_V_sub]
    simp only [Ψp, Ψm]
    rw [← logPrim_add_two_pi_I_sub hg hΦ' (Complex.log (-(-1 + ((1 : ℝ) : ℂ) * I)) + -(π * I))]
    congr 2; ring
  rw [hint, hP, ← z7_Bj_eq_bess, Bj]

/-- **Lemma P194 (a)** of v190.

Scope: for every complex `A`, real `n > 0` (the text: `n ≥ 1`) and `j ≥ 0`: the circle integral
`B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` equals the series `𝔅_j(A, n) =
Σ_m A^{m+j+1}nᵐ/(m!(m + j + 1)!)` (`z7_bess`; Mathlib has no `I_ν`, so the Bessel form is not
stated), and `(1/2πi)∫_H e^{A/τ+nτ}τ^j dτ = 𝔅_j(A, n)` for every contour `H` from `−∞` to `−∞`
once around `0` in the positive sense on which the integral converges absolutely. "Contour" is
read as `n2_IsHankelWind`: a path `γ : ℝ → ℂ` in `ℂ ∖ {0}` (it may cross the negative real axis
any number of times), continuous, with derivative `γ'` off a countable set (every piecewise `C¹`
path), with `Re γ(s) → −∞` as `s → ±∞`, and "once around `0` in the positive sense": a continuous
logarithm `ℓ` of `γ` (which exists for every such path, `QSeries.Analytic.exists_continuous_log`)
has `Im ℓ ∈ (−3π/2, −π/2)` near `s = −∞` and `Im ℓ ∈ (π/2, 3π/2)` near `s = +∞`, i.e. the
argument grows by one turn from the start to the end in the left half-plane; and
`∫_ℝ |g(γ(s))γ'(s)| ds < ∞` (absolute convergence). The slit-plane contours of
`MockTheta.N1.lemmaP194_a_gen` are a special case (`n2_of_slit`).

[formalises: v190 Lemma P194 (a)] -/
theorem lemmaP194_a (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    Bj A n j = z7_bess A n j ∧
    ∀ γ γ' : ℝ → ℂ, n2_IsHankelWind γ γ' → Integrable (fun s ↦ bI A n j (γ s) * γ' s) →
      (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j :=
  ⟨z7_Bj_eq_bess A n j, fun _ _ hH hi ↦ n2_hankelWind A hn j hH hi⟩

/-- **Lemma P194** of v190, the whole lemma.

Scope: (a) as in `lemmaP194_a` (contours in `ℂ ∖ {0}` from `−∞` to `−∞` once around `0`, with
absolutely convergent integral, `n > 0`); (b) and (c) as in `MockTheta.V210.lemmaP194_b`,
`lemmaP194_c` and `MockTheta.Z7.lemmaP194`: (b) for the whole segment from `t(1 − iλ)` to
`t(1 + iλ)` with the exponent `0.75√(Vn)` (text: `0.7421√(Vn)`) and the constant `4^{j+1}`,
(c) with the exponent `1.054√n` and the constant `2^{j+1}`.

[formalises: v190 Lemma P194] -/
theorem lemmaP194 (j : ℕ) :
    (∀ (A : ℂ) (n : ℝ), 0 < n →
      Bj A n j = z7_bess A n j ∧
      ∀ γ γ' : ℝ → ℂ, n2_IsHankelWind γ γ' → Integrable (fun s ↦ bI A n j (γ s) * γ' s) →
        (2 * π * I)⁻¹ * ∫ s, bI A n j (γ s) * γ' s = z7_bess A n j) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-lamB)..lamB, bI (I * (Vcl / 2 : ℝ)) n j
        ((tn Vcl n : ℂ) * (1 + σ * I)) * ((tn Vcl n : ℂ) * I)) -
          z7_bess (I * (Vcl / 2 : ℝ)) n j‖ ≤ 4 ^ (j + 1) * Real.exp (0.75 * √(Vcl * n))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ‖(2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - z7_bess A0 n j‖ ≤
          2 ^ (j + 1) * Real.exp (1.054 * √(n : ℝ))) :=
  ⟨fun A _ hn ↦ lemmaP194_a A hn j, (Z7.lemmaP194 j).2.1, (Z7.lemmaP194 j).2.2⟩

end MockTheta.N2
