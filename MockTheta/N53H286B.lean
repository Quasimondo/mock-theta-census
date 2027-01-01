module

public import MockTheta.N53H286A
public import QSeries.Analytic.LogisticLine
import Mathlib.Tactic

/-!
# v257 Theorem 286, part B: the limits of the three vertical integrals and the endpoint sum

Notation of `N53H286A.lean`: `f = n50_p348_f θ c τ` the summand, `t = |τ|`,
`L = log 2 + iθ` (`n53_h_L`), and the paths `Γ(h)` of Lemma P349 (`n50_p349_path`).

* `n53_h_dct`: dominated convergence for `∫_0^{η(τ)} g_τ` with `η(τ) → ∞`;
* `n53_h_ray`: `|∫_0^∞ F| ≤ A·x₀ + (8/5)·D` if `|F| ≤ A` on `(0, x₀)` and `|F(x)| ≤ D e^{−5x/8}`
  beyond;
* `n53_h_kp_vert`, `n53_h_km_vert`: the kernels on `Re κ = −½` are `−1/(1 + e^{2π|y|})`, (4.1);
* `n53_h_reS_axis`: Lemma P347 (a) for `S_θ = n50_p348_S` and `0 ≤ v ≤ π/3`;
* `n53_h_endpoint`: **(5.1)**, `A₀ + A₊ + A₋ = 1/(1 − 2e^{iθ})` for `0 < θ < 2π`, from the
  logistic integral `∫_ℝ e^{μs}/(1 + e^s) ds = π/sin πμ` (`QSeries.Analytic.integral_logistic_line`)
  in place of the continuation in `L` of the text: `A₀ + A₊ + A₋ = i∫_ℝ e^{L(−½ − iy)}/(1 + e^{2πy})
  dy` after reflecting `y ↦ −y` on the half-line.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N45 MockTheta.N50 QSeries.Analytic

/-! ### Dominated convergence on growing intervals -/

/-- Dominated convergence for `∫_0^{η(τ)} g_τ(y) dy` with `η(τ) → ∞`. -/
lemma n53_h_dct {l : Filter ℂ} [l.IsCountablyGenerated] {g : ℂ → ℝ → ℂ} {η : ℂ → ℝ}
    {G : ℝ → ℂ} {bd : ℝ → ℝ} (hη : Tendsto η l atTop)
    (hc : ∀ᶠ τ in l, 0 ≤ η τ ∧ ContinuousOn (g τ) (Icc 0 (η τ)))
    (hb : ∀ᶠ τ in l, ∀ y ∈ Icc 0 (η τ), ‖g τ y‖ ≤ bd y) (hb0 : ∀ y, 0 ≤ bd y)
    (hbi : IntegrableOn bd (Ioi 0))
    (hlim : ∀ y, 0 < y → Tendsto (fun τ ↦ g τ y) l (𝓝 (G y))) :
    Tendsto (fun τ ↦ ∫ y in (0 : ℝ)..η τ, g τ y) l (𝓝 (∫ y in Ioi 0, G y)) := by
  have e : ∀ᶠ τ in l, ∫ y in Ioi 0, (Ioc 0 (η τ)).indicator (g τ) y =
      ∫ y in (0 : ℝ)..η τ, g τ y := by
    filter_upwards [hc] with τ ⟨h0, _⟩
    rw [intervalIntegral.integral_of_le h0, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self]
  refine (tendsto_integral_filter_of_dominated_convergence bd ?_ ?_ hbi ?_).congr' e
  · filter_upwards [hc] with τ ⟨_, hcont⟩
    refine (aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 ?_
    rw [Measure.restrict_restrict measurableSet_Ioc]
    exact (hcont.mono (inter_subset_left.trans Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.inter measurableSet_Ioi)
  · filter_upwards [hb] with τ hτ
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y _ ↦ ?_)
    by_cases hy : y ∈ Ioc 0 (η τ)
    · rw [indicator_of_mem hy]; exact hτ y ⟨hy.1.le, hy.2⟩
    · rw [indicator_of_notMem hy, norm_zero]; exact hb0 y
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    refine (hlim y hy).congr' ?_
    filter_upwards [hη.eventually_ge_atTop y] with τ h
    rw [indicator_of_mem (show y ∈ Ioc 0 (η τ) from ⟨hy, h⟩)]

/-! ### A bound for integrals over a ray -/

/-- `|∫_0^∞ F| ≤ A·x₀ + (8/5)·D` if `|F| ≤ A` on `(0, x₀)` and `|F(x)| ≤ D e^{−5x/8}` for
`x ≥ x₀`. -/
lemma n53_h_ray {F : ℝ → ℂ} {x₀ A D : ℝ} (hx₀ : 0 ≤ x₀) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h1 : ∀ x, 0 < x → x < x₀ → ‖F x‖ ≤ A)
    (h2 : ∀ x, x₀ ≤ x → ‖F x‖ ≤ D * Real.exp (-(5 / 8) * x)) :
    ‖∫ x in Ioi 0, F x‖ ≤ A * x₀ + D * (8 / 5) := by
  set g : ℝ → ℝ := fun x ↦ (Iio x₀).indicator (fun _ ↦ A) x + D * Real.exp (-(5 / 8) * x)
  have hmeas : volume.restrict (Ioi (0 : ℝ)) (Iio x₀) = ENNReal.ofReal x₀ := by
    rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have hi1 : Integrable ((Iio x₀).indicator fun _ ↦ A) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_const (by rw [hmeas]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Iio
  have hi2 : IntegrableOn (fun x : ℝ ↦ D * Real.exp (-(5 / 8) * x)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 5 / 8)).const_mul D
  have hg : IntegrableOn g (Ioi 0) := hi1.add hi2
  have hle : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ‖F x‖ ≤ g x := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    have he : 0 ≤ D * Real.exp (-(5 / 8) * x) := by positivity
    by_cases hxx : x < x₀
    · simp only [g, indicator_of_mem (show x ∈ Iio x₀ from hxx)]
      linarith [h1 x hx hxx]
    · push Not at hxx
      simp only [g, indicator_of_notMem (show x ∉ Iio x₀ from not_lt.2 hxx), zero_add]
      exact h2 x hxx
  refine (norm_integral_le_of_norm_le hg hle).trans (le_of_eq ?_)
  simp only [g]
  rw [integral_add hi1 hi2, integral_indicator_const _ measurableSet_Iio, measureReal_def,
    hmeas, ENNReal.toReal_ofReal hx₀, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : -(5 / 8 : ℝ) < 0)]
  simp only [smul_eq_mul, mul_zero, Real.exp_zero]
  ring

/-! ### Real limits -/

lemma n53_h_exp_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.exp (-(a / t)) ≤ 2 * t ^ 2 / a ^ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ a / t)
  have h2 : (a / t) ^ 2 / 2 ≤ Real.exp (a / t) := by
    have : 0 ≤ a / t := by positivity
    nlinarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h3 : 1 = 2 * t ^ 2 / a ^ 2 * ((a / t) ^ 2 / 2) := by field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `(5/t + ½)·e^{−a/t} → 0` as `t → 0⁺`, for `a > 0`. -/
lemma n53_h_lim_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (5 / t + 1 / 2) * Real.exp (-(a / t))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (10 * t + t ^ 2) / a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ (10 * t + t ^ 2) / a ^ 2) (𝓝 0) (𝓝 ((10 * 0 + 0 ^ 2) / a ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 0)
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : (0 : ℝ) < t := ht
    positivity
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have := n53_h_exp_le ha ht0
    calc (5 / t + 1 / 2) * Real.exp (-(a / t)) ≤ (5 / t + 1 / 2) * (2 * t ^ 2 / a ^ 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (10 * t + t ^ 2) / a ^ 2 := by field_simp; ring

/-- `e^{−a/t} → 0` as `t → 0⁺`, for `a > 0`. -/
lemma n53_h_lim_exp0 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(a / t))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * t ^ 2 / a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ 2 * t ^ 2 / a ^ 2) (𝓝 0) (𝓝 (2 * 0 ^ 2 / a ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t ↦ (Real.exp_pos _).le) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact n53_h_exp_le ha ht

/-! ### The kernels -/

lemma n53_h_kp_vert (y : ℝ) :
    n50_p349_kp (((-1 / 2 : ℝ) : ℂ) + y * I) = -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) := by
  have e : -(2 * π * I * (((-1 / 2 : ℝ) : ℂ) + y * I)) = π * I + ((2 * π * y : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have h : ∀ z : ℂ, (-1 * z - 1)⁻¹ = -(1 + z)⁻¹ := fun z ↦ by
    rw [show -1 * z - 1 = -(1 + z) by ring, inv_neg]
  rw [n50_p349_kp, e, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  exact h _

lemma n53_h_km_vert (y : ℝ) :
    n50_p349_km (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) := by
  have e : 2 * π * I * (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      -(π * I) + ((2 * π * y : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  have h : ∀ z : ℂ, (-1 * z - 1)⁻¹ = -(1 + z)⁻¹ := fun z ↦ by
    rw [show -1 * z - 1 = -(1 + z) by ring, inv_neg]
  rw [n50_p349_km, e, Complex.exp_add, Complex.exp_neg_pi_mul_I]
  push_cast
  exact h _

lemma n53_h_kern_le (y : ℝ) (hy : 0 ≤ y) :
    ‖(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)‖ ≤ Real.exp (-(2 * π) * y) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [show -(2 * π) * y = -(2 * π * y) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (2 * π * y)])

/-- `1/(e^{2πM} − 1) ≤ 2e^{−2πM}` for `2πM ≥ 1`. -/
lemma n53_h_kern_horiz {M : ℝ} (hM : 1 ≤ 2 * π * M) :
    1 / (Real.exp (2 * π * M) - 1) ≤ 2 * Real.exp (-(2 * π * M)) := by
  have h2 : 2 ≤ Real.exp (2 * π * M) := by
    have := Real.add_one_le_exp (2 * π * M); linarith
  rw [Real.exp_neg, div_le_iff₀ (by linarith)]
  have := Real.exp_pos (2 * π * M)
  have e : (Real.exp (2 * π * M))⁻¹ * Real.exp (2 * π * M) = 1 := inv_mul_cancel₀ this.ne'
  nlinarith

lemma n53_h_kp_horiz {κ : ℂ} (h : 1 ≤ 2 * π * κ.im) :
    ‖n50_p349_kp κ‖ ≤ 2 * Real.exp (-(2 * π * κ.im)) := by
  have hpos : 0 < κ.im := by
    by_contra hn; push Not at hn; nlinarith [Real.pi_pos]
  rw [n50_p349_kp_eq (exp_two_pi_I_ne_one (ne_int_of_im_ne hpos.ne')), norm_neg]
  exact (norm_sumKer_add_one_le_of_im_pos hpos).trans (n53_h_kern_horiz h)

lemma n53_h_km_horiz {κ : ℂ} (h : 1 ≤ 2 * π * -κ.im) :
    ‖n50_p349_km κ‖ ≤ 2 * Real.exp (-(2 * π * -κ.im)) := by
  have hneg : κ.im < 0 := by
    by_contra hn; push Not at hn; nlinarith [Real.pi_pos]
  rw [n50_p349_km_eq]
  refine (norm_sumKer_le_of_im_neg hneg).trans ?_
  rw [show -(2 * π * κ.im) = 2 * π * -κ.im by ring]
  exact n53_h_kern_horiz h

/-! ### The action on the imaginary axis and on the lines `Im u = ±π/3` -/

lemma n53_h_ne_one {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ π / 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    -cexp (-2 * ((s * v : ℝ) * I)) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [neg_re, show -2 * ((s * v : ℝ) * I) = ((-2 * (s * v) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, one_re] at hre
  have hc : -(1 / 2) ≤ Real.cos (-2 * (s * v)) := by
    have e : Real.cos (-2 * (s * v)) = Real.cos (2 * v) := by
      rcases hs with rfl | rfl
      · rw [show -2 * (1 * v) = -(2 * v) by ring, Real.cos_neg]
      · congr 1; ring
    rw [e]
    have h3 : Real.cos (2 * π / 3) ≤ Real.cos (2 * v) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    have h4 : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  linarith

/-- Lemma P347 (a) for `S_θ = n50_p348_S`: `Re S_θ(±iv) = (3/2)v² ∓ θv` for `0 ≤ v ≤ π/3`. -/
lemma n53_h_reS_axis (θ : ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ π / 3) :
    (n50_p348_S θ ((v : ℂ) * I)).re = 3 / 2 * v ^ 2 - θ * v ∧
      (n50_p348_S θ (-((v : ℂ) * I))).re = 3 / 2 * v ^ 2 + θ * v := by
  have ha := N45.n45_P347_a θ h0 (by linarith [Real.pi_pos])
  have n1 := n53_h_ne_one h0 h1 1 (Or.inl rfl)
  have n2 := n53_h_ne_one h0 h1 (-1) (Or.inr rfl)
  push_cast at n1 n2
  rw [one_mul] at n1
  rw [show (-1 : ℂ) * v * I = -(v * I) by ring] at n2
  constructor
  · rw [n50_p348_S_eq_n45_S θ (by simp) n1]; exact ha.1
  · rw [n50_p348_S_eq_n45_S θ (by simp) n2]; exact ha.2

/-- On the lines `|v| = π/3`, `ρ_v(r) ≤ ρ_v(0)` for `r ≥ 0` (Lemma P347 (b)). -/
lemma n53_h_rho_anti (θ : ℝ) {v : ℝ} (hv : |v| = π / 3) {r : ℝ} (hr : 0 ≤ r) :
    n50_p347_rho θ v r ≤ n50_p347_rho θ v 0 := by
  have hv' : |v| ≤ 1.25 := by rw [hv]; linarith [Real.pi_lt_d2]
  have hanti : AntitoneOn (n50_p347_rho θ v) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := n45_g v)
      (fun x hx ↦ (n50_p347_hasDerivAt_rho θ hv' hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx
      exact (n50_p347_hasDerivAt_rho θ hv' (le_of_lt hx)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      exact n45_g_third hv (le_of_lt hx)
  exact hanti (mem_Ici.2 le_rfl) hr hr

lemma n53_h_rho_zero (θ : ℝ) :
    n50_p347_rho θ (π / 3) 0 = π ^ 2 / 6 - θ * (π / 3) ∧
      n50_p347_rho θ (-(π / 3)) 0 = π ^ 2 / 6 + θ * (π / 3) := by
  have h := n53_h_reS_axis θ (v := π / 3) (by positivity) le_rfl
  push_cast at h
  refine ⟨?_, ?_⟩
  · rw [n50_p347_rho]; push_cast; rw [zero_add, h.1]; ring
  · rw [n50_p347_rho]; push_cast
    rw [zero_add, show -(π / 3 : ℂ) * I = -(π / 3 * I) by ring, h.2]; ring

/-! ### (5.1): the sum of the three endpoint limits -/

/-- The integrand `e^{L(−½ − iy)}/(1 + e^{2πy})` on the whole line. -/
def n53_h_phi (θ : ℝ) (y : ℝ) : ℂ :=
  cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)) *
    (((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)

lemma n53_h_L_re (θ : ℝ) : (n53_h_L θ).re = Real.log 2 := by
  rw [n53_h_L, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma n53_h_L_im (θ : ℝ) : (n53_h_L θ).im = θ := by
  rw [n53_h_L, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

lemma n53_h_norm_exp_L (θ : ℝ) (y : ℝ) :
    ‖cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I))‖ =
      Real.exp (-(Real.log 2 / 2)) * Real.exp (-θ * y) := by
  rw [Complex.norm_exp, ← Real.exp_add, mul_re, n53_h_L_re, n53_h_L_im]
  congr 1
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im]
  ring

lemma n53_h_cont_kern : Continuous fun y : ℝ ↦ (((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) :=
  continuous_ofReal.comp ((continuous_const.add (by fun_prop)).inv₀
    fun y ↦ (by positivity : (0 : ℝ) < 1 + Real.exp (2 * π * y)).ne')

/-- **(5.1)**: for `0 < θ < 2π`,
`i∫_0^∞ e^{L(−½+iy)} dy − i∫_0^∞ e^{L(−½+iy)}/(1 + e^{2πy}) dy
+ i∫_0^∞ e^{L(−½−iy)}/(1 + e^{2πy}) dy
= 1/(1 − 2e^{iθ})`. -/
theorem n53_h_endpoint {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    I * (∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I))) +
      I * (∫ y in Ioi (0 : ℝ), cexp (n53_h_L θ * (((-1 / 2 : ℝ) : ℂ) + y * I)) *
        -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)) +
      I * (∫ y in Ioi (0 : ℝ), n53_h_phi θ y) = 1 / (1 - 2 * cexp (θ * I)) := by
  have hpi := Real.pi_pos
  set L := n53_h_L θ with hL
  set e : ℂ := ((2 * π : ℝ) : ℂ) with he
  set μ : ℂ := -(I * L) / e with hμ
  have he0 : e ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hμe : μ * e = -(I * L) := by rw [hμ]; field_simp
  have hre1 : 0 < (μ * e).re := by
    rw [hμe, neg_re, mul_re, I_re, I_im, n53_h_L_im]; linarith
  have hre2 : ((μ - 1) * e).re < 0 := by
    rw [sub_mul, hμe, sub_re, neg_re, mul_re, I_re, I_im, n53_h_L_im]
    simp only [one_mul, he, ofReal_re]
    linarith
  obtain ⟨hint, hval⟩ := integral_logistic_line (e := e) (μ := μ) (by simp [he]; positivity)
    hre1 hre2
  -- `φ` as a multiple of the logistic integrand
  have hphi : ∀ r : ℝ, n53_h_phi θ r =
      cexp (-L / 2) / e * (logisticKer μ (r * e) * e) := by
    intro r
    rw [n53_h_phi, logisticKer, ← hL]
    have h2 : cexp ((r : ℂ) * e) = ((Real.exp (2 * π * r) : ℝ) : ℂ) := by
      rw [ofReal_exp, he]; push_cast; ring_nf
    rw [h2]
    have h3 : L * (((-1 / 2 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) = -L / 2 + μ * (r * e) := by
      rw [show μ * (r * e) = (μ * e) * r by ring, hμe]; push_cast; ring
    rw [h3, Complex.exp_add]
    push_cast
    field_simp
  have hphi_int : Integrable (n53_h_phi θ) := by
    have := hint.const_mul (cexp (-L / 2) / e)
    exact this.congr (Eventually.of_forall fun r ↦ (hphi r).symm)
  have hphi_val : ∫ r : ℝ, n53_h_phi θ r = cexp (-L / 2) / e * (π / Complex.sin (π * μ)) := by
    simp_rw [hphi]; rw [integral_const_mul, hval]
  -- the half-line pieces
  have hG0 : IntegrableOn (fun y : ℝ ↦ cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I))) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 h0).const_mul
      (Real.exp (-(Real.log 2 / 2)))) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y ↦ ?_)
    rw [hL, n53_h_norm_exp_L]
  have hG1 : IntegrableOn (fun y : ℝ ↦ cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I)) *
      -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ)) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 h0).const_mul
      (Real.exp (-(Real.log 2 / 2)))) (Continuous.aestronglyMeasurable
        ((by fun_prop : Continuous fun y : ℝ ↦ cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I))).mul
          n53_h_cont_kern.neg)) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_neg, hL, n53_h_norm_exp_L, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h4 : (1 + Real.exp (2 * π * y))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (2 * π * y)])
    have h5 : 0 ≤ Real.exp (-(Real.log 2 / 2)) * Real.exp (-θ * y) := by positivity
    nlinarith
  have hsum : ∀ y : ℝ, cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I)) +
      cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I)) * -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) =
      n53_h_phi θ (-y) := by
    intro y
    have hE := Real.exp_pos (2 * π * y)
    have hk : 1 - (1 + Real.exp (2 * π * y))⁻¹ = (1 + Real.exp (2 * π * -y))⁻¹ := by
      rw [show 2 * π * -y = -(2 * π * y) by ring, Real.exp_neg]
      field_simp
      ring
    rw [n53_h_phi, ← hL, neg_neg, ← hk]
    push_cast
    ring
  have hA : (∫ y in Ioi (0 : ℝ), cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I))) +
      ∫ y in Ioi (0 : ℝ), cexp (L * (((-1 / 2 : ℝ) : ℂ) + y * I)) *
        -(((1 + Real.exp (2 * π * y))⁻¹ : ℝ) : ℂ) = ∫ y in Iic (0 : ℝ), n53_h_phi θ y := by
    rw [← integral_add hG0 hG1]
    simp_rw [hsum]
    rw [integral_comp_neg_Ioi (f := n53_h_phi θ), neg_zero]
  have hwhole := intervalIntegral.integral_Iic_add_Ioi (b := 0) hphi_int.integrableOn
    hphi_int.integrableOn
  rw [← mul_add, ← mul_add, hA, hwhole, hphi_val]
  -- the final algebra
  have hπμ : (π : ℂ) * μ = (-L / 2) * I := by
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    rw [hμ, he]; push_cast; field_simp
  have hsh : Complex.sinh (-L / 2) = (cexp (-L / 2) - cexp (L / 2)) / 2 := by
    have h2 := Complex.two_sinh (-L / 2)
    rw [show -(-L / 2) = L / 2 by ring] at h2
    linear_combination h2 / 2
  have hEL : cexp L = 2 * cexp (θ * I) := by
    rw [hL, n53_h_L, Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num)]
    push_cast; ring_nf
  have hL2 : cexp (L / 2) * cexp (L / 2) = cexp L := by
    rw [← Complex.exp_add]; ring_nf
  have hnorm : ‖cexp L‖ = 2 := by
    rw [hEL, norm_mul, Complex.norm_exp_ofReal_mul_I]; norm_num
  have hne1 : 1 - cexp L ≠ 0 := fun h ↦ by
    rw [show cexp L = 1 by linear_combination -h, norm_one] at hnorm; norm_num at hnorm
  have hE2 : cexp (-L / 2) * cexp (L / 2) = 1 := by
    rw [← Complex.exp_add]; ring_nf; simp
  rw [hπμ, Complex.sin_mul_I, hsh, ← hEL, ← hL2]
  rw [← hL2] at hne1
  generalize cexp (-L / 2) = b at *
  generalize cexp (L / 2) = a at *
  have hd : b - a ≠ 0 := by
    intro h
    have : b = a := sub_eq_zero.1 h
    rw [this] at hE2
    exact hne1 (by rw [hE2]; ring)
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have h1 : I * (b / e * (π / ((b - a) / 2 * I))) = b / (b - a) := by
    rw [he]; push_cast; field_simp
  rw [h1, div_eq_div_iff hd hne1]
  linear_combination (-a) * hE2

end MockTheta.N53
