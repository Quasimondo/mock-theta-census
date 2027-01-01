module

public import QSeries.Analytic.QuadCauchy
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Fourier integrals of `1/sinh` along a horizontal line

For `Re a > 0`, `0 < c < Re(1/a)` and `|Im w| < π Re a`, with `σ = t + ic`,
`K_a(w) = ∫_ℝ e^{−iwσ}/sinh(πaσ) dt` (`sinhK`) and `G_a(w) = ∫_ℝ e^{−iwσ}/(σ·sinh(πaσ)) dt`
(`sinhG`). The line `Im σ = c` lies strictly between the zeros `0` and `i/a` of `sinh(πaσ)`
(the zeros are `ik/a`, of height `k·Re(1/a)`), and the integrands are
`O(e^{(|Im w| − π Re a)|t|})`.

* `integrable_sinhK_integrand`, `integrable_sinhG_integrand`: both integrands are integrable.
* `sinhK_mul_one_add_exp`: `K_a(w)·(1 + e^{w/a}) = −2i e^{w/a}/a`. The integrand
  `f(σ) = e^{−iwσ}/sinh(πaσ)` satisfies `f(σ + i/a) = −e^{w/a} f(σ)`; the residue theorem on the
  parallelogram `−T + ic + [0, 2T] + [0, 1]·i/a` (`pgramInt_div_eq_sum_residues`) with the
  simple pole `i/a` of residue `e^{w/a}/(−πa)`, and `T → ∞` (the slanted sides tend to `0`).
* `hasDerivAt_sinhG`: `d/dw G_a(w) = −i K_a(w)`.
* `exp_neg_sinhG_half`: `exp(−G_a(w)/2) = 1 + e^{w/a}`: `exp(G/2)(1 + e^{w/a})` has derivative
  `0` on the strip `|Im w| < π Re a` and tends to `1` as `w → −∞` along `ℝ`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval Real

/-- `K_a(w) = ∫_ℝ e^{−iwσ}/sinh(πaσ) dt`, `σ = t + ic`. -/
noncomputable def sinhK (a w : ℂ) (c : ℝ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * w * (t + c * I))) / Complex.sinh (π * a * (t + c * I))

/-- `G_a(w) = ∫_ℝ e^{−iwσ}/(σ·sinh(πaσ)) dt`, `σ = t + ic`. -/
noncomputable def sinhG (a w : ℂ) (c : ℝ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * a * (t + c * I)))

/-! ### Bounds -/

/-- `‖sinh z‖ ≥ (e^{|Re z|} − 1)/2`. -/
lemma half_exp_abs_re_sub_half_le_norm_sinh (z : ℂ) :
    Real.exp |z.re| / 2 - 1 / 2 ≤ ‖Complex.sinh z‖ := by
  have h : Complex.sinh z = (cexp z - cexp (-z)) / 2 := rfl
  rw [h, norm_div, Complex.norm_ofNat]
  have h1 := norm_sub_norm_le (cexp z) (cexp (-z))
  have h2 := norm_sub_norm_le (cexp (-z)) (cexp z)
  rw [norm_sub_rev] at h2
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h1 h2
  rcases le_total 0 z.re with hz | hz
  · rw [abs_of_nonneg hz]
    have : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · rw [abs_of_nonpos hz]
    have : Real.exp z.re ≤ 1 := Real.exp_le_one_iff.2 hz
    linarith

/-- `Re(πaσ) = π(Re a·Re σ − Im a·Im σ)`. -/
lemma re_ofReal_pi_mul_mul (a σ : ℂ) : (π * a * σ).re = π * (a.re * σ.re - a.im * σ.im) := by
  simp [mul_re, mul_im]; ring

/-- `1/|sinh(πaσ)| ≤ 4e^{π|Im a|M − π Re a·|Re σ|}` for `|Im σ| ≤ M` and `|Re σ|` large. -/
lemma inv_norm_sinh_le {a σ : ℂ} {M : ℝ} (ha : 0 < a.re) (hσ : |σ.im| ≤ M)
    (hR : π * |a.im| * M + 1 ≤ π * a.re * |σ.re|) :
    ‖Complex.sinh (π * a * σ)‖⁻¹ ≤ 4 * Real.exp (π * |a.im| * M - π * a.re * |σ.re|) := by
  set X := π * a.re * |σ.re| - π * |a.im| * M
  have hX : 1 ≤ X := by linarith
  have hre : X ≤ |(π * a * σ).re| := by
    rw [re_ofReal_pi_mul_mul]
    have h1 : |a.im * σ.im| ≤ |a.im| * M := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
    have h2 : |a.re * σ.re| = a.re * |σ.re| := by rw [abs_mul, abs_of_pos ha]
    have h3 := abs_sub_abs_le_abs_sub (a.re * σ.re) (a.im * σ.im)
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have : X = π * (a.re * |σ.re| - |a.im| * M) := by simp only [X]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  have he : Real.exp X ≤ Real.exp |(π * a * σ).re| := Real.exp_le_exp.2 hre
  have h2 : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have hs := half_exp_abs_re_sub_half_le_norm_sinh (π * a * σ)
  have hpos : 0 < Real.exp X / 4 := by positivity
  have hle : Real.exp X / 4 ≤ ‖Complex.sinh (π * a * σ)‖ := by linarith
  calc ‖Complex.sinh (π * a * σ)‖⁻¹ ≤ (Real.exp X / 4)⁻¹ := inv_anti₀ hpos hle
    _ = 4 * Real.exp (π * |a.im| * M - π * a.re * |σ.re|) := by
      rw [show π * |a.im| * M - π * a.re * |σ.re| = -X by simp only [X]; ring, Real.exp_neg]
      field_simp

/-- `|e^{−iwσ}| = e^{Im w·Re σ + Re w·Im σ}`. -/
lemma norm_cexp_neg_I_mul (w σ : ℂ) :
    ‖cexp (-(I * w * σ))‖ = Real.exp (w.im * σ.re + w.re * σ.im) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring

/-- `|e^{−iwσ}| ≤ e^{ρM}e^{ν|Re σ|}` for `|Im σ| ≤ M`, `|Im w| ≤ ν`, `|Re w| ≤ ρ`. -/
lemma norm_cexp_neg_I_mul_le {w σ : ℂ} {ν ρ M : ℝ} (hσ : |σ.im| ≤ M) (hν : |w.im| ≤ ν)
    (hρ : |w.re| ≤ ρ) : ‖cexp (-(I * w * σ))‖ ≤ Real.exp (ρ * M) * Real.exp (ν * |σ.re|) := by
  rw [norm_cexp_neg_I_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : w.im * σ.re ≤ ν * |σ.re| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hν (abs_nonneg _))
  have h2 : w.re * σ.im ≤ ρ * M := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hρ hσ (abs_nonneg _) ((abs_nonneg _).trans hρ))
  linarith

/-- `|e^{−iwσ}/sinh(πaσ)| ≤ Ce^{(ν − π Re a)|Re σ|}` for `|Im σ| ≤ M` and `|Re σ|` large. -/
lemma norm_sinhF_le {a w σ : ℂ} {M ν ρ : ℝ} (ha : 0 < a.re) (hσ : |σ.im| ≤ M)
    (hR : π * |a.im| * M + 1 ≤ π * a.re * |σ.re|) (hν : |w.im| ≤ ν) (hρ : |w.re| ≤ ρ) :
    ‖cexp (-(I * w * σ)) / Complex.sinh (π * a * σ)‖ ≤
      4 * Real.exp (ρ * M + π * |a.im| * M) * Real.exp ((ν - π * a.re) * |σ.re|) := by
  rw [norm_div, div_eq_mul_inv]
  calc ‖cexp (-(I * w * σ))‖ * ‖Complex.sinh (π * a * σ)‖⁻¹
      ≤ (Real.exp (ρ * M) * Real.exp (ν * |σ.re|)) *
          (4 * Real.exp (π * |a.im| * M - π * a.re * |σ.re|)) :=
        mul_le_mul (norm_cexp_neg_I_mul_le hσ hν hρ) (inv_norm_sinh_le ha hσ hR)
          (by positivity) (by positivity)
    _ = 4 * (Real.exp (ρ * M) * Real.exp (ν * |σ.re|) *
          Real.exp (π * |a.im| * M - π * a.re * |σ.re|)) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, mul_assoc (4 : ℝ), ← Real.exp_add]; congr 2; ring

/-- `e^{−κ|t|}` is integrable on `ℝ` for `κ > 0`. -/
lemma integrable_rexp_neg_mul_abs {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun t : ℝ ↦ Real.exp (-κ * |t|) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hκ 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    simp only; rw [abs_of_nonpos ht]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioi
    simp only; rw [abs_of_pos ht]

/-- A continuous function bounded by `Ce^{−κ|t|}` for `|t| ≥ R` is integrable on `ℝ`. -/
lemma integrable_of_continuous_of_tail {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) {C κ R : ℝ} (hκ : 0 < κ)
    (hb : ∀ t, R ≤ |t| → ‖g t‖ ≤ C * Real.exp (-κ * |t|)) : Integrable g := by
  rw [← integrableOn_univ, ← union_compl_self (Icc (-R) R), integrableOn_union]
  refine ⟨hg.continuousOn.integrableOn_compact isCompact_Icc, ?_⟩
  refine Integrable.mono' ((integrable_rexp_neg_mul_abs hκ).const_mul C).integrableOn
    hg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc.compl).2
      (Eventually.of_forall fun t ht ↦ hb t ?_))
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h | h
  · exact le_abs.2 (Or.inr (by linarith))
  · exact le_abs.2 (Or.inl h.le)

/-- The zeros of `σ ↦ sinh(πaσ)` are the points `ik/a`, `k ∈ ℤ`. -/
lemma sinh_pi_mul_eq_zero {a σ : ℂ} (ha : a ≠ 0) (h : Complex.sinh (π * a * σ) = 0) :
    ∃ k : ℤ, σ = k * I / a := by
  have hs : Complex.sin (π * a * σ * I) = 0 := by rw [Complex.sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 hs
  refine ⟨-k, ?_⟩
  rw [eq_div_iff ha]
  refine mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_
  push_cast
  linear_combination (-I) * hk + π * a * σ * I_sq

/-- `Im(k·i·b) = k Re b`. -/
lemma im_intCast_mul_I_mul (k : ℤ) (b : ℂ) : ((k : ℂ) * I * b).im = k * b.re := by
  simp [mul_im, mul_re]

/-- `sinh(πaσ) ≠ 0` on the line `Im σ = c`, `0 < c < Re(1/a)`. -/
lemma sinh_line_ne_zero {a : ℂ} {c : ℝ} (hc : 0 < c) (hca : c < (a⁻¹).re) (t : ℝ) :
    Complex.sinh (π * a * (t + c * I)) ≠ 0 := by
  intro h
  have ha : a ≠ 0 := by rintro rfl; simp at hca; linarith
  obtain ⟨k, hk⟩ := sinh_pi_mul_eq_zero ha h
  have him := congrArg Complex.im hk
  rw [div_eq_mul_inv, im_intCast_mul_I_mul, show ((t : ℂ) + c * I).im = c by simp] at him
  have hr : 0 < (a⁻¹).re := hc.trans hca
  have h1 : (0 : ℝ) < k := by
    by_contra hk0; push Not at hk0; nlinarith
  have h2 : (k : ℝ) < 1 := by
    by_contra hk0; push Not at hk0; nlinarith
  have : (0 : ℤ) < k := by exact_mod_cast h1
  have : k < 1 := by exact_mod_cast h2
  omega

/-! ### Integrability -/

lemma im_line_point (t c : ℝ) : ((t : ℂ) + c * I).im = c := by simp

lemma re_line_point (t c : ℝ) : ((t : ℂ) + c * I).re = t := by simp

/-- The dominating function `e^{ν|t|}/|sinh(πa(t + ic))|`, `ν < π Re a`, is integrable. -/
theorem integrable_exp_mul_inv_norm_sinh {a : ℂ} {c ν : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hν : ν < π * a.re) :
    Integrable fun t : ℝ ↦ Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹ := by
  have hne := sinh_line_ne_zero hc hca
  have hcont : Continuous fun t : ℝ ↦
      Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹ :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (ν * |t|)).mul
      ((by fun_prop : Continuous fun t : ℝ ↦ ‖Complex.sinh (π * a * (t + c * I))‖).inv₀
        fun t ↦ norm_ne_zero_iff.2 (hne t))
  refine integrable_of_continuous_of_tail hcont (C := 4 * Real.exp (π * |a.im| * c))
    (κ := π * a.re - ν) (R := (π * |a.im| * c + 1) / (π * a.re)) (by linarith) fun t ht ↦ ?_
  have hσ : |((t : ℂ) + c * I).im| ≤ c := by rw [im_line_point, abs_of_pos hc]
  have hR : π * |a.im| * c + 1 ≤ π * a.re * |((t : ℂ) + c * I).re| := by
    rw [re_line_point]; rwa [div_le_iff₀' (by positivity)] at ht
  have h := inv_norm_sinh_le ha hσ hR
  rw [re_line_point] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹
      ≤ Real.exp (ν * |t|) * (4 * Real.exp (π * |a.im| * c - π * a.re * |t|)) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, mul_assoc (4 : ℝ), ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Pointwise bound for the integrand of `sinhK`, uniform in `w`. -/
lemma norm_sinhK_integrand_le {a w : ℂ} {c ν ρ : ℝ} (t : ℝ) (hc : 0 ≤ c) (hν : |w.im| ≤ ν)
    (hρ : |w.re| ≤ ρ) :
    ‖cexp (-(I * w * (t + c * I))) / Complex.sinh (π * a * (t + c * I))‖ ≤
      Real.exp (ρ * c) * (Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹) := by
  rw [norm_div, div_eq_mul_inv, ← mul_assoc]
  have hσ : |((t : ℂ) + c * I).im| ≤ c := by rw [im_line_point, abs_of_nonneg hc]
  have h := norm_cexp_neg_I_mul_le hσ hν hρ
  rw [re_line_point] at h
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 (norm_nonneg _))

/-- Pointwise bound for the integrand of `sinhG`, uniform in `w`. -/
lemma norm_sinhG_integrand_le {a w : ℂ} {c ν ρ : ℝ} (t : ℝ) (hc : 0 < c) (hν : |w.im| ≤ ν)
    (hρ : |w.re| ≤ ρ) :
    ‖cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * a * (t + c * I)))‖ ≤
      c⁻¹ * (Real.exp (ρ * c) *
        (Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹)) := by
  have hσ : c ≤ ‖(t : ℂ) + c * I‖ := by
    have := abs_im_le_norm ((t : ℂ) + c * I)
    rwa [im_line_point, abs_of_pos hc] at this
  rw [div_mul_eq_div_div_swap, norm_div, div_eq_mul_inv _ ‖(t : ℂ) + c * I‖, mul_comm]
  exact mul_le_mul (inv_anti₀ hc hσ) (norm_sinhK_integrand_le t hc.le hν hρ) (norm_nonneg _)
    (inv_nonneg.2 hc.le)

lemma continuous_sinhK_integrand {a w : ℂ} {c : ℝ} (hc : 0 < c) (hca : c < (a⁻¹).re) :
    Continuous fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / Complex.sinh (π * a * (t + c * I)) :=
  Continuous.div (f := fun t : ℝ ↦ cexp (-(I * w * (t + c * I))))
    (g := fun t : ℝ ↦ Complex.sinh (π * a * (t + c * I))) (by fun_prop) (by fun_prop)
    (sinh_line_ne_zero hc hca)

lemma continuous_sinhG_integrand {a w : ℂ} {c : ℝ} (hc : 0 < c) (hca : c < (a⁻¹).re) :
    Continuous fun t : ℝ ↦
      cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * a * (t + c * I))) :=
  Continuous.div (f := fun t : ℝ ↦ cexp (-(I * w * (t + c * I))))
    (g := fun t : ℝ ↦ ((t : ℂ) + c * I) * Complex.sinh (π * a * (t + c * I))) (by fun_prop)
    (by fun_prop) fun t ↦ mul_ne_zero
    (fun h ↦ by have := congrArg Complex.im h; rw [im_line_point] at this; simp at this; linarith)
    (sinh_line_ne_zero hc hca t)

/-- The integrand of `sinhK` is integrable. -/
theorem integrable_sinhK_integrand {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hw : |w.im| < π * a.re) :
    Integrable fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / Complex.sinh (π * a * (t + c * I)) :=
  Integrable.mono' ((integrable_exp_mul_inv_norm_sinh ha hc hca hw).const_mul
    (Real.exp (|w.re| * c))) (continuous_sinhK_integrand hc hca).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_sinhK_integrand_le t hc.le le_rfl le_rfl)

/-- The integrand of `sinhG` is integrable. -/
theorem integrable_sinhG_integrand {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hw : |w.im| < π * a.re) :
    Integrable fun t : ℝ ↦
      cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * a * (t + c * I))) :=
  Integrable.mono' (((integrable_exp_mul_inv_norm_sinh ha hc hca hw).const_mul
    (Real.exp (|w.re| * c))).const_mul c⁻¹) (continuous_sinhG_integrand hc hca).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_sinhG_integrand_le t hc le_rfl le_rfl)

/-! ### The functional equation of `sinhK` -/

/-- The integrand `e^{−iwσ}/sinh(πaσ)` of `sinhK` as a function of `σ`. -/
noncomputable def sinhF (a w σ : ℂ) : ℂ := cexp (-(I * w * σ)) / Complex.sinh (π * a * σ)

/-- `f(σ + i/a) = −e^{w/a} f(σ)`. -/
lemma sinhF_add_I_div {a : ℂ} (w σ : ℂ) (ha : a ≠ 0) :
    sinhF a w (σ + I / a) = -cexp (w / a) * sinhF a w σ := by
  have h1 : cexp (-(I * w * (σ + I / a))) = cexp (-(I * w * σ)) * cexp (w / a) := by
    rw [← Complex.exp_add]; congr 1; linear_combination (-(w / a)) * I_sq
  have h2 : Complex.sinh (π * a * (σ + I / a)) = -Complex.sinh (π * a * σ) := by
    have e : (π : ℂ) * a * (σ + I / a) = π * a * σ + π * I := by field_simp
    rw [e, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi,
      Complex.sin_pi]
    ring
  rw [sinhF, sinhF, h1, h2, div_neg]; ring

lemma re_line_add (x c τ : ℝ) (b : ℂ) : ((x : ℂ) + c * I + τ * (I * b)).re = x - τ * b.im := by
  simp [mul_re]; ring

lemma im_line_add (x c τ : ℝ) (b : ℂ) : ((x : ℂ) + c * I + τ * (I * b)).im = c + τ * b.re := by
  simp [mul_im]

/-- The integrals of `sinhF` over the slanted sides `[x + ic, x + ic + i/a]` tend to `0` as
`|x| → ∞`. -/
theorem tendsto_segInt_sinhF_side {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hw : |w.im| < π * a.re) {x : ℝ → ℝ} (hx : Tendsto (fun T ↦ |x T|) atTop atTop) :
    Tendsto (fun T ↦ segInt (sinhF a w) (x T + c * I) (x T + c * I + I / a)) atTop (𝓝 0) := by
  set m := ‖a⁻¹‖
  set M := c + m
  set κ := π * a.re - |w.im|
  have hκ : 0 < κ := by simp only [κ]; linarith
  set K := 4 * Real.exp (|w.re| * M + π * |a.im| * M)
  set R₀ := m + (π * |a.im| * M + 1) / (π * a.re)
  have hlim : Tendsto (fun T ↦ K * Real.exp (κ * m + -(κ * |x T|)) * ‖I / a‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T ↦ κ * m + -(κ * |x T|)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (hx.const_mul_atTop hκ))
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul K).mul_const ‖I / a‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hx.eventually_ge_atTop R₀] with T hT
  have e : (x T : ℂ) + c * I + I / a - (x T + c * I) = I / a := by ring
  have h := norm_segInt_le (h := sinhF a w) (a := (x T : ℂ) + c * I)
    (c := (x T : ℂ) + c * I + I / a) (B := K * Real.exp (κ * m + -(κ * |x T|))) fun τ hτ ↦ by
      rw [e]
      have hre := re_line_add (x T) c τ a⁻¹
      have him := im_line_add (x T) c τ a⁻¹
      rw [← div_eq_mul_inv] at hre him
      set σ := (x T : ℂ) + c * I + τ * (I / a)
      have hb1 : |τ * (a⁻¹).im| ≤ m := by
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (abs_im_le_norm _)
      have hb2 : |τ * (a⁻¹).re| ≤ m := by
        rw [abs_mul, abs_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (abs_re_le_norm _)
      have hσi : |σ.im| ≤ M := by
        rw [him]; exact (abs_add_le _ _).trans (by rw [abs_of_pos hc]; simp only [M]; linarith)
      have hσr : |x T| - m ≤ |σ.re| := by
        rw [hre]
        have := abs_sub_abs_le_abs_sub (x T) (τ * (a⁻¹).im)
        linarith
      have hR : π * |a.im| * M + 1 ≤ π * a.re * |σ.re| := by
        have h0 : (π * |a.im| * M + 1) / (π * a.re) ≤ |σ.re| := by simp only [R₀] at hT; linarith
        rwa [div_le_iff₀' (by positivity)] at h0
      refine (norm_sinhF_le ha hσi hR le_rfl le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have : κ * (|x T| - m) ≤ κ * |σ.re| := mul_le_mul_of_nonneg_left hσr hκ.le
      simp only [κ] at this ⊢
      linarith
  rwa [e] at h

/-- **The functional equation of `sinhK`**: shifting the line of integration by `i/a` (the
integrand picks up the factor `−e^{w/a}`) across the simple pole `i/a` of residue
`e^{w/a}/(−πa)`. -/
theorem sinhK_mul_one_add_exp {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hw : |w.im| < π * a.re) :
    sinhK a w c * (1 + cexp (w / a)) = -2 * I * cexp (w / a) / a := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  set E := cexp (w / a) with hE
  set r := (a⁻¹).re
  set q := (a⁻¹).im
  have hr : 0 < r := hc.trans hca
  set β := c / r
  have hβ0 : 0 < β := div_pos hc hr
  have hβ1 : β < 1 := (div_lt_one hr).2 hca
  have hβr : β * r = c := div_mul_cancel₀ c hr.ne'
  have hb : a⁻¹ = r + q * I := (Complex.re_add_im _).symm
  have hIa : I / a = -q + r * I := by rw [div_eq_mul_inv, hb]; linear_combination q * I_sq
  have hcβ : (c : ℂ) = β * r := by rw [← hβr]; push_cast; ring
  have hsI : (π : ℂ) * a * (I / a) = π * I := by field_simp
  have hlin : ∀ σ, HasDerivAt (fun σ ↦ (π : ℂ) * a * σ) ((π : ℂ) * a) σ := fun σ ↦ by
    simpa using (hasDerivAt_id σ).const_mul ((π : ℂ) * a)
  have hderiv : ∀ σ, deriv (fun σ ↦ Complex.sinh (π * a * σ)) σ =
      Complex.cosh (π * a * σ) * (π * a) := fun σ ↦ (HasDerivAt.csinh (hlin σ)).deriv
  have hD : Differentiable ℂ fun σ ↦ Complex.sinh (π * a * σ) := fun σ ↦
    (HasDerivAt.csinh (hlin σ)).differentiableAt
  -- the residue theorem on the parallelogram `−T + ic + [0, 2T] + [0, 1]·i/a`
  have hres : ∀ T : ℝ, |β * q| < T →
      pgramInt (sinhF a w) (-T + c * I) 1 (I / a) (2 * T) 1 = -2 * I * E / a := by
    intro T hT
    have hT0 : 0 < T := (abs_nonneg _).trans_lt hT
    obtain ⟨hT1, hT2⟩ := abs_lt.1 hT
    have he : 0 < (I / a / 1).im := by rw [div_one, hIa]; simpa using hr
    have hpt : (-T + c * I : ℂ) + ((T - β * q : ℝ) : ℂ) * 1 + ((1 - β : ℝ) : ℂ) * (I / a) =
        I / a := by
      rw [hIa, hcβ]; push_cast; ring
    have h := pgramInt_div_eq_sum_residues (G := fun σ ↦ cexp (-(I * w * σ)))
      (D := fun σ ↦ Complex.sinh (π * a * σ)) (y₀ := -T + c * I) (e₁ := 1) (e₂ := I / a)
      (S := 2 * T) (T := 1) he (by positivity) zero_le_one (by fun_prop) hD
      {(T - β * q, 1 - β)} ?_ ?_ ?_ ?_
    · simp only [Finset.sum_singleton] at h
      rw [hpt, hderiv, hsI, Complex.cosh_mul_I, Complex.cos_pi] at h
      rw [show sinhF a w = fun y ↦ cexp (-(I * w * y)) / Complex.sinh (π * a * y) from rfl, h,
        show -(I * w * (I / a)) = w / a by linear_combination (-(w / a)) * I_sq]
      field_simp
      ring
    · simp only [Finset.mem_singleton]; rintro z rfl
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp only [Finset.mem_singleton]; rintro z rfl
      rw [hpt, hsI, Complex.sinh_mul_I, Complex.sin_pi, zero_mul]
    · simp only [Finset.mem_singleton]; rintro z rfl
      rw [hpt, hderiv, hsI, Complex.cosh_mul_I, Complex.cos_pi]
      simp [ha0, Real.pi_ne_zero]
    · intro s hs τ hτ h0
      obtain ⟨k, hk⟩ := sinh_pi_mul_eq_zero ha0 h0
      rw [mul_div_assoc, hIa, hcβ] at hk
      have him : β * r + τ * r = k * r := by simpa using congrArg Complex.im hk
      have hre : -T + s + -(τ * q) = -(k * q) := by simpa using congrArg Complex.re hk
      have hk1 : (k : ℝ) = 1 := by
        have h1 : (0 : ℝ) < k := by nlinarith [hτ.1]
        have h2 : (k : ℝ) < 2 := by nlinarith [hτ.2]
        have h3 : (0 : ℤ) < k := by exact_mod_cast h1
        have h4 : k < 2 := by exact_mod_cast h2
        have : k = 1 := by omega
        simp [this]
      rw [hk1] at him hre
      have hτ' : τ = 1 - β := by
        have : (β + τ - 1) * r = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h hr.ne'
      rw [Finset.mem_singleton, Prod.mk.injEq]
      refine ⟨?_, hτ'⟩
      rw [hτ'] at hre
      linarith
  -- decomposing the boundary integral
  have hdec : ∀ T : ℝ, pgramInt (sinhF a w) (-T + c * I) 1 (I / a) (2 * T) 1 =
      (1 + E) * (∫ t in -T..T, sinhF a w (t + c * I)) +
        segInt (sinhF a w) (T + c * I) (T + c * I + I / a) -
          segInt (sinhF a w) (-T + c * I) (-T + c * I + I / a) := by
    intro T
    have hbot : segInt (sinhF a w) (-T + c * I) (-T + c * I + ((2 * T : ℝ) : ℂ) * 1) =
        ∫ t in -T..T, sinhF a w (t + c * I) := by
      rw [segInt_add_mul]
      have := intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ sinhF a w (t + c * I))
        (-T) (a := 0) (b := 2 * T)
      rw [show (0 : ℝ) + -T = -T by ring, show 2 * T + -T = T by ring] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      simp only [mul_one]; push_cast; ring_nf
    have htop : segInt (sinhF a w) (-T + c * I + ((1 : ℝ) : ℂ) * (I / a))
        (-T + c * I + ((2 * T : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * (I / a)) =
        -E * ∫ t in -T..T, sinhF a w (t + c * I) := by
      rw [show (-T + c * I + ((2 * T : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * (I / a)) =
          (-T + c * I + ((1 : ℝ) : ℂ) * (I / a)) + ((2 * T : ℝ) : ℂ) * 1 by ring,
        segInt_add_mul, ← hbot, segInt_add_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ ↦ ?_
      rw [show -T + c * I + ((1 : ℝ) : ℂ) * (I / a) + σ * 1 = (-T + c * I + σ * 1) + I / a by
        push_cast; ring, sinhF_add_I_div _ _ ha0]
      ring
    have hright : segInt (sinhF a w) (-T + c * I + ((2 * T : ℝ) : ℂ) * 1)
        (-T + c * I + ((2 * T : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * (I / a)) =
        segInt (sinhF a w) (T + c * I) (T + c * I + I / a) := by
      congr 1 <;> push_cast <;> ring
    have hleft : segInt (sinhF a w) (-T + c * I) (-T + c * I + ((1 : ℝ) : ℂ) * (I / a)) =
        segInt (sinhF a w) (-T + c * I) (-T + c * I + I / a) := by
      congr 1; push_cast; ring
    rw [pgramInt, hbot, htop, hright, hleft]; ring
  -- letting `T → ∞`
  have hbotlim : Tendsto (fun T : ℝ ↦ ∫ t in -T..T, sinhF a w (t + c * I)) atTop
      (𝓝 (sinhK a w c)) :=
    intervalIntegral_tendsto_integral (integrable_sinhK_integrand ha hc hca hw)
      tendsto_neg_atTop_atBot tendsto_id
  have hR := tendsto_segInt_sinhF_side ha hc hw (x := fun T ↦ T) tendsto_abs_atTop_atTop
  have hL := tendsto_segInt_sinhF_side ha hc hw (x := fun T ↦ -T)
    (by simpa using tendsto_abs_atTop_atTop)
  simp only [ofReal_neg] at hL
  have h1 := ((hbotlim.const_mul (1 + E)).add hR).sub hL
  rw [add_zero, sub_zero] at h1
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop |β * q|] with T hT
    rw [← hdec, hres T hT]))
  rw [mul_comm]; exact h2

/-! ### `sinhG` -/

/-- `d/dw G_a(w) = −i·K_a(w)` (differentiation under the integral sign). -/
theorem hasDerivAt_sinhG {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hw : |w.im| < π * a.re) :
    HasDerivAt (fun z ↦ sinhG a z c) (-I * sinhK a w c) w := by
  set ε := (π * a.re - |w.im|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set ν := |w.im| + ε
  set ρ := |w.re| + ε
  have hν : ν < π * a.re := by simp only [ν, ε]; linarith
  have hball : ∀ z ∈ ball w ε, |z.im| ≤ ν ∧ |z.re| ≤ ρ := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_im_le_norm (z - w)
    have h2 := abs_re_le_norm (z - w)
    rw [sub_im] at h1
    rw [sub_re] at h2
    constructor
    · have := abs_sub_abs_le_abs_sub z.im w.im; simp only [ν]; linarith
    · have := abs_sub_abs_le_abs_sub z.re w.re; simp only [ρ]; linarith
  have hσ : ∀ t : ℝ, ((t : ℂ) + c * I) ≠ 0 := fun t h ↦ by
    have := congrArg Complex.im h; rw [im_line_point] at this; simp at this; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w)
    (F := fun z (t : ℝ) ↦
      cexp (-(I * z * (t + c * I))) / ((t + c * I) * Complex.sinh (π * a * (t + c * I))))
    (F' := fun z (t : ℝ) ↦
      -I * (cexp (-(I * z * (t + c * I))) / Complex.sinh (π * a * (t + c * I))))
    (bound := fun t ↦
      Real.exp (ρ * c) * (Real.exp (ν * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹))
    (ball_mem_nhds w hε)
    (Eventually.of_forall fun z ↦ (continuous_sinhG_integrand hc hca).aestronglyMeasurable)
    (integrable_sinhG_integrand ha hc hca hw)
    ((continuous_const.mul (continuous_sinhK_integrand hc hca)).aestronglyMeasurable)
    (Eventually.of_forall fun t z hz ↦ by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      exact norm_sinhK_integrand_le t hc.le (hball z hz).1 (hball z hz).2)
    ((integrable_exp_mul_inv_norm_sinh ha hc hca hν).const_mul _)
    (Eventually.of_forall fun t z _ ↦ by
      have h1 : HasDerivAt (fun z ↦ -(I * z * (t + c * I))) (-(I * (t + c * I))) z := by
        convert hasDerivAt_mul_const (-(I * ((t : ℂ) + c * I))) using 1
        ext z; ring
      refine ((HasDerivAt.cexp h1).div_const _).congr_deriv ?_
      have h0 := hσ t
      generalize ((t : ℂ) + c * I) = σ at h0 ⊢
      generalize Complex.sinh (π * a * σ) = S
      linear_combination (cexp (-(I * z * σ)) * (-I) / S) * mul_inv_cancel₀ h0)
  rw [integral_const_mul] at key
  exact key.2

/-- **`exp(−G_a(w)/2) = 1 + e^{w/a}`**: `exp(G/2)·(1 + e^{w/a})` has derivative
`exp(G/2)·(−(i/2)K(1 + e^{w/a}) + e^{w/a}/a) = 0` on the strip `|Im w| < π Re a`, and tends to
`1` along `w → −∞`. -/
theorem exp_neg_sinhG_half {a w : ℂ} {c : ℝ} (ha : 0 < a.re) (hc : 0 < c)
    (hca : c < (a⁻¹).re) (hw : |w.im| < π * a.re) :
    cexp (-(sinhG a w c / 2)) = 1 + cexp (w / a) := by
  set p := π * a.re
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-p) p
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUc : Convex ℝ U := by
    intro x hx y hy s t hs ht hst
    simp only [U, mem_preimage, mem_Ioo, add_im, Complex.smul_im, smul_eq_mul] at hx hy ⊢
    have hsp : s * p + t * p = p := by rw [← add_mul, hst, one_mul]
    rcases hs.eq_or_lt with h | h
    · subst h
      obtain rfl : t = 1 := by linarith
      constructor <;> linarith
    · constructor
      · nlinarith [mul_pos h (by linarith : 0 < x.im + p),
          mul_nonneg ht (by linarith : 0 ≤ y.im + p)]
      · nlinarith [mul_pos h (by linarith : 0 < p - x.im),
          mul_nonneg ht (by linarith : 0 ≤ p - y.im)]
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < p := fun z ↦ by simp [U, abs_lt]
  set ψ : ℂ → ℂ := fun z ↦ cexp (sinhG a z c / 2) * (1 + cexp (z / a))
  have hψ : ∀ z ∈ U, HasDerivAt ψ 0 z := by
    intro z hz
    have hz' := (hmem z).1 hz
    have hG := hasDerivAt_sinhG ha hc hca hz'
    have hK := sinhK_mul_one_add_exp ha hc hca hz'
    have h1 := (hG.div_const 2).cexp
    have h2 : HasDerivAt (fun z ↦ 1 + cexp (z / a)) (cexp (z / a) * (1 / a)) z := by
      simpa using (((hasDerivAt_id z).div_const a).cexp).const_add 1
    refine (h1.mul h2).congr_deriv ?_
    linear_combination (cexp (sinhG a z c / 2) * (-I / 2)) * hK +
      (cexp (sinhG a z c / 2) * cexp (z / a) / a) * I_sq
  have hdiff : DifferentiableOn ℂ ψ U := fun z hz ↦
    (hψ z hz).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv ψ) 0 := fun z hz ↦ (hψ z hz).deriv
  have hp : 0 < p := by positivity
  have hconst : ∀ x : ℝ, ψ w = ψ x := fun x ↦
    hU.is_const_of_deriv_eq_zero hUc.isPreconnected hdiff hderiv ((hmem w).2 hw)
      ((hmem x).2 (by simpa using hp))
  -- `G(x) → 0` and `e^{x/a} → 0` as `x → −∞`
  have hA := (integrable_exp_mul_inv_norm_sinh ha hc hca (ν := 0) (by positivity)).const_mul c⁻¹
  set A := ∫ t : ℝ, c⁻¹ * (Real.exp (0 * |t|) * ‖Complex.sinh (π * a * (t + c * I))‖⁻¹)
  have hG0 : Tendsto (fun x : ℝ ↦ sinhG a x c) atBot (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp (x * c) * A) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hc)).mul_const A
    refine squeeze_zero_norm (fun x ↦ ?_) hlim
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hA.const_mul _) (Eventually.of_forall fun t ↦ ?_)
    have hσ : c ≤ ‖(t : ℂ) + c * I‖ := by
      have := abs_im_le_norm ((t : ℂ) + c * I)
      rwa [im_line_point, abs_of_pos hc] at this
    rw [norm_div, norm_mul, norm_cexp_neg_I_mul, re_line_point, im_line_point, ofReal_im, ofReal_re,
      zero_mul, zero_add, zero_mul, Real.exp_zero, one_mul, div_eq_mul_inv, mul_inv]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_anti₀ hc hσ)
      (inv_nonneg.2 (norm_nonneg _))) (Real.exp_pos _).le
  have hE0 : Tendsto (fun x : ℝ ↦ cexp (x / a)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ x : ℝ, ‖cexp (x / a)‖ = Real.exp (x * (a⁻¹).re) := fun x ↦ by
      rw [Complex.norm_exp, div_eq_mul_inv, re_ofReal_mul]
    simp_rw [e]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (hc.trans hca))
  have hlim : Tendsto (fun x : ℝ ↦ ψ x) atBot (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ ↦ sinhG a x c / 2) atBot (𝓝 0) := by
      simpa using hG0.div_const 2
    have := ((continuous_exp.tendsto 0).comp h2).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).add hE0)
    simpa [ψ, Function.comp_def] using this
  have h1 : ψ w = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hlim
  have : cexp (-(sinhG a w c / 2)) = cexp (-(sinhG a w c / 2)) * ψ w := by rw [h1, mul_one]
  rw [this]
  simp only [ψ]
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

end QSeries.Analytic
