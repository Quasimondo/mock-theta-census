module

public import QSeries.Analytic.CoshMomentODE
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# `K₀`, `K₁` along hyperbolas: `∫₀^∞ K₀(α√(w² + a²)) dw = (π/(2α))e^{−αa}`

With `K_j = coshMoment j`:

* `integral_inv_sqrt_mul_exp_neg_add_inv`: `∫₀^∞ v^{−1/2}e^{−v−b²/v} dv = √π·e^{−2b}` (`b > 0`), by
  the substitution `y = √v − b/√v` and the inversion `v ↦ b²/v`;
* `coshMoment_zero_eq_integral`, `coshMoment_one_eq_integral`:
  `K₀(x) = ½∫₀^∞ e^{−v−x²/(4v)}v^{−1} dv` and `K₁(x) = (x/4)∫₀^∞ e^{−v−x²/(4v)}v^{−2} dv`;
* `integral_coshMoment_zero_hyp`, `integral_coshMoment_one_hyp`:
  `∫₀^∞ K₀(α√(w² + a²)) dw = ∫₀^∞ a·K₁(α√(w² + a²))/√(w² + a²) dw = (π/(2α))e^{−αa}`
  (Tonelli and the Gaussian integral);
* `integral_besselK_mode`: for every real `s`,
  `∫_a^∞ (y² − a²)^{−1/2}(−½s·yK₀(αy) − ½α·yK₁(αy) + aK₀(αy)/(2(y + a))) dy
    = −(π/4)(1 + s/α)e^{−αa}`,
  the one-mode Green's-form integral of a Maass form `√y·K₀(αy)e^{±iαx}` along a vertical ray
  (Lewis–Zagier); `integral_norm_besselK_mode_le` bounds the integral of its absolute value.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open MeasureTheory Set Filter Topology Real

/-! ### Substitutions -/

lemma bkh_image_div {c : ℝ} (hc : 0 < c) : (fun v : ℝ ↦ c / v) '' Ioi 0 = Ioi 0 := by
  ext v
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨w, hw, rfl⟩; positivity
  · intro hv; exact ⟨c / v, by positivity, by field_simp⟩

lemma bkh_hasDerivAt_div {c v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ c / v) (-c / v ^ 2) v := by
  have := (hasDerivAt_const v c).div (hasDerivAt_id v) hv
  refine this.congr_deriv ?_
  simp

lemma bkh_injOn_div {c : ℝ} (hc : 0 < c) : InjOn (fun v : ℝ ↦ c / v) (Ioi 0) := by
  intro v hv w hw h
  simp only at h
  have hv' : v ≠ 0 := (mem_Ioi.1 hv).ne'
  have hw' : w ≠ 0 := (mem_Ioi.1 hw).ne'
  field_simp at h
  nlinarith [h]

/-- The inversion `v ↦ c/v` of `(0, ∞)`. -/
theorem integral_Ioi_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 < c) (g : ℝ → E) :
    ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), (c / v ^ 2) • g (c / v) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v hv ↦ (bkh_hasDerivAt_div (c := c) (mem_Ioi.1 hv).ne').hasDerivWithinAt)
    (bkh_injOn_div hc) g
  rw [bkh_image_div hc] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  rw [abs_div, abs_neg, abs_of_pos hc, abs_of_pos (by have := mem_Ioi.1 hv; positivity)]

theorem integrableOn_Ioi_comp_div_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (g : ℝ → E) :
    IntegrableOn g (Ioi 0) ↔ IntegrableOn (fun v ↦ (c / v ^ 2) • g (c / v)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun v hv ↦ (bkh_hasDerivAt_div (c := c) (mem_Ioi.1 hv).ne').hasDerivWithinAt)
    (bkh_injOn_div hc) g
  rw [bkh_image_div hc] at h
  rw [h]
  refine integrableOn_congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  rw [abs_div, abs_neg, abs_of_pos hc, abs_of_pos (by have := mem_Ioi.1 hv; positivity)]

/-! ### `∫₀^∞ v^{−1/2}e^{−v−b²/v} dv` -/

/-- `e^{−v−b²/v}`. -/
def bkhE (b v : ℝ) : ℝ := Real.exp (-v - b ^ 2 / v)

/-- `√v − b/√v`. -/
def bkhPhi (b v : ℝ) : ℝ := √v - b / √v

/-- `φ′(v) = 1/(2√v) + b/(2v√v)`. -/
def bkhPhiD (b v : ℝ) : ℝ := (2 * √v)⁻¹ + b / (2 * v * √v)

lemma bkh_hasDerivAt_phi (b : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (bkhPhi b) (bkhPhiD b v) v := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 := Real.hasDerivAt_sqrt hv.ne'
  have h2 := (hasDerivAt_const v b).div h1 hs.ne'
  refine (h1.sub h2).congr_deriv ?_
  rw [bkhPhiD, Real.sq_sqrt hv.le]
  field_simp
  ring

lemma bkh_phi_sq (b : ℝ) {v : ℝ} (hv : 0 < v) : bkhPhi b v ^ 2 = v - 2 * b + b ^ 2 / v := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  rw [bkhPhi, sub_sq, div_pow, Real.sq_sqrt hv.le]
  field_simp

lemma bkh_phi_strictMono {b : ℝ} (hb : 0 < b) : StrictMonoOn (bkhPhi b) (Ioi 0) := by
  intro v hv w hw hvw
  have hv0 := mem_Ioi.1 hv
  have hsv : 0 < √v := Real.sqrt_pos.2 hv0
  have hsw : √v < √w := Real.sqrt_lt_sqrt hv0.le hvw
  have : b / √w < b / √v := div_lt_div_of_pos_left hb hsv hsw
  simp only [bkhPhi]
  linarith

lemma bkh_image_phi {b : ℝ} (hb : 0 < b) : bkhPhi b '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  set s := (y + √(y ^ 2 + 4 * b)) / 2 with hs
  have hr : y ^ 2 < y ^ 2 + 4 * b := by linarith
  have hsq : √(y ^ 2 + 4 * b) ^ 2 = y ^ 2 + 4 * b := Real.sq_sqrt (by positivity)
  have hgt : |y| < √(y ^ 2 + 4 * b) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hr
  have hs0 : 0 < s := by rw [hs]; have := neg_abs_le y; linarith
  refine ⟨s ^ 2, mem_Ioi.2 (by positivity), ?_⟩
  rw [bkhPhi, Real.sqrt_sq hs0.le]
  have : s ^ 2 - y * s - b = 0 := by rw [hs]; nlinarith [hsq]
  field_simp
  linarith

lemma bkh_E_pos (b v : ℝ) : 0 < bkhE b v := Real.exp_pos _

lemma bkh_exp_phi (b : ℝ) {v : ℝ} (hv : 0 < v) :
    Real.exp (-bkhPhi b v ^ 2) = Real.exp (2 * b) * bkhE b v := by
  rw [bkh_phi_sq b hv, bkhE, ← Real.exp_add]; congr 1; ring

lemma bkh_continuousOn_E (b : ℝ) : ContinuousOn (bkhE b) (Ioi 0) := by
  refine (Real.continuous_exp.comp_continuousOn ?_)
  exact (continuousOn_id.neg).sub (continuousOn_const.div continuousOn_id
    fun v hv ↦ (mem_Ioi.1 hv).ne')

/-- `∫₀^∞ φ′(v)e^{2b}e^{−v−b²/v} dv = √π` and integrability. -/
lemma bkh_gauss {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v ↦ bkhPhiD b v * (Real.exp (2 * b) * bkhE b v)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), bkhPhiD b v * (Real.exp (2 * b) * bkhE b v) = √π := by
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (bkhPhi b) (bkhPhiD b v) (Ioi 0) v :=
    fun v hv ↦ (bkh_hasDerivAt_phi b (mem_Ioi.1 hv)).hasDerivWithinAt
  have hpos : ∀ v ∈ Ioi (0 : ℝ), 0 < bkhPhiD b v := fun v hv ↦ by
    have := mem_Ioi.1 hv; have := Real.sqrt_pos.2 this; rw [bkhPhiD]; positivity
  have hcongr : EqOn (fun v ↦ |bkhPhiD b v| • (fun y ↦ Real.exp (-1 * y ^ 2)) (bkhPhi b v))
      (fun v ↦ bkhPhiD b v * (Real.exp (2 * b) * bkhE b v)) (Ioi 0) := fun v hv ↦ by
    show |bkhPhiD b v| * Real.exp (-1 * bkhPhi b v ^ 2) = _
    rw [abs_of_pos (hpos v hv), neg_one_mul, bkh_exp_phi b (mem_Ioi.1 hv)]
  constructor
  · have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd
      (bkh_phi_strictMono hb).injOn (fun y ↦ Real.exp (-1 * y ^ 2))).1
    rw [bkh_image_phi hb] at h
    exact (h (integrable_exp_neg_mul_sq one_pos).integrableOn).congr_fun hcongr measurableSet_Ioi
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd
      (bkh_phi_strictMono hb).injOn (fun y ↦ Real.exp (-1 * y ^ 2))
    rw [bkh_image_phi hb, Measure.restrict_univ, integral_gaussian, div_one,
      setIntegral_congr_fun measurableSet_Ioi hcongr] at h
    exact h.symm

/-- **`∫₀^∞ v^{−1/2}e^{−v−b²/v} dv = √π·e^{−2b}`**, with integrability of `v^{−1/2}e^{−v−b²/v}` and
`v^{−3/2}e^{−v−b²/v}` (`b > 0`). -/
theorem integral_inv_sqrt_mul_exp_neg_add_inv {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v ↦ (√v)⁻¹ * bkhE b v) (Ioi 0) ∧
      IntegrableOn (fun v ↦ (v * √v)⁻¹ * bkhE b v) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), (√v)⁻¹ * bkhE b v = √π * Real.exp (-(2 * b)) ∧
      ∫ v in Ioi (0 : ℝ), (v * √v)⁻¹ * bkhE b v = √π * Real.exp (-(2 * b)) / b := by
  obtain ⟨hi, hI⟩ := bkh_gauss hb
  have he : 0 < Real.exp (2 * b) := Real.exp_pos _
  have hmeas : ∀ g : ℝ → ℝ, ContinuousOn g (Ioi 0) →
      AEStronglyMeasurable (fun v ↦ g v * bkhE b v) (volume.restrict (Ioi 0)) := fun g hg ↦
    (hg.mul (bkh_continuousOn_E b)).aestronglyMeasurable measurableSet_Ioi
  have hc1 : ContinuousOn (fun v : ℝ ↦ (√v)⁻¹) (Ioi 0) :=
    (Real.continuous_sqrt.continuousOn).inv₀ fun v hv ↦ (Real.sqrt_pos.2 (mem_Ioi.1 hv)).ne'
  have hc3 : ContinuousOn (fun v : ℝ ↦ (v * √v)⁻¹) (Ioi 0) :=
    (continuousOn_id.mul Real.continuous_sqrt.continuousOn).inv₀ fun v hv ↦ by
      exact mul_ne_zero (mem_Ioi.1 hv).ne' (Real.sqrt_pos.2 (mem_Ioi.1 hv)).ne'
  have hbound : ∀ (K : ℝ) (g : ℝ → ℝ), (∀ v, 0 < v → 0 ≤ g v ∧ g v ≤ K * bkhPhiD b v) →
      ContinuousOn g (Ioi 0) → IntegrableOn (fun v ↦ g v * bkhE b v) (Ioi 0) := by
    intro K g hg hgc
    refine (hi.const_mul (K * (Real.exp (2 * b))⁻¹)).mono' (hmeas g hgc) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
    obtain ⟨h0, h1⟩ := hg v (mem_Ioi.1 hv)
    rw [Real.norm_of_nonneg (mul_nonneg h0 (bkh_E_pos b v).le)]
    have := bkh_E_pos b v
    calc g v * bkhE b v ≤ K * bkhPhiD b v * bkhE b v := by gcongr
      _ = _ := by field_simp
  have hsv : ∀ v : ℝ, 0 < v → 0 < √v := fun v hv ↦ Real.sqrt_pos.2 hv
  have hI1 : IntegrableOn (fun v ↦ (√v)⁻¹ * bkhE b v) (Ioi 0) := by
    refine hbound 2 _ (fun v hv ↦ ⟨by have := hsv v hv; positivity, ?_⟩) hc1
    have := hsv v hv
    have : 0 ≤ b / (2 * v * √v) := by positivity
    rw [bkhPhiD, show (√v)⁻¹ = 2 * (2 * √v)⁻¹ by field_simp]
    linarith
  have hI3 : IntegrableOn (fun v ↦ (v * √v)⁻¹ * bkhE b v) (Ioi 0) := by
    refine hbound (2 / b) _ (fun v hv ↦ ⟨by have := hsv v hv; positivity, ?_⟩) hc3
    have := hsv v hv
    have : 0 ≤ (2 / b) * (2 * √v)⁻¹ := by positivity
    rw [bkhPhiD, mul_add, show (v * √v)⁻¹ = (2 / b) * (b / (2 * v * √v)) by field_simp]
    linarith
  -- inversion: `∫ v^{−1/2}E = b∫ v^{−3/2}E`
  have hinv : ∫ v in Ioi (0 : ℝ), (√v)⁻¹ * bkhE b v =
      b * ∫ v in Ioi (0 : ℝ), (v * √v)⁻¹ * bkhE b v := by
    rw [integral_Ioi_comp_div (pow_pos hb 2), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 := mem_Ioi.1 hv
    have hs := hsv v hv0
    simp only [smul_eq_mul, bkhE]
    rw [Real.sqrt_div' _ hv0.le, Real.sqrt_sq hb.le]
    have e : -(b ^ 2 / v) - b ^ 2 / (b ^ 2 / v) = -v - b ^ 2 / v := by field_simp; ring
    rw [e]
    have hsq : √v ^ 2 = v := Real.sq_sqrt hv0.le
    field_simp
    rw [hsq]
  have hsplit : ∫ v in Ioi (0 : ℝ), bkhPhiD b v * (Real.exp (2 * b) * bkhE b v) =
      Real.exp (2 * b) * (1 / 2 * ∫ v in Ioi (0 : ℝ), (√v)⁻¹ * bkhE b v) +
      Real.exp (2 * b) * (b / 2 * ∫ v in Ioi (0 : ℝ), (v * √v)⁻¹ * bkhE b v) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hI1.const_mul _).const_mul _) ((hI3.const_mul _).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 := mem_Ioi.1 hv
    have hs := hsv v hv0
    simp only [bkhPhiD]
    field_simp
  rw [hI] at hsplit
  generalize ∫ v in Ioi (0 : ℝ), (√v)⁻¹ * bkhE b v = J1 at *
  generalize ∫ v in Ioi (0 : ℝ), (v * √v)⁻¹ * bkhE b v = J3 at *
  have hJ : J1 = √π * Real.exp (-(2 * b)) := by
    rw [Real.exp_neg]
    field_simp
    rw [hsplit, hinv]; ring
  refine ⟨hI1, hI3, hJ, ?_⟩
  rw [hJ] at hinv
  field_simp
  linarith

/-! ### `K₀`, `K₁` as integrals of `e^{−v−x²/(4v)}` -/

lemma bkh_image_exp {c : ℝ} (hc : 0 < c) : (fun s : ℝ ↦ c * Real.exp s) '' univ = Ioi 0 := by
  ext v
  simp only [image_univ, mem_range, mem_Ioi]
  constructor
  · rintro ⟨s, rfl⟩; positivity
  · intro hv
    exact ⟨Real.log (v / c), by rw [Real.exp_log (by positivity)]; field_simp⟩

/-- The substitution `v = c·eˢ`. -/
theorem integral_Ioi_eq_integral_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (G : ℝ → E) :
    ∫ v in Ioi (0 : ℝ), G v = ∫ s, (c * Real.exp s) • G (c * Real.exp s) := by
  have hinj : InjOn (fun s : ℝ ↦ c * Real.exp s) univ := fun s _ t _ h ↦ by
    simp only at h
    exact Real.exp_injective (mul_left_cancel₀ hc.ne' h)
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ ↦ ((Real.hasDerivAt_exp s).const_mul c).hasDerivWithinAt) hinj G
  rw [bkh_image_exp hc, Measure.restrict_univ] at h
  rw [h]
  congr 1
  ext s
  rw [abs_of_pos (by positivity)]

lemma bkh_E_exp {x : ℝ} (hx : 0 < x) (s : ℝ) :
    bkhE (x / 2) (x / 2 * Real.exp s) = Real.exp (-x * Real.cosh s) := by
  rw [bkhE, Real.cosh_eq]
  congr 1
  have := Real.exp_pos s
  rw [Real.exp_neg]
  field_simp
  ring

lemma bkh_integral_cosh_pow (j : ℕ) (x : ℝ) :
    ∫ s, Real.cosh s ^ j * Real.exp (-x * Real.cosh s) = 2 * coshMoment j x := by
  rw [coshMoment, ← integral_comp_abs (f := fun s ↦ Real.cosh s ^ j * Real.exp (-x * Real.cosh s))]
  simp only [Real.cosh_abs]

/-- **`K₀(x) = ½∫₀^∞ e^{−v−x²/(4v)}v^{−1} dv`** (`x > 0`). -/
theorem coshMoment_zero_eq_integral {x : ℝ} (hx : 0 < x) :
    coshMoment 0 x = 1 / 2 * ∫ v in Ioi (0 : ℝ), bkhE (x / 2) v / v := by
  rw [integral_Ioi_eq_integral_exp (half_pos hx)]
  have e : ∀ s : ℝ, (x / 2 * Real.exp s) • (bkhE (x / 2) (x / 2 * Real.exp s) /
      (x / 2 * Real.exp s)) = Real.cosh s ^ 0 * Real.exp (-x * Real.cosh s) := fun s ↦ by
    have := Real.exp_pos s
    rw [smul_eq_mul, bkh_E_exp hx, pow_zero, one_mul]
    field_simp
  simp_rw [e, bkh_integral_cosh_pow]
  ring

lemma bkh_integrableOn_E (b : ℝ) : IntegrableOn (bkhE b) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' ((bkh_continuousOn_E b).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
  have hv0 := mem_Ioi.1 hv
  rw [Real.norm_of_nonneg (bkh_E_pos b v).le, bkhE, neg_one_mul]
  gcongr
  have : 0 ≤ b ^ 2 / v := by positivity
  linarith

lemma bkh_integrableOn_E_div_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun v ↦ bkhE b v / v ^ 2) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_div_iff (pow_pos hb 2) (bkhE b)).1 (bkh_integrableOn_E b)
  refine IntegrableOn.congr_fun (h.const_mul (b ^ 2)⁻¹) (fun v hv ↦ ?_) measurableSet_Ioi
  have hv0 := mem_Ioi.1 hv
  simp only [smul_eq_mul, bkhE]
  have e : -(b ^ 2 / v) - b ^ 2 / (b ^ 2 / v) = -v - b ^ 2 / v := by field_simp; ring
  rw [e]
  field_simp

/-- **`K₁(x) = (x/4)∫₀^∞ e^{−v−x²/(4v)}v^{−2} dv`** (`x > 0`). -/
theorem coshMoment_one_eq_integral {x : ℝ} (hx : 0 < x) :
    coshMoment 1 x = x / 4 * ∫ v in Ioi (0 : ℝ), bkhE (x / 2) v / v ^ 2 := by
  have hx2 : 0 < x / 2 := half_pos hx
  have h1 := bkh_integrableOn_E (x / 2)
  have h2 := bkh_integrableOn_E_div_sq hx2
  -- `∫ (1/x + x/(4v²))E = 2K₁`
  have hG : ∫ v in Ioi (0 : ℝ), (1 / x * bkhE (x / 2) v + x / 4 * (bkhE (x / 2) v / v ^ 2)) =
      2 * coshMoment 1 x := by
    rw [integral_Ioi_eq_integral_exp hx2, ← bkh_integral_cosh_pow]
    congr 1
    ext s
    have := Real.exp_pos s
    rw [smul_eq_mul, bkh_E_exp hx, pow_one, Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    at hG
  -- inversion: `∫E = (x²/4)∫E/v²`
  have hinv : ∫ v in Ioi (0 : ℝ), bkhE (x / 2) v =
      (x / 2) ^ 2 * ∫ v in Ioi (0 : ℝ), bkhE (x / 2) v / v ^ 2 := by
    rw [integral_Ioi_comp_div (pow_pos hx2 2), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 := mem_Ioi.1 hv
    simp only [smul_eq_mul, bkhE]
    have e : -((x / 2) ^ 2 / v) - (x / 2) ^ 2 / ((x / 2) ^ 2 / v) = -v - (x / 2) ^ 2 / v := by
      field_simp; ring
    rw [e]
    field_simp
  rw [hinv] at hG
  generalize ∫ v in Ioi (0 : ℝ), bkhE (x / 2) v / v ^ 2 = I at *
  have : 1 / x * ((x / 2) ^ 2 * I) = x / 4 * I := by field_simp; ring
  linarith

/-! ### `∫₀^∞ K_j(α√(w² + a²)) dw` -/

lemma measurable_bkhE (b : ℝ) : Measurable (bkhE b) := by
  unfold bkhE; fun_prop

lemma bkh_inner_gauss (h : ℝ → ℝ) (b : ℝ) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    ∫ w in Ioi (0 : ℝ), h v * bkhE b v * Real.exp (-(c / v) * w ^ 2) =
      h v * bkhE b v * (√(π / (c / v)) / 2) := by
  rw [integral_const_mul, integral_gaussian_Ioi]

/-- Tonelli for `h(v)e^{−v−b²/v}e^{−(c/v)w²}` on `(0, ∞)²`. -/
lemma bkh_tonelli {h : ℝ → ℝ} (hm : Measurable h) (hh : ∀ v, 0 < v → 0 ≤ h v) (b : ℝ) {c : ℝ}
    (hc : 0 < c) (hint : IntegrableOn (fun v ↦ h v * bkhE b v * (√(π / (c / v)) / 2)) (Ioi 0)) :
    IntegrableOn (fun w ↦ ∫ v in Ioi (0 : ℝ), h v * bkhE b v * Real.exp (-(c / v) * w ^ 2))
        (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), h v * bkhE b v * Real.exp (-(c / v) * w ^ 2) =
        ∫ v in Ioi (0 : ℝ), h v * bkhE b v * (√(π / (c / v)) / 2) := by
  set F : ℝ → ℝ → ℝ := fun w v ↦ h v * bkhE b v * Real.exp (-(c / v) * w ^ 2) with hFdef
  have hEm := measurable_bkhE b
  have hmeas : Measurable (Function.uncurry F) := by
    simp only [hFdef, Function.uncurry_def]
    fun_prop
  have hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      exact ((integrable_exp_neg_mul_sq (div_pos hc hv)).const_mul (h v * bkhE b v)).integrableOn
    · refine IntegrableOn.congr_fun hint (fun v hv ↦ ?_) measurableSet_Ioi
      have hv0 := mem_Ioi.1 hv
      simp only [Function.uncurry_apply_pair, hFdef]
      rw [← bkh_inner_gauss h b hc hv0]
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hh v hv0) (bkh_E_pos b v).le)
        (Real.exp_pos _).le)]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ bkh_inner_gauss h b hc (mem_Ioi.1 hv)

lemma bkh_sqrt_gauss {α v : ℝ} (hα : 0 < α) (hv : 0 < v) :
    √(π / (α ^ 2 / 4 / v)) / 2 = √π * √v / α := by
  have hp : π / (α ^ 2 / 4 / v) = (2 * √π * √v / α) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hv.le]
    field_simp
    ring
  rw [hp, Real.sqrt_sq (by positivity)]
  ring

lemma bkh_E_hyp {α a : ℝ} (w v : ℝ) :
    bkhE (α * √(w ^ 2 + a ^ 2) / 2) v =
      bkhE (α * a / 2) v * Real.exp (-(α ^ 2 / 4 / v) * w ^ 2) := by
  rw [bkhE, bkhE, ← Real.exp_add]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- **`∫₀^∞ K₀(α√(w² + a²)) dw = (π/(2α))e^{−αa}`** (`α, a > 0`), with integrability. -/
theorem integral_coshMoment_zero_hyp {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (fun w ↦ coshMoment 0 (α * √(w ^ 2 + a ^ 2))) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), coshMoment 0 (α * √(w ^ 2 + a ^ 2)) =
        π / (2 * α) * Real.exp (-(α * a)) := by
  have hb : 0 < α * a / 2 := by positivity
  have hc : 0 < α ^ 2 / 4 := by positivity
  have hpt : ∀ w : ℝ, coshMoment 0 (α * √(w ^ 2 + a ^ 2)) = 1 / 2 * ∫ v in Ioi (0 : ℝ),
      1 / v * bkhE (α * a / 2) v * Real.exp (-(α ^ 2 / 4 / v) * w ^ 2) := fun w ↦ by
    have hy : 0 < α * √(w ^ 2 + a ^ 2) := mul_pos hα (Real.sqrt_pos.2 (by positivity))
    rw [coshMoment_zero_eq_integral hy]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [bkh_E_hyp]; ring
  obtain ⟨hJi, -, hJ, -⟩ := integral_inv_sqrt_mul_exp_neg_add_inv hb
  have hint : IntegrableOn (fun v ↦ 1 / v * bkhE (α * a / 2) v * (√(π / (α ^ 2 / 4 / v)) / 2))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (hJi.const_mul (√π / α)) (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 := mem_Ioi.1 hv
    have hs : √v ^ 2 = v := Real.sq_sqrt hv0.le
    have := Real.sqrt_pos.2 hv0
    rw [bkh_sqrt_gauss hα hv0]
    field_simp
    rw [hs]; ring
  obtain ⟨hT1, hT2⟩ := bkh_tonelli (h := fun v ↦ 1 / v) (by fun_prop)
    (fun v hv ↦ by positivity) (α * a / 2) hc hint
  refine ⟨IntegrableOn.congr_fun (hT1.const_mul (1 / 2)) (fun w _ ↦ (hpt w).symm)
    measurableSet_Ioi, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, hT2]
  have e : ∫ v in Ioi (0 : ℝ), 1 / v * bkhE (α * a / 2) v * (√(π / (α ^ 2 / 4 / v)) / 2) =
      √π / α * ∫ v in Ioi (0 : ℝ), (√v)⁻¹ * bkhE (α * a / 2) v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 := mem_Ioi.1 hv
    have hs : √v ^ 2 = v := Real.sq_sqrt hv0.le
    have := Real.sqrt_pos.2 hv0
    rw [bkh_sqrt_gauss hα hv0]
    field_simp
    rw [hs]; ring
  rw [e, hJ, show 2 * (α * a / 2) = α * a by ring]
  have hpi : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  field_simp
  rw [hpi]

/-- **`∫₀^∞ a·K₁(α√(w² + a²))/√(w² + a²) dw = (π/(2α))e^{−αa}`** (`α, a > 0`), with
integrability. -/
theorem integral_coshMoment_one_hyp {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (fun w ↦ a * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) / √(w ^ 2 + a ^ 2)) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), a * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) / √(w ^ 2 + a ^ 2) =
        π / (2 * α) * Real.exp (-(α * a)) := by
  have hb : 0 < α * a / 2 := by positivity
  have hc : 0 < α ^ 2 / 4 := by positivity
  have hpt : ∀ w : ℝ, a * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) / √(w ^ 2 + a ^ 2) =
      a * α / 4 * ∫ v in Ioi (0 : ℝ),
      1 / v ^ 2 * bkhE (α * a / 2) v * Real.exp (-(α ^ 2 / 4 / v) * w ^ 2) := fun w ↦ by
    have hs : 0 < √(w ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hy : 0 < α * √(w ^ 2 + a ^ 2) := mul_pos hα hs
    rw [coshMoment_one_eq_integral hy]
    have e : ∫ v in Ioi (0 : ℝ), bkhE (α * √(w ^ 2 + a ^ 2) / 2) v / v ^ 2 =
        ∫ v in Ioi (0 : ℝ), 1 / v ^ 2 * bkhE (α * a / 2) v *
          Real.exp (-(α ^ 2 / 4 / v) * w ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by rw [bkh_E_hyp]; ring
    rw [e]
    field_simp
  obtain ⟨-, hJi, -, hJ⟩ := integral_inv_sqrt_mul_exp_neg_add_inv hb
  have hpt2 : ∀ v ∈ Ioi (0 : ℝ), 1 / v ^ 2 * bkhE (α * a / 2) v *
      (√(π / (α ^ 2 / 4 / v)) / 2) = √π / α * ((v * √v)⁻¹ * bkhE (α * a / 2) v) := by
    intro v hv
    have hv0 := mem_Ioi.1 hv
    have hs : √v ^ 2 = v := Real.sq_sqrt hv0.le
    have := Real.sqrt_pos.2 hv0
    rw [bkh_sqrt_gauss hα hv0]
    field_simp
    rw [hs]; ring
  have hint : IntegrableOn (fun v ↦ 1 / v ^ 2 * bkhE (α * a / 2) v *
      (√(π / (α ^ 2 / 4 / v)) / 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (hJi.const_mul (√π / α)) (fun v hv ↦ (hpt2 v hv).symm)
      measurableSet_Ioi
  obtain ⟨hT1, hT2⟩ := bkh_tonelli (h := fun v ↦ 1 / v ^ 2) (by fun_prop)
    (fun v hv ↦ by positivity) (α * a / 2) hc hint
  refine ⟨IntegrableOn.congr_fun (hT1.const_mul (a * α / 4)) (fun w _ ↦ (hpt w).symm)
    measurableSet_Ioi, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, hT2, setIntegral_congr_fun measurableSet_Ioi hpt2, integral_const_mul,
    hJ, show 2 * (α * a / 2) = α * a by ring]
  have hpi : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  field_simp
  rw [hpi]
  ring

/-! ### The one-mode integral -/

lemma bkh_sqrt_pos (w : ℝ) {a : ℝ} (ha : 0 < a) : 0 < √(w ^ 2 + a ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma bkh_le_sqrt (w : ℝ) {a : ℝ} (ha : 0 < a) : a ≤ √(w ^ 2 + a ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w])

lemma bkh_le_sqrt_w (w a : ℝ) : w ≤ √(w ^ 2 + a ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])

lemma bkh_hasDerivAt_sqrt (w : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun w ↦ √(w ^ 2 + a ^ 2)) (w / √(w ^ 2 + a ^ 2)) w := by
  have h := ((hasDerivAt_pow 2 w).add_const (a ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := bkh_sqrt_pos w ha
  field_simp
  ring

lemma bkh_hasDerivAt_K (j : ℕ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (w : ℝ) :
    HasDerivAt (fun w ↦ coshMoment j (α * √(w ^ 2 + a ^ 2)))
      (-coshMoment (j + 1) (α * √(w ^ 2 + a ^ 2)) * (α * (w / √(w ^ 2 + a ^ 2)))) w := by
  have h1 : HasDerivAt (coshMoment j) (-coshMoment (j + 1) (α * √(w ^ 2 + a ^ 2)))
      (α * √(w ^ 2 + a ^ 2)) := hasDerivAt_coshMoment j (mul_pos hα (bkh_sqrt_pos w ha))
  exact h1.comp w ((bkh_hasDerivAt_sqrt w ha).const_mul α)

lemma bkh_continuous_K (j : ℕ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    Continuous fun w ↦ coshMoment j (α * √(w ^ 2 + a ^ 2)) :=
  continuous_iff_continuousAt.2 fun w ↦ (bkh_hasDerivAt_K j hα ha w).continuousAt

/-- `K_j(α√(w² + a²)) ≤ e^{αa}K_j(αa)·e^{−αw}`. -/
lemma bkh_K_le_exp (j : ℕ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (w : ℝ) :
    coshMoment j (α * √(w ^ 2 + a ^ 2)) ≤
      Real.exp (α * a) * coshMoment j (α * a) * Real.exp (-(α * w)) := by
  have h := coshMoment_le_exp j (mul_pos hα ha)
    (mul_le_mul_of_nonneg_left (bkh_le_sqrt w ha) hα.le)
  refine h.trans ?_
  rw [mul_comm (Real.exp (α * a)), mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (coshMoment_nonneg _ _)
  nlinarith [bkh_le_sqrt_w w a]

/-- `K_j(α√(w² + a²)) ≤ e^{−(α−α₀)a}K_j(α₀√(w² + a²))` for `0 < α₀ ≤ α`. -/
lemma bkh_K_le_K (j : ℕ) {α₀ α a : ℝ} (hα₀ : 0 < α₀) (h : α₀ ≤ α) (ha : 0 < a) (w : ℝ) :
    coshMoment j (α * √(w ^ 2 + a ^ 2)) ≤
      Real.exp (-((α - α₀) * a)) * coshMoment j (α₀ * √(w ^ 2 + a ^ 2)) := by
  have hy := bkh_sqrt_pos w ha
  have h1 := coshMoment_le_exp j (mul_pos hα₀ hy) (mul_le_mul_of_nonneg_right h hy.le)
  refine h1.trans ?_
  gcongr
  · exact coshMoment_nonneg _ _
  · nlinarith [bkh_le_sqrt w ha]

lemma bkh_integrableOn_K (j : ℕ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (fun w ↦ coshMoment j (α * √(w ^ 2 + a ^ 2))) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hα).const_mul
    (Real.exp (α * a) * coshMoment j (α * a))).mono'
    (bkh_continuous_K j hα ha).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (coshMoment_nonneg _ _), neg_mul]
  exact bkh_K_le_exp j hα ha w

/-- The one-mode integrand in the variable `w = √(y² − a²)`:
`−½s·K₀(αy) − ½α·K₁(αy) + aK₀(αy)/(2y(y + a))`, `y = √(w² + a²)`. -/
def besselKModeW (s α a w : ℝ) : ℝ :=
  -(s / 2) * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) - α / 2 * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) +
    a * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) / (2 * √(w ^ 2 + a ^ 2) * (√(w ^ 2 + a ^ 2) + a))

lemma bkh_abs_modeW_le (s : ℝ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (w : ℝ) :
    |besselKModeW s α a w| ≤ (|s| + α + 1 / a) *
      (coshMoment 0 (α * √(w ^ 2 + a ^ 2)) + coshMoment 1 (α * √(w ^ 2 + a ^ 2))) := by
  have hy := bkh_le_sqrt w ha
  set y := √(w ^ 2 + a ^ 2)
  have h0 := coshMoment_nonneg 0 (α * y)
  have h1 := coshMoment_nonneg 1 (α * y)
  set K0 := coshMoment 0 (α * y)
  set K1 := coshMoment 1 (α * y)
  have hq : 0 ≤ a / (2 * y * (y + a)) := by positivity
  have hq1 : a / (2 * y * (y + a)) ≤ 1 / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith
  rw [besselKModeW, show a * K0 / (2 * y * (y + a)) = a / (2 * y * (y + a)) * K0 by ring]
  have e1 := mul_le_mul_of_nonneg_right (le_abs_self s) h0
  have e2 := mul_le_mul_of_nonneg_right (neg_abs_le s) h0
  have e3 : a / (2 * y * (y + a)) * K0 ≤ 1 / a * K0 := mul_le_mul_of_nonneg_right hq1 h0
  have e4 := mul_nonneg hq h0
  have e5 := mul_nonneg (abs_nonneg s) h1
  have e6 := mul_nonneg hα.le h0
  have e7 := mul_nonneg hα.le h1
  have e8 : 0 ≤ 1 / a * K1 := by positivity
  have e9 := mul_nonneg (abs_nonneg s) h0
  have e10 : 0 ≤ 1 / a * K0 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma bkh_integrableOn_modeW (s : ℝ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (besselKModeW s α a) (Ioi 0) := by
  have hc : Continuous (besselKModeW s α a) := by
    have h0 := bkh_continuous_K 0 hα ha
    have h1 := bkh_continuous_K 1 hα ha
    have hs : Continuous fun w : ℝ ↦ √(w ^ 2 + a ^ 2) := by fun_prop
    refine ((continuous_const.mul h0).sub (continuous_const.mul h1)).add
      ((continuous_const.mul h0).div (by fun_prop) fun w ↦ ?_)
    have := bkh_sqrt_pos w ha
    positivity
  refine (((bkh_integrableOn_K 0 hα ha).add (bkh_integrableOn_K 1 hα ha)).const_mul
    (|s| + α + 1 / a)).mono' hc.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  exact bkh_abs_modeW_le s hα ha w

/-- **The one-mode integral in `w`**: `∫₀^∞ (−½s·K₀(αy) − ½α·K₁(αy) + aK₀(αy)/(2y(y + a))) dw =
−(π/4)(1 + s/α)e^{−αa}`, `y = √(w² + a²)`. -/
theorem integral_besselKModeW (s : ℝ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    ∫ w in Ioi (0 : ℝ), besselKModeW s α a w = -(π / 4) * (1 + s / α) * Real.exp (-(α * a)) := by
  obtain ⟨hI0i, hI0⟩ := integral_coshMoment_zero_hyp hα ha
  obtain ⟨hI1i, hI1⟩ := integral_coshMoment_one_hyp hα ha
  -- the primitive `F(w) = ½wK₀(αy)/(y + a)`
  set F : ℝ → ℝ := fun w ↦ w * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) /
    (2 * (√(w ^ 2 + a ^ 2) + a)) with hF
  set F' : ℝ → ℝ := fun w ↦ besselKModeW s α a w + s / 2 * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) +
    α / 2 * (a * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) / √(w ^ 2 + a ^ 2)) with hF'
  have hderiv : ∀ w, HasDerivAt F (F' w) w := fun w ↦ by
    have hy := bkh_sqrt_pos w ha
    have hK := bkh_hasDerivAt_K 0 hα ha w
    have hS := bkh_hasDerivAt_sqrt w ha
    have h := ((hasDerivAt_id w).mul hK).div ((hS.add_const a).const_mul 2) (by positivity)
    refine h.congr_deriv ?_
    have hsq : √(w ^ 2 + a ^ 2) ^ 2 = w ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    simp only [hF', besselKModeW, id, Pi.mul_apply, zero_add]
    generalize coshMoment 0 (α * √(w ^ 2 + a ^ 2)) = K0
    generalize coshMoment (0 + 1) (α * √(w ^ 2 + a ^ 2)) = K1
    generalize √(w ^ 2 + a ^ 2) = y at hy hsq ⊢
    field_simp
    linear_combination (K0 + y * K1 * α + K1 * α * a) * hsq
  have hF'i : IntegrableOn F' (Ioi 0) :=
    ((bkh_integrableOn_modeW s hα ha).add (hI0i.const_mul _)).add (hI1i.const_mul _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun w ↦ Real.exp (α * a) * coshMoment 0 (α * a) / 2 *
        Real.exp (-(α * w))) atTop (𝓝 0) := by
      have : Tendsto (fun w ↦ Real.exp (-(α * w))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.const_mul_atTop hα))
      simpa using this.const_mul (Real.exp (α * a) * coshMoment 0 (α * a) / 2)
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 0] with w hw
    have hy := bkh_le_sqrt w ha
    have hyw := bkh_le_sqrt_w w a
    have hK := bkh_K_le_exp 0 hα ha w
    have hK0 := coshMoment_nonneg 0 (α * √(w ^ 2 + a ^ 2))
    rw [Real.norm_of_nonneg (by simp only [hF]; positivity)]
    simp only [hF]
    rw [div_le_iff₀ (by positivity)]
    have : w * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) ≤
        (√(w ^ 2 + a ^ 2) + a) * coshMoment 0 (α * √(w ^ 2 + a ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hK0
    nlinarith [mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ √(w ^ 2 + a ^ 2) + a)]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun w _ ↦ hderiv w) hF'i hlim
  have hF0 : F 0 = 0 := by simp [hF]
  rw [hF0, sub_zero] at hFTC
  simp only [hF'] at hFTC
  have i1 : IntegrableOn (fun w ↦ besselKModeW s α a w +
      s / 2 * coshMoment 0 (α * √(w ^ 2 + a ^ 2))) (Ioi 0) :=
    (bkh_integrableOn_modeW s hα ha).add (hI0i.const_mul _)
  have i2 : IntegrableOn (fun w ↦ α / 2 * (a * coshMoment 1 (α * √(w ^ 2 + a ^ 2)) /
      √(w ^ 2 + a ^ 2))) (Ioi 0) := hI1i.const_mul _
  have i3 : IntegrableOn (fun w ↦ s / 2 * coshMoment 0 (α * √(w ^ 2 + a ^ 2))) (Ioi 0) :=
    hI0i.const_mul _
  rw [integral_add i1 i2, integral_add (bkh_integrableOn_modeW s hα ha) i3, integral_const_mul,
    integral_const_mul, hI0, hI1] at hFTC
  have e : ∫ w in Ioi (0 : ℝ), besselKModeW s α a w =
      -(s / 2 + α / 2) * (π / (2 * α) * Real.exp (-(α * a))) := by linarith
  rw [e]
  field_simp
  ring

/-! ### The one-mode integral along the vertical ray `y > a` -/

lemma bkh_image_hyp {a : ℝ} (ha : 0 < a) : (fun w ↦ √(w ^ 2 + a ^ 2)) '' Ioi 0 = Ioi a := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · intro hy
    refine ⟨√(y ^ 2 - a ^ 2), Real.sqrt_pos.2 (by nlinarith), ?_⟩
    rw [Real.sq_sqrt (by nlinarith), sub_add_cancel, Real.sqrt_sq (by linarith)]

lemma bkh_injOn_hyp (a : ℝ) : InjOn (fun w ↦ √(w ^ 2 + a ^ 2)) (Ioi 0) := by
  intro v hv w hw h
  have h' : √(v ^ 2 + a ^ 2) = √(w ^ 2 + a ^ 2) := h
  have h2 : √(v ^ 2 + a ^ 2) ^ 2 = √(w ^ 2 + a ^ 2) ^ 2 := by rw [h']
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h2
  have hv0 := mem_Ioi.1 hv
  have hw0 := mem_Ioi.1 hw
  nlinarith

/-- The substitution `y = √(w² + a²)` of `(a, ∞)`. -/
theorem integral_Ioi_comp_hyp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 < a) (g : ℝ → E) :
    ∫ y in Ioi a, g y = ∫ w in Ioi (0 : ℝ), (w / √(w ^ 2 + a ^ 2)) • g (√(w ^ 2 + a ^ 2)) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (bkh_hasDerivAt_sqrt w ha).hasDerivWithinAt) (bkh_injOn_hyp a) g
  rw [bkh_image_hyp ha] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have := mem_Ioi.1 hw
  have := bkh_sqrt_pos w ha
  rw [abs_of_pos (by positivity)]

theorem integrableOn_Ioi_comp_hyp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (g : ℝ → E) :
    IntegrableOn g (Ioi a) ↔
      IntegrableOn (fun w ↦ (w / √(w ^ 2 + a ^ 2)) • g (√(w ^ 2 + a ^ 2))) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun w _ ↦ (bkh_hasDerivAt_sqrt w ha).hasDerivWithinAt) (bkh_injOn_hyp a) g
  rw [bkh_image_hyp ha] at h
  rw [h]
  refine integrableOn_congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  have := mem_Ioi.1 hw
  have := bkh_sqrt_pos w ha
  rw [abs_of_pos (by positivity)]

/-- The one-mode integrand along the vertical ray `y > a`:
`(y² − a²)^{−1/2}(−½s·yK₀(αy) − ½α·yK₁(αy) + aK₀(αy)/(2(y + a)))`. -/
def besselKMode (s α a y : ℝ) : ℝ :=
  (√(y ^ 2 - a ^ 2))⁻¹ * (-(s / 2) * y * coshMoment 0 (α * y) - α / 2 * y * coshMoment 1 (α * y) +
    a * coshMoment 0 (α * y) / (2 * (y + a)))

lemma bkh_mode_comp (s α : ℝ) {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (w / √(w ^ 2 + a ^ 2)) * besselKMode s α a (√(w ^ 2 + a ^ 2)) = besselKModeW s α a w := by
  have hy := bkh_sqrt_pos w ha
  have hsq : √(w ^ 2 + a ^ 2) ^ 2 = w ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  rw [besselKMode, besselKModeW, hsq, add_sub_cancel_right, Real.sqrt_sq hw.le]
  generalize √(w ^ 2 + a ^ 2) = y at hy hsq ⊢
  field_simp

/-- **The one-mode integral along a vertical ray**: for `α, a > 0` and real `s`,
`∫_a^∞ (y² − a²)^{−1/2}(−½s·yK₀(αy) − ½α·yK₁(αy) + aK₀(αy)/(2(y + a))) dy
= −(π/4)(1 + s/α)e^{−αa}`, and the integrand is integrable. -/
theorem integral_besselKMode (s : ℝ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a) :
    IntegrableOn (besselKMode s α a) (Ioi a) ∧
      ∫ y in Ioi a, besselKMode s α a y = -(π / 4) * (1 + s / α) * Real.exp (-(α * a)) := by
  have hc : EqOn (fun w ↦ (w / √(w ^ 2 + a ^ 2)) • besselKMode s α a (√(w ^ 2 + a ^ 2)))
      (besselKModeW s α a) (Ioi 0) := fun w hw ↦ bkh_mode_comp s α ha (mem_Ioi.1 hw)
  refine ⟨(integrableOn_Ioi_comp_hyp_iff ha _).2
    ((bkh_integrableOn_modeW s hα ha).congr_fun hc.symm measurableSet_Ioi), ?_⟩
  rw [integral_Ioi_comp_hyp ha, setIntegral_congr_fun measurableSet_Ioi hc,
    integral_besselKModeW s hα ha]

/-- **Bound for the integral of `|besselKMode|`**, uniform in `0 < α₀ ≤ α`:
`∫_a^∞ |ψ| ≤ (|s| + α + 1/a)e^{−(α−α₀)a}∫₀^∞ (K₀ + K₁)(α₀√(w² + a²)) dw`. -/
theorem integral_norm_besselKMode_le (s : ℝ) {α₀ α a : ℝ} (hα₀ : 0 < α₀) (h : α₀ ≤ α)
    (ha : 0 < a) :
    ∫ y in Ioi a, ‖besselKMode s α a y‖ ≤ (|s| + α + 1 / a) * Real.exp (-((α - α₀) * a)) *
      ∫ w in Ioi (0 : ℝ), (coshMoment 0 (α₀ * √(w ^ 2 + a ^ 2)) +
        coshMoment 1 (α₀ * √(w ^ 2 + a ^ 2))) := by
  have hα : 0 < α := hα₀.trans_le h
  have hc : EqOn (fun w ↦ (w / √(w ^ 2 + a ^ 2)) • ‖besselKMode s α a (√(w ^ 2 + a ^ 2))‖)
      (fun w ↦ |besselKModeW s α a w|) (Ioi 0) := fun w hw ↦ by
    have hw0 := mem_Ioi.1 hw
    have := bkh_sqrt_pos w ha
    simp only [smul_eq_mul, Real.norm_eq_abs]
    rw [← bkh_mode_comp s α ha hw0, abs_mul, abs_of_pos (div_pos hw0 this)]
  rw [integral_Ioi_comp_hyp ha, setIntegral_congr_fun measurableSet_Ioi hc,
    ← integral_const_mul]
  refine setIntegral_mono_on (bkh_integrableOn_modeW s hα ha).abs
    (((bkh_integrableOn_K 0 hα₀ ha).add (bkh_integrableOn_K 1 hα₀ ha)).const_mul _)
    measurableSet_Ioi fun w _ ↦ ?_
  refine (bkh_abs_modeW_le s hα ha w).trans ?_
  have h0 := bkh_K_le_K 0 hα₀ h ha w
  have h1 := bkh_K_le_K 1 hα₀ h ha w
  have : 0 ≤ |s| + α + 1 / a := by positivity
  calc (|s| + α + 1 / a) * (coshMoment 0 (α * √(w ^ 2 + a ^ 2)) +
        coshMoment 1 (α * √(w ^ 2 + a ^ 2)))
      ≤ (|s| + α + 1 / a) * (Real.exp (-((α - α₀) * a)) *
        coshMoment 0 (α₀ * √(w ^ 2 + a ^ 2)) + Real.exp (-((α - α₀) * a)) *
        coshMoment 1 (α₀ * √(w ^ 2 + a ^ 2))) := by gcongr
    _ = _ := by ring

end QSeries.Analytic
