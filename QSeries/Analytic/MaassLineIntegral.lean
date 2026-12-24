module

public import QSeries.Analytic.MaassBessel
public import QSeries.Analytic.ParamHolo
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Vertical line integrals `∫ h(c + iτ) w^{−(c+iτ)} dτ`

* `lineInt h c w = ∫ h(c + iτ) w^{−(c+iτ)} dτ`;
* `integrable_lineInt_integrand`, `norm_lineInt_le`: for `‖h(c + iτ)‖ ≤ K e^{−θ|τ|}` and
  `|arg w| < θ`, the integral converges and is `≤ (2K/(θ − |arg w|)) |w|^{−c}`;
* `differentiableOn_lineInt`: it is holomorphic in `w` on the sector `|arg w| < θ'` (`θ' < θ`);
* `lineInt_shift`: moving the line inside a strip of holomorphy;
* `cexp_neg_eq_lineInt`: the Cahen–Mellin integral `e^{−w} = (1/2π) ∫ Γ(c + iτ) w^{−(c+iτ)} dτ`
  for `Re w > 0`, `c > 0`;
* `log_eq_of_exp`, `cpow_eq_of_log`: the branch bookkeeping for `w^{−ρ}`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

/-- `∫ h(c + iτ) w^{−(c+iτ)} dτ`. -/
def lineInt (h : ℂ → ℂ) (c : ℝ) (w : ℂ) : ℂ :=
  ∫ τ : ℝ, h (c + τ * I) * w ^ (-((c : ℂ) + τ * I))

lemma norm_cpow_line {w : ℂ} (hw : w ≠ 0) (x τ : ℝ) :
    ‖w ^ (-((x : ℂ) + τ * I))‖ = ‖w‖ ^ (-x) * Real.exp (τ * arg w) := by
  rw [norm_cpow_of_ne_zero hw]
  simp only [neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, neg_im, add_im, mul_im, zero_add]
  rw [div_eq_mul_inv, ← Real.exp_neg]; ring_nf

lemma norm_cpow_line_le {w : ℂ} (hw : w ≠ 0) (x τ : ℝ) :
    ‖w ^ (-((x : ℂ) + τ * I))‖ ≤ ‖w‖ ^ (-x) * Real.exp (|arg w| * |τ|) := by
  rw [norm_cpow_line hw]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  calc τ * arg w ≤ |τ * arg w| := le_abs_self _
    _ = |arg w| * |τ| := by rw [abs_mul, mul_comm]

lemma continuous_cpow_line {w : ℂ} (hw : w ≠ 0) (x : ℝ) :
    Continuous fun τ : ℝ ↦ w ^ (-((x : ℂ) + τ * I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl hw)

lemma integrable_lineInt_integrand {h : ℂ → ℂ} {c K θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hcont : Continuous fun τ : ℝ ↦ h (c + τ * I))
    (hK : ∀ τ : ℝ, ‖h (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|))) (harg : |arg w| < θ) :
    Integrable fun τ : ℝ ↦ h (c + τ * I) * w ^ (-((c : ℂ) + τ * I)) := by
  refine ((integrable_exp_neg_mul_abs (sub_pos.2 harg)).const_mul (K * ‖w‖ ^ (-c))).mono'
    (hcont.mul (continuous_cpow_line hw c)).aestronglyMeasurable
    (Eventually.of_forall fun τ ↦ ?_)
  rw [norm_mul]
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((hK 0).trans' (norm_nonneg _)) (Real.exp_pos _)
  calc ‖h (c + τ * I)‖ * ‖w ^ (-((c : ℂ) + τ * I))‖
      ≤ (K * Real.exp (-(θ * |τ|))) * (‖w‖ ^ (-c) * Real.exp (|arg w| * |τ|)) :=
        mul_le_mul (hK τ) (norm_cpow_line_le hw c τ) (norm_nonneg _) (by positivity)
    _ = K * ‖w‖ ^ (-c) * Real.exp (-((θ - |arg w|) * |τ|)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

theorem norm_lineInt_le {h : ℂ → ℂ} {c K θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hK : ∀ τ : ℝ, ‖h (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|))) (harg : |arg w| < θ) :
    ‖lineInt h c w‖ ≤ K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-c) := by
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((hK 0).trans' (norm_nonneg _)) (Real.exp_pos _)
  have hθ : 0 < θ - |arg w| := sub_pos.2 harg
  calc ‖lineInt h c w‖ ≤ ∫ τ : ℝ, K * ‖w‖ ^ (-c) * Real.exp (-((θ - |arg w|) * |τ|)) := by
        refine norm_integral_le_of_norm_le
          ((integrable_exp_neg_mul_abs hθ).const_mul _) (Eventually.of_forall fun τ ↦ ?_)
        rw [norm_mul]
        calc ‖h (c + τ * I)‖ * ‖w ^ (-((c : ℂ) + τ * I))‖
            ≤ (K * Real.exp (-(θ * |τ|))) * (‖w‖ ^ (-c) * Real.exp (|arg w| * |τ|)) :=
              mul_le_mul (hK τ) (norm_cpow_line_le hw c τ) (norm_nonneg _) (by positivity)
          _ = K * ‖w‖ ^ (-c) * Real.exp (-((θ - |arg w|) * |τ|)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
    _ = K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-c) := by
        rw [integral_const_mul, integral_exp_neg_mul_abs hθ]; ring

lemma sectorSet_subset_slitPlane {θ : ℝ} (hθ : θ ≤ π) : sectorSet (-θ) θ ⊆ slitPlane := by
  intro w hw
  rw [mem_slitPlane_iff_arg]
  exact ⟨by linarith [hw.2.2], hw.1⟩

lemma abs_arg_lt_of_mem_sectorSet {θ : ℝ} {w : ℂ} (hw : w ∈ sectorSet (-θ) θ) : |arg w| < θ :=
  abs_lt.2 ⟨hw.2.1, hw.2.2⟩

/-- **Holomorphy of line integrals** in the sector `|arg w| < θ'`. -/
theorem differentiableOn_lineInt {h : ℂ → ℂ} {c K θ θ' : ℝ} (hc : 0 < c)
    (hcont : Continuous fun τ : ℝ ↦ h (c + τ * I))
    (hK : ∀ τ : ℝ, ‖h (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|))) (hθ : θ' < θ) (hθπ : θ' ≤ π) :
    DifferentiableOn ℂ (lineInt h c) (sectorSet (-θ') θ') := by
  have hU := isOpen_sectorSet (a := -θ') hθπ
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((hK 0).trans' (norm_nonneg _)) (Real.exp_pos _)
  refine differentiableOn_integral_of_locally_bounded_complex hU (fun w hw ↦ ?_)
    (fun τ ↦ ?_) (fun w₀ hw₀ ↦ ?_)
  · exact (hcont.mul (continuous_cpow_line hw.1 c)).aestronglyMeasurable
  · intro w hw
    refine ((differentiableAt_const _).mul ?_).differentiableWithinAt
    exact differentiableAt_id.cpow (differentiableAt_const _)
      (sectorSet_subset_slitPlane hθπ hw)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
    have hw0 : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀.1
    refine ⟨min r (‖w₀‖ / 2), lt_min hr (by positivity),
      fun τ ↦ K * (‖w₀‖ / 2) ^ (-c) * Real.exp (-((θ - θ') * |τ|)),
      (integrable_exp_neg_mul_abs (sub_pos.2 hθ)).const_mul _, fun w hw τ ↦ ?_⟩
    have hwS : w ∈ sectorSet (-θ') θ' := hball (ball_subset_ball (min_le_left _ _) hw)
    have hwn : ‖w₀‖ / 2 ≤ ‖w‖ := by
      have := mem_ball.1 (ball_subset_ball (min_le_right _ _) hw)
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le w₀ w
      rw [norm_sub_rev] at this
      linarith
    have harg := abs_arg_lt_of_mem_sectorSet hwS
    rw [norm_mul]
    calc ‖h (c + τ * I)‖ * ‖w ^ (-((c : ℂ) + τ * I))‖
        ≤ (K * Real.exp (-(θ * |τ|))) * ((‖w₀‖ / 2) ^ (-c) * Real.exp (θ' * |τ|)) := by
          refine mul_le_mul (hK τ) ((norm_cpow_line_le hwS.1 c τ).trans ?_) (norm_nonneg _)
            (by positivity)
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hwn (by linarith))
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right harg.le (abs_nonneg τ)))
            (by positivity) (by positivity)
    _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

lemma rpow_neg_le_add {r a b x : ℝ} (hr : 0 < r) (hx : x ∈ [[a, b]]) :
    r ^ (-x) ≤ r ^ (-a) + r ^ (-b) := by
  have ha := Real.rpow_pos_of_pos hr (-a)
  have hb := Real.rpow_pos_of_pos hr (-b)
  rcases le_total 1 r with h1 | h1
  · have : r ^ (-x) ≤ r ^ (-min a b) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hx.1])
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab] at this; linarith
    · rw [min_eq_right hab] at this; linarith
  · have : r ^ (-x) ≤ r ^ (-max a b) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith [hx.2])
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab] at this; linarith
    · rw [max_eq_left hab] at this; linarith

/-- **Shifting the line of integration** inside a strip where `h` is holomorphic and
`O(e^{−θ|τ|})`, for `|arg w| < θ`. -/
theorem lineInt_shift {h : ℂ → ℂ} {a b K θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hd : ∀ z : ℂ, z.re ∈ [[a, b]] → DifferentiableAt ℂ h z)
    (hK : ∀ τ : ℝ, ∀ x ∈ [[a, b]], ‖h (x + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|)))
    (harg : |arg w| < θ) : lineInt h a w = lineInt h b w := by
  have hK0 : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((hK 0 a left_mem_uIcc).trans' (norm_nonneg _)) (Real.exp_pos _)
  refine integral_vertical_eq (f := fun ρ ↦ h ρ * w ^ (-ρ))
    (C := K * (‖w‖ ^ (-a) + ‖w‖ ^ (-b))) (fun z hz ↦ ?_) (sub_pos.2 harg) (fun τ x hx ↦ ?_)
  · exact (hd z hz).mul ((differentiableAt_id.neg).const_cpow (Or.inl hw))
  · rw [norm_mul]
    calc ‖h (x + τ * I)‖ * ‖w ^ (-((x : ℂ) + τ * I))‖
        ≤ (K * Real.exp (-(θ * |τ|))) * ((‖w‖ ^ (-a) + ‖w‖ ^ (-b)) *
            Real.exp (|arg w| * |τ|)) := by
          refine mul_le_mul (hK τ x hx) ((norm_cpow_line_le hw x τ).trans ?_) (norm_nonneg _)
            (by positivity)
          gcongr
          exact rpow_neg_le_add (norm_pos_iff.2 hw) hx
      _ = _ := by rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

/-! ### Branches -/

lemma log_eq_of_exp {a b u : ℂ} (hb : b ≠ 0) (h : cexp (log b + u) = a)
    (h1 : -π < arg b + u.im) (h2 : arg b + u.im ≤ π) : log a = log b + u := by
  rw [← h]
  exact log_exp (by rw [add_im, log_im]; exact h1) (by rw [add_im, log_im]; exact h2)

lemma cpow_eq_of_log {a b u : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log a = log b + u) (ρ : ℂ) :
    a ^ ρ = cexp (u * ρ) * b ^ ρ := by
  rw [cpow_def_of_ne_zero ha, cpow_def_of_ne_zero hb, h, ← Complex.exp_add]; ring_nf

/-- For `Im z > 0`: `log(−iz) = log z − iπ/2`. -/
lemma log_neg_I_mul {z : ℂ} (hz : 0 < z.im) : log (-I * z) = log z + (-(π / 2) * I) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  refine log_eq_of_exp hz0 ?_ ?_ ?_
  · rw [Complex.exp_add, exp_log hz0, show -(π / 2 : ℂ) * I = -(π / 2 * I) by ring,
      Complex.exp_neg, exp_pi_div_two_mul_I]
    simp; ring
  · simp; linarith [arg_le_pi z, (arg_nonneg_iff.2 hz.le), Real.pi_pos]
  · simp; linarith [arg_le_pi z, Real.pi_pos]

/-- For `Im z > 0`: `(i/z)^ρ = e^{iπρ/2} (z^ρ)⁻¹`. -/
lemma I_div_cpow {z : ℂ} (hz : 0 < z.im) (ρ : ℂ) :
    (I / z) ^ ρ = cexp (π / 2 * I * ρ) * (z ^ ρ)⁻¹ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : arg z ≠ π := fun h ↦ by
    have := (arg_lt_pi_iff (z := z)).2 (Or.inr (ne_of_gt hz)); linarith
  have hneg : arg z⁻¹ = -arg z := by rw [arg_inv, if_neg hpi]
  have h0 : 0 ≤ arg z := arg_nonneg_iff.2 hz.le
  have hlog : log (I / z) = log z⁻¹ + (π / 2 * I) := by
    refine log_eq_of_exp (inv_ne_zero hz0) ?_ ?_ ?_
    · rw [Complex.exp_add, exp_log (inv_ne_zero hz0), exp_pi_div_two_mul_I]; ring
    · simp [hneg]; linarith [arg_le_pi z, Real.pi_pos]
    · simp [hneg]; linarith [Real.pi_pos]
  rw [cpow_eq_of_log (div_ne_zero I_ne_zero hz0) (inv_ne_zero hz0) hlog, inv_cpow _ _ hpi]

/-- For `Im w > 0`: `(−w)^ρ = e^{−iπρ} w^ρ`. -/
lemma neg_cpow_of_im_pos {w : ℂ} (hw : 0 < w.im) (ρ : ℂ) :
    (-w) ^ ρ = cexp (-(π * I) * ρ) * w ^ ρ := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hpos : 0 < arg w := by
    rcases (arg_nonneg_iff.2 hw.le).lt_or_eq with h | h
    · exact h
    · have := (arg_eq_zero_iff.1 h.symm).2; linarith
  have hlog : log (-w) = log w + (-(π * I)) := by
    refine log_eq_of_exp hw0 ?_ ?_ ?_
    · rw [Complex.exp_add, exp_log hw0, Complex.exp_neg, exp_pi_mul_I]; ring
    · simp; linarith
    · simp; linarith [arg_le_pi w, Real.pi_pos]
  rw [cpow_eq_of_log (neg_ne_zero.2 hw0) hw0 hlog]

/-- For `Im z < 0`: `(−z)^ρ = e^{iπρ} z^ρ`. -/
lemma neg_cpow_of_im_neg {z : ℂ} (hz : z.im < 0) (ρ : ℂ) :
    (-z) ^ ρ = cexp (π * I * ρ) * z ^ ρ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hneg : arg z < 0 := arg_neg_iff.2 hz
  have hlog : log (-z) = log z + π * I := by
    refine log_eq_of_exp hz0 ?_ ?_ ?_
    · rw [Complex.exp_add, exp_log hz0, exp_pi_mul_I]; ring
    · simp; linarith [neg_pi_lt_arg z, Real.pi_pos]
    · simp; linarith
  rw [cpow_eq_of_log (neg_ne_zero.2 hz0) hz0 hlog]

lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (ρ : ℂ) :
    ((r : ℂ) * w) ^ ρ = (r : ℂ) ^ ρ * w ^ ρ := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hw), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hw,
    log_ofReal_mul hr hw, ← ofReal_log hr.le, ← Complex.exp_add]; ring_nf

lemma arg_neg_I_mul {z : ℂ} (hz : 0 < z.im) : arg (-I * z) = arg z - π / 2 := by
  have := congrArg Complex.im (log_neg_I_mul hz)
  simp only [log_im, add_im, mul_im, neg_re, neg_im, I_re, I_im] at this
  rw [this]; simp; ring

lemma log_I_div {z : ℂ} (hz : 0 < z.im) : log (I / z) = log z⁻¹ + (π / 2 * I) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : arg z ≠ π := fun h ↦ by
    have := (arg_lt_pi_iff (z := z)).2 (Or.inr (ne_of_gt hz)); linarith
  have hneg : arg z⁻¹ = -arg z := by rw [arg_inv, if_neg hpi]
  have h0 : 0 ≤ arg z := arg_nonneg_iff.2 hz.le
  refine log_eq_of_exp (inv_ne_zero hz0) ?_ ?_ ?_
  · rw [Complex.exp_add, exp_log (inv_ne_zero hz0), exp_pi_div_two_mul_I]; ring
  · simp [hneg]; linarith [arg_le_pi z, Real.pi_pos]
  · simp [hneg]; linarith [Real.pi_pos]

lemma arg_I_div {z : ℂ} (hz : 0 < z.im) : arg (I / z) = π / 2 - arg z := by
  have hpi : arg z ≠ π := fun h ↦ by
    have := (arg_lt_pi_iff (z := z)).2 (Or.inr (ne_of_gt hz)); linarith
  have := congrArg Complex.im (log_I_div hz)
  simp only [log_im, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] at this
  rw [this, arg_inv, if_neg hpi]; simp; ring

lemma im_pos_of_arg {z : ℂ} (h1 : 0 < arg z) (h2 : arg z < π) : 0 < z.im := by
  have hz : z ≠ 0 := fun h ↦ by simp [h] at h1
  have hs := sin_arg z
  have : 0 < Real.sin (arg z) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [hs] at this
  exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hz)).1 this

lemma im_neg_of_arg {z : ℂ} (h1 : -π < arg z) (h2 : arg z < 0) : z.im < 0 :=
  arg_neg_iff.1 h2

theorem integral_norm_lineInt_le {h : ℂ → ℂ} {c K θ : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hK : ∀ τ : ℝ, ‖h (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|))) (harg : |arg w| < θ) :
    ∫ τ : ℝ, ‖h (c + τ * I) * w ^ (-((c : ℂ) + τ * I))‖ ≤
      K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-c) := by
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((hK 0).trans' (norm_nonneg _)) (Real.exp_pos _)
  have hθ : 0 < θ - |arg w| := sub_pos.2 harg
  calc ∫ τ : ℝ, ‖h (c + τ * I) * w ^ (-((c : ℂ) + τ * I))‖
      ≤ ∫ τ : ℝ, K * ‖w‖ ^ (-c) * Real.exp (-((θ - |arg w|) * |τ|)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_exp_neg_mul_abs hθ).const_mul _) (Eventually.of_forall fun τ ↦ ?_)
        simp only
        rw [norm_mul]
        calc ‖h (c + τ * I)‖ * ‖w ^ (-((c : ℂ) + τ * I))‖
            ≤ (K * Real.exp (-(θ * |τ|))) * (‖w‖ ^ (-c) * Real.exp (|arg w| * |τ|)) :=
              mul_le_mul (hK τ) (norm_cpow_line_le hw c τ) (norm_nonneg _) (by positivity)
          _ = K * ‖w‖ ^ (-c) * Real.exp (-((θ - |arg w|) * |τ|)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
    _ = K * (2 / (θ - |arg w|)) * ‖w‖ ^ (-c) := by
        rw [integral_const_mul, integral_exp_neg_mul_abs hθ]; ring

/-! ### The Cahen–Mellin integral -/

lemma continuous_Gamma_line {c : ℝ} (hc : 0 < c) :
    Continuous fun τ : ℝ ↦ Gamma (c + τ * I) := by
  refine continuous_iff_continuousAt.2 fun τ ↦ ?_
  refine ((differentiableAt_Gamma _ fun m h ↦ ?_).continuousAt).comp (by fun_prop)
  have : (c : ℝ) = -(m : ℝ) := by
    have := congrArg Complex.re h; simpa using this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma norm_Gamma_line_le {c θ : ℝ} (hc : 0 < c) (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) :
    ∃ K : ℝ, ∀ τ : ℝ, ‖Gamma (c + τ * I)‖ ≤ K * Real.exp (-(θ * |τ|)) := by
  obtain ⟨K, hK⟩ := norm_Gamma_le_exp (x₁ := c) (x₂ := c) hc hθ0 hθ
  exact ⟨K, fun τ ↦ by simpa using hK (c + τ * I) (by simp) (by simp)⟩

/-- **Cahen–Mellin**: `e^{−w} = (1/2π) ∫ Γ(c + iτ) w^{−(c+iτ)} dτ` for `Re w > 0`, `c > 0`. -/
theorem cexp_neg_eq_lineInt {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    cexp (-w) = 1 / (2 * π) * lineInt Gamma c w := by
  -- positive reals
  have hreal : ∀ x : ℝ, 0 < x → cexp (-(x : ℂ)) = 1 / (2 * π) * lineInt Gamma c x := by
    intro x hx
    set f : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ))
    have hf : MellinConvergent f c := by
      have := integrableOn_cpow_mul_cexp_neg_mul (a := (c : ℂ)) (by simpa using hc) one_pos
      refine IntegrableOn.congr_fun this (fun t _ ↦ ?_) measurableSet_Ioi
      simp [f]
    have hmel : ∀ y : ℝ, mellin f (c + y * I) = Gamma (c + y * I) := fun y ↦
      mellin_cexp_neg (by simpa using hc)
    obtain ⟨K, hK⟩ := norm_Gamma_line_le hc (θ := 1) (by norm_num)
      (by linarith [Real.pi_gt_three])
    have hFf : VerticalIntegrable (mellin f) c := by
      have hi : Integrable fun y : ℝ ↦ Gamma (c + y * I) :=
        ((integrable_exp_neg_mul_abs one_pos).const_mul K).mono'
          (continuous_Gamma_line hc).aestronglyMeasurable (Eventually.of_forall hK)
      exact hi.congr (Eventually.of_forall fun y ↦ (hmel y).symm)
    have h := mellinInv_mellin_eq c f hx hf hFf (by fun_prop)
    rw [mellinInv] at h
    show f x = _
    rw [← h, lineInt, Complex.real_smul]
    push_cast
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul, hmel]; ring
  -- extension to sectors
  have hθw : |arg w| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  set θ' := (|arg w| + π / 2) / 2
  set θ := (θ' + π / 2) / 2
  have hθ'0 : 0 < θ' := by simp only [θ']; linarith [abs_nonneg (arg w), Real.pi_pos]
  have hθ'θ : θ' < θ := by simp only [θ, θ']; linarith
  have hθπ2 : θ < π / 2 := by simp only [θ, θ']; linarith
  obtain ⟨K, hK⟩ := norm_Gamma_line_le hc (by linarith) hθπ2
  have hS : IsOpen (sectorSet (-θ') θ') := isOpen_sectorSet (by linarith [Real.pi_pos])
  have hSc : IsPreconnected (sectorSet (-θ') θ') :=
    isPreconnected_sectorSet (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hd := differentiableOn_lineInt hc (continuous_Gamma_line hc) hK hθ'θ
    (by linarith [Real.pi_pos])
  have hmem : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ sectorSet (-θ') θ' := fun x hx ↦
    ⟨ofReal_ne_zero.2 hx.ne', by rw [arg_ofReal_of_nonneg hx.le]; linarith,
      by rw [arg_ofReal_of_nonneg hx.le]; linarith⟩
  have heq := eqOn_of_seq hS hSc (f := fun w ↦ cexp (-w))
    (g := fun w ↦ 1 / (2 * π) * lineInt Gamma c w)
    ((differentiable_exp.comp differentiable_neg).differentiableOn)
    (hd.const_mul _) (z₀ := 1) (v := 1) (by simpa using hmem 1 one_pos) one_ne_zero
    (fun n ↦ by
      have hx : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
      have := hreal _ hx
      push_cast at this
      simpa using this)
  refine heq ⟨fun h ↦ by simp [h] at hw, ?_, ?_⟩
  · have := neg_abs_le (arg w); simp only [θ']; linarith
  · have := le_abs_self (arg w); simp only [θ']; linarith

end QSeries.Analytic
