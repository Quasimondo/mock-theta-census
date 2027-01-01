module

public import QSeries.Analytic.RectSum
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The summation formula with infinite paths

For real `c` let `Γ(c)` be the path from `½` up (or down) to `½ + ic` and then along the
horizontal half-line to `+∞ + ic`; `∫_{Γ(c)} g = i∫_0^c g(½ + iy) dy + ∫_{½}^{∞} g(x + ic) dx`
(`sumPath_int`). For `f` holomorphic on a neighbourhood of the half-strip
`{Re x ≥ ½, |Im x| ≤ η}` with `|f(x)| ≤ C/(1 + |x|²)` there, `0 < ηp, ηm ≤ η`, `|η₀| ≤ η`:

`Σ_{j≥1} f(j) = ∫_{Γ(η₀)} f + ∫_{Γ(ηp)} f·e^{2πix}/(1 − e^{2πix})
  + ∫_{Γ(−ηm)} f·e^{−2πix}/(1 − e^{−2πix})`

(`sumPath_hasSum`). The proof is the classical one: the finite form over the rectangle
`[½, J + ½] × [−ηm, ηp]` (`sumPath_sum_eq_rectInt`, from `sum_eq_rectInt_mul_sumKer` and
Cauchy's theorem for the parts above and below the symmetric rectangle), `J → ∞`, and Cauchy's
theorem for the move from `ηp` to `η₀`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

/-- `∫_{Γ(c)} g = i∫_0^c g(½ + iy) dy + ∫_{½}^{∞} g(x + ic) dx`. -/
def sumPath_int (g : ℂ → ℂ) (c : ℝ) : ℂ :=
  I * (∫ y : ℝ in (0 : ℝ)..c, g (((1 / 2 : ℝ) : ℂ) + y * I)) +
    ∫ x : ℝ in Ioi (1 / 2 : ℝ), g (x + c * I)

/-- `e^{2πix}/(1 − e^{2πix})`. -/
def sumPath_kerP (x : ℂ) : ℂ := cexp (2 * π * I * x) / (1 - cexp (2 * π * I * x))

/-- `e^{−2πix}/(1 − e^{−2πix})`. -/
def sumPath_kerM (x : ℂ) : ℂ := cexp (-(2 * π * I * x)) / (1 - cexp (-(2 * π * I * x)))

lemma sumPath_kerP_eq {x : ℂ} (hx : cexp (2 * π * I * x) ≠ 1) :
    sumPath_kerP x = -1 - sumKer x := by
  have h1 : cexp (2 * π * I * x) - 1 ≠ 0 := sub_ne_zero.2 hx
  have h2 : 1 - cexp (2 * π * I * x) ≠ 0 := fun h ↦ h1 (by linear_combination -h)
  rw [sumPath_kerP, sumKer]; field_simp; ring

lemma sumPath_kerM_eq {x : ℂ} (hx : cexp (2 * π * I * x) ≠ 1) :
    sumPath_kerM x = sumKer x := by
  have h0 : cexp (2 * π * I * x) ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (2 * π * I * x) - 1 ≠ 0 := sub_ne_zero.2 hx
  rw [sumPath_kerM, sumKer, Complex.exp_neg]
  have h2 : 1 - (cexp (2 * π * I * x))⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply hx; rw [eq_comm, inv_eq_one] at h; exact h
  field_simp

lemma sumPath_exp_ne_one_of_im {x : ℂ} (hx : x.im ≠ 0) : cexp (2 * π * I * x) ≠ 1 :=
  exp_two_pi_I_ne_one (ne_int_of_im_ne hx)

lemma sumPath_exp_ne_one_of_re {x : ℂ} (hx : x.re = 1 / 2) : cexp (2 * π * I * x) ≠ 1 :=
  exp_two_pi_I_ne_one (ne_int_of_re_half (k := 0) (by simpa using hx))

/-- Vertical additivity of the boundary integral over rectangles. -/
lemma sumPath_rectInt_add_vert (g : ℂ → ℂ) {x₀ x₁ y₀ y₁ y₂ : ℝ}
    (h0a : IntervalIntegrable (fun y : ℝ ↦ g (x₀ + y * I)) volume y₀ y₁)
    (h0b : IntervalIntegrable (fun y : ℝ ↦ g (x₀ + y * I)) volume y₁ y₂)
    (h1a : IntervalIntegrable (fun y : ℝ ↦ g (x₁ + y * I)) volume y₀ y₁)
    (h1b : IntervalIntegrable (fun y : ℝ ↦ g (x₁ + y * I)) volume y₁ y₂) :
    rectInt g x₀ x₁ y₀ y₁ + rectInt g x₀ x₁ y₁ y₂ = rectInt g x₀ x₁ y₀ y₂ := by
  simp only [rectInt]
  rw [← integral_add_adjacent_intervals h0a h0b, ← integral_add_adjacent_intervals h1a h1b]
  ring

lemma sumPath_differentiableAt_sumKer {x : ℂ} (hx : cexp (2 * π * I * x) ≠ 1) :
    DifferentiableAt ℂ sumKer x := by
  have : DifferentiableAt ℂ (fun x : ℂ ↦ cexp (2 * π * I * x) - 1) x := by fun_prop
  exact this.inv (sub_ne_zero.2 hx)

/-- **The finite form with two heights.** For `f` holomorphic on an open set containing
`[½, J + ½] × [−ηm, ηp]`, `ηm, ηp > 0`: `Σ_{j=1}^{J} f(j)` is the boundary integral of
`f(x)/(e^{2πix} − 1)` over that rectangle. -/
theorem sumPath_sum_eq_rectInt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {ηm ηp : ℝ} (hm : 0 < ηm) (hp : 0 < ηp) (J : ℕ)
    (hR : ∀ x : ℂ, 1 / 2 ≤ x.re → x.re ≤ J + 1 / 2 → -ηm ≤ x.im → x.im ≤ ηp → x ∈ U) :
    ∑ j ∈ Finset.range J, f ((j : ℂ) + 1) =
      rectInt (fun x ↦ f x * sumKer x) (1 / 2) (J + 1 / 2) (-ηm) ηp := by
  set e := min ηm ηp with he
  have he0 : 0 < e := lt_min hm hp
  have hem : e ≤ ηm := min_le_left _ _
  have hep : e ≤ ηp := min_le_right _ _
  have hJ : (1 / 2 : ℝ) ≤ J + 1 / 2 := by linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
  have hsym := sum_eq_rectInt_mul_sumKer hU hf he0 J (fun x h1 h2 h3 ↦
    hR x h1 h2 (by linarith [(abs_le.1 h3).1]) (by linarith [(abs_le.1 h3).2]))
  set g := fun x ↦ f x * sumKer x with hg
  -- continuity of `g` on the vertical sides
  have hcont : ∀ a : ℝ, (∃ k : ℤ, a = k + 1 / 2) → 1 / 2 ≤ a → a ≤ J + 1 / 2 →
      ∀ y₀ y₁ : ℝ, -ηm ≤ y₀ → y₀ ≤ ηp → -ηm ≤ y₁ → y₁ ≤ ηp →
      IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + y * I)) volume y₀ y₁ := by
    rintro a ⟨k, hk⟩ h1 h2 y₀ y₁ hy0 hy0' hy1 hy1'
    refine intervalIntegrable_comp_of_continuousAt (f := g) (γ := fun y : ℝ ↦ (a : ℂ) + y * I)
      (by fun_prop) fun s hs ↦ ?_
    have hs' : -ηm ≤ s ∧ s ≤ ηp := by
      rcases le_total y₀ y₁ with h | h
      · rw [uIcc_of_le h] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [uIcc_of_ge h] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : (a : ℂ) + s * I ∈ U := hR _ (by simpa using h1) (by simpa using h2)
      (by simpa using hs'.1) (by simpa using hs'.2)
    refine ((hf.differentiableAt (hU.mem_nhds hmem)).continuousAt).mul ?_
    exact continuousAt_sumKer (ne_int_of_re_half (k := k) (by simp [hk]))
  have hL : ∃ k : ℤ, (1 / 2 : ℝ) = k + 1 / 2 := ⟨0, by simp⟩
  have hRt : ∃ k : ℤ, ((J : ℝ) + 1 / 2) = k + 1 / 2 := ⟨J, by simp⟩
  -- the two rectangles without poles
  have hz1 : rectInt g (1 / 2) (J + 1 / 2) e ηp = 0 := rectInt_eq_zero fun x hx hy ↦ by
    rw [uIcc_of_le hJ] at hx
    rw [uIcc_of_le hep] at hy
    have hmem : x ∈ U := hR x hx.1 hx.2 (by linarith [hy.1]) hy.2
    exact (hf.differentiableAt (hU.mem_nhds hmem)).mul
      (sumPath_differentiableAt_sumKer (sumPath_exp_ne_one_of_im (by linarith [hy.1])))
  have hz2 : rectInt g (1 / 2) (J + 1 / 2) (-ηm) (-e) = 0 := rectInt_eq_zero fun x hx hy ↦ by
    rw [uIcc_of_le hJ] at hx
    rw [uIcc_of_le (by linarith)] at hy
    have hmem : x ∈ U := hR x hx.1 hx.2 hy.1 (by linarith [hy.2])
    exact (hf.differentiableAt (hU.mem_nhds hmem)).mul
      (sumPath_differentiableAt_sumKer (sumPath_exp_ne_one_of_im (by linarith [hy.2])))
  have a1 := sumPath_rectInt_add_vert g (x₀ := 1 / 2) (x₁ := J + 1 / 2) (y₀ := -ηm) (y₁ := -e)
    (y₂ := e) (hcont _ hL le_rfl hJ _ _ le_rfl (by linarith) (by linarith) (by linarith))
    (hcont _ hL le_rfl hJ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
    (hcont _ hRt hJ le_rfl _ _ le_rfl (by linarith) (by linarith) (by linarith))
    (hcont _ hRt hJ le_rfl _ _ (by linarith) (by linarith) (by linarith) (by linarith))
  have a2 := sumPath_rectInt_add_vert g (x₀ := 1 / 2) (x₁ := J + 1 / 2) (y₀ := -ηm) (y₁ := e)
    (y₂ := ηp) (hcont _ hL le_rfl hJ _ _ le_rfl (by linarith) (by linarith) (by linarith))
    (hcont _ hL le_rfl hJ _ _ (by linarith) (by linarith) (by linarith) le_rfl)
    (hcont _ hRt hJ le_rfl _ _ le_rfl (by linarith) (by linarith) (by linarith))
    (hcont _ hRt hJ le_rfl _ _ (by linarith) (by linarith) (by linarith) le_rfl)
  rw [hsym, ← a2, ← a1, hz1, hz2]
  ring

/-- Integrability along a horizontal half-line of a function bounded by `M/(1 + x²)` and
continuous there, and the limit of the integrals over `[½, J + ½]`. -/
lemma sumPath_tendsto_Ioi {g : ℂ → ℂ} {c M : ℝ}
    (hc : ∀ x : ℝ, 1 / 2 ≤ x → ContinuousAt g (x + c * I))
    (hb : ∀ x : ℝ, 1 / 2 ≤ x → ‖g (x + c * I)‖ ≤ M / (1 + x ^ 2)) :
    IntegrableOn (fun x : ℝ ↦ g (x + c * I)) (Ioi (1 / 2)) ∧
    Tendsto (fun J : ℕ ↦ ∫ x : ℝ in (1 / 2 : ℝ)..(J + 1 / 2), g (x + c * I)) atTop
      (𝓝 (∫ x : ℝ in Ioi (1 / 2 : ℝ), g (x + c * I))) := by
  have hco : ContinuousOn (fun x : ℝ ↦ g (x + c * I)) (Ici (1 / 2)) := fun x hx ↦
    ((hc x hx).comp (f := fun x : ℝ ↦ (x : ℂ) + c * I) (by fun_prop)).continuousWithinAt
  have hint : IntegrableOn (fun x : ℝ ↦ g (x + c * I)) (Ioi (1 / 2)) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul M).integrableOn)
      ((hco.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [← div_eq_mul_inv]; exact hb x (le_of_lt hx)
  refine ⟨hint, intervalIntegral_tendsto_integral_Ioi _ hint ?_⟩
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- A vertical integral at `Re x = R` of a function bounded by `M/(1 + R²)` tends to `0` along
`R = J + ½`. -/
lemma sumPath_tendsto_vert {g : ℂ → ℂ} {y₀ y₁ M : ℝ}
    (hb : ∀ J : ℕ, ∀ y ∈ Ι y₀ y₁, ‖g (((J : ℝ) + 1 / 2 : ℝ) + y * I)‖ ≤
      M / (1 + ((J : ℝ) + 1 / 2) ^ 2)) :
    Tendsto (fun J : ℕ ↦ ∫ y : ℝ in y₀..y₁, g (((J : ℝ) + 1 / 2 : ℝ) + y * I)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun J : ℕ ↦ M / (1 + ((J : ℝ) + 1 / 2) ^ 2) * |y₁ - y₀|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 * |y₁ - y₀| by ring]
    refine Tendsto.mul_const _ ?_
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    refine tendsto_atTop_add_const_left _ _ ?_
    refine (tendsto_pow_atTop (by norm_num)).comp ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (fun J ↦ ?_) hlim
  exact intervalIntegral.norm_integral_le_of_norm_le_const (hb J)

/-- **The summation formula** (Lemma P301 of the mock-theta-census addendum v231; classical).
Let `η > 0`, `f` holomorphic on an open set containing `{Re x ≥ ½, |Im x| ≤ η}` with
`|f(x)| ≤ C/(1 + |x|²)` there, `0 < ηp, ηm ≤ η`, `|η₀| ≤ η`. Then
`Σ_{j≥1} f(j) = ∫_{Γ(η₀)} f + ∫_{Γ(ηp)} f·e^{2πix}/(1 − e^{2πix}) +
∫_{Γ(−ηm)} f·e^{−2πix}/(1 − e^{−2πix})`. -/
theorem sumPath_hasSum {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {η C : ℝ} (hS : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → x ∈ U)
    (hb : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ‖f x‖ ≤ C / (1 + ‖x‖ ^ 2))
    {η₀ ηp ηm : ℝ} (hp : 0 < ηp) (hp' : ηp ≤ η) (hm : 0 < ηm) (hm' : ηm ≤ η) (h0 : |η₀| ≤ η) :
    HasSum (fun j : ℕ ↦ f ((j : ℂ) + 1))
      (sumPath_int f η₀ + sumPath_int (fun x ↦ f x * sumPath_kerP x) ηp +
        sumPath_int (fun x ↦ f x * sumPath_kerM x) (-ηm)) := by
  have hη : 0 < η := lt_of_lt_of_le hp hp'
  have hC : 0 ≤ C := by
    have h := hb 1 (by norm_num) (by simp [hη.le])
    have h2 : 0 ≤ C / (1 + ‖(1 : ℂ)‖ ^ 2) := (norm_nonneg _).trans h
    rw [norm_one] at h2
    norm_num at h2
    linarith
  -- the bound in terms of the real part
  have hb' : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ‖f x‖ ≤ C / (1 + x.re ^ 2) := fun x h1 h2 ↦ by
    refine (hb x h1 h2).trans ?_
    gcongr
    have := Complex.abs_re_le_norm x
    nlinarith [abs_nonneg x.re, sq_abs x.re]
  have hfc : ∀ x : ℂ, 1 / 2 ≤ x.re → |x.im| ≤ η → ContinuousAt f x := fun x h1 h2 ↦
    (hf.differentiableAt (hU.mem_nhds (hS x h1 h2))).continuousAt
  set g := fun x ↦ f x * sumKer x with hg
  -- kernel bounds on the two horizontal lines
  set Kp := 1 / (Real.exp (2 * π * ηp) - 1) + 1 with hKp
  set Km := 1 / (Real.exp (2 * π * ηm) - 1) with hKm
  have hKp0 : 0 ≤ Kp := by
    have : 0 < Real.exp (2 * π * ηp) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; positivity
    positivity
  have hKm0 : 0 ≤ Km := by
    have : 0 < Real.exp (2 * π * ηm) - 1 := by
      rw [sub_pos, Real.one_lt_exp_iff]; positivity
    positivity
  have hkp : ∀ x : ℝ, ‖sumKer ((x : ℂ) + ηp * I)‖ ≤ Kp := fun x ↦ by
    have h := norm_sumKer_add_one_le_of_im_pos (x := (x : ℂ) + ηp * I) (by simpa using hp)
    have e : ((x : ℂ) + ηp * I).im = ηp := by simp
    rw [e] at h
    calc ‖sumKer ((x : ℂ) + ηp * I)‖ = ‖(sumKer ((x : ℂ) + ηp * I) + 1) - 1‖ := by ring_nf
      _ ≤ ‖sumKer ((x : ℂ) + ηp * I) + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Kp := by rw [norm_one, hKp]; linarith
  have hkm : ∀ x : ℝ, ‖sumKer ((x : ℂ) + (-ηm : ℝ) * I)‖ ≤ Km := fun x ↦ by
    have h := norm_sumKer_le_of_im_neg (x := (x : ℂ) + (-ηm : ℝ) * I) (by simpa using hm)
    have e : ((x : ℂ) + (-ηm : ℝ) * I).im = -ηm := by simp
    rw [e, show -(2 * π * -ηm) = 2 * π * ηm by ring] at h
    exact h
  -- the horizontal integrals
  have hHp := sumPath_tendsto_Ioi (g := g) (c := ηp) (M := C * Kp)
    (fun x hx ↦ (hfc _ (by simpa using hx) (by simp [abs_of_pos hp, hp'])).mul
      (continuousAt_sumKer (ne_int_of_im_ne (by simp [hp.ne']))))
    (fun x hx ↦ by
      rw [hg, norm_mul, mul_div_right_comm]
      have := hb' ((x : ℂ) + ηp * I) (by simpa using hx) (by simp [abs_of_pos hp, hp'])
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
        sub_self, add_zero] at this
      calc _ ≤ C / (1 + x ^ 2) * Kp := by gcongr; exact hkp x
        _ = _ := by ring)
  have hHm := sumPath_tendsto_Ioi (g := g) (c := -ηm) (M := C * Km)
    (fun x hx ↦ (hfc _ (by simpa using hx) (by simp [abs_of_pos hm, hm'])).mul
      (continuousAt_sumKer (ne_int_of_im_ne (by simp [hm.ne']))))
    (fun x hx ↦ by
      rw [hg, norm_mul, mul_div_right_comm]
      have := hb' ((x : ℂ) + (-ηm : ℝ) * I) (by simpa using hx) (by simp [abs_of_pos hm, hm'])
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
        sub_self, add_zero] at this
      calc _ ≤ C / (1 + x ^ 2) * Km := by gcongr; exact hkm x
        _ = _ := by ring)
  have hF := fun c : ℝ ↦ fun hc : |c| ≤ η ↦ sumPath_tendsto_Ioi (g := f) (c := c) (M := C)
    (fun x hx ↦ hfc _ (by simpa using hx) (by simpa using hc))
    (fun x hx ↦ by
      have := hb' ((x : ℂ) + c * I) (by simpa using hx) (by simpa using hc)
      simpa using this)
  -- the right vertical sides
  have hVg := sumPath_tendsto_vert (g := g) (y₀ := -ηm) (y₁ := ηp) (M := C) fun J y hy ↦ by
    have hy' : |y| ≤ η := by
      rw [uIoc_of_le (by linarith)] at hy
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [hg, norm_mul]
    have h1 := hb' ((((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) (by simp)
      (by simpa using hy')
    have h2 := norm_sumKer_le_one_of_re_half (k := J) (x := (((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)
      (by simp)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero] at h1
    calc _ ≤ C / (1 + ((J : ℝ) + 1 / 2) ^ 2) * 1 := by gcongr
      _ = _ := mul_one _
  have hVf := sumPath_tendsto_vert (g := f) (y₀ := η₀) (y₁ := ηp) (M := C) fun J y hy ↦ by
    have hy' : |y| ≤ η := by
      have h0' := abs_le.1 h0
      rcases le_total η₀ ηp with h | h
      · rw [uIoc_of_le h] at hy
        exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rw [uIoc_of_ge h] at hy
        exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := hb' ((((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) (by simp)
      (by simpa using hy')
    simpa using h1
  -- the finite identities
  have hfin : ∀ J : ℕ, ∑ j ∈ Finset.range J, f ((j : ℂ) + 1) =
      rectInt g (1 / 2) (J + 1 / 2) (-ηm) ηp := fun J ↦
    sumPath_sum_eq_rectInt hU hf hm hp J fun x h1 _ h3 h4 ↦
      hS x h1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have hcauchy : ∀ J : ℕ, rectInt f (1 / 2) (J + 1 / 2) η₀ ηp = 0 := fun J ↦
    rectInt_eq_zero fun x hx hy ↦ by
      have hJ : (1 / 2 : ℝ) ≤ J + 1 / 2 := by linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
      rw [uIcc_of_le hJ] at hx
      have hy' : |x.im| ≤ η := by
        have h0' := abs_le.1 h0
        rcases le_total η₀ ηp with h | h
        · rw [uIcc_of_le h] at hy
          exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rw [uIcc_of_ge h] at hy
          exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hf.differentiableAt (hU.mem_nhds (hS x hx.1 hy'))
  -- the limits
  set Bm := ∫ x : ℝ in Ioi (1 / 2 : ℝ), g (x + (-ηm : ℝ) * I)
  set Tp := ∫ x : ℝ in Ioi (1 / 2 : ℝ), g (x + ηp * I)
  set Lg := ∫ y : ℝ in (-ηm)..ηp, g (((1 / 2 : ℝ) : ℂ) + y * I)
  set F0 := ∫ x : ℝ in Ioi (1 / 2 : ℝ), f (x + η₀ * I)
  set Fp := ∫ x : ℝ in Ioi (1 / 2 : ℝ), f (x + ηp * I)
  set Lf := ∫ y : ℝ in η₀..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I)
  have hsum : HasSum (fun j : ℕ ↦ f ((j : ℂ) + 1)) (Bm - Tp - I * Lg) := by
    have hsn : Summable fun j : ℕ ↦ ‖f ((j : ℂ) + 1)‖ := by
      have hs2 : Summable fun j : ℕ ↦ C * (1 / ((j : ℝ) + 1) ^ 2) := by
        have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
        push_cast at this
        exact this.mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hs2
      have h1 := hb' ((j : ℂ) + 1)
        (by simp only [add_re, natCast_re, one_re]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
        (by simp [hη.le])
      have e : ((j : ℂ) + 1).re = (j : ℝ) + 1 := by simp
      rw [e] at h1
      refine h1.trans ?_
      have hj : (0 : ℝ) ≤ j := j.cast_nonneg
      rw [mul_one_div]
      gcongr
      nlinarith
    refine (hasSum_iff_tendsto_nat_of_summable_norm hsn).2 ?_
    have e : (fun J : ℕ ↦ ∑ j ∈ Finset.range J, f ((j : ℂ) + 1)) = fun J : ℕ ↦
        (∫ x : ℝ in (1 / 2 : ℝ)..(J + 1 / 2), g (x + (-ηm : ℝ) * I)) -
        (∫ x : ℝ in (1 / 2 : ℝ)..(J + 1 / 2), g (x + ηp * I)) +
        I * (∫ y : ℝ in (-ηm)..ηp, g ((((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I)) - I * Lg := by
      funext J; rw [hfin J, rectInt]
    rw [e]
    have := ((hHm.2.sub hHp.2).add (hVg.const_mul I)).sub_const (I * Lg)
    simpa using this
  have hshift : I * (∫ y : ℝ in (0 : ℝ)..η₀, f (((1 / 2 : ℝ) : ℂ) + y * I)) + F0 =
      I * (∫ y : ℝ in (0 : ℝ)..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I)) + Fp := by
    have hlim : Tendsto (fun J : ℕ ↦ rectInt f (1 / 2) (J + 1 / 2) η₀ ηp) atTop
        (𝓝 (F0 - Fp + I * 0 - I * Lf)) := by
      have := (((hF η₀ h0).2.sub (hF ηp (by rw [abs_of_pos hp]; exact hp')).2).add
        (hVf.const_mul I)).sub_const (I * Lf)
      refine this.congr fun J ↦ ?_
      rw [rectInt]
    have hz : F0 - Fp + I * 0 - I * Lf = 0 :=
      tendsto_nhds_unique hlim (by simp_rw [hcauchy]; exact tendsto_const_nhds)
    have hcont : ∀ a b : ℝ, |a| ≤ η → |b| ≤ η →
        IntervalIntegrable (fun y : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) + y * I)) volume a b :=
      fun a b ha hb ↦ intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s hs ↦ by
        have hs' : |s| ≤ η := by
          have := abs_le.1 ha; have := abs_le.1 hb
          rcases le_total a b with h | h
          · rw [uIcc_of_le h] at hs; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
          · rw [uIcc_of_ge h] at hs; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact hfc _ (by simp) (by simpa using hs')
    have hadd := integral_add_adjacent_intervals
      (hcont 0 η₀ (by simp [hη.le]) h0) (hcont η₀ ηp h0 (by rw [abs_of_pos hp]; exact hp'))
    rw [← hadd]
    linear_combination hz
  -- assemble
  have e1 : sumPath_int (fun x ↦ f x * sumPath_kerM x) (-ηm) =
      I * (∫ y : ℝ in (0 : ℝ)..(-ηm), g (((1 / 2 : ℝ) : ℂ) + y * I)) + Bm := by
    rw [sumPath_int]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [hg]
      rw [sumPath_kerM_eq (sumPath_exp_ne_one_of_re (by simp))]
    · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [hg]
      rw [sumPath_kerM_eq (sumPath_exp_ne_one_of_im (by simp [hm.ne']))]
  have e2 : sumPath_int (fun x ↦ f x * sumPath_kerP x) ηp =
      -(I * (∫ y : ℝ in (0 : ℝ)..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I))) -
        I * (∫ y : ℝ in (0 : ℝ)..ηp, g (((1 / 2 : ℝ) : ℂ) + y * I)) - Fp - Tp := by
    have hcf : IntervalIntegrable (fun y : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) + y * I)) volume 0 ηp :=
      intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s hs ↦ by
        rw [uIcc_of_le hp.le] at hs
        exact hfc _ (by simp) (by simp [abs_of_nonneg hs.1]; linarith [hs.2])
    have hcg : IntervalIntegrable (fun y : ℝ ↦ g (((1 / 2 : ℝ) : ℂ) + y * I)) volume 0 ηp :=
      intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s hs ↦ by
        rw [uIcc_of_le hp.le] at hs
        exact (hfc _ (by simp) (by simp [abs_of_nonneg hs.1]; linarith [hs.2])).mul
          (continuousAt_sumKer (ne_int_of_re_half (k := 0) (by simp)))
    have hif : IntegrableOn (fun x : ℝ ↦ f (x + ηp * I)) (Ioi (1 / 2)) :=
      (hF ηp (by rw [abs_of_pos hp]; exact hp')).1
    have h1 : (∫ y : ℝ in (0 : ℝ)..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I) *
        sumPath_kerP (((1 / 2 : ℝ) : ℂ) + y * I)) =
        -(∫ y : ℝ in (0 : ℝ)..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I)) -
          ∫ y : ℝ in (0 : ℝ)..ηp, g (((1 / 2 : ℝ) : ℂ) + y * I) := by
      have : (∫ y : ℝ in (0 : ℝ)..ηp, f (((1 / 2 : ℝ) : ℂ) + y * I) *
          sumPath_kerP (((1 / 2 : ℝ) : ℂ) + y * I)) = ∫ y : ℝ in (0 : ℝ)..ηp,
            (-f (((1 / 2 : ℝ) : ℂ) + y * I) - g (((1 / 2 : ℝ) : ℂ) + y * I)) := by
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp only [hg]
        rw [sumPath_kerP_eq (sumPath_exp_ne_one_of_re (by simp))]; ring
      rw [this, intervalIntegral.integral_sub ?_ hcg, intervalIntegral.integral_neg]
      exact hcf.neg
    have h2 : (∫ x : ℝ in Ioi (1 / 2 : ℝ), f (x + ηp * I) * sumPath_kerP (x + ηp * I)) =
        -Fp - Tp := by
      have : (∫ x : ℝ in Ioi (1 / 2 : ℝ), f (x + ηp * I) * sumPath_kerP (x + ηp * I)) =
          ∫ x : ℝ in Ioi (1 / 2 : ℝ), (-f (x + ηp * I) - g (x + ηp * I)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        simp only [hg]
        rw [sumPath_kerP_eq (sumPath_exp_ne_one_of_im (by simp [hp.ne']))]; ring
      rw [this, MeasureTheory.integral_sub ?_ hHp.1, MeasureTheory.integral_neg]
      exact hif.neg
    rw [sumPath_int, h1, h2]; ring
  have hcg2 : ∀ a b : ℝ, -ηm ≤ a → a ≤ ηp → -ηm ≤ b → b ≤ ηp →
      IntervalIntegrable (fun y : ℝ ↦ g (((1 / 2 : ℝ) : ℂ) + y * I)) volume a b :=
    fun a b ha ha' hb hb' ↦ intervalIntegrable_comp_of_continuousAt (by fun_prop) fun s hs ↦ by
      have hs' : |s| ≤ η := by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at hs; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        · rw [uIcc_of_ge h] at hs; exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (hfc _ (by simp) (by simpa using hs')).mul
        (continuousAt_sumKer (ne_int_of_re_half (k := 0) (by simp)))
  have hLg : Lg = (∫ y : ℝ in (-ηm)..0, g (((1 / 2 : ℝ) : ℂ) + y * I)) +
      ∫ y : ℝ in (0 : ℝ)..ηp, g (((1 / 2 : ℝ) : ℂ) + y * I) :=
    (integral_add_adjacent_intervals (hcg2 _ _ le_rfl (by linarith) (by linarith) hp.le)
      (hcg2 _ _ (by linarith) hp.le (by linarith) le_rfl)).symm
  have hsymm : (∫ y : ℝ in (0 : ℝ)..(-ηm), g (((1 / 2 : ℝ) : ℂ) + y * I)) =
      -∫ y : ℝ in (-ηm)..0, g (((1 / 2 : ℝ) : ℂ) + y * I) := intervalIntegral.integral_symm _ _
  have htot : sumPath_int f η₀ + sumPath_int (fun x ↦ f x * sumPath_kerP x) ηp +
      sumPath_int (fun x ↦ f x * sumPath_kerM x) (-ηm) = Bm - Tp - I * Lg := by
    rw [e1, e2, hsymm, hLg, sumPath_int]
    linear_combination hshift
  rw [htot]; exact hsum

end QSeries.Analytic
