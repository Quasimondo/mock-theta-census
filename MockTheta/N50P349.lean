module

public import QSeries.Analytic.RectSum
import Mathlib.Tactic

/-!
# v257 Lemma P349: the Abel–Plana form with base point `−½`

For a real `c` let `Γ(c)` be the path from `−½` up (or down) the vertical segment to `−½ + ic` and
then along the horizontal ray `−½ + ic + x`, `x ≥ 0` (the paths of v257 §4). With the kernels
`k₊(κ) = 1/(e^{−2πiκ} − 1)` and `k₋(κ) = 1/(e^{2πiκ} − 1)`:

  `Σ_{k≥0} f(k) = ∫_{Γ(h)} f + ∫_{Γ(η)} f·k₊ + ∫_{Γ(−η)} f·k₋`

for `f` holomorphic on a neighbourhood of the half-strip `{Re κ ≥ −½, |Im κ| ≤ M}`, `0 < η ≤ M`,
`|h| ≤ M`, with `sup_{|y| ≤ M} |f(−½ + x + iy)| ≤ B(x)`, `B` integrable on `(0, ∞)` and
`B → 0` (`n50_lemmaP349`). The finite form is `QSeries.Analytic.sum_eq_shifted_contour`
(base point `½`, applied to `f(· − 1)`); the right-hand sides converge as the right edge
`Re κ = J − ½` goes to infinity.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace MockTheta.N50

open QSeries.Analytic

/-- `∫_{Γ(c)} g = i∫_0^c g(−½ + iy) dy + ∫_0^∞ g(−½ + x + ic) dx`. -/
def n50_p349_path (g : ℂ → ℂ) (c : ℝ) : ℂ :=
  I * (∫ y in (0 : ℝ)..c, g (((-1 / 2 : ℝ) : ℂ) + y * I)) +
    ∫ x in Ioi (0 : ℝ), g (((-1 / 2 + x : ℝ) : ℂ) + c * I)

/-- `k₊(κ) = 1/(e^{−2πiκ} − 1)`. -/
def n50_p349_kp (κ : ℂ) : ℂ := (cexp (-(2 * π * I * κ)) - 1)⁻¹

/-- `k₋(κ) = 1/(e^{2πiκ} − 1)`. -/
def n50_p349_km (κ : ℂ) : ℂ := (cexp (2 * π * I * κ) - 1)⁻¹

lemma n50_p349_km_eq : n50_p349_km = sumKer := rfl

lemma n50_p349_kp_eq {κ : ℂ} (h : cexp (2 * π * I * κ) ≠ 1) :
    n50_p349_kp κ = -(sumKer κ + 1) := by
  have h1 : cexp (2 * π * I * κ) - 1 ≠ 0 := sub_ne_zero.2 h
  have he : cexp (-(2 * π * I * κ)) * cexp (2 * π * I * κ) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : cexp (-(2 * π * I * κ)) - 1 ≠ 0 := fun h0 ↦ h (by
    have : cexp (-(2 * π * I * κ)) = 1 := sub_eq_zero.1 h0
    rw [this, one_mul] at he; exact he)
  rw [n50_p349_kp, sumKer]
  field_simp
  linear_combination he

lemma n50_p349_shift (F : ℂ → ℂ) (c J : ℝ) :
    ∫ x in (1 / 2 : ℝ)..(J + 1 / 2), F ((x : ℂ) + c * I - 1) =
      ∫ x in (0 : ℝ)..J, F (((-1 / 2 + x : ℝ) : ℂ) + c * I) := by
  have := intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ F ((x : ℂ) + c * I - 1))
    (1 / 2 : ℝ) (a := 0) (b := J)
  rw [zero_add] at this
  rw [← this]
  congr 1; funext x; congr 1; push_cast; ring

/-- **The finite form** with base point `−½` and right edge `Re κ = J − ½`. -/
theorem n50_p349_finite {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {η M h : ℝ} (hη : 0 < η) (hηM : η ≤ M) (hhM : |h| ≤ M)
    (hR : ∀ x : ℂ, -1 / 2 ≤ x.re → |x.im| ≤ M → x ∈ U) (J : ℕ) :
    ∑ k ∈ Finset.range J, f k =
      (∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + h * I)) +
        I * (∫ y in (0 : ℝ)..h, f (((-1 / 2 : ℝ) : ℂ) + y * I)) +
      ((∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + (-η : ℝ) * I) *
          sumKer (((-1 / 2 + x : ℝ) : ℂ) + (-η : ℝ) * I)) -
        (∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + η * I) *
          (sumKer (((-1 / 2 + x : ℝ) : ℂ) + η * I) + 1)) +
        I * (∫ y in (-η)..η, f (((-1 / 2 + J : ℝ) : ℂ) + y * I) *
          sumKer (((-1 / 2 + J : ℝ) : ℂ) + y * I)) -
        I * (∫ y in (-η)..0, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((-1 / 2 : ℝ) : ℂ) + y * I)) -
        I * (∫ y in (0 : ℝ)..η, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
          (sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) + 1)) +
        I * (∫ y in h..η, f (((-1 / 2 + J : ℝ) : ℂ) + y * I))) := by
  have hU' : IsOpen {w : ℂ | w - 1 ∈ U} := hU.preimage (continuous_sub_right 1)
  have hg : DifferentiableOn ℂ (fun w ↦ f (w - 1)) {w : ℂ | w - 1 ∈ U} :=
    hf.comp (differentiableOn_id.sub_const 1) (fun w hw ↦ hw)
  have key := sum_eq_shifted_contour hU' hg hη J hηM hhM
    (fun x h1 h2 h3 ↦ hR (x - 1) (by simp; linarith) (by simpa using h3))
  simp only [add_sub_cancel_right] at key
  have hA : ∀ c : ℝ, ∫ x in (1 / 2 : ℝ)..((J : ℝ) + 1 / 2), f ((x : ℂ) + c * I - 1) =
      ∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + c * I) :=
    fun c ↦ n50_p349_shift f c J
  have hB : ∀ c : ℝ, ∫ x in (1 / 2 : ℝ)..((J : ℝ) + 1 / 2),
      f ((x : ℂ) + c * I - 1) * sumKer ((x : ℂ) + c * I) =
      ∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + c * I) *
        sumKer (((-1 / 2 + x : ℝ) : ℂ) + c * I) := by
    intro c
    have := n50_p349_shift (fun z ↦ f z * sumKer (z + 1)) c J
    simp only [sub_add_cancel] at this
    rw [this]; congr 1; funext x; rw [sumKer_add_one]
  have hC : ∀ c : ℝ, ∫ x in (1 / 2 : ℝ)..((J : ℝ) + 1 / 2),
      f ((x : ℂ) + c * I - 1) * (sumKer ((x : ℂ) + c * I) + 1) =
      ∫ x in (0 : ℝ)..J, f (((-1 / 2 + x : ℝ) : ℂ) + c * I) *
        (sumKer (((-1 / 2 + x : ℝ) : ℂ) + c * I) + 1) := by
    intro c
    have := n50_p349_shift (fun z ↦ f z * (sumKer (z + 1) + 1)) c J
    simp only [sub_add_cancel] at this
    rw [this]; congr 1; funext x; rw [sumKer_add_one]
  have hv1 : ∀ y : ℝ, ((1 / 2 : ℝ) : ℂ) + y * I - 1 = ((-1 / 2 : ℝ) : ℂ) + y * I :=
    fun y ↦ by push_cast; ring
  have hv2 : ∀ y : ℝ, sumKer (((1 / 2 : ℝ) : ℂ) + y * I) = sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) :=
    fun y ↦ by rw [← sumKer_add_one (((-1 / 2 : ℝ) : ℂ) + y * I)]; congr 1; push_cast; ring
  have hr1 : ∀ y : ℝ, (((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I - 1 = ((-1 / 2 + J : ℝ) : ℂ) + y * I :=
    fun y ↦ by push_cast; ring
  have hr2 : ∀ y : ℝ, sumKer ((((J : ℝ) + 1 / 2 : ℝ) : ℂ) + y * I) =
      sumKer (((-1 / 2 + J : ℝ) : ℂ) + y * I) :=
    fun y ↦ by rw [← sumKer_add_one (((-1 / 2 + J : ℝ) : ℂ) + y * I)]; congr 1; push_cast; ring
  simp only [hA, hB, hC, hv1, hv2, hr1, hr2] at key
  exact key

lemma n50_p349_integrable {f : ℂ → ℂ} {k : ℂ → ℂ} {c C : ℝ} {B : ℝ → ℝ}
    (hc : ∀ x : ℝ, 0 ≤ x → ContinuousAt (fun z ↦ f z * k z) (((-1 / 2 + x : ℝ) : ℂ) + c * I))
    (hb : ∀ x : ℝ, 0 ≤ x → ‖f (((-1 / 2 + x : ℝ) : ℂ) + c * I)‖ ≤ B x)
    (hk : ∀ x : ℝ, ‖k (((-1 / 2 + x : ℝ) : ℂ) + c * I)‖ ≤ C)
    (hBi : IntegrableOn B (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ f (((-1 / 2 + x : ℝ) : ℂ) + c * I) *
      k (((-1 / 2 + x : ℝ) : ℂ) + c * I)) (Ioi 0) := by
  refine Integrable.mono' (hBi.const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    have h1 : ContinuousAt (fun x : ℝ ↦ ((-1 / 2 + x : ℝ) : ℂ) + c * I) x := by fun_prop
    exact (ContinuousAt.comp (g := fun z ↦ f z * k z)
      (f := fun x : ℝ ↦ ((-1 / 2 + x : ℝ) : ℂ) + c * I) (x := x) (hc x (le_of_lt hx))
      h1).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    rw [norm_mul]
    calc ‖f (((-1 / 2 + x : ℝ) : ℂ) + c * I)‖ * ‖k (((-1 / 2 + x : ℝ) : ℂ) + c * I)‖
        ≤ B x * C := mul_le_mul (hb x (le_of_lt hx)) (hk x) (norm_nonneg _)
          ((norm_nonneg _).trans (hb x (le_of_lt hx)))
      _ = C * B x := mul_comm _ _

/-- **v257 Lemma P349** (the Abel–Plana form with base point `−½`). Let `f` be holomorphic on an
open set containing the half-strip `{Re κ ≥ −½, |Im κ| ≤ M}`, with
`|f(−½ + x + iy)| ≤ B(x)` for `x ≥ 0`, `|y| ≤ M`, where `B` is integrable on `(0, ∞)` and tends
to `0`. Then for `0 < η ≤ M` and `|h| ≤ M`:
`Σ_{k≥0} f(k) = ∫_{Γ(h)} f + ∫_{Γ(η)} f/(e^{−2πiκ} − 1) + ∫_{Γ(−η)} f/(e^{2πiκ} − 1)`.

[formalises: v257 Lemma P349]

Scope: the paths are those used in v257 §4–5: `Γ(c)` runs from `−½` along the vertical segment
to `−½ + ic` and then along the horizontal ray (`n50_p349_path`), with `Γ₀ = Γ(h)` and
`Γ_± = Γ(±η)` at symmetric heights, instead of arbitrary eventually horizontal paths in the
upper and lower half of the strip `−Y₂ ≤ Im κ ≤ Y₁` (here `Y₁ = Y₂ = M`); the sum is the limit
of the partial sums. The sup-bound is a majorant `B(x)` of `sup_{|y| ≤ M} |f(−½ + x + iy)|`. -/
theorem n50_lemmaP349 {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {η M h : ℝ} (hη : 0 < η) (hηM : η ≤ M) (hhM : |h| ≤ M)
    (hR : ∀ x : ℂ, -1 / 2 ≤ x.re → |x.im| ≤ M → x ∈ U) {B : ℝ → ℝ}
    (hB : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, |y| ≤ M → ‖f (((-1 / 2 + x : ℝ) : ℂ) + y * I)‖ ≤ B x)
    (hBi : IntegrableOn B (Ioi 0)) (hB0 : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop
      (𝓝 (n50_p349_path f h + n50_p349_path (fun κ ↦ f κ * n50_p349_kp κ) η +
        n50_p349_path (fun κ ↦ f κ * n50_p349_km κ) (-η))) := by
  have hcf : ∀ p : ℂ, -1 / 2 ≤ p.re → |p.im| ≤ M → ContinuousAt f p :=
    fun p h1 h2 ↦ (hf.differentiableAt (hU.mem_nhds (hR p h1 h2))).continuousAt
  have hre : ∀ x : ℝ, 0 ≤ x → ∀ c : ℝ, -1 / 2 ≤ ((((-1 / 2 + x : ℝ) : ℂ) + c * I)).re :=
    fun x hx c ↦ by simp; linarith
  have him : ∀ x c : ℝ, ((((-1 / 2 + x : ℝ) : ℂ) + c * I)).im = c := fun x c ↦ by simp
  have hηa : |η| ≤ M := by rw [abs_of_pos hη]; exact hηM
  have hηa' : |-η| ≤ M := by rw [abs_neg]; exact hηa
  have hpos : 0 < Real.exp (2 * π * η) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]; positivity
  set C := 1 / (Real.exp (2 * π * η) - 1) with hCdef
  -- the three horizontal integrands
  have i0 := n50_p349_integrable (f := f) (k := fun _ ↦ (1 : ℂ)) (c := h) (C := 1)
    (fun x hx ↦ (hcf _ (hre x hx h) (by rw [him]; exact hhM)).mul continuousAt_const)
    (fun x hx ↦ hB x hx h hhM) (fun x ↦ by simp) hBi
  simp only [mul_one] at i0
  have im := n50_p349_integrable (f := f) (k := sumKer) (c := -η) (C := C)
    (fun x hx ↦ (hcf _ (hre x hx _) (by rw [him]; exact hηa')).mul
      (continuousAt_sumKer (ne_int_of_im_ne (by rw [him]; linarith))))
    (fun x hx ↦ hB x hx _ hηa')
    (fun x ↦ by
      refine (norm_sumKer_le_of_im_neg (by rw [him]; linarith)).trans (le_of_eq ?_)
      rw [him, hCdef, show -(2 * π * -η) = 2 * π * η by ring]) hBi
  have ip := n50_p349_integrable (f := f) (k := fun z ↦ sumKer z + 1) (c := η) (C := C)
    (fun x hx ↦ (hcf _ (hre x hx _) (by rw [him]; exact hηa)).mul
      ((continuousAt_sumKer (ne_int_of_im_ne (by rw [him]; linarith))).add continuousAt_const))
    (fun x hx ↦ hB x hx _ hηa)
    (fun x ↦ (norm_sumKer_add_one_le_of_im_pos (by rw [him]; exact hη)).trans
      (le_of_eq (by rw [him]))) hBi
  have hJ := tendsto_natCast_atTop_atTop (R := ℝ)
  have t0 := intervalIntegral_tendsto_integral_Ioi 0 i0 hJ
  have tm := intervalIntegral_tendsto_integral_Ioi 0 im hJ
  have tp := intervalIntegral_tendsto_integral_Ioi 0 ip hJ
  -- the right edge
  have hBJ : Tendsto (fun J : ℕ ↦ B J) atTop (𝓝 0) := hB0.comp hJ
  have hedge : ∀ J : ℕ, 1 ≤ J → ∀ y : ℝ, |y| ≤ M →
      ‖f (((-1 / 2 + J : ℝ) : ℂ) + y * I)‖ ≤ B J := fun J _ y hy ↦ hB J J.cast_nonneg y hy
  have r1 : Tendsto (fun J : ℕ ↦ I * ∫ y in (-η)..η, f (((-1 / 2 + J : ℝ) : ℂ) + y * I) *
      sumKer (((-1 / 2 + J : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun J : ℕ ↦ B J * |η - -η|) ?_
      (by have := hBJ.mul_const (|η - -η|); rwa [zero_mul] at this)
    refine Eventually.of_forall fun J ↦ ?_
    rw [norm_mul, norm_I, one_mul]
    refine norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy' : |y| ≤ M := by
      rw [uIoc_of_le (by linarith)] at hy
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [norm_mul]
    have hk : ‖sumKer (((-1 / 2 + J : ℝ) : ℂ) + y * I)‖ ≤ 1 :=
      norm_sumKer_le_one_of_re_half (k := (J : ℤ) - 1) (by simp; ring)
    have hfb := hB J J.cast_nonneg y hy'
    nlinarith [norm_nonneg (sumKer (((-1 / 2 + J : ℝ) : ℂ) + y * I)),
      norm_nonneg (f (((-1 / 2 + J : ℝ) : ℂ) + y * I))]
  have r2 : Tendsto (fun J : ℕ ↦ I * ∫ y in h..η, f (((-1 / 2 + J : ℝ) : ℂ) + y * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun J : ℕ ↦ B J * |η - h|) ?_
      (by have := hBJ.mul_const (|η - h|); rwa [zero_mul] at this)
    refine Eventually.of_forall fun J ↦ ?_
    rw [norm_mul, norm_I, one_mul]
    refine norm_integral_le_of_norm_le_const fun y hy ↦ hB J J.cast_nonneg y ?_
    rcases le_total h η with hh | hh
    · rw [uIoc_of_le hh] at hy
      exact abs_le.2 ⟨by linarith [hy.1, (abs_le.1 hhM).1], by linarith [hy.2]⟩
    · rw [uIoc_of_ge hh] at hy
      exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2, (abs_le.1 hhM).2]⟩
  have hfin := n50_p349_finite hU hf hη hηM hhM hR
  set c2 := I * ∫ y in (0 : ℝ)..h, f (((-1 / 2 : ℝ) : ℂ) + y * I)
  set c5 := I * ∫ y in (-η)..0, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
    sumKer (((-1 / 2 : ℝ) : ℂ) + y * I)
  set c6 := I * ∫ y in (0 : ℝ)..η, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) + 1)
  have hlim := (t0.add (tendsto_const_nhds (x := c2))).add ((((((tm.sub tp).add r1).sub
    (tendsto_const_nhds (x := c5))).sub (tendsto_const_nhds (x := c6))).add r2))
  have hlim' := hlim.congr fun J ↦ (hfin J).symm
  convert hlim' using 2
  -- the limit in the form of the three path integrals
  have hk1 : ∀ y : ℝ, f (((-1 / 2 : ℝ) : ℂ) + y * I) * n50_p349_kp (((-1 / 2 : ℝ) : ℂ) + y * I) =
      -(f (((-1 / 2 : ℝ) : ℂ) + y * I) * (sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) + 1)) := by
    intro y
    rw [n50_p349_kp_eq (exp_two_pi_I_ne_one (ne_int_of_re_half (k := -1) (by simp; norm_num)))]
    ring
  have hk2 : ∀ x : ℝ, f (((-1 / 2 + x : ℝ) : ℂ) + η * I) *
      n50_p349_kp (((-1 / 2 + x : ℝ) : ℂ) + η * I) =
      -(f (((-1 / 2 + x : ℝ) : ℂ) + η * I) * (sumKer (((-1 / 2 + x : ℝ) : ℂ) + η * I) + 1)) := by
    intro x
    rw [n50_p349_kp_eq (exp_two_pi_I_ne_one (ne_int_of_im_ne (by rw [him]; exact hη.ne')))]
    ring
  have e1 : ∫ y in (0 : ℝ)..η, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
      n50_p349_kp (((-1 / 2 : ℝ) : ℂ) + y * I) =
      -∫ y in (0 : ℝ)..η, f (((-1 / 2 : ℝ) : ℂ) + y * I) *
        (sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) + 1) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext y; exact hk1 y
  have e2 : ∫ x in Ioi (0 : ℝ), f (((-1 / 2 + x : ℝ) : ℂ) + η * I) *
      n50_p349_kp (((-1 / 2 + x : ℝ) : ℂ) + η * I) =
      -∫ x in Ioi (0 : ℝ), f (((-1 / 2 + x : ℝ) : ℂ) + η * I) *
        (sumKer (((-1 / 2 + x : ℝ) : ℂ) + η * I) + 1) := by
    rw [← MeasureTheory.integral_neg]; congr 1; funext x; exact hk2 x
  have e3 : ∫ y in (0 : ℝ)..(-η), f (((-1 / 2 : ℝ) : ℂ) + y * I) *
      n50_p349_km (((-1 / 2 : ℝ) : ℂ) + y * I) =
      -∫ y in (-η)..0, f (((-1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((-1 / 2 : ℝ) : ℂ) + y * I) := by
    rw [intervalIntegral.integral_symm]; rfl
  simp only [n50_p349_path]
  rw [e1, e2, e3, n50_p349_km_eq]
  ring

end MockTheta.N50
