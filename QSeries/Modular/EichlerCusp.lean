module

public import QSeries.Modular.EichlerCont
import Mathlib.Tactic

/-!
# The period relation of a weight-3/2 theta vector from a real cusp

Let `h` satisfy `EichlerHyp h ρ` and `eichlerQ h k a u = k·∫_a^{a+i∞} h(w)(w + u)^{−1/2} dw`.
For `a, u ∈ ℍ`, `eichler_above_gen` gives `Q(a, u) = c(u)·ρ·Q(−1/a, −1/u) + N(u)`.

* `eichler_above_cusp`: the same at a real point `a = x₀ ≠ 0`, if `h` is bounded on the
  segment `x₀ + i(0, 1]` and in the sector `|Re w − y₀| ≤ Im w ≤ 1` at `y₀ = −1/x₀`:
  `Q(x₀, u) = c(u)·ρ·Q(−1/x₀, −1/u) + N(u)`. The proof lets `a = x₀ + iη → x₀`; then
  `−1/a → −1/x₀` inside the sector, with `|Re(−1/a) + 1/x₀| = (η/|x₀|)·Im(−1/a)`;
* `eichlerC_mul_neg_inv_up`: `c(u)·c(−1/u) = 1` above the axis;
* `eichlerN_above_law`: for `ρ² = 1` the period integral satisfies `N(u) = −c(u)·ρ·N(−1/u)`
  above the axis.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric ComplexConjugate
open scoped Real

noncomputable section

namespace QSeries.Modular

variable {d : ℕ} {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}

theorem cusp_inv_im {x₀ η : ℝ} : (-1 / ((x₀ : ℂ) + I * η)).im = η / (x₀ ^ 2 + η ^ 2) := by
  rw [div_im]
  simp [normSq_apply]
  ring

theorem cusp_inv_re {x₀ η : ℝ} : (-1 / ((x₀ : ℂ) + I * η)).re = -x₀ / (x₀ ^ 2 + η ^ 2) := by
  rw [div_re]
  simp [normSq_apply]
  ring

theorem cusp_inv_re_sub {x₀ η : ℝ} (hx : x₀ ≠ 0) :
    (-1 / ((x₀ : ℂ) + I * η)).re - (-1 / x₀) = η ^ 2 / (x₀ * (x₀ ^ 2 + η ^ 2)) := by
  rw [cusp_inv_re]
  have : 0 < x₀ ^ 2 + η ^ 2 := by positivity
  field_simp
  ring

/-- **The period relation from a real cusp.** -/
theorem eichler_above_cusp (hyp : EichlerHyp h ρ) (k : ℂ) {x₀ : ℝ} (hx : x₀ ≠ 0) {u : ℂ}
    (hu : 0 < u.im) {B₁ B₂ : ℝ} (hB₁ : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖h (x₀ + I * s)‖ ≤ B₁)
    (hB₂ : ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → |w.re - (-1 / x₀)| ≤ w.im → ‖h w‖ ≤ B₂) :
    eichlerQ h k x₀ u = eichlerC u • ρ.mulVec (eichlerQ h k ((-1 / x₀ : ℝ) : ℂ) (-1 / u)) +
      eichlerN h k u I := by
  set y₀ : ℝ := -1 / x₀ with hy₀
  have hu' : 0 < (-1 / u).im := im_neg_one_div_pos hu
  set b : ℝ → ℂ := fun η ↦ -1 / ((x₀ : ℂ) + I * η) with hb
  have hx2 : 0 < x₀ ^ 2 := by positivity
  have hax : 0 < |x₀| := abs_pos.2 hx
  -- the vertical limit on the left
  have hL := tendsto_eichlerQ_vert hyp k hu hB₁
  -- the identity for `η > 0`
  have hid : ∀ η : ℝ, 0 < η → eichlerQ h k (x₀ + I * η) u =
      eichlerC u • ρ.mulVec (eichlerQ h k (b η) (-1 / u)) + eichlerN h k u I := fun η hη ↦
    eichler_above_gen hyp k (by simpa using hη) hu
  -- the limit of `Q(b η)`
  have hB₂v : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖h (y₀ + I * s)‖ ≤ B₂ := fun s hs hs1 ↦
    hB₂ _ (by simpa using hs) (by simpa using hs1) (by simp [hs.le])
  have hV := tendsto_eichlerQ_vert hyp k hu' hB₂v
  have him : Tendsto (fun η : ℝ ↦ (b η).im) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun η : ℝ ↦ η / (x₀ ^ 2 + η ^ 2)) 0 :=
        (continuous_id.continuousAt).div (by fun_prop) (by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            pow_eq_zero_iff]; exact hx)
      have : (fun η : ℝ ↦ (b η).im) = fun η ↦ η / (x₀ ^ 2 + η ^ 2) := by
        funext η; exact cusp_inv_im
      rw [this]
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      change 0 < (b η).im
      rw [hb, cusp_inv_im]; positivity
  have hV' := hV.comp him
  have hre : ∀ η : ℝ, |(b η).re - y₀| = η / |x₀| * (b η).im := fun η ↦ by
    rw [hb, cusp_inv_re_sub hx, cusp_inv_im, abs_div, abs_mul, abs_of_nonneg (sq_nonneg η),
      abs_of_pos (by positivity : 0 < x₀ ^ 2 + η ^ 2)]
    field_simp
  set K : ℝ := ‖k‖ * ((-1 / u).im ^ (-(1 / 2 : ℝ)) * B₂) with hK
  have hdiff : Tendsto (fun η : ℝ ↦ eichlerQ h k (b η) (-1 / u) -
      eichlerQ h k (y₀ + I * (b η).im) (-1 / u)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun η : ℝ ↦ |(b η).re - y₀| * K) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun η : ℝ ↦ η / |x₀| * (η / (x₀ ^ 2 + η ^ 2)) * K) (𝓝 0) (𝓝 0) := by
        have : Continuous (fun η : ℝ ↦ η / |x₀| * (η / (x₀ ^ 2 + η ^ 2)) * K) := by
          refine Continuous.mul (Continuous.mul (by fun_prop) ?_) continuous_const
          exact continuous_id.div (by fun_prop) fun η ↦ by positivity
        simpa using this.tendsto 0
      refine (hc.mono_left nhdsWithin_le_nhds).congr fun η ↦ ?_
      rw [hre, hb, cusp_inv_im]
    refine squeeze_zero_norm' ?_ hlim
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < min |x₀| (x₀ ^ 2) := by
      have : (0 : ℝ) < min |x₀| (x₀ ^ 2) := lt_min hax hx2
      exact nhdsWithin_le_nhds (Iio_mem_nhds this)
    filter_upwards [self_mem_nhdsWithin, hev] with η (hη : 0 < η) hη2
    have hbim : (b η).im = η / (x₀ ^ 2 + η ^ 2) := by rw [hb, cusp_inv_im]
    have hbpos : 0 < (b η).im := by rw [hbim]; positivity
    have hb1 : (b η).im ≤ 1 := by
      rw [hbim, div_le_one (by positivity)]
      nlinarith [min_le_right |x₀| (x₀ ^ 2), sq_nonneg η]
    have hsec : |(b η).re - y₀| ≤ (b η).im := by
      rw [hre]
      have : η / |x₀| ≤ 1 := by
        rw [div_le_one hax]; exact (hη2.trans_le (min_le_left _ _)).le
      calc η / |x₀| * (b η).im ≤ 1 * (b η).im := mul_le_mul_of_nonneg_right this hbpos.le
        _ = (b η).im := one_mul _
    exact norm_eichlerQ_sub_le hyp k hu' hB₂ hbpos hb1 hsec
  have hR : Tendsto (fun η : ℝ ↦ eichlerQ h k (b η) (-1 / u)) (𝓝[>] 0)
      (𝓝 (eichlerQ h k y₀ (-1 / u))) := by
    have := hdiff.add hV'
    simpa using this
  have hR' : Tendsto (fun η : ℝ ↦ eichlerC u • ρ.mulVec (eichlerQ h k (b η) (-1 / u)) +
      eichlerN h k u I) (𝓝[>] 0)
      (𝓝 (eichlerC u • ρ.mulVec (eichlerQ h k y₀ (-1 / u)) + eichlerN h k u I)) := by
    have hcont : Continuous (fun v : Fin d → ℂ ↦ eichlerC u • ρ.mulVec v + eichlerN h k u I) :=
      by fun_prop
    exact (hcont.tendsto _).comp hR
  have hL' : Tendsto (fun η : ℝ ↦ eichlerC u • ρ.mulVec (eichlerQ h k (b η) (-1 / u)) +
      eichlerN h k u I) (𝓝[>] 0) (𝓝 (eichlerQ h k x₀ u)) :=
    hL.congr' (eventually_nhdsWithin_of_forall fun η hη ↦ hid η hη)
  exact tendsto_nhds_unique hL' hR'

/-- `c(u)·c(−1/u) = 1` above the axis. -/
theorem eichlerC_mul_neg_inv_up {u : ℂ} (hu : 0 < u.im) : eichlerC u * eichlerC (-1 / u) = 1 := by
  have hτ : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hτ' : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ)
  have hdiv : -1 / u = -u⁻¹ := by rw [neg_div, one_div]
  have hpi : arg u ≠ π := fun h' ↦ by linarith [(arg_eq_pi_iff.mp h').2]
  have hinv : (u⁻¹).im < 0 := by
    rw [inv_im, neg_div, neg_lt_zero]
    exact div_pos hu (normSq_pos.mpr hτ)
  have ha : arg (-u⁻¹) + arg u = π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg hinv, arg_inv]
    simp only [hpi, ↓reduceIte]
    ring
  rw [hdiv]
  simp only [eichlerC, cpow_def_of_ne_zero hτ, cpow_def_of_ne_zero hτ', log, norm_neg, norm_inv]
  rw [Real.log_inv]
  simp only [← exp_add]
  have : ((arg (-u⁻¹) : ℝ) : ℂ) = π - arg u := by rw [← ha]; push_cast; ring
  convert exp_zero using 2
  rw [this]
  push_cast
  ring

/-- **The period relation of `N`** above the axis: `N(u) = −c(u)·ρ·N(−1/u)` (for `ρ² = 1`). -/
theorem eichlerN_above_law (hyp : EichlerHyp h ρ) (hρ : ρ * ρ = 1) (k : ℂ) {u : ℂ}
    (hu : 0 < u.im) :
    eichlerN h k u I = -(eichlerC u • ρ.mulVec (eichlerN h k (-1 / u) I)) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have h1 := eichler_above hyp k hu
  have h2 := eichler_above hyp k (im_neg_one_div_pos hu)
  rw [show -1 / (-1 / u) = u by field_simp] at h2
  rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hρ, Matrix.one_mulVec,
    smul_add, smul_smul, eichlerC_mul_neg_inv_up hu, one_smul] at h1
  have h3 : eichlerN h k u I + eichlerC u • ρ.mulVec (eichlerN h k (-1 / u) I) = 0 := by
    have := congrArg (fun v ↦ v - eichlerQ h k (-conj u) u) h1
    simp only [sub_self] at this
    rw [this]; abel
  exact eq_neg_of_add_eq_zero_left h3

end QSeries.Modular

end
