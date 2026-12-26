module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# v276 Lemma P377 (1): elementary bounds on `log(1 + e^{−u·e^{iα}})`

For `|α| < π/2` (with `cot|α| = cos|α|/sin|α|`, `= 0` at `α = 0` as in the text's convention
`λ₀ = τ₀ = M₀ = 0`):
`λ_α = log(1 − e^{−(π/2)cot|α|})`, `τ_α = ½|sin α|e^{−π cot|α|}`, `M_α = 2|λ_α||sin α|/π`,
`K_α = max(1/√2, 2(log 2 − λ_α)|sin α|/π)`.

* `n77_m9_zfacts`: `1 + e^{−v e^{iα}} = 1 + r e^{−iφ}`, `r = e^{−v cos α}`, `φ = v sin α`, has
  positive real part;
* `n77_m9_re_lower_small`: `Re log(1 + e^{−u e^{iα}}) ≥ log 2 − u/√2` while `u sin α ≤ π/2`
  (the derivative bound `f′ ≥ −1/√2`);
* `n77_m9_p377_pos`: the bounds for `0 ≤ α < π/2`;
* `n77_m9_lemP377_one` (tagged): all `|α| < π/2` (complex conjugation).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

/-- `cot|α|` (`= 0` at `α = 0`). -/
def n77_m9_cotA (α : ℝ) : ℝ := Real.cos |α| / Real.sin |α|

/-- `λ_α = log(1 − e^{−(π/2)cot|α|})`. -/
def n77_m9_lamA (α : ℝ) : ℝ := Real.log (1 - Real.exp (-(π / 2 * n77_m9_cotA α)))

/-- `τ_α = ½|sin α|e^{−π cot|α|}`. -/
def n77_m9_tauA (α : ℝ) : ℝ := |Real.sin α| / 2 * Real.exp (-(π * n77_m9_cotA α))

/-- `M_α = 2|λ_α||sin α|/π`. -/
def n77_m9_MA (α : ℝ) : ℝ := 2 * |n77_m9_lamA α| * |Real.sin α| / π

/-- `K_α = max(1/√2, 2(log 2 − λ_α)|sin α|/π)`. -/
def n77_m9_KA (α : ℝ) : ℝ :=
  max (1 / √2) (2 * (Real.log 2 - n77_m9_lamA α) * |Real.sin α| / π)

lemma n77_m9_wv (α v : ℝ) : cexp (-((v : ℂ) * cexp (α * I))) =
    (Real.exp (-(v * Real.cos α)) : ℂ) * cexp (-((v * Real.sin α : ℝ) * I)) := by
  rw [show -((v : ℂ) * cexp (α * I)) = ((-(v * Real.cos α) : ℝ) : ℂ) +
      -((v * Real.sin α : ℝ) * I) by rw [Complex.exp_mul_I]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp]

/-- The shape of `1 + e^{−v e^{iα}}`. -/
lemma n77_m9_zfacts {α v : ℝ} (hc : 0 < Real.cos α) (hv : 0 ≤ v) :
    (1 + cexp (-((v : ℂ) * cexp (α * I)))).re =
        1 + Real.exp (-(v * Real.cos α)) * Real.cos (v * Real.sin α) ∧
    (1 + cexp (-((v : ℂ) * cexp (α * I)))).im =
        -(Real.exp (-(v * Real.cos α)) * Real.sin (v * Real.sin α)) ∧
    ‖1 + cexp (-((v : ℂ) * cexp (α * I)))‖ ^ 2 =
        1 + 2 * Real.exp (-(v * Real.cos α)) * Real.cos (v * Real.sin α) +
          Real.exp (-(v * Real.cos α)) ^ 2 ∧
    ‖cexp (-((v : ℂ) * cexp (α * I)))‖ = Real.exp (-(v * Real.cos α)) ∧
    0 < (1 + cexp (-((v : ℂ) * cexp (α * I)))).re := by
  set r := Real.exp (-(v * Real.cos α))
  set φ := v * Real.sin α
  have he : cexp (-((φ : ℂ) * I)) = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I := by
    rw [show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hz : 1 + cexp (-((v : ℂ) * cexp (α * I))) =
      ((1 + r * Real.cos φ : ℝ) : ℂ) + ((-(r * Real.sin φ) : ℝ) : ℂ) * I := by
    rw [n77_m9_wv, he]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hre : (1 + cexp (-((v : ℂ) * cexp (α * I)))).re = 1 + r * Real.cos φ := by
    rw [hz, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  have him : (1 + cexp (-((v : ℂ) * cexp (α * I)))).im = -(r * Real.sin φ) := by
    rw [hz, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hv hc.le))
  refine ⟨hre, him, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  · rw [n77_m9_wv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [hre]
    rcases hv.eq_or_lt with h | h
    · have hr : r = 1 := by simp [r, ← h]
      have hφ : φ = 0 := by simp [φ, ← h]
      rw [hr, hφ, Real.cos_zero]; norm_num
    · have hr' : r < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos h hc))
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hr0.le
      linarith

/-- `f(v) = Re log(1 + e^{−v e^{iα}})` has derivative `Re(−e^{iα}w/(1 + w))`. -/
lemma n77_m9_hasDeriv {α v : ℝ} (hc : 0 < Real.cos α) (hv : 0 ≤ v) :
    HasDerivAt (fun v : ℝ ↦ (Complex.log (1 + cexp (-((v : ℂ) * cexp (α * I))))).re)
      ((cexp (-((v : ℂ) * cexp (α * I))) * -(1 * cexp (α * I)) /
        (1 + cexp (-((v : ℂ) * cexp (α * I))))).re) v := by
  have hpos := (n77_m9_zfacts hc hv).2.2.2.2
  have h1 : HasDerivAt (fun v : ℝ ↦ ((v : ℝ) : ℂ) * cexp (α * I)) (((1 : ℝ) : ℂ) * cexp (α * I))
      v := ((hasDerivAt_id v).ofReal_comp).mul_const _
  have h4 := ((h1.neg.cexp).const_add 1).clog_real (Or.inl hpos)
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v h4
  have h6 : HasDerivAt (fun v : ℝ ↦ (Complex.log (1 + cexp (-((v : ℂ) * cexp (α * I))))).re)
      (Complex.reCLM (cexp (-(((v : ℝ) : ℂ) * cexp (α * I))) * -(((1 : ℝ) : ℂ) *
        cexp (α * I)) / (1 + cexp (-(((v : ℝ) : ℂ) * cexp (α * I)))))) v := h5
  convert h6 using 1
  simp

/-- **The derivative bound**: `Re log(1 + e^{−u e^{iα}}) ≥ log 2 − u/√2` if `u sin α ≤ π/2`,
`0 ≤ α < π/2`. -/
lemma n77_m9_re_lower_small {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hu : 0 ≤ u)
    (hφ : u * Real.sin α ≤ π / 2) :
    Real.log 2 - u / √2 ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  set f := fun v : ℝ ↦ (Complex.log (1 + cexp (-((v : ℂ) * cexp (α * I))))).re
  have hD : ∀ v ∈ Icc 0 u, -(1 / √2) ≤ deriv f v := fun v hv ↦ by
    rw [(n77_m9_hasDeriv hc hv.1).deriv]
    obtain ⟨-, -, hn2, hw, hpos⟩ := n77_m9_zfacts hc hv.1
    set w := cexp (-((v : ℂ) * cexp (α * I)))
    set r := Real.exp (-(v * Real.cos α))
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hv.1 hc.le))
    have hφv : v * Real.sin α ≤ π / 2 := le_trans (mul_le_mul_of_nonneg_right hv.2 hs) hφ
    have hcos : 0 ≤ Real.cos (v * Real.sin α) :=
      Real.cos_nonneg_of_mem_Icc ⟨by have := mul_nonneg hv.1 hs; linarith, hφv⟩
    have hz0 : 0 < ‖1 + w‖ := norm_pos_iff.2 (fun h ↦ by rw [h] at hpos; simp at hpos)
    have hkey : √2 * r ≤ ‖1 + w‖ := by
      have h2 : (√2 * r) ^ 2 ≤ ‖1 + w‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hn2]
        nlinarith [mul_nonneg hr0.le hcos, mul_le_mul_of_nonneg_left hr1 hr0.le]
      exact (pow_le_pow_iff_left₀ (by positivity) hz0.le two_ne_zero).1 h2
    have hnE : ‖cexp (α * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I α
    have hnorm : ‖w * -(1 * cexp (α * I)) / (1 + w)‖ ≤ 1 / √2 := by
      rw [norm_div, norm_mul, norm_neg, one_mul, hnE, mul_one, hw, div_le_div_iff₀ hz0
        (by positivity)]
      linarith
    have := Complex.abs_re_le_norm (w * -(1 * cexp (α * I)) / (1 + w))
    have := neg_abs_le (w * -(1 * cexp (α * I)) / (1 + w)).re
    linarith
  have hcont : ContinuousOn f (Icc 0 u) := fun v hv ↦
    (n77_m9_hasDeriv hc hv.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 u)) := fun v hv ↦
    (n77_m9_hasDeriv hc (interior_subset hv).1).differentiableAt.differentiableWithinAt
  have hmvt := (convex_Icc (0 : ℝ) u).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun v hv ↦ hD v (interior_subset hv)) 0 ⟨le_rfl, hu⟩ u ⟨hu, le_rfl⟩ hu
  have hf0 : f 0 = Real.log 2 := by
    simp only [f]
    rw [show (1 : ℂ) + cexp (-(((0 : ℝ) : ℂ) * cexp (α * I))) = ((2 : ℝ) : ℂ) by
      push_cast; simp; norm_num, Complex.log_ofReal_re]
  have : u / √2 = 1 / √2 * u := by ring
  linarith

/-- **Lemma P377 (1)** for `0 ≤ α < π/2`. -/
theorem n77_m9_p377_pos {α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α < π / 2) (hu : 0 ≤ u) :
    -(Real.sin α / 2 * u) ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ∧
    (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ≤ n77_m9_tauA α * u ∧
    max (-(n77_m9_MA α * u)) (Real.log 2 - n77_m9_KA α * u) ≤
      (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ∧
    (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ≤ Real.log 2 := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
  obtain ⟨hre, him, hn2, hw, hpos⟩ := n77_m9_zfacts hc hu
  set z := 1 + cexp (-((u : ℂ) * cexp (α * I))) with hzdef
  set r := Real.exp (-(u * Real.cos α))
  set φ := u * Real.sin α with hφdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu hc.le))
  have hφ0 : 0 ≤ φ := mul_nonneg hu hs
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (fun h ↦ by rw [h] at hpos; simp at hpos)
  have habsα : |α| = α := abs_of_nonneg hα0
  have habss : |Real.sin α| = Real.sin α := abs_of_nonneg hs
  have hlogim : (Complex.log z).im = arg z := Complex.log_im z
  have hlogre : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  have harg : arg z = Real.arcsin (z.im / ‖z‖) := Complex.arg_of_re_nonneg hpos.le
  have hy1 : |z.im / ‖z‖| ≤ 1 := Complex.abs_im_div_norm_le_one z
  -- the cotangent facts, used when `φ > 0`
  have hcot : ∀ c : ℝ, 0 < c → c ≤ φ → r ≤ Real.exp (-(c * n77_m9_cotA α)) := fun c hc0 hcφ ↦ by
    have hsα : 0 < Real.sin α := by
      rcases hs.eq_or_lt with h | h
      · rw [hφdef, ← h, mul_zero] at hcφ; linarith
      · exact h
    refine Real.exp_le_exp.2 ?_
    rw [n77_m9_cotA, habsα, neg_le_neg_iff, mul_div_assoc', div_le_iff₀ hsα]
    have := mul_le_mul_of_nonneg_right hcφ hc.le
    rw [hφdef] at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `arg z ≥ −φ/2`
    rw [hlogim]
    rcases lt_or_ge φ π with hφπ | hφπ
    · have hs2 : 0 ≤ Real.sin (φ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hc2 : 0 ≤ Real.cos (φ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hsφ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have h := Real.sin_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h; exact h
      have hcφ : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have h := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h
        have := Real.cos_sq_add_sin_sq (φ / 2)
        linarith
      set s := Real.sin (φ / 2)
      set c := Real.cos (φ / 2)
      have hsc : s ^ 2 + c ^ 2 = 1 := by rw [add_comm]; exact Real.cos_sq_add_sin_sq _
      have hkey : r * Real.sin φ ≤ s * ‖z‖ := by
        rcases le_or_gt (r * Real.sin φ) 0 with h | h
        · exact h.trans (mul_nonneg hs2 hz0.le)
        · have hsq : (r * Real.sin φ) ^ 2 ≤ (s * ‖z‖) ^ 2 := by
            rw [mul_pow s, hn2, hsφ, hcφ]
            have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
            have h1 : 0 ≤ 1 + 3 * r - 4 * r * s ^ 2 := by
              have := mul_le_mul_of_nonneg_left hs1 hr0.le; nlinarith
            have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
            have key : s ^ 2 * (1 + 2 * r * (1 - 2 * s ^ 2) + r ^ 2) - (r * (2 * s * c)) ^ 2 =
                s ^ 2 * (1 - r) * (1 + 3 * r - 4 * r * s ^ 2) := by
              linear_combination (-4 * r ^ 2 * s ^ 2) * hc2
            have := mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.2 hr1)) h1
            linarith
          exact (pow_le_pow_iff_left₀ h.le (mul_nonneg hs2 hz0.le) two_ne_zero).1 hsq
      have hy : Real.sin (-(φ / 2)) ≤ z.im / ‖z‖ := by
        rw [Real.sin_neg, le_div_iff₀ hz0, him]; linarith
      have := Real.arcsin_le_arcsin hy
      rw [Real.arcsin_sin (by linarith) (by linarith)] at this
      rw [harg]; linarith
    · have := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hpos.le)).1
      linarith
  · -- `arg z ≤ τ_α u`
    rw [hlogim]
    have hτ : 0 ≤ n77_m9_tauA α := by unfold n77_m9_tauA; positivity
    rcases le_or_gt z.im 0 with him0 | him0
    · rw [harg]
      exact (Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg him0 hz0.le)).trans
        (mul_nonneg hτ hu)
    · have hφπ : π ≤ φ := by
        by_contra h; push Not at h
        have := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 h.le
        rw [him] at him0
        have := mul_nonneg hr0.le this; linarith
      have hyr : z.im / ‖z‖ ≤ r := by
        rw [div_le_iff₀ hz0]
        have hsq : z.im ^ 2 ≤ (r * ‖z‖) ^ 2 := by
          rw [mul_pow, hn2, him]
          have e : r ^ 2 * (1 + 2 * r * Real.cos φ + r ^ 2) - (-(r * Real.sin φ)) ^ 2 =
              r ^ 2 * (Real.cos φ + r) ^ 2 := by
            linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq φ
          nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (Real.cos φ + r))]
        exact (pow_le_pow_iff_left₀ him0.le (by positivity) two_ne_zero).1 hsq
      have hy0 : 0 ≤ z.im / ‖z‖ := div_nonneg him0.le hz0.le
      have ha0 : 0 ≤ Real.arcsin (z.im / ‖z‖) := Real.arcsin_nonneg.2 hy0
      have ha1 : Real.arcsin (z.im / ‖z‖) ≤ π / 2 := Real.arcsin_le_pi_div_two _
      have hms := Real.mul_le_sin ha0 ha1
      rw [Real.sin_arcsin (by linarith [(abs_le.1 hy1).1]) (abs_le.1 hy1).2] at hms
      have hre' := hcot π hpi hφπ
      rw [harg]
      unfold n77_m9_tauA
      rw [habss]
      have h1 : Real.arcsin (z.im / ‖z‖) ≤ π / 2 * r := by
        have := mul_le_mul_of_nonneg_left (hms.trans hyr) (by positivity : (0 : ℝ) ≤ π / 2)
        rw [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at this
        exact this
      have h2 : π / 2 * r ≤ π / 2 * Real.exp (-(π * n77_m9_cotA α)) :=
        mul_le_mul_of_nonneg_left hre' (by positivity)
      have h3 : π / 2 * Real.exp (-(π * n77_m9_cotA α)) ≤
          Real.sin α / 2 * Real.exp (-(π * n77_m9_cotA α)) * u := by
        have h := mul_le_mul_of_nonneg_right hφπ (Real.exp_pos (-(π * n77_m9_cotA α))).le
        rw [hφdef] at h
        have e : Real.sin α / 2 * Real.exp (-(π * n77_m9_cotA α)) * u =
            u * Real.sin α * Real.exp (-(π * n77_m9_cotA α)) / 2 := by ring
        rw [e]; linarith
      linarith
  · -- the lower bound on `Re`
    rw [hlogre]
    have hM0 : 0 ≤ n77_m9_MA α := by unfold n77_m9_MA; positivity
    rcases le_or_gt φ (π / 2) with hφ2 | hφ2
    · have hcos : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ2⟩
      have hz1 : 1 ≤ ‖z‖ := by
        have : 1 ≤ ‖z‖ ^ 2 := by
          rw [hn2]
          linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr0.le) hcos, sq_nonneg r]
        exact (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg z) two_ne_zero).1
          (by rw [one_pow]; exact this)
      have hlog0 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1
      have hsm := n77_m9_re_lower_small hα0 hα1 hu hφ2
      rw [← hzdef, hlogre] at hsm
      have hK : 1 / √2 ≤ n77_m9_KA α := le_max_left _ _
      refine max_le (by have := mul_nonneg hM0 hu; linarith) ?_
      have : u / √2 = 1 / √2 * u := by ring
      have := mul_le_mul_of_nonneg_right hK hu
      linarith
    · have hsα : 0 < Real.sin α := by
        rcases hs.eq_or_lt with h | h
        · rw [hφdef, ← h, mul_zero] at hφ2; linarith
        · exact h
      set ρ₀ := Real.exp (-(π / 2 * n77_m9_cotA α))
      have hcot0 : 0 < n77_m9_cotA α := by
        unfold n77_m9_cotA; rw [habsα]; positivity
      have hρ1 : ρ₀ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      have hrρ : r ≤ ρ₀ := hcot (π / 2) (by positivity) hφ2.le
      have hz1 : 1 - r ≤ ‖z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-cexp (-((u : ℂ) * cexp (α * I))))
        rw [norm_one, norm_neg, hw, sub_neg_eq_add] at this; exact this
      have hlam : n77_m9_lamA α ≤ Real.log ‖z‖ :=
        Real.log_le_log (by linarith) (by linarith)
      have hρ0 : 0 < ρ₀ := Real.exp_pos _
      have hlam0 : n77_m9_lamA α ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      have h2φ : 1 ≤ 2 * φ / π := by rw [le_div_iff₀ hpi]; linarith
      refine max_le ?_ ?_
      · unfold n77_m9_MA
        rw [abs_of_nonpos hlam0, habss]
        have : 2 * -n77_m9_lamA α * Real.sin α / π * u = -n77_m9_lamA α * (2 * φ / π) := by
          rw [hφdef]; ring
        rw [this]
        have := mul_le_mul_of_nonneg_left h2φ (neg_nonneg.2 hlam0)
        linarith
      · have hK : 2 * (Real.log 2 - n77_m9_lamA α) * |Real.sin α| / π ≤ n77_m9_KA α :=
          le_max_right _ _
        rw [habss] at hK
        have hl2 : 0 ≤ Real.log 2 - n77_m9_lamA α := by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
        have e : 2 * (Real.log 2 - n77_m9_lamA α) * Real.sin α / π * u =
            (Real.log 2 - n77_m9_lamA α) * (2 * φ / π) := by rw [hφdef]; ring
        have := mul_le_mul_of_nonneg_right hK hu
        rw [e] at this
        have := mul_le_mul_of_nonneg_left h2φ hl2
        linarith
  · -- the upper bound on `Re`
    rw [hlogre]
    have h2 : ‖z‖ ≤ 2 := by
      have := norm_add_le (1 : ℂ) (cexp (-((u : ℂ) * cexp (α * I))))
      rw [norm_one, hw] at this; linarith
    exact Real.log_le_log hz0 h2

lemma n77_m9_conj_w (α u : ℝ) :
    1 + cexp (-((u : ℂ) * cexp ((-α : ℝ) * I))) =
      conj (1 + cexp (-((u : ℂ) * cexp (α * I)))) := by
  rw [map_add, map_one, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

/-- **v276 Lemma P377 (1)**: for `u ≥ 0` and `|α| < π/2`, with `L = log(1 + e^{−u e^{iα}})`:
(i) `−τ_α u ≤ Im L ≤ ½|sin α|u` if `α ≤ 0`, `−½ sin α·u ≤ Im L ≤ τ_α u` if `α ≥ 0`;
(ii) `max(−M_α u, log 2 − K_α u) ≤ Re L ≤ log 2`.

Scope: `cot|α| = cos|α|/sin|α|`, which is `0` at `α = 0` (Lean's `x/0 = 0`), so `λ₀ = τ₀ = 0`,
`M₀ = 0`, `K₀ = 1/√2` as in the text.
[formalises: v276 Lemma P377 (1)] -/
theorem n77_m9_lemP377_one {α u : ℝ} (hα : |α| < π / 2) (hu : 0 ≤ u) :
    (α ≤ 0 →
      -(n77_m9_tauA α * u) ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ∧
      (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ≤ |Real.sin α| / 2 * u) ∧
    (0 ≤ α →
      -(Real.sin α / 2 * u) ≤ (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ∧
      (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).im ≤ n77_m9_tauA α * u) ∧
    max (-(n77_m9_MA α * u)) (Real.log 2 - n77_m9_KA α * u) ≤
      (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ∧
    (Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))).re ≤ Real.log 2 := by
  have hpi := Real.pi_pos
  have hev : ∀ f : ℝ → ℝ, (∀ β, f β = f (-β)) → f α = f |α| := fun f hf ↦ by
    rcases le_total 0 α with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← hf]
  have hτ := hev n77_m9_tauA (fun β ↦ by simp [n77_m9_tauA, n77_m9_cotA, Real.sin_neg])
  have hM := hev n77_m9_MA (fun β ↦ by simp [n77_m9_MA, n77_m9_lamA, n77_m9_cotA, Real.sin_neg])
  have hK := hev n77_m9_KA (fun β ↦ by simp [n77_m9_KA, n77_m9_lamA, n77_m9_cotA, Real.sin_neg])
  have hP := n77_m9_p377_pos (abs_nonneg α) hα hu
  rw [← hτ, ← hM, ← hK] at hP
  rcases le_total 0 α with h0 | h0
  · rw [abs_of_nonneg h0] at hP
    obtain ⟨h1, h2, h3, h4⟩ := hP
    refine ⟨fun h ↦ ?_, fun _ ↦ ⟨h1, h2⟩, h3, h4⟩
    have hα0 : α = 0 := le_antisymm h h0
    subst hα0
    simp only [Real.sin_zero, abs_zero, zero_div, zero_mul, neg_zero] at h1 h2 ⊢
    have : n77_m9_tauA 0 = 0 := by simp [n77_m9_tauA]
    rw [this] at h2 ⊢; simp only [zero_mul, neg_zero] at h2 ⊢; exact ⟨h1, h2⟩
  · have hc : 0 < Real.cos |α| := Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg α], hα⟩
    have hpos := (n77_m9_zfacts hc hu).2.2.2.2
    have hconj : Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I)))) =
        conj (Complex.log (1 + cexp (-((u : ℂ) * cexp (|α| * I))))) := by
      have e := n77_m9_conj_w |α| u
      rw [abs_of_nonpos h0, neg_neg] at e
      rw [abs_of_nonpos h0] at hpos ⊢
      rw [e, Complex.log_conj]
      intro hπ
      have := Complex.abs_arg_le_pi_div_two_iff.2 hpos.le
      rw [hπ, abs_of_pos hpi] at this; linarith
    rw [hconj, Complex.conj_re, Complex.conj_im]
    obtain ⟨h1, h2, h3, h4⟩ := hP
    have hsα : Real.sin |α| = |Real.sin α| := by
      rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [abs_of_nonpos h0 ▸ hα])
    rw [hsα] at h1
    refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun h ↦ ?_, h3, h4⟩
    have hα0 : α = 0 := le_antisymm h0 h
    subst hα0
    simp only [abs_zero, Real.sin_zero, zero_div, zero_mul, neg_zero] at h1 h2 ⊢
    have : n77_m9_tauA 0 = 0 := by simp [n77_m9_tauA]
    rw [this] at h2 ⊢; simp only [zero_mul, neg_zero] at h2 ⊢
    exact ⟨by linarith, by linarith⟩

end MockTheta.N77
