module

public import QSeries.Analytic.MordellBound
public import QSeries.Analytic.QuadCauchy
public import QSeries.AppellLerch.QuasiPeriodic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# The Mordell integral `h(z; τ)`

For `Im τ > 0` and `z ∈ ℂ` the Mordell integral in the normalisation of Zwegers (*Mock theta
functions*, thesis, Utrecht 2002, Definition 1.1) is

  `h(z; τ) = ∫_ℝ e^{πiτx² − 2πzx}/cosh(πx) dx` (`mordellH z τ`).

* `mordellH_add_one`: `h(z) + h(z + 1) = 2(−iτ)^{−1/2}e^{πi(z + ½)²/τ}` (a Gaussian integral);
* `mordellH_add_tau`: `h(z) + e^{−2πiz − πiτ}h(z + τ) = 2e^{−πiz − πiτ/4}` (the residue of the
  integrand at `x = i/2`, on the rectangles `[−R, R] × [0, 1]`);
* `mordellH_neg`: `h(−z) = h(z)`;
* `differentiable_mordellH`: `z ↦ h(z; τ)` is entire;
* `mordellH_inv`: `h(z/τ; −1/τ) = (−iτ)^{1/2}e^{−πiz²/τ}h(z; τ)` (by uniqueness: the difference
  is entire and satisfies the two functional equations homogeneously);
* `mordellM z τ = ½e^{2πi(z/2 + ¼ − τ/8)}h(z + ½ − τ/2; τ)` with `mordellM_add_tau`,
  `mordellM_add_one`: the normalisation with `𝔐(z + τ) = e^{2πi(z + τ/2)}(𝔐(z) − 1)`.

These are Proposition 1.2 (1), (2), (4), (5) of Zwegers' thesis. The integrals `L_a(α)` of
`QSeries.Analytic.MordellBound` are expressed by `h` in `QSeries.AppellLerch.MordellInt`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Analytic

/-- The integrand `e^{πiτw² − 2πzw}/cosh(πw)` of the Mordell integral. -/
def mordellHKer (z τ w : ℂ) : ℂ := cexp (π * I * τ * w ^ 2 - 2 * π * z * w) / cosh (π * w)

/-- The Mordell integral `h(z; τ) = ∫_ℝ e^{πiτx² − 2πzx}/cosh(πx) dx` (`Im τ > 0`). -/
def mordellH (z τ : ℂ) : ℂ := ∫ x : ℝ, mordellHKer z τ x

/-! ### The integrand on the real line -/

lemma one_le_norm_cosh_real (x : ℝ) : 1 ≤ ‖cosh ((π : ℂ) * x)‖ := by
  rw [← ofReal_mul, ← ofReal_cosh, Complex.norm_real, Real.norm_eq_abs]
  exact (Real.one_le_cosh _).trans (le_abs_self _)

lemma cosh_pi_mul_real_ne_zero (x : ℝ) : cosh ((π : ℂ) * x) ≠ 0 := fun h ↦ by
  have := one_le_norm_cosh_real x
  rw [h, norm_zero] at this
  linarith

lemma continuous_mordellHKer_real (z τ : ℂ) : Continuous fun x : ℝ ↦ mordellHKer z τ x := by
  unfold mordellHKer
  exact Continuous.div (by fun_prop) (Complex.continuous_cosh.comp (by fun_prop))
    fun x ↦ cosh_pi_mul_real_ne_zero x

lemma mordell_re_neg {τ : ℂ} (hτ : 0 < τ.im) : ((π : ℂ) * I * τ).re < 0 := by
  have e : ((π : ℂ) * I * τ).re = -(π * τ.im) := by simp [mul_assoc]
  rw [e]
  have := Real.pi_pos
  nlinarith

lemma integrable_mordellHKer (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Integrable fun x : ℝ ↦ mordellHKer z τ x := by
  have hg := integrable_cexp_quadratic' (mordell_re_neg hτ) (-(2 * π * z)) 0
  refine hg.norm.mono' (continuous_mordellHKer_real z τ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have e : cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x) =
      cexp (π * I * τ * (x : ℂ) ^ 2 + -(2 * π * z) * x + 0) := by congr 1; ring
  rw [mordellHKer, norm_div, e]
  exact div_le_self (norm_nonneg _) (one_le_norm_cosh_real x)

lemma mordell_arg_ne {τ : ℂ} (hτ : 0 < τ.im) : (-I * τ).arg ≠ π := fun h ↦ by
  have := (Complex.arg_eq_pi_iff.1 h).1
  have e : (-I * τ).re = τ.im := by simp
  rw [e] at this
  linarith

/-! ### The two functional equations -/

/-- `h(z) + h(z + 1) = 2(−iτ)^{−1/2}e^{πi(z + ½)²/τ}`. -/
theorem mordellH_add_one (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordellH z τ + mordellH (z + 1) τ =
      2 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
  have hb := mordell_re_neg hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mordellH, mordellH, ← integral_add (integrable_mordellHKer z hτ)
    (integrable_mordellHKer (z + 1) hτ)]
  have e : ∀ x : ℝ, mordellHKer z τ x + mordellHKer (z + 1) τ x =
      2 * cexp (π * I * τ * (x : ℂ) ^ 2 + -(2 * π * z + π) * x + 0) := by
    intro x
    have hc := cosh_pi_mul_real_ne_zero x
    have h2 : 2 * cosh ((π : ℂ) * x) = cexp (π * x) + cexp (-(π * x)) := by
      rw [Complex.cosh]; ring
    have h3 : 2 * cexp (π * I * τ * (x : ℂ) ^ 2 + -(2 * π * z + π) * x + 0) * cosh (π * x) =
        cexp (π * I * τ * (x : ℂ) ^ 2 + -(2 * π * z + π) * x + 0) *
          (cexp (π * x) + cexp (-(π * x))) := by rw [← h2]; ring
    rw [mordellHKer, mordellHKer, ← add_div, div_eq_iff hc, h3]
    conv_rhs => rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; ring)
  simp_rw [e]
  rw [integral_const_mul, integral_cexp_quadratic hb]
  have e1 : (π : ℂ) / -(π * I * τ) = (-I * τ)⁻¹ := by
    field_simp
  have e2 : (0 : ℂ) - (-(2 * π * z + π)) ^ 2 / (4 * (π * I * τ)) =
      π * I * (z + 1 / 2) ^ 2 / τ := by
    field_simp
    linear_combination (-4 * π * (2 * z + 1) ^ 2) * I_sq
  rw [e1, e2, Complex.inv_cpow _ _ (mordell_arg_ne hτ)]
  ring

lemma mordellHKer_add_I (z τ w : ℂ) : mordellHKer z τ (w + I) =
    -(cexp (-(2 * π * I * z) - π * I * τ) * mordellHKer (z + τ) τ w) := by
  have hc : cosh (π * (w + I)) = -cosh (π * w) := by rw [mul_add, cosh_add_pi_mul_I]
  unfold mordellHKer
  rw [hc, div_neg, mul_div_assoc', ← Complex.exp_add]
  congr 3
  linear_combination (2 * π * τ * w + π * I * τ) * I_sq

lemma one_le_norm_cosh_of_re {u : ℂ} (h : 2 ≤ |u.re|) : 1 ≤ ‖cosh u‖ := by
  have h1 : 2 * cosh u = cexp u - -cexp (-u) := by rw [Complex.cosh]; ring
  have h2 : |‖cexp u‖ - ‖-cexp (-u)‖| ≤ ‖2 * cosh u‖ := by
    rw [h1]; exact abs_norm_sub_norm_le _ _
  rw [norm_neg, Complex.norm_exp, Complex.norm_exp, Complex.neg_re, norm_mul] at h2
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h3] at h2
  have key : 2 ≤ |Real.exp u.re - Real.exp (-u.re)| := by
    rcases le_abs.1 h with h' | h'
    · have a1 := Real.add_one_le_exp u.re
      have a2 : Real.exp (-u.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact le_trans (by linarith) (le_abs_self _)
    · have a1 := Real.add_one_le_exp (-u.re)
      have a2 : Real.exp u.re ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact le_trans (by linarith) (neg_le_abs _)
  linarith

lemma norm_mordellHKer_le (z τ : ℂ) {w : ℂ} (h1 : 1 ≤ |w.re|) (h0 : 0 ≤ w.im)
    (h2 : w.im ≤ 1) :
    ‖mordellHKer z τ w‖ ≤ Real.exp (π * |τ.im| + 2 * π * |z.im|) *
      Real.exp (-(π * τ.im * |w.re| ^ 2) + 2 * π * (|τ.re| + |z.re|) * |w.re|) := by
  have hpi := Real.pi_pos
  have hc : 1 ≤ ‖cosh (π * w)‖ := by
    refine one_le_norm_cosh_of_re ?_
    have : ((π : ℂ) * w).re = π * w.re := by simp
    rw [this, abs_mul, abs_of_pos hpi]
    nlinarith [Real.two_le_pi]
  rw [mordellHKer, norm_div, ← Real.exp_add, Complex.norm_exp]
  refine (div_le_self (Real.exp_pos _).le hc).trans (Real.exp_le_exp.2 ?_)
  have e : (π * I * τ * w ^ 2 - 2 * π * z * w).re =
      -(π * (τ.im * (w.re ^ 2 - w.im ^ 2) + 2 * τ.re * w.re * w.im)) -
        2 * π * (z.re * w.re - z.im * w.im) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, sq, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [e, sq_abs]
  have b1 : τ.im * w.im ^ 2 ≤ |τ.im| := by
    have : w.im ^ 2 ≤ 1 := by nlinarith
    calc τ.im * w.im ^ 2 ≤ |τ.im| * w.im ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |τ.im| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |τ.im| := mul_one _
  have b2 : -(τ.re * w.re * w.im) ≤ |τ.re| * |w.re| := by
    have : |τ.re * w.re * w.im| ≤ |τ.re| * |w.re| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (by positivity) h2
    linarith [neg_abs_le (τ.re * w.re * w.im)]
  have b3 : -(z.re * w.re) ≤ |z.re| * |w.re| := by
    rw [← abs_mul]; exact neg_le_abs _
  have b4 : z.im * w.im ≤ |z.im| := by
    calc z.im * w.im ≤ |z.im| * w.im := mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |z.im| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |z.im| := mul_one _
  nlinarith

/-- The zeros of `cosh(πw)` in the strip `0 ≤ Im w ≤ 1`: only `w = i/2`. -/
lemma mordell_cosh_zero {x t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : cosh ((π : ℂ) * (x + t * I)) = 0) : x = 0 ∧ t = 1 / 2 := by
  have e : (π : ℂ) * (x + t * I) = ((π * x : ℝ) : ℂ) + ((π * t : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_cos, ← ofReal_sin] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, zero_re,
    add_im, mul_im, zero_im, mul_one, zero_mul, add_zero, zero_add, sub_self] at hre him
  have hpi := Real.pi_pos
  have hc : Real.cos (π * t) = 0 := by
    rcases mul_eq_zero.1 hre with h1 | h1
    · exact absurd h1 (Real.cosh_pos _).ne'
    · exact h1
  have ht : π * t = π / 2 := by
    refine Real.injOn_cos ⟨by positivity, by nlinarith⟩ ⟨by positivity, by linarith⟩ ?_
    rw [hc, Real.cos_pi_div_two]
  have ht' : t = 1 / 2 := by
    have : π * (t - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hpi.ne'
    · linarith
  refine ⟨?_, ht'⟩
  rw [ht, Real.sin_pi_div_two, mul_one] at him
  have h2 : π * x = 0 := Real.sinh_eq_zero.1 him
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact absurd h1 hpi.ne'
  · exact h1

lemma segInt_horizontal (f : ℂ → ℂ) (a : ℂ) (R : ℝ) :
    segInt f (-(R : ℂ) + a) (-(R : ℂ) + a + ((2 * R : ℝ) : ℂ) * 1) =
      ∫ x in (-R)..R, f (x + a) := by
  rw [segInt_add_mul]
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := 2 * R)
    (fun x : ℝ ↦ f (x + a)) (-R)
  rw [show -R + 0 = -R by ring, show -R + 2 * R = R by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  simp only [mul_one]
  congr 1
  push_cast; ring

lemma tendsto_mordell_side (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) {a : ℝ → ℂ}
    (ha : ∀ R : ℝ, 0 ≤ R → (a R).im = 0 ∧ |(a R).re| = R) :
    Tendsto (fun R : ℝ ↦ segInt (mordellHKer z τ) (a R) (a R + ((1 : ℝ) : ℂ) * I)) atTop
      (𝓝 0) := by
  have hκ : 0 < π * τ.im := mul_pos Real.pi_pos hτ
  refine tendsto_segInt_zero (C := Real.exp (π * |τ.im| + 2 * π * |z.im|)) (κ := π * τ.im)
    (L := 2 * π * (|τ.re| + |z.re|)) (K := 1) hκ ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with R hR
    have e : a R + ((1 : ℝ) : ℂ) * I - a R = I := by push_cast; ring
    rw [e, Complex.norm_I]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with R hR t ht
    have hR0 : 0 ≤ R := by linarith
    have e : a R + t * (a R + ((1 : ℝ) : ℂ) * I - a R) = a R + t * I := by push_cast; ring
    have hre : (a R + t * I).re = (a R).re := by simp
    have him : (a R + t * I).im = t := by simp [(ha R hR0).1]
    rw [e]
    have h := norm_mordellHKer_le z τ (w := a R + t * I) (by rw [hre, (ha R hR0).2]; exact hR)
      (by rw [him]; exact ht.1) (by rw [him]; exact ht.2)
    rwa [hre, (ha R hR0).2] at h

/-- `h(z) + e^{−2πiz − πiτ}h(z + τ) = 2e^{−πiz − πiτ/4}`. -/
theorem mordellH_add_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordellH z τ + cexp (-(2 * π * I * z) - π * I * τ) * mordellH (z + τ) τ =
      2 * cexp (-(π * I * z) - π * I * τ / 4) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hres : ∀ R : ℝ, 1 ≤ R → pgramInt (mordellHKer z τ) (-(R : ℂ)) 1 I (2 * R) 1 =
      2 * cexp (-(π * I * z) - π * I * τ / 4) := by
    intro R hR
    have key := pgramInt_div_eq_sum_residues
      (G := fun y ↦ cexp (π * I * τ * y ^ 2 - 2 * π * z * y)) (D := fun y ↦ cosh (π * y))
      (y₀ := -(R : ℂ)) (e₁ := 1) (e₂ := I) (S := 2 * R) (T := 1) (by simp) (by linarith)
      zero_le_one (by fun_prop) (by fun_prop) {(R, 1 / 2)}
      (fun p hp ↦ by
        rw [Finset.mem_singleton.1 hp]
        refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩)
      (fun p hp ↦ by
        rw [Finset.mem_singleton.1 hp]
        have e : (π : ℂ) * (-(R : ℂ) + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).1 * 1 +
            ((R, (1 / 2 : ℝ)) : ℝ × ℝ).2 * I) = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
        simp only [e]
        rw [Complex.cosh_mul_I, ← ofReal_cos, Real.cos_pi_div_two, ofReal_zero])
      (fun p hp ↦ by
        rw [Finset.mem_singleton.1 hp]
        have hd : HasDerivAt (fun y : ℂ ↦ cosh (π * y))
            (sinh (π * (-(R : ℂ) + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).1 * 1 +
              ((R, (1 / 2 : ℝ)) : ℝ × ℝ).2 * I)) * (π * 1))
            (-(R : ℂ) + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).1 * 1 +
              ((R, (1 / 2 : ℝ)) : ℝ × ℝ).2 * I) :=
          ((hasDerivAt_id _).const_mul (π : ℂ)).ccosh
        have e : (π : ℂ) * (-(R : ℂ) + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).1 * 1 +
            ((R, (1 / 2 : ℝ)) : ℝ × ℝ).2 * I) = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
        rw [hd.deriv, e, Complex.sinh_mul_I, ← ofReal_sin, Real.sin_pi_div_two]
        simp [hpi])
      (fun s hs t ht h0 ↦ by
        have e : (π : ℂ) * (-(R : ℂ) + s * 1 + t * I) = π * (((s - R : ℝ) : ℂ) + t * I) := by
          push_cast; ring
        simp only [e] at h0
        obtain ⟨h1, h2⟩ := mordell_cosh_zero ht.1 ht.2 h0
        rw [Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨by linarith, h2⟩)
    have hfun : (fun y ↦ cexp (π * I * τ * y ^ 2 - 2 * π * z * y) / cosh (π * y)) =
        mordellHKer z τ := rfl
    rw [hfun, Finset.sum_singleton] at key
    rw [key]
    have hpt : -(R : ℂ) + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).1 * 1 + ((R, (1 / 2 : ℝ)) : ℝ × ℝ).2 * I =
        I / 2 := by push_cast; ring
    have hd : HasDerivAt (fun y : ℂ ↦ cosh (π * y)) (sinh (π * (I / 2)) * (π * 1)) (I / 2) :=
      ((hasDerivAt_id _).const_mul (π : ℂ)).ccosh
    have e : (π : ℂ) * (I / 2) = ((π / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [hpt, hd.deriv, e, Complex.sinh_mul_I, ← ofReal_sin, Real.sin_pi_div_two]
    have e2 : (π : ℂ) * I * τ * (I / 2) ^ 2 - 2 * π * z * (I / 2) =
        -(π * I * z) - π * I * τ / 4 := by
      linear_combination (π * I * τ / 4) * I_sq
    rw [e2]
    have hI : I ≠ 0 := I_ne_zero
    rw [ofReal_one]
    field_simp
  have hA := intervalIntegral_tendsto_integral (integrable_mordellHKer z hτ)
    tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral (integrable_mordellHKer (z + τ) hτ)
    tendsto_neg_atTop_atBot tendsto_id
  have hL := tendsto_mordell_side z hτ (a := fun R ↦ -(R : ℂ))
    (fun R hR ↦ by simp [abs_of_nonneg hR])
  have hRt := tendsto_mordell_side z hτ (a := fun R ↦ -(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1)
    (fun R hR ↦ by
      have e : -(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1 = ((R : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      simp [abs_of_nonneg hR])
  have hlim := (hA.add hRt).sub (hL.add (hB.const_mul
    (-cexp (-(2 * π * I * z) - π * I * τ))))
  have hev : (fun R : ℝ ↦ (∫ x in (-R)..id R, mordellHKer z τ x) +
      segInt (mordellHKer z τ) (-(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1)
        (-(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * I) -
      (segInt (mordellHKer z τ) (-(R : ℂ)) (-(R : ℂ) + ((1 : ℝ) : ℂ) * I) +
        -cexp (-(2 * π * I * z) - π * I * τ) * ∫ x in (-R)..id R, mordellHKer (z + τ) τ x))
      =ᶠ[atTop] fun _ ↦ 2 * cexp (-(π * I * z) - π * I * τ / 4) := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [← hres R hR, pgramInt]
    have e1 : segInt (mordellHKer z τ) (-(R : ℂ)) (-(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1) =
        ∫ x in (-R)..R, mordellHKer z τ x := by
      have := segInt_horizontal (mordellHKer z τ) 0 R
      simpa using this
    have e2 : segInt (mordellHKer z τ) (-(R : ℂ) + ((1 : ℝ) : ℂ) * I)
        (-(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * I) =
        -cexp (-(2 * π * I * z) - π * I * τ) * ∫ x in (-R)..R, mordellHKer (z + τ) τ x := by
      have h := segInt_horizontal (mordellHKer z τ) I R
      have e : -(R : ℂ) + I + ((2 * R : ℝ) : ℂ) * 1 =
          -(R : ℂ) + ((2 * R : ℝ) : ℂ) * 1 + ((1 : ℝ) : ℂ) * I := by push_cast; ring
      have e' : -(R : ℂ) + I = -(R : ℂ) + ((1 : ℝ) : ℂ) * I := by push_cast; ring
      rw [e, e'] at h
      rw [h, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [mordellHKer_add_I]
      ring
    simp only [id]
    rw [e1, e2]
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  rw [mordellH, mordellH]
  linear_combination this

/-! ### Evenness and holomorphy in `z` -/

/-- `h(−z) = h(z)`. -/
theorem mordellH_neg (z τ : ℂ) : mordellH (-z) τ = mordellH z τ := by
  rw [mordellH, mordellH, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mordellHKer]
  push_cast
  have e : cosh ((π : ℂ) * -(x : ℂ)) = cosh (π * x) := by rw [mul_neg, Complex.cosh_neg]
  rw [e]
  congr 2
  ring

lemma norm_cexp_mordell (τ : ℂ) (c x : ℝ) :
    ‖cexp (π * I * τ * (x : ℂ) ^ 2 + (c : ℂ) * x + 0)‖ =
      Real.exp (-(π * τ.im * x ^ 2) + c * x) := by
  rw [Complex.norm_exp]
  congr 1
  have e : π * I * τ * (x : ℂ) ^ 2 + (c : ℂ) * x + 0 =
      ((π * x ^ 2 : ℝ) : ℂ) * (I * τ) + ((c * x : ℝ) : ℂ) := by push_cast; ring
  rw [e, add_re, re_ofReal_mul, ofReal_re]
  simp
  ring

lemma norm_mordellHKer_real_le (z τ : ℂ) (x : ℝ) :
    ‖mordellHKer z τ x‖ ≤ Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x) := by
  have e : cexp (π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x) =
      cexp (π * I * τ * (x : ℂ) ^ 2 + ((-(2 * π * z.re) : ℝ) : ℂ) * x + 0) *
        cexp (((-(2 * π * z.im * x) : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    conv_lhs => rw [← re_add_im z]
    push_cast
    ring
  rw [mordellHKer, norm_div, e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_cexp_mordell]
  exact div_le_self (Real.exp_pos _).le (one_le_norm_cosh_real x)

/-- `z ↦ h(z; τ)` is entire. -/
theorem differentiable_mordellH {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun z ↦ mordellH z τ := by
  intro z₀
  have hpi := Real.pi_pos
  set c : ℝ := 2 * π * (|z₀.re| + 2) with hc
  set bound : ℝ → ℝ := fun x ↦ 2 * π *
    (‖cexp (π * I * τ * (x : ℂ) ^ 2 + (c : ℂ) * x + 0)‖ +
      ‖cexp (π * I * τ * (x : ℂ) ^ 2 + ((-c : ℝ) : ℂ) * x + 0)‖) with hbound
  have hb : Integrable bound :=
    ((integrable_cexp_quadratic' (mordell_re_neg hτ) _ 0).norm.add
      (integrable_cexp_quadratic' (mordell_re_neg hτ) _ 0).norm).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z (x : ℝ) ↦ mordellHKer z τ x)
    (F' := fun z (x : ℝ) ↦ -(2 * π * x) * mordellHKer z τ x) (x₀ := z₀)
    (s := Metric.ball z₀ 1) (bound := bound) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (continuous_mordellHKer_real z τ).aestronglyMeasurable)
    (integrable_mordellHKer z₀ hτ)
    ((by fun_prop : Continuous fun x : ℝ ↦ -(2 * (π : ℂ) * x)).mul
      (continuous_mordellHKer_real z₀ τ)).aestronglyMeasurable
    (Eventually.of_forall fun x z hz ↦ ?_) hb (Eventually.of_forall fun x z _ ↦ ?_)
  · exact key.2.differentiableAt
  · have hzr : |z.re| ≤ |z₀.re| + 1 := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have h3 := abs_sub_abs_le_abs_sub z.re z₀.re
      linarith
    have h4 := norm_mordellHKer_real_le z τ x
    have e2 : ‖-(2 * (π : ℂ) * x)‖ = 2 * π * |x| := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      simp [abs_of_pos hpi]
    rw [norm_mul, e2, hbound]
    simp only [norm_cexp_mordell]
    have h5 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    have h6 : -(2 * π * z.re) * x ≤ 2 * π * (|z₀.re| + 1) * |x| := by
      have : -(z.re * x) ≤ |z.re| * |x| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith [mul_le_mul_of_nonneg_right hzr (abs_nonneg x), abs_nonneg x]
    have h7 : |x| * Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x) ≤
        Real.exp (-(π * τ.im * x ^ 2) + c * |x|) := by
      calc |x| * Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x)
          ≤ Real.exp |x| * Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = Real.exp (|x| + (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x)) :=
            (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
            have h9 : |x| ≤ 2 * π * |x| := by nlinarith [abs_nonneg x, Real.two_le_pi]
            rw [hc]
            linarith)
    have h8 : Real.exp (-(π * τ.im * x ^ 2) + c * |x|) ≤
        Real.exp (-(π * τ.im * x ^ 2) + c * x) + Real.exp (-(π * τ.im * x ^ 2) + -c * x) := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-(π * τ.im * x ^ 2) + -c * x)]
      · rw [h, show c * -x = -c * x by ring]
        linarith [Real.exp_pos (-(π * τ.im * x ^ 2) + c * x)]
    calc 2 * π * |x| * ‖mordellHKer z τ x‖
        ≤ 2 * π * |x| * Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * π * (|x| * Real.exp (-(π * τ.im * x ^ 2) + -(2 * π * z.re) * x)) := by ring
      _ ≤ 2 * π * (Real.exp (-(π * τ.im * x ^ 2) + c * x) +
            Real.exp (-(π * τ.im * x ^ 2) + -c * x)) :=
          mul_le_mul_of_nonneg_left (h7.trans h8) (by positivity)
  · have h1 : HasDerivAt (fun z : ℂ ↦ π * I * τ * (x : ℂ) ^ 2 - 2 * π * z * x)
        (-(2 * π * x) : ℂ) z := by
      have := ((hasDerivAt_id z).const_mul (2 * (π : ℂ))).mul_const (x : ℂ)
      simpa using this.const_sub (π * I * τ * (x : ℂ) ^ 2)
    have h2 := (h1.cexp).div_const (cosh (π * x))
    simp only [mordellHKer]
    convert h2 using 1
    ring

/-! ### Reciprocity -/

lemma mordell_sqrt_mul_sqrt {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * τ) ^ (1 / 2 : ℂ) * (-I * (-1 / τ)) ^ (1 / 2 : ℂ) = 1 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h0 : -I * τ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ0
  have e : -I * (-1 / τ) = (-I * τ)⁻¹ := by
    field_simp
    linear_combination I_sq
  rw [e, inv_cpow _ _ (mordell_arg_ne hτ)]
  exact mul_inv_cancel₀ (cpow_ne_zero_iff.2 (Or.inl h0))

lemma mordell_inv_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 hτ0)

/-- **Reciprocity of the Mordell integral**:
`h(z/τ; −1/τ) = (−iτ)^{1/2}e^{−πiz²/τ}h(z; τ)`. -/
theorem mordellH_inv (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordellH (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (-(π * I * z ^ 2 / τ)) * mordellH z τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hσ := mordell_inv_im hτ
  have hss := mordell_sqrt_mul_sqrt hτ
  set r : ℂ := (-I * τ) ^ (1 / 2 : ℂ) with hr
  set r' : ℂ := (-I * (-1 / τ)) ^ (1 / 2 : ℂ) with hr'
  have hr0 : r ≠ 0 := left_ne_zero_of_mul_eq_one hss
  have hr'0 : r' ≠ 0 := right_ne_zero_of_mul_eq_one hss
  set k : ℂ → ℂ := fun z ↦ 1 / r * cexp (π * I * z ^ 2 / τ) * mordellH (z / τ) (-1 / τ)
    with hk
  have hk1 : ∀ z, k z + k (z + 1) = mordellH z τ + mordellH (z + 1) τ := by
    intro z
    rw [mordellH_add_one z hτ]
    have h := mordellH_add_tau (z / τ - -1 / τ) hσ
    rw [show z / τ - -1 / τ + -1 / τ = z / τ by ring,
      show z / τ - -1 / τ = (z + 1) / τ by ring] at h
    have e1 : cexp (π * I * (z + 1) ^ 2 / τ) *
        cexp (-(2 * π * I * ((z + 1) / τ)) - π * I * (-1 / τ)) = cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e2 : cexp (π * I * (z + 1) ^ 2 / τ) *
        cexp (-(π * I * ((z + 1) / τ)) - π * I * (-1 / τ) / 4) =
        cexp (π * I * (z + 1 / 2) ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    simp only [hk]
    linear_combination (1 / r * cexp (π * I * (z + 1) ^ 2 / τ)) * h +
      (-(1 / r) * mordellH (z / τ) (-1 / τ)) * e1 + (2 / r) * e2
  have hk2 : ∀ z, k z + cexp (-(2 * π * I * z) - π * I * τ) * k (z + τ) =
      mordellH z τ + cexp (-(2 * π * I * z) - π * I * τ) * mordellH (z + τ) τ := by
    intro z
    rw [mordellH_add_tau z hτ]
    have h := mordellH_add_one (z / τ) hσ
    rw [← hr', show z / τ + 1 = (z + τ) / τ by field_simp] at h
    have e1 : cexp (-(2 * π * I * z) - π * I * τ) * cexp (π * I * (z + τ) ^ 2 / τ) =
        cexp (π * I * z ^ 2 / τ) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e2 : cexp (π * I * z ^ 2 / τ) * cexp (π * I * (z / τ + 1 / 2) ^ 2 / (-1 / τ)) =
        cexp (-(π * I * z) - π * I * τ / 4) := by
      rw [← Complex.exp_add]; congr 1; field_simp; ring
    have e3 : 1 / r * (1 / r') = 1 := by
      rw [one_div, one_div, ← mul_inv, hss, inv_one]
    simp only [hk]
    linear_combination (1 / r * cexp (π * I * z ^ 2 / τ)) * h +
      (1 / r * (mordellH ((z + τ) / τ) (-1 / τ))) * e1 +
      (2 * cexp (π * I * z ^ 2 / τ) * cexp (π * I * (z / τ + 1 / 2) ^ 2 / (-1 / τ))) * e3 +
      2 * e2
  set G : ℂ → ℂ := fun z ↦ (mordellH z τ - k z) * cexp (π * I * z) with hG
  have hGd : Differentiable ℂ G := by
    have hd1 := differentiable_mordellH hτ
    have hd2 : Differentiable ℂ fun z ↦ mordellH (z / τ) (-1 / τ) :=
      (differentiable_mordellH hσ).comp (differentiable_id.div_const τ)
    have hkd : Differentiable ℂ k :=
      ((differentiable_const _).mul (by fun_prop)).mul hd2
    exact (hd1.sub hkd).mul (by fun_prop)
  have hG1 : ∀ z, G (z + 1) = G z := by
    intro z
    simp only [hG]
    rw [show π * I * (z + 1) = π * I * z + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
    linear_combination (cexp (π * I * z)) * hk1 z
  have hG2 : ∀ z, G (z + τ) = cexp (2 * π * I * (z + (τ + 1 / 2))) * G z := by
    intro z
    simp only [hG]
    have e1 : cexp (2 * π * I * (z + (τ + 1 / 2))) =
        -(cexp (2 * π * I * z + π * I * τ) * cexp (π * I * τ)) := by
      rw [show 2 * π * I * (z + (τ + 1 / 2)) = 2 * π * I * z + π * I * τ + π * I * τ + π * I by
        ring, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have e2 : cexp (2 * π * I * z + π * I * τ) * cexp (-(2 * π * I * z) - π * I * τ) = 1 := by
      rw [← Complex.exp_add, show 2 * π * I * z + π * I * τ + (-(2 * π * I * z) - π * I * τ) = 0
        by ring, Complex.exp_zero]
    rw [e1, show π * I * (z + τ) = π * I * z + π * I * τ by ring, Complex.exp_add]
    linear_combination (-(cexp (2 * π * I * z + π * I * τ) * cexp (π * I * z) *
      cexp (π * I * τ))) * hk2 z -
      ((mordellH (z + τ) τ - k (z + τ)) * cexp (π * I * z) * cexp (π * I * τ)) * e2
  have h0 := eq_zero_of_quasi_periodic hGd hτ hG1 hG2 z
  simp only [hG, mul_eq_zero, Complex.exp_ne_zero, or_false, hk] at h0
  have e : cexp (-(π * I * z ^ 2 / τ)) * cexp (π * I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e' : r * (1 / r) = 1 := by field_simp
  linear_combination (-r * cexp (-(π * I * z ^ 2 / τ))) * h0 -
    (r * (1 / r) * mordellH (z / τ) (-1 / τ)) * e - (mordellH (z / τ) (-1 / τ)) * e'

/-! ### The normalised integral `𝔐₀` -/

/-- `𝔐₀(z; τ) = ½e^{2πi(z/2 + 1/4 − τ/8)}h(z + ½ − τ/2; τ)`: the normalisation with
`𝔐₀(z + τ) = e^{2πi(z + τ/2)}(𝔐₀(z) − 1)`. -/
def mordellM (z τ : ℂ) : ℂ :=
  1 / 2 * cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) * mordellH (z + 1 / 2 - τ / 2) τ

theorem differentiable_mordellM {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun z ↦ mordellM z τ := by
  have h : Differentiable ℂ fun z ↦ mordellH (z + 1 / 2 - τ / 2) τ :=
    (differentiable_mordellH hτ).comp (by fun_prop)
  unfold mordellM
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦
    1 / 2 * cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8))).mul h

lemma cexp_eq_neg {a b : ℂ} (h : a = b + π * I) : cexp a = -cexp b := by
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring

lemma cexp_pi_I_div_two : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = (π / 2 : ℂ) * I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- `𝔐₀(z + τ) = e^{2πi(z + τ/2)}(𝔐₀(z) − 1)`. -/
theorem mordellM_add_tau (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordellM (z + τ) τ = cexp (2 * π * I * (z + τ / 2)) * (mordellM z τ - 1) := by
  have h := mordellH_add_tau (z + 1 / 2 - τ / 2) hτ
  rw [show z + 1 / 2 - τ / 2 + τ = z + τ + 1 / 2 - τ / 2 by ring] at h
  have e1 : cexp (2 * π * I * ((z + τ) / 2 + 1 / 4 - τ / 8)) =
      -(cexp (2 * π * I * (z + τ / 2)) * cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) *
        cexp (-(2 * π * I * (z + 1 / 2 - τ / 2)) - π * I * τ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    exact cexp_eq_neg (by ring)
  have e3 : cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) *
      cexp (-(π * I * (z + 1 / 2 - τ / 2)) - π * I * τ / 4) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  unfold mordellM
  linear_combination (1 / 2 * mordellH (z + τ + 1 / 2 - τ / 2) τ) * e1 -
    (1 / 2 * cexp (2 * π * I * (z + τ / 2)) * cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8))) * h -
    cexp (2 * π * I * (z + τ / 2)) * e3

/-- `𝔐₀(z + 1) − 𝔐₀(z) = i(−iτ)^{−1/2}e^{πi(z + 1)²/τ}`. -/
theorem mordellM_add_one (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    mordellM (z + 1) τ - mordellM z τ =
      I / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * (z + 1) ^ 2 / τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := mordellH_add_one (z + 1 / 2 - τ / 2) hτ
  rw [show z + 1 / 2 - τ / 2 + 1 = z + 1 + 1 / 2 - τ / 2 by ring] at h
  have e1 : cexp (2 * π * I * ((z + 1) / 2 + 1 / 4 - τ / 8)) =
      -cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) := cexp_eq_neg (by ring)
  have e4 : cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) *
      cexp (π * I * (z + 1 / 2 - τ / 2 + 1 / 2) ^ 2 / τ) * I =
      cexp (π * I * (z + 1) ^ 2 / τ) := by
    have e5 : cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) *
        cexp (π * I * (z + 1 / 2 - τ / 2 + 1 / 2) ^ 2 / τ) * cexp (π * I / 2) =
        cexp (π * I * (z + 1) ^ 2 / τ) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      field_simp
      ring
    rwa [cexp_pi_I_div_two] at e5
  unfold mordellM
  rw [e1]
  have hI : I * I = -1 := I_mul_I
  linear_combination (-(1 / 2) * cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8))) * h +
    (I / (-I * τ) ^ (1 / 2 : ℂ)) * e4 -
    (cexp (2 * π * I * (z / 2 + 1 / 4 - τ / 8)) *
      cexp (π * I * (z + 1 / 2 - τ / 2 + 1 / 2) ^ 2 / τ) / (-I * τ) ^ (1 / 2 : ℂ)) * hI

end QSeries.AppellLerch
