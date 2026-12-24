module

public import QSeries.Analytic.FaddeevLeading
import Mathlib.Tactic

/-!
# The leading term of Faddeev's integral for complex `x` in the sector `|arg x| ≤ 60°`

The estimates of `FaddeevLeading` (real `x`) for complex `x` with `‖x‖ ≤ ¼` and
`‖x‖ ≤ 2·Re x` (that is `|arg x| ≤ 60°`). On the line `σ = t + i/2` the point `u = πxσ` either
has `‖u‖ ≤ 1` or `‖u‖ ≤ 20·|Re u|` (`cone_line`), and in both cases
`|1/sinh u − 1/u| ≤ 42|u|/(1 + |u|²)` (`norm_inv_sinh_sub_inv_le_cone`). Hence:

* `norm_fadInt_sub_fadLi_le_cone`: `|fadInt x w (1/2) − L(w)/(πx)| ≤ 21π·e^{Re w/2}` for
  `|Im w| ≤ π`;
* `norm_fadInt_sub_fadLi_le_small`: `|fadInt x w (1/2) − L(w)/(πx)| ≤ 42π‖x‖·e^{Re w/2}/ε`
  for `|Im w| ≤ π − ε`.

With `L(w) = −(i/2)·Li₂(−e^w)` these are Lemma F of addendum v16 of the mock theta census on the
whole sector, and the estimate behind Lemma B (ii) of v19.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

/-- `|1/sinh u − 1/u| ≤ 42|u|/(1 + |u|²)` if `‖u‖ ≤ 1` or `‖u‖ ≤ 20·|Re u|`. -/
lemma norm_inv_sinh_sub_inv_le_cone {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ 1 ∨ ‖u‖ ≤ 20 * |u.re|) :
    Complex.sinh u ≠ 0 ∧ ‖(Complex.sinh u)⁻¹ - u⁻¹‖ ≤ 42 * ‖u‖ / (1 + ‖u‖ ^ 2) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rcases le_or_gt ‖u‖ 1 with h1 | h1
  · have hs := norm_sinh_sub_self_le h1
    have hS : 7 / 9 * ‖u‖ ≤ ‖Complex.sinh u‖ := by
      have := norm_sub_norm_le u (u - Complex.sinh u)
      rw [sub_sub_cancel, norm_sub_rev] at this
      nlinarith [pow_le_one₀ hn.le h1 (n := 2)]
    have hS0 : Complex.sinh u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS; nlinarith
    refine ⟨hS0, ?_⟩
    have e : (Complex.sinh u)⁻¹ - u⁻¹ = (u - Complex.sinh u) / (u * Complex.sinh u) := by
      field_simp
    rw [e, norm_div, norm_mul, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ hn.le h1
    calc ‖Complex.sinh u - u‖ * (1 + ‖u‖ ^ 2) ≤ 2 / 9 * ‖u‖ ^ 3 * 2 := by
          gcongr; linarith
      _ ≤ 42 * ‖u‖ * (‖u‖ * (7 / 9 * ‖u‖)) := by nlinarith [pow_pos hn 3]
      _ ≤ 42 * ‖u‖ * (‖u‖ * ‖Complex.sinh u‖) := by gcongr
  · have h20 : ‖u‖ ≤ 20 * |u.re| := hu.resolve_left (not_le.2 h1)
    have hS : ‖u‖ / 20 ≤ ‖Complex.sinh u‖ := by
      have h := norm_sinh_ge u
      have h2 : |u.re| ≤ Real.sinh |u.re| := Real.self_le_sinh_iff.2 (abs_nonneg _)
      rw [Real.sinh_eq] at h2
      linarith
    have hS0 : Complex.sinh u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS; linarith
    refine ⟨hS0, ?_⟩
    have hSp : 0 < ‖Complex.sinh u‖ := norm_pos_iff.2 hS0
    calc ‖(Complex.sinh u)⁻¹ - u⁻¹‖ ≤ ‖(Complex.sinh u)⁻¹‖ + ‖u⁻¹‖ := norm_sub_le _ _
      _ = ‖Complex.sinh u‖⁻¹ + ‖u‖⁻¹ := by rw [norm_inv, norm_inv]
      _ ≤ 20 * ‖u‖⁻¹ + ‖u‖⁻¹ := by
          gcongr
          rw [inv_le_comm₀ hSp (by positivity)]
          calc (20 * ‖u‖⁻¹)⁻¹ = ‖u‖ / 20 := by field_simp
            _ ≤ _ := hS
      _ ≤ 42 * ‖u‖ / (1 + ‖u‖ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hn.ne'
          nlinarith

/-- On the line `σ = t + i/2`, for `‖x‖ ≤ ¼` and `‖x‖ ≤ 2·Re x`, the point `u = πxσ` satisfies
`‖u‖ ≤ 1` or `‖u‖ ≤ 20·|Re u|`. -/
lemma cone_line {x : ℂ} (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) (t : ℝ) :
    ‖(π : ℂ) * x * halfPt t‖ ≤ 1 ∨
      ‖(π : ℂ) * x * halfPt t‖ ≤ 20 * |((π : ℂ) * x * halfPt t).re| := by
  set u := (π : ℂ) * x * halfPt t
  rcases le_or_gt ‖u‖ 1 with h | h
  · exact Or.inl h
  right
  have hpi0 := Real.pi_pos
  have hpi := Real.pi_lt_d2
  have hnu : ‖u‖ = π * ‖x‖ * ‖halfPt t‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi0.le]
  have hre : u.re = π * (x.re * t - x.im / 2) := by
    simp only [u, halfPt, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im]
    norm_num; ring
  have h4 := normSq_halfPt t
  have hsq : 1 < π ^ 2 * ‖x‖ ^ 2 * (t ^ 2 + 1 / 4) := by
    have : 1 < ‖u‖ ^ 2 := by nlinarith
    rwa [hnu, mul_pow, mul_pow, h4] at this
  have hxn := norm_nonneg x
  have hpx : π ^ 2 * ‖x‖ ^ 2 ≤ 3.15 ^ 2 * (1 / 4) ^ 2 := by
    have h1 : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ hpi0.le hpi.le 2
    have h2 : ‖x‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hxn hx 2
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have ht : 1.36 < t ^ 2 := by nlinarith
  have hta : 1.16 < |t| := by nlinarith [sq_abs t, abs_nonneg t]
  have hxi : |x.im| ≤ ‖x‖ := abs_im_le_norm x
  have hxr : 0 ≤ x.re := by linarith
  have hlow : ‖x‖ * (|t| - 1) / 2 ≤ |x.re * t - x.im / 2| := by
    have h1 : x.re * |t| - |x.im| / 2 ≤ |x.re * t - x.im / 2| := by
      have e : x.re * |t| - |x.im| / 2 = |x.re * t| - |x.im / 2| := by
        rw [abs_mul, abs_of_nonneg hxr, abs_div, abs_two]
      rw [e]; exact abs_sub_abs_le_abs_sub _ _
    nlinarith [abs_nonneg t]
  have hσ : ‖halfPt t‖ ≤ 10 * (|t| - 1) := by
    have h5 : ‖halfPt t‖ ^ 2 ≤ (10 * (|t| - 1)) ^ 2 := by rw [h4]; nlinarith [sq_abs t]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 h5
  rw [hnu, hre, abs_mul, abs_of_pos hpi0]
  calc π * ‖x‖ * ‖halfPt t‖ ≤ π * ‖x‖ * (10 * (|t| - 1)) := by gcongr
    _ = 20 * (π * (‖x‖ * (|t| - 1) / 2)) := by ring
    _ ≤ 20 * (π * |x.re * t - x.im / 2|) := by gcongr

lemma half_lt_inv_re_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) :
    (1 / 2 : ℝ) < (x⁻¹).re := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [inv_re, Complex.normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  nlinarith

/-- The remainder integrand `f(t) − g(t)/(πx)` of `fadInt x w (1/2) − L(w)/(πx)`: integrable,
with the pointwise bound `|e^{−iwσ}|/(4|σ|·|sinh πσ|)·42|u|/(1 + |u|²)`, `u = πxσ`. -/
lemma fadInt_sub_fadLi_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hw : |w.im| ≤ π) :
    ∃ r : ℝ → ℂ, Integrable r ∧ fadInt x w (1 / 2) - fadLi w / (π * x) = ∫ t, r t ∧
      ∀ t, ‖r t‖ ≤ ‖cexp (-(I * w * halfPt t))‖ /
        (4 * ‖halfPt t‖ * ‖Complex.sinh (π * halfPt t)‖) *
        (42 * ‖(π : ℂ) * x * halfPt t‖ / (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hπx : (0 : ℝ) < π * ‖x‖ := by positivity
  have hπx0 : ((π : ℂ) * x) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hpi.ne') hx0
  have hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  set f : ℝ → ℂ := fun t ↦ cexp (-(I * w * (t + (1 / 2 : ℝ) * I))) / fadDen x (1 / 2) t
  set g : ℝ → ℂ := fun t ↦
    cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t))
  set r : ℝ → ℂ := fun t ↦ f t - g t / (π * x)
  have hf : Continuous f := continuous_fad_integrand (by norm_num) hc1 hcx w
  have hg : Integrable g := integrable_fadLi_integrand hw
  have hr : ∀ t, ‖r t‖ ≤ ‖cexp (-(I * w * halfPt t))‖ /
      (4 * ‖halfPt t‖ * ‖Complex.sinh (π * halfPt t)‖) *
      (42 * ‖(π : ℂ) * x * halfPt t‖ / (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)) := by
    intro t
    set σ := halfPt t
    set S := Complex.sinh (π * σ)
    set u : ℂ := π * x * σ
    have hσ0 : σ ≠ 0 := halfPt_ne_zero t
    have hS0 : S ≠ 0 := sinh_halfPt_ne_zero t
    have hu0 : u ≠ 0 := mul_ne_zero hπx0 hσ0
    obtain ⟨hsu, hr₁⟩ := norm_inv_sinh_sub_inv_le_cone hu0 (cone_line hx hcone t)
    have e : r t = cexp (-(I * w * σ)) * ((Complex.sinh u)⁻¹ - u⁻¹) / (4 * σ * S) := by
      simp only [r, f, g, fadDen]
      change cexp (-(I * w * σ)) / (4 * σ * S * Complex.sinh u) -
        cexp (-(I * w * σ)) / (4 * σ ^ 2 * S) / (π * x) = _
      have hu : u = π * x * σ := rfl
      have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
      rw [hu]; ring
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have e2 : ‖cexp (-(I * w * σ))‖ * ‖(Complex.sinh u)⁻¹ - u⁻¹‖ / (4 * ‖σ‖ * ‖S‖) =
        ‖cexp (-(I * w * σ))‖ / (4 * ‖σ‖ * ‖S‖) * ‖(Complex.sinh u)⁻¹ - u⁻¹‖ := by ring
    rw [e2]
    gcongr
  -- integrability from the bound `21π‖x‖e^{Re w/2}/(1 + (π‖x‖t)²)`
  set B : ℝ → ℝ := fun t ↦ 21 * π * ‖x‖ * Real.exp (w.re / 2) * (1 + (π * ‖x‖ * t) ^ 2)⁻¹
  have hB : Integrable B :=
    (integrable_inv_one_add_sq.comp_mul_left' hπx.ne').const_mul
      (21 * π * ‖x‖ * Real.exp (w.re / 2))
  have hrB : ∀ t, ‖r t‖ ≤ B t := by
    intro t
    refine (hr t).trans ?_
    have hσn : 0 < ‖halfPt t‖ := norm_pos_iff.2 (halfPt_ne_zero t)
    have hnu : ‖(π : ℂ) * x * halfPt t‖ = π * ‖x‖ * ‖halfPt t‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hE := norm_exp_div_sinh_le hw t
    have hsq : (π * ‖x‖ * t) ^ 2 ≤ ‖(π : ℂ) * x * halfPt t‖ ^ 2 := by
      have h4 : ‖halfPt t‖ ^ 2 = t ^ 2 + 1 / 4 := normSq_halfPt t
      rw [hnu, mul_pow, mul_pow (π * ‖x‖), h4]; nlinarith [sq_nonneg (π * ‖x‖)]
    calc _ ≤ Real.exp (w.re / 2) / (2 * ‖halfPt t‖) *
          (42 * ‖(π : ℂ) * x * halfPt t‖ / (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)) := by gcongr
      _ = 21 * π * ‖x‖ * Real.exp (w.re / 2) * (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)⁻¹ := by
          rw [hnu]; field_simp; ring
      _ ≤ B t := by simp only [B]; gcongr
  have hrI : Integrable r :=
    hB.mono' ((hf.sub ((continuous_fadLi_integrand w).div_const _)).aestronglyMeasurable)
      (Eventually.of_forall hrB)
  have hfI : Integrable f := by
    have : f = fun t ↦ g t / (π * x) + r t := by ext t; simp only [r]; ring
    rw [this]; exact (hg.div_const _).add hrI
  refine ⟨r, hrI, ?_, hr⟩
  simp only [r]
  rw [integral_sub hfI (hg.div_const _), integral_div]
  rfl

/-- **Faddeev's integral minus its leading term, complex `x`**: for `‖x‖ ≤ ¼`,
`‖x‖ ≤ 2·Re x` (`|arg x| ≤ 60°`) and `|Im w| ≤ π`,
`|fadInt x w (1/2) − L(w)/(πx)| ≤ 21π·e^{Re w/2}`. -/
theorem norm_fadInt_sub_fadLi_le_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4)
    (hcone : ‖x‖ ≤ 2 * x.re) {w : ℂ} (hw : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) - fadLi w / (π * x)‖ ≤ 21 * π * Real.exp (w.re / 2) := by
  obtain ⟨r, hrI, e, hr⟩ := fadInt_sub_fadLi_cone hx0 hx hcone hw
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hπx : (0 : ℝ) < π * ‖x‖ := by positivity
  set B : ℝ → ℝ := fun t ↦ 21 * π * ‖x‖ * Real.exp (w.re / 2) * (1 + (π * ‖x‖ * t) ^ 2)⁻¹
  have hB : Integrable B :=
    (integrable_inv_one_add_sq.comp_mul_left' hπx.ne').const_mul
      (21 * π * ‖x‖ * Real.exp (w.re / 2))
  have hrB : ∀ t, ‖r t‖ ≤ B t := by
    intro t
    refine (hr t).trans ?_
    have hσn : 0 < ‖halfPt t‖ := norm_pos_iff.2 (halfPt_ne_zero t)
    have hnu : ‖(π : ℂ) * x * halfPt t‖ = π * ‖x‖ * ‖halfPt t‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hE := norm_exp_div_sinh_le hw t
    have hsq : (π * ‖x‖ * t) ^ 2 ≤ ‖(π : ℂ) * x * halfPt t‖ ^ 2 := by
      have h4 : ‖halfPt t‖ ^ 2 = t ^ 2 + 1 / 4 := normSq_halfPt t
      rw [hnu, mul_pow, mul_pow (π * ‖x‖), h4]; nlinarith [sq_nonneg (π * ‖x‖)]
    calc _ ≤ Real.exp (w.re / 2) / (2 * ‖halfPt t‖) *
          (42 * ‖(π : ℂ) * x * halfPt t‖ / (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)) := by gcongr
      _ = 21 * π * ‖x‖ * Real.exp (w.re / 2) * (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2)⁻¹ := by
          rw [hnu]; field_simp; ring
      _ ≤ B t := by simp only [B]; gcongr
  have hBint : ∫ t, B t = 21 * π * Real.exp (w.re / 2) := by
    simp only [B]
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (π * ‖x‖)
    rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hπx), smul_eq_mul]
    field_simp
  rw [e]
  calc ‖∫ t, r t‖ ≤ ∫ t, B t := norm_integral_le_of_norm_le hB (Eventually.of_forall hrB)
    _ = _ := hBint

/-- **The remainder is `O(‖x‖)` away from the edges of the strip**: for `‖x‖ ≤ ¼`,
`‖x‖ ≤ 2·Re x`, `0 < ε` and `|Im w| ≤ π − ε`,
`|fadInt x w (1/2) − L(w)/(πx)| ≤ 42π‖x‖·e^{Re w/2}/ε`. -/
theorem norm_fadInt_sub_fadLi_le_small {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4)
    (hcone : ‖x‖ ≤ 2 * x.re) {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : |w.im| ≤ π - ε) :
    ‖fadInt x w (1 / 2) - fadLi w / (π * x)‖ ≤ 42 * π * ‖x‖ * Real.exp (w.re / 2) / ε := by
  have hpi := Real.pi_pos
  obtain ⟨r, hrI, e, hr⟩ := fadInt_sub_fadLi_cone hx0 hx hcone (w := w) (by linarith)
  set B : ℝ → ℝ := fun t ↦ 21 * π * ‖x‖ * Real.exp (w.re / 2) * Real.exp (-(ε * |t|))
  have hB : Integrable B :=
    (integrable_exp_neg_mul_abs hε).const_mul (21 * π * ‖x‖ * Real.exp (w.re / 2))
  have hrB : ∀ t, ‖r t‖ ≤ B t := by
    intro t
    refine (hr t).trans ?_
    have hσn : 0 < ‖halfPt t‖ := norm_pos_iff.2 (halfPt_ne_zero t)
    have hnu : ‖(π : ℂ) * x * halfPt t‖ = π * ‖x‖ * ‖halfPt t‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hc := Real.cosh_pos (π * t)
    have h42 : 42 * ‖(π : ℂ) * x * halfPt t‖ / (1 + ‖(π : ℂ) * x * halfPt t‖ ^ 2) ≤
        42 * (π * ‖x‖ * ‖halfPt t‖) := by
      rw [div_le_iff₀ (by positivity), ← hnu]
      nlinarith [norm_nonneg ((π : ℂ) * x * halfPt t), sq_nonneg ‖(π : ℂ) * x * halfPt t‖]
    have hexp : Real.exp (w.im * t + 1 / 2 * w.re) ≤
        Real.exp (w.re / 2) * Real.exp (-(ε * |t|)) * Real.exp (π * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : w.im * t ≤ (π - ε) * |t| := by
        calc w.im * t ≤ |w.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ (π - ε) * |t| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
      linarith
    have h2 := exp_le_two_cosh t
    rw [norm_cexp_halfPt, norm_sinh_halfPt]
    calc _ ≤ Real.exp (w.im * t + 1 / 2 * w.re) / (4 * ‖halfPt t‖ * Real.cosh (π * t)) *
          (42 * (π * ‖x‖ * ‖halfPt t‖)) := by gcongr
      _ = 21 * π * ‖x‖ * Real.exp (w.im * t + 1 / 2 * w.re) / (2 * Real.cosh (π * t)) := by
          field_simp; ring
      _ ≤ 21 * π * ‖x‖ * (Real.exp (w.re / 2) * Real.exp (-(ε * |t|)) *
          (2 * Real.cosh (π * t))) / (2 * Real.cosh (π * t)) := by
          gcongr
          exact hexp.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = B t := by simp only [B]; field_simp
  rw [e]
  calc ‖∫ t, r t‖ ≤ ∫ t, B t := norm_integral_le_of_norm_le hB (Eventually.of_forall hrB)
    _ = _ := by
      simp only [B]; rw [integral_const_mul, integral_exp_neg_mul_abs hε]; field_simp; norm_num

end QSeries.Analytic
