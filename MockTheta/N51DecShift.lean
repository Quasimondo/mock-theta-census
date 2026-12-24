module

public import MockTheta.N43J
public import MockTheta.N49B
public import MockTheta.N46G0
import Mathlib.Tactic

/-!
# The integral `I(u)` at real `x`: shifting `e^{−iδ}ℝ` to a horizontal line

Real `0 < x ≤ ¼`, `b = √x`, `Ψ = n29_Psi x c` (`c = n29_c x`) the continuation of `1/Φ_b`,
`F(y) = e^{−πiy² + 2πuy}·Ψ(y)` (`n51_dF`), `I(u) = n29_FI δ x u = ∫_L F` along
`L = e^{−iδ}ℝ`, `0 < δ < π/2`.

* `n51_ds_good`: points with `Im y > −1/(2b)` are not zeros of `Φ_b`;
* `n51_ds_strip`: `Ψ` is bounded on `{Re y ≤ 0, |Im y| < 1/(2b)}` (Lemma B (i), via the height
  independence of `Ψ` and `n49_B_left`);
* `n51_ds_bound`: with `P = r·e^{−iδ}`, `r = −h/sin δ` (`Im P = h`), `F` decays like
  `e^{−κ(p+q)}` on the closed sectors `P + p·e^{−iδ} + q` and `P − p·e^{−iδ} − q`, `p, q ≥ 0`,
  when `−1/(2b) < h < 0`, `u > 0`, `h + u > 0`, `2h + u < 0`;
* `n51_ds_shift`: then `I(u) = ∫_ℝ F(s + ih) ds` (absolutely convergent): the two halves of `L`
  are rotated about `P` onto the horizontal line through `P`
  (`ray_rotate_of_sector_bound_exp`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N39 MockTheta.N43 MockTheta.N49
  MockTheta.N46 MockTheta.V189 QSeries.Analytic

/-- `F(y) = e^{−πiy² + 2πuy}·Ψ(y)`, the integrand of `I(u)` at real `x`. -/
def n51_dF (x : ℝ) (u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n29_Psi x (n29_c x) y

/-- The point `P = r·e^{−iδ}`, `r = −h/sin δ`, of `e^{−iδ}ℝ` at height `Im P = h`. -/
def n51_dsP (δ h : ℝ) : ℂ := ((-h / Real.sin δ : ℝ) : ℂ) * cexp (-(δ * I))

/-- Points above `Im y = −1/(2b)` are not zeros of `Φ_b` (real `x > 0`). -/
lemma n51_ds_good {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : -(1 / (2 * Real.sqrt x)) < y.im) :
    n29_good x y := by
  intro m n hmn
  rw [n29_b_real hx] at hmn
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have e : ((m : ℂ) + 1 / 2) / (β : ℂ) + ((n : ℂ) + 1 / 2) * β =
      ((((m : ℝ) + 1 / 2) / β + ((n : ℝ) + 1 / 2) * β : ℝ) : ℂ) := by push_cast; ring
  rw [e] at hmn
  have him := congrArg Complex.im hmn
  simp only [neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul,
    zero_add] at him
  have h1 : 1 / (2 * β) ≤ ((m : ℝ) + 1 / 2) / β := by
    rw [div_le_div_iff₀ (by positivity) hβ]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have h2 : 0 < ((n : ℝ) + 1 / 2) * β := by positivity
  linarith

lemma n51_ds_diff {x : ℝ} (u : ℂ) {y : ℂ} (hx : 0 < x) (hg : n29_good x y) :
    DifferentiableAt ℂ (n51_dF x u) y := by
  have hslit : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)
  have hP : DifferentiableAt ℂ (fun y ↦ n34_e_iPhi x y) y :=
    (n39_iPhi_diff hslit hg).comp y (f := fun y : ℂ ↦ ((x : ℂ), y)) (by fun_prop)
  have e : n51_dF x u = fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n34_e_iPhi x y := by
    funext y; rw [n51_dF, n43_iPhi_real]
  rw [e]
  exact (by fun_prop : DifferentiableAt ℂ
    (fun y : ℂ ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) y).mul hP

lemma n51_ds_norm (x u : ℝ) (y : ℂ) : ‖n51_dF x u y‖ =
    Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) * ‖n29_Psi x (n29_c x) y‖ := by
  rw [n51_dF, norm_mul, Complex.norm_exp, n43_re_quad]

/-- **`Ψ` is bounded on the left half of the strip `|Im y| < 1/(2b)`** (Lemma B (i)). -/
theorem n51_ds_strip {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℂ, y.re ≤ 0 → |y.im| < 1 / (2 * Real.sqrt x) →
      ‖n29_Psi x (n29_c x) y‖ ≤ K := by
  have hpi := Real.pi_pos
  set β := Real.sqrt x
  have hβ : 0 < β := Real.sqrt_pos.2 hx
  have hb : z9_b (x : ℂ) = β := n29_b_real hx
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hxinv : 0 < ((x : ℂ)⁻¹).re := by rw [← ofReal_inv, ofReal_re]; positivity
  obtain ⟨hc, hc1, hcx⟩ := n29_c_valid hxinv
  have hhalf : (1 / 2 : ℝ) < ((x : ℂ)⁻¹).re := by
    rw [← ofReal_inv, ofReal_re]
    have : (4 : ℝ) ≤ x⁻¹ := by rw [le_inv_comm₀ (by norm_num) hx]; linarith
    linarith
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  refine ⟨Real.exp (21 * π) * Real.exp (π ^ 2 / 6 / (2 * π * x)), by positivity,
    fun y hre him ↦ ?_⟩
  have hg : n29_good x y := n51_ds_good hx (by rw [abs_lt] at him; linarith)
  rw [n34_e_Psi_indep hxr hc hc1 hcx (by norm_num) (by norm_num) hhalf hg]
  set w : ℂ := 2 * π * z9_b x * y with hw_def
  have hb0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hyw : y = w / (2 * π * z9_b x) := by rw [hw_def, hb]; field_simp
  have hw' : w = ((2 * π * β : ℝ) : ℂ) * y := by rw [hw_def, hb]; push_cast; ring
  have hwim : w.im = 2 * π * β * y.im := by rw [hw', im_ofReal_mul]
  have hwre : w.re = 2 * π * β * y.re := by rw [hw', re_ofReal_mul]
  have hw : |w.im| < π := by
    rw [hwim, abs_mul, abs_of_pos (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at him
    nlinarith
  rw [hyw, n49_Psi_strip hxr hw]
  refine (n49_B_left hx0 (by rw [hxn]; exact hx4) (by rw [hxn]; simp; linarith)
    (by rw [hwre]; have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * β) (neg_nonneg.2 hre)
        linarith) hw.le).trans ?_
  gcongr
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, hwre]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hre)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
  have ht : ‖(-2 * π * I * (x : ℂ))‖ = 2 * π * x := by
    rw [show (-2 * π * I * (x : ℂ)) = ((-2 * π * x : ℝ) : ℂ) * I by push_cast; ring, norm_mul,
      norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]
    ring
  rw [norm_div, ht, n49_Li2c_eq_Li2_disc hn]
  gcongr
  exact n46_norm_Li2_le hn

/-- **The bound on the two closed sectors about `P`**: `|F| ≤ Ce^{−κ(p+q)}` at
`P + p·e^{−iδ} + q` and at `P − p·e^{−iδ} − q`, `p, q ≥ 0`, `p + q ≥ R₀`. -/
theorem n51_ds_bound {x δ u h : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) (hh : -(1 / (2 * Real.sqrt x)) < h) (hh0 : h < 0) (hu : 0 < u)
    (hhu : 0 < h + u) (h2hu : 2 * h + u < 0) :
    ∃ C κ R₀ : ℝ, 0 < κ ∧ ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → R₀ ≤ p + q →
      ‖n51_dF x u (n51_dsP δ h + p * cexp (-(δ * I)) + q * 1)‖ ≤
        C * Real.exp (-(κ * (p + q))) ∧
      ‖n51_dF x u (n51_dsP δ h + p * (-cexp (-(δ * I))) + q * (-1))‖ ≤
        C * Real.exp (-(κ * (p + q))) := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, c₀, hc₀, S, hL⟩ := n43_left_bound hx hδ.le hδ2
  obtain ⟨c₀', hc₀', S', hR⟩ := n43_right_bound hx hδ.le hδ2
  obtain ⟨K, hK, hS⟩ := n51_ds_strip hx hx4
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hcos1 := Real.cos_le_one δ
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set r := -h / Real.sin δ with hr_def
  have hr : 0 < r := div_pos (by linarith) hsin
  have hrs : r * Real.sin δ = -h := by rw [hr_def]; field_simp
  set e := cexp (-(δ * I))
  have hP : n51_dsP δ h = (r : ℂ) * e := rfl
  have here : e.re = Real.cos δ := n43_e_re δ
  have heim : e.im = -Real.sin δ := by simp [e, Complex.exp_im, Real.sin_neg]
  have he1 : ‖e‖ = 1 := n43_e_norm δ
  set κ := 2 * π * Real.cos δ * min (h + u) (-(2 * h + u))
  have hmin : 0 < min (h + u) (-(2 * h + u)) := lt_min hhu (by linarith)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 2 * π * Real.cos δ * (h + u) := by
    simp only [κ]; gcongr; exact min_le_left _ _
  have hκ2 : κ ≤ 2 * π * Real.cos δ * (-(2 * h + u)) := by
    simp only [κ]; gcongr; exact min_le_right _ _
  set B := max (max (1 / c₀') C₁) K
  have hB1 : 1 / c₀' ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2 : C₁ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB3 : K ≤ B := le_max_right _ _
  have hB0 : 0 < B := lt_of_lt_of_le hK hB3
  set A := 2 * π * u * (r * Real.cos δ)
  have hA : 0 ≤ A := by positivity
  refine ⟨B * Real.exp A, κ, max S' 0 / Real.cos δ + r + 1, hκ, fun p q hp hq hpq ↦ ?_⟩
  have hS0 : max S' 0 ≤ Real.cos δ * (p + q) := by
    have h1 : max S' 0 / Real.cos δ ≤ p + q := by
      have := le_max_right S' 0; nlinarith
    rwa [div_le_iff₀ hcos, mul_comm] at h1
  have hpqr : r + 1 ≤ p + q := by
    have : 0 ≤ max S' 0 / Real.cos δ := div_nonneg (le_max_right _ _) hcos.le
    linarith
  -- the final estimate shared by all cases
  have fin : ∀ y : ℂ, ∀ E D : ℝ, E ≤ A - κ * (p + q) → 0 ≤ D → D ≤ B →
      ‖n51_dF x u y‖ ≤ Real.exp E * D → ‖n51_dF x u y‖ ≤ B * Real.exp A *
        Real.exp (-(κ * (p + q))) := by
    intro y E D hE hD0 hD hy
    refine hy.trans ?_
    calc Real.exp E * D ≤ Real.exp (A - κ * (p + q)) * B :=
          mul_le_mul (Real.exp_le_exp.2 hE) hD hD0 (Real.exp_pos _).le
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  constructor
  · -- the lower right sector
    set y := n51_dsP δ h + p * e + q * 1
    have hyre : y.re = r * Real.cos δ + p * Real.cos δ + q := by
      simp only [y, hP, add_re, re_ofReal_mul, here, mul_one, ofReal_re]
    have hyim : y.im = h - p * Real.sin δ := by
      simp only [y, hP, add_im, im_ofReal_mul, heim, mul_one, ofReal_im]
      nlinarith
    have hyn : ‖y‖ ≤ r + p + q := by
      have e1 : y = ((r + p : ℝ) : ℂ) * e + (q : ℂ) := by simp only [y, hP]; push_cast; ring
      rw [e1]; refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, he1, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hq]
    have hq1 := mul_nonneg hq (sub_nonneg.2 hcos1)
    have hrc : 0 < r * Real.cos δ := mul_pos hr hcos
    have hpc : 0 ≤ p * Real.cos δ := mul_nonneg hp hcos.le
    have hX : Real.cos δ * (p + q) ≤ y.re := by rw [hyre]; linarith
    have hrepos : 0 < y.re := by rw [hyre]; linarith
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hrepos; exact lt_irrefl _ hrepos
    have hcosn : Real.cos δ * ‖y‖ ≤ y.re := by
      have := mul_le_mul_of_nonneg_left hyn hcos.le
      rw [hyre]; linarith
    have hr' := hR y hy0 hcosn (by rw [hyim]; nlinarith)
      (le_trans (le_max_left _ _) (hS0.trans (hX.trans (re_le_norm y))))
    have hPsi : ‖n29_Psi x (n29_c x) y‖ ≤ Real.exp (2 * π * y.re * y.im) * (1 / c₀') := by
      have hq : ‖cexp (π * I * y ^ 2)‖ = Real.exp (-(2 * π * y.re * y.im)) := by
        rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im, sq]; ring
      rw [norm_mul, hq] at hr'
      have h3 : Real.exp (2 * π * y.re * y.im) * Real.exp (-(2 * π * y.re * y.im)) = 1 := by
        rw [← Real.exp_add]; simp
      calc ‖n29_Psi x (n29_c x) y‖ = Real.exp (2 * π * y.re * y.im) *
            (Real.exp (-(2 * π * y.re * y.im)) * ‖n29_Psi x (n29_c x) y‖) := by
            rw [← mul_assoc, h3, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le
    refine fin y (4 * π * y.re * y.im + 2 * π * u * y.re) (1 / c₀') ?_ (by positivity) hB1 ?_
    · have h1 : y.re * y.im ≤ y.re * h := by
        have := mul_nonneg hrepos.le (mul_nonneg hp hsin.le)
        rw [hyim, mul_sub]; linarith
      have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * π)
      have h2 : 2 * π * (2 * h + u) * y.re ≤ 2 * π * (2 * h + u) * (Real.cos δ * (p + q)) :=
        mul_le_mul_of_nonpos_left hX (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2hu.le)
      have h3 := mul_le_mul_of_nonneg_right hκ2 (by linarith : (0 : ℝ) ≤ p + q)
      linarith
    · rw [n51_ds_norm]
      calc Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) * ‖n29_Psi x (n29_c x) y‖ ≤
          Real.exp (2 * π * y.re * y.im + 2 * π * u * y.re) *
            (Real.exp (2 * π * y.re * y.im) * (1 / c₀')) :=
            mul_le_mul_of_nonneg_left hPsi (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · -- the upper left sector
    set y := n51_dsP δ h + p * (-e) + q * (-1)
    have hyre : y.re = r * Real.cos δ - p * Real.cos δ - q := by
      simp only [y, hP, add_re, re_ofReal_mul, neg_re, here, mul_neg, mul_one,
        ofReal_re]; ring
    have hyim : y.im = h + p * Real.sin δ := by
      simp only [y, hP, add_im, im_ofReal_mul, neg_im, heim, mul_neg, mul_one, ofReal_im,
        neg_zero]
      linarith
    have hq1 := mul_nonneg hq (sub_nonneg.2 hcos1)
    have hrc : 0 < r * Real.cos δ := mul_pos hr hcos
    have hX : y.re ≤ r * Real.cos δ - Real.cos δ * (p + q) := by rw [hyre]; linarith
    have hreneg : y.re < 0 := by
      have := mul_le_mul_of_nonneg_left hpqr hcos.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right hκ1 (by linarith : (0 : ℝ) ≤ p + q)
    have hpos : (0 : ℝ) ≤ 2 * π := by positivity
    rcases le_or_gt r p with hpr | hpr
    · -- `Im y ≥ 0`: the left wedge
      have hyim0 : 0 ≤ y.im := by
        have := mul_le_mul_of_nonneg_right hpr hsin.le
        rw [hyim]; linarith
      have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hreneg; exact lt_irrefl _ hreneg
      have hyn : ‖y‖ ≤ (p - r) + q := by
        have hy' : y = -(((p - r : ℝ) : ℂ) * e + q) := by
          simp only [y, hP]; push_cast; ring
        rw [hy', norm_neg]
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, he1, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hq]
      have hcosn : Real.cos δ * ‖y‖ ≤ -y.re := by
        have := mul_le_mul_of_nonneg_left hyn hcos.le
        have := mul_nonneg (sub_nonneg.2 hpr) (sub_nonneg.2 hcos1)
        rw [hyre]; linarith
      have hl := (hL y hy0 hcosn hyim0).1
      have hE : 2 * π * u * y.re ≤ A - κ * (p + q) := by
        have h3 := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * π * u)
        have h4 : 0 ≤ 2 * π * (-h) * (Real.cos δ * (p + q)) :=
          mul_nonneg (mul_nonneg hpos (by linarith)) (by positivity)
        simp only [A]; linarith
      refine fin y (2 * π * u * y.re) C₁ hE hC₁.le hB2 ?_
      rw [n51_ds_norm]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) hl (norm_nonneg _) (Real.exp_pos _).le
      have := mul_nonneg hpos (mul_nonneg (neg_nonneg.2 hreneg.le) hyim0)
      linarith
    · -- `h ≤ Im y < 0`: the strip, Lemma B (i)
      have hyim1 : y.im < 0 := by
        have := mul_lt_mul_of_pos_right hpr hsin
        rw [hyim]; linarith
      have hyim2 : h ≤ y.im := by
        have := mul_nonneg hp hsin.le
        rw [hyim]; linarith
      have hs := hS y hreneg.le (by rw [abs_lt]; constructor <;> linarith)
      have hE : 2 * π * u * y.re + 2 * π * h * y.re ≤ A - κ * (p + q) := by
        have h3 := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * π * (h + u))
        have h4 : 0 ≤ 2 * π * (-h) * (r * Real.cos δ) :=
          mul_nonneg (mul_nonneg hpos (by linarith)) hrc.le
        simp only [A]; linarith
      refine fin y (2 * π * u * y.re + 2 * π * h * y.re) K hE hK.le hB3 ?_
      rw [n51_ds_norm]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) hs (norm_nonneg _) (Real.exp_pos _).le
      have := mul_nonneg hpos (mul_nonneg (neg_nonneg.2 hreneg.le) (sub_nonneg.2 hyim2))
      linarith

/-- **The contour shift**: for real `0 < x ≤ ¼`, `0 < δ < π/2`, `−1/(2√x) < h < 0`, `u > 0`,
`h + u > 0`, `2h + u < 0`, the integral `I(u) = n29_FI δ x u` of
`F(y) = e^{−πiy² + 2πuy}·Ψ(y)` along `e^{−iδ}ℝ` equals the absolutely convergent integral of `F`
along the horizontal line `Im y = h`. -/
theorem n51_ds_shift {x δ u h : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) (hh : -(1 / (2 * Real.sqrt x)) < h) (hh0 : h < 0) (hu : 0 < u)
    (hhu : 0 < h + u) (h2hu : 2 * h + u < 0) :
    Integrable (fun s : ℝ ↦ n51_dF x u (s + h * I)) ∧
    n29_FI δ x u = ∫ s : ℝ, n51_dF x u (s + h * I) := by
  obtain ⟨C, κ, R₀, hκ, hB⟩ := n51_ds_bound hx hx4 hδ hδ2 hh hh0 hu hhu h2hu
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set r := -h / Real.sin δ with hr_def
  have hr : 0 < r := div_pos (by linarith) hsin
  have hrs : r * Real.sin δ = -h := by rw [hr_def]; field_simp
  set e := cexp (-(δ * I))
  set P := n51_dsP δ h
  have hP : P = (r : ℂ) * e := rfl
  have here : e.re = Real.cos δ := n43_e_re δ
  have heim : e.im = -Real.sin δ := by simp [e, Complex.exp_im, Real.sin_neg]
  have he1 : ‖e‖ = 1 := n43_e_norm δ
  have hPim : P.im = h := by rw [hP, im_ofReal_mul, heim]; linarith
  -- holomorphy on the two closed sectors
  have hdR : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q →
      DifferentiableAt ℂ (n51_dF x u) (P + p * e + q * 1) := fun p hp q hq ↦ by
    refine n51_ds_diff _ hx (n43_good hx (Or.inl ?_))
    have hre : (P + p * e + q * 1).re = r * Real.cos δ + p * Real.cos δ + q := by
      simp only [hP, add_re, re_ofReal_mul, here, mul_one, ofReal_re]
    have := mul_pos hr hcos
    have := mul_nonneg hp hcos.le
    rw [hre]; linarith
  have hdL : ∀ p : ℝ, 0 ≤ p → ∀ q : ℝ, 0 ≤ q →
      DifferentiableAt ℂ (n51_dF x u) (P + p * (-e) + q * (-1)) := fun p hp q hq ↦ by
    refine n51_ds_diff _ hx (n51_ds_good hx ?_)
    have him : (P + p * (-e) + q * (-1)).im = h + p * Real.sin δ := by
      simp only [hP, add_im, im_ofReal_mul, neg_im, heim, mul_neg, mul_one, ofReal_im,
        neg_zero]
      linarith
    have := mul_nonneg hp hsin.le
    rw [him]; linarith
  have rotR := ray_rotate_of_sector_bound_exp hdR hκ (C := C) (R₀ := R₀) fun p q hp hq h ↦
    (hB p q hp hq h).1
  have rotL := ray_rotate_of_sector_bound_exp hdL hκ (C := C) (R₀ := R₀) fun p q hp hq h ↦
    (hB p q hp hq h).2
  -- integrability of the two lines through `P`
  have hlineE : Integrable (fun t : ℝ ↦ n51_dF x u (P + t * e) * e) := by
    refine integrable_of_bound_exp_abs (C := C) (κ := κ) (R₀ := max R₀ 0) ?_ hκ fun t ht ↦ ?_
    · refine continuous_iff_continuousAt.2 fun t ↦ ?_
      have hd : DifferentiableAt ℂ (n51_dF x u) (P + t * e) := by
        rcases le_or_gt 0 t with h | h
        · have := hdR t h 0 le_rfl; simpa using this
        · have := hdL (-t) (by linarith) 0 le_rfl; simpa using this
      exact (hd.continuousAt.comp (f := fun t : ℝ ↦ P + t * e) (by fun_prop)).mul
        continuousAt_const
    · rw [norm_mul, he1, mul_one]
      have hR := (le_max_left R₀ 0).trans ht
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at hR ⊢
        have := (hB t 0 h le_rfl (by linarith)).1
        simpa using this
      · rw [abs_of_neg h] at hR ⊢
        have := (hB (-t) 0 (by linarith) le_rfl (by linarith)).2
        simpa using this
  have hline1 : Integrable (fun t : ℝ ↦ n51_dF x u (P + t * 1) * 1) := by
    refine integrable_of_bound_exp_abs (C := C) (κ := κ) (R₀ := max R₀ 0) ?_ hκ fun t ht ↦ ?_
    · refine continuous_iff_continuousAt.2 fun t ↦ ?_
      have hd : DifferentiableAt ℂ (n51_dF x u) (P + t * 1) := by
        rcases le_or_gt 0 t with h | h
        · have := hdR 0 le_rfl t h; simpa using this
        · have := hdL 0 le_rfl (-t) (by linarith); simpa using this
      exact (hd.continuousAt.comp (f := fun t : ℝ ↦ P + t * 1) (by fun_prop)).mul
        continuousAt_const
    · rw [mul_one]
      have hR := (le_max_left R₀ 0).trans ht
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at hR ⊢
        have := (hB 0 t le_rfl h (by linarith)).1
        simpa using this
      · rw [abs_of_neg h] at hR ⊢
        have := (hB 0 (-t) le_rfl (by linarith) (by linarith)).2
        simpa using this
  -- `I(u)` as the line integral through `P`
  have hFI : n29_FI δ x u = ∫ t : ℝ, n51_dF x u (P + t * e) * e := by
    unfold n29_FI
    simp only [ofReal_im, lt_irrefl, ite_false]
    rw [show P = 0 + (r : ℂ) * e by rw [hP, zero_add], integral_line_base]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [n29_gI, n51_dF, zero_add, mul_one, e]
  -- the horizontal line through `P` is `Im y = h`
  have hPh : P = (h : ℂ) * I + (P.re : ℂ) * 1 := by
    apply Complex.ext <;> simp [hPim]
  have hpt : ∀ t : ℝ, P + (t - P.re : ℝ) * 1 = t + h * I := fun t ↦ by
    apply Complex.ext <;> simp [hPim]
  constructor
  · refine (hline1.comp_sub_right P.re).congr (Eventually.of_forall fun t ↦ ?_)
    simp only [mul_one]
    rw [← hpt t, mul_one]
  rw [hFI, integral_line_eq_rays hlineE, rotR.2.2, rotL.2.2, ← integral_line_eq_rays hline1,
    hPh, integral_line_base]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [mul_one]; ring_nf

end MockTheta.N51
