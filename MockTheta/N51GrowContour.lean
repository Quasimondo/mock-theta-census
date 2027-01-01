module

public import MockTheta.N51GrowDefs
public import MockTheta.N43J
public import QSeries.Analytic.RaySectorExp
public import QSeries.Analytic.LineStrip
public import QSeries.Analytic.SegPrimitiveRay
import Mathlib.Tactic

/-!
# v22 §2: moving the state integral at real `x` onto the contour `C`

Real `x > 0`, `b = √x`, `β = 2πb`, `−1 < c < 0`, `u = c/b`, `G(w) = n51_gE x u w` the integrand
`e^{−πiy² + 2πuy}Ψ(y)` of `I(u)` at `y = w/β`.

* `n51_gc_diff`: `G` is holomorphic at every `w` with `Re w > 0` or `Im w > −π` (the poles of `Ψ`
  lie at `Im w ≤ −π − πx`);
* `n51_gc_right`, `n51_gc_left`: exponential bounds for `G` on the sector between the right half
  of `L = e^{−iδ}ℝ` (direction `v = βe^{−iδ}`) and `ℝ₊`, and on the sector between the left half of
  `L` beyond `P = −(2π/sin δ)e^{−iδ}` (`Im P = 2π`) and the horizontal ray `P − ℝ₊`;
* `n51_gc_contour_split`: the integral along the contour `C` (`n51_gGam`) as the sum of its two
  rays and three segments;
* `n51_grow_contour`: **moving the contour**, `I(c/b) = (1/β)∫_C G(w) dw` (v22 §2, last
  paragraph). The two halves of `L` are rotated (`ray_rotate_of_sector_bound_exp`), and the
  remaining segments form a closed polygon in a disc inside `{Im w > −π}`, on which `G` has a
  primitive (`exists_segInt_primitive_ball`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N51

open MockTheta.Z9 MockTheta.N29 MockTheta.N43 QSeries.Analytic

/-- The direction `v = 2π√x·e^{−iδ}` of `L` in the variable `w = 2πby`. -/
def n51_gc_v (x δ : ℝ) : ℂ := ((2 * π * Real.sqrt x : ℝ) : ℂ) * cexp (-(δ * I))

/-- The point `P = t₀·(−v)`, `t₀ = 1/(√x sin δ)`, of `L` with `Im P = 2π`. -/
def n51_gc_P (x δ : ℝ) : ℂ := ((1 / (Real.sqrt x * Real.sin δ) : ℝ) : ℂ) * (-n51_gc_v x δ)

variable {x : ℝ}

lemma n51_gc_bb (hx : 0 < x) : 2 * π * z9_b (x : ℂ) = ((2 * π * Real.sqrt x : ℝ) : ℂ) := by
  rw [n29_b_real hx]; push_cast; ring

lemma n51_gc_e_im (δ : ℝ) : (cexp (-(δ * I))).im = -Real.sin δ := by
  rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
    Real.sin_neg]

/-- Points with `Re w > 0` or `Im w > −π` are not poles of `Ψ` at `y = w/(2πb)`. -/
lemma n51_gc_good (hx : 0 < x) {w : ℂ} (hw : 0 < w.re ∨ -π < w.im) :
    n29_good x (w / (2 * π * z9_b x)) := by
  have hs := Real.sqrt_pos.2 hx
  have hpi := Real.pi_pos
  rw [n51_gc_bb hx]
  rcases hw with h | h
  · refine n43_good hx (Or.inl ?_)
    rw [div_ofReal_re]; positivity
  · intro m n hmn
    have e : I * (((m : ℂ) + 1 / 2) / z9_b (x : ℂ) + ((n : ℂ) + 1 / 2) * z9_b (x : ℂ)) =
        ((((m : ℝ) + 1 / 2) / Real.sqrt x + ((n : ℝ) + 1 / 2) * Real.sqrt x : ℝ) : ℂ) * I := by
      rw [n29_b_real hx]; push_cast; ring
    rw [e] at hmn
    have him := congrArg Complex.im hmn
    rw [div_ofReal_im] at him
    simp only [neg_im, mul_I_im, ofReal_re] at him
    have hsq := Real.sq_sqrt hx.le
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp at him
    rw [hsq] at him
    nlinarith [mul_nonneg hpi.le hm, mul_nonneg hpi.le (mul_nonneg hx.le hn), mul_pos hpi hx]

/-- **Holomorphy of `G`** at every `w` with `Re w > 0` or `Im w > −π`. -/
lemma n51_gc_diff (hx : 0 < x) (u : ℂ) {w : ℂ} (hw : 0 < w.re ∨ -π < w.im) :
    DifferentiableAt ℂ (n51_gE x u) w := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  obtain ⟨hc, hc1, hcx⟩ := n29_c_valid (n29_inv_re_real hx)
  have hP : DifferentiableAt ℂ (fun y ↦ n29_Psi (x : ℂ) (n29_c x) y) (w / (2 * π * z9_b x)) :=
    (n29_differentiableAt_Psi hx' hc hc1 hcx (n51_gc_good hx hw)).comp _
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hd : DifferentiableAt ℂ (fun w ↦ w / (2 * π * z9_b (x : ℂ))) w := by fun_prop
  have h2 := hP.comp w hd
  unfold n51_gE
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2)
    + 2 * π * u * (w / (2 * π * z9_b x)))) w).mul h2

lemma n51_gc_cont (hx : 0 < x) (u : ℂ) {w : ℂ} (hw : 0 < w.re ∨ -π < w.im) :
    ContinuousAt (n51_gE x u) w := (n51_gc_diff hx u hw).continuousAt

/-- The modulus of `G` in terms of `y = w/(2πb)`. -/
lemma n51_gc_norm (hx : 0 < x) (c : ℝ) (w : ℂ) :
    ‖n51_gE x (c / z9_b x) w‖ = Real.exp (2 * π * (w / ((2 * π * Real.sqrt x : ℝ) : ℂ)).re *
      (w / ((2 * π * Real.sqrt x : ℝ) : ℂ)).im + 2 * π * (c / Real.sqrt x) *
      (w / ((2 * π * Real.sqrt x : ℝ) : ℂ)).re) *
      ‖n29_Psi x (n29_c x) (w / ((2 * π * Real.sqrt x : ℝ) : ℂ))‖ := by
  have hu : (c : ℂ) / z9_b (x : ℂ) = ((c / Real.sqrt x : ℝ) : ℂ) := by
    rw [n29_b_real hx]; push_cast; ring
  unfold n51_gE
  rw [hu, n51_gc_bb hx, norm_mul, Complex.norm_exp, n43_re_quad]

/-- The point `y = p·e^{−iδ} + q`, `p, q ≥ 0`, lies in the right wedge. -/
lemma n51_gc_wedge (δ : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hcos : 0 ≤ Real.cos δ) :
    ((p : ℂ) * cexp (-(δ * I)) + q).re = p * Real.cos δ + q ∧
    ((p : ℂ) * cexp (-(δ * I)) + q).im = -(p * Real.sin δ) ∧
    ‖(p : ℂ) * cexp (-(δ * I)) + q‖ ≤ p + q ∧
    Real.cos δ * ‖(p : ℂ) * cexp (-(δ * I)) + q‖ ≤ ((p : ℂ) * cexp (-(δ * I)) + q).re := by
  have hre : ((p : ℂ) * cexp (-(δ * I)) + q).re = p * Real.cos δ + q := by
    rw [add_re, re_ofReal_mul, n43_e_re, ofReal_re]
  have hn : ‖(p : ℂ) * cexp (-(δ * I)) + q‖ ≤ p + q := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, n43_e_norm, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp,
      Real.norm_of_nonneg hq, mul_one]
  refine ⟨hre, ?_, hn, ?_⟩
  · rw [add_im, im_ofReal_mul, n51_gc_e_im, ofReal_im]; ring
  · rw [hre]
    have := Real.cos_le_one δ
    nlinarith [mul_le_mul_of_nonneg_left hn hcos]

lemma n51_gc_re_piy (y : ℂ) : (π * I * y ^ 2).re = -(2 * π * y.re * y.im) := by
  simp [sq, mul_re, mul_im]; ring

/-- **The right sector**: `|G(av + a′)| ≤ Ce^{−κ(a+a′)}` for `a, a′ ≥ 0`, `a + a′ ≥ R₀`
(`c < 0`). -/
theorem n51_gc_right {δ c : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc1 : c < 0) :
    ∃ C > 0, ∃ κ > 0, ∃ R₀ : ℝ, ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → R₀ ≤ a + a' →
      ‖n51_gE x (c / z9_b x) (0 + a * n51_gc_v x δ + a' * 1)‖ ≤
        C * Real.exp (-(κ * (a + a'))) := by
  obtain ⟨c₀, hc₀, S, hR⟩ := n43_right_bound hx hδ.le hδ2
  have hpi := Real.pi_pos
  have hb : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  set β := 2 * π * Real.sqrt x with hβdef
  have hβ : 0 < β := by positivity
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  set m := min 1 β⁻¹
  have hm0 : 0 < m := lt_min one_pos (inv_pos.2 hβ)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ β⁻¹ := min_le_right _ _
  set K := Real.cos δ * m
  have hK : 0 < K := mul_pos hcos hm0
  have hcb : c / Real.sqrt x < 0 := div_neg_of_neg_of_pos hc1 hb
  refine ⟨1 / c₀, by positivity, -(2 * π * (c / Real.sqrt x)) * K,
    mul_pos (by nlinarith [mul_pos hpi (neg_pos.2 hcb)]) hK,
    max (S / K) 1, fun a a' ha ha' hR0 ↦ ?_⟩
  set y : ℂ := (a : ℂ) * cexp (-(δ * I)) + ((a' / β : ℝ) : ℂ)
  have hy : (0 + a * n51_gc_v x δ + a' * 1) / ((β : ℝ) : ℂ) = y := by
    have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
    simp only [y, n51_gc_v, ← hβdef]; push_cast; field_simp; ring
  rw [n51_gc_norm hx, hy]
  obtain ⟨hre, him, -, hcn⟩ := n51_gc_wedge δ ha (div_nonneg ha' hβ.le) hcos.le
  have hcos1 := Real.cos_le_one δ
  have hsin : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith)
  have hKre : K * (a + a') ≤ y.re := by
    rw [hre, div_eq_mul_inv]
    have h1 : Real.cos δ * m * a ≤ a * Real.cos δ := by
      have := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hcos.le ha); linarith
    have h2 : Real.cos δ * m * a' ≤ a' * β⁻¹ := by
      have : Real.cos δ * m ≤ β⁻¹ := (mul_le_of_le_one_left hm0.le hcos1).trans hm2
      have := mul_le_mul_of_nonneg_left this ha'; linarith
    simp only [K]; nlinarith
  have hpos : 0 < y.re :=
    lt_of_lt_of_le (mul_pos hK (by linarith [le_max_right (S / K) 1])) hKre
  have hy0 : y ≠ 0 := fun h ↦ by rw [h, zero_re] at hpos; exact lt_irrefl _ hpos
  have hS : S ≤ ‖y‖ := by
    have h1 : S / K ≤ a + a' := (le_max_left _ _).trans hR0
    have h2 : S ≤ K * (a + a') := by rw [div_le_iff₀ hK] at h1; linarith
    exact h2.trans (hKre.trans (re_le_norm y))
  have him0 : y.im ≤ 0 := by rw [him]; nlinarith
  have hB := hR y hy0 hcn him0 hS
  rw [norm_mul, Complex.norm_exp, n51_gc_re_piy] at hB
  have hP : ‖n29_Psi x (n29_c x) y‖ ≤ Real.exp (2 * π * y.re * y.im) / c₀ := by
    rw [le_div_iff₀ hc₀]
    have h3 : Real.exp (-(2 * π * y.re * y.im)) * Real.exp (2 * π * y.re * y.im) = 1 := by
      rw [← Real.exp_add]; simp
    rw [le_div_iff₀ hc₀] at hB
    nlinarith [Real.exp_pos (2 * π * y.re * y.im), Real.exp_pos (-(2 * π * y.re * y.im)),
      norm_nonneg (n29_Psi x (n29_c x) y)]
  calc Real.exp (2 * π * y.re * y.im + 2 * π * (c / Real.sqrt x) * y.re) *
        ‖n29_Psi x (n29_c x) y‖ ≤ Real.exp (2 * π * y.re * y.im + 2 * π * (c / Real.sqrt x) *
          y.re) * (Real.exp (2 * π * y.re * y.im) / c₀) :=
        mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ = 1 / c₀ * Real.exp (2 * π * y.re * y.im + 2 * π * (c / Real.sqrt x) * y.re +
          2 * π * y.re * y.im) := by simp only [Real.exp_add]; ring
    _ ≤ 1 / c₀ * Real.exp (-(-(2 * π * (c / Real.sqrt x)) * K * (a + a'))) := by
        gcongr
        have h4 : y.re * y.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le him0
        have h5 : (c / Real.sqrt x) * y.re ≤ (c / Real.sqrt x) * (K * (a + a')) :=
          mul_le_mul_of_nonpos_left hKre hcb.le
        nlinarith

/-- **The left sector** beyond `P`: `|G(P − av − a′)| ≤ Ce^{−κ(a+a′)}` for `a, a′ ≥ 0`
(`c > −1`; here `Im(w/β) ≥ 1/b`). -/
theorem n51_gc_left {δ c : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc0 : -1 < c) :
    ∃ C > 0, ∃ κ > 0, ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' →
      ‖n51_gE x (c / z9_b x) (n51_gc_P x δ + a * (-n51_gc_v x δ) + a' * (-1))‖ ≤
        C * Real.exp (-(κ * (a + a'))) := by
  obtain ⟨CL, hCL, _c₀, _hc₀, _S, hL⟩ := n43_left_bound hx hδ.le hδ2
  have hpi := Real.pi_pos
  have hb : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  set β := 2 * π * Real.sqrt x with hβdef
  have hβ : 0 < β := by positivity
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set m := min 1 β⁻¹
  have hm0 : 0 < m := lt_min one_pos (inv_pos.2 hβ)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m ≤ β⁻¹ := min_le_right _ _
  set K := Real.cos δ * m
  have hK : 0 < K := mul_pos hcos hm0
  set t₀ := 1 / (Real.sqrt x * Real.sin δ)
  have ht₀ : 0 < t₀ := by positivity
  refine ⟨CL, hCL, 2 * π * K * ((1 + c) / Real.sqrt x), by
    have : 0 < (1 + c) / Real.sqrt x := div_pos (by linarith) hb
    positivity, fun a a' ha ha' ↦ ?_⟩
  set y' : ℂ := ((t₀ + a : ℝ) : ℂ) * cexp (-(δ * I)) + ((a' / β : ℝ) : ℂ)
  have hy : (n51_gc_P x δ + a * (-n51_gc_v x δ) + a' * (-1)) / ((β : ℝ) : ℂ) = -y' := by
    have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
    simp only [y', t₀, n51_gc_P, n51_gc_v, ← hβdef]; push_cast; field_simp; ring
  rw [n51_gc_norm hx, hy]
  obtain ⟨hre, him, -, hcn⟩ := n51_gc_wedge δ (by linarith : 0 ≤ t₀ + a)
    (div_nonneg ha' hβ.le) hcos.le
  have hcos1 := Real.cos_le_one δ
  have hKre : K * (a + a') ≤ y'.re := by
    rw [hre, div_eq_mul_inv]
    have h1 : Real.cos δ * m * a ≤ a * Real.cos δ := by
      have := mul_le_mul_of_nonneg_left hm1 (mul_nonneg hcos.le ha); linarith
    have h2 : Real.cos δ * m * a' ≤ a' * β⁻¹ := by
      have : Real.cos δ * m ≤ β⁻¹ := (mul_le_of_le_one_left hm0.le hcos1).trans hm2
      have := mul_le_mul_of_nonneg_left this ha'; linarith
    have h3 : 0 ≤ t₀ * Real.cos δ := by positivity
    simp only [K]; nlinarith
  have hts : t₀ * Real.sin δ = 1 / Real.sqrt x := by simp only [t₀]; field_simp
  have himy : 1 / Real.sqrt x ≤ (-y').im := by
    rw [neg_im, him, neg_neg, add_mul, hts]
    have : 0 ≤ a * Real.sin δ := by positivity
    linarith
  have hy0 : -y' ≠ 0 := fun h ↦ by
    rw [h, zero_im] at himy; have : 0 < 1 / Real.sqrt x := by positivity
    linarith
  have hP := (hL (-y') hy0 (by rw [norm_neg, neg_re, neg_neg]; exact hcn)
    (le_trans (by positivity) himy)).1
  calc Real.exp (2 * π * (-y').re * (-y').im + 2 * π * (c / Real.sqrt x) * (-y').re) *
        ‖n29_Psi x (n29_c x) (-y')‖ ≤ Real.exp (-(2 * π * K * ((1 + c) / Real.sqrt x) *
          (a + a'))) * CL := by
        gcongr
        rw [neg_re]
        have hX : (1 + c) / Real.sqrt x ≤ (-y').im + c / Real.sqrt x := by
          rw [add_div]; linarith
        have hX0 : 0 ≤ (1 + c) / Real.sqrt x := div_nonneg (by linarith) hb.le
        have := mul_le_mul hKre hX hX0 (by nlinarith)
        nlinarith
    _ = _ := by ring

/-! ### The contour `C` -/

/-- An affine piece of a contour integral as a segment integral. -/
lemma n51_gc_piece {f : ℂ → ℂ} {a e : ℂ} {s₀ S : ℝ} (k : ℝ → ℂ)
    (hk : ∀ σ : ℝ, k (s₀ + σ) = f (a + σ * e) * e) :
    ∫ s in s₀..s₀ + S, k s = segInt f a (a + S * e) := by
  have := intervalIntegral.integral_comp_add_left k s₀ (a := 0) (b := S)
  rw [add_zero] at this
  rw [← this, segInt_add_mul]
  simp only [hk]

/-- **The contour integral split** into the rays `C₁`, `C₅` and the segments `C₂`, `C₃`, `C₄`, for
any `f` continuous on the closed upper half-plane with integrable rays. -/
theorem n51_gc_contour_split {f : ℂ → ℂ} (r₀ η₀ : ℝ) (hc : ∀ w : ℂ, 0 ≤ w.im → ContinuousAt f w)
    (h1 : IntegrableOn (fun r : ℝ ↦ f (2 * π * I + r * (-1)) * (-1)) (Ioi 0))
    (h5 : IntegrableOn (fun r : ℝ ↦ f (r₀ + r * 1) * 1) (Ioi 0)) :
    Integrable (fun s : ℝ ↦ f (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) ∧
    ∫ s : ℝ, f (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s =
      -(∫ r in Ioi (0 : ℝ), f (2 * π * I + r * (-1)) * (-1)) + segInt f (2 * π * I) (π * I) +
        segInt f (π * I) (π * I + r₀) + segInt f (π * I + r₀) r₀ +
        ∫ r in Ioi (0 : ℝ), f (r₀ + r * 1) * 1 := by
  have hpi := Real.pi_pos
  set H : ℝ → ℂ := fun s ↦ f (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s with hH
  set s₃ := η₀ - 2 * π - 1 with hs₃
  set s₂ := η₀ - π - 1 with hs₂
  set s₁ := η₀ - π with hs₁
  -- the five branches
  have b1 : ∀ s, s ≤ s₃ → H s = f (2 * π * I + ((s - s₃ : ℝ) : ℂ)) := fun s h ↦ by
    simp only [hH, n51_gGam, n51_gDGam]; rw [ite_eq_left h, ite_eq_left h, mul_one]
  have b2 : ∀ s, s₃ < s → s ≤ s₂ → H s = f (((η₀ - 1 - s : ℝ) : ℂ) * I) * (-I) := fun s h h' ↦ by
    simp only [hH, n51_gGam, n51_gDGam]
    rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), ite_eq_left h', ite_eq_left h']
  have b3 : ∀ s, s₂ < s → s ≤ s₁ →
      H s = f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀ := fun s h h' ↦ by
    have h0 : ¬ s ≤ s₃ := fun h0 ↦ by linarith
    simp only [hH, n51_gGam, n51_gDGam]
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h),
      ite_eq_left h', ite_eq_left h']
  have b4 : ∀ s, s₁ < s → s ≤ η₀ →
      H s = f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I) := fun s h h' ↦ by
    have h0 : ¬ s ≤ s₃ := fun h0 ↦ by linarith
    have h0' : ¬ s ≤ s₂ := fun h0 ↦ by linarith
    simp only [hH, n51_gGam, n51_gDGam]
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0', ite_eq_right h0',
      ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), ite_eq_left h', ite_eq_left h']
  have b5 : ∀ s, η₀ < s → H s = f (r₀ + ((s - η₀ : ℝ) : ℂ)) := fun s h ↦ by
    have h0 : ¬ s ≤ s₃ := fun h0 ↦ by linarith
    have h0' : ¬ s ≤ s₂ := fun h0 ↦ by linarith
    have h0'' : ¬ s ≤ s₁ := fun h0 ↦ by linarith
    simp only [hH, n51_gGam, n51_gDGam]
    rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0', ite_eq_right h0', ite_eq_right h0'',
      ite_eq_right h0'', ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), mul_one]
  -- the left ray `C₁`
  have eL : ∀ r : ℝ, f (2 * π * I + ((s₃ - r - s₃ : ℝ) : ℂ)) =
      -(f (2 * π * I + r * (-1)) * (-1)) := fun r ↦ by
    rw [show ((s₃ - r - s₃ : ℝ) : ℂ) = r * (-1) by push_cast; ring]; ring
  have iL : IntegrableOn H (Iic s₃) := by
    have : IntegrableOn (fun s : ℝ ↦ f (2 * π * I + ((s - s₃ : ℝ) : ℂ))) (Iic s₃) := by
      refine integrableOn_Iic_of_comp_sub ?_
      simp only [eL]; exact h1.neg
    exact this.congr_fun (fun s hs ↦ (b1 s hs).symm) measurableSet_Iic
  have jL : ∫ s in Iic s₃, H s = -∫ r in Ioi (0 : ℝ), f (2 * π * I + r * (-1)) * (-1) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun s hs ↦ b1 s hs),
      setIntegral_Iic_eq_comp_sub, ← integral_neg]
    simp only [eL]
  -- the right ray `C₅`
  have eR : ∀ r : ℝ, f (r₀ + ((η₀ + r - η₀ : ℝ) : ℂ)) = f (r₀ + r * 1) * 1 := fun r ↦ by
    rw [show ((η₀ + r - η₀ : ℝ) : ℂ) = r * 1 by push_cast; ring, mul_one, mul_one]
  have iR : IntegrableOn H (Ioi η₀) := by
    have : IntegrableOn (fun s : ℝ ↦ f (r₀ + ((s - η₀ : ℝ) : ℂ))) (Ioi η₀) := by
      refine integrableOn_Ioi_of_comp_add ?_
      simp only [eR]; exact h5
    exact this.congr_fun (fun s hs ↦ (b5 s hs).symm) measurableSet_Ioi
  have jR : ∫ s in Ioi η₀, H s = ∫ r in Ioi (0 : ℝ), f (r₀ + r * 1) * 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ b5 s hs),
      setIntegral_Ioi_eq_comp_add]
    simp only [eR]
  -- the three segments
  have ae_eq : ∀ {a c : ℝ} {k : ℝ → ℂ}, a ≤ c → (∀ s, a < s → s ≤ c → H s = k s) →
      (∀ s ∈ Icc a c, ContinuousAt k s) →
      IntervalIntegrable H volume a c ∧ ∫ s in a..c, H s = ∫ s in a..c, k s := by
    intro a c k hac hk hkc
    have hae : ∀ᵐ s ∂volume, s ∈ Ι a c → H s = k s := Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hac] at hs; exact hk s hs.1 hs.2
    refine ⟨?_, intervalIntegral.integral_congr_ae hae⟩
    have hki : IntervalIntegrable k volume a c := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ (hkc s ?_).continuousWithinAt
      rwa [uIcc_of_le hac] at hs
    refine hki.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le hac] at hs; exact (hk s hs.1 hs.2).symm
  obtain ⟨I2, J2⟩ := ae_eq (a := s₃) (c := s₂)
    (k := fun s ↦ f (((η₀ - 1 - s : ℝ) : ℂ) * I) * (-I)) (by linarith) b2 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ ((η₀ - 1 - s : ℝ) : ℂ) * I)
        (hc _ (by simp; linarith [hs.2])) (by fun_prop)).mul continuousAt_const
  obtain ⟨I3, J3⟩ := ae_eq (a := s₂) (c := s₁)
    (k := fun s ↦ f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀) (by linarith) b3 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ π * I + ((r₀ * (s - s₂) : ℝ) : ℂ))
        (hc _ (by simp; linarith)) (by fun_prop)).mul continuousAt_const
  obtain ⟨I4, J4⟩ := ae_eq (a := s₁) (c := η₀)
    (k := fun s ↦ f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I)) (by linarith) b4 fun s hs ↦
      (ContinuousAt.comp (f := fun s : ℝ ↦ r₀ + ((η₀ - s : ℝ) : ℂ) * I)
        (hc _ (by simp; linarith [hs.2])) (by fun_prop)).mul continuousAt_const
  have K2 : ∫ s in s₃..s₂, f (((η₀ - 1 - s : ℝ) : ℂ) * I) * (-I) =
      segInt f (2 * π * I) (π * I) := by
    rw [show s₂ = s₃ + π by linarith, n51_gc_piece (f := f) (a := 2 * π * I) (e := -I) _ fun σ ↦ ?_]
    · rw [show (2 * π * I + (π : ℂ) * (-I)) = π * I by ring]
    · rw [show η₀ - 1 - (s₃ + σ) = 2 * π - σ by linarith]; push_cast; ring_nf
  have K3 : ∫ s in s₂..s₁, f (π * I + ((r₀ * (s - s₂) : ℝ) : ℂ)) * r₀ =
      segInt f (π * I) (π * I + r₀) := by
    rw [show s₁ = s₂ + 1 by linarith, n51_gc_piece (f := f) (a := π * I) (e := r₀) _ fun σ ↦ ?_]
    · push_cast; ring_nf
    · rw [show r₀ * (s₂ + σ - s₂) = σ * r₀ by ring]; push_cast; ring_nf
  have K4 : ∫ s in s₁..η₀, f (r₀ + ((η₀ - s : ℝ) : ℂ) * I) * (-I) =
      segInt f (π * I + r₀) r₀ := by
    rw [show η₀ = s₁ + π by linarith,
      n51_gc_piece (f := f) (a := π * I + r₀) (e := -I) _ fun σ ↦ ?_]
    · rw [show (π * I + r₀ + (π : ℂ) * (-I)) = r₀ by ring]
    · rw [show s₁ + π - (s₁ + σ) = π - σ by ring]; push_cast; ring_nf
  have hI : IntervalIntegrable H volume s₃ η₀ := (I2.trans I3).trans I4
  have J : ∫ s in s₃..η₀, H s = segInt f (2 * π * I) (π * I) + segInt f (π * I) (π * I + r₀) +
      segInt f (π * I + r₀) r₀ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (I2.trans I3) I4,
      ← intervalIntegral.integral_add_adjacent_intervals I2 I3, J2, J3, J4, K2, K3, K4]
  have h3e : s₃ ≤ η₀ := by linarith
  have iM : IntegrableOn H (Ioi s₃) := by
    rw [← Ioc_union_Ioi_eq_Ioi h3e]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h3e).1 hI).union iR
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := s₃)]; exact iL.union iM
  · rw [← intervalIntegral.integral_Iic_add_Ioi iL iM,
      ← intervalIntegral.integral_interval_add_Ioi' hI iR, jL, J, jR]
    ring

/-! ### Moving the contour -/

lemma n51_gc_v_re (x δ r : ℝ) :
    ((r : ℂ) * n51_gc_v x δ).re = r * (2 * π * Real.sqrt x) * Real.cos δ := by
  rw [n51_gc_v, ← mul_assoc, ← ofReal_mul, re_ofReal_mul, n43_e_re]

lemma n51_gc_v_im (x δ r : ℝ) :
    ((r : ℂ) * n51_gc_v x δ).im = -(r * (2 * π * Real.sqrt x) * Real.sin δ) := by
  rw [n51_gc_v, ← mul_assoc, ← ofReal_mul, im_ofReal_mul, n51_gc_e_im]; ring

/-- `P = 2πi − 2π cot δ`. -/
lemma n51_gc_P_eq (hx : 0 < x) {δ : ℝ} (hs : Real.sin δ ≠ 0) :
    n51_gc_P x δ = 2 * π * I + ((-(2 * π * Real.cos δ / Real.sin δ) : ℝ) : ℂ) := by
  have he : cexp (-(δ * I)) = (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * I := by
    apply Complex.ext
    · rw [n43_e_re]; simp only [sub_re, ofReal_re, mul_I_re, ofReal_im]; ring
    · rw [n51_gc_e_im]; simp only [sub_im, ofReal_im, mul_I_im, ofReal_re]; ring
  have hb : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  have hs' : (Real.sin δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  rw [n51_gc_P, n51_gc_v, he]
  generalize Real.cos δ = co at *
  generalize Real.sin δ = si at *
  push_cast; field_simp; ring

/-- The disc `|w − iR| < R + π/2`, `R = M² + 2π`, contains the rectangle `|Re w| ≤ M`,
`0 ≤ Im w ≤ 2π` (`M ≥ 1`). -/
lemma n51_gc_ball_mem {M : ℝ} (hM : 1 ≤ M) {w : ℂ} (h0 : 0 ≤ w.im) (h1 : w.im ≤ 2 * π)
    (h2 : |w.re| ≤ M) : w ∈ ball (((M ^ 2 + 2 * π : ℝ) : ℂ) * I) (M ^ 2 + 2 * π + π / 2) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  rw [mem_ball, dist_eq]
  set R := M ^ 2 + 2 * π
  have hre : (w - (R : ℂ) * I).re = w.re := by simp
  have him : (w - (R : ℂ) * I).im = w.im - R := by simp
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Complex.sq_norm, normSq_apply, hre, him]
  have hw2 : w.re * w.re ≤ M ^ 2 := by
    have := abs_mul_abs_self w.re
    nlinarith [abs_nonneg w.re]
  have hR : 2 * π ≤ R := by simp only [R]; nlinarith
  nlinarith

lemma n51_gc_ball_im {R : ℝ} {w : ℂ} (hw : w ∈ ball ((R : ℂ) * I) (R + π / 2)) : -π < w.im := by
  have hpi := Real.pi_pos
  rw [mem_ball, dist_eq] at hw
  have h := (abs_im_le_norm (w - (R : ℂ) * I)).trans_lt hw
  have him : (w - (R : ℂ) * I).im = w.im - R := by simp
  rw [him] at h
  linarith [neg_abs_le (w.im - R)]

/-- **Moving the contour** (v22 §2, last paragraph): at real `x > 0`, for `−1 < c < 0` and
`0 < δ < π/2`, the state integral `I(c/b)` along `L = e^{−iδ}ℝ` equals `(1/(2πb))` times the
integral of `G(w) = e^{−πiy² + 2πuy}Ψ(y)` (`y = w/(2πb)`, `u = c/b`) along the contour `C` of
v22 §2 (any `r₀` and `η₀`), which converges absolutely. -/
theorem n51_grow_contour {x δ c : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (hc0 : -1 < c) (hc1 : c < 0) (r₀ η₀ : ℝ) (_hη0 : 0 < η₀) (_hη1 : η₀ < π) :
    Integrable (fun s : ℝ ↦ n51_gE x (c / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) ∧
    n29_FI δ x (c / z9_b x) = 1 / (2 * π * z9_b x) *
      ∫ s : ℝ, n51_gE x (c / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s := by
  have hpi := Real.pi_pos
  have hb : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  set β := 2 * π * Real.sqrt x with hβdef
  have hβ : 0 < β := by positivity
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set G := n51_gE x (c / z9_b x) with hG
  set v := n51_gc_v x δ with hv
  set P := n51_gc_P x δ with hP
  set t₀ := 1 / (Real.sqrt x * Real.sin δ) with ht₀
  have ht₀0 : 0 < t₀ := by positivity
  set p := -(2 * π * Real.cos δ / Real.sin δ) with hp
  have hPeq : P = 2 * π * I + (p : ℂ) := n51_gc_P_eq hx hsin.ne'
  have hPt : P = (t₀ : ℂ) * (-v) := rfl
  have hGd : ∀ w : ℂ, (0 < w.re ∨ -π < w.im) → DifferentiableAt ℂ G w :=
    fun w hw ↦ n51_gc_diff hx _ hw
  obtain ⟨CR, hCR, κR, hκR, RR, hR⟩ := n51_gc_right (x := x) (c := c) hx hδ hδ2 hc1
  obtain ⟨CL, hCL, κL, hκL, hL⟩ := n51_gc_left (x := x) (c := c) hx hδ hδ2 hc0
  -- holomorphy on the sectors and along the rays
  have hdR : ∀ a : ℝ, 0 ≤ a → ∀ a' : ℝ, 0 ≤ a' → DifferentiableAt ℂ G (0 + a * v + a' * 1) := by
    intro a ha a' ha'
    refine hGd _ ?_
    rcases eq_or_lt_of_le ha with h | h
    · right; rw [← h]; simp; linarith
    · left
      have : (0 + (a : ℂ) * v + a' * 1).re = a * β * Real.cos δ + a' := by
        rw [add_re, add_re, n51_gc_v_re, ← hβdef]; simp
      rw [this]; positivity
  have hPim : ∀ a a' : ℝ, (P + a * (-v) + a' * (-1)).im = 2 * π + a * β * Real.sin δ := by
    intro a a'
    rw [show (P + a * (-v) + a' * (-1)) = P + ((-a : ℝ) : ℂ) * v - a' by push_cast; ring,
      sub_im, add_im, n51_gc_v_im, ← hβdef, hPeq]
    simp
  have hdL : ∀ a : ℝ, 0 ≤ a → ∀ a' : ℝ, 0 ≤ a' →
      DifferentiableAt ℂ G (P + a * (-v) + a' * (-1)) := by
    intro a ha a' ha'
    refine hGd _ (Or.inr ?_)
    rw [hPim]; have : 0 ≤ a * β * Real.sin δ := by positivity
    linarith
  have contR : ∀ r : ℝ, ContinuousAt G (0 + r * 1) := fun r ↦
    (hGd _ (Or.inr (by simp; linarith))).continuousAt
  have contL : ∀ r : ℝ, ContinuousAt G (0 + r * (-v)) := fun r ↦ by
    refine (hGd _ ?_).continuousAt
    rw [show (0 : ℂ) + r * (-v) = ((-r : ℝ) : ℂ) * v by push_cast; ring]
    rcases lt_or_ge r 0 with h | h
    · left; rw [n51_gc_v_re]; have : 0 < -r := by linarith
      positivity
    · right; rw [n51_gc_v_im]; have : 0 ≤ r * β * Real.sin δ := by positivity
      nlinarith
  have cont2 : ∀ r : ℝ, ContinuousAt G (2 * π * I + r * (-1)) := fun r ↦
    (hGd _ (Or.inr (by simp; linarith))).continuousAt
  -- the rotations
  have rotR := ray_rotate_of_sector_bound_exp hdR hκR (C := CR) (R₀ := RR) hR
  have rotL := ray_rotate_of_sector_bound_exp hdL hκL (C := CL) (R₀ := 0)
    fun a a' ha ha' _ ↦ hL a a' ha ha'
  -- integrability of the remaining rays and of `L`
  have iLray : IntegrableOn (fun r : ℝ ↦ G (0 + r * (-v)) * (-v)) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := CL * Real.exp (κL * t₀)) (r₀ := t₀)
      (fun r _ ↦ contL r) hκL fun r hr ↦ ?_
    have e : (0 : ℂ) + r * (-v) = P + ((r - t₀ : ℝ) : ℂ) * (-v) + ((0 : ℝ) : ℂ) * (-1) := by
      rw [hPt]; push_cast; ring
    rw [e]
    refine (hL _ _ (by linarith) le_rfl).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have i2ray : IntegrableOn (fun r : ℝ ↦ G (2 * π * I + r * (-1)) * (-1)) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := CL * Real.exp (-(κL * p))) (r₀ := -p)
      (fun r _ ↦ cont2 r) hκL fun r hr ↦ ?_
    have e : 2 * π * I + r * (-1) = P + ((0 : ℝ) : ℂ) * (-v) + ((r + p : ℝ) : ℂ) * (-1) := by
      rw [hPeq]; push_cast; ring
    rw [e]
    refine (hL _ _ le_rfl (by linarith)).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hlineE : Integrable (fun r : ℝ ↦ G (0 + r * v) * v) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
    refine (integrableOn_Iic_of_comp_sub ?_).union rotR.1
    have e : ∀ r : ℝ, G (0 + ((0 - r : ℝ) : ℂ) * v) * v = -(G (0 + r * (-v)) * (-v)) := by
      intro r; rw [show (0 : ℂ) + ((0 - r : ℝ) : ℂ) * v = 0 + r * (-v) by push_cast; ring]; ring
    simp only [e]; exact iLray.neg
  have i5 : IntegrableOn (fun r : ℝ ↦ G (r₀ + r * 1) * 1) (Ioi 0) := by
    have := (ray_integral_shift r₀ contR rotR.2.1).1
    refine this.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    simp only [zero_add, mul_one]
  -- `β·I(u)` as the line integral of `G`
  have EFI : ((β : ℝ) : ℂ) * n29_FI δ x (c / z9_b x) = ∫ r : ℝ, G (0 + r * v) * v := by
    unfold n29_FI
    simp only [ofReal_im, lt_irrefl, ite_false]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    have hy : (0 + (r : ℂ) * v) / (2 * π * z9_b x) = r * cexp (-(δ * I)) := by
      have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
      rw [n51_gc_bb hx, ← hβdef, hv, n51_gc_v, ← hβdef]; field_simp; ring
    simp only [hG, n51_gE, n29_gI]
    rw [hy]
    simp only [hv, n51_gc_v]
    ring
  -- the rays of `L`, rotated and shifted
  have L1 := integral_line_eq_rays hlineE
  have S0 := (ray_integral_shift r₀ contR rotR.2.1).2
  have SL := (ray_integral_shift t₀ contL iLray).2
  have S2 := (ray_integral_shift (-p) cont2 i2ray).2
  have hP1 : (0 : ℂ) + t₀ * (-v) = P := by rw [hPt]; ring
  have hP2 : 2 * π * I + ((-p : ℝ) : ℂ) * (-1) = P := by rw [hPeq]; push_cast; ring
  have hr1 : (0 : ℂ) + r₀ * 1 = r₀ := by ring
  rw [hP1] at SL
  rw [hP2] at S2
  rw [hr1] at S0
  obtain ⟨hint, hsplit⟩ := n51_gc_contour_split (f := G) r₀ η₀
    (fun w hw ↦ (hGd w (Or.inr (by linarith))).continuousAt) i2ray i5
  -- the closed polygon in a disc where `G` has a primitive
  set M := |r₀| + |p| + 1 with hMdef
  have hM : 1 ≤ M := by have := abs_nonneg r₀; have := abs_nonneg p; linarith
  set R := M ^ 2 + 2 * π with hRdef
  have hDiff : DifferentiableOn ℂ G (ball ((R : ℂ) * I) (R + π / 2)) := fun w hw ↦
    (hGd w (Or.inr (n51_gc_ball_im hw))).differentiableWithinAt
  obtain ⟨F, hF⟩ := exists_segInt_primitive_ball hDiff
  have mem : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ 2 * π → |w.re| ≤ M →
      w ∈ ball ((R : ℂ) * I) (R + π / 2) := fun w h0 h1 h2 ↦ n51_gc_ball_mem hM h0 h1 h2
  have ha := abs_nonneg r₀
  have hap := abs_nonneg p
  have m0 : (0 : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by simp) (by simp; positivity) (by simp; linarith)
  have mr : (r₀ : ℂ) ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by simp) (by simp; positivity) (by simp; linarith)
  have mP : P ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by rw [hPeq]; simp; positivity) (by rw [hPeq]; simp) (by rw [hPeq]; simp; linarith)
  have m2 : 2 * π * I ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by simp; positivity) (by simp) (by simp; linarith)
  have m1 : π * I ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by simp; positivity) (by simp; linarith) (by simp; linarith)
  have m3 : π * I + r₀ ∈ ball ((R : ℂ) * I) (R + π / 2) :=
    mem _ (by simp; positivity) (by simp; linarith) (by simp; linarith)
  rw [hF _ m0 _ mr] at S0
  rw [hF _ m0 _ mP] at SL
  rw [hF _ m2 _ mP] at S2
  rw [hF _ m2 _ m1, hF _ m1 _ m3, hF _ m3 _ mr] at hsplit
  have hmain : ((β : ℝ) : ℂ) * n29_FI δ x (c / z9_b x) =
      ∫ s : ℝ, G (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s := by
    linear_combination EFI + L1 + rotR.2.2 + S0 - SL - rotL.2.2 + S2 - hsplit
  refine ⟨hint, ?_⟩
  have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  rw [n51_gc_bb hx, ← hβdef, ← hmain]
  field_simp

end MockTheta.N51
