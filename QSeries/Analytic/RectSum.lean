module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-!
# Sums over the integers as boundary integrals over rectangles

The kernel `K(x) = 1/(e^{2πix} − 1)` (`sumKer`) has simple poles at the integers with residue
`1/(2πi)`. For `f` holomorphic on a neighbourhood of the closed rectangle
`[½, J + ½] × [−η, η]` (`η > 0`), the boundary integral of `f·K` (anticlockwise, `rectInt`) is
`Σ_{j=1}^{J} f(j)` (`sum_eq_rectInt_mul_sumKer`). This is the finite form of the classical
summation formula (Abel–Plana type, e.g. Lemma P301 of the mock-theta-census addendum v231),
without any condition at infinity.

The proof works cell by cell: on `[j − ½, j + ½] × [−η, η]`, `(f(x) − f(j))K(x)` has a removable
singularity at `j` (it is `dslope f j / dslope e j` with `e(x) = e^{2πix}`), so its boundary
integral vanishes by Mathlib's Cauchy theorem for rectangles with countably many exceptional
points; the boundary integral of `K` over a cell is `1` (the vertical sides cancel by periodicity,
the horizontal ones are computed from primitives `log(1 − e^{∓2πix})/(2πi)`). The vertical sides
of adjacent cells cancel.

Also: bounds for `K` on horizontal lines and on the lines `Re x ∈ ℤ + ½`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

/-- The kernel `K(x) = 1/(e^{2πix} − 1)`. -/
def sumKer (x : ℂ) : ℂ := (cexp (2 * π * I * x) - 1)⁻¹

/-- The anticlockwise boundary integral of `g` over the rectangle `[x₀, x₁] × [y₀, y₁]`
(Mathlib's form in `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). -/
def rectInt (g : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x : ℝ in x₀..x₁, g (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, g (x + y₁ * I)) +
    I * (∫ y : ℝ in y₀..y₁, g (x₁ + y * I)) - I * (∫ y : ℝ in y₀..y₁, g (x₀ + y * I))

lemma exp_two_pi_I_eq_one_iff {x : ℂ} : cexp (2 * π * I * x) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Complex.exp_eq_one_iff]
  have h : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ h (by rw [hn]; ring)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- `e^{2πix} ≠ 1` off the integers. -/
lemma exp_two_pi_I_ne_one {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : cexp (2 * π * I * x) ≠ 1 := fun h ↦ by
  obtain ⟨n, hn⟩ := exp_two_pi_I_eq_one_iff.1 h
  exact hx n hn

lemma ne_int_of_im_ne {x : ℂ} (hx : x.im ≠ 0) (n : ℤ) : x ≠ n := fun h ↦ hx (by simp [h])

lemma ne_int_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) (n : ℤ) : x ≠ n := fun h ↦ by
  rw [h] at hx
  simp only [intCast_re] at hx
  have h1 : ((n - k : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
  have h2 : (n - k : ℤ) ≤ 0 ∨ 1 ≤ (n - k : ℤ) := by omega
  rcases h2 with h2 | h2
  · have : ((n - k : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
    linarith
  · have : (1 : ℝ) ≤ ((n - k : ℤ) : ℝ) := by exact_mod_cast h2
    linarith

lemma exp_two_pi_I_add_one (x : ℂ) : cexp (2 * π * I * (x + 1)) = cexp (2 * π * I * x) := by
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

lemma sumKer_add_one (x : ℂ) : sumKer (x + 1) = sumKer x := by
  rw [sumKer, sumKer, exp_two_pi_I_add_one]

lemma continuousAt_sumKer {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : ContinuousAt sumKer x := by
  have h := exp_two_pi_I_ne_one hx
  exact ((by fun_prop : Continuous fun x : ℂ ↦ cexp (2 * π * I * x) - 1).continuousAt).inv₀
    (sub_ne_zero.2 h)

lemma norm_exp_two_pi_I (x : ℂ) : ‖cexp (2 * π * I * x)‖ = Real.exp (-(2 * π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- The integral of `K` over a period of a line below the real axis vanishes. -/
lemma integral_sumKer_below (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ in c..c + 1, sumKer (x + (-η : ℝ) * I) = 0 := by
  set u : ℝ → ℂ := fun x ↦ cexp (-(2 * π * I * (x + (-η : ℝ) * I))) with hu
  have hnu : ∀ x : ℝ, ‖u x‖ < 1 := fun x ↦ by
    rw [hu, Complex.norm_exp, Real.exp_lt_one_iff]
    simp; nlinarith [Real.pi_pos]
  have hslit : ∀ x : ℝ, 1 - u x ∈ slitPlane := fun x ↦ by
    rw [mem_slitPlane_iff]; left
    have := (Complex.re_le_norm (u x)).trans_lt (hnu x)
    simp only [sub_re, one_re]; linarith
  have hud : ∀ x : ℝ, HasDerivAt u (u x * (-(2 * π * I))) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * π * I * ((x : ℂ) + (-η : ℝ) * I)))
        (-(2 * π * I)) x := by
      have := ((hasDerivAt_id (x : ℂ)).add_const ((-η : ℝ) * I)).const_mul (2 * π * I)
      simpa using this.neg.comp_ofReal
    exact h1.cexp
  set G : ℝ → ℂ := fun x ↦ Complex.log (1 - u x) / (2 * π * I) with hG
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hGd : ∀ x : ℝ, HasDerivAt G (sumKer (x + (-η : ℝ) * I)) x := fun x ↦ by
    have h1 := (((hud x).const_sub 1).clog_real (hslit x)).div_const (2 * π * I)
    refine h1.congr_deriv ?_
    have hu0 : u x ≠ 0 := Complex.exp_ne_zero _
    have hu1 : 1 - u x ≠ 0 := slitPlane_ne_zero (hslit x)
    have he : cexp (2 * π * I * ((x : ℂ) + (-η : ℝ) * I)) = (u x)⁻¹ := by
      rw [hu]; simp only; rw [Complex.exp_neg, inv_inv]
    rw [sumKer, he]
    have : (u x)⁻¹ - 1 = (1 - u x) / u x := by field_simp
    rw [this]
    field_simp
  have hint : IntervalIntegrable (fun x : ℝ ↦ sumKer (x + (-η : ℝ) * I)) volume c (c + 1) := by
    refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := sumKer) (continuousAt_sumKer (ne_int_of_im_ne ?_)) (by fun_prop)
    simp; linarith
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x) hint, sub_eq_zero]
  simp only [hG, hu]
  congr 3
  push_cast
  rw [show -(2 * π * I * ((c : ℂ) + 1 + (-(η : ℂ)) * I)) =
    -(2 * π * I * ((c : ℂ) + (-(η : ℂ)) * I)) + (-1 : ℤ) * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The integral of `K` over a period of a line above the real axis is `−1`. -/
lemma integral_sumKer_above (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ x : ℝ in c..c + 1, sumKer (x + (η : ℝ) * I) = -1 := by
  set v : ℝ → ℂ := fun x ↦ cexp (2 * π * I * (x + (η : ℝ) * I)) with hv
  have hnv : ∀ x : ℝ, ‖v x‖ < 1 := fun x ↦ by
    rw [hv, Complex.norm_exp, Real.exp_lt_one_iff]
    simp; nlinarith [Real.pi_pos]
  have hslit : ∀ x : ℝ, 1 - v x ∈ slitPlane := fun x ↦ by
    rw [mem_slitPlane_iff]; left
    have := (Complex.re_le_norm (v x)).trans_lt (hnv x)
    simp only [sub_re, one_re]; linarith
  have hvd : ∀ x : ℝ, HasDerivAt v (v x * (2 * π * I)) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * π * I * ((x : ℂ) + (η : ℝ) * I)) (2 * π * I) x := by
      have := ((hasDerivAt_id (x : ℂ)).add_const ((η : ℝ) * I)).const_mul (2 * π * I)
      simpa using this.comp_ofReal
    exact h1.cexp
  set H : ℝ → ℂ := fun x ↦ -(x : ℂ) + Complex.log (1 - v x) / (2 * π * I) with hH
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hHd : ∀ x : ℝ, HasDerivAt H (sumKer (x + (η : ℝ) * I)) x := fun x ↦ by
    have h1 := ((hasDerivAt_id (x : ℂ)).comp_ofReal.neg).add
      ((((hvd x).const_sub 1).clog_real (hslit x)).div_const (2 * π * I))
    refine h1.congr_deriv ?_
    have hv1 : 1 - v x ≠ 0 := slitPlane_ne_zero (hslit x)
    have hv1' : v x - 1 ≠ 0 := fun h ↦ hv1 (by linear_combination -h)
    rw [sumKer]
    change -1 + -(v x * (2 * π * I)) / (1 - v x) / (2 * π * I) = (v x - 1)⁻¹
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ sumKer (x + (η : ℝ) * I)) volume c (c + 1) := by
    refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.comp (g := sumKer) (continuousAt_sumKer (ne_int_of_im_ne ?_)) (by fun_prop)
    simp; linarith
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hHd x) hint]
  have hper : v (c + 1) = v c := by
    simp only [hv]; push_cast
    rw [show (c : ℂ) + 1 + (η : ℂ) * I = ((c : ℂ) + (η : ℂ) * I) + 1 by ring,
      exp_two_pi_I_add_one]
  simp only [hH]
  rw [hper]; push_cast; ring

/-- The boundary integral of `K` over a cell `[c, c + 1] × [−η, η]` is `1`. -/
lemma rectInt_sumKer_cell (c : ℝ) {η : ℝ} (hη : 0 < η) :
    rectInt sumKer c (c + 1) (-η) η = 1 := by
  rw [rectInt, integral_sumKer_below c hη, integral_sumKer_above c hη]
  have h3 : (∫ y : ℝ in -η..η, sumKer (((c + 1 : ℝ) : ℂ) + y * I)) =
      ∫ y : ℝ in -η..η, sumKer ((c : ℂ) + y * I) := by
    refine integral_congr fun y _ ↦ ?_
    rw [show ((c + 1 : ℝ) : ℂ) + y * I = ((c : ℂ) + y * I) + 1 by push_cast; ring,
      sumKer_add_one]
  rw [h3]; ring

/-- **One cell.** For `f` holomorphic on an open set containing `[j − ½, j + ½] × [−η, η]`, the
boundary integral of `f·K` over this cell is `f(j)`. -/
theorem rectInt_mul_sumKer_cell {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (j : ℤ) {η : ℝ} (hη : 0 < η)
    (hR : ∀ x : ℂ, (j : ℝ) - 1 / 2 ≤ x.re → x.re ≤ (j : ℝ) + 1 / 2 → |x.im| ≤ η → x ∈ U) :
    rectInt (fun x ↦ f x * sumKer x) ((j : ℝ) - 1 / 2) ((j : ℝ) - 1 / 2 + 1) (-η) η = f j := by
  set c : ℂ := (j : ℂ) with hc
  set e : ℂ → ℂ := fun x ↦ cexp (2 * π * I * x) with he
  have hed : Differentiable ℂ e := by fun_prop
  have hec : e c = 1 := exp_two_pi_I_eq_one_iff.2 ⟨j, rfl⟩
  set h : ℂ → ℂ := fun x ↦ dslope f c x / dslope e c x with hh
  set x₀ : ℝ := (j : ℝ) - 1 / 2
  set x₁ : ℝ := (j : ℝ) - 1 / 2 + 1
  have hx01 : x₀ ≤ x₁ := by simp only [x₀, x₁]; linarith
  set R := [[x₀, x₁]] ×ℂ [[-η, η]] with hRdef
  have hmemR : ∀ x : ℂ, x ∈ R ↔ x₀ ≤ x.re ∧ x.re ≤ x₁ ∧ -η ≤ x.im ∧ x.im ≤ η := fun x ↦ by
    rw [hRdef, mem_reProdIm, uIcc_of_le hx01, uIcc_of_le (by linarith)]
    simp [and_assoc]
  have hRU : ∀ x ∈ R, x ∈ U := fun x hx ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := (hmemR x).1 hx
    exact hR x h1 (by simp only [x₁] at h2; linarith) (abs_le.2 ⟨h3, h4⟩)
  have hne1 : ∀ x ∈ R, x ≠ c → e x ≠ 1 := fun x hx hxc h1 ↦ by
    obtain ⟨n, hn⟩ := exp_two_pi_I_eq_one_iff.1 h1
    obtain ⟨h1, h2, -, -⟩ := (hmemR x).1 hx
    rw [hn] at h1 h2
    simp only [intCast_re, x₀, x₁] at h1 h2
    have : n = j := by
      have a1 : ((n - j : ℤ) : ℝ) < 1 := by push_cast; linarith
      have a2 : (-1 : ℝ) < ((n - j : ℤ) : ℝ) := by push_cast; linarith
      have b1 : n - j < 1 := by exact_mod_cast a1
      have b2 : -1 < n - j := by exact_mod_cast a2
      omega
    exact hxc (by rw [hn, this])
  have hde : ∀ x ∈ R, dslope e c x ≠ 0 := fun x hx ↦ by
    by_cases hxc : x = c
    · rw [hxc, dslope_same]
      have : HasDerivAt e (2 * π * I * e c) c := by
        have := ((hasDerivAt_id c).const_mul (2 * π * I)).cexp
        simpa [he, mul_comm] using this
      rw [this.deriv, hec, mul_one]; simp [Real.pi_ne_zero]
    · rw [dslope_of_ne _ hxc, slope_def_field, hec]
      exact div_ne_zero (sub_ne_zero.2 (hne1 x hx hxc)) (sub_ne_zero.2 hxc)
  have hcontAt : ∀ x ∈ R, ContinuousAt h x := fun x hx ↦ by
    have hfx := hf.differentiableAt (hU.mem_nhds (hRU x hx))
    have h1 : ContinuousAt (dslope f c) x := by
      by_cases hxc : x = c
      · rw [hxc]; exact continuousAt_dslope_same.2 (hxc ▸ hfx)
      · exact (continuousAt_dslope_of_ne hxc).2 hfx.continuousAt
    have h2 : ContinuousAt (dslope e c) x := by
      by_cases hxc : x = c
      · rw [hxc]; exact continuousAt_dslope_same.2 (hed c)
      · exact (continuousAt_dslope_of_ne hxc).2 (hed x).continuousAt
    exact h1.div h2 (hde x hx)
  have hcont : ContinuousOn h R := fun x hx ↦ (hcontAt x hx).continuousWithinAt
  -- the identity on the boundary
  have key : ∀ x ∈ R, (∀ n : ℤ, x ≠ n) → f x * sumKer x = h x + f c * sumKer x := by
    intro x hx hxn
    have hxc : x ≠ c := hxn j
    have hx1 : e x - 1 ≠ 0 := sub_ne_zero.2 (hne1 x hx hxc)
    have hxc' : x - c ≠ 0 := sub_ne_zero.2 hxc
    simp only [hh, dslope_of_ne _ hxc, slope_def_field, hec, sumKer]
    change f x * (e x - 1)⁻¹ = (f x - f c) / (x - c) / ((e x - 1) / (x - c)) + f c * (e x - 1)⁻¹
    field_simp
    ring
  have hsplit : ∀ γ : ℝ → ℂ, Continuous γ → ∀ a b : ℝ,
      (∀ s ∈ uIcc a b, γ s ∈ R ∧ ∀ n : ℤ, γ s ≠ n) →
      (∫ s in a..b, f (γ s) * sumKer (γ s)) =
        (∫ s in a..b, h (γ s)) + f c * ∫ s in a..b, sumKer (γ s) := by
    intro γ hγ a b hin
    have i1 : IntervalIntegrable (fun s ↦ h (γ s)) volume a b :=
      ContinuousOn.intervalIntegrable fun s hs ↦
        ((hcontAt _ (hin s hs).1).comp hγ.continuousAt).continuousWithinAt
    have i2 : IntervalIntegrable (fun s ↦ sumKer (γ s)) volume a b :=
      ContinuousOn.intervalIntegrable fun s hs ↦
        ((continuousAt_sumKer (hin s hs).2).comp hγ.continuousAt).continuousWithinAt
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul _)]
    exact integral_congr fun s hs ↦ key _ (hin s hs).1 (hin s hs).2
  -- the four sides
  have hxim : ∀ y : ℝ, y ≠ 0 → ∀ x : ℝ, ∀ n : ℤ, (x : ℂ) + y * I ≠ n := fun y hy x n ↦
    ne_int_of_im_ne (by simpa using hy) n
  have hbot := hsplit (fun x : ℝ ↦ (x : ℂ) + ((-η : ℝ) : ℂ) * I) (by fun_prop) x₀ x₁
    fun s hs ↦ ⟨(hmemR _).2 (by rw [uIcc_of_le hx01] at hs; simp [hs.1, hs.2, hη.le]),
      hxim _ (by linarith) s⟩
  have htop := hsplit (fun x : ℝ ↦ (x : ℂ) + ((η : ℝ) : ℂ) * I) (by fun_prop) x₀ x₁
    fun s hs ↦ ⟨(hmemR _).2 (by rw [uIcc_of_le hx01] at hs; simp [hs.1, hs.2, hη.le]),
      hxim _ hη.ne' s⟩
  have hver : ∀ xv : ℝ, x₀ ≤ xv → xv ≤ x₁ → (∀ n : ℤ, ∀ y : ℝ, (xv : ℂ) + y * I ≠ n) →
      (∫ y in -η..η, f ((xv : ℂ) + y * I) * sumKer ((xv : ℂ) + y * I)) =
        (∫ y in -η..η, h ((xv : ℂ) + y * I)) + f c * ∫ y in -η..η, sumKer ((xv : ℂ) + y * I) :=
    fun xv h0 h1 hn ↦ hsplit (fun y : ℝ ↦ (xv : ℂ) + y * I) (by fun_prop) (-η) η
      fun s hs ↦ ⟨(hmemR _).2 (by
        rw [uIcc_of_le (by linarith)] at hs; simp [h0, h1, hs.1, hs.2]), fun n ↦ hn n s⟩
  have hright := hver x₁ hx01 le_rfl fun n y ↦ ne_int_of_re_half (k := j) (by simp [x₁]; ring) n
  have hleft := hver x₀ le_rfl hx01 fun n y ↦ ne_int_of_re_half (k := j - 1) (by
    simp [x₀]; ring) n
  -- Cauchy for `h`
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable h
    ((x₀ : ℂ) + ((-η : ℝ) : ℂ) * I) ((x₁ : ℂ) + (η : ℂ) * I) {c} (countable_singleton c)
    (by simpa using hcont) (by
      intro x hx
      obtain ⟨hx, hxc⟩ := hx
      rw [mem_reProdIm] at hx
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hx
      have hxR : x ∈ R := (hmemR x).2 (by
        obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := hx
        rw [min_eq_left hx01] at a1; rw [max_eq_right hx01] at a2
        rw [min_eq_left (by linarith)] at b1; rw [max_eq_right (by linarith)] at b2
        exact ⟨a1.le, a2.le, b1.le, b2.le⟩)
      have hfx := hf.differentiableAt (hU.mem_nhds (hRU x hxR))
      exact ((differentiableAt_dslope_of_ne hxc).2 hfx).div
        ((differentiableAt_dslope_of_ne hxc).2 (hed x)) (hde x hxR))
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h0
  have hK := rectInt_sumKer_cell x₀ hη
  rw [rectInt] at hK ⊢
  rw [hbot, htop, hright, hleft]
  linear_combination h0 + f c * hK

lemma rectInt_add_adjacent (g : ℂ → ℂ) {a b c y₀ y₁ : ℝ}
    (h0ab : IntervalIntegrable (fun x : ℝ ↦ g (x + y₀ * I)) volume a b)
    (h0bc : IntervalIntegrable (fun x : ℝ ↦ g (x + y₀ * I)) volume b c)
    (h1ab : IntervalIntegrable (fun x : ℝ ↦ g (x + y₁ * I)) volume a b)
    (h1bc : IntervalIntegrable (fun x : ℝ ↦ g (x + y₁ * I)) volume b c) :
    rectInt g a b y₀ y₁ + rectInt g b c y₀ y₁ = rectInt g a c y₀ y₁ := by
  simp only [rectInt]
  rw [← integral_add_adjacent_intervals h0ab h0bc, ← integral_add_adjacent_intervals h1ab h1bc]
  ring

/-- **The summation formula.** For `f` holomorphic on an open set containing the closed
rectangle `[½, J + ½] × [−η, η]`, `η > 0`: `Σ_{j=1}^{J} f(j)` is the boundary integral of
`f(x)/(e^{2πix} − 1)` over the rectangle. -/
theorem sum_eq_rectInt_mul_sumKer {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {η : ℝ} (hη : 0 < η) (J : ℕ)
    (hR : ∀ x : ℂ, 1 / 2 ≤ x.re → x.re ≤ J + 1 / 2 → |x.im| ≤ η → x ∈ U) :
    ∑ j ∈ Finset.range J, f ((j : ℂ) + 1) =
      rectInt (fun x ↦ f x * sumKer x) (1 / 2) (J + 1 / 2) (-η) η := by
  induction J with
  | zero => simp [rectInt]
  | succ J ih =>
    have hR' : ∀ x : ℂ, 1 / 2 ≤ x.re → x.re ≤ J + 1 / 2 → |x.im| ≤ η → x ∈ U :=
      fun x h1 h2 h3 ↦ hR x h1 (by push_cast; linarith) h3
    rw [Finset.sum_range_succ, ih hR']
    have hcell := rectInt_mul_sumKer_cell hU hf ((J : ℤ) + 1) hη (fun x h1 h2 h3 ↦
      hR x (by push_cast at h1; linarith [(J.cast_nonneg : (0 : ℝ) ≤ J)])
        (by push_cast at h2 ⊢; linarith) h3)
    have e1 : (((J : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 = J + 1 / 2 := by push_cast; ring
    have e2 : (J : ℝ) + 1 / 2 + 1 = ((J + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    have e3 : (((J : ℤ) + 1 : ℤ) : ℂ) = (J : ℂ) + 1 := by push_cast; ring
    rw [e1, e2, e3] at hcell
    rw [← hcell]
    have hii : ∀ y : ℝ, y ≠ 0 → ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → a ≤ ((J + 1 : ℕ) : ℝ) + 1 / 2 →
        b ≤ ((J + 1 : ℕ) : ℝ) + 1 / 2 → |y| ≤ η →
        IntervalIntegrable (fun x : ℝ ↦ f (x + y * I) * sumKer (x + y * I)) volume a b := by
      intro y hy a b ha hb ha' hb' hyη
      refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
      have hx' : 1 / 2 ≤ x ∧ x ≤ ((J + 1 : ℕ) : ℝ) + 1 / 2 := by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · rw [uIcc_of_ge h] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hmem : (x : ℂ) + y * I ∈ U := hR _ (by simpa using hx'.1) (by simpa using hx'.2)
        (by simpa using hyη)
      have h1 : ContinuousAt f ((x : ℂ) + y * I) :=
        (hf.differentiableAt (hU.mem_nhds hmem)).continuousAt
      have h2 := continuousAt_sumKer (ne_int_of_im_ne (x := (x : ℂ) + y * I) (by simpa using hy))
      have h3 : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + y * I) x := by fun_prop
      exact (ContinuousAt.comp (g := fun x ↦ f x * sumKer x) (f := fun x : ℝ ↦ (x : ℂ) + y * I)
        (x := x) (h1.mul h2) h3).continuousWithinAt
    have hJ : (0 : ℝ) ≤ J := J.cast_nonneg
    refine rectInt_add_adjacent _ ?_ ?_ ?_ ?_
    · exact hii _ (by linarith) _ _ le_rfl (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by rw [abs_neg, abs_of_pos hη])
    · exact hii _ (by linarith) _ _ (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) le_rfl (by rw [abs_neg, abs_of_pos hη])
    · exact hii _ hη.ne' _ _ le_rfl (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by rw [abs_of_pos hη])
    · exact hii _ hη.ne' _ _ (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) le_rfl (by rw [abs_of_pos hη])

/-! ### Bounds for the kernel -/

/-- Below the real axis: `|K(x)| ≤ 1/(e^{2π|Im x|} − 1)`. -/
lemma norm_sumKer_le_of_im_neg {x : ℂ} (hx : x.im < 0) :
    ‖sumKer x‖ ≤ 1 / (Real.exp (-(2 * π * x.im)) - 1) := by
  have h1 : 1 < Real.exp (-(2 * π * x.im)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
  rw [sumKer, norm_inv, ← one_div]
  refine one_div_le_one_div_of_le (by linarith) ?_
  have := norm_sub_norm_le (cexp (2 * π * I * x)) 1
  rw [norm_exp_two_pi_I, norm_one] at this
  exact this

/-- Above the real axis: `|K(x) + 1| ≤ 1/(e^{2π Im x} − 1)`. -/
lemma norm_sumKer_add_one_le_of_im_pos {x : ℂ} (hx : 0 < x.im) :
    ‖sumKer x + 1‖ ≤ 1 / (Real.exp (2 * π * x.im) - 1) := by
  set E := cexp (2 * π * I * x) with hE
  have hn : ‖E‖ = Real.exp (-(2 * π * x.im)) := norm_exp_two_pi_I x
  have hn1 : ‖E‖ < 1 := by rw [hn, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hE1 : E - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h; rw [h, norm_one] at hn1; exact lt_irrefl _ hn1
  have h1 : sumKer x + 1 = E / (E - 1) := by rw [sumKer, ← hE]; field_simp; ring
  have h2 : 1 - ‖E‖ ≤ ‖E - 1‖ := by
    have := norm_sub_norm_le 1 E; rw [norm_one, norm_sub_rev] at this; exact this
  have hpos : 0 < Real.exp (2 * π * x.im) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]; positivity
  rw [h1, norm_div, div_le_div_iff₀ (lt_of_lt_of_le (by linarith) h2) hpos, one_mul]
  have e : ‖E‖ * (Real.exp (2 * π * x.im) - 1) = 1 - ‖E‖ := by
    rw [hn, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [e]; exact h2

/-- On the lines `Re x ∈ ℤ + ½`: `e^{2πix} = −e^{−2π Im x}`. -/
lemma exp_two_pi_I_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) :
    cexp (2 * π * I * x) = -((Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) := by
  have hx' : x = ((k : ℂ) + 1 / 2) + x.im * I := by
    apply Complex.ext <;> simp [hx]
  rw [hx', show 2 * π * I * (((k : ℂ) + 1 / 2) + x.im * I) =
    ((-(2 * π * x.im) : ℝ) : ℂ) + π * I + k * (2 * π * I) by push_cast; ring_nf; rw [I_sq]; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I,
    Complex.ofReal_exp]
  simp

/-- On the lines `Re x ∈ ℤ + ½`: `|K(x)| ≤ e^{2π Im x}`. -/
lemma norm_sumKer_le_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) :
    ‖sumKer x‖ ≤ Real.exp (2 * π * x.im) := by
  rw [sumKer, exp_two_pi_I_of_re_half hx]
  have hp := Real.exp_pos (-(2 * π * x.im))
  have : -((Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) - 1 =
      -((1 + Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_le_iff_one_le_mul₀ (by positivity), mul_add, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero]
  linarith [Real.exp_pos (2 * π * x.im)]

/-- On the lines `Re x ∈ ℤ + ½`: `|K(x) + 1| ≤ e^{−2π Im x}`. -/
lemma norm_sumKer_add_one_le_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) :
    ‖sumKer x + 1‖ ≤ Real.exp (-(2 * π * x.im)) := by
  rw [sumKer, exp_two_pi_I_of_re_half hx]
  set e := Real.exp (-(2 * π * x.im)) with he
  have hp : 0 < e := Real.exp_pos _
  have : (-(e : ℂ) - 1)⁻¹ + 1 = ((e / (1 + e) : ℝ) : ℂ) := by
    have h1 : (1 : ℂ) + e ≠ 0 := by exact_mod_cast (show (1 : ℝ) + e ≠ 0 by positivity)
    have h2 : -(e : ℂ) - 1 ≠ 0 := fun h ↦ h1 (by linear_combination -h)
    push_cast; field_simp; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- On the lines `Re x ∈ ℤ + ½`: `|K(x)| ≤ 1`. -/
lemma norm_sumKer_le_one_of_re_half {x : ℂ} {k : ℤ} (hx : x.re = k + 1 / 2) :
    ‖sumKer x‖ ≤ 1 := by
  rw [sumKer, exp_two_pi_I_of_re_half hx]
  have hp := Real.exp_pos (-(2 * π * x.im))
  have : -((Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) - 1 =
      -((1 + Real.exp (-(2 * π * x.im)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_inv, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- A function continuous at every point of a continuous path is interval integrable along it. -/
lemma intervalIntegrable_comp_of_continuousAt {f : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ)
    {a b : ℝ} (h : ∀ s ∈ uIcc a b, ContinuousAt f (γ s)) :
    IntervalIntegrable (fun s ↦ f (γ s)) volume a b :=
  ContinuousOn.intervalIntegrable fun s hs ↦
    (ContinuousAt.comp (f := γ) (g := f) (h s hs) hγ.continuousAt).continuousWithinAt

/-- Cauchy's theorem for a rectangle in the form of `rectInt`. -/
lemma rectInt_eq_zero {f : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hf : ∀ x : ℂ, x.re ∈ [[x₀, x₁]] → x.im ∈ [[y₀, y₁]] → DifferentiableAt ℂ f x) :
    rectInt f x₀ x₁ y₀ y₁ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((x₀ : ℂ) + (y₀ : ℂ) * I) ((x₁ : ℂ) + (y₁ : ℂ) * I) (fun x hx ↦ by
      rw [mem_reProdIm] at hx
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hx
      exact (hf x hx.1 hx.2).differentiableWithinAt)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  rw [rectInt]; exact h

/-- **The sum `Σ_{1 ≤ j ≤ J} f(j)` as a shifted contour integral.** With `b = J + ½`, the
boundary integral of `f(x)/(e^{2πix} − 1)` over `[½, b] × [−η, η]` is split, writing
`K = (K + 1) − 1` on the upper half, and the line `Im x = η` is moved to `Im x = h` by Cauchy's
theorem: the sum is `∫_{½}^{b} f(x + ih) dx + i∫_0^h f(½ + iy) dy` plus six pieces in which `f`
is multiplied by a decaying kernel `K` or `K + 1`, or which lie on the right side. -/
theorem sum_eq_shifted_contour {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {η : ℝ} (hη : 0 < η) (J : ℕ) {h M : ℝ} (hηM : η ≤ M)
    (hhM : |h| ≤ M) (hR : ∀ x : ℂ, 1 / 2 ≤ x.re → x.re ≤ J + 1 / 2 → |x.im| ≤ M → x ∈ U) :
    ∑ j ∈ Finset.range J, f ((j : ℂ) + 1) =
      (∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + h * I)) +
        I * (∫ y : ℝ in (0 : ℝ)..h, f (((1 / 2 : ℝ) : ℂ) + y * I)) +
      ((∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + (-η : ℝ) * I) * sumKer (x + (-η : ℝ) * I)) -
        (∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + η * I) * (sumKer (x + η * I) + 1)) +
        I * (∫ y : ℝ in (-η)..η, f (((J + 1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((J + 1 / 2 : ℝ) : ℂ) + y * I)) -
        I * (∫ y : ℝ in (-η)..0, f (((1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..η, f (((1 / 2 : ℝ) : ℂ) + y * I) *
          (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) +
        I * (∫ y : ℝ in h..η, f (((J + 1 / 2 : ℝ) : ℂ) + y * I))) := by
  have hJ : (1 / 2 : ℝ) ≤ J + 1 / 2 := by have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith
  have hcf : ∀ p : ℂ, 1 / 2 ≤ p.re → p.re ≤ J + 1 / 2 → |p.im| ≤ M → ContinuousAt f p :=
    fun p h1 h2 h3 ↦ (hf.differentiableAt (hU.mem_nhds (hR p h1 h2 h3))).continuousAt
  have hηM' : |η| ≤ M := by rw [abs_of_pos hη]; exact hηM
  have hηM'' : |-η| ≤ M := by rw [abs_neg]; exact hηM'
  -- horizontal paths
  have hHx : ∀ c : ℝ, |c| ≤ M → c ≠ 0 → ∀ g : ℂ → ℂ, (∀ p : ℂ, p.im ≠ 0 → ContinuousAt g p) →
      IntervalIntegrable (fun x : ℝ ↦ f (x + c * I) * g (x + c * I)) volume (1 / 2) (J + 1 / 2) :=
    fun c hc hc0 g hg ↦ intervalIntegrable_comp_of_continuousAt (f := fun w ↦ f w * g w)
      (γ := fun x : ℝ ↦ (x : ℂ) + c * I) (by fun_prop) fun s hs ↦ by
        rw [uIcc_of_le hJ] at hs
        exact (hcf _ (by simpa using hs.1) (by simpa using hs.2) (by simpa using hc)).mul
          (hg _ (by simpa using hc0))
  have hH : ∀ c : ℝ, |c| ≤ M →
      IntervalIntegrable (fun x : ℝ ↦ f (x + c * I)) volume (1 / 2) (J + 1 / 2) :=
    fun c hc ↦ intervalIntegrable_comp_of_continuousAt (f := f)
      (γ := fun x : ℝ ↦ (x : ℂ) + c * I) (by fun_prop) fun s hs ↦ by
        rw [uIcc_of_le hJ] at hs
        exact hcf _ (by simpa using hs.1) (by simpa using hs.2) (by simpa using hc)
  -- vertical paths at `Re = a`
  have hV : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ J + 1 / 2 → ∀ y₀ y₁ : ℝ, |y₀| ≤ M → |y₁| ≤ M →
      ∀ g : ℂ → ℂ, (∀ p : ℂ, p.re = a → ContinuousAt g p) →
      IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + y * I) * g ((a : ℂ) + y * I)) volume y₀ y₁ :=
    fun a h1 h2 y₀ y₁ hy₀ hy₁ g hg ↦ intervalIntegrable_comp_of_continuousAt
      (f := fun w ↦ f w * g w) (γ := fun y : ℝ ↦ (a : ℂ) + y * I) (by fun_prop) fun s hs ↦ by
        have hs' : |s| ≤ M := by
          rcases le_total y₀ y₁ with h | h
          · rw [uIcc_of_le h] at hs
            exact abs_le.2 ⟨by linarith [(abs_le.1 hy₀).1, hs.1], by linarith [(abs_le.1 hy₁).2,
              hs.2]⟩
          · rw [uIcc_of_ge h] at hs
            exact abs_le.2 ⟨by linarith [(abs_le.1 hy₁).1, hs.1], by linarith [(abs_le.1 hy₀).2,
              hs.2]⟩
        exact (hcf _ (by simpa using h1) (by simpa using h2) (by simpa using hs')).mul
          (hg _ (by simp))
  have hK1 : ∀ p : ℂ, p.im ≠ 0 → ContinuousAt (fun w ↦ sumKer w + 1) p :=
    fun p hp ↦ (continuousAt_sumKer (ne_int_of_im_ne hp)).add continuousAt_const
  have hK : ∀ p : ℂ, p.im ≠ 0 → ContinuousAt sumKer p :=
    fun p hp ↦ continuousAt_sumKer (ne_int_of_im_ne hp)
  have hKh : ∀ k : ℤ, ∀ p : ℂ, p.re = k + 1 / 2 → ContinuousAt sumKer p :=
    fun k p hp ↦ continuousAt_sumKer (ne_int_of_re_half hp)
  have hKh1 : ∀ k : ℤ, ∀ p : ℂ, p.re = k + 1 / 2 → ContinuousAt (fun w ↦ sumKer w + 1) p :=
    fun k p hp ↦ (hKh k p hp).add continuousAt_const
  have h1 : ∀ p : ℂ, p.re = 1 / 2 → ContinuousAt (fun _ : ℂ ↦ (1 : ℂ)) p :=
    fun _ _ ↦ continuousAt_const
  -- the pieces
  have iTop1 := hHx η hηM' hη.ne' _ hK1
  have iTop := hH η hηM'
  have iL1 := hV (1 / 2) le_rfl hJ (-η) 0 hηM'' (by simp; linarith) sumKer
    (hKh 0 · <| by simpa using ·)
  have iL2 := hV (1 / 2) le_rfl hJ 0 η (by simp; linarith) hηM' sumKer
    (hKh 0 · <| by simpa using ·)
  have iL3 := hV (1 / 2) le_rfl hJ 0 η (by simp; linarith) hηM' _
    (hKh1 0 · <| by simpa using ·)
  have iL4 := hV (1 / 2) le_rfl hJ 0 η (by simp; linarith) hηM' _ h1
  have iL5 := hV (1 / 2) le_rfl hJ 0 h (by simp; linarith) hhM _ h1
  simp only [mul_one] at iL4 iL5
  rw [sum_eq_rectInt_mul_sumKer hU hf hη J (fun x h1 h2 h3 ↦ hR x h1 h2 (h3.trans hηM)), rectInt]
  have hC := rectInt_eq_zero (f := f) (x₀ := 1 / 2) (x₁ := J + 1 / 2) (y₀ := h) (y₁ := η)
    fun x hx hy ↦ by
      rw [uIcc_of_le hJ] at hx
      refine hf.differentiableAt (hU.mem_nhds (hR x hx.1 hx.2 ?_))
      rcases le_total h η with h' | h'
      · rw [uIcc_of_le h'] at hy
        exact abs_le.2 ⟨by linarith [(abs_le.1 hhM).1, hy.1], by linarith [hy.2]⟩
      · rw [uIcc_of_ge h'] at hy
        exact abs_le.2 ⟨by linarith [hy.1], by linarith [(abs_le.1 hhM).2, hy.2]⟩
  rw [rectInt] at hC
  have e1 : (∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + η * I) * sumKer (x + η * I)) =
      (∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + η * I) * (sumKer (x + η * I) + 1)) -
        ∫ x : ℝ in (1 / 2)..(J + 1 / 2), f (x + η * I) := by
    rw [← intervalIntegral.integral_sub iTop1 iTop]; congr 1; ext x; ring
  have e2 : (∫ y : ℝ in (-η)..η, f (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ in (-η)..0, f (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) +
      ((∫ y : ℝ in (0 : ℝ)..η, f (((1 / 2 : ℝ) : ℂ) + y * I) *
        (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) -
        ∫ y : ℝ in (0 : ℝ)..η, f (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    rw [← intervalIntegral.integral_sub iL3 iL4, ← integral_add_adjacent_intervals iL1 iL2]
    congr 1; congr 1; ext y; ring
  have e3 : (∫ y : ℝ in h..η, f (((1 / 2 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ in (0 : ℝ)..η, f (((1 / 2 : ℝ) : ℂ) + y * I)) -
        ∫ y : ℝ in (0 : ℝ)..h, f (((1 / 2 : ℝ) : ℂ) + y * I) :=
    (intervalIntegral.integral_interval_sub_left iL4 iL5).symm
  rw [e1, e2]
  rw [e3] at hC
  linear_combination -hC

end QSeries.Analytic
