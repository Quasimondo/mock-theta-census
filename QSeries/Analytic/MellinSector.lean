module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import QSeries.Analytic.StripShift
import Mathlib.Tactic

/-!
# Mellin transforms of functions holomorphic in a sector; vertical bounds for `Γ`

* `integral_vertical_eq`: shifting a vertical line of integration across a strip, for an
  integrand bounded by `Ce^{−κ|Im ρ|}` on the strip;
* `mellin_eq_integral_exp`: `mellin f ρ = ∫_ℝ e^{ρu} f(e^u) du`;
* `mellin_rotate`, `norm_mellin_le_of_rotate`: if `φ` is holomorphic on the sector
  `0 ≤ arg t ≤ θ` (or `θ ≤ arg t ≤ 0`) with `‖φ(e^{u+iα})‖e^{u Re ρ} ≤ Ce^{−κ|u|}` there, then the
  Mellin transform of `φ` on the positive axis is the integral along the ray `arg t = θ`, and
  `‖mellin φ ρ‖ ≤ e^{−θ Im ρ}·2C/κ`;
* `norm_Gamma_le_exp`: `‖Γ(ρ)‖ ≤ Ke^{−θ|Im ρ|}` on `x₁ ≤ Re ρ ≤ x₂`, for `0 < x₁` and
  `0 ≤ θ < π/2`;
* `norm_Gamma_add_div_le`: `‖Γ(a + b)/Γ(a)‖ ≤ K(1 + |Im a|)^m` on `x₁ ≤ Re a ≤ x₂`,
  `y₁ ≤ Re(a + b)` (`0 < x₁`, `0 < y₁`);
* `sectorSet a b = {z ≠ 0 : a < arg z < b}`: open (`isOpen_sectorSet`, `b ≤ π`) and
  preconnected (`isPreconnected_sectorSet`, `−π ≤ a`, `b ≤ π`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

/-! ### Vertical lines -/

/-- **Shifting a vertical line across a strip**: if `f` is holomorphic on the closed strip between
`Re ρ = a` and `Re ρ = b` and `‖f(x + iτ)‖ ≤ Ce^{−κ|τ|}` there, `κ > 0`, then
`∫ f(a + iτ) dτ = ∫ f(b + iτ) dτ`. -/
theorem integral_vertical_eq {f : ℂ → ℂ} {a b C κ : ℝ}
    (hd : ∀ z : ℂ, z.re ∈ [[a, b]] → DifferentiableAt ℂ f z) (hκ : 0 < κ)
    (hb : ∀ τ : ℝ, ∀ x ∈ [[a, b]], ‖f (x + τ * I)‖ ≤ C * Real.exp (-(κ * |τ|))) :
    ∫ τ : ℝ, f (a + τ * I) = ∫ τ : ℝ, f (b + τ * I) := by
  set g : ℂ → ℂ := fun w ↦ f (-(I * w)) with hg
  have hgw : ∀ (t c : ℝ), g (t + c * I) = f (c + (-t) * I) := fun t c ↦ by
    simp only [hg]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  have h := integral_horizontal_eq (f := g) (c₁ := a) (c₂ := b) (C := C) (κ := κ) ?_ hκ ?_
  · simp_rw [hgw] at h
    have e : ∀ c : ℝ, ∫ t : ℝ, f (c + ((-t : ℝ) : ℂ) * I) = ∫ τ : ℝ, f (c + τ * I) := fun c ↦
      integral_neg_eq_self (fun τ : ℝ ↦ f (c + τ * I)) volume
    have e2 : ∀ c : ℝ, ∫ t : ℝ, f (c + (-(t : ℂ)) * I) = ∫ τ : ℝ, f (c + τ * I) := fun c ↦ by
      rw [← e c]; simp
    rw [e2, e2] at h
    exact h
  · intro z hz
    have : (-(I * z)).re = z.im := by simp
    exact (hd _ (this ▸ hz)).comp z (by fun_prop)
  · intro t s hs
    rw [hgw]
    have := hb (-t) s hs
    rw [abs_neg] at this
    push_cast at this
    exact this

/-! ### Mellin transforms in logarithmic coordinates -/

lemma ofReal_exp_cpow (u : ℝ) (z : ℂ) : ((Real.exp u : ℝ) : ℂ) ^ z = cexp (u * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'), ← ofReal_log
    (Real.exp_pos u).le, Real.log_exp]

/-- `mellin f ρ = ∫_ℝ e^{ρu} f(e^u) du`. -/
theorem mellin_eq_integral_exp (f : ℝ → ℂ) (ρ : ℂ) :
    mellin f ρ = ∫ u : ℝ, cexp (ρ * u) * f (Real.exp u) := by
  rw [mellin, ← integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, real_smul, ofReal_exp_cpow]
  rw [ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- **Rotating a Mellin transform into a sector.** If `φ` is holomorphic at `e^w` for
`Im w` between `0` and `θ`, and `‖φ(e^{u+iα})‖e^{u Re ρ} ≤ Ce^{−κ|u|}` there (`κ > 0`), then
`mellin φ ρ = ∫_ℝ e^{ρ(u + iθ)} φ(e^{u+iθ}) du`. -/
theorem mellin_rotate {φ : ℂ → ℂ} {ρ : ℂ} {θ C κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ w : ℂ, w.im ∈ [[0, θ]] → DifferentiableAt ℂ φ (cexp w))
    (hb : ∀ u : ℝ, ∀ α ∈ [[0, θ]], ‖φ (cexp (u + α * I))‖ * Real.exp (ρ.re * u) ≤
      C * Real.exp (-(κ * |u|))) :
    mellin (fun t : ℝ ↦ φ t) ρ = ∫ u : ℝ, cexp (ρ * (u + θ * I)) * φ (cexp (u + θ * I)) := by
  rw [mellin_eq_integral_exp]
  set h : ℂ → ℂ := fun w ↦ cexp (ρ * w) * φ (cexp w) with hh
  have e0 : ∀ u : ℝ, cexp (ρ * u) * φ (((Real.exp u : ℝ)) : ℂ) = h (u + (0 : ℝ) * I) := by
    intro u; simp [hh, ofReal_exp]
  simp_rw [e0]
  have := integral_horizontal_eq (f := h) (c₁ := 0) (c₂ := θ)
    (C := C * Real.exp (|ρ.im| * |θ|)) (κ := κ) ?_ hκ ?_
  · rw [this]
  · intro z hz
    exact (differentiableAt_id.const_mul ρ).cexp.mul ((hd z hz).comp z differentiableAt_exp)
  · intro t s hs
    simp only [hh]
    rw [norm_mul, Complex.norm_exp]
    have hre : (ρ * (t + s * I)).re = ρ.re * t - ρ.im * s := by simp [mul_re]
    rw [hre]
    have hs' : |s| ≤ |θ| := by
      rcases le_total 0 θ with h0 | h0
      · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    have h1 : Real.exp (ρ.re * t - ρ.im * s) ≤ Real.exp (ρ.re * t) * Real.exp (|ρ.im| * |θ|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : -(ρ.im * s) ≤ |ρ.im| * |θ| := by
        calc -(ρ.im * s) ≤ |ρ.im * s| := neg_le_abs _
          _ = |ρ.im| * |s| := abs_mul _ _
          _ ≤ |ρ.im| * |θ| := mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
      linarith
    have h2 := hb t s hs
    calc Real.exp (ρ.re * t - ρ.im * s) * ‖φ (cexp (t + s * I))‖
        ≤ Real.exp (ρ.re * t) * Real.exp (|ρ.im| * |θ|) * ‖φ (cexp (t + s * I))‖ := by
          gcongr
      _ = (‖φ (cexp (t + s * I))‖ * Real.exp (ρ.re * t)) * Real.exp (|ρ.im| * |θ|) := by ring
      _ ≤ C * Real.exp (-(κ * |t|)) * Real.exp (|ρ.im| * |θ|) := by gcongr
      _ = _ := by ring

/-- Under the hypotheses of `mellin_rotate`, `‖mellin φ ρ‖ ≤ e^{−θ Im ρ}·2C/κ`. -/
theorem norm_mellin_le_of_rotate {φ : ℂ → ℂ} {ρ : ℂ} {θ C κ : ℝ} (hκ : 0 < κ)
    (hd : ∀ w : ℂ, w.im ∈ [[0, θ]] → DifferentiableAt ℂ φ (cexp w))
    (hb : ∀ u : ℝ, ∀ α ∈ [[0, θ]], ‖φ (cexp (u + α * I))‖ * Real.exp (ρ.re * u) ≤
      C * Real.exp (-(κ * |u|))) :
    ‖mellin (fun t : ℝ ↦ φ t) ρ‖ ≤ Real.exp (-(θ * ρ.im)) * (2 * C / κ) := by
  rw [mellin_rotate hκ hd hb]
  have hb' : ∀ u : ℝ, ‖cexp (ρ * (u + θ * I)) * φ (cexp (u + θ * I))‖ ≤
      Real.exp (-(θ * ρ.im)) * C * Real.exp (-(κ * |u|)) := by
    intro u
    rw [norm_mul, Complex.norm_exp]
    have hre : (ρ * (u + θ * I)).re = ρ.re * u + -(θ * ρ.im) := by simp [mul_re]; ring
    rw [hre, Real.exp_add]
    have := hb u θ right_mem_uIcc
    calc Real.exp (ρ.re * u) * Real.exp (-(θ * ρ.im)) * ‖φ (cexp (u + θ * I))‖
        = Real.exp (-(θ * ρ.im)) * (‖φ (cexp (u + θ * I))‖ * Real.exp (ρ.re * u)) := by ring
      _ ≤ Real.exp (-(θ * ρ.im)) * (C * Real.exp (-(κ * |u|))) := by gcongr
      _ = _ := by ring
  have hi := norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hκ).const_mul
    (Real.exp (-(θ * ρ.im)) * C)) (Eventually.of_forall hb')
  rw [integral_const_mul, integral_exp_neg_mul_abs hκ] at hi
  calc _ ≤ Real.exp (-(θ * ρ.im)) * C * (2 / κ) := hi
    _ = _ := by ring

/-! ### Vertical decay of `Γ` -/

/-- `e^{−ce^u}e^{Xu} ≤ (N!/c^N)e^{−u}` for `u ≥ 0`, `N = ⌈X⌉₊ + 1`. -/
lemma exp_neg_mul_exp_mul_le {c X u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    Real.exp (-(c * Real.exp u)) * Real.exp (X * u) ≤
      ((⌈X⌉₊ + 1).factorial / c ^ (⌈X⌉₊ + 1)) * Real.exp (-u) := by
  set N := ⌈X⌉₊ + 1
  have hN : X + 1 ≤ N := by
    have := Nat.le_ceil X
    simp only [N]; push_cast; linarith
  have h1 := Real.pow_div_factorial_le_exp (x := c * Real.exp u) (by positivity) N
  have hpos : 0 < (c * Real.exp u) ^ N := by positivity
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h2 : Real.exp (-(c * Real.exp u)) ≤ N.factorial / (c * Real.exp u) ^ N := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    rw [inv_div]; exact h1
  calc Real.exp (-(c * Real.exp u)) * Real.exp (X * u)
      ≤ N.factorial / (c * Real.exp u) ^ N * Real.exp (X * u) := by gcongr
    _ = (N.factorial / c ^ N) * (Real.exp (X * u) / Real.exp u ^ N) := by
        rw [mul_pow]; field_simp
    _ ≤ (N.factorial / c ^ N) * Real.exp (-u) := by
        gcongr
        rw [← Real.exp_nat_mul, ← Real.exp_sub]
        refine Real.exp_le_exp.2 ?_
        nlinarith

lemma mellin_cexp_neg {ρ : ℂ} (hρ : 0 < ρ.re) :
    mellin (fun t : ℝ ↦ cexp (-(t : ℂ))) ρ = Gamma ρ := by
  rw [Gamma_eq_integral hρ, GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul, ofReal_exp, ofReal_neg]
  ring

/-- **Vertical decay of `Γ`**: for `0 < x₁` and `0 ≤ θ < π/2` there is `K` with
`‖Γ(ρ)‖ ≤ Ke^{−θ|Im ρ|}` on `x₁ ≤ Re ρ ≤ x₂`. -/
theorem norm_Gamma_le_exp {x₁ x₂ θ : ℝ} (hx₁ : 0 < x₁) (hθ0 : 0 ≤ θ) (hθ : θ < π / 2) :
    ∃ K : ℝ, ∀ ρ : ℂ, x₁ ≤ ρ.re → ρ.re ≤ x₂ → ‖Gamma ρ‖ ≤ K * Real.exp (-(θ * |ρ.im|)) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ⟩
  set c := Real.cos θ
  set N := ⌈x₂⌉₊ + 1
  set C : ℝ := max 1 (N.factorial / c ^ N)
  set κ : ℝ := min x₁ 1
  have hκ : 0 < κ := lt_min hx₁ one_pos
  refine ⟨2 * C / κ, fun ρ h1 h2 ↦ ?_⟩
  have hρ : 0 < ρ.re := lt_of_lt_of_le hx₁ h1
  -- the bound in the sector `|arg| ≤ θ`
  have hbd : ∀ θ' : ℝ, |θ'| = θ → ∀ u : ℝ, ∀ α ∈ [[0, θ']],
      ‖cexp (-cexp (u + α * I))‖ * Real.exp (ρ.re * u) ≤ C * Real.exp (-(κ * |u|)) := by
    intro θ' hθ' u α hα
    have hα' : |α| ≤ θ := by
      rcases le_total 0 θ' with h0 | h0
      · rw [uIcc_of_le h0] at hα; rw [abs_of_nonneg hα.1]; rw [abs_of_nonneg h0] at hθ'
        linarith [hα.2]
      · rw [uIcc_of_ge h0] at hα; rw [abs_of_nonpos hα.2]; rw [abs_of_nonpos h0] at hθ'
        linarith [hα.1]
    have hcos : c ≤ Real.cos α := by
      rw [← Real.cos_abs α]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hα'
    have hn : ‖cexp (-cexp (u + α * I))‖ = Real.exp (-(Real.cos α * Real.exp u)) := by
      rw [Complex.norm_exp, neg_re, Complex.exp_re]
      simp
      ring
    rw [hn]
    have hcα : 0 < Real.cos α := lt_of_lt_of_le hc hcos
    rcases le_total u 0 with hu | hu
    · have e1 : Real.exp (-(Real.cos α * Real.exp u)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_pos hcα (Real.exp_pos u)
        linarith
      have e2 : Real.exp (ρ.re * u) ≤ Real.exp (-(κ * |u|)) := by
        refine Real.exp_le_exp.2 ?_
        rw [abs_of_nonpos hu]
        have : κ ≤ ρ.re := (min_le_left _ _).trans h1
        nlinarith
      calc Real.exp (-(Real.cos α * Real.exp u)) * Real.exp (ρ.re * u)
          ≤ 1 * Real.exp (-(κ * |u|)) :=
            mul_le_mul e1 e2 (Real.exp_pos _).le zero_le_one
        _ ≤ C * Real.exp (-(κ * |u|)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have e1 : Real.exp (-(Real.cos α * Real.exp u)) ≤ Real.exp (-(c * Real.exp u)) := by
        refine Real.exp_le_exp.2 ?_
        have := Real.exp_pos u
        nlinarith
      have e2 : Real.exp (ρ.re * u) ≤ Real.exp (x₂ * u) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
      have e3 : Real.exp (-u) ≤ Real.exp (-(κ * |u|)) := by
        refine Real.exp_le_exp.2 ?_
        rw [abs_of_nonneg hu]
        have : κ ≤ 1 := min_le_right _ _
        nlinarith
      calc Real.exp (-(Real.cos α * Real.exp u)) * Real.exp (ρ.re * u)
          ≤ Real.exp (-(c * Real.exp u)) * Real.exp (x₂ * u) :=
            mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ ≤ (N.factorial / c ^ N) * Real.exp (-u) := exp_neg_mul_exp_mul_le hc hu
        _ ≤ C * Real.exp (-(κ * |u|)) :=
            mul_le_mul (le_max_right _ _) e3 (Real.exp_pos _).le
              ((zero_le_one).trans (le_max_left _ _))
  have hdiff : ∀ θ' : ℝ, ∀ w : ℂ, w.im ∈ [[0, θ']] →
      DifferentiableAt ℂ (fun t ↦ cexp (-t)) (cexp w) := fun _ _ _ ↦ by fun_prop
  rcases le_total 0 ρ.im with him | him
  · have := norm_mellin_le_of_rotate hκ (hdiff θ) (hbd θ (abs_of_nonneg hθ0))
    rw [mellin_cexp_neg hρ] at this
    rw [abs_of_nonneg him]
    calc ‖Gamma ρ‖ ≤ Real.exp (-(θ * ρ.im)) * (2 * C / κ) := this
      _ = 2 * C / κ * Real.exp (-(θ * ρ.im)) := by ring
  · have := norm_mellin_le_of_rotate hκ (hdiff (-θ)) (hbd (-θ) (by rw [abs_neg,
      abs_of_nonneg hθ0]))
    rw [mellin_cexp_neg hρ] at this
    rw [abs_of_nonpos him]
    calc ‖Gamma ρ‖ ≤ Real.exp (-(-θ * ρ.im)) * (2 * C / κ) := this
      _ = 2 * C / κ * Real.exp (-(θ * -ρ.im)) := by ring_nf

/-! ### Ratios of Gamma values -/

lemma Gamma_add_nat_eq (a : ℂ) (ha : 0 < a.re) (m : ℕ) :
    Gamma (a + m) = (∏ k ∈ Finset.range m, (a + k)) * Gamma a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : a + m ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]
    rw [show a + ((m + 1 : ℕ) : ℂ) = (a + m) + 1 by push_cast; ring, Gamma_add_one _ hne, ih,
      Finset.prod_range_succ]
    ring

lemma norm_betaIntegral_le {p q : ℂ} {y : ℝ} (hy : 0 < y) (hp : y ≤ p.re) (hq : 0 < q.re) :
    ‖betaIntegral p q‖ ≤ ‖betaIntegral y q.re‖ := by
  have hint := betaIntegral_convergent (u := (y : ℂ)) (v := (q.re : ℂ)) (by simpa using hy)
    (by simpa using hq)
  have hval : betaIntegral (y : ℂ) (q.re : ℂ) =
      ((∫ x : ℝ in (0 : ℝ)..1, x ^ (y - 1) * (1 - x) ^ (q.re - 1) : ℝ) : ℂ) := by
    rw [betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [ofReal_mul, ofReal_cpow hx.1, ofReal_cpow (by linarith [hx.2])]
    push_cast; ring_nf
  have hpos : 0 ≤ ∫ x : ℝ in (0 : ℝ)..1, x ^ (y - 1) * (1 - x) ^ (q.re - 1) :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      mul_nonneg (Real.rpow_nonneg hx.1 _) (Real.rpow_nonneg (by linarith [hx.2]) _)
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hpos, betaIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hint' : IntervalIntegrable (fun x : ℝ ↦ x ^ (y - 1) * (1 - x) ^ (q.re - 1)) volume 0 1 := by
    refine (hint.norm).congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_le zero_le_one] at hx
    have e1 : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    simp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, e1,
      norm_cpow_eq_rpow_re_of_pos (by linarith [hx.2] : (0 : ℝ) < 1 - x)]
    simp
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ hint' fun x hx ↦ ?_
  · exact (betaIntegral_convergent (by linarith) hq).norm
  · have e1 : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, e1,
      norm_cpow_eq_rpow_re_of_pos (by linarith [hx.2] : (0 : ℝ) < 1 - x)]
    simp only [sub_re, one_re, ofReal_re]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le
      (by linarith)) (Real.rpow_nonneg (by linarith [hx.2]) _)

/-- **Ratios of Gamma values**: for `0 < x₁`, `0 < y₁` and `b : ℂ` there are `K`, `m` with
`‖Γ(a + b)/Γ(a)‖ ≤ K(1 + |Im a|)^m` on `x₁ ≤ Re a ≤ x₂`, `y₁ ≤ Re(a + b)`. -/
theorem norm_Gamma_add_div_le (b : ℂ) {x₁ x₂ y₁ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) :
    ∃ K : ℝ, ∃ m : ℕ, ∀ a : ℂ, x₁ ≤ a.re → a.re ≤ x₂ → y₁ ≤ (a + b).re →
      ‖Gamma (a + b) / Gamma a‖ ≤ K * (1 + |a.im|) ^ m := by
  set m : ℕ := ⌈b.re⌉₊ + 1
  have hm : b.re < m := by
    have := Nat.le_ceil b.re; simp only [m]; push_cast; linarith
  have hq : 0 < ((m : ℂ) - b).re := by simp; linarith
  have hGq : Gamma ((m : ℂ) - b) ≠ 0 := Gamma_ne_zero_of_re_pos hq
  refine ⟨‖betaIntegral y₁ ((m : ℂ) - b).re‖ / ‖Gamma ((m : ℂ) - b)‖ * (|x₂| + m + 1) ^ m, m,
    fun a h1 h2 h3 ↦ ?_⟩
  have ha : 0 < a.re := lt_of_lt_of_le hx₁ h1
  have hab : 0 < (a + b).re := lt_of_lt_of_le hy₁ h3
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  have hB := Gamma_mul_Gamma_eq_betaIntegral hab hq
  rw [show a + b + ((m : ℂ) - b) = a + m by ring, Gamma_add_nat_eq a ha m] at hB
  have e : Gamma (a + b) / Gamma a =
      (∏ k ∈ Finset.range m, (a + k)) * betaIntegral (a + b) ((m : ℂ) - b) /
        Gamma ((m : ℂ) - b) := by
    field_simp
    linear_combination hB
  rw [e, norm_div, norm_mul, norm_prod]
  have hP : ∏ k ∈ Finset.range m, ‖a + k‖ ≤ ((|x₂| + m + 1) * (1 + |a.im|)) ^ m := by
    rw [← Finset.card_range m, ← Finset.prod_const]
    rw [Finset.card_range]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hk).le
    calc ‖a + k‖ ≤ ‖a‖ + k := by
          refine (norm_add_le _ _).trans ?_
          simp
      _ ≤ |a.re| + |a.im| + k := by gcongr; exact Complex.norm_le_abs_re_add_abs_im a
      _ ≤ (|x₂| + m + 1) * (1 + |a.im|) := by
          have : |a.re| ≤ |x₂| := by
            rw [abs_of_pos ha]; exact h2.trans (le_abs_self _)
          nlinarith [abs_nonneg a.im, abs_nonneg x₂]
  have hBb := norm_betaIntegral_le hy₁ h3 hq
  rw [mul_pow] at hP
  calc (∏ k ∈ Finset.range m, ‖a + k‖) * ‖betaIntegral (a + b) ((m : ℂ) - b)‖ /
        ‖Gamma ((m : ℂ) - b)‖
      ≤ ((|x₂| + m + 1) ^ m * (1 + |a.im|) ^ m) * ‖betaIntegral y₁ ((m : ℂ) - b).re‖ /
        ‖Gamma ((m : ℂ) - b)‖ := by gcongr
    _ = _ := by ring

/-! ### Sectors -/

/-- The open sector `{z ≠ 0 : a < arg z < b}`. -/
def sectorSet (a b : ℝ) : Set ℂ := {z | z ≠ 0 ∧ a < arg z ∧ arg z < b}

theorem isOpen_sectorSet {a b : ℝ} (hb : b ≤ π) : IsOpen (sectorSet a b) := by
  have hsub : sectorSet a b = slitPlane ∩ arg ⁻¹' Ioo a b := by
    ext z
    simp only [sectorSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo,
      mem_slitPlane_iff_arg]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨by linarith, h0⟩, h1, h2⟩
    · rintro ⟨⟨_, h0⟩, h1, h2⟩; exact ⟨h0, h1, h2⟩
  rw [hsub]
  exact ContinuousOn.isOpen_inter_preimage (fun z hz ↦ (continuousAt_arg hz).continuousWithinAt)
    isOpen_slitPlane isOpen_Ioo

theorem isPreconnected_sectorSet {a b : ℝ} (ha : -π ≤ a) (hb : b ≤ π) :
    IsPreconnected (sectorSet a b) := by
  have himg : sectorSet a b =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp (p.2 * I)) '' (Ioi 0 ×ˢ Ioo a b) := by
    ext z
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨(‖z‖, arg z), ⟨norm_pos_iff.2 h0, h1, h2⟩, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, φ⟩, ⟨hr, h1, h2⟩, rfl⟩
      have hr' : (0 : ℝ) < r := hr
      have h1 : a < φ := h1
      have h2 : φ < b := h2
      have harg : arg ((r : ℂ) * cexp (φ * I)) = φ := by
        rw [arg_real_mul _ hr', exp_mul_I]
        exact arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 hr'.ne') (Complex.exp_ne_zero _), ?_, ?_⟩
      · rw [harg]; exact h1
      · rw [harg]; exact h2
  rw [himg]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (by fun_prop)

end QSeries.Analytic
