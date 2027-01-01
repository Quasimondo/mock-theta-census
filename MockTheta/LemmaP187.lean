module

public import MockTheta.Clausen
public import MockTheta.LemmaP187c
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-!
# Lemma P187 (a), (b), (d) of v189

Elementary inequalities for `Φ_i(u) = −u²/2 + ½Li₂(i·e^{iu})` and `Φ₁(u) = −u²/2 + ½Li₂(e^{iu})`
on the real line, from the Fourier series `Re Li₂(e^{ix}) = π²/6 − x(2π − x)/4` (`0 ≤ x ≤ 2π`) and
`Im Li₂(e^{ix}) = Cl₂(x)` with the properties of `Cl₂` in `MockTheta/Clausen.lean`. The values at
the saddle `−π/6` use the continuation of `Li₂` to `ℂ ∖ [1, ∞)`. Part (c) is
`MockTheta/LemmaP187c.lean`; `lemmaP187` is the conjunction of the four parts.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.V189

/-! ### `Φ_i` and `Φ₁` on the real line -/

/-- `Φ_i(u) = −u²/2 + ½Li₂(i·e^{iu})` (the series of `Li₂`). -/
def PhiI (u : ℂ) : ℂ := -u ^ 2 / 2 + V210.Li2 (I * cexp (I * u)) / 2

/-- `Φ_i` with the analytic continuation of `Li₂` to `ℂ ∖ [1, ∞)`. -/
def PhiIc (u : ℂ) : ℂ := -u ^ 2 / 2 + Li2c (I * cexp (I * u)) / 2

/-- `Φ_i′(u) = −u − (i/2)·log(1 − i·e^{iu})`. -/
def PhiI' (u : ℂ) : ℂ := -u - I / 2 * Complex.log (1 - I * cexp (I * u))

lemma I_mul_exp (u : ℝ) : I * cexp (I * u) = cexp (((u + π / 2 : ℝ) : ℂ) * I) := by
  have hI : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  rw [show I * cexp (I * u) = cexp (((π / 2 : ℝ) : ℂ) * I) * cexp (I * u) by rw [hI],
    ← Complex.exp_add]
  congr 1; push_cast; ring

lemma PhiI_re_im (u : ℝ) : (PhiI u).re = -u ^ 2 / 2 + Cc2 (u + π / 2) / 2 ∧
    (PhiI u).im = Cl2 (u + π / 2) / 2 := by
  rw [PhiI, I_mul_exp, Li2_exp]
  constructor
  · simp [sq]
  · simp [sq]

lemma Phi_re_im (u : ℝ) : (V210.Phi u).re = -u ^ 2 / 2 + Cc2 u / 2 ∧
    (V210.Phi u).im = Cl2 u / 2 := by
  rw [V210.Phi, mul_comm I, Li2_exp]
  constructor
  · simp [sq]
  · simp [sq]

lemma PhiIc_eq {u : ℂ} (hu : 0 ≤ u.im) (h1 : I * cexp (I * u) ≠ 1) : PhiIc u = PhiI u := by
  rw [PhiIc, PhiI, Li2c_eq_Li2 _ h1]
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
  rw [Real.exp_le_one_iff]; linarith

lemma hasDerivAt_PhiIc {u : ℂ} (hu : I * cexp (I * u) ∈ Uslit) :
    HasDerivAt PhiIc (PhiI' u) u := by
  set w := I * cexp (I * u)
  have hw0 : w ≠ 0 := mul_ne_zero I_ne_zero (Complex.exp_ne_zero _)
  have hin : HasDerivAt (fun z : ℂ ↦ I * cexp (I * z)) (w * I) u := by
    have := (((hasDerivAt_id u).const_mul I).cexp).const_mul I
    refine this.congr_deriv ?_; simp only [w, id]; ring
  have h := ((hasDerivAt_pow 2 u).neg.div_const 2).add
    (((hasDerivAt_Li2c hu).comp u hin).div_const 2)
  refine h.congr_deriv ?_
  rw [fL_eq hw0, PhiI']
  field_simp
  ring

lemma hasDerivAt_PhiI' {u : ℂ} (hu : 1 - I * cexp (I * u) ∈ slitPlane) :
    HasDerivAt PhiI' (-1 - I * cexp (I * u) / (2 * (1 - I * cexp (I * u)))) u := by
  set w := I * cexp (I * u)
  have hw1 : 1 - w ≠ 0 := slitPlane_ne_zero hu
  have hin : HasDerivAt (fun z : ℂ ↦ 1 - I * cexp (I * z)) (-(w * I)) u := by
    have := ((((hasDerivAt_id u).const_mul I).cexp).const_mul I).const_sub 1
    refine this.congr_deriv ?_; simp only [w, id]; ring
  have h := (hasDerivAt_id u).neg.sub ((hin.clog hu).const_mul (I / 2))
  refine h.congr_deriv ?_
  have hw1' : 1 - I * cexp (I * u) ≠ 0 := hw1
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

/-! ### Part (a) -/

lemma PhiI_re_le (u : ℝ) : (PhiI u).re ≤ -(3 / 8) * (u + π / 6) ^ 2 := by
  rw [(PhiI_re_im u).1]
  have hp := Real.pi_pos
  by_cases h : 0 ≤ u + π / 2 ∧ u + π / 2 ≤ 2 * π
  · rw [Cc2_eq h.1 h.2]; nlinarith
  · have h2 := Cc2_le (u + π / 2)
    have : 0 ≤ (u + π / 2) * (u - 3 * π / 2) := by
      rcases not_and_or.1 h with h | h <;> push Not at h <;> nlinarith
    nlinarith

lemma PhiI_re_eq {u : ℝ} (h1 : -(π / 2) ≤ u) (h2 : u ≤ 3 * π / 2) :
    (PhiI u).re = -(3 / 8) * (u + π / 6) ^ 2 := by
  rw [(PhiI_re_im u).1, Cc2_eq (by linarith) (by linarith)]; ring

lemma abs_PhiI_im_le (u : ℝ) : |(PhiI u).im| ≤ V210.Vcl / 2 := by
  rw [(PhiI_re_im u).2, abs_div, abs_two, V210.Vcl_eq]
  exact div_le_div_of_nonneg_right (abs_Cl2_le _) zero_le_two

lemma exp_pi_div_three : cexp (((π / 3 : ℝ) : ℂ) * I) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]; push_cast; ring

lemma exp_pi_div_six : cexp (((π / 6 : ℝ) : ℂ) * I) = ((√3 / 2 : ℝ) : ℂ) + 1 / 2 * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six]; push_cast; ring

lemma w0_eq : I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) = cexp (((π / 3 : ℝ) : ℂ) * I) := by
  rw [I_mul_exp]; congr 3; ring

lemma one_sub_w0 : 1 - cexp (((π / 3 : ℝ) : ℂ) * I) = cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
  rw [exp_pi_div_three, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring

/-- **Lemma P187 (a)** of v189.

[formalises: v189 Lemma P187 (a)]

Scope: `Φ_i(u) = −u²/2 + ½Li₂(i·e^{iu})` with the series of `Li₂` (`PhiI`) for real `u`:
`Re Φ_i(u) ≤ −(3/8)(u + π/6)²`, with equality for `−π/2 ≤ u ≤ 3π/2`, and
`Im Φ_i(u) = ½Cl₂(u + π/2)` (`Cl2`, the series), `|Im Φ_i(u)| ≤ V/2`, `V = Cl₂(π/3)` (`Vcl`).
The values at `−π/6` are for `Φ_i` with the analytic continuation of `Li₂` to `ℂ ∖ [1, ∞)`
(`PhiIc`, equal to `PhiI` for `Im u ≥ 0` where `i·e^{iu} ≠ 1`, `PhiIc_eq`): `Φ_i(−π/6) = iV/2`,
`Φ_i′(−π/6) = 0` (a `HasDerivAt` of `PhiIc`), and `Φ_i″(−π/6) = −(√3/2)e^{iπ/6}` (a `HasDerivAt`
of the explicit `Φ_i′(u) = −u − (i/2)·log(1 − i·e^{iu})`, `PhiI'`). -/
theorem lemmaP187_a :
    (∀ u : ℝ, (PhiI u).re ≤ -(3 / 8) * (u + π / 6) ^ 2) ∧
    (∀ u : ℝ, -(π / 2) ≤ u → u ≤ 3 * π / 2 → (PhiI u).re = -(3 / 8) * (u + π / 6) ^ 2) ∧
    (∀ u : ℝ, (PhiI u).im = Cl2 (u + π / 2) / 2 ∧ |(PhiI u).im| ≤ V210.Vcl / 2) ∧
    PhiIc ((-(π / 6) : ℝ) : ℂ) = V210.Vcl / 2 * I ∧
    HasDerivAt PhiIc 0 ((-(π / 6) : ℝ) : ℂ) ∧
    HasDerivAt PhiI' (-(√3 / 2 : ℝ) * cexp (((π / 6 : ℝ) : ℂ) * I)) ((-(π / 6) : ℝ) : ℂ) := by
  have hp := Real.pi_pos
  have hw0U : I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) ∈ Uslit := by
    rw [w0_eq]; exact mem_Ud_of_norm_le (by rw [Complex.norm_exp_ofReal_mul_I])
      (exp_ne_one (by positivity) (by linarith))
  have hslit : 1 - I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) ∈ slitPlane := hw0U
  refine ⟨PhiI_re_le, fun u h1 h2 ↦ PhiI_re_eq h1 h2, fun u ↦ ⟨(PhiI_re_im u).2,
    abs_PhiI_im_le u⟩, ?_, ?_, ?_⟩
  · rw [PhiIc_eq (by simp) (by rw [w0_eq]; exact exp_ne_one (by positivity) (by linarith))]
    apply Complex.ext
    · rw [(PhiI_re_im _).1, show -(π / 6) + π / 2 = π / 3 by ring,
        Cc2_eq (by positivity) (by linarith)]
      simp; ring
    · rw [(PhiI_re_im _).2, show -(π / 6) + π / 2 = π / 3 by ring, V210.Vcl_eq]
      simp
  · refine (hasDerivAt_PhiIc hw0U).congr_deriv ?_
    rw [PhiI', w0_eq, one_sub_w0, Complex.log_exp (by simp; linarith) (by simp; linarith)]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  · refine (hasDerivAt_PhiI' hslit).congr_deriv ?_
    rw [w0_eq, exp_pi_div_three, exp_pi_div_six]
    push_cast
    set q : ℂ := (√3 : ℂ)
    have hs : q ^ 2 = 3 := by
      simp only [q]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hne : (2 : ℂ) * (1 - (1 / 2 + q / 2 * I)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp [q] at this; norm_num at this
    have key : (1 / 2 + q / 2 * I) / (2 * (1 - (1 / 2 + q / 2 * I))) = -1 / 4 + q / 4 * I := by
      rw [div_eq_iff hne]
      linear_combination (I ^ 2 / 4) * hs + (3 / 4) * Complex.I_sq
    rw [key]
    linear_combination (1 / 4) * hs

/-! ### Part (b) -/

lemma sqrt15_le : √15 ≤ 3.873 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), Real.sqrt_nonneg 15]

lemma exp_two_ge : 7.38 ≤ Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith

lemma Cl2_small_lt : Cl2 0.15 < 1 / 2 := by
  have hp := Real.pi_gt_d2
  have h := Cl2_le_small (y := 0.15) (by norm_num) (by linarith)
  have hs := Real.sin_gt_sub_cube (x := 0.15 / 2) (by norm_num)
  have hlog : -2 ≤ Real.log (2 * Real.sin (0.15 / 2)) := by
    rw [Real.le_log_iff_exp_le (by norm_num at hs ⊢; linarith)]
    have he := exp_two_ge
    have h1 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have h0 := Real.exp_pos (-2)
    norm_num at hs ⊢; nlinarith
  linarith

lemma dist_bound {u : ℝ} (h : Cl2 (u + π / 2) < -(V210.Vcl / 2)) :
    π / 3 + 0.15 ≤ |u + π / 6| := by
  have hp := Real.pi_gt_d2
  have hV := V210.Vcl_ge
  set x := u + π / 2 with hxdef
  set z := toIcoMod Real.two_pi_pos (-π) x
  set k := toIcoDiv Real.two_pi_pos (-π) x
  have hz : z ∈ Ico (-π) (-π + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hxz : x = z + k * (2 * π) := by
    rw [← zsmul_eq_mul]; exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have hCl : Cl2 x = Cl2 z := by
    rw [show z = x - k • (2 * π) from rfl, Cl2_periodic.sub_zsmul_eq]
  rw [hCl] at h
  have hz0 : z < 0 := by
    by_contra hz0; push Not at hz0
    have := (Cl2_Icc hz0 (by linarith [hz.2])).1; linarith
  have hy : Cl2 (-z) > 1 / 2 := by rw [Cl2_neg]; linarith
  have hy1 : 0.15 < -z := by
    by_contra hy1; push Not at hy1
    have := Cl2_monotoneOn ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩ hy1
    linarith [Cl2_small_lt]
  have hu : u + π / 6 = z + k * (2 * π) - π / 3 := by rw [← hxz, hxdef]; ring
  rw [hu]
  rcases le_or_gt k 0 with hk | hk
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_neg (by nlinarith)]; nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by nlinarith [hz.1])]; nlinarith [hz.1]

/-- **Lemma P187 (b)** of v189.

[formalises: v189 Lemma P187 (b)]

Scope: for real `u` and `0 ≤ s ≤ λ = √15`, with `Φ_i` as in `lemmaP187_a` (`PhiI`, the series of
`Li₂`): `Re Φ_i(u) − s·Im Φ_i(u) ≤ (1 + s²)·V/8`, `V = Cl₂(π/3)` (`Vcl`). -/
theorem lemmaP187_b :
    ∀ u s : ℝ, 0 ≤ s → s ≤ √15 → (PhiI u).re - s * (PhiI u).im ≤ (1 + s ^ 2) * V210.Vcl / 8 := by
  intro u s hs0 _
  have hp := Real.pi_gt_d4
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hre := PhiI_re_le u
  rw [(PhiI_re_im u).2]
  have habs := abs_Cl2_le (u + π / 2)
  rw [← V210.Vcl_eq] at habs
  obtain ⟨hl, -⟩ := abs_le.1 habs
  by_cases hc : -(V210.Vcl / 2) ≤ Cl2 (u + π / 2)
  · have h1 := mul_le_mul_of_nonneg_left hc hs0
    have h2 : 0 ≤ V210.Vcl * (s - 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (u + π / 6)]
  · push Not at hc
    have hd := dist_bound hc
    have hsq : (π / 3 + 0.15) ^ 2 ≤ (u + π / 6) ^ 2 := by
      rw [← sq_abs (u + π / 6)]; exact pow_le_pow_left₀ (by positivity) hd 2
    have h1 := mul_le_mul_of_nonneg_left hl hs0
    have h2 : 0 ≤ V210.Vcl * (s - 2) ^ 2 := by positivity
    nlinarith

/-! ### Part (d) -/

lemma sin_ge_lin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 6) : 3 * x / π ≤ Real.sin x := by
  have hp := Real.pi_pos
  set t := x / (π / 6)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have := strictConcaveOn_sin_Icc.concaveOn.2 (x := 0) (y := π / 6) ⟨le_rfl, hp.le⟩
    ⟨by positivity, by linarith⟩ (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_six] at this
  have e : t * (π / 6) = x := by simp only [t]; field_simp
  have e2 : t * (1 / 2) = 3 * x / π := by simp only [t]; field_simp; ring
  rw [e] at this; linarith

lemma le_two_sin_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 3) :
    y ≤ π / 3 * (2 * Real.sin (y / 2)) := by
  have hp := Real.pi_pos
  have := sin_ge_lin (x := y / 2) (by linarith) (by linarith)
  rw [div_le_iff₀ hp] at this
  nlinarith

lemma mul_one_sub_log_le {a c : ℝ} (ha : 0 < a) :
    a * (1 - c - Real.log a) ≤ Real.exp (-c) := by
  have hb := Real.one_sub_inv_le_log_of_pos (mul_pos ha (Real.exp_pos c))
  rw [Real.log_mul ha.ne' (Real.exp_pos c).ne', Real.log_exp] at hb
  have : a * (1 - c - Real.log a) ≤ a * (a * Real.exp c)⁻¹ :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, ← Real.exp_neg] at this

lemma m_bound_small {s y : ℝ} (hs : 0 < s) (h0 : 0 < y) (h1 : y ≤ π / 3) :
    s / 2 * Cl2 y - π / 4 * y ≤ π / 6 * s * Real.exp (-(π / (2 * s))) := by
  have hp := Real.pi_pos
  set a := 2 * Real.sin (y / 2)
  have ha : 0 < a := two_sin_half_pos h0 (by linarith)
  have hya := le_two_sin_half h0.le h1
  have hcl := mul_le_mul_of_nonneg_left (Cl2_le_small h0 h1) (show 0 ≤ s / 2 by positivity)
  set c := π / (2 * s)
  have e : s / 2 * (y * (1 - Real.log a)) - π / 4 * y = s / 2 * y * (1 - c - Real.log a) := by
    simp only [c]; field_simp; ring
  have hE := mul_one_sub_log_le (c := c) ha
  have hR : 0 ≤ π / 6 * s * Real.exp (-c) := by positivity
  by_cases hneg : 1 - c - Real.log a ≤ 0
  · have : s / 2 * y * (1 - c - Real.log a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  · push Not at hneg
    have h2 : s / 2 * y * (1 - c - Real.log a) ≤ s / 2 * (π / 3 * a) * (1 - c - Real.log a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hya (by positivity)) hneg.le
    have h4 : s / 2 * (π / 3) * (a * (1 - c - Real.log a)) ≤ s / 2 * (π / 3) * Real.exp (-c) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have e3 : s / 2 * (π / 3 * a) * (1 - c - Real.log a) =
      s / 2 * (π / 3) * (a * (1 - c - Real.log a)) := by ring
    have e4 : s / 2 * (π / 3) * Real.exp (-c) = π / 6 * s * Real.exp (-c) := by ring
    linarith

lemma m_bound {s y : ℝ} (hs : 0 < s) (h0 : 0 < y) (h1 : y < π) :
    s / 2 * Cl2 y - π / 4 * y ≤ π / 6 * s * Real.exp (-(π / (2 * s))) := by
  have hp := Real.pi_pos
  rcases le_total y (π / 3) with h | h
  · exact m_bound_small hs h0 h
  · have := m_bound_small hs (y := π / 3) (by positivity) le_rfl
    have hm := Cl2_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, h1.le⟩ h
    have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ s / 2 by positivity)
    have h3 : π / 4 * (π / 3) ≤ π / 4 * y := by gcongr
    linarith

lemma numerics {s : ℝ} (h1 : 1 ≤ s) :
    π ^ 2 / 12 + π / 6 * s * Real.exp (-(π / (2 * s))) ≤ 0.483 * (1 + s ^ 2) := by
  have hp3 := Real.pi_gt_d4
  have hp4 := Real.pi_lt_d4
  have hs0 : 0 < s := by linarith
  set E := Real.exp (-(π / (2 * s)))
  have hE1 : E * Real.exp (π / (2 * s)) = 1 := by rw [← Real.exp_add]; simp
  have hE0 : 0 < E := Real.exp_pos _
  have hpi2 : π ^ 2 ≤ 9.8697 := by nlinarith
  rcases le_total s 1.2 with hs | hs
  · have hx : 1.3089 ≤ π / (2 * s) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hq := Real.quadratic_le_exp_of_nonneg (x := 0.3089) (by norm_num)
    have he := Real.exp_one_gt_d9
    have hexp : 3.6876 ≤ Real.exp (π / (2 * s)) := by
      have : Real.exp 1.3089 ≤ Real.exp (π / (2 * s)) := Real.exp_le_exp.2 hx
      rw [show (1.3089 : ℝ) = 1 + 0.3089 by norm_num, Real.exp_add] at this
      nlinarith [Real.exp_pos 1, Real.exp_pos 0.3089]
    have hE : E ≤ 0.2712 := by nlinarith
    have : π / 6 * s * E ≤ 3.1416 / 6 * s * 0.2712 := by gcongr
    nlinarith
  · rcases le_total s 2 with hs2 | hs2
    · have hx : 0.785 ≤ π / (2 * s) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      have hq := Real.quadratic_le_exp_of_nonneg (x := 0.785) (by norm_num)
      have hexp : 2 ≤ Real.exp (π / (2 * s)) := by
        have := Real.exp_le_exp.2 hx; norm_num at hq; linarith
      have hE : E ≤ 0.5 := by nlinarith
      have : π / 6 * s * E ≤ 3.1416 / 6 * s * 0.5 := by gcongr
      nlinarith
    · have hE : E ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ π / (2 * s) := by positivity
        linarith)
      have : π / 6 * s * E ≤ 3.1416 / 6 * s * 1 := by gcongr
      nlinarith

lemma d_core {u s : ℝ} (hs1 : 1 ≤ s) (hsl : s ≤ √15) :
    -u ^ 2 / 2 + Cc2 u / 2 - s * (Cl2 u / 2) ≤ 0.483 * (1 + s ^ 2) := by
  have hp3 := Real.pi_gt_d4
  have hV := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  have hsq := sqrt15_le
  have hs0 : 0 ≤ s := by linarith
  have habs := abs_Cl2_le u
  rw [← V210.Vcl_eq] at habs
  obtain ⟨hl, -⟩ := abs_le.1 habs
  have hCc := Cc2_le u
  have hSV : -s * Cl2 u ≤ 3.97 := by nlinarith [mul_le_mul_of_nonneg_left hl hs0]
  by_cases hu : π ≤ |u|
  · have : π ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (by linarith) hu 2
    nlinarith
  push Not at hu
  by_cases hc : 0 ≤ Cl2 u
  · have hpi := Real.pi_lt_d4
    have hpi2 : π ^ 2 ≤ 9.8697 := by nlinarith
    have : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_nonneg hs0 hc, sq_nonneg u]
  push Not at hc
  have hu0 : u < 0 := by
    by_contra h; push Not at h
    have := (Cl2_Icc h (by linarith [le_abs_self u])).1; linarith
  set y := -u with hy
  have hy0 : 0 < y := by linarith
  have hyπ : y < π := by linarith [(abs_lt.1 hu).1]
  have hu' : u = -y := by rw [hy]; ring
  have hc2 := Cc2_eq (x := y) hy0.le (by linarith)
  rw [hu', Cl2_neg, Cc2_neg, hc2]
  have hm := m_bound (s := s) (by linarith) hy0 hyπ
  have hn := numerics hs1
  nlinarith [sq_nonneg y]

/-- **Lemma P187 (d)** of v189.

[formalises: v189 Lemma P187 (d)]

Scope: `Φ₁(u) = −u²/2 + Li₂(e^{iu})/2` with the series of `Li₂` (`V210.Phi`) for real `u`:
`Re Φ₁(u) − s·Im Φ₁(u) ≤ 0.483·(1 + s²)` for `1 ≤ |s| ≤ λ = √15`, and `≤ −u²/4` for `|u| ≥ 2π`,
`|s| ≤ λ`. The constants are those of the text (`e^{1.3089}` and `e^{0.785}` from below by
`e > 2.7182818283` and `e^x ≥ 1 + x + x²/2`). -/
theorem lemmaP187_d :
    (∀ u s : ℝ, 1 ≤ |s| → |s| ≤ √15 →
      (V210.Phi u).re - s * (V210.Phi u).im ≤ 0.483 * (1 + s ^ 2)) ∧
    (∀ u s : ℝ, 2 * π ≤ |u| → |s| ≤ √15 → (V210.Phi u).re - s * (V210.Phi u).im ≤ -u ^ 2 / 4) := by
  refine ⟨fun u s h1 hl ↦ ?_, fun u s hu hl ↦ ?_⟩
  · rw [(Phi_re_im u).1, (Phi_re_im u).2]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs] at h1 hl
      exact d_core h1 hl
    · rw [abs_of_nonpos hs] at h1 hl
      have := d_core (u := -u) h1 hl
      rw [Cl2_neg, Cc2_neg] at this
      nlinarith
  · rw [(Phi_re_im u).1, (Phi_re_im u).2]
    have hp3 := Real.pi_gt_d4
    have hV := V210.Vcl_ge
    have hV2 := V210.Vcl_le
    have hsq := sqrt15_le
    have habs := abs_Cl2_le u
    rw [← V210.Vcl_eq] at habs
    have hCc := Cc2_le u
    have hm : |s * Cl2 u| ≤ √15 * V210.Vcl := by
      rw [abs_mul]; exact mul_le_mul hl habs (abs_nonneg _) (Real.sqrt_nonneg _)
    have h2 := neg_abs_le (s * Cl2 u)
    have : 4 * π ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; nlinarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg 15]

/-- **Lemma P187** of v189, whole.

[formalises: v189 Lemma P187]

Scope: the conjunction of `lemmaP187_a`, `lemmaP187_b`, `lemmaP187_c` (for all `|s| ≤ 1`) and
`lemmaP187_d`; see their scope lines. -/
theorem lemmaP187 :
    type_of% lemmaP187_a ∧ type_of% lemmaP187_b ∧
    (∀ (s : ℝ) (hs : |s| ≤ 1), type_of% (lemmaP187_c hs)) ∧ type_of% lemmaP187_d :=
  ⟨lemmaP187_a, lemmaP187_b, fun _ hs ↦ lemmaP187_c hs, lemmaP187_d⟩

end MockTheta.V189
