module

public import MockTheta.Clausen
public import MockTheta.Dilog
import Mathlib.Tactic

/-!
# v231: the potential `U(X) = −X²/2 + Li₂(−e^{−X}) + π²/12` at `α = 0`

The function `V₀ = U` of addendum v231 (§0, notation), with `Li₂` the dilogarithm on
`ℂ ∖ [1, ∞)` of `MockTheta/Clausen.lean`, so that `U` is holomorphic on the strip
`|Im X| < π/2`. Here: `U′ = −X + log(1 + e^{−X})`, `U″ = −1 − e^{−X}/(1 + e^{−X})`,
`|U″| ≤ 2` on `|Im X| ≤ 1`; the bound `Re U(a + iy) ≤ Re U(a) + 2y²` for real `a` (a weak
form of Lemma P302 (d) at `α = 0`); concavity on the real line,
`Re U(a) ≤ Re U(X*) − (a − X*)²/2` for `X* = log φ` (Lemma P302 (c), (e) at `α = 0`); and the
value `U(log φ) = π²/60` (Lemma P302 (b) at `α = 0`) from `Li₂(−1/φ) = −π²/15 + (log φ)²/2`,
which follows from Landen's identity, the duplication formula and `Li₂(1/φ) = π²/10 − log²φ`
(`MockTheta/Dilog.lean`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V189

/-- `U(X) = −X²/2 + Li₂(−e^{−X}) + π²/12`. -/
def z8_U (X : ℂ) : ℂ := -X ^ 2 / 2 + Li2c (-cexp (-X)) + (π : ℂ) ^ 2 / 12

/-- `U′(X) = −X + log(1 + e^{−X})`. -/
def z8_U1 (X : ℂ) : ℂ := -X + Complex.log (1 + cexp (-X))

/-- `U″(X) = −1 − e^{−X}/(1 + e^{−X})`. -/
def z8_U2 (X : ℂ) : ℂ := -1 - cexp (-X) / (1 + cexp (-X))

/-- The strip `|Im X| < π/2`. -/
def z8_St : Set ℂ := {X | |X.im| < π / 2}

lemma z8_isOpen_St : IsOpen z8_St :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma z8_one_lt_pi_div_two : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]

lemma z8_exp_re_pos {X : ℂ} (hX : X ∈ z8_St) : 0 < (cexp (-X)).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h := abs_lt.1 (show |X.im| < π / 2 from hX)
  simp only [neg_im]
  constructor <;> linarith [h.1, h.2]

lemma z8_slit {X : ℂ} (hX : X ∈ z8_St) : 1 + cexp (-X) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simp only [add_re, one_re]
  linarith [z8_exp_re_pos hX]

lemma z8_one_add_ne {X : ℂ} (hX : X ∈ z8_St) : 1 + cexp (-X) ≠ 0 :=
  slitPlane_ne_zero (z8_slit hX)

lemma z8_mem_Uslit {X : ℂ} (hX : X ∈ z8_St) : -cexp (-X) ∈ Uslit := by
  change 1 - -cexp (-X) ∈ slitPlane
  rw [sub_neg_eq_add]; exact z8_slit hX

theorem z8_hasDerivAt_U {X : ℂ} (hX : X ∈ z8_St) : HasDerivAt z8_U (z8_U1 X) X := by
  have h1 : HasDerivAt (fun X : ℂ ↦ -cexp (-X)) (cexp (-X)) X := by
    have := ((hasDerivAt_id X).fun_neg.cexp).fun_neg
    simpa using this
  have h2 := (hasDerivAt_Li2c (z8_mem_Uslit hX)).comp X h1
  have h3 : HasDerivAt (fun X : ℂ ↦ -X ^ 2 / 2) (-X) X := by
    have := ((hasDerivAt_pow 2 X).div_const 2).fun_neg
    convert this using 1
    · ext; ring
    · norm_num
  have h4 := (h3.add h2).add_const ((π : ℂ) ^ 2 / 12)
  refine h4.congr_deriv ?_
  have he : -cexp (-X) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [fL_eq he, z8_U1, sub_neg_eq_add]
  field_simp

theorem z8_hasDerivAt_U1 {X : ℂ} (hX : X ∈ z8_St) : HasDerivAt z8_U1 (z8_U2 X) X := by
  have h1 : HasDerivAt (fun X : ℂ ↦ 1 + cexp (-X)) (-cexp (-X)) X := by
    have := ((hasDerivAt_id X).fun_neg.cexp).const_add 1
    simpa using this
  have h2 := h1.clog (z8_slit hX)
  have h3 := (hasDerivAt_id X).neg.add h2
  refine h3.congr_deriv ?_
  rw [z8_U2]
  field_simp
  ring

lemma z8_norm_U2_le {X : ℂ} (hX : |X.im| ≤ 1) : ‖z8_U2 X‖ ≤ 2 := by
  have hS : X ∈ z8_St := lt_of_le_of_lt hX z8_one_lt_pi_div_two
  have hre := z8_exp_re_pos hS
  have hne := z8_one_add_ne hS
  set e := cexp (-X)
  have hle : ‖e‖ ≤ ‖1 + e‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith
  have hq : ‖e / (1 + e)‖ ≤ 1 := by
    rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _)
  calc ‖z8_U2 X‖ ≤ ‖(-1 : ℂ)‖ + ‖e / (1 + e)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by rw [norm_neg, norm_one]; gcongr
    _ = 2 := by norm_num

lemma z8_U1_ofReal (a : ℝ) : z8_U1 a = ((-a + Real.log (1 + Real.exp (-a)) : ℝ) : ℂ) := by
  rw [z8_U1]
  have : (1 : ℂ) + cexp (-(a : ℂ)) = ((1 + Real.exp (-a) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ← Complex.ofReal_log (by positivity)]
  push_cast; rfl

/-- `Re U(a + iy) ≤ Re U(a) + 2y²` for real `a`, `|y| ≤ 1`. -/
theorem z8_re_U_le (a y : ℝ) (hy : |y| ≤ 1) :
    (z8_U (a + y * I)).re ≤ (z8_U a).re + 2 * y ^ 2 := by
  set s : Set ℂ := {Z | |Z.im| ≤ 1} ∩ closedBall (a : ℂ) |y| with hs
  have hconv : Convex ℝ s := by
    refine Convex.inter ?_ (convex_closedBall _ _)
    have : {Z : ℂ | |Z.im| ≤ 1} = Complex.im ⁻¹' Icc (-1) 1 := by
      ext Z; simp [abs_le]
    rw [this]; exact (convex_Icc _ _).linear_preimage Complex.imLm
  have hSt : ∀ Z ∈ s, Z ∈ z8_St := fun Z hZ ↦ lt_of_le_of_lt hZ.1 z8_one_lt_pi_div_two
  have ha : (a : ℂ) ∈ s := ⟨by simp, mem_closedBall_self (abs_nonneg _)⟩
  have hb : (a : ℂ) + y * I ∈ s := by
    refine ⟨by simpa using hy, ?_⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  -- `|U′(Z) − U′(a)| ≤ 2|Z − a|`
  have h1 : ∀ Z ∈ s, ‖z8_U1 Z - z8_U1 a‖ ≤ 2 * |y| := by
    intro Z hZ
    have := hconv.norm_image_sub_le_of_norm_deriv_le
      (fun W hW ↦ (z8_hasDerivAt_U1 (hSt W hW)).differentiableAt)
      (fun W hW ↦ by rw [(z8_hasDerivAt_U1 (hSt W hW)).deriv]; exact z8_norm_U2_le hW.1)
      ha hZ
    refine this.trans ?_
    have := hZ.2; rw [mem_closedBall, dist_eq_norm] at this
    gcongr
  set g : ℂ → ℂ := fun Z ↦ z8_U Z - z8_U1 a * Z with hg
  have hgd : ∀ Z ∈ s, HasDerivAt g (z8_U1 Z - z8_U1 a) Z := fun Z hZ ↦ by
    have := (z8_hasDerivAt_U (hSt Z hZ)).fun_sub ((hasDerivAt_id Z).const_mul (z8_U1 a))
    simpa using this
  have h2 := hconv.norm_image_sub_le_of_norm_deriv_le (f := g)
    (fun Z hZ ↦ (hgd Z hZ).differentiableAt)
    (fun Z hZ ↦ by rw [(hgd Z hZ).deriv]; exact h1 Z hZ) ha hb
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at h2
  have h3 : z8_U (a + y * I) - z8_U a = (g (a + y * I) - g a) + z8_U1 a * (y * I) := by
    simp only [hg]; ring
  have h4 : (z8_U1 a * (y * I)).re = 0 := by
    rw [z8_U1_ofReal]; simp
  have h5 : (z8_U (a + y * I)).re - (z8_U a).re ≤ ‖g (a + y * I) - g a‖ := by
    rw [← Complex.sub_re, h3, Complex.add_re, h4, add_zero]
    exact Complex.re_le_norm _
  nlinarith [sq_abs y]

lemma z8_St_ofReal (a : ℝ) : (a : ℂ) ∈ z8_St := by
  change |(a : ℂ).im| < π / 2
  simp only [ofReal_im, abs_zero]; positivity

/-- `h(a) = Re U(a) + a²/2` has derivative `log(1 + e^{−a})`. -/
lemma z8_hasDerivAt_h (a : ℝ) :
    HasDerivAt (fun a : ℝ ↦ (z8_U a).re + a ^ 2 / 2) (Real.log (1 + Real.exp (-a))) a := by
  have h1 := (z8_hasDerivAt_U (z8_St_ofReal a)).real_of_complex
  have h2 := h1.add ((hasDerivAt_pow 2 a).div_const 2)
  refine h2.congr_deriv ?_
  rw [z8_U1_ofReal, Complex.ofReal_re]
  push_cast; ring

/-- Concavity on the real line: `Re U(a) ≤ Re U(X₀) − (a − X₀)²/2` when `U′(X₀) = 0`. -/
theorem z8_concave {X0 : ℝ} (h0 : Real.log (1 + Real.exp (-X0)) = X0) (a : ℝ) :
    (z8_U a).re ≤ (z8_U X0).re - (a - X0) ^ 2 / 2 := by
  set h : ℝ → ℝ := fun a ↦ (z8_U a).re + a ^ 2 / 2 with hh
  set h' : ℝ → ℝ := fun a ↦ Real.log (1 + Real.exp (-a))
  have hd : ∀ x, HasDerivAt h (h' x) x := z8_hasDerivAt_h
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hanti : ∀ x y, x ≤ y → h' y ≤ h' x := fun x y hxy ↦
    Real.log_le_log (by positivity) (by gcongr)
  have key : h a ≤ h X0 + X0 * (a - X0) := by
    rcases lt_trichotomy a X0 with hlt | heq | hgt
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope h h' hlt hc.continuousOn
        (fun x _ ↦ hd x)
      have hle : h' X0 ≤ h' c := hanti c X0 hc1.2.le
      rw [show h' X0 = X0 from h0] at hle
      rw [eq_div_iff (by linarith)] at hc2
      nlinarith
    · subst heq; simp
    · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope h h' hgt hc.continuousOn
        (fun x _ ↦ hd x)
      have hle : h' c ≤ h' X0 := hanti X0 c hc1.1.le
      rw [show h' X0 = X0 from h0] at hle
      rw [eq_div_iff (by linarith)] at hc2
      nlinarith
  simp only [hh] at key
  nlinarith

/-! ### The saddle `X* = log φ` -/

/-- `X* = log φ`. -/
def z8_Xs : ℝ := Real.log Real.goldenRatio

lemma z8_exp_neg_Xs : Real.exp (-z8_Xs) = Real.goldenRatio⁻¹ := by
  rw [z8_Xs, Real.exp_neg, Real.exp_log Real.goldenRatio_pos]

lemma z8_one_add_inv_gold : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_ne_zero
  set φ := Real.goldenRatio
  clear_value φ
  field_simp
  linarith

lemma z8_Xs_crit : Real.log (1 + Real.exp (-z8_Xs)) = z8_Xs := by
  rw [z8_exp_neg_Xs, z8_one_add_inv_gold, z8_Xs]

lemma z8_Xs_bounds : 2 / 5 < z8_Xs ∧ z8_Xs < 1 / 2 := by
  rw [z8_Xs]
  constructor
  · rw [Real.lt_log_iff_exp_lt Real.goldenRatio_pos]
    have h1 : Real.exp (2 / 5) < 3 / 2 := by
      have := Real.exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h2 : (3 : ℝ) / 2 < Real.goldenRatio := by
      rw [Real.goldenRatio]
      have : (2 : ℝ) < √5 := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    linarith
  · rw [Real.log_lt_iff_lt_exp Real.goldenRatio_pos]
    have h1 : 1 + 1 / 2 + (1 / 2) ^ 2 / 2 ≤ Real.exp (1 / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
      linarith
    have h2 : Real.goldenRatio < 13 / 8 := by
      rw [Real.goldenRatio]
      have : √5 < 9 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith

/-- `Li₂(−1/φ) = (log φ)²/2 − π²/15` (classical; from Landen, duplication, `Li₂(1/φ)`). -/
theorem z8_Li2R_neg_inv_gold :
    Li2R (-Real.goldenRatio⁻¹) = (Real.log Real.goldenRatio) ^ 2 / 2 - π ^ 2 / 15 := by
  have hg := Li2R_inv_gold
  have h1 := z8_one_add_inv_gold
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  set φ := Real.goldenRatio
  clear_value φ
  have hi0 : 0 < φ⁻¹ := inv_pos.2 hφ0
  have hi1 : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have hdup := Li2R_dup (x := φ⁻¹) (by rw [abs_of_pos hi0]; exact hi1.le)
  have hlan := Li2R_landen (y := -φ⁻¹) (by linarith) (by linarith)
  have e1 : -φ⁻¹ / (-φ⁻¹ - 1) = φ⁻¹ ^ 2 := by
    rw [show -φ⁻¹ - 1 = -(1 + φ⁻¹) by ring, h1]
    field_simp
  have e2 : 1 - -φ⁻¹ = φ := by rw [sub_neg_eq_add, h1]
  rw [e1, e2] at hlan
  linarith

lemma z8_Li2_ofReal (x : ℝ) : V210.Li2 (x : ℂ) = ((Li2R x : ℝ) : ℂ) := by
  rw [V210.Li2, Li2R, Complex.ofReal_tsum]
  push_cast; rfl

/-- `U(log φ) = π²/60`. -/
theorem z8_U_Xs : z8_U z8_Xs = ((π ^ 2 / 60 : ℝ) : ℂ) := by
  have he : cexp (-(z8_Xs : ℂ)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [← z8_exp_neg_Xs]; push_cast; rfl
  have hn : ‖-cexp (-(z8_Xs : ℂ))‖ ≤ 1 := by
    rw [norm_neg, he, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 Real.goldenRatio_pos).le]
    exact (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  have h1 : -cexp (-(z8_Xs : ℂ)) ≠ 1 := by
    rw [he]; intro h
    have := congrArg Complex.re h
    simp only [neg_re, ofReal_re, one_re] at this
    linarith [inv_pos.2 Real.goldenRatio_pos]
  rw [z8_U, Li2c_eq_Li2 hn h1, he,
    show -((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((-Real.goldenRatio⁻¹ : ℝ) : ℂ)
    by push_cast; rfl, z8_Li2_ofReal, z8_Li2R_neg_inv_gold]
  rw [z8_Xs]
  push_cast; ring

/-- `Re U(a) ≤ π²/60 − (a − log φ)²/2` for real `a`. -/
theorem z8_re_U_real_le (a : ℝ) : (z8_U a).re ≤ π ^ 2 / 60 - (a - z8_Xs) ^ 2 / 2 := by
  have := z8_concave z8_Xs_crit a
  rwa [z8_U_Xs, Complex.ofReal_re] at this

end MockTheta.Z8
