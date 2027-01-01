module

public import MockTheta.Clausen
public import MockTheta.Z8U
import Mathlib.Tactic

/-!
# v214 Lemma P255: the saddles of the potentials on all sheets of the dilogarithm

With `w = c·e^{iu}` (`c = 1`, `γ = 0` at `q = 1`; `c = i`, `γ = π/2` at `q = −1`) the branches of
the potential are `Φ^{(a,b)}(u) = −u²/2 + Li₂(w)/2 − πa(u + γ) + 2π²b` (`n75_c1_Phi`, principal
`Li₂` = `V189.Li2c` on `ℂ ∖ [1, ∞)`), with derivative `−u − (i/2)Log(1 − w) − πa`. A saddle with
`w ∉ [1, ∞)` satisfies `w = c(−1)^a(1 − w)^{1/2}` (principal root, real part `> 0`), so
`w² = 1 − w` (`w ∈ {1/φ, −φ}`) at `q = 1` and `w² = w − 1` (`w = e^{±iπ/3}`) at `q = −1`; the sign
of the root picks one of the two for each `a`. The values need `Li₂(1/φ) = π²/10 − log²φ`
(`V189.Li2R_inv_gold`), `Li₂(−φ) = −π²/10 − log²φ` (from the inversion formula
`Li₂(−x) + Li₂(−1/x) = −π²/6 − ½log²x`, proved here for `x ≥ 1`, and `Z8.z8_Li2R_neg_inv_gold`)
and `Li₂(e^{±iπ/3}) = π²/36 ± iV` (Clausen).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189

/-! ### Values of the dilogarithm -/

lemma n75_c1_Li2c_ofReal {x : ℝ} (h0 : |x| ≤ 1) (h1 : x ≠ 1) : Li2c x = (Li2R x : ℂ) := by
  rw [Li2c_eq_Li2 (by rwa [Complex.norm_real, Real.norm_eq_abs]) (by exact_mod_cast h1)]
  simp only [V210.Li2, Li2R, Complex.ofReal_tsum]
  push_cast; rfl

lemma n75_c1_exp_ne_one {x : ℝ} (h0 : 0 < |x|) (h2 : |x| < 2 * π) : cexp (x * I) ≠ 1 := by
  rcases lt_or_gt_of_ne (abs_pos.1 h0) with h | h
  · intro he
    have := exp_ne_one (x := -x) (by linarith) (by rw [abs_of_neg h] at h2; linarith)
    apply this
    rw [show ((-x : ℝ) : ℂ) * I = -((x : ℂ) * I) by push_cast; ring, Complex.exp_neg, he, inv_one]
  · exact exp_ne_one h (by rwa [abs_of_pos h] at h2)

lemma n75_c1_Li2c_circle {x : ℝ} (h0 : 0 < |x|) (h2 : |x| < 2 * π) :
    Li2c (cexp (x * I)) = Cc2 x + Cl2 x * I := by
  rw [Li2c_eq_Li2 (by rw [Complex.norm_exp_ofReal_mul_I]) (n75_c1_exp_ne_one h0 h2), Li2_exp]

lemma n75_c1_Li2c_neg_one : Li2c (-1) = -(π ^ 2 / 12) := by
  have h := n75_c1_Li2c_circle (x := π) (by rw [abs_of_pos Real.pi_pos]; exact Real.pi_pos)
    (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])
  rw [Complex.exp_pi_mul_I, Cc2_eq Real.pi_pos.le (by linarith [Real.pi_pos]), Cl2_pi] at h
  rw [h]; push_cast; ring

/-- `ρ = e^{iπ/3} = 1/2 + (√3/2)i`. -/
lemma n75_c1_rho_eq : cexp ((π / 3 : ℝ) * I) = 1 / 2 + (√3 / 2 : ℝ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

lemma n75_c1_rhob_eq : cexp ((-(π / 3) : ℝ) * I) = 1 / 2 - (√3 / 2 : ℝ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- `Li₂(e^{±iπ/3}) = π²/36 ± iV`, `V = Cl₂(π/3)`. -/
lemma n75_c1_Li2c_rho :
    Li2c (cexp ((π / 3 : ℝ) * I)) = π ^ 2 / 36 + V210.Vcl * I ∧
      Li2c (cexp ((-(π / 3) : ℝ) * I)) = π ^ 2 / 36 - V210.Vcl * I := by
  have hp := Real.pi_pos
  have a1 : |(π / 3 : ℝ)| = π / 3 := abs_of_pos (by positivity)
  have a2 : |(-(π / 3) : ℝ)| = π / 3 := by rw [abs_neg, a1]
  have hc : Cc2 (π / 3) = π ^ 2 / 36 := by
    rw [Cc2_eq (by positivity) (by linarith)]; ring
  refine ⟨?_, ?_⟩
  · rw [n75_c1_Li2c_circle (by rw [a1]; positivity) (by rw [a1]; linarith), hc, V210.Vcl_eq]
    push_cast; ring
  · rw [n75_c1_Li2c_circle (by rw [a2]; positivity) (by rw [a2]; linarith), Cc2_neg, Cl2_neg, hc,
      V210.Vcl_eq]
    push_cast; ring

/-! ### The inversion formula on the negative axis -/

lemma n75_c1_neg_mem {x : ℝ} (hx : 0 ≤ x) : (-(x : ℂ)) ∈ Uslit := by
  rw [mem_Ud]; left; simp only [neg_re, ofReal_re]; linarith

lemma n75_c1_hasDerivAt_inv_term {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ Li2c (-((y : ℂ))⁻¹))
      (fL (-((x : ℂ))⁻¹) * ((x : ℂ) ^ 2)⁻¹) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hm : -((x : ℂ))⁻¹ ∈ Uslit := by
    rw [show -((x : ℂ))⁻¹ = -((x⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact n75_c1_neg_mem (inv_nonneg.2 hx.le)
  have h1 : HasDerivAt (fun z : ℂ ↦ -z⁻¹) (((x : ℂ) ^ 2)⁻¹) (x : ℂ) := by
    have := (hasDerivAt_inv hx0).neg
    simp only [neg_neg] at this
    exact this
  exact ((hasDerivAt_Li2c hm).comp (x : ℂ) h1).comp_ofReal

lemma n75_c1_hasDerivAt_neg_term {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Li2c (-(y : ℂ))) (fL (-(x : ℂ)) * (-1)) x :=
  ((hasDerivAt_Li2c (n75_c1_neg_mem hx)).comp (x : ℂ) (hasDerivAt_neg (x : ℂ))).comp_ofReal

/-- `F(x) = Li₂(−x) + Li₂(−1/x) + ½log²x`. -/
def n75_c1_Finv (x : ℝ) : ℂ := Li2c (-(x : ℂ)) + Li2c (-((x : ℂ))⁻¹) + ((Real.log x) ^ 2 / 2 : ℝ)

lemma n75_c1_hasDerivAt_Finv {x : ℝ} (hx : 0 < x) : HasDerivAt n75_c1_Finv 0 x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hl : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 2 / 2) (Real.log x * x⁻¹) x := by
    have := ((Real.hasDerivAt_log hx.ne').pow 2).div_const 2
    convert this using 1; push_cast; ring
  have h := ((n75_c1_hasDerivAt_neg_term hx.le).add (n75_c1_hasDerivAt_inv_term hx)).add
    hl.ofReal_comp
  refine HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ ↦ Li2c (-(y : ℂ)) +
    Li2c (-((y : ℂ))⁻¹) + ((Real.log y ^ 2 / 2 : ℝ) : ℂ)) ?_ (Eventually.of_forall fun _ ↦ rfl)
  convert h using 1
  rw [fL_eq (neg_ne_zero.2 hx0), fL_eq (neg_ne_zero.2 (inv_ne_zero hx0)), sub_neg_eq_add,
    sub_neg_eq_add]
  have e1 : Complex.log (1 + (x : ℂ)) = (Real.log (1 + x) : ℂ) := by
    rw [Complex.ofReal_log (by linarith)]; push_cast; rfl
  have e2 : Complex.log (1 + ((x : ℂ))⁻¹) = (Real.log (1 + x) : ℂ) - (Real.log x : ℂ) := by
    rw [show 1 + ((x : ℂ))⁻¹ = (((1 + x) / x : ℝ) : ℂ) by push_cast; field_simp; ring,
      ← Complex.ofReal_log (by positivity), Real.log_div (by linarith) hx.ne']
    push_cast; ring
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- `Li₂(−x) + Li₂(−1/x) = −π²/6 − ½log²x` for `x ≥ 1`. -/
lemma n75_c1_Li2c_inversion {x : ℝ} (hx : 1 ≤ x) :
    Li2c (-(x : ℂ)) + Li2c (-((x : ℂ))⁻¹) = -(π ^ 2 / 6) - ((Real.log x) ^ 2 / 2 : ℝ) := by
  have hc : ContinuousOn n75_c1_Finv (Icc 1 x) := fun y hy ↦
    (n75_c1_hasDerivAt_Finv (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hd : ∀ y ∈ Ico 1 x, HasDerivWithinAt n75_c1_Finv 0 (Ici y) y := fun y hy ↦
    (n75_c1_hasDerivAt_Finv (by linarith [hy.1])).hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero hc hd x ⟨hx, le_rfl⟩
  have h1 : n75_c1_Finv 1 = -(π ^ 2 / 6) := by
    simp only [n75_c1_Finv, ofReal_one, inv_one, Real.log_one]
    rw [n75_c1_Li2c_neg_one]; push_cast; ring
  rw [h1, n75_c1_Finv] at h
  linear_combination h

/-- `Li₂(1/φ) = π²/10 − log²φ`. -/
lemma n75_c1_Li2c_inv_gold :
    Li2c ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = π ^ 2 / 10 - (Real.log Real.goldenRatio : ℂ) ^ 2 := by
  have h1 := Real.one_lt_goldenRatio
  have h0 := Real.goldenRatio_pos
  have hz := Li2R_inv_gold
  set g := Real.goldenRatio with hg
  clear_value g
  rw [n75_c1_Li2c_ofReal (by rw [abs_of_pos (inv_pos.2 h0)]; exact inv_le_one_of_one_le₀ h1.le)
    (by intro h; rw [inv_eq_one] at h; linarith), hz]
  push_cast; ring

/-- `Li₂(−φ) = −π²/10 − log²φ`. -/
lemma n75_c1_Li2c_neg_gold :
    Li2c (-(Real.goldenRatio : ℂ)) = -(π ^ 2 / 10) - (Real.log Real.goldenRatio : ℂ) ^ 2 := by
  have h1 := Real.one_lt_goldenRatio
  have h0 := Real.goldenRatio_pos
  have hinv := n75_c1_Li2c_inversion h1.le
  have hz := Z8.z8_Li2R_neg_inv_gold
  set g := Real.goldenRatio with hg
  clear_value g
  have e : -((g : ℂ))⁻¹ = ((-g⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hab : |(-g⁻¹ : ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (inv_pos.2 h0)]; exact inv_le_one_of_one_le₀ h1.le
  have hne : (-g⁻¹ : ℝ) ≠ 1 := by intro h; have := inv_pos.2 h0; linarith
  rw [e, n75_c1_Li2c_ofReal hab hne, hz] at hinv
  push_cast at hinv
  linear_combination hinv

/-! ### The branches of the potential and their critical points -/

/-- `Φ^{(a,b)}(u) = −u²/2 + Li₂(c·e^{iu})/2 − πa(u + γ) + 2π²b`. -/
def n75_c1_Phi (c γ : ℂ) (a b : ℤ) (u : ℂ) : ℂ :=
  -u ^ 2 / 2 + Li2c (c * cexp (I * u)) / 2 - π * a * (u + γ) + 2 * π ^ 2 * b

/-- The derivative `−u − (i/2)·Log(1 − w) − πa`, `w = c·e^{iu}`. -/
def n75_c1_dPhi (c : ℂ) (a : ℤ) (u : ℂ) : ℂ :=
  -u - I / 2 * Complex.log (1 - c * cexp (I * u)) - π * a

/-- The saddles with `w ∉ [1, ∞)`: the critical points of `Φ^{(a,b)}` with `w ∈ ℂ ∖ [1, ∞)`. -/
def n75_c1_saddles (c γ : ℂ) (a b : ℤ) : Set ℂ :=
  {u | c * cexp (I * u) ∈ Uslit ∧ HasDerivAt (n75_c1_Phi c γ a b) 0 u}

lemma n75_c1_hasDerivAt_Phi {c : ℂ} (hc : c ≠ 0) (γ : ℂ) (a b : ℤ) {u : ℂ}
    (hu : c * cexp (I * u) ∈ Uslit) : HasDerivAt (n75_c1_Phi c γ a b) (n75_c1_dPhi c a u) u := by
  have hw : HasDerivAt (fun u ↦ c * cexp (I * u)) (c * cexp (I * u) * I) u := by
    have h1 : HasDerivAt (fun y : ℂ ↦ I * y) I u := by
      simpa using (hasDerivAt_id' u).const_mul I
    have := h1.cexp.const_mul c
    convert this using 1; ring
  have hL := (hasDerivAt_Li2c hu).comp u hw
  have h := ((((hasDerivAt_pow 2 u).neg.div_const 2).add (hL.div_const 2)).sub
    (((hasDerivAt_id u).add_const γ).const_mul ((π : ℂ) * a))).add_const (2 * (π : ℂ) ^ 2 * b)
  have hw0 : c * cexp (I * u) ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)).congr_deriv ?_
  · simp only [n75_c1_Phi, Function.comp, id_eq, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  · rw [n75_c1_dPhi, fL_eq hw0]
    field_simp
    push_cast
    ring

lemma n75_c1_mem_saddles {c : ℂ} (hc : c ≠ 0) (γ : ℂ) (a b : ℤ) (u : ℂ) :
    u ∈ n75_c1_saddles c γ a b ↔ c * cexp (I * u) ∈ Uslit ∧ n75_c1_dPhi c a u = 0 := by
  constructor
  · rintro ⟨hu, hd⟩
    exact ⟨hu, (n75_c1_hasDerivAt_Phi hc γ a b hu).unique hd⟩
  · rintro ⟨hu, hd⟩
    exact ⟨hu, hd ▸ n75_c1_hasDerivAt_Phi hc γ a b hu⟩

/-- The principal root `s = e^{Log z/2}` of `z ∈ ℂ ∖ (−∞, 0]`: `s² = z` and `Re s > 0`. -/
lemma n75_c1_sqrt_slit {z : ℂ} (hz : z ∈ slitPlane) :
    cexp (Complex.log z / 2) ^ 2 = z ∧ 0 < (cexp (Complex.log z / 2)).re := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  refine ⟨by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz0], ?_⟩
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg z
    have e : (Complex.log z / 2).im = z.arg / 2 := by
      rw [show Complex.log z / 2 = Complex.log z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [e]; linarith
  · have h1 : z.arg ≠ π := (mem_slitPlane_iff_arg.1 hz).1
    have h2 : z.arg < π := lt_of_le_of_ne (arg_le_pi z) h1
    have e : (Complex.log z / 2).im = z.arg / 2 := by
      rw [show Complex.log z / 2 = Complex.log z * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [e]; linarith

lemma n75_c1_exp_shift (a : ℤ) (y : ℂ) : cexp (I * (-(π * a) + y)) = (-1) ^ a * cexp (I * y) := by
  rw [show I * (-(π * a) + y) = (a : ℂ) * (-(π * I)) + I * y by ring, Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma n75_c1_neg_one_zpow_even {a : ℤ} (ha : Even a) : ((-1 : ℂ)) ^ a = 1 := ha.neg_one_zpow

lemma n75_c1_neg_one_zpow_odd {a : ℤ} (ha : Odd a) : ((-1 : ℂ)) ^ a = -1 := ha.neg_one_zpow

/-- At a saddle, `w = c·(−1)^a·s` with `s = (1 − w)^{1/2}` the principal root. -/
lemma n75_c1_saddle_w {c : ℂ} (a : ℤ) {u : ℂ} (hd : n75_c1_dPhi c a u = 0) :
    c * cexp (I * u) = c * (-1) ^ a * cexp (Complex.log (1 - c * cexp (I * u)) / 2) := by
  have hu' : u = -(π * a) + I * (Complex.log (1 - c * cexp (I * u)) * (-1 / 2)) := by
    rw [n75_c1_dPhi] at hd
    linear_combination -hd
  generalize hW : Complex.log (1 - c * cexp (I * u)) = W at hu' ⊢
  conv_lhs => rw [hu', n75_c1_exp_shift]
  rw [show I * (I * (W * (-1 / 2))) = W / 2 by linear_combination (W * (-1 / 2)) * Complex.I_sq]
  ring

/-! ### `q = 1` -/

/-- `L = log φ`. -/
def n75_c1_L : ℝ := Real.log Real.goldenRatio

lemma n75_c1_gold_facts :
    ((Real.goldenRatio : ℂ) + Real.goldenConj = 1) ∧ ((Real.goldenRatio : ℂ) * Real.goldenConj = -1)
      ∧ ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = -(Real.goldenConj : ℂ) := by
  refine ⟨by exact_mod_cast Real.goldenRatio_add_goldenConj,
    by exact_mod_cast Real.goldenRatio_mul_goldenConj, by rw [Real.inv_goldenRatio]; push_cast; rfl⟩

lemma n75_c1_log_one_sub_inv_gold :
    Complex.log (1 - ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) = -2 * (n75_c1_L : ℂ) := by
  have h0 := Real.goldenRatio_pos
  have e : 1 - Real.goldenRatio⁻¹ = (Real.goldenRatio⁻¹) ^ 2 := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]; ring
  rw [show (1 : ℂ) - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((1 - Real.goldenRatio⁻¹ : ℝ) : ℂ) by
    push_cast; ring, e, ← Complex.ofReal_log (by positivity), Real.log_pow, Real.log_inv, n75_c1_L]
  push_cast; ring

lemma n75_c1_log_one_add_gold :
    Complex.log (1 - -(Real.goldenRatio : ℂ)) = 2 * (n75_c1_L : ℂ) := by
  have h0 := Real.goldenRatio_pos
  have e : 1 + Real.goldenRatio = Real.goldenRatio ^ 2 := by rw [Real.goldenRatio_sq]; ring
  rw [show (1 : ℂ) - -(Real.goldenRatio : ℂ) = ((1 + Real.goldenRatio : ℝ) : ℂ) by
    push_cast; ring, e, ← Complex.ofReal_log (by positivity), Real.log_pow, n75_c1_L]
  push_cast; ring

/-- At `q = 1` a saddle has `w² = 1 − w`, so `w = 1/φ` or `w = −φ`. -/
lemma n75_c1_q1_roots {w : ℂ} (h : w ^ 2 = 1 - w) :
    w = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∨ w = -(Real.goldenRatio : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := n75_c1_gold_facts
  have : (w + Real.goldenConj) * (w + Real.goldenRatio) = 0 := by
    linear_combination h + w * h1 + h2
  rcases mul_eq_zero.1 this with h | h
  · left; rw [h3]; linear_combination h
  · right; linear_combination h

/-- **Lemma P255 (a)** of v214, even `a`. -/
theorem n75_c1_P255_a_even (a b : ℤ) (ha : Even a) :
    n75_c1_saddles 1 0 a b = {-(π * a) + I * n75_c1_L} ∧
      cexp (I * (-(π * a) + I * n75_c1_L)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∧
      n75_c1_Phi 1 0 a b (-(π * a) + I * n75_c1_L) =
        π ^ 2 / 20 + π ^ 2 * a ^ 2 / 2 + 2 * π ^ 2 * b := by
  have h0 := Real.goldenRatio_pos
  have h1 := Real.one_lt_goldenRatio
  have hw : cexp (I * (-(π * a) + I * n75_c1_L)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [n75_c1_exp_shift, n75_c1_neg_one_zpow_even ha, one_mul,
      show I * (I * (n75_c1_L : ℂ)) = ((-n75_c1_L : ℝ) : ℂ) by
        push_cast; linear_combination (n75_c1_L : ℂ) * Complex.I_sq,
      ← Complex.ofReal_exp, Real.exp_neg, n75_c1_L, Real.exp_log h0]
  have hmem : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∈ Uslit := by
    rw [mem_Ud]; left; rw [ofReal_re]; exact inv_lt_one_of_one_lt₀ h1
  refine ⟨?_, hw, ?_⟩
  · ext u
    rw [n75_c1_mem_saddles one_ne_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hd⟩
      have hw' := n75_c1_saddle_w a hd
      rw [n75_c1_neg_one_zpow_even ha] at hw'
      simp only [one_mul] at hw' hu
      obtain ⟨hs2, hsre⟩ := n75_c1_sqrt_slit hu
      rw [← hw'] at hs2 hsre
      rcases n75_c1_q1_roots hs2 with h | h
      · rw [n75_c1_dPhi, one_mul, h, n75_c1_log_one_sub_inv_gold] at hd
        linear_combination -hd
      · rw [h] at hsre; simp only [neg_re, ofReal_re] at hsre; linarith
    · rintro rfl
      refine ⟨by rw [one_mul, hw]; exact hmem, ?_⟩
      rw [n75_c1_dPhi, one_mul, hw, n75_c1_log_one_sub_inv_gold]
      ring
  · rw [n75_c1_Phi, one_mul, hw, n75_c1_Li2c_inv_gold,
      show Real.log Real.goldenRatio = n75_c1_L from rfl]
    linear_combination (-(n75_c1_L : ℂ) ^ 2 / 2 + 0 * (π : ℂ)) * Complex.I_sq

/-- **Lemma P255 (a)** of v214, odd `a`. -/
theorem n75_c1_P255_a_odd (a b : ℤ) (ha : Odd a) :
    n75_c1_saddles 1 0 a b = {-(π * a) - I * n75_c1_L} ∧
      cexp (I * (-(π * a) - I * n75_c1_L)) = -(Real.goldenRatio : ℂ) ∧
      n75_c1_Phi 1 0 a b (-(π * a) - I * n75_c1_L) =
        -(π ^ 2 / 20) + π ^ 2 * a ^ 2 / 2 + 2 * π ^ 2 * b := by
  have h0 := Real.goldenRatio_pos
  have e0 : -(π * (a : ℂ)) - I * n75_c1_L = -(π * a) + I * (-n75_c1_L : ℝ) := by push_cast; ring
  have hw : cexp (I * (-(π * a) - I * n75_c1_L)) = -(Real.goldenRatio : ℂ) := by
    rw [e0, n75_c1_exp_shift, n75_c1_neg_one_zpow_odd ha,
      show I * (I * ((-n75_c1_L : ℝ) : ℂ)) = ((n75_c1_L : ℝ) : ℂ) by
        push_cast; linear_combination (-(n75_c1_L : ℂ)) * Complex.I_sq,
      ← Complex.ofReal_exp, n75_c1_L, Real.exp_log h0]
    ring
  have hmem : -(Real.goldenRatio : ℂ) ∈ Uslit := by
    rw [mem_Ud]; left; simp only [neg_re, ofReal_re]; linarith
  refine ⟨?_, hw, ?_⟩
  · ext u
    rw [n75_c1_mem_saddles one_ne_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hd⟩
      have hw' := n75_c1_saddle_w a hd
      rw [n75_c1_neg_one_zpow_odd ha] at hw'
      simp only [one_mul] at hw' hu
      obtain ⟨hs2, hsre⟩ := n75_c1_sqrt_slit hu
      have hw2 : cexp (I * u) ^ 2 = 1 - cexp (I * u) := by
        calc cexp (I * u) ^ 2 = (cexp (Complex.log (1 - cexp (I * u)) / 2)) ^ 2 := by
              conv_lhs => rw [hw']
              ring
          _ = _ := hs2
      have hwre : (cexp (I * u)).re < 0 := by
        rw [hw', neg_one_mul, neg_re]; linarith
      rcases n75_c1_q1_roots hw2 with h | h
      · rw [h, ofReal_re] at hwre; have := inv_pos.2 h0; linarith
      · rw [n75_c1_dPhi, one_mul, h, n75_c1_log_one_add_gold] at hd
        linear_combination -hd
    · rintro rfl
      refine ⟨by rw [one_mul, hw]; exact hmem, ?_⟩
      rw [n75_c1_dPhi, one_mul, hw, n75_c1_log_one_add_gold]
      ring
  · rw [n75_c1_Phi, one_mul, hw, n75_c1_Li2c_neg_gold,
      show Real.log Real.goldenRatio = n75_c1_L from rfl]
    linear_combination (-(n75_c1_L : ℂ) ^ 2 / 2) * Complex.I_sq

/-! ### `q = −1` -/

/-- `ρ = e^{iπ/3}` in coordinates. -/
def n75_c1_rho : ℂ := 1 / 2 + (√3 / 2 : ℝ) * I

/-- `ρ̄ = e^{−iπ/3}` in coordinates. -/
def n75_c1_rhob : ℂ := 1 / 2 - (√3 / 2 : ℝ) * I

lemma n75_c1_sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl

/-- At `q = −1` a saddle has `w² = w − 1`, so `w = ρ` or `w = ρ̄`. -/
lemma n75_c1_qm1_roots {w : ℂ} (h : w ^ 2 = w - 1) : w = n75_c1_rho ∨ w = n75_c1_rhob := by
  have hs3 := n75_c1_sqrt3_sq
  have : (w - n75_c1_rho) * (w - n75_c1_rhob) = 0 := by
    simp only [n75_c1_rho, n75_c1_rhob]; push_cast
    linear_combination h - (I ^ 2 / 4) * hs3 - (3 / 4) * Complex.I_sq
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma n75_c1_im_rho : n75_c1_rho.im = √3 / 2 := by simp [n75_c1_rho]

lemma n75_c1_im_rhob : n75_c1_rhob.im = -(√3 / 2) := by simp [n75_c1_rhob]

lemma n75_c1_log_rhob : Complex.log n75_c1_rhob = -((π / 3 : ℝ) : ℂ) * I := by
  have hp := Real.pi_pos
  rw [n75_c1_rhob, ← n75_c1_rhob_eq, Complex.log_exp] <;> simp <;> linarith

lemma n75_c1_log_rho : Complex.log n75_c1_rho = ((π / 3 : ℝ) : ℂ) * I := by
  have hp := Real.pi_pos
  rw [n75_c1_rho, ← n75_c1_rho_eq, Complex.log_exp] <;> simp <;> linarith

lemma n75_c1_one_sub_rho : 1 - n75_c1_rho = n75_c1_rhob := by
  simp only [n75_c1_rho, n75_c1_rhob]; ring

lemma n75_c1_one_sub_rhob : 1 - n75_c1_rhob = n75_c1_rho := by
  simp only [n75_c1_rho, n75_c1_rhob]; ring

lemma n75_c1_mem_rho : n75_c1_rho ∈ Uslit := by
  rw [mem_Ud]; left; simp [n75_c1_rho]; norm_num

lemma n75_c1_mem_rhob : n75_c1_rhob ∈ Uslit := by
  rw [mem_Ud]; left; simp [n75_c1_rhob]; norm_num

lemma n75_c1_I_exp_neg_six : I * cexp (I * ((-(π / 6) : ℝ) : ℂ)) = n75_c1_rho := by
  rw [mul_comm I (((-(π / 6) : ℝ) : ℂ)), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six,
    n75_c1_rho]
  push_cast
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

lemma n75_c1_I_exp_six : I * cexp (I * ((π / 6 : ℝ) : ℂ)) = -n75_c1_rhob := by
  rw [mul_comm I (((π / 6 : ℝ) : ℂ)), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six, n75_c1_rhob]
  push_cast
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- `A₁ = iV/2`. -/
def n75_c1_A1 : ℂ := V210.Vcl / 2 * I

/-- **Lemma P255 (b)** of v214, even `a`. -/
theorem n75_c1_P255_b_even (a b : ℤ) (ha : Even a) :
    n75_c1_saddles I (π / 2) a b = {(-(π * a) - π / 6 : ℂ)} ∧
      I * cexp (I * (-(π * a) - π / 6)) = cexp ((π / 3 : ℝ) * I) ∧
      n75_c1_Phi I (π / 2) a b (-(π * a) - π / 6) =
        n75_c1_A1 + π ^ 2 * a * (a - 1) / 2 + 2 * π ^ 2 * b := by
  have e0 : -(π * (a : ℂ)) - π / 6 = -(π * a) + ((-(π / 6) : ℝ) : ℂ) := by push_cast; ring
  have hw : I * cexp (I * (-(π * a) - π / 6)) = n75_c1_rho := by
    rw [e0, n75_c1_exp_shift, n75_c1_neg_one_zpow_even ha, one_mul, n75_c1_I_exp_neg_six]
  refine ⟨?_, by rw [hw, n75_c1_rho_eq]; rfl, ?_⟩
  · ext u
    rw [n75_c1_mem_saddles I_ne_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hd⟩
      have hw' := n75_c1_saddle_w a hd
      rw [n75_c1_neg_one_zpow_even ha, mul_one] at hw'
      obtain ⟨hs2, hsre⟩ := n75_c1_sqrt_slit hu
      have hw2 : (I * cexp (I * u)) ^ 2 = I * cexp (I * u) - 1 := by
        calc (I * cexp (I * u)) ^ 2 = I ^ 2 * (cexp (Complex.log (1 - I * cexp (I * u)) / 2)) ^ 2 :=
              by conv_lhs => rw [hw']
                 ring
          _ = _ := by rw [hs2]; linear_combination (1 - I * cexp (I * u)) * Complex.I_sq
      have hwim : 0 < (I * cexp (I * u)).im := by
        rw [hw', Complex.I_mul_im]; exact hsre
      rcases n75_c1_qm1_roots hw2 with h | h
      · rw [n75_c1_dPhi, h, n75_c1_one_sub_rho, n75_c1_log_rhob] at hd
        push_cast at hd
        linear_combination -hd + (π / 6 : ℂ) * Complex.I_sq
      · rw [h, n75_c1_im_rhob] at hwim
        have : 0 < √3 := by positivity
        linarith
    · rintro rfl
      refine ⟨by rw [hw]; exact n75_c1_mem_rho, ?_⟩
      rw [n75_c1_dPhi, hw, n75_c1_one_sub_rho, n75_c1_log_rhob]
      push_cast
      linear_combination (π / 6 : ℂ) * Complex.I_sq
  · rw [n75_c1_Phi, hw, n75_c1_rho, ← n75_c1_rho_eq, n75_c1_Li2c_rho.1, n75_c1_A1]
    ring

/-- **Lemma P255 (b)** of v214, odd `a`. -/
theorem n75_c1_P255_b_odd (a b : ℤ) (ha : Odd a) :
    n75_c1_saddles I (π / 2) a b = {(-(π * a) + π / 6 : ℂ)} ∧
      I * cexp (I * (-(π * a) + π / 6)) = cexp ((-(π / 3) : ℝ) * I) ∧
      n75_c1_Phi I (π / 2) a b (-(π * a) + π / 6) =
        starRingEnd ℂ n75_c1_A1 + π ^ 2 * a * (a - 1) / 2 + 2 * π ^ 2 * b := by
  have e0 : -(π * (a : ℂ)) + π / 6 = -(π * a) + ((π / 6 : ℝ) : ℂ) := by push_cast; ring
  have hw : I * cexp (I * (-(π * a) + π / 6)) = n75_c1_rhob := by
    rw [e0, n75_c1_exp_shift, n75_c1_neg_one_zpow_odd ha,
      show I * (-1 * cexp (I * ((π / 6 : ℝ) : ℂ))) =
      -(I * cexp (I * ((π / 6 : ℝ) : ℂ))) by ring, n75_c1_I_exp_six, neg_neg]
  refine ⟨?_, by rw [hw, n75_c1_rhob_eq]; rfl, ?_⟩
  · ext u
    rw [n75_c1_mem_saddles I_ne_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hd⟩
      have hw' := n75_c1_saddle_w a hd
      rw [n75_c1_neg_one_zpow_odd ha] at hw'
      obtain ⟨hs2, hsre⟩ := n75_c1_sqrt_slit hu
      have hw2 : (I * cexp (I * u)) ^ 2 = I * cexp (I * u) - 1 := by
        calc (I * cexp (I * u)) ^ 2 = I ^ 2 * (cexp (Complex.log (1 - I * cexp (I * u)) / 2)) ^ 2 :=
              by conv_lhs => rw [hw']
                 ring
          _ = _ := by rw [hs2]; linear_combination (1 - I * cexp (I * u)) * Complex.I_sq
      have hwim : (I * cexp (I * u)).im < 0 := by
        rw [hw', show I * (-1) * cexp (Complex.log (1 - I * cexp (I * u)) / 2) =
          -(I * cexp (Complex.log (1 - I * cexp (I * u)) / 2)) by ring, neg_im,
          Complex.I_mul_im]
        linarith
      rcases n75_c1_qm1_roots hw2 with h | h
      · rw [h, n75_c1_im_rho] at hwim
        have : 0 < √3 := by positivity
        linarith
      · rw [n75_c1_dPhi, h, n75_c1_one_sub_rhob, n75_c1_log_rho] at hd
        push_cast at hd
        linear_combination -hd - (π / 6 : ℂ) * Complex.I_sq
    · rintro rfl
      refine ⟨by rw [hw]; exact n75_c1_mem_rhob, ?_⟩
      rw [n75_c1_dPhi, hw, n75_c1_one_sub_rhob, n75_c1_log_rho]
      push_cast
      linear_combination (-(π / 6) : ℂ) * Complex.I_sq
  · rw [n75_c1_Phi, hw, n75_c1_rhob, ← n75_c1_rhob_eq, n75_c1_Li2c_rho.2, n75_c1_A1]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring

/-! ### The sets of values and their distances -/

/-- The values of all saddles of all branches. -/
def n75_c1_vals (c γ : ℂ) : Set ℂ :=
  {v | ∃ a b : ℤ, ∃ u ∈ n75_c1_saddles c γ a b, v = n75_c1_Phi c γ a b u}

lemma n75_c1_vals_q1 : n75_c1_vals 1 0 = {v : ℂ | ∃ k : ℤ, v = π ^ 2 / 20 + 2 * π ^ 2 * k} ∪
    {v : ℂ | ∃ k : ℤ, v = 9 * π ^ 2 / 20 + 2 * π ^ 2 * k} := by
  ext v
  simp only [n75_c1_vals, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨a, b, u, hu, rfl⟩
    rcases Int.even_or_odd a with ha | ha
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_a_even a b ha
      rw [hS, Set.mem_singleton_iff] at hu
      obtain ⟨m, rfl⟩ := ha
      refine Or.inl ⟨m ^ 2 + b, ?_⟩
      rw [hu, hv]; push_cast; ring
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_a_odd a b ha
      rw [hS, Set.mem_singleton_iff] at hu
      obtain ⟨m, rfl⟩ := ha
      refine Or.inr ⟨m ^ 2 + m + b, ?_⟩
      rw [hu, hv]; push_cast; ring
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_a_even 0 k ⟨0, by norm_num⟩
      refine ⟨0, k, _, by rw [hS]; rfl, ?_⟩
      rw [hv]; push_cast; ring
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_a_odd 1 k ⟨0, by norm_num⟩
      refine ⟨1, k, _, by rw [hS]; rfl, ?_⟩
      rw [hv]; push_cast; ring

lemma n75_c1_vals_qm1 : n75_c1_vals I (π / 2) = {v : ℂ | ∃ k : ℤ, v = n75_c1_A1 + π ^ 2 * k} ∪
    {v : ℂ | ∃ k : ℤ, v = starRingEnd ℂ n75_c1_A1 + π ^ 2 * k} := by
  ext v
  simp only [n75_c1_vals, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨a, b, u, hu, rfl⟩
    rcases Int.even_or_odd a with ha | ha
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_even a b ha
      rw [hS, Set.mem_singleton_iff] at hu
      obtain ⟨m, rfl⟩ := ha
      refine Or.inl ⟨m * (2 * m - 1) + 2 * b, ?_⟩
      rw [hu, hv]; push_cast; ring
    · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_odd a b ha
      rw [hS, Set.mem_singleton_iff] at hu
      obtain ⟨m, rfl⟩ := ha
      refine Or.inr ⟨m * (2 * m + 1) + 2 * b, ?_⟩
      rw [hu, hv]; push_cast; ring
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_even 0 j ⟨0, by norm_num⟩
        refine ⟨0, j, _, by rw [hS]; rfl, ?_⟩
        rw [hv]; push_cast; ring
      · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_even 2 j ⟨1, by norm_num⟩
        refine ⟨2, j, _, by rw [hS]; rfl, ?_⟩
        rw [hv]; push_cast; ring
    · rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_odd 1 j ⟨0, by norm_num⟩
        refine ⟨1, j, _, by rw [hS]; rfl, ?_⟩
        rw [hv]; push_cast; ring
      · obtain ⟨hS, -, hv⟩ := n75_c1_P255_b_odd (-1) j (by decide)
        refine ⟨-1, j, _, by rw [hS]; rfl, ?_⟩
        rw [hv]; push_cast; ring

lemma n75_c1_one_le_abs {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk

/-- **Lemma P255 (c)** of v214: the smallest non-zero distance of a value from `A₀ = π²/20` is
`2π²/5` (attained), the next one `8π²/5` (attained); from `A₁ = iV/2` it is `V` (attained), the
next one `π²` (attained).

Scope: the values are the sets `n75_c1_vals 1 0` (`q = 1`) and `n75_c1_vals I (π/2)` (`q = −1`) of
all values `Φ^{(a,b)}(u)` at all saddles of all branches (identified in `n75_c1_vals_q1`,
`n75_c1_vals_qm1`); `V` is `V210.Vcl = Cl₂(π/3)`; "next" is stated as: every distance other than `0`
and the smallest one is at least the next one.
[formalises: v214 Lemma P255 (c)] -/
theorem n75_c1_P255_c :
    ((∀ v ∈ n75_c1_vals 1 0, v ≠ π ^ 2 / 20 → 2 * π ^ 2 / 5 ≤ ‖v - π ^ 2 / 20‖) ∧
      (∃ v ∈ n75_c1_vals 1 0, ‖v - π ^ 2 / 20‖ = 2 * π ^ 2 / 5) ∧
      (∀ v ∈ n75_c1_vals 1 0, v ≠ π ^ 2 / 20 → ‖v - π ^ 2 / 20‖ ≠ 2 * π ^ 2 / 5 →
        8 * π ^ 2 / 5 ≤ ‖v - π ^ 2 / 20‖) ∧
      (∃ v ∈ n75_c1_vals 1 0, ‖v - π ^ 2 / 20‖ = 8 * π ^ 2 / 5)) ∧
    ((∀ v ∈ n75_c1_vals I (π / 2), v ≠ n75_c1_A1 → V210.Vcl ≤ ‖v - n75_c1_A1‖) ∧
      (∃ v ∈ n75_c1_vals I (π / 2), ‖v - n75_c1_A1‖ = V210.Vcl) ∧
      (∀ v ∈ n75_c1_vals I (π / 2), v ≠ n75_c1_A1 → ‖v - n75_c1_A1‖ ≠ V210.Vcl →
        π ^ 2 ≤ ‖v - n75_c1_A1‖) ∧
      (∃ v ∈ n75_c1_vals I (π / 2), ‖v - n75_c1_A1‖ = π ^ 2)) := by
  have hp := Real.pi_gt_three
  have hp2 : 9 < π ^ 2 := by nlinarith
  have hV1 := V210.Vcl_ge
  have hV2 := V210.Vcl_le
  -- `q = 1`
  have d1 : ∀ k : ℤ, ‖(π ^ 2 / 20 + 2 * π ^ 2 * k : ℂ) - π ^ 2 / 20‖ = 2 * π ^ 2 * |(k : ℝ)| := by
    intro k
    rw [show (π ^ 2 / 20 + 2 * π ^ 2 * k : ℂ) - π ^ 2 / 20 = ((2 * π ^ 2 * k : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have d2 : ∀ k : ℤ, ‖(9 * π ^ 2 / 20 + 2 * π ^ 2 * k : ℂ) - π ^ 2 / 20‖ =
      2 * π ^ 2 / 5 * |((5 * k + 1 : ℤ) : ℝ)| := by
    intro k
    rw [show (9 * π ^ 2 / 20 + 2 * π ^ 2 * k : ℂ) - π ^ 2 / 20 =
      ((2 * π ^ 2 / 5 * ((5 * k + 1 : ℤ) : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  -- `q = −1`
  have e1 : ∀ k : ℤ, (n75_c1_A1 + π ^ 2 * k : ℂ) - n75_c1_A1 = ((π ^ 2 * k : ℝ) : ℂ) := by
    intro k; push_cast; ring
  have e2 : ∀ k : ℤ, (starRingEnd ℂ n75_c1_A1 + π ^ 2 * k : ℂ) - n75_c1_A1 =
      ((π ^ 2 * k : ℝ) : ℂ) + ((-V210.Vcl : ℝ) : ℂ) * I := by
    intro k
    simp only [n75_c1_A1, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast; ring
  have n1 : ∀ k : ℤ, ‖((π ^ 2 * k : ℝ) : ℂ)‖ = π ^ 2 * |(k : ℝ)| := by
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have n2 : ∀ k : ℤ, π ^ 2 * |(k : ℝ)| ≤ ‖((π ^ 2 * k : ℝ) : ℂ) + ((-V210.Vcl : ℝ) : ℂ) * I‖ ∧
      V210.Vcl ≤ ‖((π ^ 2 * k : ℝ) : ℂ) + ((-V210.Vcl : ℝ) : ℂ) * I‖ := by
    intro k
    have hre : (((π ^ 2 * k : ℝ) : ℂ) + ((-V210.Vcl : ℝ) : ℂ) * I).re = π ^ 2 * k := by
      rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    have him : (((π ^ 2 * k : ℝ) : ℂ) + ((-V210.Vcl : ℝ) : ℂ) * I).im = -V210.Vcl := by
      rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    refine ⟨le_trans ?_ (Complex.abs_re_le_norm _), le_trans ?_ (Complex.abs_im_le_norm _)⟩
    · rw [hre, abs_mul, abs_of_pos (show (0 : ℝ) < π ^ 2 by positivity)]
    · rw [him, abs_neg, abs_of_pos (by linarith)]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [n75_c1_vals_q1]
    rintro v (⟨k, rfl⟩ | ⟨k, rfl⟩) hv
    · rw [d1]
      have hk : k ≠ 0 := by rintro rfl; apply hv; push_cast; ring
      have := n75_c1_one_le_abs hk
      nlinarith
    · rw [d2]
      have : (1 : ℝ) ≤ |((5 * k + 1 : ℤ) : ℝ)| := n75_c1_one_le_abs (by omega)
      nlinarith
  · refine ⟨9 * π ^ 2 / 20 + 2 * π ^ 2 * (0 : ℤ), by rw [n75_c1_vals_q1]; exact Or.inr ⟨0, rfl⟩, ?_⟩
    rw [d2]; norm_num
  · rw [n75_c1_vals_q1]
    rintro v (⟨k, rfl⟩ | ⟨k, rfl⟩) hv hd
    · rw [d1]
      have hk : k ≠ 0 := by rintro rfl; apply hv; push_cast; ring
      have := n75_c1_one_le_abs hk
      nlinarith
    · rw [d2] at hd ⊢
      have hk : 5 * k + 1 ≠ 1 ∧ 5 * k + 1 ≠ -1 := by
        refine ⟨fun h ↦ hd ?_, by omega⟩
        rw [h]; norm_num
      have h4 : (4 : ℝ) ≤ |((5 * k + 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        have : 4 ≤ |5 * k + 1| := by
          rcases abs_cases (5 * k + 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
        exact_mod_cast this
      nlinarith
  · refine ⟨9 * π ^ 2 / 20 + 2 * π ^ 2 * (-1 : ℤ), by rw [n75_c1_vals_q1]; exact Or.inr ⟨-1, rfl⟩,
      ?_⟩
    rw [d2]; norm_num; ring
  · rw [n75_c1_vals_qm1]
    rintro v (⟨k, rfl⟩ | ⟨k, rfl⟩) hv
    · rw [e1, n1]
      have hk : k ≠ 0 := by rintro rfl; apply hv; push_cast; ring
      have := n75_c1_one_le_abs hk
      nlinarith
    · rw [e2]; exact (n2 k).2
  · refine ⟨starRingEnd ℂ n75_c1_A1 + π ^ 2 * (0 : ℤ),
      by rw [n75_c1_vals_qm1]; exact Or.inr ⟨0, rfl⟩,
      ?_⟩
    rw [e2]
    simp only [Int.cast_zero, mul_zero, ofReal_zero, zero_add, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
    exact abs_of_pos (by linarith)
  · rw [n75_c1_vals_qm1]
    rintro v (⟨k, rfl⟩ | ⟨k, rfl⟩) hv hd
    · rw [e1, n1]
      have hk : k ≠ 0 := by rintro rfl; apply hv; push_cast; ring
      have := n75_c1_one_le_abs hk
      nlinarith
    · rw [e2] at hd ⊢
      have hk : k ≠ 0 := by
        rintro rfl; apply hd
        simp only [Int.cast_zero, mul_zero, ofReal_zero, zero_add, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs, abs_neg]
        exact abs_of_pos (by linarith)
      have := n75_c1_one_le_abs hk
      nlinarith [(n2 k).1]
  · refine ⟨n75_c1_A1 + π ^ 2 * (1 : ℤ), by rw [n75_c1_vals_qm1]; exact Or.inl ⟨1, rfl⟩, ?_⟩
    rw [e1, n1]; simp

/-- **Lemma P255 (a)** of v214 (`q = 1`): for every `(a, b)` the function `Φ₁^{(a,b)}` has exactly
one saddle with `w ∉ [1, ∞)`: for even `a` at `u = −πa + i·log φ`, `w = 1/φ`, with the value
`A₀ + π²a²/2 + 2π²b`; for odd `a` at `u = −πa − i·log φ`, `w = −φ`, with the value
`−A₀ + π²a²/2 + 2π²b`. The set of the values is `(A₀ + 2π²ℤ) ∪ (9π²/20 + 2π²ℤ)`, `A₀ = π²/20`.

Scope: the branches are defined by the formula of the text, `Φ^{(a,b)}(u) = −u²/2 + Li₂(w)/2 −
πa·u + 2π²b`, `w = e^{iu}`, with the principal `Li₂` (`V189.Li2c`) on `ℂ ∖ [1, ∞)`
(`n75_c1_Phi 1 0`);
that these are all the branches of the dilogarithm (classical monodromy) is not formalised. A
saddle is a critical point (`HasDerivAt … 0`) with `w ∈ ℂ ∖ [1, ∞)` (`n75_c1_saddles`); `log φ` is
`n75_c1_L`.
[formalises: v214 Lemma P255 (a)] -/
theorem n75_c1_P255_a :
    (∀ a b : ℤ, Even a → n75_c1_saddles 1 0 a b = {-(π * a) + I * n75_c1_L} ∧
      cexp (I * (-(π * a) + I * n75_c1_L)) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∧
      n75_c1_Phi 1 0 a b (-(π * a) + I * n75_c1_L) =
        π ^ 2 / 20 + π ^ 2 * a ^ 2 / 2 + 2 * π ^ 2 * b) ∧
    (∀ a b : ℤ, Odd a → n75_c1_saddles 1 0 a b = {-(π * a) - I * n75_c1_L} ∧
      cexp (I * (-(π * a) - I * n75_c1_L)) = -(Real.goldenRatio : ℂ) ∧
      n75_c1_Phi 1 0 a b (-(π * a) - I * n75_c1_L) =
        -(π ^ 2 / 20) + π ^ 2 * a ^ 2 / 2 + 2 * π ^ 2 * b) ∧
    n75_c1_vals 1 0 = {v : ℂ | ∃ k : ℤ, v = π ^ 2 / 20 + 2 * π ^ 2 * k} ∪
      {v : ℂ | ∃ k : ℤ, v = 9 * π ^ 2 / 20 + 2 * π ^ 2 * k} :=
  ⟨n75_c1_P255_a_even, n75_c1_P255_a_odd, n75_c1_vals_q1⟩

/-- **Lemma P255 (b)** of v214 (`q = −1`): for even `a` the only saddle with `w ∉ [1, ∞)` is at
`u = −πa − π/6`, `w = e^{iπ/3}`, with the value `A₁ + π²·a(a − 1)/2 + 2π²b`; for odd `a` at
`u = −πa + π/6`, `w = e^{−iπ/3}`, with the value `Ā₁ + π²·a(a − 1)/2 + 2π²b`. The set of the
values is `(A₁ + π²ℤ) ∪ (Ā₁ + π²ℤ)`, `A₁ = iV/2`.

Scope: as in `n75_c1_P255_a` with `w = i·e^{iu}`, `γ = π/2`: `Φ^{(a,b)}(u) = −u²/2 + Li₂(w)/2 −
πa(u + π/2) + 2π²b` (`n75_c1_Phi I (π/2)`); `V` is `V210.Vcl = Cl₂(π/3)`, `Ā₁` the complex
conjugate.
[formalises: v214 Lemma P255 (b)] -/
theorem n75_c1_P255_b :
    (∀ a b : ℤ, Even a → n75_c1_saddles I (π / 2) a b = {(-(π * a) - π / 6 : ℂ)} ∧
      I * cexp (I * (-(π * a) - π / 6)) = cexp ((π / 3 : ℝ) * I) ∧
      n75_c1_Phi I (π / 2) a b (-(π * a) - π / 6) =
        n75_c1_A1 + π ^ 2 * a * (a - 1) / 2 + 2 * π ^ 2 * b) ∧
    (∀ a b : ℤ, Odd a → n75_c1_saddles I (π / 2) a b = {(-(π * a) + π / 6 : ℂ)} ∧
      I * cexp (I * (-(π * a) + π / 6)) = cexp ((-(π / 3) : ℝ) * I) ∧
      n75_c1_Phi I (π / 2) a b (-(π * a) + π / 6) =
        starRingEnd ℂ n75_c1_A1 + π ^ 2 * a * (a - 1) / 2 + 2 * π ^ 2 * b) ∧
    n75_c1_vals I (π / 2) = {v : ℂ | ∃ k : ℤ, v = n75_c1_A1 + π ^ 2 * k} ∪
      {v : ℂ | ∃ k : ℤ, v = starRingEnd ℂ n75_c1_A1 + π ^ 2 * k} :=
  ⟨n75_c1_P255_b_even, n75_c1_P255_b_odd, n75_c1_vals_qm1⟩

/-- **Lemma P255** of v214, (a)–(c).

Scope: as in `n75_c1_P255_a`, `n75_c1_P255_b`, `n75_c1_P255_c`. The proof uses neither Proposition K
nor
K′ of v48/v49 (they enter only the remark after the lemma).
[formalises: v214 Lemma P255] -/
theorem n75_c1_P255 : type_of% n75_c1_P255_a ∧ type_of% n75_c1_P255_b ∧ type_of% n75_c1_P255_c :=
  ⟨n75_c1_P255_a, n75_c1_P255_b, n75_c1_P255_c⟩

end MockTheta.N75
