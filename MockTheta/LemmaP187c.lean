module

public import MockTheta.Dilog
public import MockTheta.LemmaP241
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v189: Lemma P187 (c), the exponent `Φ₁` on the line `ℝ + i·log φ`

With `r = 1/φ`, `L = log φ`: `Re Φ₁(v + iL) = (L² − v²)/2 + ½Σ r^k cos(kv)/k²` and
`Im Φ₁(v + iL) = −vL + ½Σ r^k sin(kv)/k²`, whose `v`-derivative is `−¼·log(1 + 2φ³(1 − cos v))`.
From `Li₂(1/φ) = π²/10 − L²` (`Dilog.lean`), the bounds `|Im Φ₁| ≤ min((φ³/12)|v|³, (3L/2)|v|)`
and elementary cosine estimates follow the three inequalities of part (c); the saddle values
`Φ₁(iL) = π²/20`, `Φ₁′(iL) = 0`, `Φ₁″(iL) = −(1 + φ/2)` come from term-by-term differentiation of
`Li₂(e^{iu})` in the upper half plane.
-/

@[expose] public section

open Real Set Filter Topology

noncomputable section

namespace MockTheta.V189

/-- `r = 1/φ`. -/
abbrev rg : ℝ := goldenRatio⁻¹

lemma rg_pos : 0 < rg := inv_pos.2 goldenRatio_pos
lemma rg_lt_one : rg < 1 := inv_lt_one_of_one_lt₀ one_lt_goldenRatio
lemma rg_eq : rg = goldenRatio - 1 := by
  change goldenRatio⁻¹ = _
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
  nlinarith [goldenRatio_sq]
lemma one_sub_rg : 1 - rg = rg ^ 2 := by
  rw [rg_eq]; nlinarith [goldenRatio_sq]
lemma rg_mul_gold : rg * goldenRatio = 1 := inv_mul_cancel₀ goldenRatio_ne_zero
lemma gold_cube : goldenRatio ^ 3 = 2 * goldenRatio + 1 := by nlinarith [goldenRatio_sq]
lemma log_rg : log rg = -log goldenRatio := Real.log_inv _

lemma sqrt5_bounds : 2.236 ≤ √5 ∧ √5 ≤ 2.2362 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma gold_bounds : 1.618 ≤ goldenRatio ∧ goldenRatio ≤ 1.6181 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds
  constructor <;> (rw [goldenRatio]; linarith)

lemma log_gold_le : log goldenRatio ≤ 0.48133 := by
  rw [Real.log_le_iff_le_exp goldenRatio_pos]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.48133) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [gold_bounds.2]

/-- `C₂(v) = Σ_{k≥1} r^k cos(kv)/k²`. -/
def C2 (v : ℝ) : ℝ := ∑' k : ℕ, rg ^ (k + 1) * cos ((k + 1) * v) / ((k : ℝ) + 1) ^ 2
/-- `S₂(v) = Σ_{k≥1} r^k sin(kv)/k²`. -/
def S2 (v : ℝ) : ℝ := ∑' k : ℕ, rg ^ (k + 1) * sin ((k + 1) * v) / ((k : ℝ) + 1) ^ 2
/-- `C₁(v) = Σ_{k≥1} r^k cos(kv)/k`. -/
def C1 (v : ℝ) : ℝ := ∑' k : ℕ, rg ^ (k + 1) * cos ((k + 1) * v) / ((k : ℝ) + 1)

lemma summable_rg : Summable fun k : ℕ ↦ rg ^ (k + 1) :=
  (summable_geometric_of_lt_one rg_pos.le rg_lt_one).mul_left rg |>.congr fun k ↦ by ring

lemma abs_trig_term_le {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (k : ℕ) (p : ℕ) (v : ℝ) :
    ‖rg ^ (k + 1) * f ((k + 1) * v) / ((k : ℝ) + 1) ^ p‖ ≤ rg ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos rg_pos,
    abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ p)]
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ p :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  calc rg ^ (k + 1) * |f ((k + 1) * v)| / ((k : ℝ) + 1) ^ p ≤ rg ^ (k + 1) * 1 / 1 := by
        gcongr
        · exact hf _
    _ = _ := by ring

lemma hasSum_C2 (v : ℝ) : HasSum (fun k : ℕ ↦ rg ^ (k + 1) * cos ((k + 1) * v) /
    ((k : ℝ) + 1) ^ 2) (C2 v) :=
  (Summable.of_norm_bounded summable_rg fun k ↦
    abs_trig_term_le (fun x ↦ abs_cos_le_one x) k 2 v).hasSum

lemma hasDerivAt_S2 (v : ℝ) : HasDerivAt S2 (C1 v) v := by
  refine hasDerivAt_tsum (u := fun k : ℕ ↦ rg ^ (k + 1)) summable_rg
    (g' := fun k y ↦ rg ^ (k + 1) * cos ((k + 1) * y) / ((k : ℝ) + 1)) (fun k y ↦ ?_)
    (fun k y ↦ by simpa using abs_trig_term_le (fun x ↦ abs_cos_le_one x) k 1 y)
    (y₀ := 0) (by simp) v
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have := ((((hasDerivAt_id' y).const_mul ((k : ℝ) + 1)).sin).const_mul (rg ^ (k + 1))).div_const
    (((k : ℝ) + 1) ^ 2)
  convert this using 1
  field_simp

lemma S2_neg (v : ℝ) : S2 (-v) = -S2 v := by
  rw [S2, S2, ← tsum_neg]
  exact tsum_congr fun k ↦ by rw [mul_neg, sin_neg]; ring

lemma S2_zero : S2 0 = 0 := by simp [S2]

/-- `X(v) = 2φ³(1 − cos v)`. -/
def Xg (v : ℝ) : ℝ := 2 * goldenRatio ^ 3 * (1 - cos v)

lemma Xg_nonneg (v : ℝ) : 0 ≤ Xg v := by
  have := cos_le_one v; have := goldenRatio_pos; unfold Xg; positivity

/-- `C₁(v) = 2L − ½·log(1 + X(v))`. -/
lemma C1_eq (v : ℝ) : C1 v = 2 * log goldenRatio - log (1 + Xg v) / 2 := by
  set w : ℂ := (rg : ℂ) * Complex.exp (v * Complex.I)
  have hw : ‖w‖ = rg := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg rg_pos.le]
  have hs := (Complex.hasSum_taylorSeries_neg_log' (z := w) (by rw [hw]; exact rg_lt_one)).mapL
    Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re] at hs
  have hterm : ∀ k : ℕ, (w ^ (k + 1) / ((k : ℂ) + 1)).re =
      rg ^ (k + 1) * cos ((k + 1) * v) / ((k : ℝ) + 1) := fun k ↦ by
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    congr 1
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      show ((k + 1 : ℕ) : ℂ) * (v * Complex.I) = (((k + 1 : ℝ) * v : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [hterm] at hs
  rw [C1, hs.tsum_eq]
  -- `|1 − w|² = r⁴(1 + X)`
  have hn : ‖1 - w‖ ^ 2 = rg ^ 4 * (1 + Xg v) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have h1 := one_sub_rg
    have h2 := rg_mul_gold
    have h3 := sin_sq_add_cos_sq v
    unfold Xg
    have h4 : rg ^ 4 * (2 * goldenRatio ^ 3) = 2 * rg := by
      linear_combination (2 * rg * ((rg * goldenRatio) ^ 2 + rg * goldenRatio + 1)) * h2
    linear_combination rg ^ 2 * h3 - (1 - cos v) * h4 + (rg ^ 2 + 1 - rg) * h1
  have hl : log ‖1 - w‖ = (log (rg ^ 4) + log (1 + Xg v)) / 2 := by
    rw [← Real.log_mul (by have := rg_pos; positivity) (by linarith [Xg_nonneg v]), ← hn,
      Real.log_pow]; push_cast; ring
  rw [hl, Real.log_pow, log_rg]; push_cast; ring

/-- `I(v) = Im Φ₁(v + iL) = −vL + S₂(v)/2`. -/
def ImPhi (v : ℝ) : ℝ := -v * log goldenRatio + S2 v / 2

/-- `I′(v) = −¼·log(1 + X(v))`. -/
lemma hasDerivAt_ImPhi (v : ℝ) : HasDerivAt ImPhi (-(log (1 + Xg v)) / 4) v := by
  have := ((hasDerivAt_id v).neg.mul_const (log goldenRatio)).add ((hasDerivAt_S2 v).div_const 2)
  convert this using 1
  · ext x; simp [ImPhi]
  rw [C1_eq]; simp; ring

lemma log_one_add_Xg_le (v : ℝ) : log (1 + Xg v) ≤ 6 * log goldenRatio := by
  have h6 : goldenRatio ^ 6 = 1 + 4 * goldenRatio ^ 3 := by
    have := gold_cube; nlinarith [goldenRatio_sq]
  have e : 6 * log goldenRatio = log (goldenRatio ^ 6) := by rw [Real.log_pow]; norm_num
  rw [e]
  apply Real.log_le_log (by linarith [Xg_nonneg v])
  rw [h6]; unfold Xg
  have := neg_one_le_cos v; have := goldenRatio_pos
  nlinarith [pow_pos goldenRatio_pos 3]

lemma Xg_le (v : ℝ) : Xg v ≤ goldenRatio ^ 3 * v ^ 2 := by
  unfold Xg
  have := one_sub_sq_div_two_le_cos (x := v)
  have := pow_pos goldenRatio_pos 3
  nlinarith

lemma ImPhi_zero : ImPhi 0 = 0 := by simp [ImPhi, S2_zero]
lemma ImPhi_neg (v : ℝ) : ImPhi (-v) = -ImPhi v := by
  simp only [ImPhi, S2_neg]; ring

/-- `|I(v)| ≤ (3L/2)·|v|` and `|I(v)| ≤ (φ³/12)·|v|³`. -/
lemma abs_ImPhi_le (v : ℝ) : |ImPhi v| ≤ 3 * log goldenRatio / 2 * |v| ∧
    |ImPhi v| ≤ goldenRatio ^ 3 / 12 * |v| ^ 3 := by
  have hd : Differentiable ℝ ImPhi := fun x ↦ (hasDerivAt_ImPhi x).differentiableAt
  have hL : 0 ≤ log goldenRatio := Real.log_nonneg one_lt_goldenRatio.le
  -- `I` is antitone
  have hanti : Antitone ImPhi := antitone_of_deriv_nonpos hd fun x ↦ by
    rw [(hasDerivAt_ImPhi x).deriv]
    have := Real.log_nonneg (by linarith [Xg_nonneg x] : (1 : ℝ) ≤ 1 + Xg x); linarith
  have hm1 : Monotone fun x ↦ ImPhi x + 3 * log goldenRatio / 2 * x :=
    monotone_of_deriv_nonneg (hd.add (by fun_prop)) fun x ↦ by
      have hx : HasDerivAt (fun x ↦ ImPhi x + 3 * log goldenRatio / 2 * x)
          (-(log (1 + Xg x)) / 4 + 3 * log goldenRatio / 2 * 1) x :=
        (hasDerivAt_ImPhi x).add ((hasDerivAt_id' x).const_mul _)
      rw [hx.deriv]
      have := log_one_add_Xg_le x; linarith
  have hm2 : Monotone fun x ↦ ImPhi x + goldenRatio ^ 3 / 12 * x ^ 3 :=
    monotone_of_deriv_nonneg (hd.add (by fun_prop)) fun x ↦ by
      have hx : HasDerivAt (fun x ↦ ImPhi x + goldenRatio ^ 3 / 12 * x ^ 3)
          (-(log (1 + Xg x)) / 4 + goldenRatio ^ 3 / 12 * (↑3 * x ^ (3 - 1))) x :=
        (hasDerivAt_ImPhi x).add ((hasDerivAt_pow 3 x).const_mul _)
      rw [hx.deriv]
      have h1 := Real.log_le_sub_one_of_pos (by linarith [Xg_nonneg x] : (0 : ℝ) < 1 + Xg x)
      have h2 := Xg_le x
      simp; nlinarith
  -- for `v ≥ 0`
  have pos : ∀ v : ℝ, 0 ≤ v → |ImPhi v| ≤ 3 * log goldenRatio / 2 * v ∧
      |ImPhi v| ≤ goldenRatio ^ 3 / 12 * v ^ 3 := by
    intro v hv
    have a1 := hanti hv; rw [ImPhi_zero] at a1
    have a2 := hm1 hv; simp only [ImPhi_zero, mul_zero, add_zero] at a2
    have a3 := hm2 hv; simp only [ImPhi_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at a3
    rw [abs_of_nonpos a1]
    constructor <;> linarith
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]; exact pos v hv
  · have := pos (-v) (by linarith)
    rw [ImPhi_neg, abs_neg] at this
    rw [abs_of_nonpos hv]
    simpa [Odd.neg_pow (by decide : Odd 3)] using this


/-! ### Numerical constants -/

lemma rg_ge : 0.618 ≤ rg := by rw [rg_eq]; linarith [gold_bounds.1]
lemma gold_cube_le : goldenRatio ^ 3 / 12 ≤ 0.354 := by rw [gold_cube]; linarith [gold_bounds.2]
lemma three_L_le : 3 * log goldenRatio / 2 ≤ 0.722 := by linarith [log_gold_le]

/-! ### `Φ₁` on the line `ℝ + iL` -/

lemma Li2R_eq_tsum (x : ℝ) : Li2R x = ∑' m : ℕ, x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := rfl

lemma hasSum_Li2R_rg : HasSum (fun k : ℕ ↦ rg ^ (k + 1) / ((k : ℝ) + 1) ^ 2) (Li2R rg) :=
  (Summable.of_norm_bounded summable_rg fun k ↦ by
    simpa using abs_trig_term_le (f := fun _ ↦ 1) (fun _ ↦ by simp) k 2 0).hasSum

lemma exp_iL (v : ℝ) : Complex.exp (Complex.I * ((v : ℂ) + (log goldenRatio : ℂ) * Complex.I)) =
    (rg : ℂ) * Complex.exp (v * Complex.I) := by
  have e : Complex.I * ((v : ℂ) + (log goldenRatio : ℂ) * Complex.I) =
      ((-log goldenRatio : ℝ) : ℂ) + v * Complex.I := by
    push_cast; linear_combination (log goldenRatio : ℂ) * Complex.I_sq
  rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log goldenRatio_pos]

lemma norm_rg_exp (v : ℝ) : ‖(rg : ℂ) * Complex.exp (v * Complex.I)‖ = rg := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg rg_pos.le]

lemma Li2_re_im (v : ℝ) : (V210.Li2 ((rg : ℂ) * Complex.exp (v * Complex.I))).re = C2 v ∧
    (V210.Li2 ((rg : ℂ) * Complex.exp (v * Complex.I))).im = S2 v := by
  have hs := (V210.summable_Li2 (z := (rg : ℂ) * Complex.exp (v * Complex.I))
    (by rw [norm_rg_exp]; exact rg_lt_one)).hasSum
  have hpow : ∀ k : ℕ, ((rg : ℂ) * Complex.exp (v * Complex.I)) ^ (k + 1) =
      ((rg ^ (k + 1) : ℝ) : ℂ) * Complex.exp (((k + 1 : ℝ) * v : ℝ) * Complex.I) := fun k ↦ by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hden : ∀ k : ℕ, ((k : ℂ) + 1) ^ 2 = ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun k ↦ by
    push_cast; rfl
  constructor
  · have h := hs.mapL Complex.reCLM
    refine (h.tsum_eq.symm.trans ?_)
    refine tsum_congr fun k ↦ ?_
    simp only [Complex.reCLM_apply]
    rw [hpow, hden, Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · have h := hs.mapL Complex.imCLM
    refine (h.tsum_eq.symm.trans ?_)
    refine tsum_congr fun k ↦ ?_
    simp only [Complex.imCLM_apply]
    rw [hpow, hden, Complex.div_ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `Re Φ₁(v + iL) = (L² − v²)/2 + C₂(v)/2`, `Im Φ₁(v + iL) = I(v)`. -/
lemma Phi_iL (v : ℝ) :
    (V210.Phi (v + log goldenRatio * Complex.I)).re =
      ((log goldenRatio) ^ 2 - v ^ 2) / 2 + C2 v / 2 ∧
    (V210.Phi (v + log goldenRatio * Complex.I)).im = ImPhi v := by
  obtain ⟨h1, h2⟩ := Li2_re_im v
  rw [V210.Phi, exp_iL]
  generalize V210.Li2 ((rg : ℂ) * Complex.exp (v * Complex.I)) = Z at h1 h2 ⊢
  constructor
  · simp [h1, sq]
  · simp [h2, sq, ImPhi]; ring

lemma C2_le (v : ℝ) : C2 v ≤ Li2R rg - rg * (1 - cos v) := by
  have hd := hasSum_Li2R_rg.sub (hasSum_C2 v)
  have := le_hasSum hd 0 fun j _ ↦ by
    have : rg ^ (j + 1) * cos ((j + 1) * v) ≤ rg ^ (j + 1) :=
      mul_le_of_le_one_right (pow_nonneg rg_pos.le _) (cos_le_one _)
    rw [sub_nonneg]; exact div_le_div_of_nonneg_right this (by positivity)
  simp only [zero_add, pow_one, Nat.cast_zero, one_pow, div_one, one_mul] at this
  linarith

/-- `F(s, v) = Re Φ₁(v + iL) − s·Im Φ₁(v + iL)`. -/
def Fc (s v : ℝ) : ℝ :=
  (V210.Phi (v + log goldenRatio * Complex.I)).re -
    s * (V210.Phi (v + log goldenRatio * Complex.I)).im

lemma Fc_le {s : ℝ} (hs : |s| ≤ 1) (v : ℝ) :
    Fc s v ≤ π ^ 2 / 20 - v ^ 2 / 2 - 0.309 * (1 - cos v) + |ImPhi v| := by
  obtain ⟨h1, h2⟩ := Phi_iL v
  rw [Fc, h1, h2]
  have hc := C2_le v
  have hl := Li2R_inv_gold
  have hr := rg_ge
  have hcos : 0 ≤ 1 - cos v := by linarith [cos_le_one v]
  have hm : -(s * ImPhi v) ≤ |ImPhi v| := by
    have := neg_abs_le (s * ImPhi v); rw [abs_mul] at this
    nlinarith [abs_nonneg s, abs_nonneg (ImPhi v)]
  change Li2R rg = _ at hl
  nlinarith

/-! ### The four real estimates -/

lemma case1 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    -a ^ 2 / 2 - 0.309 * (1 - cos a) + 0.354 * a ^ 3 ≤ -0.14 * a ^ 2 := by
  have hb := Real.cos_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at hb
  have hb2 := (abs_le.1 hb).2
  have a2 : a ^ 2 ≤ 1 := by nlinarith
  have a4 : a ^ 4 ≤ a ^ 2 := by nlinarith
  have a3 : a ^ 3 ≤ a ^ 2 := by nlinarith
  nlinarith

lemma cos_le_B {y : ℝ} (h : |y| ≤ 1) : cos y ≤ 1 - y ^ 2 / 2 + 5 * y ^ 4 / 96 := by
  have := (abs_le.1 (Real.cos_bound h)).2
  have : |y| ^ 4 = y ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  nlinarith

lemma poly2 (v : ℝ) (h1 : 1 ≤ v) (h2 : v ≤ 1.42) :
    -v ^ 2 / 2 - 0.618 + 0.618 * (1 - (v / 2) ^ 2 / 2 + 5 * (v / 2) ^ 4 / 96) ^ 2 + 0.354 * v ^ 3
      ≤ -0.24 := by
  have h := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
  nlinarith [mul_nonneg h (sq_nonneg v), mul_nonneg h (sq_nonneg (v ^ 2)),
    mul_nonneg h (sq_nonneg (v ^ 3)), mul_nonneg (mul_nonneg h (sub_nonneg.2 h1)) (sq_nonneg v),
    pow_le_pow_left₀ (by linarith) h2 3]

lemma cos_half_sq (a : ℝ) : cos a = 2 * cos (a / 2) ^ 2 - 1 := by
  have := Real.cos_two_mul (a / 2); rwa [show 2 * (a / 2) = a by ring] at this

lemma case2 {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 1.42) :
    -a ^ 2 / 2 - 0.309 * (1 - cos a) + 0.354 * a ^ 3 ≤ -0.24 := by
  have hc0 : 0 ≤ cos (a / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hcb := cos_le_B (y := a / 2) (by rw [abs_le]; constructor <;> linarith)
  have hsq := pow_le_pow_left₀ hc0 hcb 2
  have := poly2 a h1 h2
  rw [cos_half_sq a]
  nlinarith

lemma cos_142 : cos 1.42 ≤ 0.1589 := by
  have hc0 : 0 ≤ cos (1.42 / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hcb := cos_le_B (y := 1.42 / 2) (by rw [abs_le]; constructor <;> norm_num)
  have hsq := pow_le_pow_left₀ hc0 hcb 2
  rw [cos_half_sq]
  norm_num at hsq ⊢
  linarith

lemma case3 {a : ℝ} (h1 : 1.42 ≤ a) (h2 : a ≤ 3) :
    -a ^ 2 / 2 - 0.309 * (1 - cos a) + 0.722 * a ≤ -0.24 := by
  have hc : cos a ≤ cos 1.42 :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_gt_three]) h1
  have := cos_142
  nlinarith

lemma case4 {a : ℝ} (h1 : 3 ≤ a) :
    -a ^ 2 / 2 - 0.309 * (1 - cos a) + 0.722 * a ≤ -a ^ 2 / 4 := by
  nlinarith [cos_le_one a]

/-! ### Derivatives at the saddle `iL` -/

lemma norm_exp_I_mul (z : ℂ) : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]; simp

lemma hasDerivAt_Li2_exp {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt (fun z ↦ V210.Li2 (Complex.exp (Complex.I * z)))
      (-Complex.I * Complex.log (1 - Complex.exp (Complex.I * u))) u := by
  set δ := u.im / 2
  set t : Set ℂ := {z : ℂ | δ < z.im}
  have ht : IsOpen t := isOpen_lt continuous_const Complex.continuous_im
  have hut : u ∈ t := by change δ < u.im; simp only [δ]; linarith
  have hq0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hq : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by simp only [δ]; linarith)
  have hw : ‖Complex.exp (Complex.I * u)‖ < 1 := by
    rw [norm_exp_I_mul]; exact Real.exp_lt_one_iff.2 (by linarith)
  set g : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp (Complex.I * z) ^ (n + 1) / ((n : ℂ) + 1) ^ 2
  set g' : ℕ → ℂ → ℂ := fun n z ↦
    Complex.I * (Complex.exp (Complex.I * z) ^ (n + 1) / ((n : ℂ) + 1))
  have hn : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n ↦ by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]; exact_mod_cast n.succ_ne_zero
  have hd : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have he : HasDerivAt (fun z ↦ Complex.exp (Complex.I * z))
        (Complex.exp (Complex.I * y) * Complex.I) y :=
      ((hasDerivAt_id' y).const_mul Complex.I).cexp.congr_deriv (by simp)
    have := (he.pow (n + 1)).div_const (((n : ℂ) + 1) ^ 2)
    refine this.congr_deriv ?_
    simp only [g']
    have := hn n
    push_cast
    field_simp
    ring
  have hb : ∀ n y, y ∈ t → ‖g' n y‖ ≤ Real.exp (-δ) ^ (n + 1) := by
    intro n y hy
    simp only [g', norm_mul, Complex.norm_I, one_mul, norm_div, norm_pow, norm_exp_I_mul]
    have h1 : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    have h2 : Real.exp (-y.im) ≤ Real.exp (-δ) := Real.exp_le_exp.2 (by
      have : δ < y.im := hy; linarith)
    calc Real.exp (-y.im) ^ (n + 1) / ‖(n : ℂ) + 1‖ ≤ Real.exp (-y.im) ^ (n + 1) / 1 := by
          gcongr
      _ ≤ Real.exp (-δ) ^ (n + 1) := by rw [div_one]; gcongr
  have hsum : Summable fun n : ℕ ↦ Real.exp (-δ) ^ (n + 1) :=
    ((summable_geometric_of_lt_one hq0 hq).mul_left (Real.exp (-δ))).congr fun n ↦ by ring
  have := hasDerivAt_tsum_of_isPreconnected hsum ht (convex_halfSpace_im_gt δ).isPreconnected
    hd hb hut (V210.summable_Li2 hw) hut
  refine this.congr_deriv ?_
  simp only [g']
  rw [tsum_mul_left, (Complex.hasSum_taylorSeries_neg_log' hw).tsum_eq]
  ring

/-- `Φ₁′(u) = −u − (i/2)·log(1 − e^{iu})`. -/
def Phi1' (u : ℂ) : ℂ := -u - Complex.I / 2 * Complex.log (1 - Complex.exp (Complex.I * u))

lemma hasDerivAt_Phi {u : ℂ} (hu : 0 < u.im) : HasDerivAt V210.Phi (Phi1' u) u := by
  have := ((hasDerivAt_pow 2 u).neg.div_const 2).add ((hasDerivAt_Li2_exp hu).div_const 2)
  convert this using 1
  · funext z; simp [V210.Phi]
  · simp [Phi1']; ring

lemma one_sub_mem_slitPlane {u : ℂ} (hu : 0 < u.im) :
    1 - Complex.exp (Complex.I * u) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h := Complex.re_le_norm (Complex.exp (Complex.I * u))
  rw [norm_exp_I_mul] at h
  have : Real.exp (-u.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [Complex.sub_re, Complex.one_re]; linarith

lemma hasDerivAt_Phi1' {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt Phi1' (-1 - Complex.exp (Complex.I * u) /
      (2 * (1 - Complex.exp (Complex.I * u)))) u := by
  have he : HasDerivAt (fun z ↦ Complex.exp (Complex.I * z))
      (Complex.exp (Complex.I * u) * Complex.I) u :=
    ((hasDerivAt_id' u).const_mul Complex.I).cexp.congr_deriv (by simp)
  have hl := (he.const_sub 1).clog (one_sub_mem_slitPlane hu)
  have := (hasDerivAt_id' u).neg.sub (hl.const_mul (Complex.I / 2))
  have h0 : 1 - Complex.exp (Complex.I * u) ≠ 0 := Complex.slitPlane_ne_zero
    (one_sub_mem_slitPlane hu)
  convert this using 1
  · funext z; simp [Phi1']
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma exp_I_iL : Complex.exp (Complex.I * (log goldenRatio * Complex.I)) = (rg : ℂ) := by
  have := exp_iL 0; simpa using this

lemma im_iL : 0 < ((log goldenRatio : ℂ) * Complex.I).im := by
  simp [Real.log_pos one_lt_goldenRatio]

/-! ### Lemma P187 (c) -/

/-- **Lemma P187 (c)** of v189.

[formalises: v189 Lemma P187 (c)]

Scope: `Φ₁(ũ) = −ũ²/2 + Li₂(e^{iũ})/2` (`V210.Phi`), `L = log φ`, `F(s, v) = Re Φ₁(v + iL) −
s·Im Φ₁(v + iL)` (`Fc`). For `|s| ≤ 1`: `F ≤ π²/20 − 0.14v²` for `|v| ≤ 1`, `F ≤ π²/20 − 0.24` for
`1 ≤ |v| ≤ 3`, `F ≤ π²/20 − v²/4` for `|v| ≥ 3`; and `Φ₁(iL) = π²/20`, `Φ₁′(iL) = 0`,
`Φ₁″(iL) = −(1 + φ/2)`, the derivatives as `HasDerivAt` of `Φ₁` and of the explicit
`Φ₁′(u) = −u − (i/2)·log(1 − e^{iu})` (`Phi1'`), valid for `Im u > 0`. The classical value
`Li₂(1/φ) = π²/10 − L²` is proved in `Dilog.lean`. -/
theorem lemmaP187_c {s : ℝ} (hs : |s| ≤ 1) :
    (∀ v : ℝ, |v| ≤ 1 → Fc s v ≤ π ^ 2 / 20 - 0.14 * v ^ 2) ∧
    (∀ v : ℝ, 1 ≤ |v| → |v| ≤ 3 → Fc s v ≤ π ^ 2 / 20 - 0.24) ∧
    (∀ v : ℝ, 3 ≤ |v| → Fc s v ≤ π ^ 2 / 20 - v ^ 2 / 4) ∧
    V210.Phi (log goldenRatio * Complex.I) = π ^ 2 / 20 ∧
    HasDerivAt V210.Phi 0 (log goldenRatio * Complex.I) ∧
    HasDerivAt Phi1' (-(1 + goldenRatio / 2)) (log goldenRatio * Complex.I) := by
  have hF := Fc_le hs
  have hI := abs_ImPhi_le
  have hc : ∀ v : ℝ, cos v = cos |v| := fun v ↦ (Real.cos_abs v).symm
  have hv2 : ∀ v : ℝ, v ^ 2 = |v| ^ 2 := fun v ↦ (sq_abs v).symm
  refine ⟨fun v hv ↦ ?_, fun v h1 h3 ↦ ?_, fun v h3 ↦ ?_, ?_, ?_, ?_⟩
  · have := case1 (abs_nonneg v) hv
    have h := (hI v).2
    have := gold_cube_le
    have : goldenRatio ^ 3 / 12 * |v| ^ 3 ≤ 0.354 * |v| ^ 3 :=
      mul_le_mul_of_nonneg_right gold_cube_le (by positivity)
    have := hF v; rw [hc v, hv2 v] at *; linarith
  · have hl := (hI v).1
    have hl' : 3 * log goldenRatio / 2 * |v| ≤ 0.722 * |v| :=
      mul_le_mul_of_nonneg_right three_L_le (abs_nonneg v)
    have hk := (hI v).2
    have hk' : goldenRatio ^ 3 / 12 * |v| ^ 3 ≤ 0.354 * |v| ^ 3 :=
      mul_le_mul_of_nonneg_right gold_cube_le (by positivity)
    have := hF v; rw [hc v, hv2 v] at this
    rcases le_total |v| 1.42 with h | h
    · have := case2 h1 h; linarith
    · have := case3 h h3; linarith
  · have hl := (hI v).1
    have hl' : 3 * log goldenRatio / 2 * |v| ≤ 0.722 * |v| :=
      mul_le_mul_of_nonneg_right three_L_le (abs_nonneg v)
    have := case4 h3
    have := hF v; rw [hc v, hv2 v] at *; linarith
  · obtain ⟨h1, h2⟩ := Phi_iL 0
    simp only [Complex.ofReal_zero, zero_add] at h1 h2
    rw [show (π : ℂ) ^ 2 / 20 = ((π ^ 2 / 20 : ℝ) : ℂ) by push_cast; ring]
    apply Complex.ext
    · rw [h1]
      have : C2 0 = Li2R rg := by simp [C2, Li2R]
      rw [this, Li2R_inv_gold, Complex.ofReal_re]; ring
    · rw [h2, ImPhi_zero, Complex.ofReal_im]
  · refine (hasDerivAt_Phi im_iL).congr_deriv ?_
    rw [Phi1', exp_I_iL]
    have : (1 : ℂ) - rg = ((rg ^ 2 : ℝ) : ℂ) := by rw [← one_sub_rg]; push_cast; ring
    rw [this, ← Complex.ofReal_log (by positivity), Real.log_pow, log_rg]
    push_cast; ring
  · refine (hasDerivAt_Phi1' im_iL).congr_deriv ?_
    rw [exp_I_iL]
    have : (1 : ℂ) - rg = ((rg ^ 2 : ℝ) : ℂ) := by rw [← one_sub_rg]; push_cast; ring
    rw [this]
    have hg : (goldenRatio : ℂ) = ((rg : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]; simp [rg]
    rw [hg]
    have : (rg : ℂ) ≠ 0 := by exact_mod_cast rg_pos.ne'
    push_cast
    field_simp
    ring

end MockTheta.V189
