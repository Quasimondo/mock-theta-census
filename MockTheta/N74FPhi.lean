module

public import MockTheta.Z9C120
public import MockTheta.N74FV
public import MockTheta.N63FLemmaS
public import QSeries.Analytic.FaddeevProduct
public import QSeries.Analytic.QPochhammerZeros
import Mathlib.Tactic

/-!
# v118 Theorem 122, v120 Theorem 123: the bounds for `Φ_b` (Step 4 of both proofs)

Notation of v110 (`MockTheta.Z9Phi`): `Im x > 0`, `b = x^{1/2}`, `Φ_b = N/D` the product formula
(`z9_Phi`), and `t = −2πix`. In the variable `w = 2πby` we write `P(w) = Φ_b(w/(2πb))`
(`n74_f_P`). For `Re x > 0`, `|x| ≤ 2·Re x`, `|x| ≤ ¼`:

* `n74_f_P_eq_exp`: `P(w) = e^{Λ(w)}`, `Λ = fadInt x w (1/2)` (Faddeev's integral; the product
  formula `QSeries.Analytic.fad_product_upper`), for `|Im w| ≤ π` where `D ≠ 0`;
* `n74_f_P_shift`: `P(v − 2πi) = P(v)·(1 + Q̃^{1/2}e^{v/x})` where `D(v) ≠ 0` (the functional
  equation of `Φ_b` in the direction `i/b`);
* `n74_f_P_ray_le` (Step 4 (b) of v118): for `Re w ≥ 2`, `Im w ≥ 0`, `cos(arg x) ≥ 0.89`:
  `|P(w)| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|`, from the inversion relation
  (`MockTheta.Z9.z9_inversion`), the functional equation and Lemma F of v16 at
  `w₀ = −w + 2πiN`, `|Im w₀| ≤ π`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C

variable {x : ℂ}

/-- `P(w) = Φ_b(w/(2πb))`. -/
def n74_f_P (x w : ℂ) : ℂ := z9_Phi x (w / (2 * π * z9_b x))

/-- `D(w/(2πb))`. -/
def n74_f_D (x w : ℂ) : ℂ := z9_D x (w / (2 * π * z9_b x))

/-- `−Q̃^{1/2}e^{w/x}`, the argument of `D(w/(2πb))`. -/
def n74_f_aD (x w : ℂ) : ℂ := -cexp (-(π * I / x)) * cexp (w / x)

lemma n74_f_two_pi_b_ne (hx : 0 < x.im) : (2 : ℂ) * π * z9_b x ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) (z9_b_ne_zero hx)

lemma n74_f_N_eq (hx : 0 < x.im) (w : ℂ) : z9_N x (w / (2 * π * z9_b x)) = fadN x w := by
  rw [z9_N, fadN, z9_aN, z9_Q]
  congr 3
  field_simp [n74_f_two_pi_b_ne hx, z9_b_ne_zero hx]

lemma n74_f_D_eq (hx : 0 < x.im) (w : ℂ) : n74_f_D x w = fadD x w := by
  rw [n74_f_D, z9_D, fadD, z9_aD, z9_Qt]
  congr 3
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show (2 : ℂ) * π * (w / (2 * π * z9_b x)) = w / z9_b x by field_simp, div_div, ← sq, hb2]

lemma n74_f_fadD_eq (x w : ℂ) : fadD x w = qPochhammerInf (n74_f_aD x w) (z9_Qt x) := by
  rw [fadD, n74_f_aD, z9_Qt]

lemma n74_f_P_eq (hx : 0 < x.im) (w : ℂ) : n74_f_P x w = fadN x w / fadD x w := by
  rw [n74_f_P, z9_Phi, n74_f_N_eq hx, ← n74_f_D_eq hx, n74_f_D]

/-- `Re(1/x) > ½` in the cone `|x| ≤ 2·Re x`, `|x| ≤ ¼`. -/
lemma n74_f_half_lt_inv_re (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) :
    (1 / 2 : ℝ) < (x⁻¹).re := by
  have hn := norm_pos_iff.2 hx0
  rw [inv_re, Complex.normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **`Φ_b = e^{Λ}`** where `D ≠ 0`, `|Im w| ≤ π`. -/
lemma n74_f_P_eq_exp (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hw : |w.im| ≤ π) (hD : n74_f_D x w ≠ 0) :
    n74_f_P x w = cexp (fadInt x w (1 / 2)) := by
  have hx0 := z9_ne_zero hxi
  have hxr : 0 < x.re := n49_re_pos hx0 hcone
  have h := fad_product_upper (w := w) hxi hxr (c := 1 / 2) (by norm_num) (by norm_num)
    (n74_f_half_lt_inv_re hx0 hx4 hcone) (by nlinarith [Real.pi_pos])
  rw [n74_f_D_eq hxi] at hD
  rw [n74_f_P_eq hxi, ← h, mul_div_cancel_right₀ _ hD]

/-! ### The functional equation in the direction `i/b` -/

lemma n74_f_fadN_shift (x v : ℂ) : fadN x (v - 2 * π * I) = fadN x v := by
  rw [fadN, fadN, Complex.exp_sub, show (2 : ℂ) * π * I = 2 * π * I from rfl,
    Complex.exp_two_pi_mul_I, div_one]

lemma n74_f_aD_shift (v : ℂ) :
    n74_f_aD x (v - 2 * π * I) = n74_f_aD x v * z9_Qt x := by
  have e : cexp ((v - 2 * π * I) / x) = cexp (v / x) * cexp (-(2 * π * I / x)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [n74_f_aD, n74_f_aD, z9_Qt, e]
  ring_nf

lemma n74_f_fadD_shift (hx : 0 < x.im) (v : ℂ) :
    fadD x v = (1 - n74_f_aD x v) * fadD x (v - 2 * π * I) := by
  rw [n74_f_fadD_eq, n74_f_fadD_eq, n74_f_aD_shift,
    qPochhammerInf_eq_one_sub_mul_pow (z9_norm_Qt_lt_one hx) 0]
  simp [qPochhammer]

/-- **The functional equation**: `P(v − 2πi) = P(v)·(1 − aD(v))` where `D(v) ≠ 0`. -/
lemma n74_f_P_shift (hx : 0 < x.im) {v : ℂ} (hD : fadD x v ≠ 0) :
    n74_f_P x (v - 2 * π * I) = n74_f_P x v * (1 - n74_f_aD x v) := by
  have h := n74_f_fadD_shift hx v
  have h1 : 1 - n74_f_aD x v ≠ 0 := fun e ↦ hD (by rw [h, e, zero_mul])
  have h2 : fadD x (v - 2 * π * I) ≠ 0 := fun e ↦ hD (by rw [h, e, mul_zero])
  rw [n74_f_P_eq hx, n74_f_P_eq hx, n74_f_fadN_shift, h]
  field_simp

/-! ### Where `D ≠ 0` -/

lemma n74_f_cN_eq (hx : 0 < x.im) (w : ℂ) :
    z9_cN x (w / (2 * π * z9_b x)) = (w.re * x.re + w.im * x.im) / (2 * π * x.im) := by
  have hb := z9_b_ne_zero hx
  have hb2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [z9_cN, show w / (2 * π * z9_b x) / z9_b x = w / (2 * π * x) by
    rw [div_div, mul_assoc, ← sq, hb2]]
  have hn : 0 < normSq x := normSq_pos.2 hx0
  rw [div_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofNat]
  field_simp
  ring

/-- `D(w/(2πb)) ≠ 0` if `Re w·Re x + Im w·Im x < π·Im x`. -/
lemma n74_f_fadD_ne (hx : 0 < x.im) {w : ℂ} (h : w.re * x.re + w.im * x.im < π * x.im) :
    fadD x w ≠ 0 := by
  rw [← n74_f_D_eq hx, n74_f_D]
  refine z9_D_ne_zero hx ?_
  rw [n74_f_cN_eq hx, div_lt_iff₀ (by positivity)]
  linarith

lemma n74_f_norm_aD (x w : ℂ) :
    ‖n74_f_aD x w‖ = Real.exp (((w - π * I) / x).re) := by
  rw [n74_f_aD, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [← add_re]; congr 1; ring

lemma n74_f_div_re (x z : ℂ) : (z / x).re = (z.re * x.re + z.im * x.im) / ‖x‖ ^ 2 := by
  rw [div_re, ← Complex.normSq_eq_norm_sq]; ring

/-! ### Step 4 (b): the bound to the right of the poles -/

/-- Iterated functional equation. -/
lemma n74_f_P_iter (hx : 0 < x.im) {w₀ : ℂ}
    (hD : ∀ j : ℕ, fadD x (w₀ - 2 * π * I * j) ≠ 0) (k : ℕ) :
    n74_f_P x (w₀ - 2 * π * I * k) =
      n74_f_P x w₀ * ∏ j ∈ Finset.range k, (1 - n74_f_aD x (w₀ - 2 * π * I * j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← n74_f_P_shift hx (hD k)]
    congr 1; push_cast; ring

/-- `|K₀| ≤ |exp(π²/(6t))|` (`K₀` the constant of the inversion relation). -/
lemma n74_f_norm_K0_le (hx : 0 < x.im) :
    ‖z9_K0 x‖ ≤ ‖cexp ((π : ℂ) ^ 2 / (6 * (-2 * π * I * x)))‖ := by
  have hx0 := z9_ne_zero hx
  have hA := z9_Q_inf_ne_zero hx
  have hB : qPochhammerInf (z9_Qt x) (z9_Qt x) ≠ 0 := by
    have := z7_Pq_div hx
    rw [z9_Pq_eq hx, z9_Pqt_eq hx] at this
    intro h; rw [h, div_zero] at this
    refine (div_ne_zero (mul_ne_zero ?_ (exp_ne_zero _))
      (mul_ne_zero (z7_sqrt_ne hx0) (exp_ne_zero _))) this.symm
    rw [Complex.sqrt_I]
    refine mul_ne_zero (by simp) fun h1 ↦ ?_
    have := congrArg Complex.re h1; simp at this
  have hd := z7_Pq_div hx
  rw [z9_Pq_eq hx, z9_Pqt_eq hx] at hd
  have hBA : qPochhammerInf (z9_Qt x) (z9_Qt x) / qPochhammerInf (z9_Q x) (z9_Q x) =
      (Complex.sqrt x * cexp (2 * π * I * x / 24)) /
        (Complex.sqrt I * cexp (2 * π * I * (-1 / x) / 24)) := by
    rw [← inv_div, hd, inv_div]
  have hn1 : ‖(-I * x) ^ (1 / 2 : ℂ)‖ = ‖x‖ ^ (2⁻¹ : ℝ) := by
    rw [one_div, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, norm_cpow_inv_nat, norm_mul,
      norm_neg, Complex.norm_I, one_mul]; norm_num
  have hn2 : ‖Complex.sqrt x‖ = ‖x‖ ^ (2⁻¹ : ℝ) := by
    rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, norm_cpow_inv_nat]; norm_num
  have hn3 : ‖Complex.sqrt I‖ = 1 := by
    rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, norm_cpow_inv_nat,
      Complex.norm_I]; norm_num
  have hn4 : ‖cexp (2 * π * I * x / 24)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [div_ofNat_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat]
    nlinarith [Real.pi_pos]
  have hn5 : ‖cexp (2 * π * I * (-1 / x) / 24)‖⁻¹ =
      ‖cexp ((π : ℂ) ^ 2 / (6 * (-2 * π * I * x)))‖ := by
    rw [← norm_inv, ← Complex.exp_neg]
    congr 2
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hxp : 0 < ‖x‖ ^ (2⁻¹ : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _
  rw [z9_K0, mul_div_assoc, hBA, norm_mul, norm_div, norm_div, norm_mul, norm_mul, norm_one,
    hn1, hn2, hn3, one_mul, ← hn5]
  calc _ = ‖cexp (2 * π * I * x / 24)‖ * ‖cexp (2 * π * I * (-1 / x) / 24)‖⁻¹ := by
        field_simp
    _ ≤ 1 * ‖cexp (2 * π * I * (-1 / x) / 24)‖⁻¹ :=
        mul_le_mul_of_nonneg_right hn4 (inv_nonneg.2 (norm_nonneg _))
    _ = _ := one_mul _

lemma n74_f_norm_aD_le (hx : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcos : 0.89 * ‖x‖ ≤ x.re)
    {v : ℂ} (hre : v.re ≤ -2) (him : v.im ≤ π) : ‖n74_f_aD x v‖ ≤ 1 / 2 := by
  have hx0 := z9_ne_zero hx
  have hn := norm_pos_iff.2 hx0
  rw [n74_f_norm_aD, n74_f_div_re]
  have h1 : ((v - π * I).re * x.re + (v - π * I).im * x.im) / ‖x‖ ^ 2 ≤ -7 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero]
    have : (v.im - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
    nlinarith
  calc Real.exp _ ≤ Real.exp (-7) := Real.exp_le_exp.2 h1
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
      have := Real.add_one_le_exp 7; linarith

lemma n74_f_Li2_eq (w : ℂ) (hre : 2 ≤ w.re) :
    V210.Li2 (-cexp (-w)) = Li2c (-cexp (-w)) := by
  have h := n74_f_norm_neg_exp_neg_lt (show 0 < w.re by linarith)
  refine (Li2c_eq_Li2 h.le fun e ↦ ?_).symm
  rw [e, norm_one] at h; exact lt_irrefl _ h

/-- `|e^A| ≥ |e^B|·e^{−|A − B|}`. -/
lemma n74_f_norm_exp_ge (A B : ℂ) : ‖cexp B‖ * Real.exp (-‖A - B‖) ≤ ‖cexp A‖ := by
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have := (abs_le.1 ((abs_re_le_norm (A - B)))).1
  rw [sub_re] at this; linarith

/-- **Step 4 (b) of v118**: `|Φ_b(w/(2πb))| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|`
for `Re w ≥ 2`, `Im w ≥ 0`, uniformly for `|x| ≤ ¼`, `cos(arg x) ≥ 0.89`. -/
theorem n74_f_P_ray_le (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcos : 0.89 * ‖x‖ ≤ x.re)
    (harg : |arg x| ≤ π / 3) {w : ℂ} (hre : 2 ≤ w.re) (him : 0 ≤ w.im) :
    ‖n74_f_P x w‖ ≤ Real.exp (21 * π + 1) * Real.exp w.im *
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ := by
  have hx0 := z9_ne_zero hxi
  have hxn := norm_pos_iff.2 hx0
  have hcone : ‖x‖ ≤ 2 * x.re := by linarith
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
  by_cases hD : fadD x w = 0
  · rw [n74_f_P_eq hxi, hD, div_zero, norm_zero]; positivity
  -- the inversion relation
  set y := w / (2 * π * z9_b x) with hy
  have hDm : fadD x (-w) ≠ 0 := n74_f_fadD_ne hxi (by
    simp only [neg_re, neg_im]
    have : 0 ≤ w.im * x.im := mul_nonneg him hxi.le
    nlinarith)
  have hinv := z9_inversion hxi y
  have hy' : -y = (-w) / (2 * π * z9_b x) := by rw [hy]; ring
  have hDy : z9_D x y ≠ 0 := by rw [← n74_f_D, n74_f_D_eq hxi]; exact hD
  have hDy' : z9_D x (-y) ≠ 0 := by rw [hy', ← n74_f_D, n74_f_D_eq hxi]; exact hDm
  have hprod : n74_f_P x w * n74_f_P x (-w) = z9_K0 x * cexp (π * I * y ^ 2) := by
    rw [n74_f_P, n74_f_P, ← hy, ← hy', z9_Phi, z9_Phi, div_mul_div_comm,
      div_eq_iff (mul_ne_zero hDy hDy'), hinv]
  -- the shift to the strip
  set N : ℕ := ⌊(w.im + π) / (2 * π)⌋₊ with hN
  have hN1 : (N : ℝ) ≤ (w.im + π) / (2 * π) := Nat.floor_le (by positivity)
  have hN2 : (w.im + π) / (2 * π) < N + 1 := Nat.lt_floor_add_one _
  set w₀ := -w + 2 * π * I * N with hw₀
  have hw₀re : w₀.re = -w.re := by simp [hw₀]
  have hw₀im : w₀.im = 2 * π * N - w.im := by simp [hw₀]; ring
  have hw₀1 : w₀.im ≤ π := by
    rw [hw₀im]; rw [le_div_iff₀ (by positivity)] at hN1; linarith
  have hw₀2 : -π < w₀.im := by
    rw [hw₀im]; rw [div_lt_iff₀ (by positivity)] at hN2; linarith
  have hDj : ∀ j : ℕ, fadD x (w₀ - 2 * π * I * j) ≠ 0 := fun j ↦ n74_f_fadD_ne hxi (by
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
      hw₀re]
    have : (w₀.im - 2 * π * j) * x.im ≤ π * x.im :=
      mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) j; nlinarith) hxi.le
    nlinarith)
  have hiter := n74_f_P_iter hxi hDj N
  have hmw : w₀ - 2 * π * I * N = -w := by rw [hw₀]; ring
  rw [hmw] at hiter
  have hprodN : (1 / 2 : ℝ) ^ N ≤
      ‖∏ j ∈ Finset.range N, (1 - n74_f_aD x (w₀ - 2 * π * I * j))‖ := by
    have e : ∏ _j ∈ Finset.range N, (1 / 2 : ℝ) = (1 / 2) ^ N := by simp
    rw [norm_prod, ← e]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
    have hb := n74_f_norm_aD_le hxi hx4 hcos (v := w₀ - 2 * π * I * j)
      (by simp [hw₀re]; linarith) (by
        simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
          im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
          zero_add]
        have := Nat.cast_nonneg (α := ℝ) j; nlinarith)
    have := norm_sub_norm_le (1 : ℂ) (n74_f_aD x (w₀ - 2 * π * I * j))
    rw [norm_one] at this; linarith
  -- Lemma F at `w₀`
  have hP0 := n74_f_P_eq_exp hxi hx4 hcone (w := w₀) (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
    (by rw [n74_f_D_eq hxi]; simpa using hDj 0)
  have hF := n49_lemmaF hx0 hx4 harg (w := w₀) (by rw [hw₀re]; linarith)
    (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
  have hexp0 : cexp w₀ = cexp (-w) := by
    rw [hw₀, Complex.exp_add, show (2 : ℂ) * π * I * N = N * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp0, n74_f_Li2_eq w hre] at hF
  set L := Li2c (-cexp (-w))
  have hF' : ‖fadInt x w₀ (1 / 2) - (-L / t)‖ ≤ 21 * π := by
    refine le_trans (le_of_eq ?_) (hF.trans ?_)
    · congr 1; rw [ht]; ring
    · have : Real.exp (w₀.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hw₀re]; linarith)
      nlinarith
  have hlow : ‖cexp (-L / t)‖ * Real.exp (-(21 * π)) ≤ ‖n74_f_P x w₀‖ := by
    rw [hP0]
    refine le_trans ?_ (n74_f_norm_exp_ge _ (-L / t))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
  -- assemble
  have hPm : 0 < ‖n74_f_P x (-w)‖ := by
    rw [hiter]
    refine lt_of_lt_of_le ?_ (norm_mul _ _).symm.le
    refine mul_pos (lt_of_lt_of_le (mul_pos (norm_pos_iff.2 (exp_ne_zero _)) (Real.exp_pos _))
      hlow) (lt_of_lt_of_le (by positivity) hprodN)
  have hK := n74_f_norm_K0_le hxi
  have hgauss : π * I * y ^ 2 = w ^ 2 / (2 * t) := by
    rw [hy, ht, div_pow, mul_pow, mul_pow, z9_b_sq hxi]
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hmain : ‖n74_f_P x w‖ * ‖n74_f_P x (-w)‖ ≤
      ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ := by
    rw [← norm_mul, hprod, norm_mul, hgauss]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hlowPm : ‖cexp (-L / t)‖ * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N ≤
      ‖n74_f_P x (-w)‖ := by
    rw [hiter, norm_mul]
    exact mul_le_mul hlow hprodN (by positivity) (norm_nonneg _)
  have hcomb : ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ =
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖ * ‖cexp (-L / t)‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; field_simp; ring
  have h2N : (2 : ℝ) ^ N ≤ Real.exp (1 + w.im) := by
    calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N :=
          pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) N
      _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (1 + w.im) := Real.exp_le_exp.2 (by
          rw [le_div_iff₀ (by positivity)] at hN1
          have := Real.pi_gt_three
          nlinarith)
  set E := ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖
  set M := ‖cexp (-L / t)‖
  have hM : 0 < M := norm_pos_iff.2 (exp_ne_zero _)
  have key : ‖n74_f_P x w‖ * (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) ≤ E * M :=
    (mul_le_mul_of_nonneg_left hlowPm (norm_nonneg _)).trans (hmain.trans (le_of_eq hcomb))
  have hpos : 0 < M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N := by positivity
  have h3 : ‖n74_f_P x w‖ ≤ E * M / (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) := by
    rw [le_div_iff₀ hpos]; exact key
  have e4 : E * M / (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) =
      Real.exp (21 * π) * 2 ^ N * E := by
    rw [Real.exp_neg, one_div, inv_pow]
    field_simp
  rw [e4] at h3
  calc ‖n74_f_P x w‖ ≤ Real.exp (21 * π) * 2 ^ N * E := h3
    _ ≤ Real.exp (21 * π) * Real.exp (1 + w.im) * E := by gcongr
    _ = Real.exp (21 * π + 1) * Real.exp w.im * E := by
      rw [Real.exp_add, Real.exp_add]; ring

/-! ### Step 4 (a): Lemma S on the line `Im w = 2π/3` -/

lemma n74_f_cos_two_pi_three : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

lemma n74_f_sin_two_pi_three : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma n74_f_line_re (r : ℝ) : (n74_f_ws + r).re = r := by simp [n74_f_ws_re]

lemma n74_f_line_im (r : ℝ) : (n74_f_ws + r).im = 2 * π / 3 := by simp [n74_f_ws_im]

/-- `|e^w/(1 + e^w)| ≤ 2` on the line `Im w = 2π/3`. -/
lemma n74_f_norm_L0_line (r : ℝ) : ‖n63_f_L0 (n74_f_ws + r)‖ ≤ 2 := by
  set w := n74_f_ws + (r : ℂ)
  have hre : (cexp w).re = -(Real.exp r / 2) := by
    rw [Complex.exp_re, n74_f_line_re, n74_f_line_im, n74_f_cos_two_pi_three]; ring
  have him : (cexp w).im = Real.exp r * (√3 / 2) := by
    rw [Complex.exp_im, n74_f_line_re, n74_f_line_im, n74_f_sin_two_pi_three]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn1 : ‖1 + cexp w‖ ^ 2 = 1 - Real.exp r + Real.exp r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, one_re, one_im, hre,
      him]
    nlinarith
  have hn2 : ‖cexp w‖ = Real.exp r := by rw [Complex.norm_exp, n74_f_line_re]
  have hpos : 0 < ‖1 + cexp w‖ := by
    have : 0 < 1 - Real.exp r + Real.exp r ^ 2 := by nlinarith [sq_nonneg (Real.exp r - 1)]
    rw [← hn1] at this
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
  rw [n63_f_L0, norm_div, norm_neg, hn2, div_le_iff₀ hpos]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hn1]
  nlinarith [sq_nonneg (Real.exp r), sq_nonneg (3 * Real.exp r - 2)]

/-- **Step 4 (a) of v118**: on the line `Im w = 2π/3`, `|Λ(w) + Li₂(−e^w)/t| ≤ C|t|`
uniformly (Lemma S of v16 with `K = 2`, `ε₁ = π/3`). -/
theorem n74_f_fad_line : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
    ∀ r : ℝ, ‖fadInt x (n74_f_ws + r) (1 / 2) + Li2c (-cexp (n74_f_ws + r)) / (-2 * π * I * x)‖ ≤
      C * ‖-2 * π * I * x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₀, hC₀, hS⟩ := n63_f_lemmaS (K := 2) le_rfl (ε := π / 3) (by positivity)
  refine ⟨C₀ * (π / 2) ^ 2 + ‖n63_b_coef 1‖ * 2, by positivity,
    fun x hx0 hx4 harg r ↦ ?_⟩
  set t : ℂ := -2 * π * I * x with ht
  have htn : ‖t‖ = 2 * π * ‖x‖ := by
    rw [ht]; simp [abs_of_pos hpi]
  have ht2 : ‖t‖ ≤ π / 2 := by rw [htn]; nlinarith
  have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
  set w := n74_f_ws + (r : ℂ)
  have hw : |w.im| ≤ π - π / 3 := by
    rw [n74_f_line_im, abs_of_pos (by positivity)]; linarith
  have h := hS x hx0 hx4 harg w hw
  have hc0 : n63_b_coef 0 = 1 := by simp [n63_b_coef]
  have hSe : n63_f_S 2 t w = Li2c (-cexp w) / t + n63_b_coef 1 * t * n63_f_L0 w := by
    simp only [n63_f_S, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0,
      n63_f_Li_zero, mul_zero, pow_zero, one_mul]
    rw [show (1 : ℕ) = 0 + 1 from rfl, n63_f_Li_succ]
    simp only [mul_zero, iteratedDeriv_zero, zero_add]
    field_simp
    ring
  rw [hSe] at h
  have e : fadInt x w (1 / 2) + Li2c (-cexp w) / t =
      -(-fadInt x w (1 / 2) - (Li2c (-cexp w) / t + n63_b_coef 1 * t * n63_f_L0 w)) -
        n63_b_coef 1 * t * n63_f_L0 w := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]
  have hL := n74_f_norm_L0_line r
  have h3 : ‖t‖ ^ (2 * 2 - 1) ≤ (π / 2) ^ 2 * ‖t‖ := by
    rw [show 2 * 2 - 1 = 2 + 1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht2 2) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left h3 hC₀.le
  have := mul_le_mul_of_nonneg_left hL (mul_nonneg (norm_nonneg (n63_b_coef 1)) (norm_nonneg t))
  nlinarith [norm_nonneg t]

end MockTheta.N74
