module

public import MockTheta.N76FP299d
public import MockTheta.N75C1P255
import Mathlib.Tactic

/-!
# v230 Lemma P299 (a), analytic part: `f̃ = −A₀ − Φ⁽⁻¹⁾` on the strip `0 < Re û < 2π`

`Φ⁽⁻¹⁾(û) = −(û − π)²/2 + Li₂(e^{iû})/2` with the principal dilogarithm `Li2c` (analytic on
`ℂ ∖ [1, ∞)`; on the strip `e^{iû} ∉ [1, ∞)`), `A₀ = π²/20`, `f̃ = −A₀ − Φ⁽⁻¹⁾` (`n76_kk_F`).

* `f̃′ = (û − π) + (i/2)·log(1 − e^{iû})` (`n76_kk_hasDerivAt_F`),
  `f̃″ = 1 + e^{iû}/(2(1 − e^{iû}))` (`n76_kk_hasDerivAt_FD`);
* `f̃′(û) ≠ 0` on the strip for `û ≠ û^σ = π − i·log φ` (`n76_kk_FD_ne`): `f̃′ = 0` gives
  `1 − z = z²` for `z = e^{iû}`, so `z = 1/φ` (excluded on the strip) or `z = −φ`;
* `f̃(û^σ) = f̃′(û^σ) = 0`, `f̃″(û^σ) = 1 − 1/(2φ)` (`Li₂(−φ) = −π²/10 − log²φ`);
* `|f̃′| ≤ 7.2` on the closed rectangle `Ḡ̃` (`n76_kk_norm_FD_le`, the text's argument with
  `e^{−3.3} ≤ |1 − e^{iû}| ≤ e^{3.3}`);
* the disc lemma `n76_kk_ne_disc`: if `|f̃″ − f̃″(û^σ)| ≤ 0.32` on `|û − û^σ| ≤ 1.3`, then `û^σ`
  is the only zero of `f̃` there (Taylor's formula with two mean value bounds).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N75 Real

/-- `f̃(û) = −A₀ − Φ⁽⁻¹⁾(û) = −π²/20 + (û − π)²/2 − Li₂(e^{iû})/2` (principal `Li₂`). -/
def n76_kk_F (w : ℂ) : ℂ :=
  -((π : ℂ) ^ 2 / 20) + (w - π) ^ 2 / 2 - Li2c (cexp (I * w)) / 2

/-- `f̃′(û) = (û − π) + (i/2)·log(1 − e^{iû})`. -/
def n76_kk_FD (w : ℂ) : ℂ := (w - π) + I / 2 * Complex.log (1 - cexp (I * w))

/-- `f̃″(û) = 1 + e^{iû}/(2(1 − e^{iû}))`. -/
def n76_kk_F2 (w : ℂ) : ℂ := 1 + cexp (I * w) / (2 * (1 - cexp (I * w)))

/-- The conjugate saddle `û^σ = π − i·log φ`. -/
def n76_kk_u : ℂ := π - I * Real.log goldenRatio

/-- The strip `0 < Re û < 2π`. -/
def n76_kk_strip : Set ℂ := {w | 0 < w.re ∧ w.re < 2 * π}

/-- The closed rectangle `Ḡ̃ = [π − 2.45, π + 2.45] × [−3.2, 2.2]`. -/
def n76_kk_Gc : Set ℂ := {v | |v.re - π| ≤ 2.45 ∧ -3.2 ≤ v.im ∧ v.im ≤ 2.2}

lemma n76_kk_isOpen_strip : IsOpen n76_kk_strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma n76_kk_Gc_strip {v : ℂ} (hv : v ∈ n76_kk_Gc) : v ∈ n76_kk_strip := by
  have h := abs_le.1 hv.1
  have := Real.pi_gt_three
  exact ⟨by linarith, by linarith⟩

lemma n76_kk_Gt_Gc {v : ℂ} (hv : v ∈ n76_Gt) : v ∈ n76_kk_Gc :=
  ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩

lemma n76_kk_slit {w : ℂ} (hw : w ∈ n76_kk_strip) : 1 - cexp (I * w) ∈ slitPlane :=
  n76_slit_strip hw.1 hw.2

lemma n76_kk_hasDerivAt_F {w : ℂ} (hw : w ∈ n76_kk_strip) :
    HasDerivAt n76_kk_F (n76_kk_FD w) w := by
  have hz0 : cexp (I * w) ≠ 0 := Complex.exp_ne_zero _
  have hU : cexp (I * w) ∈ Uslit := n76_kk_slit hw
  have h1 : HasDerivAt (fun w : ℂ ↦ cexp (I * w)) (cexp (I * w) * I) w := by
    have := ((hasDerivAt_id w).const_mul I).cexp
    refine this.congr_deriv ?_; simp only [id]; ring
  have h2 := (hasDerivAt_Li2c hU).comp w h1
  have h3 : HasDerivAt (fun w : ℂ ↦ (w - π) ^ 2 / 2) (w - π) w := by
    have := (((hasDerivAt_id w).sub_const (π : ℂ)).pow 2).div_const 2
    refine this.congr_deriv ?_; simp only [id]; ring
  have h := ((hasDerivAt_const w (-((π : ℂ) ^ 2 / 20))).add h3).sub (h2.div_const 2)
  refine h.congr_deriv ?_
  rw [fL_eq hz0, n76_kk_FD]
  field_simp
  ring

lemma n76_kk_differentiableOn_F : DifferentiableOn ℂ n76_kk_F n76_kk_strip := fun _ hw ↦
  (n76_kk_hasDerivAt_F hw).differentiableAt.differentiableWithinAt

lemma n76_kk_hasDerivAt_FD {w : ℂ} (hw : w ∈ n76_kk_strip) :
    HasDerivAt n76_kk_FD (n76_kk_F2 w) w := by
  set z := cexp (I * w)
  have hs := n76_kk_slit hw
  have hw1 : 1 - z ≠ 0 := slitPlane_ne_zero hs
  have hin : HasDerivAt (fun w : ℂ ↦ 1 - cexp (I * w)) (-(z * I)) w := by
    have := (((hasDerivAt_id w).const_mul I).cexp).const_sub 1
    refine this.congr_deriv ?_; simp only [z, id]; ring
  have h := ((hasDerivAt_id w).sub_const (π : ℂ)).add ((hin.clog hs).const_mul (I / 2))
  refine h.congr_deriv ?_
  rw [n76_kk_F2]
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

/-! ### The saddle -/

lemma n76_kk_exp_u : cexp (I * n76_kk_u) = -(goldenRatio : ℂ) := by
  have e : I * n76_kk_u = (Real.log goldenRatio : ℂ) + (π : ℂ) * I := by
    simp only [n76_kk_u]; ring_nf; rw [I_sq]; ring
  rw [e, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    Real.exp_log goldenRatio_pos]
  ring

lemma n76_kk_u_re : n76_kk_u.re = π := by simp [n76_kk_u]

lemma n76_kk_u_im : n76_kk_u.im = -Real.log goldenRatio := by simp [n76_kk_u]

lemma n76_kk_u_strip : n76_kk_u ∈ n76_kk_strip := by
  rw [n76_kk_strip, mem_ofPred_eq, n76_kk_u_re]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩

lemma n76_kk_F_u : n76_kk_F n76_kk_u = 0 := by
  rw [n76_kk_F, n76_kk_exp_u, n75_c1_Li2c_neg_gold]
  simp only [n76_kk_u]
  ring_nf
  rw [I_sq]; ring

lemma n76_kk_one_add_gold : (1 : ℂ) + goldenRatio = (goldenRatio : ℂ) ^ 2 := by
  have := goldenRatio_sq
  rw [← ofReal_one, ← ofReal_add, ← ofReal_pow, this]; push_cast; ring

lemma n76_kk_FD_u : n76_kk_FD n76_kk_u = 0 := by
  rw [n76_kk_FD, n76_kk_exp_u, sub_neg_eq_add, n76_kk_one_add_gold, ← ofReal_pow,
    ← ofReal_log (by positivity), Real.log_pow]
  simp only [n76_kk_u]
  push_cast; ring

lemma n76_kk_F2_u : n76_kk_F2 n76_kk_u = 1 - 1 / (2 * (goldenRatio : ℂ)) := by
  have h0 : (goldenRatio : ℂ) ≠ 0 := ofReal_ne_zero.2 goldenRatio_ne_zero
  rw [n76_kk_F2, n76_kk_exp_u, sub_neg_eq_add, n76_kk_one_add_gold]
  field_simp
  ring

lemma n76_kk_c2_ge : 0.69 ≤ 1 - 1 / (2 * goldenRatio) := by
  have h : (1.618 : ℝ) ≤ goldenRatio := by
    rw [goldenRatio]
    have : (2.236 : ℝ) ≤ √5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have : 1 / (2 * goldenRatio) ≤ 1 / (2 * 1.618) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  norm_num at this ⊢; linarith

/-! ### `f̃′ ≠ 0` off `û^σ` -/

theorem n76_kk_FD_ne {w : ℂ} (hw : w ∈ n76_kk_strip) (hne : w ≠ n76_kk_u) :
    n76_kk_FD w ≠ 0 := by
  intro hz
  set q := cexp (I * w) with hq_def
  have hsl := n76_kk_slit hw
  have hL : Complex.log (1 - q) = 2 * I * (w - π) := by
    have hz' : (w - π) + I / 2 * Complex.log (1 - q) = 0 := hz
    linear_combination (-2 * I) * hz' + Complex.log (1 - q) * I_sq
  have hq : 1 - q = q ^ 2 := by
    have := congrArg cexp hL
    rw [Complex.exp_log (slitPlane_ne_zero hsl)] at this
    rw [this, show 2 * I * (w - π) = I * w + I * w + (-(2 * (π : ℂ))) * I by ring,
      Complex.exp_add, Complex.exp_add, show -(2 * (π : ℂ)) * I = -(2 * π * I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I]
    ring
  have hs5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hroot : 2 * q + 1 = (√5 : ℝ) ∨ 2 * q + 1 = -((√5 : ℝ) : ℂ) := by
    have : (2 * q + 1 - (√5 : ℝ)) * (2 * q + 1 + (√5 : ℝ)) = 0 := by
      linear_combination 4 * hq.symm - hs5
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hpi := Real.pi_gt_three
  obtain ⟨h0, h1⟩ := hw
  rcases hroot with h | h
  · -- `e^{iw}` is a positive real: `Re w ∈ 2πℤ`
    have hq' : q = (((√5 - 1) / 2 : ℝ) : ℂ) := by push_cast; linear_combination h / 2
    have him : q.im = 0 := by rw [hq']; simp
    have hre : 0 < q.re := by
      rw [hq']; simp only [ofReal_re]
      have : (1 : ℝ) < √5 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have him' : q.im = Real.exp (-w.im) * Real.sin w.re := by
      rw [hq_def, Complex.exp_im]; simp
    have hre' : q.re = Real.exp (-w.im) * Real.cos w.re := by
      rw [hq_def, Complex.exp_re]; simp
    rw [him'] at him
    have hs : Real.sin w.re = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact absurd h (Real.exp_pos _).ne'
      · exact h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    have hk1 : (0 : ℝ) < k := by nlinarith
    have hk2 : (k : ℝ) < 2 := by nlinarith
    have hk' : k = 1 := by
      have : (0 : ℤ) < k := by exact_mod_cast hk1
      have : k < (2 : ℤ) := by exact_mod_cast hk2
      omega
    rw [hre', ← hk, hk'] at hre
    simp only [Int.cast_one, one_mul, Real.cos_pi] at hre
    nlinarith [Real.exp_pos (-w.im)]
  · have hq' : q = cexp (I * n76_kk_u) := by
      rw [n76_kk_exp_u, goldenRatio]; push_cast; linear_combination h / 2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hq'
    have hre := congrArg Complex.im hk
    have him := congrArg Complex.re hk
    simp [n76_kk_u] at hre him
    have : w.re = π + 2 * π * k := by linarith
    have a : k < 1 := by
      have : (k : ℝ) < 1 := by nlinarith
      exact_mod_cast this
    have b : -1 < k := by
      have : (-1 : ℝ) < k := by nlinarith
      exact_mod_cast this
    have hk0 : k = 0 := by omega
    subst hk0
    apply hne
    apply Complex.ext
    · rw [n76_kk_u_re]; simp at this; linarith
    · rw [n76_kk_u_im]; linarith

/-! ### `|f̃′| ≤ 7.2` on `Ḡ̃` -/

lemma n76_kk_exp34 : 27 ≤ Real.exp 3.4 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : 20 ≤ Real.exp 3 := by
    rw [e]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
    nlinarith
  have h03 : 1.4 ≤ Real.exp 0.4 := by
    have := Real.add_one_le_exp (0.4 : ℝ); linarith
  have : Real.exp 3.4 = Real.exp 3 * Real.exp 0.4 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma n76_kk_exp32 : Real.exp 3.2 ≤ 26 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 3 ≤ 20.1 := by
    rw [e]
    have : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    nlinarith
  have h02 : Real.exp 0.2 ≤ 1.25 := by
    have := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have : Real.exp 3.2 = Real.exp 3 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 0.2]

lemma n76_kk_exp22 : 0.1 ≤ Real.exp (-2.2) := by
  have h : Real.exp 2.2 ≤ 10 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 2 ≤ 7.39 := by
      rw [e]; nlinarith [Real.exp_pos 1]
    have h02 : Real.exp 0.2 ≤ 1.25 := by
      have := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have : Real.exp 2.2 = Real.exp 2 * Real.exp 0.2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 0.2]
  rw [Real.exp_neg]
  rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- `0.06 ≤ |1 − e^{iû}|` on `Ḡ̃`. -/
lemma n76_kk_norm_ge {w : ℂ} (hw : w ∈ n76_kk_Gc) : 0.06 ≤ ‖1 - cexp (I * w)‖ := by
  obtain ⟨hre, hi0, hi1⟩ := hw
  set t := w.re - π
  have hz : cexp (I * w) = (Real.exp (-w.im) : ℂ) * (Real.cos w.re + Real.sin w.re * I) := by
    rw [show I * w = ((-w.im : ℝ) : ℂ) + (w.re : ℂ) * I by apply Complex.ext <;> simp,
      Complex.exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  have hR : (1 - cexp (I * w)).re = 1 - Real.exp (-w.im) * Real.cos w.re := by
    rw [hz, sub_re, one_re, re_ofReal_mul]; simp [Complex.cos_ofReal_re]
  have hI : (1 - cexp (I * w)).im = -(Real.exp (-w.im) * Real.sin w.re) := by
    rw [hz, sub_im, one_im, im_ofReal_mul]; simp [Complex.sin_ofReal_re]
  have hcos : Real.cos w.re = -Real.cos t := by
    rw [show w.re = t + π by simp [t]]; exact Real.cos_add_pi t
  have hsin : Real.sin w.re = -Real.sin t := by
    rw [show w.re = t + π by simp [t]]; exact Real.sin_add_pi t
  have he := Real.exp_pos (-w.im)
  rcases le_or_gt 0 (Real.cos t) with hc | hc
  · -- `Re(1 − z) ≥ 1`
    have : 1 ≤ (1 - cexp (I * w)).re := by
      rw [hR, hcos]; nlinarith
    exact le_trans (by linarith) (this.trans (Complex.re_le_norm _))
  · -- `|t| > π/2`
    have ht : π / 2 < |t| := by
      by_contra h; push Not at h
      have := Real.cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [(abs_le.1 h).1],
        by linarith [(abs_le.1 h).2]⟩
      linarith
    have hs : 0.6 ≤ |Real.sin t| := by
      have hpi := Real.pi_gt_d2
      have h1 : |Real.sin t| = Real.sin |t| := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
            (by linarith [abs_le.1 hre]))]
        · rw [abs_of_neg h0, show Real.sin t = -Real.sin (-t) by rw [Real.sin_neg, neg_neg],
            abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_le.1 hre]))]
      rw [h1, ← Real.sin_pi_sub]
      have ha : 0.69 ≤ π - |t| := by linarith
      have hb : π - |t| ≤ π / 2 := by linarith
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := 0.69) (y := π - |t|)
        (by linarith) hb ha
      have h2 := Real.sin_gt_sub_cube (x := 0.69) (by norm_num)
      norm_num at h2
      linarith
    have hexp : 0.1 ≤ Real.exp (-w.im) :=
      n76_kk_exp22.trans (Real.exp_le_exp.2 (by linarith))
    have : 0.06 ≤ |(1 - cexp (I * w)).im| := by
      rw [hI, hsin, abs_neg, mul_neg, abs_neg, abs_mul, abs_of_pos he]
      nlinarith
    exact this.trans (Complex.abs_im_le_norm _)

/-- `|1 − e^{iû}| ≤ 26` on `Ḡ̃`. -/
lemma n76_kk_norm_le {w : ℂ} (hw : w ∈ n76_kk_Gc) : ‖1 - cexp (I * w)‖ ≤ 26 := by
  have h1 := norm_sub_le (1 : ℂ) (cexp (I * w))
  rw [norm_one, Complex.norm_exp] at h1
  have : (I * w).re = -w.im := by simp
  rw [this] at h1
  have h2 : Real.exp (-w.im) ≤ Real.exp 3.2 := Real.exp_le_exp.2 (by linarith [hw.2.1])
  have := n76_kk_exp32
  have h25 : Real.exp 3.2 ≤ 25 := by
    -- `e^{3.2} = 24.53`
    have h := Real.exp_one_lt_d9
    have e : Real.exp 3.2 = Real.exp 1 ^ 3 * Real.exp 0.2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h3 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le h.le 3
    have h02 : Real.exp 0.2 ≤ 1.2215 := by
      have := Real.exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    rw [e]; nlinarith [Real.exp_pos 0.2, pow_pos (Real.exp_pos 1) 3]
  linarith

/-- `|log ζ| ≤ 4.7` for `e^{−3.4} ≤ |ζ| ≤ e^{3.4}`. -/
lemma n76_kk_norm_log_le {ζ : ℂ} (h0 : Real.exp (-3.4) ≤ ‖ζ‖) (h1 : ‖ζ‖ ≤ Real.exp 3.4) :
    ‖Complex.log ζ‖ ≤ 4.7 := by
  have hp : 0 < ‖ζ‖ := lt_of_lt_of_le (Real.exp_pos _) h0
  have hl : |Real.log ‖ζ‖| ≤ 3.4 := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (Real.exp_pos _) h0; rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log hp h1; rw [Real.log_exp] at this; linarith
  have ha : |arg ζ| ≤ π := abs_le.2 ⟨by linarith [neg_pi_lt_arg ζ], arg_le_pi ζ⟩
  have hn : ‖Complex.log ζ‖ ^ 2 ≤ 4.7 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, log_re, log_im]
    have := Real.pi_lt_d2
    have e1 : Real.log ‖ζ‖ * Real.log ‖ζ‖ ≤ 3.4 ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hl 2
    have e2 : arg ζ * arg ζ ≤ 3.15 ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hn

/-- **`|f̃′| ≤ 7.2` on `Ḡ̃`** (in fact `≤ 6.4`). -/
theorem n76_kk_norm_FD_le {w : ℂ} (hw : w ∈ n76_kk_Gc) : ‖n76_kk_FD w‖ ≤ 7.2 := by
  have hlo := n76_kk_norm_ge hw
  have hhi := n76_kk_norm_le hw
  have e33 := n76_kk_exp34
  have em : Real.exp (-3.4) ≤ 0.06 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hL := n76_kk_norm_log_le (ζ := 1 - cexp (I * w)) (em.trans hlo) (by linarith)
  have hu : ‖w - π‖ ≤ 4.04 := by
    have h1 : ‖w - π‖ ^ 2 ≤ 4.04 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
      have a := abs_le.1 hw.1
      have b := hw.2
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h1
  calc ‖n76_kk_FD w‖ ≤ ‖w - π‖ + ‖I / 2 * Complex.log (1 - cexp (I * w))‖ := norm_add_le _ _
    _ = ‖w - π‖ + ‖Complex.log (1 - cexp (I * w))‖ / 2 := by
        rw [norm_mul, norm_div, Complex.norm_I]; norm_num; ring
    _ ≤ 7.2 := by linarith

/-! ### The disc lemma -/

lemma n76_kk_ball_strip {w : ℂ} (hw : ‖w - n76_kk_u‖ ≤ 1.3) : w ∈ n76_kk_strip := by
  have h := (Complex.abs_re_le_norm (w - n76_kk_u)).trans hw
  rw [sub_re, n76_kk_u_re, abs_le] at h
  have := Real.pi_gt_three
  exact ⟨by linarith, by linarith⟩

/-- If `|f̃″(v) − f̃″(û^σ)| ≤ 0.32` for `|v − û^σ| ≤ 1.3`, then `f̃ ≠ 0` on
`0 < |û − û^σ| ≤ 1.3`. -/
theorem n76_kk_ne_disc
    (hK : ∀ v, ‖v - n76_kk_u‖ ≤ 1.3 → ‖n76_kk_F2 v - n76_kk_F2 n76_kk_u‖ ≤ 0.32)
    {w : ℂ} (hw : ‖w - n76_kk_u‖ ≤ 1.3) (hne : w ≠ n76_kk_u) : n76_kk_F w ≠ 0 := by
  set a := n76_kk_u
  set c := n76_kk_F2 a
  set D := closedBall a 1.3
  have hD : ∀ v ∈ D, v ∈ n76_kk_strip := fun v hv ↦ n76_kk_ball_strip (by
    rw [mem_closedBall, dist_eq_norm] at hv; exact hv)
  -- `g₁ = f̃′ − c(v − a)`, `g₁′ = f̃″ − c`
  set g1 := fun v ↦ n76_kk_FD v - c * (v - a)
  have hg1 : ∀ v ∈ D, HasDerivWithinAt g1 (n76_kk_F2 v - c) D v := fun v hv ↦ by
    have := (n76_kk_hasDerivAt_FD (hD v hv)).sub (((hasDerivAt_id v).sub_const a).const_mul c)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp
  have hb1 : ∀ v ∈ D, ‖n76_kk_F2 v - c‖ ≤ 0.32 := fun v hv ↦ hK v (by
    rw [mem_closedBall, dist_eq_norm] at hv; exact hv)
  have haD : a ∈ D := mem_closedBall_self (by norm_num)
  have hg1a : g1 a = 0 := by simp [g1, a, n76_kk_FD_u]
  have hG1 : ∀ v ∈ D, ‖g1 v‖ ≤ 0.32 * ‖v - a‖ := fun v hv ↦ by
    have := (convex_closedBall a 1.3).norm_image_sub_le_of_norm_hasDerivWithin_le hg1 hb1 haD hv
    rwa [hg1a, sub_zero] at this
  -- `g = f̃ − c(v − a)²/2` on the disc `|v − a| ≤ |w − a|`
  set r := ‖w - a‖
  have hr : r ≤ 1.3 := hw
  set D2 := closedBall a r
  have hD2 : D2 ⊆ D := closedBall_subset_closedBall hr
  set g := fun v ↦ n76_kk_F v - c * (v - a) ^ 2 / 2
  have hg : ∀ v ∈ D2, HasDerivWithinAt g (g1 v) D2 v := fun v hv ↦ by
    have h2 : HasDerivAt (fun v : ℂ ↦ c * (v - a) ^ 2 / 2) (c * (v - a)) v := by
      have := ((((hasDerivAt_id v).sub_const a).pow 2).const_mul c).div_const 2
      refine this.congr_deriv ?_; simp only [id]; ring
    exact ((n76_kk_hasDerivAt_F (hD v (hD2 hv))).sub h2).hasDerivWithinAt
  have hb : ∀ v ∈ D2, ‖g1 v‖ ≤ 0.32 * r := fun v hv ↦ by
    have := hG1 v (hD2 hv)
    rw [mem_closedBall, dist_eq_norm] at hv
    nlinarith [norm_nonneg (v - a)]
  have haD2 : a ∈ D2 := mem_closedBall_self (norm_nonneg _)
  have hwD2 : w ∈ D2 := by rw [mem_closedBall, dist_eq_norm]
  have hga : g a = 0 := by simp [g, a, n76_kk_F_u]
  have hG := (convex_closedBall a r).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb haD2 hwD2
  rw [hga, sub_zero] at hG
  intro h0
  have hgw : g w = -(c * (w - a) ^ 2 / 2) := by simp [g, h0]
  rw [hgw, norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_ofNat] at hG
  have hc : 0.69 ≤ ‖c‖ := by
    have e : c = ((1 - 1 / (2 * goldenRatio) : ℝ) : ℂ) := by
      simp only [c, a]; rw [n76_kk_F2_u]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact n76_kk_c2_ge.trans (le_abs_self _)
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : ‖c‖ * r ^ 2 / 2 ≤ 0.32 * r * r := hG
  nlinarith

end MockTheta.N76
