module

public import MockTheta.N51DecV
public import MockTheta.N51DecHalf
public import MockTheta.N51DecShift
public import MockTheta.N49B
public import QSeries.Analytic.LaplaceAmp
import Mathlib.Tactic

/-!
# v19 Theorem 7 at real `x`: the decaying state integral of the z-family

Real `x > 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u` the state integral along
`L = e^{−iδ}ℝ`. For `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`, `w₁ = Log W = r₁ + iη₁`,
`V = n51_dV a`:

* `n51_dec_ident`: at `y = w/(2πb)`, `|Im w| < π`, the integrand of `I(κb + a/b)` is
  `e^{κw}·e^{Q(w)/t}·e^{−Λ(w)}`, `Q(w) = −w²/2 − 2πiaw`, `Λ = fadInt x · (1/2)`;
* `n51_dec_gen`: for `0 ≤ κ ≤ 1`, `I(κb + a/b) = e^{κw₁}·M(x)·(1 + O(x))`: the contour shift
  `n51_ds_shift` to the line `Im w = η₁`, the change of variables `w = w₁ + s`, and Laplace's
  method with amplitude `e^{κ(w₁ + s)}` (`laplace_amp_rel`) with (L1) `n51_dv_L1`, (Taylor)
  `n51_dv_taylor` and (L2) from Lemma B (i), (ii);
* `n51_dec_thm7` (`κ = 0`) and `n51_dec_thm7_exp` (`κ = 1`, the factor `e^w` of v26 §2);
* `n51_dec_thm6`: the decaying half of Theorem 6 (`a = ½`, `W = e^{−2πi/3}`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.Z9 QSeries.Analytic

/-- The main term `M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`. -/
def n51_dM (a : ℝ) (W : ℂ) (x : ℝ) : ℂ :=
  1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))

/-- **The integrand on the strip**: `F(w/(2πb)) = e^{κw}·e^{Q(w)/t}·e^{−Λ(w)}`. -/
lemma n51_dec_ident {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (a κ : ℝ) {w : ℂ} (hw : |w.im| < π) :
    n51_dF x ((κ * Real.sqrt x + a / Real.sqrt x : ℝ) : ℂ) (w / (2 * π * Real.sqrt x)) =
      cexp (κ * w) * (cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
        cexp (-fadInt x w (1 / 2))) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_real hx
  have hxinv : 0 < ((x : ℂ)⁻¹).re := by rw [← ofReal_inv, ofReal_re]; positivity
  obtain ⟨hc, hc1, hcx⟩ := n29_c_valid hxinv
  have h12 : (1 / 2 : ℝ) < ((x : ℂ)⁻¹).re := by
    rw [← ofReal_inv, ofReal_re]
    rw [lt_inv_comm₀ (by norm_num) hx]; linarith
  have hg := n49_good hx' hw
  rw [hb] at hg
  unfold n51_dF
  rw [n34_e_Psi_indep hx' hc hc1 hcx (by norm_num) (by norm_num) h12 hg, ← hb,
    n49_Psi_strip hx' hw]
  have hs := Real.sqrt_pos.2 hx
  have hsq : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by
    rw [← ofReal_pow, Real.sq_sqrt hx.le]
  have hsc : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hE : -(π * I * (w / (2 * π * z9_b x)) ^ 2) +
      2 * π * ((κ * Real.sqrt x + a / Real.sqrt x : ℝ) : ℂ) * (w / (2 * π * z9_b x)) =
      κ * w + (-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x) := by
    rw [hb, ← hsq]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hE, Complex.exp_add]
  ring

lemma n51_dec_norm_t {x : ℝ} (hx : 0 < x) : ‖(-2 * π * I * x : ℂ)‖ = 2 * π * x := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le,
    Complex.norm_ofNat]; ring

lemma n51_dec_u {x : ℝ} (hx : 0 < x) :
    (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x)) = I := by
  rw [n51_dec_norm_t hx]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [div_eq_iff (by simp [hpi, hxc, I_ne_zero])]
  push_cast
  ring_nf
  rw [I_sq]; ring

set_option maxHeartbeats 2000000 in -- the assembly of the Laplace hypotheses is long
/-- **The decaying integral with the factor `e^{κw}`**, `0 ≤ κ ≤ 1`, at real `x`. -/
theorem n51_dec_gen {a κ : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (κ * z9_b x + a / z9_b x) - cexp (κ * Complex.log W) * n51_dM a W x‖ ≤
        C * x * ‖cexp (κ * Complex.log W) * n51_dM a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨c, hc, hL1⟩ := n51_dv_L1 ha0 ha1 hW hWi
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_dv_taylor ha0 ha1 hW hWi
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  obtain ⟨C₂, hC₂, hB2⟩ := n49_lemmaB_ii_cone (ε := π + η) (by linarith)
  set g0 : ℂ := cexp (κ * w₁) with hg0
  have hg0p : 0 < ‖g0‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  set r' : ℝ := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  set C : ℝ := (‖g0‖ + 1) * (Real.exp (63 * π) + Real.exp r' * C₂ + 1) with hCdef
  have hC1 : 1 ≤ C := by
    have : 1 ≤ Real.exp (63 * π) + Real.exp r' * C₂ + 1 := by
      have := Real.exp_pos (63 * π); have := Real.exp_pos r'; nlinarith
    nlinarith
  have hE1 := Real.exp_pos (63 * π)
  have hE2 := Real.exp_pos r'
  have hX1 : 1 ≤ Real.exp (63 * π) + Real.exp r' * C₂ + 1 := by nlinarith
  have hX2 : Real.exp (63 * π) ≤ Real.exp (63 * π) + Real.exp r' * C₂ + 1 := by nlinarith
  have hX3 : Real.exp r' * C₂ ≤ Real.exp (63 * π) + Real.exp r' * C₂ + 1 := by nlinarith
  have hn0 := norm_nonneg g0
  have hCg0 : ‖g0‖ ≤ C := by simp only [C]; nlinarith
  have hCg2 : ‖g0‖ * Real.exp (63 * π) ≤ C := by simp only [C]; nlinarith
  have hCg3 : ‖g0‖ * (Real.exp r' * C₂) ≤ C := by simp only [C]; nlinarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := c) (r := r') (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := ‖g0‖) (G1 := ‖g0‖) (L := ‖g0‖) (A := ‖A2‖) (γ := ‖g0‖) hc hr'0 hC₄
    (norm_nonneg _) (by linarith) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_pos_iff.2 hA2ne) hg0p
  set D : ℝ := -(2 * η + 2 * π * a)
  have hD : 0 < D := by simp only [D]; linarith
  refine ⟨K * (2 * π), min (1 / 4) (min (T₀ / (2 * π)) (D / (4 * π))),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun x hx hx₁ ↦ ?_⟩
  have hx4 : x ≤ 1 / 4 := hx₁.trans (min_le_left _ _)
  have hxT : x ≤ T₀ / (2 * π) := hx₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxD : x ≤ D / (4 * π) := hx₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  set b := Real.sqrt x with hbdef
  have hb0 : 0 < b := Real.sqrt_pos.2 hx
  have hbb : b * b = x := Real.mul_self_sqrt hx.le
  have hzb : z9_b (x : ℂ) = b := n29_b_real hx
  set u : ℝ := κ * b + a / b with hu
  set h : ℝ := η / (2 * π * b) with hh
  -- the contour shift
  have hh1 : -(1 / (2 * b)) < h := by
    simp only [h]; rw [neg_lt, ← neg_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hh0 : h < 0 := div_neg_of_neg_of_pos hηn (by positivity)
  have hu0 : 0 < u := by simp only [u]; positivity
  have hhu : 0 < h + u := by
    have e : h + u = (η + 2 * π * a) / (2 * π * b) + κ * b := by
      simp only [h, u]; field_simp; ring
    rw [e]; have : 0 < (η + 2 * π * a) / (2 * π * b) := div_pos (by linarith) (by positivity)
    positivity
  have h2hu : 2 * h + u < 0 := by
    have e : 2 * h + u = (2 * π * κ * x - D) / (2 * π * b) := by
      simp only [h, u, D]; rw [← hbb]; field_simp; ring
    rw [e]; apply div_neg_of_neg_of_pos _ (by positivity)
    have : 2 * π * κ * x ≤ 2 * π * x := by
      have := mul_le_mul_of_nonneg_left hκ1 (by positivity : (0 : ℝ) ≤ 2 * π * x); linarith
    have : 2 * π * x ≤ D / 2 := by rw [le_div_iff₀ (by positivity)] at hxD; linarith
    linarith
  obtain ⟨hGi, hshift⟩ := n51_ds_shift hx hx4 hδ hδ2 hh1 hh0 hu0 hhu h2hu
  have hFI : n29_FI δ x (κ * z9_b x + a / z9_b x) = n29_FI δ x (u : ℂ) := by
    rw [hzb]; congr 1; simp only [u]; push_cast; ring
  -- the change of variables `s' = (r₁ + s)/(2πb)`
  set k : ℝ := 1 / (2 * π * b) with hk
  have hk0 : 0 < k := by positivity
  set r₁ := w₁.re
  set G : ℝ → ℂ := fun s' ↦ n51_dF x u (s' + h * I) with hG
  set f : ℝ → ℂ := fun s ↦ n51_dF x u ((w₁ + s) / (2 * π * b)) with hf
  have hfG : ∀ s : ℝ, f s = G (k * (r₁ + s)) := by
    intro s
    simp only [f, G]
    congr 1
    have hw : w₁ = r₁ + η * I := by
      rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
    rw [hw]
    have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    simp only [k, h]; push_cast; field_simp; ring
  have hfi : Integrable f := by
    have := (hGi.comp_mul_left' hk0.ne').comp_add_left r₁
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s', G s' = k * ∫ s, f s := by
    have h1 : ∫ s, f s = ∫ s, G (k * s) := by
      simp_rw [hfG]
      exact integral_add_left_eq_self (fun s ↦ G (k * s)) r₁
    rw [h1, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hk0), Complex.real_smul,
      ← mul_assoc]
    have : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    push_cast; field_simp
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by
    simp only [t]; simp [hpi.ne', hx.ne', I_ne_zero]
  have hnt : ‖t‖ = 2 * π * x := n51_dec_norm_t hx
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  set g : ℝ → ℂ := fun s ↦ cexp (κ * (w₁ + s)) with hgdef
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s = g s * (cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
      cexp (-fadInt x (w₁ + s) (1 / 2))) := fun s ↦ n51_dec_ident hx hx4 a κ (hstrip s)
  have hVe : ∀ s : ℝ, cexp (V s / t) =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (Li2c (-cexp (w₁ + s)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hgn : ∀ s : ℝ, ‖g s‖ = ‖g0‖ * Real.exp (κ * s) := by
    intro s
    simp only [g, g0, mul_add, Complex.exp_add, norm_mul]
    rw [show (κ : ℂ) * s = ((κ * s : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hgle : ∀ s : ℝ, ‖g s‖ ≤ ‖g0‖ * Real.exp |s| := by
    intro s; rw [hgn]; gcongr
    calc κ * s ≤ κ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hκ0
      _ ≤ |s| := by nlinarith [abs_nonneg s]
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hx0 : (x : ℂ) ≠ 0 := hxc
  have hxn : ‖(x : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; exact hx4
  have hcone : ‖(x : ℂ)‖ ≤ 2 * (x : ℂ).re := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le, ofReal_re]; linarith
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hEx : ∀ s : ℝ, Real.exp |s| ≤ Real.exp (C * |s|) := fun s ↦
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg s])
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 g0 (κ * g0) V f g hA2ne le_rfl le_rfl
    le_rfl le_rfl (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hκ1)
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    (by simp only [g]; fun_prop)
    hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s (hs.trans (min_le_left _ _)))
    (fun s ↦ by
      rw [n51_dec_u hx, mul_I_re, sub_im]
      have := hL1 s
      simp only [V]; linarith)
    (fun s hs ↦ by
      have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
      have e : g s - g0 - κ * g0 * s = g0 * (((Real.exp (κ * s) - 1 - κ * s : ℝ)) : ℂ) := by
        simp only [g, g0, mul_add, Complex.exp_add]; push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hks : |κ * s| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hκ0]; nlinarith [abs_nonneg s]
      have h1 := Real.abs_exp_sub_one_sub_id_le hks
      have h2 : (κ * s) ^ 2 ≤ s ^ 2 := by
        have hk2 : κ ^ 2 ≤ 1 := by nlinarith
        rw [mul_pow]; nlinarith [sq_nonneg s]
      gcongr; linarith)
    (fun s ↦ by
      exact (hgle s).trans (mul_le_mul hCg0 (hEx s) (by positivity) (by positivity)))
    (fun s ↦ by
      rw [hfe, norm_mul, norm_mul, hVe, norm_mul]
      have hB := n49_lemmaB_i_cone hx0 hxn hcone (w := w₁ + s) (hstrip s).le
      calc ‖g s‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2))‖)
          ≤ (‖g0‖ * Real.exp |s|) * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) /
            t)‖ * (Real.exp (63 * π) * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖)) := by
            gcongr; exact hgle s
        _ = (‖g0‖ * Real.exp (63 * π)) * Real.exp |s| *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * Real.exp (C * |s|) * (‖cexp ((-((w₁ + s) ^ 2 / 2) -
            2 * π * I * a * (w₁ + s)) / t)‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul hCg2 (hEx s) (by positivity)
              (by positivity)) (by positivity))
    (fun s hs ↦ by
      have hsr : |s| ≤ r' := hs
      rw [hfe, hVe]
      have e : g s * (cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
          cexp (-fadInt x (w₁ + s) (1 / 2))) -
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t) * g s =
          g s * cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)) := by ring
      rw [e]
      have hB := hB2 x hx0 hxn hcone (w₁ + s) (by
        rw [add_im, ofReal_im, add_zero, log_im, abs_of_neg hηn]; linarith)
      have hge : ‖g s‖ ≤ ‖g0‖ * Real.exp r' :=
        (hgle s).trans (by gcongr)
      calc ‖g s * cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t))‖
          = ‖g s‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (‖g0‖ * Real.exp r') *
            ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (C₂ * ‖t‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = (‖g0‖ * (Real.exp r' * C₂)) * ‖t‖ *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg3 (norm_nonneg _))
              (by positivity)
        _ = C * ‖t‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
              cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by congr 1; exact (norm_mul _ _).symm)
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    simp only [A2, t]; field_simp
  rw [hroot] at hmain
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n51_dM a W x = (k : ℂ) * M' := by
    simp only [n51_dM, M', k, hzb, t]; push_cast; ring
  rw [hFI, hshift, hint, hM]
  have e : (k : ℂ) * (∫ s, f s) - g0 * ((k : ℂ) * M') =
      (k : ℂ) * ((∫ s, f s) - M' * g0) := by
    ring
  have e2 : g0 * ((k : ℂ) * M') = (k : ℂ) * (M' * g0) := by ring
  rw [e, e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  calc k * ‖(∫ s, f s) - M' * g0‖ ≤ k * (K * ‖t‖ * ‖M' * g0‖) := by gcongr
    _ = K * (2 * π) * x * (k * ‖M' * g0‖) := by rw [hnt]; ring

/-- **v19 Theorem 7 at real `x`.** Let `0 < a < 1`, `W` a root of `W² + W = e^{−2πia}` with
`Im W < 0`, `w₁ = Log W`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`, `0 < δ < π/2`. For real `x > 0`
let `b = √x`, `t = −2πix` and `I(u)` the state integral along `L = e^{−iδ}ℝ` (`n29_FI δ x u`).
Then there are `C`, `x₁ > 0` with, for `0 < x ≤ x₁`,
`|I(a/b) − M(x)| ≤ C·x·|M(x)|`, `M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`
(principal root), that is `I(a/b) = M(x)·(1 + O(t))`.

Scope: real `x > 0` only (the text has `0 ≤ arg x ≤ ε(a)`, and `60°` by v26 §3); `x → 0`
along the positive axis, constants depending on `a`, `W`, `δ`. `Li₂ = V189.Li2c` (principal).
Proof as in v19 §4: the contour `L` is turned about its point at height `η₁/(2πb)` onto the
horizontal line `Im w = η₁` (`n51_ds_shift`, decay in both sectors from the wedge bounds and
Lemma B (i)), then Laplace's method (`laplace_amp_rel`, the formal Lemma L) with (L1)
`n51_dv_L1` and (L2) from Lemma B (i), (ii). The version with the factor `e^w`
(`u = b + a/b`, v26 §2) is `n51_dec_thm7_exp`.
[formalises: v19 Theorem 7 (at real x)] -/
theorem n51_dec_thm7 {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (a / z9_b x) - 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_gen ha0 ha1 hW hWi le_rfl zero_le_one hδ hδ2
  refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have := h x hx hxx
  simp only [ofReal_zero, zero_mul, zero_add, Complex.exp_zero, one_mul] at this
  exact this

/-- **Theorem 7 with the factor `e^w`** (v26 §2): `I(b + a/b) = W·M(x)·(1 + O(x))` at real `x`,
with `M(x)` as in `n51_dec_thm7`. -/
theorem n51_dec_thm7_exp {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (z9_b x + a / z9_b x) - W * n51_dM a W x‖ ≤ C * x * ‖W * n51_dM a W x‖ := by
  obtain ⟨C, x₁, hx₁, h⟩ := n51_dec_gen ha0 ha1 hW hWi zero_le_one le_rfl hδ hδ2
  refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
  have := h x hx hxx
  simp only [ofReal_one, one_mul, Complex.exp_log (n51_dw_ne hWi)] at this
  exact this

/-- The main term of v19 Theorem 6 (decaying):
`(t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}·exp((−5π²/12 + i·Cl₂(π/3))/t)`, `t = −2πix`. -/
def n51_dM6 (x : ℝ) : ℂ :=
  ((-2 * π * I * x) / (2 * π)) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (-(1 / 4 : ℂ)) * cexp (π * I / 12) /
    z9_b x * cexp ((-(5 * π ^ 2 / 12 : ℝ) + (Cl2 (π / 3) : ℂ) * I) / (-2 * π * I * x))

lemma n51_dec_M6 {x : ℝ} (hx : 0 < x) :
    n51_dM (1 / 2) (cexp (-(2 * π * I / 3))) x = n51_dM6 x := by
  rw [n51_dM, n51_dM6, n29_b_real hx, n51_dh_pref hx, n51_dh_V0]

/-- **The decaying half of v19 Theorem 6 at real `x`**: for real `x → 0⁺`,
`I(1/(2b)) = M₆(x)·(1 + O(x))` and `I(b + 1/(2b)) = e^{−2πi/3}·M₆(x)·(1 + O(x))`,
`M₆ = n51_dM6`. -/
theorem n51_dec_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (1 / (2 * z9_b x)) - n51_dM6 x‖ ≤ C * x * ‖n51_dM6 x‖ ∧
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) * n51_dM6 x‖ ≤
        C * x * ‖cexp (-(2 * π * I / 3)) * n51_dM6 x‖ := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, x₁, hx₁, h⟩ :=
    n51_dec_gen ha0 ha1 n51_dh_eq n51_dh_im le_rfl zero_le_one hδ hδ2
  obtain ⟨C', x₂, hx₂, h'⟩ :=
    n51_dec_gen ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl hδ hδ2
  refine ⟨max C C', min x₁ x₂, lt_min hx₁ hx₂, fun x hx hxx ↦ ⟨?_, ?_⟩⟩
  · have := h x hx (hxx.trans (min_le_left _ _))
    simp only [ofReal_zero, zero_mul, zero_add, Complex.exp_zero, one_mul,
      n51_dec_M6 hx] at this
    rw [show (1 : ℂ) / (2 * z9_b x) = ((1 / 2 : ℝ) : ℂ) / z9_b x by push_cast; ring]
    refine this.trans ?_
    gcongr; exact le_max_left _ _
  · have := h' x hx (hxx.trans (min_le_right _ _))
    simp only [ofReal_one, one_mul, Complex.exp_log (n51_dw_ne n51_dh_im), n51_dec_M6 hx] at this
    rw [show (1 : ℂ) / (2 * z9_b x) = ((1 / 2 : ℝ) : ℂ) / z9_b x by push_cast; ring]
    refine this.trans ?_
    gcongr; exact le_max_right _ _

end MockTheta.N51
