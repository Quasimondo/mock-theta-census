module

public import MockTheta.N51GrowMain
public import QSeries.Analytic.LaplaceAmp
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a) with the extra factor `e^w` (v26 §2)

For `u = (a − 1 + x)/b = b + (a − 1)/b` the integrand of `I(u)` is `e^w` times that of
`I((a − 1)/b)` (`n51_gm_E_shift`). Lemma L with the amplitude `e^{w} = W·e^{−is}` on `C₄`
(`QSeries.Analytic.laplace_amp_rel`) gives (`n51_gm_main_exp_of`), given (L1) and the contour
identity, `I(b + (a − 1)/b) = W·M(x)·(1 + O(x))`. On the right the factor `e^{Re w}` is
absorbed by `e^{C|s|}`; the contour identity needs `x < 1 − a` (v26 §2: `|t| < π` at `a = ½`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-- The factor `e^w`: `n51_gE x ((a − 1 + x)/b) w = e^w·n51_gE x ((a − 1)/b) w`. -/
lemma n51_gm_E_shift {x : ℝ} (hx : 0 < x) (a : ℝ) (w : ℂ) :
    n51_gE x ((a - 1 + x) / z9_b x) w = cexp w * n51_gE x ((a - 1) / z9_b x) w := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold n51_gE
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  generalize z9_b x = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring

/-- `Re γ(s) ≤ |r₀| + |s|`. -/
lemma n51_gm_gam_re (r₀ : ℝ) {η₀ : ℝ} (hη0 : 0 < η₀) (hη1 : η₀ < π) (s : ℝ) :
    (n51_gGam r₀ η₀ s).re ≤ |r₀| + |s| := by
  have hpi := Real.pi_pos
  have h1 := le_abs_self r₀
  have h2 := neg_abs_le r₀
  have h3 := le_abs_self s
  have h4 := neg_abs_le s
  have h5 := abs_nonneg r₀
  have h6 := abs_nonneg s
  unfold n51_gGam
  split_ifs with c1 c2 c3 c4
  · simp; linarith
  · simp; linarith
  · simp
    have hl0 : 0 ≤ s - (η₀ - π - 1) := by linarith
    have hl1 : s - (η₀ - π - 1) ≤ 1 := by linarith
    rcases le_total 0 r₀ with h | h
    · nlinarith
    · nlinarith
  · simp; linarith
  · simp; linarith

section W

variable {a : ℝ} {W : ℂ}

/-- **Lemma L on `C` with the factor `e^w`**, given (L1) on `C` and the contour identity. -/
theorem n51_gm_main_exp_of {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im)
    (hL1 : ∃ c > 0, ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_gV a (n51_gGam (Real.log ‖W‖) (arg W) s) - n51_gV a (Complex.log W)).im)
    (hCont : ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → x < 1 - a → n29_FI δ x ((a - 1 + x) / z9_b x) =
      1 / (2 * π * z9_b x) * ∫ s : ℝ, n51_gE x ((a - 1 + x) / z9_b x)
        (n51_gGam (Real.log ‖W‖) (arg W) s) * n51_gDGam (Real.log ‖W‖) (arg W) s) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1 + x) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) * W‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) * W‖ := by
  have hpi := Real.pi_pos
  set r₀ := Real.log ‖W‖
  set η₀ := arg W
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  obtain ⟨c, hc, hL1⟩ := hL1
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_g_taylor ha0 ha1 hW hWi
  set ε := min η₀ (π - η₀) / 2 with hε
  have hεp : 0 < ε := by simp only [ε]; exact div_pos (lt_min hη0 (by linarith)) two_pos
  have hε1 : ε ≤ η₀ / 2 := by simp only [ε]; linarith [min_le_left η₀ (π - η₀)]
  have hε2 : ε ≤ (π - η₀) / 2 := by simp only [ε]; linarith [min_le_right η₀ (π - η₀)]
  set r' := min (min r ε) 1
  have hr' : 0 < r' := lt_min (lt_min hr hεp) one_pos
  have hr'r : r' ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hr'ε : r' ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hr'1 : r' ≤ 1 := min_le_right _ _
  obtain ⟨Cn, hCn, hnear⟩ := n51_g_E_near hεp
  set CL := max (2 * Real.exp (63 * π) * max 1 |r₀|) Cn
  have hCL : 0 ≤ CL := le_max_of_le_right hCn.le
  set A2 : ℂ := (1 + 2 * W) / (1 + W)
  have hA2 : A2 ≠ 0 := by
    have h1 : 1 + 2 * W ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    exact div_ne_zero h1 (n51_gW_one_ne hWi)
  have hA : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  have hW0 : 0 < ‖W‖ := norm_pos_iff.2 (n51_gW_ne hWi)
  set C2 := CL * (Real.exp |r₀| + ‖W‖ + 1) + Real.exp |r₀| + 1 with hC2
  have hC2p : 0 ≤ C2 := by positivity
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel hc hr' hC₄ (norm_nonneg A3) hC2p (norm_nonneg W)
    (norm_nonneg (-I * W)) (norm_nonneg W) hA hW0
  refine ⟨2 * π * |K|, min (min (1 / 4) (T₀ / (2 * π))) ((1 - a) / 2),
    lt_min (lt_min (by norm_num) (by positivity)) (by linarith), fun x hx hx1 ↦ ?_⟩
  have hx4 : x ≤ 1 / 4 := hx1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxT : x ≤ T₀ / (2 * π) := hx1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxa : x < 1 - a := by
    have := hx1.trans (min_le_right _ _); linarith
  set t : ℂ := -2 * π * I * x with ht_def
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have ht : t ≠ 0 := by
    simp only [t]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hpi.ne'))
      I_ne_zero) hxc
  have htn : ‖t‖ = 2 * π * x := n51_gm_t_norm hx
  have htT : ‖t‖ ≤ T₀ := by
    rw [htn]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  set u : ℂ := (a - 1) / z9_b x
  set f : ℝ → ℂ := fun s ↦ n51_gE x u (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s * I with hf
  set V : ℝ → ℂ := fun s ↦ n51_gV a (n51_gGam r₀ η₀ s) with hV
  set V0 := n51_gV a (Complex.log W)
  have hlogW : Complex.log W = (r₀ : ℂ) + (η₀ : ℂ) * I := n51_gm_log_W
  -- the near-saddle piece
  have hC4 : ∀ s : ℝ, |s| ≤ r' → n51_gGam r₀ η₀ s = Complex.log W - I * s ∧
      n51_gDGam r₀ η₀ s = -I := by
    intro s hs
    have hs1 : |s| ≤ ε := hs.trans hr'ε
    rw [abs_le] at hs1
    obtain ⟨e1, e2⟩ := n51_gm_gam_C4 (r₀ := r₀) (by linarith : η₀ - π < s) (by linarith)
    refine ⟨?_, e2⟩
    rw [e1, hlogW]; push_cast; ring
  have hVm : Measurable V := (n51_gm_meas_V a).comp (n51_gm_gam_cont r₀ η₀).measurable
  have hfm : AEStronglyMeasurable f :=
    (((n51_gm_E_gam_cont hx hx4 u hη0 hη1).aestronglyMeasurable).mul
      (n51_gm_dgam_meas r₀ η₀).aestronglyMeasurable).mul aestronglyMeasurable_const
  have hTay' : ∀ s : ℝ, |s| ≤ r' → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    simp only [hV, (hC4 s hs).1]
    exact hTay s (hs.trans hr'r)
  have hL1' : ∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|) := by
    intro s
    rw [n51_gm_t_u hx, mul_I_re]
    have := hL1 s
    simp only [hV]
    linarith
  have hfb : ∀ s : ℝ, ‖f s‖ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
    intro s
    have hE := n51_g_E_bound hx hx4 a (n51_gm_gam_region (r₀ := r₀) hη0 hη1 s)
    have hD := n51_gm_dgam_norm r₀ η₀ s
    have hN := norm_nonneg (cexp (V s / t))
    have h1 : 1 ≤ Real.exp (CL * |s|) := Real.one_le_exp (by positivity)
    simp only [hf, norm_mul, Complex.norm_I, mul_one]
    calc ‖n51_gE x u (n51_gGam r₀ η₀ s)‖ * ‖n51_gDGam r₀ η₀ s‖ ≤
          (2 * Real.exp (63 * π) * ‖cexp (V s / t)‖) * max 1 |r₀| :=
          mul_le_mul hE hD (norm_nonneg _) (by positivity)
      _ = (2 * Real.exp (63 * π) * max 1 |r₀|) * ‖cexp (V s / t)‖ := by ring
      _ ≤ CL * ‖cexp (V s / t)‖ := by gcongr; exact le_max_left _ _
      _ ≤ CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN h1) hCL
  have hfl : ∀ s : ℝ, |s| ≤ r' → ‖f s - cexp (V s / t)‖ ≤ CL * ‖t‖ * ‖cexp (V s / t)‖ := by
    intro s hs
    obtain ⟨e1, e2⟩ := hC4 s hs
    have hs1 : |s| ≤ ε := hs.trans hr'ε
    rw [abs_le] at hs1
    have him : |(Complex.log W - I * s).im| ≤ π - ε := by
      rw [show (Complex.log W - I * s).im = η₀ - s by simp [η₀, Complex.log_im], abs_le]
      constructor <;> linarith
    have := hnear x hx hx4 a _ him
    simp only [hf, hV, e1, e2, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_assoc,
      mul_one]
    rw [n51_gm_t_norm hx] at this
    rw [htn]
    have hCn' : Cn ≤ CL := le_max_right _ _
    have hE0 := norm_nonneg (cexp (n51_gV a (Complex.log W - I * s) / t))
    have hx2 : 0 ≤ 2 * π * x := by positivity
    have key : Cn * (2 * π * x) * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖ ≤
        CL * (2 * π * x * ‖cexp (n51_gV a (Complex.log W - I * s) / t)‖) := by
      have := mul_le_mul_of_nonneg_right hCn' (mul_nonneg hx2 hE0)
      linarith
    exact le_trans this key
  set g : ℝ → ℂ := fun s ↦ cexp (n51_gGam r₀ η₀ s) with hg
  set u2 : ℂ := (a - 1 + x) / z9_b x
  set f2 : ℝ → ℂ := fun s ↦ n51_gE x u2 (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s * I with hf2
  have hf2e : ∀ s, f2 s = g s * f s := fun s ↦ by
    simp only [hf2, hg, hf, u2, u, n51_gm_E_shift hx]; ring
  have hgm : Measurable g := (n51_gm_gam_cont r₀ η₀).measurable.cexp
  have hf2m : AEStronglyMeasurable f2 := by
    have : f2 = fun s ↦ g s * f s := funext hf2e
    rw [this]; exact hgm.aestronglyMeasurable.mul hfm
  have hgn : ∀ s, ‖g s‖ ≤ Real.exp |r₀| * Real.exp |s| := fun s ↦ by
    simp only [hg, Complex.norm_exp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (n51_gm_gam_re r₀ hη0 hη1 s)
  have hgb : ∀ s, ‖g s‖ ≤ C2 * Real.exp (C2 * |s|) := fun s ↦ by
    refine (hgn s).trans ?_
    have h1 : Real.exp |r₀| ≤ C2 := by
      have : 0 ≤ CL * (Real.exp |r₀| + ‖W‖ + 1) := by positivity
      linarith
    have h2 : Real.exp |s| ≤ Real.exp (C2 * |s|) := Real.exp_le_exp.2 (by
      have : 1 ≤ C2 := by have : 0 ≤ CL * (Real.exp |r₀| + ‖W‖ + 1) := by positivity
                          linarith [Real.exp_pos |r₀|]
      nlinarith [abs_nonneg s])
    exact mul_le_mul h1 h2 (Real.exp_pos _).le hC2p
  have hgT : ∀ s : ℝ, |s| ≤ r' → ‖g s - W - (-I * W) * s‖ ≤ ‖W‖ * s ^ 2 := by
    intro s hs
    have e : g s - W - (-I * W) * s = W * (cexp (-I * s) - 1 - (-I * s)) := by
      simp only [hg, (hC4 s hs).1, sub_eq_add_neg (Complex.log W), Complex.exp_add,
        Complex.exp_log (n51_gW_ne hWi)]
      ring_nf
    have hz : ‖-I * (s : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hs.trans hr'1
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_sub_id_le hz).trans
      (le_of_eq ?_)) (norm_nonneg _)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hf2b : ∀ s, ‖f2 s‖ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := fun s ↦ by
    rw [hf2e, norm_mul]
    have hN := norm_nonneg (cexp (V s / t))
    calc ‖g s‖ * ‖f s‖ ≤ (Real.exp |r₀| * Real.exp |s|) *
          (CL * Real.exp (CL * |s|) * ‖cexp (V s / t)‖) :=
          mul_le_mul (hgn s) (hfb s) (norm_nonneg _) (by positivity)
      _ = (CL * Real.exp |r₀|) * Real.exp ((1 + CL) * |s|) * ‖cexp (V s / t)‖ := by
          rw [show (1 + CL) * |s| = |s| + CL * |s| by ring, Real.exp_add]; ring
      _ ≤ C2 * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by
          have h1 : CL * Real.exp |r₀| ≤ C2 := by
            have : 0 ≤ CL * (‖W‖ + 1) := by positivity
            nlinarith [Real.exp_pos |r₀|]
          have h2 : Real.exp ((1 + CL) * |s|) ≤ Real.exp (C2 * |s|) := Real.exp_le_exp.2 (by
            have : 1 + CL ≤ C2 := by
              have : CL ≤ CL * (Real.exp |r₀| + ‖W‖ + 1) := by
                nlinarith [Real.exp_pos |r₀|, norm_nonneg W]
              linarith [Real.exp_pos |r₀|]
            nlinarith [abs_nonneg s])
          gcongr
  have hf2l : ∀ s : ℝ, |s| ≤ r' →
      ‖f2 s - cexp (V s / t) * g s‖ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := fun s hs ↦ by
    have hgW : ‖g s‖ = ‖W‖ := by
      simp only [hg, (hC4 s hs).1, Complex.norm_exp, sub_re, log_re, mul_re, I_re, I_im,
        ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero]
      rw [Real.exp_log hW0]
    rw [hf2e, show g s * f s - cexp (V s / t) * g s = g s * (f s - cexp (V s / t)) by ring,
      norm_mul, hgW]
    have hN := norm_nonneg (cexp (V s / t))
    calc ‖W‖ * ‖f s - cexp (V s / t)‖ ≤ ‖W‖ * (CL * ‖t‖ * ‖cexp (V s / t)‖) :=
          mul_le_mul_of_nonneg_left (hfl s hs) (norm_nonneg _)
      _ = (CL * ‖W‖) * ‖t‖ * ‖cexp (V s / t)‖ := by ring
      _ ≤ C2 * ‖t‖ * ‖cexp (V s / t)‖ := by
          have : CL * ‖W‖ ≤ C2 := by
            have : 0 ≤ CL * (Real.exp |r₀| + 1) := by positivity
            nlinarith [Real.exp_pos |r₀|]
          gcongr
  obtain ⟨-, hb⟩ := hK t ht htT V0 A2 A3 W (-I * W) V f2 g hA2 le_rfl le_rfl le_rfl le_rfl
    le_rfl hVm hgm hf2m hTay' hL1' hgT hgb hf2b hf2l
  -- the contour identity
  have hI : n29_FI δ x u2 = 1 / (2 * π * z9_b x) * (-I) * ∫ s, f2 s := by
    rw [hCont x hx hx4 hxa]
    have : (fun s ↦ n51_gE x ((a - 1 + x) / z9_b x) (n51_gGam r₀ η₀ s) * n51_gDGam r₀ η₀ s) =
        fun s ↦ (-I) * f2 s := by
      funext s; simp only [hf2, u2]; ring_nf; rw [I_sq]; ring
    rw [this, integral_const_mul]; ring
  set M0 := (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) * W
  have hM : (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
      cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) * W = M0 := by
    simp only [M0, A2, t, V0, neg_div]
  have e : ∀ X Y Z : ℂ, 1 / (2 * π * z9_b x) * (-I) * X * Y * Z =
      (1 / (2 * π * z9_b x) * (-I)) * (X * Y * Z) := fun X Y Z ↦ by ring
  rw [hI, e, hM, ← mul_sub, norm_mul, norm_mul (1 / (2 * π * z9_b x) * (-I))]
  set N := ‖1 / (2 * π * z9_b x) * (-I)‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [htn] at hb
  have hK' : K * (2 * π * x) * ‖M0‖ ≤ 2 * π * |K| * x * ‖M0‖ := by
    have : 0 ≤ ‖M0‖ := norm_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * x) this)
      (sub_nonneg.2 (le_abs_self K))]
  calc N * ‖(∫ s, f2 s) - M0‖ ≤ N * (2 * π * |K| * x * ‖M0‖) :=
        mul_le_mul_of_nonneg_left (hb.trans hK') hN
    _ = _ := by ring

end W

end MockTheta.N51
