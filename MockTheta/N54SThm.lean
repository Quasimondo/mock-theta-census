module

public import MockTheta.N54SShift
public import MockTheta.N54AV
import Mathlib.Tactic

/-!
# v26 Theorem 7′: v19 Theorem 7 uniformly on the sector `0 ≤ arg x ≤ 60°`

Notation of v19 §4: `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`, `w₁ = Log W = r₁ + iη₁`,
`V = n51_dV a`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u` (for `Im x > 0` the state
integral with the product formula for `Φ_b`, at real `x` with Faddeev's integral).

* `n54_s_L1`: **(L1) for complex `t`** on the line `Im w = η₁`:
  `Re((V(w₁ + s) − V(w₁))·|t|/t) ≤ −(c/2)·min(s², |s|)` whenever `|x| ≤ 2 Re x`, `Im x ≥ 0`;
  here `|t|/t = (Im x + i Re x)/|x|`, `Re V(w₁ + s) ≤ Re V(w₁)` is Lemma V (`n54_a_lemmaV`) and
  `Im V(w₁ + s) − Im V(w₁) ≥ c·min(s², |s|)` is `n51_dv_L1`;
* `n54_s_upper`: the asymptotics for `Im x > 0`, `|x| ≤ 2 Re x`, with constants uniform in `x`:
  the contour shift `n54_s_shift` and Laplace's method (`laplace_amp_rel`) with (L1)
  `n54_s_L1` and (L2) from Lemma B (i), (ii) at complex `x`;
* `n54_s_thm7`: **v26 Theorem 7′** — together with the real axis (`n51_dec_thm7`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N51 MockTheta.V189
  QSeries.Analytic

/-- The main term `M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}` at complex `x`. -/
def n54_s_M (a : ℝ) (W x : ℂ) : ℂ :=
  1 / (2 * π * z9_b x) * (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))

lemma n54_s_norm_t (x : ℂ) : ‖(-2 * π * I * x : ℂ)‖ = 2 * π * ‖x‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]; ring

lemma n54_s_u {x : ℂ} (hx : x ≠ 0) :
    (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x)) = (x.im + x.re * I) / ‖x‖ := by
  rw [n54_s_norm_t]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_pos_iff.2 hx).ne'
  rw [div_eq_div_iff (by simp [hpi, hx, I_ne_zero]) hn]
  have h2 : ((‖x‖ : ℝ) : ℂ) ^ 2 = (x.re : ℂ) ^ 2 + (x.im : ℂ) ^ 2 := by
    rw [← ofReal_pow, Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  have hx' : x = x.re + x.im * I := (Complex.re_add_im x).symm
  set p := x.re
  set q := x.im
  conv_rhs => rw [hx']
  push_cast
  linear_combination (2 * π : ℂ) * h2 + (2 * π * (p ^ 2 + q ^ 2) + 2 * π * p * q * I) * I_sq

/-- **(L1) for complex `t`** on the line `Im w = η₁`, for `|x| ≤ 2 Re x`, `Im x ≥ 0`. -/
theorem n54_s_L1 {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    ∃ c > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 2 * x.re → 0 ≤ x.im → ∀ s : ℝ,
      ((n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c * min (s ^ 2) |s|) := by
  obtain ⟨c, hc, hL⟩ := n51_dv_L1 ha0 ha1 hW hWi
  obtain ⟨-, -, hV⟩ := n54_a_lemmaV hW hWi
  refine ⟨c / 2, by positivity, fun x hx0 hcone hxi s ↦ ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set z := n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) with hz
  have hre : z.re ≤ 0 := by
    rcases eq_or_ne s 0 with h | h
    · simp [hz, h]
    · have e : Complex.log W + s = (((Complex.log W).re + s : ℝ) : ℂ) +
          (Complex.log W).im * I := by
        apply Complex.ext <;> simp
      have := hV ((Complex.log W).re + s) (by intro h'; apply h; linarith)
      rw [hz, sub_re, e]; linarith
  have him := hL s
  rw [n54_s_u hx0]
  have e2 : (z * ((x.im + x.re * I) / ((‖x‖ : ℝ) : ℂ))).re =
      (x.im * z.re - x.re * z.im) / ‖x‖ := by
    rw [mul_div_assoc', Complex.div_ofReal_re]
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    ring
  rw [e2, div_le_iff₀ hn]
  have hm : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
  have h1 : x.im * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxi hre
  have h2 : x.re * (c * min (s ^ 2) |s|) ≤ x.re * z.im :=
    mul_le_mul_of_nonneg_left (by simpa [hz] using him) (by linarith)
  have h3 : ‖x‖ * (c * min (s ^ 2) |s|) ≤ 2 * x.re * (c * min (s ^ 2) |s|) :=
    mul_le_mul_of_nonneg_right hcone (by positivity)
  nlinarith

set_option maxHeartbeats 1000000 in -- the assembly of the Laplace hypotheses is long
/-- **v19 Theorem 7 for `Im x > 0`** in the cone `|x| ≤ 2 Re x`, constants uniform in `x`. -/
theorem n54_s_upper {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ 2 * x.re → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a W x‖ ≤ C * ‖x‖ * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  set w₁ := Complex.log W with hw₁
  obtain ⟨c, hc, hL1⟩ := n54_s_L1 ha0 ha1 hW hWi
  obtain ⟨r, hr, C₄, hC₄, A3, hTay⟩ := n51_dv_taylor ha0 ha1 hW hWi
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
  obtain ⟨C₂, hC₂, hB2⟩ := n49_lemmaB_ii_cone (ε := π + η) (by linarith)
  set C : ℝ := Real.exp (63 * π) + C₂ + 1 with hCdef
  have hE1 := Real.exp_pos (63 * π)
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  have hCe : Real.exp (63 * π) ≤ C := by simp only [C]; linarith
  have hCC : C₂ ≤ C := by simp only [C]; linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := c) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := 0) (L := 0) (A := ‖A2‖) (γ := 1) hc hr hC₄
    (norm_nonneg _) (by linarith) zero_le_one le_rfl le_rfl (norm_pos_iff.2 hA2ne) one_pos
  refine ⟨K * (2 * π), min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun x hxi hcone hx₁ δ hδ hδ' ↦ ?_⟩
  have hx4 : ‖x‖ ≤ 1 / 4 := hx₁.trans (min_le_left _ _)
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  obtain ⟨hGi, hshift⟩ := n54_s_shift hxi hx4 hcone ha0.le (η := η) hηn.le hη1.le hη0 hδ hδ'
  set F := n54_s_F x ((a : ℂ) / z9_b x) with hF
  set f : ℝ → ℂ := fun s ↦ F (w₁ + s) with hf
  set r₁ := w₁.re
  have hw : w₁ = (r₁ : ℂ) + η * I := by
    rw [hηdef, ← Complex.log_im]; exact (Complex.re_add_im w₁).symm
  have hfG : ∀ s : ℝ, f s = F (((r₁ + s : ℝ) : ℂ) + η * I) := by
    intro s; simp only [f]; congr 1; rw [hw]; push_cast; ring
  have hfi : Integrable f := by
    refine (hGi.comp_add_left r₁).congr (Eventually.of_forall fun s ↦ ?_)
    simp only [hfG]
  have hint : ∫ s : ℝ, F (s + η * I) = ∫ s, f s := by
    simp_rw [hfG]
    exact (integral_add_left_eq_self (fun s : ℝ ↦ F ((s : ℂ) + η * I)) r₁).symm
  -- the integrand
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (-fadInt x (w₁ + s) (1 / 2)) := fun s ↦ n54_s_F_strip hxr hcx a (hstrip s)
  have hVe : ∀ s : ℝ, cexp (V s / t) =
      cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (Li2c (-cexp (w₁ + s)) / t) := by
    intro s; rw [← Complex.exp_add]; congr 1; simp only [V, n51_dV]; ring
  have hT : ‖t‖ ≤ T₀ := by
    rw [hnt]; rw [le_div_iff₀ (by positivity)] at hxT; linarith
  have hEx : ∀ s : ℝ, 1 ≤ Real.exp (C * |s|) := fun s ↦
    Real.one_le_exp (by positivity)
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 1 0 V f (fun _ ↦ 1) hA2ne le_rfl
    (by simp) le_rfl (by simp) (by simp)
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    measurable_const hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s hs)
    (fun s ↦ hL1 x hx0 hcone hxi.le s)
    (fun s _ ↦ by simp)
    (fun s ↦ by
      rw [norm_one]; nlinarith [hEx s])
    (fun s ↦ by
      rw [hfe, norm_mul, hVe, norm_mul]
      have hB := n49_lemmaB_i_cone hx0 hx4 hcone (w := w₁ + s) (hstrip s).le
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2))‖
          ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (Real.exp (63 * π) * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = Real.exp (63 * π) * 1 *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * Real.exp (C * |s|) *
            (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
              ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by
            gcongr
            exact hEx s)
    (fun s _ ↦ by
      rw [hfe, hVe, mul_one]
      have e : cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
          cexp (-fadInt x (w₁ + s) (1 / 2)) -
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t) =
          cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)) := by ring
      rw [e]
      have hB := hB2 x hx0 hx4 hcone (w₁ + s) (by
        rw [add_im, ofReal_im, add_zero, log_im, abs_of_neg hηn]; linarith)
      calc ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            (cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t))‖
          = ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (-fadInt x (w₁ + s) (1 / 2)) - cexp (Li2c (-cexp (w₁ + s)) / t)‖ :=
            norm_mul _ _
        _ ≤ ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            (C₂ * ‖t‖ * ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C₂ * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by ring
        _ ≤ C * ‖t‖ * (‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t)‖ *
            ‖cexp (Li2c (-cexp (w₁ + s)) / t)‖) := by gcongr
        _ = C * ‖t‖ * ‖cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
            cexp (Li2c (-cexp (w₁ + s)) / t)‖ := by rw [norm_mul (cexp _)])
  -- assemble
  have hroot : 2 * π * t / -A2 = 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W) := by
    simp only [A2, t]; field_simp
  rw [hroot, mul_one] at hmain
  set M' : ℂ := (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
    cexp (n51_dV a w₁ / t) with hM'
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) * M' := by
    simp only [n54_s_M, M', t]; ring
  rw [hshift, hint, hM, ← mul_sub, norm_mul, norm_mul]
  calc ‖1 / (2 * π * z9_b x)‖ * ‖(∫ s, f s) - M'‖ ≤
      ‖1 / (2 * π * z9_b x)‖ * (K * ‖t‖ * ‖M'‖) := by gcongr
    _ = K * (2 * π) * ‖x‖ * (‖1 / (2 * π * z9_b x)‖ * ‖M'‖) := by rw [hnt]; ring

lemma n54_s_cone {x : ℂ} (hx0 : x ≠ 0) (h0 : 0 ≤ arg x) (h1 : arg x ≤ π / 3) :
    ‖x‖ ≤ 2 * x.re := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_three, cos_arg hx0, le_div_iff₀ hn] at hc
  linarith

/-- **v26 Theorem 7′**: v19 Theorem 7 uniformly on the sector `0 ≤ arg x ≤ 60°`. Let
`0 < a < 1`, `W` a root of `W² + W = e^{−2πia}` with `Im W < 0`, `w₁ = Log W`,
`V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`, and `0 < δ < π/2 − π/6`. For `x ≠ 0` let `b = √x`
(principal), `t = −2πix` and `I(u) = n29_FI δ x u` the state integral along `e^{−iδ}ℝ`. Then
there are `C`, `x₁ > 0` with `|I(a/b) − M(x)| ≤ C·|x|·|M(x)|` for all `x ≠ 0`, `|x| ≤ x₁`,
`0 ≤ arg x ≤ π/3`, where `M(x) = (1/(2πb))·(2πt(1 + W)/(1 + 2W))^{1/2}·e^{V(w₁)/t}`
(principal root); that is `I(a/b) = M(x)·(1 + O(t))` uniformly in the sector.

Scope: `δ < π/3` so that `e^{−iδ}ℝ` is admissible for every `x` of the sector (the integral does
not depend on `δ`); `Li₂ = V189.Li2c`; constants depending on `a`, `W`, `δ`. Proof: for
`Im x > 0` (`n54_s_upper`) the state integral is moved to `Im w = η₁` (`n54_s_shift`) and
Laplace's method is applied with (L1) from Lemma V and v19 §4 (`n54_s_L1`, constant `c/2`) and
Lemma B (i), (ii) at complex `x`; at real `x` it is `n51_dec_thm7`.
[formalises: v26 Theorem 7′] -/
theorem n54_s_thm7 {a : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x → arg x ≤ π / 3 →
      ‖n29_FI δ x (a / z9_b x) - 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * ‖x‖ * ‖1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * a * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n54_s_upper ha0 ha1 hW hWi
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n51_dec_thm7 ha0 ha1 hW hWi hδ (by linarith)
  refine ⟨max C₁ C₂, min x₁ x₂, lt_min hx₁ hx₂, fun x hx0 hxx harg0 harg1 ↦ ?_⟩
  rcases (arg_nonneg_iff.1 harg0).lt_or_eq with hxi | hxi
  · have hcone := n54_s_cone hx0 harg0 harg1
    have hb : |arg (z9_b x)| = arg x / 2 := by
      rw [n54_s_arg_b hx0, abs_of_nonneg (by linarith)]
    have := h1 x hxi hcone (hxx.trans (min_le_left _ _)) δ hδ (by rw [hb]; linarith)
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _)) (norm_nonneg _))
  · have hre : 0 < x.re := by
      rcases lt_trichotomy x.re 0 with h | h | h
      · have := arg_eq_pi_iff.2 ⟨h, hxi.symm⟩; linarith
      · exact absurd (Complex.ext h hxi.symm) hx0
      · exact h
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = r := ⟨x.re, Complex.ext (by simp) (by simp [hxi.symm])⟩
    rw [ofReal_re] at hre
    have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    rw [hn] at hxx ⊢
    refine (h2 r hre (hxx.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end MockTheta.N54
