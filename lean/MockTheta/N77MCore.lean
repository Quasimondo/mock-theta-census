module

public import MockTheta.N54SThm
import Mathlib.Tactic

/-!
# v26 Theorem 7′ for `Im x > 0` with the constants given by hypotheses

Notation of v19 §4 and `MockTheta.N54SThm`: `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`,
`w₁ = Log W`, `V = n51_dV a`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u`,
`M(x) = N54.n54_s_M a W x`.

* `n77_mm_L1c`: (L1) for complex `t` in the cone `|x| ≤ 2 Re x`, `Im x ≥ 0`, with constant `c/2`
  from (L1) at real `x` with constant `c` (the proof of `N54.n54_s_L1`);
* `n77_mm_core`: the proof of `N54.n54_s_upper` with all constants as hypotheses: given `c` of
  (L1) at real `x`, `r`, `C₄`, `Φ₃` of the Taylor bound, `A ≥ |V″(w₁)|` and `ε ≤ π + arg W`,
  one `K` and one `x₁` serve for every `(a, W)` satisfying them.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N51 MockTheta.N54
  MockTheta.V189 QSeries.Analytic

/-- **(L1) for complex `t`** with explicit constant: (L1) at real `x` with constant `c` gives
(L1) on the line `Im w = η₁` with constant `c/2` for `|x| ≤ 2 Re x`, `Im x ≥ 0`. -/
theorem n77_mm_L1c {a : ℝ} {W : ℂ} (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0)
    {c : ℝ} (hc : 0 < c) (hL : ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im) :
    ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 2 * x.re → 0 ≤ x.im → ∀ s : ℝ,
      ((n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W)) *
        (((‖(-2 * π * I * x : ℂ)‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤
        -(c / 2 * min (s ^ 2) |s|) := by
  obtain ⟨-, -, hV⟩ := n54_a_lemmaV hW hWi
  intro x hx0 hcone hxi s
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
/-- **v26 Theorem 7′ for `Im x > 0` with constants given by hypotheses**: the error constant
`K` and the range `|x| ≤ x₁` depend only on `c, r, C₄, Φ₃, A, ε` (the proof of
`N54.n54_s_upper`). -/
theorem n77_mm_core {c r C₄ Φ3 A ε : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hA : 0 < A) (hε : 0 < ε) :
    ∃ K x₁ : ℝ, 0 < x₁ ∧ ∀ (a : ℝ) (W A3 : ℂ), 0 < a → a < 1 →
      W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 → ε ≤ π + arg W →
      ‖-(1 + 2 * W) / (1 + W)‖ ≤ A → ‖A3‖ ≤ Φ3 →
      (∀ s : ℝ, c * min (s ^ 2) |s| ≤
        (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im) →
      (∀ s : ℝ, |s| ≤ r → ‖n51_dV a (Complex.log W + s) - n51_dV a (Complex.log W) -
        (-(1 + 2 * W) / (1 + W)) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ 2 * x.re → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x (a / z9_b x) - n54_s_M a W x‖ ≤ K * ‖x‖ * ‖n54_s_M a W x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₂, hC₂, hB2⟩ := n49_lemmaB_ii_cone hε
  set C : ℝ := Real.exp (63 * π) + C₂ + 1 with hCdef
  have hE1 := Real.exp_pos (63 * π)
  have hC1 : 1 ≤ C := by simp only [C]; linarith
  have hCe : Real.exp (63 * π) ≤ C := by simp only [C]; linarith
  have hCC : C₂ ≤ C := by simp only [C]; linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := c / 2) (r := r) (C₄ := C₄) (Φ3 := Φ3)
    (C := C) (G0 := 1) (G1 := 0) (L := 0) (A := A) (γ := 1) (by positivity) hr hC₄
    hΦ3 (by linarith) zero_le_one le_rfl le_rfl hA one_pos
  refine ⟨K * (2 * π), min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun a W A3 ha0 ha1 hW hWi hεW hA2A hA3 hL1 hTay x hxi hcone hx₁ δ hδ hδ' ↦ ?_⟩
  obtain ⟨hη0, hη1, hη2⟩ := n51_dw_eta ha0 ha1 hW hWi
  have hηn := (n51_dw_arg hWi).2
  set η := arg W with hηdef
  have hL1c := n77_mm_L1c hW hWi hc hL1
  set w₁ := Complex.log W with hw₁
  set A2 : ℂ := -(1 + 2 * W) / (1 + W) with hA2
  have h1W := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hA2ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2W) h1W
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
  obtain ⟨-, hmain⟩ := hK t ht0 hT (n51_dV a w₁) A2 A3 1 0 V f (fun _ ↦ 1) hA2ne hA2A
    (by simp) hA3 (by simp) (by simp)
    (by
      refine Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_)
      exact (n51_dv_hasDeriv a (hstrip s)).continuousAt.comp
        (f := fun s : ℝ ↦ w₁ + s) (by fun_prop))
    measurable_const hfi.aestronglyMeasurable
    (fun s hs ↦ hTay s hs)
    (fun s ↦ hL1c x hx0 hcone hxi.le s)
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

end MockTheta.N77
