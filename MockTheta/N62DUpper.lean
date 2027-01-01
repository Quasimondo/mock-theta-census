module

public import MockTheta.N62DShift
import Mathlib.Tactic

/-!
# The decaying state integral with the factor `e^{κw}` for `Im x > 0`

Notation of v19 §4: `0 < a < 1`, `W² + W = e^{−2πia}`, `Im W < 0`, `w₁ = Log W`,
`V = N51.n51_dV a`, `b = √x`, `t = −2πix`, `M(x) = N54.n54_s_M a W x`.

* `n62_d_upper`: for `0 ≤ κ ≤ 1`, uniformly for `Im x > 0`, `|x| ≤ 2 Re x`, `|x| ≤ x₁` and every
  admissible `δ`: `I(κb + a/b) = e^{κw₁}·M(x)·(1 + O(x))`. For `κ = 0` this is
  `N54.n54_s_upper`; `κ = 1` is the version with the factor `e^w` used for `ψ₀*` (v26 §2).

Proof: the shift `n62_d_shift` to `Im w = η₁`, then Laplace's method with an amplitude
(`laplace_amp_rel`, amplitude `g(s) = e^{κ(w₁ + s)}`) with (L1) `n54_s_L1` and (L2) from
Lemma B (i), (ii) at complex `x`, as in `N51.n51_dec_gen` at real `x`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N34 MockTheta.N49 MockTheta.N51 MockTheta.N54
  MockTheta.V189 QSeries.Analytic

set_option maxHeartbeats 2000000 in -- the assembly of the Laplace hypotheses is long
/-- **The decaying integral with the factor `e^{κw}`** for `Im x > 0` in the cone
`|x| ≤ 2 Re x`, constants uniform in `x` and in the admissible `δ`. -/
theorem n62_d_upper {a κ : ℝ} {W : ℂ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : W.im < 0) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, 0 < x.im → ‖x‖ ≤ 2 * x.re → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - |arg (z9_b x)| →
      ‖n29_FI δ x ((κ * x + a) / z9_b x) - cexp (κ * Complex.log W) * n54_s_M a W x‖ ≤
        C * ‖x‖ * ‖cexp (κ * Complex.log W) * n54_s_M a W x‖ := by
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
  set g0 : ℂ := cexp (κ * w₁) with hg0
  have hg0p : 0 < ‖g0‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  set r' : ℝ := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  set C : ℝ := (‖g0‖ + 1) * (Real.exp (63 * π) + Real.exp r' * C₂ + 1) with hCdef
  have hE1 := Real.exp_pos (63 * π)
  have hE2 := Real.exp_pos r'
  have hX1 : 1 ≤ Real.exp (63 * π) + Real.exp r' * C₂ + 1 := by nlinarith
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ ‖g0‖ + 1 := by linarith [norm_nonneg g0]
    simp only [C]; nlinarith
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
  refine ⟨K * (2 * π), min (1 / 4) (T₀ / (2 * π)), lt_min (by norm_num) (by positivity),
    fun x hxi hcone hx₁ δ hδ hδ' ↦ ?_⟩
  have hx4 : ‖x‖ ≤ 1 / 4 := hx₁.trans (min_le_left _ _)
  have hxT : ‖x‖ ≤ T₀ / (2 * π) := hx₁.trans (min_le_right _ _)
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  obtain ⟨hGi, hshift⟩ := n62_d_shift hxi hx4 hcone ha0.le hκ0 hκ1 (η := η) hηn.le hη1.le hη0
    hδ hδ'
  set F := n54_s_F x (((κ : ℂ) * x + a) / z9_b x) with hF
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
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by simp [t, hpi.ne', hx0, I_ne_zero]
  have hnt : ‖t‖ = 2 * π * ‖x‖ := n54_s_norm_t x
  set V : ℝ → ℂ := fun s ↦ n51_dV a (w₁ + s) with hV
  set g : ℝ → ℂ := fun s ↦ cexp (κ * (w₁ + s)) with hgdef
  have hstrip := n51_dw_strip hWi
  have hfe : ∀ s : ℝ, f s = g s *
      (cexp ((-((w₁ + s) ^ 2 / 2) - 2 * π * I * a * (w₁ + s)) / t) *
        cexp (-fadInt x (w₁ + s) (1 / 2))) := fun s ↦ by
    simp only [f, hF, g]
    rw [n62_d_F_kappa hxr, n54_s_F_strip hxr hcx a (hstrip s)]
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
    (fun s ↦ hL1 x hx0 hcone hxi.le s)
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
    (fun s ↦ (hgle s).trans (mul_le_mul hCg0 (hEx s) (by positivity) (by positivity)))
    (fun s ↦ by
      rw [hfe, norm_mul, norm_mul, hVe, norm_mul]
      have hB := n49_lemmaB_i_cone hx0 hx4 hcone (w := w₁ + s) (hstrip s).le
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
      have hB := hB2 x hx0 hx4 hcone (w₁ + s) (by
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
  have hM : n54_s_M a W x = 1 / (2 * π * z9_b x) * M' := by
    simp only [n54_s_M, M', t]; ring
  rw [hshift, hint, hM]
  have e : 1 / (2 * π * z9_b x) * (∫ s, f s) - g0 * (1 / (2 * π * z9_b x) * M') =
      1 / (2 * π * z9_b x) * ((∫ s, f s) - M' * g0) := by ring
  have e2 : g0 * (1 / (2 * π * z9_b x) * M') = 1 / (2 * π * z9_b x) * (M' * g0) := by ring
  rw [e, e2, norm_mul, norm_mul]
  calc ‖1 / (2 * π * z9_b x)‖ * ‖(∫ s, f s) - M' * g0‖ ≤
      ‖1 / (2 * π * z9_b x)‖ * (K * ‖t‖ * ‖M' * g0‖) := by gcongr
    _ = K * (2 * π) * ‖x‖ * (‖1 / (2 * π * z9_b x)‖ * ‖M' * g0‖) := by rw [hnt]; ring

end MockTheta.N62
