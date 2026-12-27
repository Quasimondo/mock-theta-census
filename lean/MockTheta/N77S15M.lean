module

public import MockTheta.N74FC122
public import QSeries.Analytic.LaplaceHalfUnif
import Mathlib.Tactic

/-!
# v281 Theorem 319 (1) for `M_c` on `0 < arg x ≤ arctan ½`, uniformly in `|c| ≤ C₀ log(1/|t|)`

Notation of v118 (`MockTheta.N74FC122`): `t = −2πix`, `M_c = cM x c`, `κ = 2^{1/2}3^{−1/4}`,
`exp(i·Cl₂/t) = n74_d_eC x`.

* `n77_s15_M_small`: for every `C₀ ≥ 0`, uniformly for `0 < arg x ≤ arctan ½` and real `c` with
  `|c| ≤ C₀ log(1/|t|)`: `M_c = κe^{−iπc/3}exp(i·Cl₂/t)(1 + O((1 + c²)|t|))`.

Proof: the contour and the bounds of `n74_f_thm122` (none of whose constants depends on `c` except
through the amplitude `e^{cs}`), with `QSeries.Analytic.laplace_line_unif` (amplitude `e^{ℓs}`,
`ℓ = c`, `Λ = |c|`, `Λ³|t| ≤ 1` by `lhu_log_cube`) in place of `laplace_amp_rel`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N51

lemma n77_s15_abs_le_sq {c : ℝ} : |c| ≤ 1 + c ^ 2 := by
  have h := sq_nonneg (|c| - 1)
  have e : (|c| - 1) ^ 2 = c ^ 2 - 2 * |c| + 1 := by rw [sub_sq, sq_abs]; ring
  rw [e] at h
  nlinarith [sq_nonneg c]

lemma n77_s15_abs_mul_le {c T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (h : |c| ^ 3 * T ≤ 1) :
    |c| * T ≤ 1 := by
  rcases le_total |c| 1 with h1 | h1
  · nlinarith [abs_nonneg c]
  · have h2 : 1 ≤ |c| ^ 2 := by nlinarith
    have h3 : |c| ≤ |c| ^ 3 := by
      calc |c| = |c| * 1 := by ring
        _ ≤ |c| * |c| ^ 2 := by gcongr
        _ = |c| ^ 3 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h3 hT]

set_option maxHeartbeats 1000000 in
-- the proof of `n74_f_thm122` with the uniform Laplace lemma
/-- **Theorem 319 (1) for `M_c` on `0 < arg x ≤ arctan ½`**: for every `C₀ ≥ 0` there are
`K, r₀` with `‖M_c − κe^{−iπc/3}exp(i·Cl₂/t)‖ ≤ K(1 + c²)|t|·|exp(i·Cl₂/t)|` for
`0 < arg x ≤ arctan ½`, `|x| ≤ r₀`, `|c| ≤ C₀ log(1/|t|)`. -/
theorem n77_s15_M_small {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ Real.arctan (1 / 2) →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨r₁, hr₁, C₄, hC₄, A3, hTay⟩ := n74_f_taylor (w₀ := n74_f_ws) (d := 1)
    (by rw [n74_f_ws_im, abs_of_pos (by positivity)]; linarith) (by simp) n74_f_V1_ws
  obtain ⟨CS, hCS0, hCS⟩ := n74_f_fad_line
  set r := min r₁ 1 with hr
  have hr0 : 0 < r := lt_min hr₁ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set C : ℝ := 3 * Real.exp (21 * π + 4) + 3 + 6 * (CS + 1) with hC
  have hexp4 : 1 ≤ Real.exp (21 * π + 4) := Real.one_le_exp (by positivity)
  have hC0 : 0 ≤ C := by positivity
  have hC3 : 3 ≤ C := by linarith
  have hCe : Real.exp (21 * π + 4) ≤ C := by linarith
  have hCS6 : 6 * CS ≤ C := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_line_unif (c := 1 / 22) (r := r) (C₄ := C₄)
    (Φ3 := ‖A3‖) (C := C) (by norm_num) hr0 hC₄ (norm_nonneg _) hC0
  obtain ⟨T₁, hT₁, hlog⟩ := lhu_log_cube hC₀
  set ρ : ℝ := min (min T₀ (1 / (CS + 1))) (min (π / 2) (min T₁ 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ (by positivity)) (lt_min (by positivity)
    (lt_min hT₁ one_pos))
  set Kc : ℝ := 3 * |K| * √(√3 / (4 * π)) * n74_d_κ + 2 * n74_d_κ with hKc
  refine ⟨Kc, ρ / (2 * π), by positivity, fun x hx0 h0 h1 hxρ c hc ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  set t : ℂ := -2 * π * I * x with ht_def
  have htn : ‖t‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖t‖ with hT
  have htρ : T ≤ ρ := by
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have htT : T ≤ T₀ := htρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htCS : T ≤ 1 / (CS + 1) := htρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htpi : T ≤ π / 2 := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htT₁ : T ≤ T₁ := htρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hT1 : T ≤ 1 := htρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hx4 : ‖x‖ ≤ 1 / 4 := by rw [htn] at htpi; nlinarith
  have htC : CS * T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htCS; nlinarith [norm_nonneg t]
  have ht0 : t ≠ 0 := by simp [ht_def, hx0, Real.pi_ne_zero]
  have hT0 : 0 < T := norm_pos_iff.2 ht0
  have hCSx := hCS x hx0 hx4 harg
  have h3 : (0 : ℝ) < √3 := by positivity
  -- `|c|³|t| ≤ 1`
  have hΛ3 : |c| ^ 3 * T ≤ 1 := by
    have hlog0 : 0 ≤ Real.log (1 / T) := Real.log_nonneg (by rw [le_div_iff₀ hT0]; linarith)
    calc |c| ^ 3 * T ≤ (C₀ * Real.log (1 / T)) ^ 3 * T := by
          gcongr; exact hc
      _ ≤ 1 := hlog T hT0 htT₁
  have hcT : |c| * T ≤ 1 := n77_s15_abs_mul_le hT0.le hT1 hΛ3
  -- the hypotheses of Laplace's method
  have hfae : AEStronglyMeasurable (n74_f_fc x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_fc
    refine Measurable.ite ?_ ?_ ?_
    · refine measurableSet_Iic.inter (isClosed_eq ?_ continuous_const).measurableSet
      rw [show (fun s : ℝ ↦ fadD x (n74_f_ws + s)) = fun s : ℝ ↦ n74_f_D x (n74_f_ws + s) by
        funext s; rw [n74_f_D_eq hxi]]
      unfold n74_f_D
      exact (z9_differentiable_D hxi).continuous.comp (by fun_prop)
    · refine Measurable.mul ?_ (by fun_prop)
      refine Measurable.cexp (Measurable.div_const ?_ _)
      refine (Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_))
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
        (by fun_prop)
    · exact (n74_f_measurable_Fhat hxi _).const_mul _
  have hTay' : ∀ s : ℝ, |s| ≤ r → ‖n74_f_Vc x s - n74_f_V n74_f_ws -
      I * ((√3 / 2 : ℝ) : ℂ) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    have h := hTay s (hs.trans (min_le_left _ _))
    simp only [mul_one, one_pow, n74_f_V2_ws] at h
    simpa only [n74_f_Vc, hs2, ↓reduceIte] using h
  have hB : (I * ((√3 / 2 : ℝ) : ℂ) * (((T : ℝ) : ℂ) / t)).re ≤ -(2 * (1 / 22)) := by
    rw [hT, ht_def, n74_f_t_ratio hx0]
    simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_im, add_re, add_im]
    have hs3 : 1.7 ≤ √3 := by rw [Real.le_sqrt] <;> norm_num
    nlinarith
  have hfb : ∀ s : ℝ, ‖n74_f_fc x c s‖ ≤
      C * Real.exp ((C + |c|) * |s|) * ‖cexp (n74_f_Vc x s / t)‖ := by
    intro s
    have hE := norm_nonneg (cexp (n74_f_Vc x s / t))
    rcases le_or_gt s 2 with hs | hs
    · refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs).1.trans ?_
      gcongr
      nlinarith [abs_nonneg s]
    · refine (n74_f_fc_ray hxi hx4 h89 harg c hs).trans ?_
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]
      have : (1 + |c|) * s ≤ (C + |c|) * s := by gcongr; linarith
      gcongr
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖n74_f_fc x c s - cexp (n74_f_Vc x s / t) * cexp (c * s)‖ ≤
      C * T * Real.exp (|c| * |s|) * ‖cexp (n74_f_Vc x s / t)‖ := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs2).2.trans ?_
    have hE := norm_nonneg (cexp (n74_f_Vc x s / t))
    have := Real.exp_pos (|c| * |s|)
    have h2 : 2 * CS ≤ C := by linarith
    gcongr
  obtain ⟨hfi, hbd⟩ := hK t ht0 htT |c| c (n74_f_V n74_f_ws) (I * ((√3 / 2 : ℝ) : ℂ)) A3
    (n74_f_Vc x) (n74_f_fc x c) (abs_nonneg c) hΛ3 (by simp) le_rfl hB hfae hTay'
    (n74_f_L1 hx0 ha hb.le hba hab) hfb hfl
  -- the main term
  have hroot : (π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * t))) ^ (1 / 2 : ℂ) =
      (2 * π * n74_d_κ : ℝ) * z9_b x := by
    rw [← n74_f_root hxi]
    congr 1
    have hB0 : I * ((√3 / 2 : ℝ) : ℂ) ≠ 0 := by simp [h3.ne']
    field_simp
    rw [ht_def]; ring
  rw [hroot] at hbd
  have hcM := n74_f_cM_eq hxi hxr c hfi
  have hmain := n74_f_main_term hxi c
  set Q := cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
    (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / t) with hMm
  set q : ℂ := 1 / 48 + c / 2 with hq
  set E := n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x
  have hMm' : Mm = cexp (n74_f_V n74_f_ws / t) * (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x) := by
    rw [hMm]; ring
  have hqn : ‖t * q‖ ≤ (1 / 48 + |c| / 2) * T := by
    rw [norm_mul, mul_comm]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp
  have htqn : ‖t * q‖ ≤ 1 := hqn.trans (by nlinarith)
  have hE1 : ‖cexp (t * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans Real.exp_one_lt_three.le)
  have hE2 : ‖cexp (t * q) - 1‖ ≤ 2 * ((1 / 48 + |c| / 2) * T) :=
    (Complex.norm_exp_sub_one_le htqn).trans (by linarith)
  have hEn : ‖E‖ = n74_d_κ * ‖n74_d_eC x‖ := by
    have : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hsplit : cM x c - E = Q * ((∫ s, n74_f_fc x c s) - Mm) + E * (cexp (t * q) - 1) := by
    rw [hcM, mul_sub, hmain]; ring
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hmain, norm_mul, hEn]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  -- `|t|^{1/2}|e^{V/t}| = c₀‖Mm‖`
  have hsqrt : √T * ‖cexp (n74_f_V n74_f_ws / t)‖ = √(√3 / (4 * π)) * ‖Mm‖ := by
    have hn : ‖π / (-(I * ((√3 / 2 : ℝ) : ℂ)) / (2 * t))‖ = 4 * π * T / √3 := by
      rw [norm_div, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        norm_I, Complex.norm_two, Real.norm_of_nonneg hpi.le, Real.norm_of_nonneg (by positivity)]
      simp only [hT]
      field_simp
      ring
    rw [hMm', ← hroot, norm_mul, lm_norm_sqrt, hn]
    have : √T = √(√3 / (4 * π)) * √(4 * π * T / √3) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [this]; ring
  have hbd' : ‖(∫ s, n74_f_fc x c s) - Mm‖ ≤ |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * ‖Mm‖ := by
    rw [hMm']
    refine hbd.trans ?_
    rw [← hMm', sq_abs]
    have hK' : K ≤ |K| := le_abs_self K
    have h0 : 0 ≤ (1 + c ^ 2) * T := by positivity
    calc K * (1 + c ^ 2) * (T * √T) * ‖cexp (n74_f_V n74_f_ws / t)‖
        = K * ((1 + c ^ 2) * T) * (√T * ‖cexp (n74_f_V n74_f_ws / t)‖) := by ring
      _ ≤ |K| * ((1 + c ^ 2) * T) * (√T * ‖cexp (n74_f_V n74_f_ws / t)‖) := by gcongr
      _ = _ := by rw [hsqrt]; ring
  have heC := norm_nonneg (n74_d_eC x)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul Q, norm_mul E, hEn]
  have hcq : 2 * ((1 / 48 + |c| / 2) * T) ≤ 2 * (1 + c ^ 2) * T := by
    have := n77_s15_abs_le_sq (c := c)
    nlinarith
  have hA : 0 ≤ |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T := by positivity
  calc ‖Q‖ * ‖(∫ s, n74_f_fc x c s) - Mm‖ + n74_d_κ * ‖n74_d_eC x‖ * ‖cexp (t * q) - 1‖
      ≤ ‖Q‖ * (|K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * ‖Mm‖) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by
        gcongr
        exact hE2.trans hcq
    _ = |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * (‖Q‖ * ‖Mm‖) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by ring
    _ ≤ |K| * √(√3 / (4 * π)) * (1 + c ^ 2) * T * (3 * (n74_d_κ * ‖n74_d_eC x‖)) +
          n74_d_κ * ‖n74_d_eC x‖ * (2 * (1 + c ^ 2) * T) := by gcongr
    _ = Kc * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
        rw [hKc, n74_d_t]; ring

end MockTheta.N77
