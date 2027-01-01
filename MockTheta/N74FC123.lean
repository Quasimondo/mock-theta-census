module

public import MockTheta.N74FC123f
public import MockTheta.N74DC13
import Mathlib.Tactic

/-!
# v120 Theorem 123: `N_c = κ·e^{iπc/3}·exp(−i·Cl₂(π/3)/t)·(1 + O(|t|))`

Notation of v118/v120 (`MockTheta.N74DC13`): `t = −2πix`, `b = x^{1/2}`, `κ = 2^{1/2}3^{−1/4}`,
`N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c)` (`n74_d_N`).

The proof (a variant of the text's): Theorem 120 of v110 at `u = (ct + iπ)/(2πb)`
(`n74_f_IC2_N`) on the contour of `MockTheta.N74FC123a` gives
`N_c = e^{−A + iπ/2 + π²/t}(2πb)⁻¹∫F̂₂`, `A = π²/(12t) + iπc − t(1/48 + c/2)`. On the line
`Im w = π` the shift `w = v + 2πi` turns the integrand into `e^{2πic − π²/t}E₀(v)/(1 + e^{s/x})`
(`n74_f_Fhat2_ae`); splitting `1/(1 + e^{s/x}) = 1 − e^{s/x}/(1 + e^{s/x})` on `s ≤ 0`,

`∫F̂₂ = e^{2πic − π²/t}(T₁ − T₂ + T₃) + T₄` (`n74_f_split`),

with `T₁ = ∫_{−∞}^0 E₀(s − iπ) ds` the main term (Cauchy's theorem moves it to the saddle `v₋`,
`n74_f_T1_asymp`) and `T₂`, `T₃` (the segment `0 < s ≤ 2`), `T₄` (the ray) exponentially small
(`n74_f_T2`, `n74_f_T3a`, `n74_f_T3b`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- **The decomposition** `∫F̂₂ = e^{2πic − π²/t}(T₁ − T₂ + T₃) + T₄`, with integrability. -/
theorem n74_f_split (hx0 : x ≠ 0) (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4)
    (hcone : ‖x‖ ≤ 2 * x.re) (hir : x.im ≤ x.re / 2) (c : ℝ)
    (h1 : IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)) (Iic 0))
    (h2 : IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
      (cexp (s / x) / (1 + cexp (s / x)))) (Iic 0))
    (h3 : IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) /
      (1 + cexp (s / x))) (Ioc 0 2))
    (h4 : IntegrableOn (n74_f_Fhat2 x (n74_f_u2 x c)) (Ioi 2)) :
    Integrable (n74_f_Fhat2 x (n74_f_u2 x c)) ∧
    ∫ s, n74_f_Fhat2 x (n74_f_u2 x c) s =
      cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
        ((∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)) -
          (∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
            (cexp (s / x) / (1 + cexp (s / x)))) +
          ∫ s in Ioc (0 : ℝ) 2, n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) /
            (1 + cexp (s / x))) +
      ∫ s in Ioi (2 : ℝ), n74_f_Fhat2 x (n74_f_u2 x c) s := by
  set K := cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x))
  set E := fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)
  set h := fun s : ℝ ↦ K * (E s / (1 + cexp (s / x)))
  have hae := n74_f_Fhat2_ae hxi hx4 hcone c
  -- on `s ≤ 0`
  have hpt0 : ∀ s ∈ Iic (0 : ℝ), h s = K * (E s - E s * (cexp (s / x) / (1 + cexp (s / x)))) := by
    intro s hs
    have hne : 1 + cexp (s / x) ≠ 0 := by
      intro e
      have := n74_f_one_add_exp_left hxi.le hir hs
      rw [e, norm_zero] at this
      linarith [n74_f_exp_pi_bd]
    simp only [h]
    congr 1
    field_simp
    ring
  have hI0 : IntegrableOn h (Iic 0) := by
    have hd : IntegrableOn (fun s ↦ K * (E s - E s * (cexp (s / x) / (1 + cexp (s / x)))))
        (Iic 0) := (h1.sub h2).const_mul K
    exact hd.congr_fun (fun s hs ↦ (hpt0 s hs).symm) measurableSet_Iic
  have hI2 : IntegrableOn h (Ioc 0 2) := h3.const_mul K
  have hIic : IntegrableOn h (Iic 2) := by
    rw [← Iic_union_Ioc_eq_Iic (show (0 : ℝ) ≤ 2 by norm_num)]
    exact hI0.union hI2
  have hF2 : IntegrableOn (n74_f_Fhat2 x (n74_f_u2 x c)) (Iic 2) :=
    hIic.congr_fun_ae (by filter_upwards [hae] with s hs; exact hs.symm)
  have hint : Integrable (n74_f_Fhat2 x (n74_f_u2 x c)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (2 : ℝ))]
    exact hF2.union h4
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := 2)]
  congr 1
  rw [integral_congr_ae hae, ← Iic_union_Ioc_eq_Iic (show (0 : ℝ) ≤ 2 by norm_num),
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hI0 hI2,
    setIntegral_congr_fun measurableSet_Iic hpt0, integral_const_mul, integral_const_mul,
    integral_sub h1 h2]
  ring

/-- The leading term:
`e^{−A + iπ/2 + π²/t}(2πb)⁻¹·e^{2πic − π²/t}·(−i)e^{−cv₊}·2πκb·e^{V(v₋)/t} =
κe^{iπc/3}e^{−iCl₂/t}e^{tq}`. -/
lemma n74_f_main_term2 (hxi : 0 < x.im) (c : ℝ) :
    cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
        π ^ 2 / z7_t x)) * (2 * π * z9_b x)⁻¹ *
      cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
      ((-I) * cexp (-(c * n74_f_ws)) * (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x *
        cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x)))) =
    n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x * cexp (-2 * π * I * x * (1 / 48 + c / 2)) := by
  have hx0 := z9_ne_zero hxi
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hb' := z9_b_ne_zero hxi
  have h1 : (2 * π * z9_b x)⁻¹ * ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x = n74_d_κ := by
    push_cast; field_simp
  have hI : -I = cexp (-(π * I / 2)) := by
    rw [show -(π * I / 2) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [n74_d_fC, n74_d_t, n74_f_V_vm, hI]
  calc _ = ((2 * π * z9_b x)⁻¹ * ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x) *
        (cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
          π ^ 2 / z7_t x)) * cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) *
          cexp (-(π * I / 2)) * cexp (-(c * n74_f_ws)) *
          cexp (((π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I) / (-2 * π * I * x))) := by ring
    _ = n74_d_κ * cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) -
          π * I / 2 - π ^ 2 / z7_t x) + (2 * π * I * c - π ^ 2 / (-2 * π * I * x)) +
          -(π * I / 2) + -(c * n74_f_ws) +
          ((π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I) / (-2 * π * I * x)) := by
        rw [h1]; simp only [Complex.exp_add]
    _ = n74_d_κ * cexp (π * I * c / 3 + -(I * (Cl2 (π / 3) : ℂ) / (-2 * π * I * x)) +
          -2 * π * I * x * (1 / 48 + c / 2)) := by
        congr 2
        rw [z7_t, n74_f_ws]
        field_simp
        ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_add]; ring

/-- `e^{−δ/T} ≤ (2π/δ²)·T·B` for `T = 2πB²`, `0 < B ≤ 1/2`. -/
lemma n74_f_small {δ T B : ℝ} (hδ : 0 < δ) (hT : T = 2 * π * B ^ 2) (hB0 : 0 < B)
    (hB : B ≤ 1 / 2) : Real.exp (-δ / T) ≤ 2 * π / δ ^ 2 * T * B := by
  have hpi := Real.pi_pos
  have hT0 : 0 < T := by rw [hT]; positivity
  have h := n74_f_exp_neg_le (div_pos hδ hT0)
  rw [neg_div]
  refine h.trans ?_
  rw [div_pow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have hBB : B ^ 2 ≤ B / 2 := by nlinarith
  have : T ^ 2 ≤ π * T * B := by
    calc T ^ 2 = T * (2 * π * B ^ 2) := by rw [← hT]; ring
      _ ≤ T * (2 * π * (B / 2)) := by gcongr
      _ = π * T * B := by ring
  have e : 2 * π / δ ^ 2 * T * B * δ ^ 2 = 2 * (π * T * B) := by field_simp
  rw [e]
  linarith

/-- **v120 Theorem 123**: for every real `c`, uniformly for `0 < arg x ≤ arctan ½`,
`N_c = κ·e^{iπc/3}·exp(−i·Cl₂(π/3)/t)·(1 + O(|t|))`, `t = −2πix`, `κ = 2^{1/2}3^{−1/4}`;
in the form `n74_d_thm123` of `MockTheta.N74DC13`.
[formalises: v120 Theorem 123] -/
theorem n74_f_thm123 : n74_d_thm123 := by
  intro c
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨T₀, hT₀, K₁, hK₁⟩ := n74_f_T1_asymp c
  obtain ⟨C₂, hC₂0, hC₂⟩ := n74_f_T2 c
  obtain ⟨C₃, hC₃0, hC₃⟩ := n74_f_T3a c
  obtain ⟨C₄, hC₄0, hC₄⟩ := n74_f_T3b c
  set Qb : ℝ := 1 / 48 + |c| / 2 with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  have hc0 := abs_nonneg c
  set ρ : ℝ := min (min T₀ (π / 2)) (min (min (4 / (|c| + 1)) (π / (2 + |c|))) (1 / (Qb + 1)))
    with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  refine ⟨3 * n74_d_κ * |K₁| + 134 * C₂ + 4 * C₃ + C₄ + 2 * n74_d_κ * Qb, ρ / (2 * π),
    by positivity, fun x hx0 h0 h1 hxρ ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  have htn : ‖-2 * π * I * x‖ = T := n74_d_t_norm x
  have hTρ : T ≤ ρ := by rw [hT]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have hT₀' : T ≤ T₀ := hTρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTpi : T ≤ π / 2 := hTρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT4 : T ≤ 4 / (|c| + 1) :=
    hTρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hTπ : T ≤ π / (2 + |c|) :=
    hTρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hTQ : T ≤ 1 / (Qb + 1) := hTρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have : 2 * π * ‖x‖ ≤ π / 2 := hTpi
    nlinarith
  have hc4 : (|c| + 1) * (2 * π * ‖x‖) ≤ 4 := by
    rw [le_div_iff₀ (by positivity)] at hT4; linarith
  have hcπ : (2 + |c|) * (2 * π * ‖x‖) ≤ π := by
    rw [le_div_iff₀ (by positivity)] at hTπ; linarith
  have htq : Qb * T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hTQ; nlinarith
  have hir : x.im ≤ x.re / 2 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : x.im / ‖x‖ * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : x.re / ‖x‖ / 2 * ‖x‖ = x.re / 2 := by field_simp
    linarith
  -- the pieces
  obtain ⟨hI2, hB2⟩ := hC₂ x hx0 h0 h1 hx4 hc4
  obtain ⟨hI3, hB3⟩ := hC₃ x hx0 h0 h1 hx4
  obtain ⟨hI4, hB4⟩ := hC₄ x hx0 h0 h1 hx4 hcπ
  have hB1 := hK₁ x hx0 h0 h1 hx4 (htn.le.trans hT₀')
  have hI1 := n74_f_E0_integrableOn hx0 hxi hx4 harg c (y₀ := -π) (by simp [abs_of_pos hpi])
  have hI1' : IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)) (Iic 0) :=
    hI1
  obtain ⟨hint, hsplit⟩ := n74_f_split hx0 hxi hx4 hcone hir c hI1' hI2 hI3 hI4
  have hN := n74_f_IC2_N hxi hxr c hint
  -- notation
  set Bx := π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
    π ^ 2 / z7_t x
  set Q := cexp (-Bx) * (2 * π * z9_b x)⁻¹
  set K := cexp (2 * π * I * c - π ^ 2 / (-2 * π * I * x))
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))
  set m1 := (-I) * cexp (-(c * n74_f_ws)) * Mm
  set T1 := ∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)
  set T2 := ∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
    (cexp (s / x) / (1 + cexp (s / x)))
  set T3 := ∫ s in Ioc (0 : ℝ) 2, n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) /
    (1 + cexp (s / x))
  set T4 := ∫ s in Ioi (2 : ℝ), n74_f_Fhat2 x (n74_f_u2 x c) s
  set q : ℂ := 1 / 48 + c / 2 with hq
  set Ec := n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hmain : Q * K * m1 = Ec * cexp (-2 * π * I * x * q) := n74_f_main_term2 hxi c
  have hNeq : n74_d_N x c = Q * (K * (T1 - T2 + T3) + T4) := by
    have hB : cexp Bx ≠ 0 := Complex.exp_ne_zero _
    have : n74_d_N x c = cexp (-Bx) * (cexp Bx * n74_d_N x c) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [this, ← hN, hsplit]; ring
  -- sizes
  have hqn : ‖q‖ ≤ Qb := by
    refine (norm_add_le _ _).trans ?_
    simp [hQb]
  have htq' : ‖-2 * π * I * x * q‖ ≤ T * Qb := by
    rw [norm_mul, htn]; exact mul_le_mul_of_nonneg_left hqn hT0.le
  have htqn : ‖-2 * π * I * x * q‖ ≤ 1 := by linarith
  have hE1 : ‖cexp (-2 * π * I * x * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans (by linarith [Real.exp_one_lt_d9]))
  have hE2 : ‖cexp (-2 * π * I * x * q) - 1‖ ≤ 2 * (Qb * T) := by
    refine (Complex.norm_exp_sub_one_le htqn).trans ?_
    linarith
  have hEn : ‖Ec‖ = n74_d_κ * ‖n74_d_fC x‖ := by
    have : ‖cexp (π * I * c / 3)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hfC := norm_nonneg (n74_d_fC x)
  set R := ‖Q‖ * ‖K‖ * ‖Mm‖ with hR
  have hm1 : ‖m1‖ = ‖Mm‖ := by
    have : ‖cexp (-(c * n74_f_ws))‖ = 1 := by
      rw [Complex.norm_exp, n74_f_ws_eq]; simp
    simp only [m1, norm_mul, norm_neg, norm_I, this, one_mul]
  have hRle : R ≤ 3 * (n74_d_κ * ‖n74_d_fC x‖) := by
    have : R = ‖Ec‖ * ‖cexp (-2 * π * I * x * q)‖ := by
      rw [hR, ← hm1, ← norm_mul, ← norm_mul, hmain, norm_mul]
    rw [this, hEn]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le hfC)
    linarith
  have hB0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 (z9_b_ne_zero hxi)
  have hbsq : ‖z9_b x‖ ^ 2 = ‖x‖ := n74_f_norm_b_sq hxi
  have hTb : T = 2 * π * ‖z9_b x‖ ^ 2 := by rw [hbsq]
  have hb12 : ‖z9_b x‖ ≤ 1 / 2 :=
    (pow_le_pow_iff_left₀ hB0.le (by norm_num) two_ne_zero).1 (by rw [hbsq]; linarith)
  have hMm : ‖Mm‖ = 2 * π * n74_d_κ * ‖z9_b x‖ * M := by
    simp only [Mm, M, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      (0 : ℝ) ≤ 2 * π * n74_d_κ)]
  -- the exponentially small terms
  have hsmall : ∀ {δ C₀ : ℝ}, 0 < δ → 0 ≤ C₀ → ‖Q‖ * ‖K‖ * (C₀ * Real.exp (-δ / T) * M) ≤
      3 * C₀ / δ ^ 2 * T * ‖n74_d_fC x‖ := by
    intro δ C₀ hδ hC₀
    have hs := n74_f_small hδ hTb hB0 hb12
    have hQK := mul_nonneg (norm_nonneg Q) (norm_nonneg K)
    have hM := norm_nonneg (cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x)))
    calc ‖Q‖ * ‖K‖ * (C₀ * Real.exp (-δ / T) * M)
        ≤ ‖Q‖ * ‖K‖ * (C₀ * (2 * π / δ ^ 2 * T * ‖z9_b x‖) * M) := by gcongr
      _ = C₀ * T / (δ ^ 2 * n74_d_κ) * R := by
          rw [hR, hMm]; field_simp
      _ ≤ C₀ * T / (δ ^ 2 * n74_d_κ) * (3 * (n74_d_κ * ‖n74_d_fC x‖)) := by gcongr
      _ = 3 * C₀ / δ ^ 2 * T * ‖n74_d_fC x‖ := by field_simp
  have hK4 : ‖Q‖ * (C₄ * Real.exp (-8 / T) *
      ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖) =
      ‖Q‖ * ‖K‖ * (C₄ * Real.exp (-8 / T) * M) := by
    have e1 : ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖ =
        M * ‖cexp (-(π ^ 2 / (-2 * π * I * x)))‖ := by
      rw [← norm_mul, ← Complex.exp_add]; congr 2; ring
    have e2 : ‖K‖ = ‖cexp (-(π ^ 2 / (-2 * π * I * x)))‖ := by
      simp only [K, sub_eq_add_neg, Complex.exp_add, norm_mul]
      have : ‖cexp (2 * π * I * c)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [this, one_mul]
    rw [e1, e2]; ring
  -- the estimate
  have hsplitN : n74_d_N x c - Ec = Q * K * (T1 - m1) - Q * K * T2 + Q * K * T3 + Q * T4 +
      Ec * (cexp (-2 * π * I * x * q) - 1) := by
    rw [hNeq]; linear_combination hmain
  rw [hsplitN, n74_d_t, htn]
  have n1 : ‖Q * K * (T1 - m1)‖ ≤ 3 * n74_d_κ * |K₁| * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    have hb1 : ‖T1 - m1‖ ≤ |K₁| * T * ‖Mm‖ := by
      refine hB1.trans ?_
      rw [htn]; gcongr; exact le_abs_self K₁
    calc ‖Q‖ * ‖K‖ * ‖T1 - m1‖ ≤ ‖Q‖ * ‖K‖ * (|K₁| * T * ‖Mm‖) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = |K₁| * T * R := by rw [hR]; ring
      _ ≤ |K₁| * T * (3 * (n74_d_κ * ‖n74_d_fC x‖)) := by gcongr
      _ = _ := by ring
  have n2 : ‖Q * K * T2‖ ≤ 134 * C₂ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T2‖ ≤ ‖Q‖ * ‖K‖ * (C₂ * Real.exp (-(3 / 20) / T) * M) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ ≤ 3 * C₂ / (3 / 20) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₂0
      _ ≤ _ := by
          have : 3 * C₂ / (3 / 20) ^ 2 ≤ 134 * C₂ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          gcongr
  have n3 : ‖Q * K * T3‖ ≤ 4 * C₃ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T3‖ ≤ ‖Q‖ * ‖K‖ * (C₃ * Real.exp (-(89 / 100) / T) * M) :=
          mul_le_mul_of_nonneg_left hB3 (by positivity)
      _ ≤ 3 * C₃ / (89 / 100) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₃0
      _ ≤ _ := by
          have : 3 * C₃ / (89 / 100) ^ 2 ≤ 4 * C₃ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          gcongr
  have n4 : ‖Q * T4‖ ≤ C₄ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul]
    calc ‖Q‖ * ‖T4‖ ≤ ‖Q‖ * (C₄ * Real.exp (-8 / T) *
          ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖) :=
          mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = ‖Q‖ * ‖K‖ * (C₄ * Real.exp (-8 / T) * M) := hK4
      _ ≤ 3 * C₄ / 8 ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₄0
      _ ≤ _ := by
          have : 3 * C₄ / 8 ^ 2 ≤ C₄ := by rw [div_le_iff₀ (by norm_num)]; linarith
          gcongr
  have n5 : ‖Ec * (cexp (-2 * π * I * x * q) - 1)‖ ≤ 2 * n74_d_κ * Qb * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, hEn]
    calc n74_d_κ * ‖n74_d_fC x‖ * ‖cexp (-2 * π * I * x * q) - 1‖
        ≤ n74_d_κ * ‖n74_d_fC x‖ * (2 * (Qb * T)) := by gcongr
      _ = _ := by ring
  calc ‖Q * K * (T1 - m1) - Q * K * T2 + Q * K * T3 + Q * T4 +
        Ec * (cexp (-2 * π * I * x * q) - 1)‖
      ≤ ‖Q * K * (T1 - m1)‖ + ‖Q * K * T2‖ + ‖Q * K * T3‖ + ‖Q * T4‖ +
          ‖Ec * (cexp (-2 * π * I * x * q) - 1)‖ := by
        have h1 := norm_add_le (Q * K * (T1 - m1) - Q * K * T2 + Q * K * T3 + Q * T4)
          (Ec * (cexp (-2 * π * I * x * q) - 1))
        have h2 := norm_add_le (Q * K * (T1 - m1) - Q * K * T2 + Q * K * T3) (Q * T4)
        have h3 := norm_add_le (Q * K * (T1 - m1) - Q * K * T2) (Q * K * T3)
        have h4 := norm_sub_le (Q * K * (T1 - m1)) (Q * K * T2)
        linarith
    _ ≤ 3 * n74_d_κ * |K₁| * T * ‖n74_d_fC x‖ + 134 * C₂ * T * ‖n74_d_fC x‖ +
          4 * C₃ * T * ‖n74_d_fC x‖ + C₄ * T * ‖n74_d_fC x‖ +
          2 * n74_d_κ * Qb * T * ‖n74_d_fC x‖ := by gcongr
    _ = _ := by ring

end MockTheta.N74
