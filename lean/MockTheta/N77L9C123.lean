module

public import MockTheta.N74FC123
public import MockTheta.N77L9T1
public import MockTheta.N77L9C123e
public import MockTheta.N77L9C123f
import Mathlib.Tactic

/-!
# v120 Theorem 123 on the sector `0 < arg x ≤ arctan(4/5)`

The proof of `MockTheta.N74FC123` (Theorem 120 at `u = (ct + iπ)/(2πb)`, the shift `w = v + 2πi`,
`∫F̂₂ = e^{2πic − π²/t}(T₁ − T₂ + T₃) + T₄`) for `tan(arg x) ≤ 4/5`, with `T₁` from
`n77_l9_T1_asymp`, `T₂`, `T₃` from `n77_l9_T2`, `n77_l9_T3a` and `T₄` from `n77_l9_T3b`.

* `n77_l9_thm123P`, `n77_l9_thm123`: `N_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))` uniformly for
  `0 < arg x ≤ arctan(4/5)`, for every real `c`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- **Theorem 123 of v120 on `0 < arg x ≤ arctan(4/5)`**: for every real `c`, uniformly for
`0 < arg x ≤ arctan(4/5)`, `N_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`. -/
def n77_l9_thm123P : Prop :=
  ∀ c : ℝ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ Real.arctan (4 / 5) →
    ‖x‖ ≤ r₀ → ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      C * ‖n74_d_t x‖ * ‖n74_d_fC x‖

/-- **The decomposition** `∫F̂₂ = e^{2πic − π²/t}(T₁ − T₂ + T₃) + T₄`, with integrability. -/
theorem n77_l9_split (hx0 : x ≠ 0) (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4)
    (hcone : ‖x‖ ≤ 2 * x.re) (hir : x.im ≤ 4 * x.re / 5) (c : ℝ)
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
      have := n77_l9_one_add_exp_left hxi.le hir hs
      rw [e, norm_zero] at this
      linarith [n77_l9_exp_bd]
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

/-- **v120 Theorem 123 on `0 < arg x ≤ arctan(4/5)`**: for every real `c`, uniformly for
`0 < arg x ≤ arctan(4/5)`, `N_c = κ·e^{iπc/3}·exp(−i·Cl₂(π/3)/t)·(1 + O(|t|))`. -/
theorem n77_l9_thm123 : n77_l9_thm123P := by
  intro c
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨T₀, hT₀, K₁, hK₁⟩ := n77_l9_T1_asymp c
  obtain ⟨C₂, hC₂0, hC₂⟩ := n77_l9_T2 c
  obtain ⟨C₃, hC₃0, hC₃⟩ := n77_l9_T3a c
  obtain ⟨C₄, hC₄0, hC₄⟩ := n77_l9_T3b c
  set Qb : ℝ := 1 / 48 + |c| / 2 with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  have hc0 := abs_nonneg c
  set ρ : ℝ := min (min T₀ (π / 2)) (min (min (3 / (|c| + 1)) (π / (2 + |c|))) (1 / (Qb + 1)))
    with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
  refine ⟨3 * n74_d_κ * |K₁| + 147 * C₂ + 5 * C₃ + C₄ + 2 * n74_d_κ * Qb, ρ / (2 * π),
    by positivity, fun x hx0 h0 h1 hxρ ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  have htn : ‖-2 * π * I * x‖ = T := n74_d_t_norm x
  have hTρ : T ≤ ρ := by rw [hT]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have hT₀' : T ≤ T₀ := hTρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTpi : T ≤ π / 2 := hTρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT4 : T ≤ 3 / (|c| + 1) :=
    hTρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hTπ : T ≤ π / (2 + |c|) :=
    hTρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hTQ : T ≤ 1 / (Qb + 1) := hTρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    have : 2 * π * ‖x‖ ≤ π / 2 := hTpi
    nlinarith
  have hc4 : (|c| + 1) * (2 * π * ‖x‖) ≤ 3 := by
    rw [le_div_iff₀ (by positivity)] at hT4; linarith
  have hcπ : (2 + |c|) * (2 * π * ‖x‖) ≤ π := by
    rw [le_div_iff₀ (by positivity)] at hTπ; linarith
  have htq : Qb * T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hTQ; nlinarith
  have hir : x.im ≤ 4 * x.re / 5 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : x.im / ‖x‖ * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : 4 * (x.re / ‖x‖) / 5 * ‖x‖ = 4 * x.re / 5 := by field_simp
    linarith
  -- the pieces
  obtain ⟨hI2, hB2⟩ := hC₂ x hx0 h0 h1 hx4 hc4
  obtain ⟨hI3, hB3⟩ := hC₃ x hx0 h0 h1 hx4
  obtain ⟨hI4, hB4⟩ := hC₄ x hx0 h0 h1 hx4 hcπ
  have hB1 := hK₁ x hx0 h0 h1 hx4 (htn.le.trans hT₀')
  have hI1 := n74_f_E0_integrableOn hx0 hxi hx4 harg c (y₀ := -π) (by simp [abs_of_pos hpi])
  have hI1' : IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I)) (Iic 0) :=
    hI1
  obtain ⟨hint, hsplit⟩ := n77_l9_split hx0 hxi hx4 hcone hir c hI1' hI2 hI3 hI4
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
  have hK4 : ‖Q‖ * (C₄ * Real.exp (-7 / T) *
      ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖) =
      ‖Q‖ * ‖K‖ * (C₄ * Real.exp (-7 / T) * M) := by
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
  have n2 : ‖Q * K * T2‖ ≤ 147 * C₂ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T2‖ ≤ ‖Q‖ * ‖K‖ * (C₂ * Real.exp (-(1 / 7) / T) * M) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ ≤ 3 * C₂ / (1 / 7) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₂0
      _ ≤ _ := by
          have : 3 * C₂ / (1 / 7) ^ 2 ≤ 147 * C₂ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          gcongr
  have n3 : ‖Q * K * T3‖ ≤ 5 * C₃ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T3‖ ≤ ‖Q‖ * ‖K‖ * (C₃ * Real.exp (-(39 / 50) / T) * M) :=
          mul_le_mul_of_nonneg_left hB3 (by positivity)
      _ ≤ 3 * C₃ / (39 / 50) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₃0
      _ ≤ _ := by
          have : 3 * C₃ / (39 / 50) ^ 2 ≤ 5 * C₃ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          gcongr
  have n4 : ‖Q * T4‖ ≤ C₄ * T * ‖n74_d_fC x‖ := by
    rw [norm_mul]
    calc ‖Q‖ * ‖T4‖ ≤ ‖Q‖ * (C₄ * Real.exp (-7 / T) *
          ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖) :=
          mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = ‖Q‖ * ‖K‖ * (C₄ * Real.exp (-7 / T) * M) := hK4
      _ ≤ 3 * C₄ / 7 ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₄0
      _ ≤ _ := by
          have : 3 * C₄ / 7 ^ 2 ≤ C₄ := by rw [div_le_iff₀ (by norm_num)]; linarith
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
    _ ≤ 3 * n74_d_κ * |K₁| * T * ‖n74_d_fC x‖ + 147 * C₂ * T * ‖n74_d_fC x‖ +
          5 * C₃ * T * ‖n74_d_fC x‖ + C₄ * T * ‖n74_d_fC x‖ +
          2 * n74_d_κ * Qb * T * ‖n74_d_fC x‖ := by gcongr
    _ = _ := by ring

end MockTheta.N77
