module

public import MockTheta.N74MT1
public import MockTheta.N74MT23
public import MockTheta.N74FC123
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the bound for `N_c`, uniformly for `−0.2/|t| ≤ c ≤ 0`

Notation of `MockTheta.N74FC123`: `N_c = n74_d_N x c = e^{−A + iπ/2 + π²/t}(2πb)⁻¹∫F̂₂` with
`∫F̂₂ = e^{2πic − π²/t}(T₁ − T₂ + T₃) + T₄` (`n74_f_split`).

* `n74_m_Nc_le`: **`|N_c| ≤ C·|exp(−i·Cl₂/t)| = C·exp(Cl₂·cos ε/|t|)`** uniformly for
  `0 < arg x ≤ arctan ½`, `|x|` small and `−0.2/|t| ≤ c ≤ 0`; from `|T₁| ≤ C|t|^{1/2}M`
  (`n74_m_T1_le`) and the exponentially small `T₂`, `T₃`, `T₄` (`MockTheta.N74MT23`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

/-- **v121 Lemma P102 (ii), the bound for `N_c`.** -/
theorem n74_m_Nc_le : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
    ‖n74_d_N x c‖ ≤ C * ‖n74_d_fC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨C₁, hC₁0, hC₁⟩ := n74_m_T1_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := n74_m_T2
  obtain ⟨C₃, hC₃0, hC₃⟩ := n74_m_T3a
  obtain ⟨C₄, hC₄0, hC₄⟩ := n74_m_T3b
  refine ⟨3 * C₁ * √(2 * π) / (2 * π) + 134 * C₂ + 4 * C₃ + C₄, 1 / (8 * π), by positivity,
    by positivity, fun x hx0 h0 h1 hxρ c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  have htn : ‖-2 * π * I * x‖ = T := n74_d_t_norm x
  have hT4 : T ≤ 1 / 4 := by
    rw [hT]; rw [le_div_iff₀ (by positivity)] at hxρ; nlinarith
  have hx4 : ‖x‖ ≤ 1 / 4 := by have := Real.pi_gt_three; nlinarith
  have hcT' : -c * T ≤ 0.2 := by rw [← htn]; exact hcT
  have habs : |c| = -c := abs_of_nonpos hc
  have hc4 : (|c| + 1) * (2 * π * ‖x‖) ≤ 4 := by rw [habs, ← hT]; nlinarith
  have hcπ : 2 * (2 * π * ‖x‖) ≤ π := by rw [← hT]; nlinarith
  set Qb : ℝ := 1 / 48 + |c| / 2 with hQb
  have htq : Qb * T ≤ 1 := by rw [hQb, habs]; nlinarith
  have hir : x.im ≤ x.re / 2 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : x.im / ‖x‖ * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : x.re / ‖x‖ / 2 * ‖x‖ = x.re / 2 := by field_simp
    linarith
  -- the pieces
  obtain ⟨hI2, hB2⟩ := hC₂ c x hx0 h0 h1 hx4 hc4
  obtain ⟨hI3, hB3⟩ := hC₃ c hc x hx0 h0 h1 hx4
  obtain ⟨hI4, hB4⟩ := hC₄ c hc x hx0 h0 h1 hx4 hcπ
  have hB1 := hC₁ x hx0 h0 h1 (by rw [htn]; exact hT4) c hc hcT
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
  have hQKM : ‖Q‖ * ‖K‖ * M * (2 * π * ‖z9_b x‖) ≤ 3 * ‖n74_d_fC x‖ := by
    have h : ‖Q‖ * ‖K‖ * M * (2 * π * ‖z9_b x‖) * n74_d_κ ≤ 3 * ‖n74_d_fC x‖ * n74_d_κ := by
      have e : ‖Q‖ * ‖K‖ * M * (2 * π * ‖z9_b x‖) * n74_d_κ = R := by rw [hR, hMm]; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right h hκ
  -- the exponentially small terms
  have hsmall : ∀ {δ C₀ : ℝ}, 0 < δ → 0 ≤ C₀ → ‖Q‖ * ‖K‖ * (C₀ * Real.exp (-δ / T) * M) ≤
      3 * C₀ / δ ^ 2 * T * ‖n74_d_fC x‖ := by
    intro δ C₀ hδ hC₀
    have hs := n74_f_small hδ hTb hB0 hb12
    have hQK := mul_nonneg (norm_nonneg Q) (norm_nonneg K)
    have hM := norm_nonneg (cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x)))
    calc ‖Q‖ * ‖K‖ * (C₀ * Real.exp (-δ / T) * M)
        ≤ ‖Q‖ * ‖K‖ * (C₀ * (2 * π / δ ^ 2 * T * ‖z9_b x‖) * M) := by gcongr
      _ = C₀ * T / δ ^ 2 * (‖Q‖ * ‖K‖ * M * (2 * π * ‖z9_b x‖)) := by
          field_simp
      _ ≤ C₀ * T / δ ^ 2 * (3 * ‖n74_d_fC x‖) := by gcongr
      _ = 3 * C₀ / δ ^ 2 * T * ‖n74_d_fC x‖ := by ring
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
  have hT1' : T ≤ 1 := by linarith
  have n1 : ‖Q * K * T1‖ ≤ 3 * C₁ * √(2 * π) / (2 * π) * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    have hb1 : ‖T1‖ ≤ C₁ * √T * M := by rw [← htn]; exact hB1
    have hsqT : √T = √(2 * π) * ‖z9_b x‖ := by
      rw [hT, ← hbsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hB0.le]
    calc ‖Q‖ * ‖K‖ * ‖T1‖ ≤ ‖Q‖ * ‖K‖ * (C₁ * √T * M) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = C₁ * √(2 * π) / (2 * π) * (‖Q‖ * ‖K‖ * M * (2 * π * ‖z9_b x‖)) := by
          rw [hsqT]; field_simp
      _ ≤ C₁ * √(2 * π) / (2 * π) * (3 * ‖n74_d_fC x‖) := by gcongr
      _ = _ := by ring
  have n2 : ‖Q * K * T2‖ ≤ 134 * C₂ * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T2‖ ≤ ‖Q‖ * ‖K‖ * (C₂ * Real.exp (-(3 / 20) / T) * M) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ ≤ 3 * C₂ / (3 / 20) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₂0
      _ ≤ 3 * C₂ / (3 / 20) ^ 2 * 1 * ‖n74_d_fC x‖ := by gcongr
      _ ≤ _ := by
          have : 3 * C₂ / (3 / 20) ^ 2 ≤ 134 * C₂ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          rw [mul_one]; gcongr
  have n3 : ‖Q * K * T3‖ ≤ 4 * C₃ * ‖n74_d_fC x‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Q‖ * ‖K‖ * ‖T3‖ ≤ ‖Q‖ * ‖K‖ * (C₃ * Real.exp (-(89 / 100) / T) * M) :=
          mul_le_mul_of_nonneg_left hB3 (by positivity)
      _ ≤ 3 * C₃ / (89 / 100) ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₃0
      _ ≤ 3 * C₃ / (89 / 100) ^ 2 * 1 * ‖n74_d_fC x‖ := by gcongr
      _ ≤ _ := by
          have : 3 * C₃ / (89 / 100) ^ 2 ≤ 4 * C₃ := by
            rw [div_le_iff₀ (by norm_num)]; linarith
          rw [mul_one]; gcongr
  have n4 : ‖Q * T4‖ ≤ C₄ * ‖n74_d_fC x‖ := by
    rw [norm_mul]
    calc ‖Q‖ * ‖T4‖ ≤ ‖Q‖ * (C₄ * Real.exp (-8 / T) *
          ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖) :=
          mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = ‖Q‖ * ‖K‖ * (C₄ * Real.exp (-8 / T) * M) := hK4
      _ ≤ 3 * C₄ / 8 ^ 2 * T * ‖n74_d_fC x‖ := hsmall (by norm_num) hC₄0
      _ ≤ 3 * C₄ / 8 ^ 2 * 1 * ‖n74_d_fC x‖ := by gcongr
      _ ≤ _ := by
          have : 3 * C₄ / 8 ^ 2 ≤ C₄ := by rw [div_le_iff₀ (by norm_num)]; linarith
          rw [mul_one]; gcongr
  rw [hNeq]
  have e : Q * (K * (T1 - T2 + T3) + T4) = Q * K * T1 - Q * K * T2 + Q * K * T3 + Q * T4 := by
    ring
  rw [e]
  calc ‖Q * K * T1 - Q * K * T2 + Q * K * T3 + Q * T4‖
      ≤ ‖Q * K * T1‖ + ‖Q * K * T2‖ + ‖Q * K * T3‖ + ‖Q * T4‖ := by
        have h2 := norm_add_le (Q * K * T1 - Q * K * T2 + Q * K * T3) (Q * T4)
        have h3 := norm_add_le (Q * K * T1 - Q * K * T2) (Q * K * T3)
        have h4 := norm_sub_le (Q * K * T1) (Q * K * T2)
        linarith
    _ ≤ 3 * C₁ * √(2 * π) / (2 * π) * ‖n74_d_fC x‖ + 134 * C₂ * ‖n74_d_fC x‖ +
          4 * C₃ * ‖n74_d_fC x‖ + C₄ * ‖n74_d_fC x‖ := by gcongr
    _ = _ := by ring

end MockTheta.N74
