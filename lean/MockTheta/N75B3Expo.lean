module

public import MockTheta.N71FExpo
import Mathlib.Tactic

/-!
# The exponents of the sector at `q = −1` below `x* = V/16 + 4V/65` (v220, Theorem 233)

The proof of Theorem 231 of v218 in `MockTheta/N71F*.lean` bounds every exponent of the sector at
`q = −1` by `0.1265`; Theorem 233 of v220 needs `x* = V/16 + 4V/65 = 0.125892` (the edge
`σ = 8`), since `x*/t_n = (1/4 + 16/65)√V·√n < 0.4999√n` with `t_n = √V/(4√n)` and
`(1/4 + 16/65)√V ≤ 0.49986`. Here the exponents `n71_f_E2`, `E3`, `E4`, `E5`, `E7`, `E8` of
`MockTheta/N71FExpo.lean` are proved with `x*` (`n75_b3_xs`) in the place of `0.1265`; for `E5`
(`0.4 ≤ σ ≤ 8`, largest value `0.12207` at `σ = 8`) with a new tangent certificate on ten
intervals (tangents of `log` at `e^q`, `q ∈ {−½, −¼, 0, ¼, ½, ¾, 1}`).
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N71

/-- `x* = V/16 + a(8) = V/16 + 4V/65`, the largest exponent of the sector at `q = −1`. -/
def n75_b3_xs : ℝ := Vcl / 16 + Vcl * (8 / (2 * (1 + 8 ^ 2)))

lemma n75_b3_xs_eq : n75_b3_xs = Vcl * (1 / 16 + 4 / 65) := by unfold n75_b3_xs; ring

lemma n75_b3_xs_lo : 0.1258 ≤ n75_b3_xs := by
  have := n71_f_V_ge; rw [n75_b3_xs_eq]; nlinarith

lemma n75_b3_xs_hi : n75_b3_xs ≤ 0.1259 := by
  have := Vcl_le'; rw [n75_b3_xs_eq]; nlinarith

lemma n75_b3_xs_s : n75_b3_xs = √Vcl ^ 2 * (1 / 16 + 8 / (2 * (1 + 8 ^ 2))) := by
  rw [n71_f_s_sq]; unfold n75_b3_xs; ring

lemma n75_b3_E2 : Vcl / 16 + 0.035 ≤ n75_b3_xs := by
  have := n71_f_V_ge; rw [n75_b3_xs_eq]; linarith

lemma n75_b3_E3 : Vcl / 16 + Vcl * 8 / (2 * (1 + 8 ^ 2)) ≤ n75_b3_xs :=
  le_of_eq (by unfold n75_b3_xs; ring)

/-! ### `e^{−q}` for `q = ±¼, ¾` -/

lemma n75_b3_e14_lo : 1.28402 ≤ Real.exp (1 / 4) := by
  by_contra h; push Not at h
  have h0 := Real.exp_pos (1 / 4)
  have e : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_gt_d9
  have : Real.exp (1 / 4) ^ 4 < 1.28402 ^ 4 := by gcongr
  nlinarith

lemma n75_b3_e14_hi : Real.exp (1 / 4) ≤ 1.28403 := by
  by_contra h; push Not at h
  have e : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_lt_d9
  have : 1.28403 ^ 4 < Real.exp (1 / 4) ^ 4 := by gcongr
  nlinarith

lemma n75_b3_exp_qm14 : Real.exp (-(-1 / 4)) ≤ 1.28403 := by
  rw [show -(-1 / 4 : ℝ) = 1 / 4 by norm_num]; exact n75_b3_e14_hi

lemma n75_b3_exp_q14 : Real.exp (-(1 / 4)) ≤ 0.77881 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := n75_b3_e14_lo; linarith

lemma n75_b3_exp_q34 : Real.exp (-(3 / 4)) ≤ 0.47238 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have e : Real.exp (3 / 4) = Real.exp (1 / 4) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h := n75_b3_e14_lo
  have : (1.28402 : ℝ) ^ 3 ≤ Real.exp (1 / 4) ^ 3 := by gcongr
  linarith

/-! ### The exponent `e^{−γ/|τ|}` -/

/-- `V/16 + a(σ) − γ(σ)/m ≤ x*` for `0 ≤ σ ≤ 8` (`≤ V/8 − 0.02/m`). -/
lemma n75_b3_E4 {σ : ℝ} (h0 : 0 ≤ σ) (h8 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) - n71_gam σ / √(1 + σ ^ 2) ≤ n75_b3_xs := by
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  set m := √(1 + σ ^ 2)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have hm8 : m ≤ 8.07 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hg : Vcl * σ / (2 * m) - Vcl * m / 16 + 0.02 ≤ n71_gam σ := by
    unfold n71_gam; linarith [le_max_right 0 (Vcl * σ / (2 * m) - Vcl * m / 16)]
  have e1 : Vcl * σ / (2 * (1 + σ ^ 2)) = (Vcl * σ / (2 * m)) / m := by
    rw [← hm2]; field_simp
  have hgm : (Vcl * σ / (2 * m) - Vcl * m / 16 + 0.02) / m ≤ n71_gam σ / m :=
    div_le_div_of_nonneg_right hg hm0.le
  have e2 : (Vcl * σ / (2 * m) - Vcl * m / 16 + 0.02) / m =
      (Vcl * σ / (2 * m)) / m - Vcl / 16 + 0.02 / m := by field_simp
  have h3 : 0.02 / 8.07 ≤ 0.02 / m := by gcongr
  rw [e1, n75_b3_xs_eq]
  linarith

/-! ### The end `j = J` of `𝔐_J` -/

lemma n75_b3_E5_gen {σ q α mb eq : ℝ} (ha : Vcl * σ / (2 * (1 + σ ^ 2)) ≤ Vcl * α)
    (hm : √(1 + σ ^ 2) ≤ mb) (heq : Real.exp (-q) ≤ eq)
    (hnum : ∀ s : ℝ, 1.00732 ≤ s → s ≤ 1.00746 →
      s ^ 2 * (1 / 16 + α + mb * eq / (64 * 0.385)) + s * (q - 2) / 8 ≤
        s ^ 2 * (1 / 16 + 8 / (2 * (1 + 8 ^ 2)))) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  set s := √Vcl
  have hs := n71_f_s_lo
  have hV : Vcl = s ^ 2 := n71_f_s_sq.symm
  have hm0 : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hy : 0 < s / 8 * √(1 + σ ^ 2) / 0.385 := by positivity
  have hl := n71_f_log_le hy q
  have he0 := Real.exp_pos (-q)
  have h1 : s / 8 * √(1 + σ ^ 2) / 0.385 * Real.exp (-q) ≤ s / 8 * mb / 0.385 * eq := by
    have : s / 8 * √(1 + σ ^ 2) / 0.385 ≤ s / 8 * mb / 0.385 := by gcongr
    exact mul_le_mul this heq he0.le (by have := hm0.le.trans hm; positivity)
  have h2 : s / 8 * (Real.log (s / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤
      s / 8 * (s / 8 * mb / 0.385 * eq + q - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 := hnum s hs n71_f_s_hi
  have e : s ^ 2 * (1 / 16 + α + mb * eq / (64 * 0.385)) + s * (q - 2) / 8 =
      Vcl / 16 + Vcl * α + s / 8 * (s / 8 * mb / 0.385 * eq + q - 2) := by
    rw [hV]; ring
  rw [n75_b3_xs_s]
  linarith

lemma n75_b3_E5_0 {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 1.51) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (-1 / 2)) (α := 0.25) (mb := 1.8112)
    (eq := 1.64873) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_quarter hσ0
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_1 {σ : ℝ} (h1 : 1.51 ≤ σ) (h2 : σ ≤ 1.87) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (-1 / 4)) (α := 0.230176) (mb := 2.1206)
    (eq := 1.28403) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 1.51) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n75_b3_exp_qm14
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_2 {σ : ℝ} (h1 : 1.87 ≤ σ) (h2 : σ ≤ 2.34) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (-1 / 4)) (α := 0.207922) (mb := 2.5448)
    (eq := 1.28403) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 1.87) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n75_b3_exp_qm14
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_3 {σ : ℝ} (h1 : 2.34 ≤ σ) (h2 : σ ≤ 3.01) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := 0) (α := 0.180679) (mb := 3.1718)
    (eq := 1) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 2.34) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_zero_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_4 {σ : ℝ} (h1 : 3.01 ≤ σ) (h2 : σ ≤ 3.95) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (1 / 4)) (α := 0.149601) (mb := 4.0747)
    (eq := 0.77881) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 3.01) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n75_b3_exp_q14
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_5 {σ : ℝ} (h1 : 3.95 ≤ σ) (h2 : σ ≤ 5.13) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (1 / 2)) (α := 0.118958) (mb := 5.2266)
    (eq := 0.60654) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 3.95) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_6 {σ : ℝ} (h1 : 5.13 ≤ σ) (h2 : σ ≤ 6.32) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (3 / 4)) (α := 0.093898) (mb := 6.3987)
    (eq := 0.47238) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 5.13) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n75_b3_exp_q34
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_7 {σ : ℝ} (h1 : 6.32 ≤ σ) (h2 : σ ≤ 7.2) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := (3 / 4)) (α := 0.077182) (mb := 7.2692)
    (eq := 0.47238) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 6.32) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n75_b3_exp_q34
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_8 {σ : ℝ} (h1 : 7.2 ≤ σ) (h2 : σ ≤ 7.8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := 1) (α := 0.068131) (mb := 7.8639)
    (eq := 0.36788) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 7.2) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_one_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n75_b3_E5_9 {σ : ℝ} (h1 : 7.8 ≤ σ) (h2 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n75_b3_E5_gen (q := 1) (α := 0.063066) (mb := 8.0623)
    (eq := 0.36788) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 7.8) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_one_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

/-- `V/16 + a(σ) + κ_J(log(κ_Jm/R) − 1) ≤ x*` for `0.4 ≤ σ ≤ 8`. -/
lemma n75_b3_E5 {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ n75_b3_xs := by
  rcases le_total σ 1.51 with a1 | a1; · exact n75_b3_E5_0 h1 a1
  rcases le_total σ 1.87 with a2 | a2; · exact n75_b3_E5_1 a1 a2
  rcases le_total σ 2.34 with a3 | a3; · exact n75_b3_E5_2 a2 a3
  rcases le_total σ 3.01 with a4 | a4; · exact n75_b3_E5_3 a3 a4
  rcases le_total σ 3.95 with a5 | a5; · exact n75_b3_E5_4 a4 a5
  rcases le_total σ 5.13 with a6 | a6; · exact n75_b3_E5_5 a5 a6
  rcases le_total σ 6.32 with a7 | a7; · exact n75_b3_E5_6 a6 a7
  rcases le_total σ 7.2 with a8 | a8; · exact n75_b3_E5_7 a7 a8
  rcases le_total σ 7.8 with a9 | a9; · exact n75_b3_E5_8 a8 a9
  exact n75_b3_E5_9 a9 h2

/-! ### Lemma P250 for `0 ≤ σ ≤ 0.4` -/

/-- `V/16 + a(σ) − κ₀/(1 + σ²) ≤ x*` for `0 ≤ σ ≤ 0.4`, `κ₀ ≥ 0.157`. -/
lemma n75_b3_E7 {σ κ₀ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) (hκ : 0.157 ≤ κ₀) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) - κ₀ / (1 + σ ^ 2) ≤ n75_b3_xs := by
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have e : Vcl * σ / (2 * (1 + σ ^ 2)) - κ₀ / (1 + σ ^ 2) =
      (Vcl * σ / 2 - κ₀) / (1 + σ ^ 2) := by field_simp
  have h : (Vcl * σ / 2 - κ₀) / (1 + σ ^ 2) ≤ 0.05 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg σ]
  have := n71_f_V_ge
  rw [n75_b3_xs_eq]
  linarith

/-- `V/16 + a(σ) + κ_J(log(κ_J(1 + σ²)/ρ_i) − 1) ≤ x*` for `0 ≤ σ ≤ 0.4`, `ρ_i = 0.28`
(the text: `≤ 0.03066`). -/
lemma n75_b3_E8 {σ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * (1 + σ ^ 2) / 0.28) - 1) ≤ n75_b3_xs := by
  set s := √Vcl
  have hs := n71_f_s_lo
  have hs2 := n71_f_s_hi
  have hV : Vcl = s ^ 2 := n71_f_s_sq.symm
  have hy : 0 < s / 8 * (1 + σ ^ 2) / 0.28 := by positivity
  have hl := Real.log_le_sub_one_of_pos hy
  have ha : Vcl * σ / (2 * (1 + σ ^ 2)) ≤ Vcl * 0.2 := by
    rw [div_le_iff₀ (by positivity)]
    have := n71_f_Vpos
    nlinarith [sq_nonneg σ, mul_nonneg this.le (mul_nonneg h0 (sq_nonneg σ))]
  have h2 : s / 8 * (Real.log (s / 8 * (1 + σ ^ 2) / 0.28) - 1) ≤
      s / 8 * (s / 8 * (1 + 0.4 ^ 2) / 0.28 - 2) := by
    have : s / 8 * (1 + σ ^ 2) / 0.28 ≤ s / 8 * (1 + 0.4 ^ 2) / 0.28 := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs' : 1.00732 ≤ s := hs
  have hs2' : s ≤ 1.00746 := hs2
  have h3 : s ^ 2 / 16 + s ^ 2 * 0.2 + s / 8 * (s / 8 * (1 + 0.4 ^ 2) / 0.28 - 2) ≤ 0.12 := by
    have hsq : s ^ 2 ≤ 1.015 := by nlinarith
    norm_num
    nlinarith
  have hx := n75_b3_xs_lo
  rw [hV] at ha ⊢
  linarith

end MockTheta.N75
