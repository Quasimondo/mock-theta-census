module

public import MockTheta.N71FDefs
import Mathlib.Tactic

/-!
# The exponents of the proof of Theorem 231 of v218

All exponents of the sector at `q = −1` are bounded by `0.1265 < V/8 = 0.12687` (in units of
`1/t`), with `1.0147 ≤ V ≤ 1.01496` (`n71_f_V_ge`, `V210.Vcl_le'`):

* `n71_f_E4`: `V/16 + a(σ) − γ(σ)/m ≤ V/8 − 0.02/m` (the term `e^{−γ/|τ|}` of Lemma P271 (b)),
  `a(σ) = Vσ/(2(1 + σ²))`, `m = (1 + σ²)^{1/2}`;
* `n71_f_E5`: `V/16 + a(σ) + κ_J(log(κ_Jm/R) − 1) ≤ 0.1265` for `0.4 ≤ σ ≤ 8`, `κ_J = √V/8`,
  `R = 0.385` (the end `j = J` of `𝔐_J`; the text: `≤ 0.12217`), from the tangents
  `log y ≤ ye^{−q} + q − 1` (`q = −½, 0, ½, 1`) on ten intervals of `σ`;
* `n71_f_gam_le`: `γ(σ) ≤ 0.36` (the text: `max γ = 0.333`), so that
  `0.9(1 + log(R/(0.9γ))) ≥ 1` (the other end of `𝔐_J`);
* `n71_f_E7`, `n71_f_E8`: the two terms of Lemma P250 of v212 for `0 ≤ σ ≤ 0.4` (the text:
  `0.10318`, `0.03066`).
-/

@[expose] public section

open Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V210

/-! ### Numbers -/

/-- `V ≥ 1.0147` (ten blocks of the series of `Cl₂(π/3)`). -/
lemma n71_f_V_ge : 1.0147 ≤ Vcl := by
  refine ge_of_tendsto Vcl_tendsto (Filter.eventually_atTop.2 ⟨10, fun M hM ↦ ?_⟩)
  have h2 : ∑ m ∈ Finset.range 10, √3 / 2 * gB m ≤ ∑ m ∈ Finset.range M, √3 / 2 * gB m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hM) fun m _ _ ↦
      mul_nonneg (by positivity) (gB_nonneg m)
  refine le_trans ?_ h2
  have hs3 : (1.7320508 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [← Finset.mul_sum]
  have hv : (1.171675 : ℝ) ≤ ∑ m ∈ Finset.range 10, gB m := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, gB]; norm_num
  nlinarith

lemma n71_f_s_lo : 1.00732 ≤ √Vcl := Real.le_sqrt_of_sq_le (by nlinarith [n71_f_V_ge])

lemma n71_f_s_hi : √Vcl ≤ 1.00746 := sqrtV_le'

lemma n71_f_s_sq : √Vcl ^ 2 = Vcl := Real.sq_sqrt (by linarith [n71_f_V_ge])

lemma n71_f_exp_half_le : Real.exp (-(-1 / 2)) ≤ 1.64873 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (-(-1 / 2)) * Real.exp (-(-1 / 2)) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-(-1 / 2))]

lemma n71_f_exp_zero_le : Real.exp (-0) ≤ 1 := by simp

lemma n71_f_exp_neg_half_le : Real.exp (-(1 / 2)) ≤ 0.60654 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 : 1.64872 ≤ Real.exp (1 / 2) := by nlinarith [Real.exp_pos (1 / 2)]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

lemma n71_f_exp_neg_one_le : Real.exp (-1) ≤ 0.36788 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The tangent of `log` at `e^q`: `log y ≤ y·e^{−q} + q − 1`. -/
lemma n71_f_log_le {y : ℝ} (hy : 0 < y) (q : ℝ) : Real.log y ≤ y * Real.exp (-q) + q - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hy (Real.exp_pos (-q)))
  rw [Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

/-! ### `a(σ)` and `m` -/

lemma n71_f_a_le_quarter {σ : ℝ} (h0 : 0 ≤ σ) :
    Vcl * σ / (2 * (1 + σ ^ 2)) ≤ Vcl * 0.25 := by
  have hV := n71_f_Vpos
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (σ - 1)]

lemma n71_f_a_le_dec {σ₁ σ α : ℝ} (h1 : 1 ≤ σ₁) (hσ : σ₁ ≤ σ)
    (hα : σ₁ / (2 * (1 + σ₁ ^ 2)) ≤ α) : Vcl * σ / (2 * (1 + σ ^ 2)) ≤ Vcl * α := by
  have hV := n71_f_Vpos
  have h : σ / (2 * (1 + σ ^ 2)) ≤ σ₁ / (2 * (1 + σ₁ ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hσ) (by nlinarith : (0 : ℝ) ≤ σ * σ₁ - 1)]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans hα) hV.le

lemma n71_f_m_le {σ b mb : ℝ} (h0 : 0 ≤ σ) (h2 : σ ≤ b) (hb : 0 ≤ mb ∧ 1 + b ^ 2 ≤ mb ^ 2) :
    √(1 + σ ^ 2) ≤ mb :=
  Real.sqrt_le_iff.2 ⟨hb.1, by nlinarith⟩

/-! ### The end `j = J` of `𝔐_J` -/

lemma n71_f_E5_gen {σ q α mb eq : ℝ} (ha : Vcl * σ / (2 * (1 + σ ^ 2)) ≤ Vcl * α)
    (hm : √(1 + σ ^ 2) ≤ mb) (heq : Real.exp (-q) ≤ eq)
    (hnum : ∀ s : ℝ, 1.00732 ≤ s → s ≤ 1.00746 →
      s ^ 2 * (1 / 16 + α + mb * eq / (64 * 0.385)) + s * (q - 2) / 8 ≤ 0.1265) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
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
  linarith

lemma n71_f_E5_0 {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 1.52) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := (-1 / 2)) (α := 0.25) (mb := 1.8195)
    (eq := 1.64873) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_quarter hσ0
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_1 {σ : ℝ} (h1 : 1.52 ≤ σ) (h2 : σ ≤ 1.88) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := (-1 / 2)) (α := 0.22958) (mb := 2.1295)
    (eq := 1.64873) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 1.52) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_2 {σ : ℝ} (h1 : 1.88 ≤ σ) (h2 : σ ≤ 2.33) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := 0) (α := 0.207305) (mb := 2.5356)
    (eq := 1) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 1.88) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_zero_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_3 {σ : ℝ} (h1 : 2.33 ≤ σ) (h2 : σ ≤ 3.01) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := 0) (α := 0.181213) (mb := 3.1718)
    (eq := 1) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 2.33) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_zero_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_4 {σ : ℝ} (h1 : 3.01 ≤ σ) (h2 : σ ≤ 3.87) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := (1 / 2)) (α := 0.149601) (mb := 3.9972)
    (eq := 0.60654) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 3.01) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_5 {σ : ℝ} (h1 : 3.87 ≤ σ) (h2 : σ ≤ 5.06) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := (1 / 2)) (α := 0.121113) (mb := 5.1579)
    (eq := 0.60654) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 3.87) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_6 {σ : ℝ} (h1 : 5.06 ≤ σ) (h2 : σ ≤ 6.13) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := (1 / 2)) (α := 0.0951) (mb := 6.2111)
    (eq := 0.60654) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 5.06) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_half_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_7 {σ : ℝ} (h1 : 6.13 ≤ σ) (h2 : σ ≤ 7.07) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := 1) (α := 0.079452) (mb := 7.1404)
    (eq := 0.36788) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 6.13) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_one_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_8 {σ : ℝ} (h1 : 7.07 ≤ σ) (h2 : σ ≤ 7.76) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := 1) (α := 0.069335) (mb := 7.8242)
    (eq := 0.36788) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 7.07) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_one_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

lemma n71_f_E5_9 {σ : ℝ} (h1 : 7.76 ≤ σ) (h2 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  have hσ0 : 0 ≤ σ := by linarith
  refine n71_f_E5_gen (q := 1) (α := 0.063381) (mb := 8.0623)
    (eq := 0.36788) ?_ ?_ ?_ ?_
  · exact n71_f_a_le_dec (σ₁ := 7.76) (by norm_num) h1 (by norm_num)
  · exact n71_f_m_le hσ0 h2 (by norm_num)
  · exact n71_f_exp_neg_one_le
  · intro s hs1 hs2; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]


/-- `V/16 + a(σ) + κ_J(log(κ_Jm/R) − 1) ≤ 0.1265` for `0.4 ≤ σ ≤ 8`. -/
lemma n71_f_E5 {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * √(1 + σ ^ 2) / 0.385) - 1) ≤ 0.1265 := by
  rcases le_total σ 1.52 with a1 | a1; · exact n71_f_E5_0 h1 a1
  rcases le_total σ 1.88 with a2 | a2; · exact n71_f_E5_1 a1 a2
  rcases le_total σ 2.33 with a3 | a3; · exact n71_f_E5_2 a2 a3
  rcases le_total σ 3.01 with a4 | a4; · exact n71_f_E5_3 a3 a4
  rcases le_total σ 3.87 with a5 | a5; · exact n71_f_E5_4 a4 a5
  rcases le_total σ 5.06 with a6 | a6; · exact n71_f_E5_5 a5 a6
  rcases le_total σ 6.13 with a7 | a7; · exact n71_f_E5_6 a6 a7
  rcases le_total σ 7.07 with a8 | a8; · exact n71_f_E5_7 a7 a8
  rcases le_total σ 7.76 with a9 | a9; · exact n71_f_E5_8 a8 a9
  exact n71_f_E5_9 a9 h2

/-! ### The term `e^{−γ/|τ|}` and the bound for `γ` -/

/-- `V/16 + a(σ) − γ(σ)/m ≤ 0.1265` for `0 ≤ σ ≤ 8` (`≤ V/8 − 0.02/m`). -/
lemma n71_f_E4 {σ : ℝ} (h0 : 0 ≤ σ) (h8 : σ ≤ 8) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) - n71_gam σ / √(1 + σ ^ 2) ≤ 0.1265 := by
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
  rw [e1]
  linarith

/-- `γ(σ) ≤ 0.36` (the text: `max γ = 0.3330`). -/
lemma n71_f_gam_le (σ : ℝ) : n71_gam σ ≤ 0.36 := by
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  set m := √(1 + σ ^ 2)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = 1 + σ ^ 2 := Real.sq_sqrt (by positivity)
  have key : σ / (2 * m) - m / 16 ≤ 0.33 := by
    rw [div_sub_div _ _ (by positivity) (by norm_num), div_le_iff₀ (by positivity)]
    have h1 : 1 + σ ≤ 1.41422 * m := by
      by_contra h; push Not at h
      have : (1.41422 * m) ^ 2 < (1 + σ) ^ 2 := by
        have := mul_pos hm0 (by norm_num : (0 : ℝ) < 1.41422)
        nlinarith
      nlinarith [sq_nonneg (σ - 1)]
    nlinarith [sq_nonneg (σ - 2.1333)]
  have h2 : Vcl * σ / (2 * m) - Vcl * m / 16 ≤ 0.34 := by
    have e : Vcl * σ / (2 * m) - Vcl * m / 16 = Vcl * (σ / (2 * m) - m / 16) := by ring
    rw [e]
    rcases le_total (σ / (2 * m) - m / 16) 0 with h | h
    · nlinarith
    · nlinarith
  unfold n71_gam
  have : max 0 (Vcl * σ / (2 * m) - Vcl * m / 16) ≤ 0.34 := max_le (by norm_num) h2
  linarith

/-! ### Lemma P250 for `0 ≤ σ ≤ 0.4` -/

/-- `V/16 + a(σ) − κ₀/(1 + σ²) ≤ 0.1265` for `0 ≤ σ ≤ 0.4`, `κ₀ ≥ 0.157`. -/
lemma n71_f_E7 {σ κ₀ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) (hκ : 0.157 ≤ κ₀) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) - κ₀ / (1 + σ ^ 2) ≤ 0.1265 := by
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have e : Vcl * σ / (2 * (1 + σ ^ 2)) - κ₀ / (1 + σ ^ 2) =
      (Vcl * σ / 2 - κ₀) / (1 + σ ^ 2) := by field_simp
  have h : (Vcl * σ / 2 - κ₀) / (1 + σ ^ 2) ≤ 0.05 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg σ]
  linarith

/-- `V/16 + a(σ) + κ_J(log(κ_J(1 + σ²)/ρ_i) − 1) ≤ 0.1265` for `0 ≤ σ ≤ 0.4`, `ρ_i = 0.28`
(the text: `≤ 0.03066`). -/
lemma n71_f_E8 {σ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) :
    Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2)) +
      √Vcl / 8 * (Real.log (√Vcl / 8 * (1 + σ ^ 2) / 0.28) - 1) ≤ 0.1265 := by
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
  have h3 : s ^ 2 / 16 + s ^ 2 * 0.2 + s / 8 * (s / 8 * (1 + 0.4 ^ 2) / 0.28 - 2) ≤ 0.1265 := by
    have hsq : s ^ 2 ≤ 1.015 := by nlinarith
    norm_num
    nlinarith
  rw [hV] at ha ⊢
  linarith

/-! ### The remaining exponents -/

/-- `a(σ) ≤ π²/(1 + σ²)` for `σ ≤ 8` (the factor `ϑ` of Lemma P198). -/
lemma n71_f_E9 {σ : ℝ} (h8 : σ ≤ 8) :
    Vcl * σ / (2 * (1 + σ ^ 2)) ≤ π ^ 2 / (1 + σ ^ 2) := by
  have hV2 := Vcl_le
  have hπ := Real.pi_gt_three
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : Vcl * σ ≤ 2 * π ^ 2 := by
    rcases le_total σ 0 with h | h
    · nlinarith [n71_f_Vpos]
    · nlinarith
  nlinarith [sq_nonneg σ]

lemma n71_f_E1 : π ^ 2 / 180 + Vcl / 16 ≤ 0.12 := by
  have hπ := Real.pi_lt_d2
  have hV2 := Vcl_le'
  have : π ^ 2 ≤ 3.15 ^ 2 := by gcongr
  nlinarith

lemma n71_f_E2 : Vcl / 16 + 0.035 ≤ 0.1265 := by have := Vcl_le'; linarith

lemma n71_f_E3 : Vcl / 16 + Vcl * 8 / (2 * (1 + 8 ^ 2)) ≤ 0.1265 := by
  have := Vcl_le'; norm_num; linarith

lemma n71_f_X_lt : 0.1265 < Vcl / 8 := by have := n71_f_V_ge; linarith

end MockTheta.N71
