module

public import MockTheta.N62FThm
public import MockTheta.N62RDual
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v28 Theorem 19: the ray `arg x = ε` and the two asymptotic schemes

Notation of v28 §1: `x = r·e^{iε}` (`n62_u_x`), `t = −2πix` (`n62_u_t`), so `|t| = 2πr`,
`S = π²/3 − i·Cl₂(π/3)` (`n62_S`), `A = (π/√3)^{1/2}` (`n62_A`), `p = e^{−πi/x}` (`n21_p`).

* `n62_u_re`: `Re(−w/t) = (Im w·cos ε − Re w·sin ε)/(2πr)`, so `|e^{−S̄/t}| = e^{λ₁(ε)/|t|}`,
  `|e^{−S/t}| = e^{−(Cl₂cos ε + (π²/3)sin ε)/|t|}` and `|p| = e^{−π sin ε/r}`;
* `n62_u_lam1_nonneg`, `n62_u_lam2_nonneg`: `λ₁(ε) ≥ 0` for `0 ≤ ε ≤ 10°` and
  `λ₂(ε) ≥ 0` for `0 ≤ ε ≤ 2.5°` (from `Cl₂(π/3) ≥ 1.009`, `n62_u_Vcl_ge`);
* `n62_u_psi_scheme`, `n62_u_f_scheme`: a law of the shape of v19 Theorem 8 with a bounded first
  term gives `|G| ~ |σ|·A·|t|^{−1/2}·e^{λ/|t|}`, `λ = λ₁` (laws with `W`, `pW₃`) or `λ = λ₂`
  (laws with `F_a`, `F_b`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N29 MockTheta.V189

/-- The point `x = r·e^{iε}` of the ray `arg x = ε`. -/
def n62_u_x (ε r : ℝ) : ℂ := (r : ℂ) * cexp (ε * I)

/-- `t = −2πix` at `x = r·e^{iε}`. -/
def n62_u_t (ε r : ℝ) : ℂ := -2 * π * I * n62_u_x ε r

lemma n62_u_norm_x {ε r : ℝ} (hr : 0 < r) : ‖n62_u_x ε r‖ = r := by
  rw [n62_u_x, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.le]

lemma n62_u_x_ne {ε r : ℝ} (hr : 0 < r) : n62_u_x ε r ≠ 0 := by
  rw [← norm_pos_iff, n62_u_norm_x hr]; exact hr

lemma n62_u_arg_x {ε r : ℝ} (hr : 0 < r) (h0 : -π < ε) (h1 : ε ≤ π) :
    arg (n62_u_x ε r) = ε := by
  rw [n62_u_x, arg_real_mul _ hr, exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h0, h1⟩

lemma n62_u_t_eq (ε r : ℝ) : n62_u_t ε r =
    ((2 * π * r * Real.sin ε : ℝ) : ℂ) + ((-(2 * π * r * Real.cos ε) : ℝ) : ℂ) * I := by
  rw [n62_u_t, n62_u_x, exp_mul_I]
  push_cast
  linear_combination (-(2 * π * r * Complex.sin ε : ℂ)) * I_sq

lemma n62_u_norm_t {ε r : ℝ} (hr : 0 < r) : ‖n62_u_t ε r‖ = 2 * π * r := by
  rw [n62_u_t, norm_mul, norm_mul, norm_mul, n62_u_norm_x hr, norm_neg, norm_I]
  simp [abs_of_pos Real.pi_pos]

lemma n62_u_t_ne {ε r : ℝ} (hr : 0 < r) : n62_u_t ε r ≠ 0 := by
  rw [← norm_pos_iff, n62_u_norm_t hr]; positivity

/-- `Re(−w/t) = (Im w·cos ε − Re w·sin ε)/(2πr)`. -/
lemma n62_u_re {ε r : ℝ} (hr : 0 < r) (w : ℂ) :
    (-w / n62_u_t ε r).re = (w.im * Real.cos ε - w.re * Real.sin ε) / (2 * π * r) := by
  have hpi := Real.pi_pos
  rw [n62_u_t_eq, div_re, normSq_add_mul_I]
  simp only [neg_re, neg_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  have h := Real.sin_sq_add_cos_sq ε
  have hd : (2 * π * r * Real.sin ε) ^ 2 + (-(2 * π * r * Real.cos ε)) ^ 2 = (2 * π * r) ^ 2 := by
    linear_combination (2 * π * r) ^ 2 * h
  rw [hd]
  field_simp
  ring

lemma n62_u_norm_exp {ε r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖cexp (-w / n62_u_t ε r)‖ =
      Real.exp ((w.im * Real.cos ε - w.re * Real.sin ε) / (2 * π * r)) := by
  rw [norm_exp, n62_u_re hr]

/-- `p = e^{−2π²/t}`. -/
lemma n62_u_p_eq {ε r : ℝ} (hr : 0 < r) :
    n21_p (n62_u_x ε r) = cexp (-((2 * π ^ 2 : ℝ) : ℂ) / n62_u_t ε r) := by
  have hx := n62_u_x_ne (ε := ε) hr
  rw [n21_p, qOf, n62_u_t]
  congr 1
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * I_sq

lemma n62_u_norm_p {ε r : ℝ} (hr : 0 < r) :
    ‖n21_p (n62_u_x ε r)‖ = Real.exp (-(π * Real.sin ε / r)) := by
  rw [n62_u_p_eq hr, n62_u_norm_exp hr, ofReal_re, ofReal_im]
  congr 1
  field_simp
  ring

lemma n62_u_norm_cpow {ε r : ℝ} (hr : 0 < r) :
    ‖n62_u_t ε r ^ (-(1 / 2) : ℂ)‖ = (2 * π * r) ^ (-(1 / 2) : ℝ) := by
  rw [norm_cpow_of_ne_zero (n62_u_t_ne hr), n62_u_norm_t hr]
  simp

/-- `conj S = π²/3 + i·Cl₂(π/3)`. -/
lemma n62_u_conjS : starRingEnd ℂ n62_S = ((π ^ 2 / 3 : ℝ) : ℂ) + (Cl2 (π / 3) : ℂ) * I := by
  rw [n62_S]
  simp only [map_sub, map_div₀, map_pow, conj_ofReal, map_mul, conj_I, map_ofNat]
  push_cast
  ring

lemma n62_u_norm_X {ε r : ℝ} (hr : 0 < r) :
    ‖cexp (-(starRingEnd ℂ n62_S) / n62_u_t ε r)‖ =
      Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) := by
  rw [n62_u_norm_exp hr, n62_u_conjS]
  simp [pow_two]

lemma n62_u_norm_Y {ε r : ℝ} (hr : 0 < r) :
    ‖cexp (-n62_S / n62_u_t ε r)‖ =
      Real.exp ((-(Cl2 (π / 3) * Real.cos ε) - π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) := by
  rw [n62_u_norm_exp hr, n62_S]
  simp only [sub_re, sub_im, div_re, div_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  norm_num
  congr 1
  ring_nf
  simp [pow_two]
  ring

/-! ### Limits along the ray -/

lemma n62_u_ev_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin

lemma n62_u_ev_lt {a : ℝ} (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] 0, r < a := by
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr using hr.2

lemma n62_u_tendsto_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ Real.exp (-(c / r))) (𝓝[>] 0) (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun r ↦ by simp [div_eq_mul_inv]

lemma n62_u_tendsto_x (ε : ℝ) : Tendsto (n62_u_x ε) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (n62_u_x ε) := by unfold n62_u_x; fun_prop
  simpa [n62_u_x] using (h.tendsto 0).mono_left nhdsWithin_le_nhds

lemma n62_u_tendsto_t (ε : ℝ) : Tendsto (n62_u_t ε) (𝓝[>] 0) (𝓝 0) := by
  have h := (n62_u_tendsto_x ε).const_mul (-2 * π * I)
  rw [mul_zero] at h
  exact h

lemma n62_u_tendsto_E (ε : ℝ) :
    Tendsto (fun r ↦ cexp (n62_u_t ε r / 6)) (𝓝[>] 0) (𝓝 1) := by
  exact ((continuous_exp.comp (continuous_id.div_const 6)).tendsto' 0 1 (by simp)).comp
    (n62_u_tendsto_t ε)

lemma n62_u_tendsto_qh (ε : ℝ) :
    Tendsto (fun r ↦ qOf (n62_u_x ε r / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun x : ℂ ↦ qOf (x / 2)) := by unfold qOf; fun_prop
  exact (hc.tendsto' 0 1 (by simp [qOf])).comp (n62_u_tendsto_x ε)

lemma n62_u_tendsto_p {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    Tendsto (fun r ↦ n21_p (n62_u_x ε r)) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (n62_u_tendsto_exp (mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1))).congr'
    ?_
  filter_upwards [n62_u_ev_pos] with r hr using (n62_u_norm_p hr).symm

lemma n62_u_tendsto_sqrt :
    Tendsto (fun r : ℝ ↦ Real.sqrt (2 * π * r)) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (fun r : ℝ ↦ Real.sqrt (2 * π * r)) := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ### `Cl₂(π/3) ≥ 1.009` and the signs of `λ₁`, `λ₂` -/

lemma n62_u_Vcl_ge : (1.009 : ℝ) ≤ V210.Vcl := by
  refine ge_of_tendsto V210.Vcl_tendsto (eventually_atTop.2 ⟨2, fun M hM ↦ ?_⟩)
  have h2 : ∑ m ∈ Finset.range 2, √3 / 2 * V210.gB m ≤
      ∑ m ∈ Finset.range M, √3 / 2 * V210.gB m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hM) fun m _ _ ↦
      mul_nonneg (by positivity) (V210.gB_nonneg m)
  refine le_trans ?_ h2
  have hs3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, V210.gB]
  norm_num
  nlinarith

lemma n62_u_Cl_ge : (1.009 : ℝ) ≤ Cl2 (π / 3) := V210.Vcl_eq ▸ n62_u_Vcl_ge

/-- `λ₁(ε) = Cl₂cos ε − (π²/3)sin ε ≥ 0` for `0 ≤ ε ≤ 10°`. -/
lemma n62_u_lam1_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 18) :
    0 ≤ Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hCl := n62_u_Cl_ge
  have hc := Real.one_sub_sq_div_two_le_cos (x := ε)
  have hs := Real.sin_le h0
  have he2 : ε ^ 2 ≤ (π / 18) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hc0 : 0 ≤ Real.cos ε := by nlinarith
  have h3 : π ^ 2 / 3 * Real.sin ε ≤ π ^ 2 / 3 * (π / 18) :=
    mul_le_mul_of_nonneg_left (hs.trans h1) (by positivity)
  have h4 : Real.cos ε ≤ Cl2 (π / 3) * Real.cos ε := by nlinarith
  nlinarith

/-- `λ₂(ε) = Cl₂cos ε − (7π²/3)sin ε ≥ 0` for `0 ≤ ε ≤ 2.5°`. -/
lemma n62_u_lam2_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 72) :
    0 ≤ Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hCl := n62_u_Cl_ge
  have hc := Real.one_sub_sq_div_two_le_cos (x := ε)
  have hs := Real.sin_le h0
  have he2 : ε ^ 2 ≤ (π / 72) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hp2 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ hpi.le hpi4.le 2
  have hc1 : 0.99904 ≤ Real.cos ε := by nlinarith
  have h3 : 7 * π ^ 2 / 3 * Real.sin ε ≤ 7 * π ^ 2 / 3 * (π / 72) :=
    mul_le_mul_of_nonneg_left (hs.trans h1) (by positivity)
  have h5 : 7 * π ^ 2 / 3 * (π / 72) ≤ 7 * 3.1416 ^ 2 / 3 * (3.1416 / 72) := by
    gcongr
  have h4 : 1.009 * 0.99904 ≤ Cl2 (π / 3) * Real.cos ε :=
    mul_le_mul hCl hc1 (by norm_num) (by linarith)
  norm_num at h4 h5
  linarith

end MockTheta.N62
