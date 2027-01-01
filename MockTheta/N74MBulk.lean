module

public import MockTheta.N74KP102
public import MockTheta.N74KP103
public import MockTheta.N74DC14
import Mathlib.Tactic

/-!
# v121 Theorem 124, Step 3: the bulk `r > 0.4/|t|` on the ray `arg x = arctan ½`

On the ray `x = ρ·e^{iε₁}` (`n74_d_xr`), `ε₁ = arctan ½`, we have `t = h·z` with `h = 2πρ = |t|`
and `z = (1 − 2i)/√5` (`n74_k_z`), and `e^{πix} = E(z, h/2)` with `E(z, u) = e^{−uz}`
(`n74_m_xr_exp`). Hence `(p³; p²)_r = ∏_{j<r}(1 + E((j + 3/2)h))`,
`(p²; p²)_n = ∏_{j<n}(1 − E((j + 1)h))`, and Lemma P102 (i) (`n74_k_P102_i`) gives

  `|ε^r c_r w_n p^{−rn}| ≤ h^{−2C}·exp(Λ(rh, nh)/h)`              (`n74_m_TD_Lam`)

with `Λ` of v121 (`n74_k_Lam`). By Lemma P103 (I) (`n74_k_P103_I`) and the bound of v122 outside
the square, `Λ(a, b) ≤ 0.8856 − 0.0004(a² + b²)` for `a ≥ 0.4`, `b ≥ 0` (`n74_m_Lam_decay`), so
the row sums satisfy `|ε^r c_r a_{−r−1}| ≤ h^{−2C} e^{0.8856/h} q^r/(1 − q)`, `q = e^{−0.0004h}`
(`n74_m_row_le`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- `Λ(a, b) ≤ 0.8856 − 0.0004(a² + b²)` for `a ≥ 0.4`, `b ≥ 0`. -/
lemma n74_m_Lam_decay {a b : ℝ} (ha : 0.4 ≤ a) (hb : 0 ≤ b) :
    n74_k_Lam a b ≤ 0.8856 - 0.0004 * (a ^ 2 + b ^ 2) := by
  by_cases hin : a ^ 2 + b ^ 2 ≤ 163.84
  · have := n74_k_P103_I ha hb
    linarith
  · push Not at hin
    have hs := n74_k_s_num
    have h1 := n74_k_g1_le' hb
    have h2 := n74_k_g2_le' (by linarith : (0 : ℝ) ≤ a)
    have hq : 0.19 * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
      nlinarith [sq_nonneg (0.9 * a - 5 / 9 * b), sq_nonneg b]
    have hP := n74_k_pi_sq_div
    have h3 : n74_k_s / 2 * (0.19 * (a ^ 2 + b ^ 2)) ≤
        n74_k_s / 2 * (a ^ 2 - a * b + b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    unfold n74_k_Lam
    nlinarith

lemma n74_m_cexp_arctan :
    cexp (Real.arctan (1 / 2) * I) = ((2 * n74_k_s : ℝ) : ℂ) + (n74_k_s : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, n74_d_cos_arctan,
    n74_d_sin_arctan, n74_k_s]
  congr 2; ring

/-- `e^{πix} = E(z, πρ)` on the ray. -/
lemma n74_m_xr_exp (ρ : ℝ) : cexp (π * I * n74_d_xr ρ) = n74_k_E n74_k_z (π * ρ) := by
  rw [n74_d_xr, n74_k_E, n74_m_cexp_arctan]
  congr 1
  apply Complex.ext <;> simp [n74_k_z] <;> ring

lemma n74_m_qp3 (ρ : ℝ) (r : ℕ) :
    qPochhammer (n74_d_p (n74_d_xr ρ) ^ 3) (n74_d_p (n74_d_xr ρ) ^ 2) r =
      ∏ j ∈ range r, (1 + n74_k_E n74_k_z ((j + 3 / 2) * (2 * π * ρ))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n74_m_xr_exp]
  set w := n74_k_E n74_k_z (π * ρ)
  have e : (-w) ^ 3 * ((-w) ^ 2) ^ j = -(w ^ (2 * j + 3)) := by
    rw [neg_sq, ← pow_mul, show (-w) ^ 3 = -(w ^ 3) by ring, neg_mul, ← pow_add]
    congr 2; ring
  rw [e, n74_k_E_pow, sub_neg_eq_add]
  congr 2; push_cast; ring

lemma n74_m_qp2 (ρ : ℝ) (n : ℕ) :
    qPochhammer (n74_d_p (n74_d_xr ρ) ^ 2) (n74_d_p (n74_d_xr ρ) ^ 2) n =
      ∏ j ∈ range n, (1 - n74_k_E n74_k_z ((j + 1) * (2 * π * ρ))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n74_m_xr_exp]
  set w := n74_k_E n74_k_z (π * ρ)
  have e : (-w) ^ 2 * ((-w) ^ 2) ^ j = w ^ (2 * j + 2) := by
    rw [neg_sq, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e, n74_k_E_pow]
  congr 2; push_cast; ring

lemma n74_m_p_norm_xr (ρ : ℝ) : ‖n74_d_p (n74_d_xr ρ)‖ = Real.exp (-(π * ρ * n74_k_s)) := by
  rw [n74_d_p, norm_neg, n74_m_xr_exp, n74_k_E_norm, n74_k_z_re]

/-- The real form of the exponent: `e(r, n) ≥ r² − rn + n²/2`. -/
lemma n74_m_e_ge (r n : ℕ) : (r : ℝ) ^ 2 - r * n + n ^ 2 / 2 ≤ n74_d_e r n := by
  have h1 := n74_d_e_add r n
  have h2 := n74_d_choose_two n
  have h1' : (n74_d_e r n : ℝ) + r * n = r ^ 2 + r + ((n + 1).choose 2 : ℕ) := by
    exact_mod_cast h1
  have h2' : 2 * (((n + 1).choose 2 : ℕ) : ℝ) = n * (n + 1) := by exact_mod_cast h2
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- `|TD(r, n)| ≤ exp(2C·log(1/h))·exp(Λ(rh, nh)/h)` on the ray, `h = 2πρ ≤ e^{−1}`. -/
theorem n74_m_TD_Lam {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ‖ε‖ = 1) (r n : ℕ) :
    ‖n74_d_TD ε (n74_d_p (n74_d_xr ρ)) (r, n)‖ ≤
      Real.exp (2 * n74_k_C n74_k_z * Real.log (1 / (2 * π * ρ))) *
        Real.exp (n74_k_Lam (r * (2 * π * ρ)) (n * (2 * π * ρ)) / (2 * π * ρ)) := by
  have hpi := Real.pi_pos
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hz1 : ‖n74_k_z‖ = 1 := by
    have hsq : ‖n74_k_z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [n74_k_z]
      nlinarith [n74_k_s_sq]
    have := norm_nonneg n74_k_z
    nlinarith
  have hP := (n74_k_P102_i hz1 n74_k_zre_pos).1 h hh0 hh1
  have h3 := ((hP (3 / 2) (by simp)).1 r).2
  have h2 := ((hP 1 (by simp)).1 n).1
  set C := n74_k_C n74_k_z
  set L := Real.log (1 / h)
  set Q3 := ∏ j ∈ range r, (1 + n74_k_E n74_k_z ((j + 3 / 2) * h))
  set Q2 := ∏ j ∈ range n, (1 - n74_k_E n74_k_z ((j + 1) * h))
  have hp1 : ‖n74_d_p (n74_d_xr ρ)‖ < 1 := by
    rw [n74_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
    have := n74_k_s_pos; positivity
  have hQ3 : Q3 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 3) (by norm_num) r
    rwa [n74_m_qp3] at this
  have hQ2 : Q2 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 2) (by norm_num) n
    rwa [n74_m_qp2] at this
  have hQ3n : 0 < ‖Q3‖ := norm_pos_iff.2 hQ3
  have hQ2n : 0 < ‖Q2‖ := norm_pos_iff.2 hQ2
  have l3 : Real.exp (-(n74_k_g2 n74_k_z (r * h) / h) - C * L) ≤ ‖Q3‖ := by
    rw [← Real.exp_log hQ3n, Real.exp_le_exp]
    have := (abs_le.1 h3).1; linarith
  have l2 : Real.exp (-(n74_k_g1 n74_k_z (n * h) / h) - C * L) ≤ ‖Q2‖ := by
    rw [← Real.exp_log hQ2n, Real.exp_le_exp]
    have := (abs_le.1 h2).1; linarith
  rw [n74_d_TD, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hε, one_pow, one_mul,
    n74_m_qp3, n74_m_qp2, n74_m_p_norm_xr, ← Real.exp_nat_mul]
  rw [div_le_iff₀ (mul_pos hQ3n hQ2n)]
  have hnum : (n74_d_e r n : ℝ) * -(π * ρ * n74_k_s) ≤
      -(n74_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h := by
    have he := n74_m_e_ge r n
    have hs := n74_k_s_pos
    have e1 : -(n74_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h =
        -(π * ρ * n74_k_s) * ((r : ℝ) ^ 2 - r * n + n ^ 2 / 2) := by
      rw [hh]; field_simp
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonpos_left he (by have := mul_pos (mul_pos hpi hρ) hs; linarith)
  calc Real.exp ((n74_d_e r n : ℝ) * -(π * ρ * n74_k_s))
      ≤ Real.exp (2 * C * L) * Real.exp (n74_k_Lam (r * h) (n * h) / h) *
          (Real.exp (-(n74_k_g2 n74_k_z (r * h) / h) - C * L) *
            Real.exp (-(n74_k_g1 n74_k_z (n * h) / h) - C * L)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        unfold n74_k_Lam
        have e2 : (-(n74_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) +
            n74_k_g2 n74_k_z (r * h) + n74_k_g1 n74_k_z (n * h)) / h =
            -(n74_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h +
              n74_k_g2 n74_k_z (r * h) / h + n74_k_g1 n74_k_z (n * h) / h := by
          rw [add_div, add_div]
        rw [e2]; linarith
    _ ≤ _ := by gcongr

end MockTheta.N74
