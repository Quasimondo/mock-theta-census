module

public import MockTheta.N74KP102
public import MockTheta.N77L9KP103
public import MockTheta.N74DC14
import Mathlib.Tactic

/-!
# v121 Theorem 124, Step 3, on the ray `α = 9/10`: the bulk `r > 0.6/|t|`

A copy of `MockTheta.N74MBulk` for the ray `x = ρ·e^{iε}`, `ε = π/2 − 9/10` (`n77_l9_xr`; `α = 9/10`
in the notation of v116). There `t = h·z` with `h = 2πρ = |t|` and `z = e^{−9i/10}`
(`n77_l9_k_z`), and `e^{πix} = E(z, h/2)` with `E(z, u) = e^{−uz}` (`n77_l9_m_xr_exp`). Hence
`(p³; p²)_r = ∏_{j<r}(1 + E((j + 3/2)h))`, `(p²; p²)_n = ∏_{j<n}(1 − E((j + 1)h))`, and Lemma P102
(i) (`n74_k_P102_i`) gives

  `|ε^r c_r w_n p^{−rn}| ≤ h^{−2C}·exp(Λ(rh, nh)/h)`              (`n77_l9_m_TD_Lam`)

with `Λ` of v121 at this `z` (`n77_l9_k_Lam`). By the analogue of Lemma P103 (I) on this ray
(`n77_l9_k_P103_I`) and the bound outside the square, `Λ(a, b) ≤ 0.7813 − 0.0001(a² + b²)` for
`a ≥ 0.6`, `b ≥ 0` (`n77_l9_m_Lam_decay`), so the row sums satisfy
`|ε^r c_r a_{−r−1}| ≤ h^{−2C} e^{0.7813/h} q^r/(1 − q)`, `q = e^{−0.0001h}` (`n77_l9_m_row_le`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- The ray: `ε = π/2 − 9/10`. -/
def n77_l9_eps : ℝ := π / 2 - 9 / 10

/-- The ray `x = ρ·e^{iε}`, `ε = π/2 − 9/10` (`α = 9/10` in v116). -/
def n77_l9_xr (ρ : ℝ) : ℂ := (ρ : ℂ) * cexp (n77_l9_eps * I)

lemma n77_l9_cos_eps : Real.cos n77_l9_eps = Real.sin (9 / 10) := by
  rw [n77_l9_eps, Real.cos_pi_div_two_sub]

lemma n77_l9_sin_eps : Real.sin n77_l9_eps = n77_l9_k_s := by
  rw [n77_l9_eps, Real.sin_pi_div_two_sub]; rfl

lemma n77_l9_eps_pos : 0 < n77_l9_eps := by
  unfold n77_l9_eps; linarith [Real.pi_gt_three]

lemma n77_l9_sin910_pos : 0 < Real.sin (9 / 10) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

lemma n77_l9_k_s_tight : n77_l9_k_s ≤ 0.62161 := by
  obtain ⟨-, h2⟩ := n77_l9_k_s_bounds
  simp only [n77_l9_k_sHi, QSeries.Ball.S] at h2
  refine h2.trans ?_; norm_num

lemma n77_l9_sin910_ge : 0.7833 ≤ Real.sin (9 / 10) := by
  have h1 := n77_l9_k_sq
  have h2 := n77_l9_k_s_tight
  have h0 := n77_l9_k_s_pos
  have h3 := n77_l9_sin910_pos
  nlinarith

lemma n77_l9_eps_le : n77_l9_eps ≤ Real.arctan (4 / 5) := by
  have hε := n77_l9_eps_pos
  have hlt : n77_l9_eps < π / 2 := by unfold n77_l9_eps; linarith
  rw [← Real.arctan_tan (by linarith) hlt, Real.tan_eq_sin_div_cos, n77_l9_sin_eps,
    n77_l9_cos_eps]
  refine Real.arctan_strictMono.monotone ?_
  rw [div_le_iff₀ n77_l9_sin910_pos]
  have := n77_l9_k_s_tight
  have := n77_l9_sin910_ge
  linarith

lemma n77_l9_arg_xr {ρ : ℝ} (hρ : 0 < ρ) : arg (n77_l9_xr ρ) = n77_l9_eps :=
  n74_d_ray_arg hρ (by linarith [n77_l9_eps_pos, Real.pi_pos])
    (by unfold n77_l9_eps; linarith [Real.pi_pos])

lemma n77_l9_norm_xr {ρ : ℝ} (hρ : 0 < ρ) : ‖n77_l9_xr ρ‖ = ρ := by
  rw [n77_l9_xr, n74_d_ray_norm hρ]

lemma n77_l9_xr_ne {ρ : ℝ} (hρ : 0 < ρ) : n77_l9_xr ρ ≠ 0 := by
  rw [← norm_pos_iff, n77_l9_norm_xr hρ]; exact hρ

lemma n77_l9_k_z_norm : ‖n77_l9_k_z‖ = 1 := by
  have hsq : ‖n77_l9_k_z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [n77_l9_k_z]
    nlinarith [n77_l9_k_sq]
  have := norm_nonneg n77_l9_k_z
  nlinarith

/-- `Λ(a, b) ≤ 0.7813 − 0.0001(a² + b²)` for `a ≥ 0.6`, `b ≥ 0`. -/
lemma n77_l9_m_Lam_decay {a b : ℝ} (ha : 0.6 ≤ a) (hb : 0 ≤ b) :
    n77_l9_k_Lam a b ≤ 0.7813 - 0.0001 * (a ^ 2 + b ^ 2) := by
  by_cases hin : a ^ 2 + b ^ 2 ≤ 163.84
  · have := n77_l9_k_P103_I ha hb
    linarith
  · push Not at hin
    have hs := n77_l9_k_s_num
    have h1 := n77_l9_k_g1_lep hb
    have h2 := n77_l9_k_g2_lep (by linarith : (0 : ℝ) ≤ a)
    have hq : 0.19 * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
      nlinarith [sq_nonneg (0.9 * a - 5 / 9 * b), sq_nonneg b]
    have hP := n77_l9_k_pi_sq_div
    have h3 : n77_l9_k_s / 2 * (0.19 * (a ^ 2 + b ^ 2)) ≤
        n77_l9_k_s / 2 * (a ^ 2 - a * b + b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    unfold n77_l9_k_Lam
    nlinarith

lemma n77_l9_m_cexp_eps :
    cexp (n77_l9_eps * I) = ((Real.sin (9 / 10) : ℝ) : ℂ) + (n77_l9_k_s : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, n77_l9_cos_eps,
    n77_l9_sin_eps]

/-- `e^{πix} = E(z, πρ)` on the ray. -/
lemma n77_l9_m_xr_exp (ρ : ℝ) : cexp (π * I * n77_l9_xr ρ) = n74_k_E n77_l9_k_z (π * ρ) := by
  rw [n77_l9_xr, n74_k_E, n77_l9_m_cexp_eps, n77_l9_k_z]
  generalize Real.sin (9 / 10) = c
  congr 1
  apply Complex.ext <;> simp <;> ring

lemma n77_l9_m_qp3 (ρ : ℝ) (r : ℕ) :
    qPochhammer (n74_d_p (n77_l9_xr ρ) ^ 3) (n74_d_p (n77_l9_xr ρ) ^ 2) r =
      ∏ j ∈ range r, (1 + n74_k_E n77_l9_k_z ((j + 3 / 2) * (2 * π * ρ))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n77_l9_m_xr_exp]
  set w := n74_k_E n77_l9_k_z (π * ρ)
  have e : (-w) ^ 3 * ((-w) ^ 2) ^ j = -(w ^ (2 * j + 3)) := by
    rw [neg_sq, ← pow_mul, show (-w) ^ 3 = -(w ^ 3) by ring, neg_mul, ← pow_add]
    congr 2; ring
  rw [e, n74_k_E_pow, sub_neg_eq_add]
  congr 2; push_cast; ring

lemma n77_l9_m_qp2 (ρ : ℝ) (n : ℕ) :
    qPochhammer (n74_d_p (n77_l9_xr ρ) ^ 2) (n74_d_p (n77_l9_xr ρ) ^ 2) n =
      ∏ j ∈ range n, (1 - n74_k_E n77_l9_k_z ((j + 1) * (2 * π * ρ))) := by
  unfold qPochhammer
  refine prod_congr rfl fun j _ ↦ ?_
  rw [n74_d_p, n77_l9_m_xr_exp]
  set w := n74_k_E n77_l9_k_z (π * ρ)
  have e : (-w) ^ 2 * ((-w) ^ 2) ^ j = w ^ (2 * j + 2) := by
    rw [neg_sq, ← pow_mul, ← pow_add]; congr 1; ring
  rw [e, n74_k_E_pow]
  congr 2; push_cast; ring

lemma n77_l9_m_p_norm_xr (ρ : ℝ) : ‖n74_d_p (n77_l9_xr ρ)‖ = Real.exp (-(π * ρ * n77_l9_k_s)) := by
  rw [n74_d_p, norm_neg, n77_l9_m_xr_exp, n74_k_E_norm, n77_l9_k_z_re]

/-- The real form of the exponent: `e(r, n) ≥ r² − rn + n²/2`. -/
lemma n77_l9_m_e_ge (r n : ℕ) : (r : ℝ) ^ 2 - r * n + n ^ 2 / 2 ≤ n74_d_e r n := by
  have h1 := n74_d_e_add r n
  have h2 := n74_d_choose_two n
  have h1' : (n74_d_e r n : ℝ) + r * n = r ^ 2 + r + ((n + 1).choose 2 : ℕ) := by
    exact_mod_cast h1
  have h2' : 2 * (((n + 1).choose 2 : ℕ) : ℝ) = n * (n + 1) := by exact_mod_cast h2
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- `|TD(r, n)| ≤ exp(2C·log(1/h))·exp(Λ(rh, nh)/h)` on the ray, `h = 2πρ ≤ e^{−1}`. -/
theorem n77_l9_m_TD_Lam {ρ : ℝ} (hρ : 0 < ρ) (hh1 : 2 * π * ρ ≤ Real.exp (-1)) {ε : ℂ}
    (hε : ‖ε‖ = 1) (r n : ℕ) :
    ‖n74_d_TD ε (n74_d_p (n77_l9_xr ρ)) (r, n)‖ ≤
      Real.exp (2 * n74_k_C n77_l9_k_z * Real.log (1 / (2 * π * ρ))) *
        Real.exp (n77_l9_k_Lam (r * (2 * π * ρ)) (n * (2 * π * ρ)) / (2 * π * ρ)) := by
  have hpi := Real.pi_pos
  set h := 2 * π * ρ with hh
  have hh0 : 0 < h := by positivity
  have hz1 : ‖n77_l9_k_z‖ = 1 := n77_l9_k_z_norm
  have hP := (n74_k_P102_i hz1 n77_l9_k_zre_pos).1 h hh0 hh1
  have h3 := ((hP (3 / 2) (by simp)).1 r).2
  have h2 := ((hP 1 (by simp)).1 n).1
  set C := n74_k_C n77_l9_k_z
  set L := Real.log (1 / h)
  set Q3 := ∏ j ∈ range r, (1 + n74_k_E n77_l9_k_z ((j + 3 / 2) * h))
  set Q2 := ∏ j ∈ range n, (1 - n74_k_E n77_l9_k_z ((j + 1) * h))
  have hp1 : ‖n74_d_p (n77_l9_xr ρ)‖ < 1 := by
    rw [n77_l9_m_p_norm_xr, Real.exp_lt_one_iff, neg_lt_zero]
    have := n77_l9_k_s_pos; positivity
  have hQ3 : Q3 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 3) (by norm_num) r
    rwa [n77_l9_m_qp3] at this
  have hQ2 : Q2 ≠ 0 := by
    have := n74_d_qp_ne hp1 (k := 2) (by norm_num) n
    rwa [n77_l9_m_qp2] at this
  have hQ3n : 0 < ‖Q3‖ := norm_pos_iff.2 hQ3
  have hQ2n : 0 < ‖Q2‖ := norm_pos_iff.2 hQ2
  have l3 : Real.exp (-(n74_k_g2 n77_l9_k_z (r * h) / h) - C * L) ≤ ‖Q3‖ := by
    rw [← Real.exp_log hQ3n, Real.exp_le_exp]
    have := (abs_le.1 h3).1; linarith
  have l2 : Real.exp (-(n74_k_g1 n77_l9_k_z (n * h) / h) - C * L) ≤ ‖Q2‖ := by
    rw [← Real.exp_log hQ2n, Real.exp_le_exp]
    have := (abs_le.1 h2).1; linarith
  rw [n74_d_TD, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, hε, one_pow, one_mul,
    n77_l9_m_qp3, n77_l9_m_qp2, n77_l9_m_p_norm_xr, ← Real.exp_nat_mul]
  rw [div_le_iff₀ (mul_pos hQ3n hQ2n)]
  have hnum : (n74_d_e r n : ℝ) * -(π * ρ * n77_l9_k_s) ≤
      -(n77_l9_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h := by
    have he := n77_l9_m_e_ge r n
    have hs := n77_l9_k_s_pos
    have e1 : -(n77_l9_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h =
        -(π * ρ * n77_l9_k_s) * ((r : ℝ) ^ 2 - r * n + n ^ 2 / 2) := by
      rw [hh]; field_simp
    rw [e1, mul_comm]
    exact mul_le_mul_of_nonpos_left he (by have := mul_pos (mul_pos hpi hρ) hs; linarith)
  calc Real.exp ((n74_d_e r n : ℝ) * -(π * ρ * n77_l9_k_s))
      ≤ Real.exp (2 * C * L) * Real.exp (n77_l9_k_Lam (r * h) (n * h) / h) *
          (Real.exp (-(n74_k_g2 n77_l9_k_z (r * h) / h) - C * L) *
            Real.exp (-(n74_k_g1 n77_l9_k_z (n * h) / h) - C * L)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        unfold n77_l9_k_Lam
        have e2 : (-(n77_l9_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) +
            n74_k_g2 n77_l9_k_z (r * h) + n74_k_g1 n77_l9_k_z (n * h)) / h =
            -(n77_l9_k_s / 2) * ((r * h) ^ 2 - r * h * (n * h) + (n * h) ^ 2 / 2) / h +
              n74_k_g2 n77_l9_k_z (r * h) / h + n74_k_g1 n77_l9_k_z (n * h) / h := by
          rw [add_div, add_div]
        rw [e2]; linarith
    _ ≤ _ := by gcongr

end MockTheta.N77
