module

public import MockTheta.N73DT68
public import MockTheta.N74CP106
public import MockTheta.N73BT62d
public import MockTheta.N73DXHolo
public import MockTheta.N75C1P255
public import QSeries.Analytic.LaplaceAmp
public import QSeries.Analytic.RealTaylorBound
import Mathlib.Tactic

/-!
# v74 Theorem 69 (a): the radius `x = −iπ/ε` and the kernel integrals there

On the radius `x = −iπ/ε` (`n73d_t69_x ε`, `ε > 0`): `P = e^{−ε}`, `Q = e^{−2π²/ε}`, and the
kernel integrals of Theorem 68 are integrals over `ℝ` (the line `L*` is `ℝ`):

  `K̃(½ + jx) = (1/2π)·∫_ℝ h(u)·e^{−iπju/ε} du`,
  `h(u) = e^{−u²/(4ε)}·g(u)/(−Pe^u; P²)∞`, `g(u) = e^{u/2}/(1 + e^u)`,

(`n73d_t69_Kint`), so `|K̃(½ + jx)| ≤ K̃(½) = ρ̂₀ = (1/2π)∫h` (the Corollary of Theorem 68).
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Finset
open scoped Real
open Real (goldenRatio goldenRatio_pos inv_goldenRatio goldenConj one_lt_goldenRatio)

noncomputable section

namespace MockTheta.N73

open MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.V189 MockTheta.N55
  MockTheta.N74 QSeries.Analytic

/-! ### The radius -/

/-- The point `x = −iπ/ε` of the radius `R = −e^{−ε}`. -/
def n73d_t69_x (ε : ℝ) : ℂ := -((π / ε : ℝ) : ℂ) * I

variable {ε : ℝ}

lemma n73d_t69_inv (hε : 0 < ε) : (n73d_t69_x ε)⁻¹ = ((ε / π : ℝ) : ℂ) * I := by
  have hpi := Real.pi_pos
  rw [n73d_t69_x, inv_eq_of_mul_eq_one_right]
  have h : ((π / ε : ℝ) : ℂ) * ((ε / π : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, show π / ε * (ε / π) = 1 by field_simp, ofReal_one]
  linear_combination (-(((π / ε : ℝ) : ℂ) * ((ε / π : ℝ) : ℂ))) * I_sq + h

lemma n73d_t69_im (hε : 0 < ε) : (n73d_t69_x ε).im < 0 := by
  have hpi := Real.pi_pos
  simp only [n73d_t69_x, neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
    mul_zero, add_zero, neg_neg_iff_pos]
  positivity

lemma n73d_t69_P (hε : 0 < ε) : n27_P (n73d_t69_x ε) = ((rexp (-ε) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  rw [n27_P, div_eq_mul_inv, n73d_t69_inv hε, ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma n73d_t69_Qp (_hε : 0 < ε) (α : ℝ) :
    n27_Qp (n73d_t69_x ε) α = ((rexp (-(2 * π ^ 2 * α / ε)) : ℝ) : ℂ) := by
  rw [n27_Qp, n73d_t69_x, ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]; ring

lemma n73d_t69_Pp (hε : 0 < ε) (α : ℝ) :
    n27_Pp (n73d_t69_x ε) α = ((rexp (-(α * ε)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  rw [n27_Pp, div_eq_mul_inv, n73d_t69_inv hε, ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma n73d_t69_Q (hε : 0 < ε) : n27_Q (n73d_t69_x ε) = ((rexp (-(2 * π ^ 2 / ε)) : ℝ) : ℂ) := by
  have h := n73d_t69_Qp hε 1
  rw [n27_Qp] at h
  rw [n27_Q, show (2 * π ^ 2 / ε) = 2 * π ^ 2 * 1 / ε by ring, ← h]
  congr 1; push_cast; ring

lemma n73d_t69_Ix (_hε : 0 < ε) : I * n73d_t69_x ε = ((π / ε : ℝ) : ℂ) := by
  rw [n73d_t69_x]; ring_nf; rw [I_sq]; ring

/-! ### The product on the radius -/

/-- `(−Pe^u; P²)∞` with `P = e^{−ε}`, over `ℝ`. -/
def n73d_t69_pr (ε u : ℝ) : ℝ := qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2)

/-- `g(u) = e^{u/2}/(1 + e^u) = 1/(2cosh(u/2))`. -/
def n73d_t69_g (u : ℝ) : ℝ := rexp (u / 2) / (1 + rexp u)

/-- The density `h(u) = e^{−u²/(4ε)}·g(u)/(−Pe^u; P²)∞` of `ρ̂₀`. -/
def n73d_t69_h (ε u : ℝ) : ℝ := rexp (-(u ^ 2 / (4 * ε))) * n73d_t69_g u / n73d_t69_pr ε u

lemma n73d_t69_pr_eq (hε : 0 < ε) (u : ℝ) :
    n73d_t69_pr ε u = rexp (∑' k : ℕ, n55c_g (rexp u) ((2 * k + 1) * ε)) := by
  rw [← n55c_log_qPoch (Real.exp_pos u).le hε, n73d_t69_pr, Real.exp_log]
  have hsum := (n55c_sum_bounds (Real.exp_pos u).le hε).1
  have hq : ‖rexp (-ε) ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) two_ne_zero
  have hterm : ∀ k : ℕ, 1 - -(rexp (-ε) * rexp u) * (rexp (-ε) ^ 2) ^ k =
      1 + rexp u * rexp (-((2 * k + 1) * ε)) := by
    intro k
    have e1 : rexp (-ε) * (rexp (-ε) ^ 2) ^ k = rexp (-((2 * k + 1) * ε)) := by
      rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    linear_combination rexp u * e1
  have hP := hasProd_qPochhammerInf (-(rexp (-ε) * rexp u)) hq
  simp_rw [hterm] at hP
  have hP2 := Real.hasProd_of_hasSum_log (fun k ↦ n55c_one_add_pos (Real.exp_pos u).le _)
    hsum.hasSum
  rw [hP.unique hP2]
  exact Real.exp_pos _

lemma n73d_t69_pr_pos (hε : 0 < ε) (u : ℝ) : 0 < n73d_t69_pr ε u := by
  rw [n73d_t69_pr_eq hε]; exact Real.exp_pos _

/-- The complex product on the radius is the real one. -/
lemma n73d_t69_pr_cast (hε : 0 < ε) (u : ℝ) :
    qPochhammerInf (-((rexp (-ε) : ℝ) : ℂ) * ((rexp u : ℝ) : ℂ)) (((rexp (-ε) : ℝ) : ℂ) ^ 2) =
      ((n73d_t69_pr ε u : ℝ) : ℂ) := by
  have hq : ‖rexp (-ε) ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) two_ne_zero
  have hqc : ‖((rexp (-ε) : ℝ) : ℂ) ^ 2‖ < 1 := by
    rwa [← ofReal_pow, Complex.norm_real]
  have hP := (hasProd_qPochhammerInf (-(rexp (-ε) * rexp u)) hq).map ofRealHom
    Complex.continuous_ofReal
  have hC := hasProd_qPochhammerInf (-((rexp (-ε) : ℝ) : ℂ) * ((rexp u : ℝ) : ℂ)) hqc
  refine hC.unique ?_
  convert hP using 1
  all_goals first | (funext k; simp) | simp [n73d_t69_pr]

/-! ### The kernel integrals on the radius -/

/-- The integrand of `K̃(½ + jx)` on the radius, in the variable `u = 2πs`:
`h(u)·e^{−iπju/ε}`. -/
def n73d_t69_H (ε : ℝ) (j : ℕ) (u : ℝ) : ℂ :=
  ((n73d_t69_h ε u : ℝ) : ℂ) * cexp (-((π * j * u / ε : ℝ) : ℂ) * I)

lemma n73d_t69_s (hε : 0 < ε) (M : ℝ) :
    I * (M / n73d_t69_x ε + ((0 : ℝ) : ℂ)) = (((-2 * ε * M) / (2 * π) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  rw [ofReal_zero, add_zero, div_eq_mul_inv, n73d_t69_inv hε]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma n73d_t69_integrand (hε : 0 < ε) (j : ℕ) (u : ℝ) :
    cexp (-(π * I * n73d_t69_x ε * (((u / (2 * π)) : ℝ) : ℂ) ^ 2) +
        2 * π * (1 / 2 + (j : ℂ) * n73d_t69_x ε) * (((u / (2 * π)) : ℝ) : ℂ)) /
      ((1 + cexp (2 * π * (((u / (2 * π)) : ℝ) : ℂ)) / 1) *
        qPochhammerInf (-n27_P (n73d_t69_x ε) * cexp (2 * π * (((u / (2 * π)) : ℝ) : ℂ)))
          (n27_P (n73d_t69_x ε) ^ 2)) = n73d_t69_H ε j u := by
  have hpi := Real.pi_pos
  have he : cexp (2 * π * (((u / (2 * π)) : ℝ) : ℂ)) = ((rexp u : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; field_simp
  rw [he, n73d_t69_P hε, n73d_t69_pr_cast hε, div_one]
  have hex : cexp (-(π * I * n73d_t69_x ε * (((u / (2 * π)) : ℝ) : ℂ) ^ 2) +
        2 * π * (1 / 2 + (j : ℂ) * n73d_t69_x ε) * (((u / (2 * π)) : ℝ) : ℂ)) =
      ((rexp (-(u ^ 2 / (4 * ε))) * rexp (u / 2) : ℝ) : ℂ) *
        cexp (-((π * j * u / ε : ℝ) : ℂ) * I) := by
    rw [ofReal_mul, ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [n73d_t69_x]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have h1 : (1 : ℂ) + ((rexp u : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_add]; exact_mod_cast (by positivity : (0 : ℝ) < 1 + rexp u).ne'
  have h2 : ((n73d_t69_pr ε u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (n73d_t69_pr_pos hε u).ne'
  rw [hex, n73d_t69_H, n73d_t69_h, n73d_t69_g]
  push_cast
  field_simp

/-- **The kernel integrals on the radius**: `K̃(½ + jx) = (1/2π)·∫_ℝ h(u)e^{−iπju/ε} du`. -/
lemma n73d_t69_Kint (hε : 0 < ε) (j : ℕ) :
    n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + j * n73d_t69_x ε) =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ, n73d_t69_H ε j u := by
  have hpi := Real.pi_pos
  have hpre : -(I / n73d_t69_x ε) = ((ε / π : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, n73d_t69_inv hε]; ring_nf; rw [I_sq]; ring
  have hcv : ∫ M : ℝ, n73d_t69_H ε j (-2 * ε * M) =
      ((1 / (2 * ε) : ℝ) : ℂ) * ∫ u : ℝ, n73d_t69_H ε j u := by
    rw [Measure.integral_comp_mul_left (fun u ↦ n73d_t69_H ε j u) (-2 * ε), Complex.real_smul]
    congr 2
    rw [abs_inv, abs_of_neg (by linarith), one_div]; ring
  rw [n27_Kint, hpre]
  calc ((ε / π : ℝ) : ℂ) * _ = ((ε / π : ℝ) : ℂ) * ∫ M : ℝ, n73d_t69_H ε j (-2 * ε * M) := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun M ↦ ?_)
        simp only
        rw [n73d_t69_s hε M, ← n73d_t69_integrand hε j]
    _ = _ := by
        rw [hcv, ← mul_assoc, ← ofReal_mul]
        congr 2
        field_simp

/-! ### `ρ̂₀` and the bound `|K̃(½ + jx)| ≤ ρ̂₀` -/

lemma n73d_t69_g_pos (u : ℝ) : 0 < n73d_t69_g u := by unfold n73d_t69_g; positivity

lemma n73d_t69_g_le (u : ℝ) : n73d_t69_g u ≤ 1 := by
  unfold n73d_t69_g
  rw [div_le_one (by positivity)]
  have h1 : rexp (u / 2) ≤ 1 + rexp (u / 2) ^ 2 := by nlinarith [sq_nonneg (rexp (u / 2) - 1)]
  rw [← Real.exp_nat_mul] at h1
  calc rexp (u / 2) ≤ 1 + rexp (↑2 * (u / 2)) := h1
    _ = 1 + rexp u := by congr 2; ring

lemma n73d_t69_pr_ge (hε : 0 < ε) (u : ℝ) : 1 ≤ n73d_t69_pr ε u := by
  rw [n73d_t69_pr_eq hε]
  refine Real.one_le_exp (tsum_nonneg fun k ↦ ?_)
  unfold n55c_g
  have := mul_pos (Real.exp_pos u) (Real.exp_pos (-((2 * (k : ℝ) + 1) * ε)))
  exact Real.log_nonneg (by linarith)

lemma n73d_t69_pr_cont (hε : 0 < ε) : Continuous (n73d_t69_pr ε) := by
  have hqc : ‖((rexp (-ε) : ℝ) : ℂ) ^ 2‖ < 1 := by
    rw [← ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) two_ne_zero
  have h : Continuous fun u : ℝ ↦ qPochhammerInf (-((rexp (-ε) : ℝ) : ℂ) * ((rexp u : ℝ) : ℂ))
      (((rexp (-ε) : ℝ) : ℂ) ^ 2) :=
    (differentiable_qPochhammerInf hqc).continuous.comp (by fun_prop)
  refine (Complex.continuous_re.comp h).congr fun u ↦ ?_
  rw [Function.comp_apply, n73d_t69_pr_cast hε, ofReal_re]

lemma n73d_t69_h_nonneg (hε : 0 < ε) (u : ℝ) : 0 ≤ n73d_t69_h ε u := by
  unfold n73d_t69_h
  have := n73d_t69_g_pos u
  have := n73d_t69_pr_pos hε u
  positivity

lemma n73d_t69_h_cont (hε : 0 < ε) : Continuous (n73d_t69_h ε) := by
  have hg : Continuous n73d_t69_g := by
    unfold n73d_t69_g
    exact Continuous.div (by fun_prop) (by fun_prop) fun u ↦
      (by positivity : (0 : ℝ) < 1 + rexp u).ne'
  unfold n73d_t69_h
  exact Continuous.div ((by fun_prop : Continuous fun u : ℝ ↦ rexp (-(u ^ 2 / (4 * ε)))).mul hg)
    (n73d_t69_pr_cont hε) fun u ↦ (n73d_t69_pr_pos hε u).ne'

lemma n73d_t69_h_le (hε : 0 < ε) (u : ℝ) : n73d_t69_h ε u ≤ rexp (-(1 / (4 * ε)) * u ^ 2) := by
  unfold n73d_t69_h
  have hg := n73d_t69_g_le u
  have hg0 := n73d_t69_g_pos u
  have hp := n73d_t69_pr_ge hε u
  rw [div_le_iff₀ (by linarith)]
  have e : rexp (-(1 / (4 * ε)) * u ^ 2) = rexp (-(u ^ 2 / (4 * ε))) := by
    congr 1; field_simp
  rw [e]
  have h0 := Real.exp_pos (-(u ^ 2 / (4 * ε)))
  nlinarith [mul_le_mul_of_nonneg_left hg h0.le, mul_le_mul_of_nonneg_left hp h0.le]

lemma n73d_t69_h_int (hε : 0 < ε) : Integrable (n73d_t69_h ε) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * ε)))
    (n73d_t69_h_cont hε).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (n73d_t69_h_nonneg hε u)]
  exact n73d_t69_h_le hε u

/-- `ρ̂₀ = (1/2π)∫_ℝ h(u) du`. -/
def n73d_t69_rho (ε : ℝ) : ℝ := 1 / (2 * π) * ∫ u : ℝ, n73d_t69_h ε u

lemma n73d_t69_K0 (hε : 0 < ε) :
    n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + ((0 : ℕ) : ℂ) * n73d_t69_x ε) =
      ((n73d_t69_rho ε : ℝ) : ℂ) := by
  rw [n73d_t69_Kint hε 0, n73d_t69_rho, ofReal_mul, ← integral_complex_ofReal]
  congr 2
  funext u
  simp [n73d_t69_H]

lemma n73d_t69_K_le (hε : 0 < ε) (j : ℕ) :
    ‖n27_Kint (n73d_t69_x ε) 1 0 (1 / 2 + (j : ℂ) * n73d_t69_x ε)‖ ≤ n73d_t69_rho ε := by
  have hpi := Real.pi_pos
  rw [n73d_t69_Kint hε j, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    n73d_t69_rho]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
    (by positivity)
  congr 1
  funext u
  have hn : ‖cexp (-((π * j * u / ε : ℝ) : ℂ) * I)‖ = 1 := by
    rw [show -((π * j * u / ε : ℝ) : ℂ) * I = ((-(π * j * u / ε) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [n73d_t69_H, norm_mul, Complex.norm_real, Real.norm_of_nonneg (n73d_t69_h_nonneg hε u), hn,
    mul_one]

lemma n73d_t69_rho_pos (hε : 0 < ε) : 0 < n73d_t69_rho ε := by
  have hpi := Real.pi_pos
  unfold n73d_t69_rho
  refine mul_pos (by positivity) ?_
  refine integral_pos_iff_support_of_nonneg (n73d_t69_h_nonneg hε) (n73d_t69_h_int hε) |>.2 ?_
  have : Function.support (n73d_t69_h ε) = Set.univ := by
    ext u
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    unfold n73d_t69_h
    have := n73d_t69_g_pos u
    have := n73d_t69_pr_pos hε u
    positivity
  rw [this]; simp

/-! ### The phase `f(u) = Li₂(−e^u) − u²/2` and the amplitude `g` -/

/-- The phase `f(u) = Li₂(−e^u) − u²/2` (real part of the principal `Li₂`). -/
def n73d_t69_Phi (u : ℝ) : ℝ := n74_c_Li2 u - u ^ 2 / 2

/-- The derivatives `f, f′, f″, f‴, f⁗` (and `0` beyond). -/
def n73d_t69_F : ℕ → ℝ → ℝ
  | 0 => n73d_t69_Phi
  | 1 => fun u ↦ -n74_c_f u - u
  | 2 => fun u ↦ -n74_c_sig u - 1
  | 3 => fun u ↦ -(n74_c_sig u * (1 - n74_c_sig u))
  | 4 => fun u ↦ -(n74_c_sig u * (1 - n74_c_sig u) * (1 - 2 * n74_c_sig u))
  | _ => fun _ ↦ 0

/-- The amplitude `g` and its first two derivatives. -/
def n73d_t69_G : ℕ → ℝ → ℝ
  | 0 => n73d_t69_g
  | 1 => fun u ↦ n73d_t69_g u * (1 / 2 - n74_c_sig u)
  | 2 => fun u ↦ n73d_t69_g u * ((1 / 2 - n74_c_sig u) ^ 2 - n74_c_sig u * (1 - n74_c_sig u))
  | _ => fun _ ↦ 0

lemma n73d_t69_dLi2 (u : ℝ) : HasDerivAt n74_c_Li2 (-n74_c_f u) u := by
  have h := HasDerivAt.comp u (n55c_hasDerivAt_F (w := 1) zero_le_one (-u)) (hasDerivAt_neg u)
  convert h using 1
  · funext v; simp [n74_c_Li2, n55c_F]
  · simp [n74_c_f, n55c_g]

lemma n73d_t69_dF (k : ℕ) (hk : k < 4) (u : ℝ) :
    HasDerivAt (n73d_t69_F k) (n73d_t69_F (k + 1) u) u := by
  have hs := n74_c_hasDerivAt_sig u
  interval_cases k
  · change HasDerivAt (fun x ↦ n74_c_Li2 x - x ^ 2 / 2) (-n74_c_f u - u) u
    have h := (n73d_t69_dLi2 u).sub ((hasDerivAt_pow 2 u).div_const 2)
    convert h using 1
    norm_num
  · change HasDerivAt (fun x ↦ -n74_c_f x - x) (-n74_c_sig u - 1) u
    exact (n74_c_hasDerivAt_f u).neg.sub (hasDerivAt_id' u)
  · change HasDerivAt (fun x ↦ -n74_c_sig x - 1) (-(n74_c_sig u * (1 - n74_c_sig u))) u
    exact hs.neg.sub_const 1
  · change HasDerivAt (fun x ↦ -(n74_c_sig x * (1 - n74_c_sig x)))
      (-(n74_c_sig u * (1 - n74_c_sig u) * (1 - 2 * n74_c_sig u))) u
    have h := (hs.mul (hs.const_sub 1)).neg
    convert h using 1
    ring

lemma n73d_t69_dg (u : ℝ) : HasDerivAt n73d_t69_g (n73d_t69_g u * (1 / 2 - n74_c_sig u)) u := by
  have h1 : 0 < 1 + rexp u := by positivity
  change HasDerivAt (fun x ↦ rexp (x / 2) / (1 + rexp x)) _ u
  have h := ((hasDerivAt_id' u).div_const 2).exp.div ((Real.hasDerivAt_exp u).const_add 1) h1.ne'
  convert h using 1
  simp only [n73d_t69_g, n74_c_sig]
  field_simp

lemma n73d_t69_dG (k : ℕ) (hk : k < 2) (u : ℝ) :
    HasDerivAt (n73d_t69_G k) (n73d_t69_G (k + 1) u) u := by
  have hs := n74_c_hasDerivAt_sig u
  interval_cases k
  · exact n73d_t69_dg u
  · change HasDerivAt (fun x ↦ n73d_t69_g x * (1 / 2 - n74_c_sig x)) _ u
    have h := (n73d_t69_dg u).mul (hs.const_sub (1 / 2))
    convert h using 1
    simp only [n73d_t69_G]; ring

lemma n73d_t69_F4_le (u : ℝ) : |n73d_t69_F 4 u| ≤ 1 / 4 := by
  obtain ⟨h0, h1⟩ := n74_c_sig_mem u
  simp only [n73d_t69_F, abs_neg]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (n74_c_sig u - 1 / 2)]

lemma n73d_t69_G2_le (u : ℝ) : |n73d_t69_G 2 u| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := n74_c_sig_mem u
  have hg0 := n73d_t69_g_pos u
  have hg1 := n73d_t69_g_le u
  simp only [n73d_t69_G]
  rw [abs_mul, abs_of_pos hg0]
  have : |(1 / 2 - n74_c_sig u) ^ 2 - n74_c_sig u * (1 - n74_c_sig u)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  nlinarith [abs_nonneg ((1 / 2 - n74_c_sig u) ^ 2 - n74_c_sig u * (1 - n74_c_sig u))]

lemma n73d_t69_G1_le (u : ℝ) : |n73d_t69_G 1 u| ≤ 1 := by
  obtain ⟨h0, h1⟩ := n74_c_sig_mem u
  have hg0 := n73d_t69_g_pos u
  have hg1 := n73d_t69_g_le u
  simp only [n73d_t69_G]
  rw [abs_mul, abs_of_pos hg0]
  have : |1 / 2 - n74_c_sig u| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (1 / 2 - n74_c_sig u)]

/-! ### The saddle `u₀ = log ϕ`, `ϕ = 1/φ` -/

/-- `u₀ = log ϕ`, `ϕ = φ⁻¹ = (√5 − 1)/2`. -/
def n73d_t69_u0 : ℝ := Real.log goldenRatio⁻¹

lemma n73d_t69_gold_pos : 0 < goldenRatio⁻¹ := inv_pos.2 goldenRatio_pos

lemma n73d_t69_gold_eq : goldenRatio⁻¹ = (√5 - 1) / 2 := by
  rw [inv_goldenRatio, goldenConj]; ring

lemma n73d_t69_exp_u0 : rexp n73d_t69_u0 = goldenRatio⁻¹ :=
  Real.exp_log n73d_t69_gold_pos

lemma n73d_t69_sig_u0 : n74_c_sig n73d_t69_u0 = goldenRatio⁻¹ ^ 2 := by
  have hg := n73b_t62d_gold
  have h0 := n73d_t69_gold_pos
  rw [n74_c_sig, n73d_t69_exp_u0, div_eq_iff (by positivity)]
  linear_combination (-goldenRatio⁻¹) * hg

lemma n73d_t69_F1_u0 : n73d_t69_F 1 n73d_t69_u0 = 0 := by
  have hg := n73b_t62d_gold
  have h0 := n73d_t69_gold_pos
  simp only [n73d_t69_F, n74_c_f, n73d_t69_u0]
  rw [Real.exp_log h0, show 1 + goldenRatio⁻¹ = (goldenRatio⁻¹)⁻¹ from
    eq_inv_of_mul_eq_one_left (by linear_combination hg),
    Real.log_inv]
  ring

lemma n73d_t69_Phi_u0 : n73d_t69_Phi n73d_t69_u0 = -(π ^ 2 / 15) := by
  have h0 := n73d_t69_gold_pos
  have hl := n73b_t62d_Li2_neg_gold
  have hle : |(-goldenRatio⁻¹ : ℝ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos h0]; exact inv_le_one_of_one_le₀ one_lt_goldenRatio.le
  have hne : (-goldenRatio⁻¹ : ℝ) ≠ 1 := by linarith
  have hc := MockTheta.N75.n75_c1_Li2c_ofReal hle hne
  simp only [n73d_t69_Phi, n74_c_Li2, n73d_t69_exp_u0]
  rw [show -((goldenRatio⁻¹ : ℝ) : ℂ) = (((-goldenRatio⁻¹) : ℝ) : ℂ) by push_cast; ring, hc,
    ofReal_re, hl, n73d_t69_u0, Real.log_inv]
  ring

/-- `A = −f″(u₀) = 1 + ϕ²`. -/
def n73d_t69_A : ℝ := 1 + goldenRatio⁻¹ ^ 2

lemma n73d_t69_F2_u0 : n73d_t69_F 2 n73d_t69_u0 = -n73d_t69_A := by
  simp only [n73d_t69_F, n73d_t69_sig_u0, n73d_t69_A]; ring

lemma n73d_t69_g_u0_sq : n73d_t69_g n73d_t69_u0 ^ 2 = goldenRatio⁻¹ ^ 3 := by
  have hg := n73b_t62d_gold
  have h0 := n73d_t69_gold_pos
  have he : rexp (n73d_t69_u0 / 2) ^ 2 = goldenRatio⁻¹ := by
    rw [← Real.exp_nat_mul, ← n73d_t69_exp_u0]; congr 1; push_cast; ring
  rw [n73d_t69_g, div_pow, he, n73d_t69_exp_u0, div_eq_iff (by positivity)]
  have h1 : goldenRatio⁻¹ * (1 + goldenRatio⁻¹) = 1 := by linear_combination hg
  linear_combination (-goldenRatio⁻¹ * (goldenRatio⁻¹ * (1 + goldenRatio⁻¹) + 1)) * h1

lemma n73d_t69_g_u0_ge : 1 / 4 ≤ n73d_t69_g n73d_t69_u0 := by
  have h := n73d_t69_g_u0_sq
  have hg0 := n73d_t69_g_pos n73d_t69_u0
  have h5 : (2 : ℝ) ≤ √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hϕ : 1 / 2 ≤ goldenRatio⁻¹ := by rw [n73d_t69_gold_eq]; linarith
  have : (1 / 4 : ℝ) ^ 2 ≤ n73d_t69_g n73d_t69_u0 ^ 2 := by
    rw [h]; nlinarith [pow_le_pow_left₀ (by norm_num) hϕ 3]
  exact (pow_le_pow_iff_left₀ (by norm_num) hg0.le two_ne_zero).1 this

/-- The constant `C₀ = √2·ϕ/5^{1/4}` (`5^{1/4} = √√5`). -/
def n73d_t69_C0 : ℝ := √2 * goldenRatio⁻¹ / √(√5)

lemma n73d_t69_C0_eq : √2 * n73d_t69_g n73d_t69_u0 / √n73d_t69_A = n73d_t69_C0 := by
  have hg0 := n73d_t69_g_pos n73d_t69_u0
  have h0 := n73d_t69_gold_pos
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have h5 : 0 < √5 := by positivity
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hA5 : n73d_t69_A = √5 * goldenRatio⁻¹ := by
    rw [n73d_t69_A, n73d_t69_gold_eq]; nlinarith [hs5]
  rw [n73d_t69_C0]
  have l : 0 ≤ √2 * n73d_t69_g n73d_t69_u0 / √n73d_t69_A := by positivity
  have r : 0 ≤ √2 * goldenRatio⁻¹ / √(√5) := by positivity
  refine (pow_left_inj₀ l r two_ne_zero).1 ?_
  rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hA.le,
    Real.sq_sqrt h5.le, n73d_t69_g_u0_sq, hA5]
  field_simp

lemma n73d_t69_C0_pos : 0 < n73d_t69_C0 := by
  have h0 := n73d_t69_gold_pos
  unfold n73d_t69_C0; positivity

/-! ### Laplace's method for `ρ̂₀` -/

lemma n73d_t69_h_eq (hε : 0 < ε) (u : ℝ) : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ ε / 2 ∧
    n73d_t69_h ε u = rexp (n73d_t69_Phi u / (2 * ε)) * n73d_t69_g u * rexp θ := by
  obtain ⟨h1, h2⟩ := n55c_lemmaP42 (Real.exp_pos u).le hε
  have hp := n73d_t69_pr_pos hε u
  have hs := (n74_c_sig_mem u).2
  set L := -Real.log (n73d_t69_pr ε u)
  change n74_c_Li2 u / (2 * ε) ≤ L at h1
  change L ≤ n74_c_Li2 u / (2 * ε) + ε / 2 * n74_c_sig u at h2
  refine ⟨L - n74_c_Li2 u / (2 * ε), by linarith, by nlinarith, ?_⟩
  have e : n73d_t69_pr ε u = rexp (-L) := by rw [neg_neg, Real.exp_log hp]
  have key : rexp (-(u ^ 2 / (4 * ε))) * rexp L =
      rexp (n73d_t69_Phi u / (2 * ε)) * rexp (L - n74_c_Li2 u / (2 * ε)) := by
    rw [← Real.exp_add, ← Real.exp_add, n73d_t69_Phi]; congr 1; field_simp; ring
  rw [n73d_t69_h, e, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  linear_combination (n73d_t69_g u) * key

lemma n73d_t69_cexp (ε v : ℝ) :
    cexp (((v : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ)) = ((rexp (v / (2 * ε)) : ℝ) : ℂ) := by
  rw [ofReal_exp]; push_cast; rfl

lemma n73d_t69_Phi_cont : Continuous n73d_t69_Phi :=
  continuous_iff_continuousAt.2 fun u ↦ (n73d_t69_dF 0 (by norm_num) u).continuousAt

lemma n73d_t69_g_cont : Continuous n73d_t69_g :=
  continuous_iff_continuousAt.2 fun u ↦ (n73d_t69_dg u).continuousAt

/-- The Laplace approximation of `∫h`. -/
def n73d_t69_M (ε : ℝ) : ℝ :=
  √(4 * π * ε / n73d_t69_A) * rexp (n73d_t69_Phi n73d_t69_u0 / (2 * ε)) *
    n73d_t69_g n73d_t69_u0

lemma n73d_t69_M_pos (hε : 0 < ε) : 0 < n73d_t69_M ε := by
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have := n73d_t69_g_pos n73d_t69_u0
  have := Real.pi_pos
  unfold n73d_t69_M; positivity

lemma n73d_t69_concave (s : ℝ) :
    n73d_t69_Phi (n73d_t69_u0 + s) - n73d_t69_Phi n73d_t69_u0 ≤ -(s ^ 2 / 2) := by
  have h := real_le_zero_of_deriv2_nonpos
    (R := fun s ↦ n73d_t69_Phi (n73d_t69_u0 + s) - n73d_t69_Phi n73d_t69_u0 + s ^ 2 / 2)
    (R₁ := fun s ↦ n73d_t69_F 1 (n73d_t69_u0 + s) + s)
    (R₂ := fun s ↦ n73d_t69_F 2 (n73d_t69_u0 + s) + 1) ?_ ?_ ?_ ?_ ?_ s
  · linarith
  · intro x
    have h0 := (n73d_t69_dF 0 (by norm_num) (n73d_t69_u0 + x)).comp_const_add n73d_t69_u0 x
    refine ((h0.sub_const (n73d_t69_Phi n73d_t69_u0)).add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
    norm_num
  · intro x
    exact ((n73d_t69_dF 1 (by norm_num) (n73d_t69_u0 + x)).comp_const_add n73d_t69_u0 x).add
      (hasDerivAt_id' x)
  · intro x
    have := (n74_c_sig_mem (n73d_t69_u0 + x)).1
    simp only [n73d_t69_F]; linarith
  · simp
  · simp [n73d_t69_F1_u0]

/-- **Laplace's method for `∫h`**: `|∫h − M(ε)| ≤ K·ε·M(ε)` for small `ε`. -/
lemma n73d_t69_laplace : ∃ ε₁ > 0, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    |(∫ u : ℝ, n73d_t69_h ε u) - n73d_t69_M ε| ≤ K * ε * n73d_t69_M ε := by
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := 1 / 2) (r := 1) (C₄ := 1 / 4) (Φ3 := 1)
    (C := 3) (G0 := 1) (G1 := 1) (L := 1 / 2) (A := 2) (γ := 1 / 4) (by norm_num) one_pos
    (by norm_num) zero_le_one (by norm_num) zero_le_one zero_le_one (by norm_num) two_pos
    (by norm_num)
  refine ⟨min 1 (T₀ / 2), lt_min one_pos (by positivity), 2 * K, fun ε hε hε1 ↦ ?_⟩
  have hε1' : ε ≤ 1 := hε1.trans (min_le_left _ _)
  have hεT : 2 * ε ≤ T₀ := by linarith [min_le_right 1 (T₀ / 2)]
  have hpi := Real.pi_pos
  have hA : 0 < n73d_t69_A := by unfold n73d_t69_A; positivity
  have hA2 : n73d_t69_A ≤ 2 := by
    have := n73d_t69_gold_pos
    have : goldenRatio⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_goldenRatio.le
    unfold n73d_t69_A; nlinarith
  have hg0 := n73d_t69_g_u0_ge
  have hg01 := n73d_t69_g_le n73d_t69_u0
  have ht : ((2 * ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * ε).ne'
  have htn : ‖((2 * ε : ℝ) : ℂ)‖ = 2 * ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp3 : rexp (ε / 2) ≤ 3 := by
    calc rexp (ε / 2) ≤ rexp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨hfi, hb⟩ := hK ((2 * ε : ℝ) : ℂ) ht (by rw [htn]; exact hεT)
    ((n73d_t69_Phi n73d_t69_u0 : ℝ) : ℂ) ((-n73d_t69_A : ℝ) : ℂ)
    ((n73d_t69_F 3 n73d_t69_u0 / 6 : ℝ) : ℂ)
    ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) ((n73d_t69_G 1 n73d_t69_u0 : ℝ) : ℂ)
    (fun s ↦ ((n73d_t69_Phi (n73d_t69_u0 + s) : ℝ) : ℂ))
    (fun s ↦ ((n73d_t69_h ε (n73d_t69_u0 + s) : ℝ) : ℂ))
    (fun s ↦ ((n73d_t69_g (n73d_t69_u0 + s) : ℝ) : ℂ))
    (by exact_mod_cast (neg_neg_iff_pos.2 hA).ne)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hA]; exact hA2)
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hg0)
    (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      obtain ⟨h0, h1⟩ := n74_c_sig_mem n73d_t69_u0
      simp only [n73d_t69_F, abs_neg]
      rw [div_le_one (by norm_num), abs_of_nonneg (mul_nonneg h0 (by linarith))]
      nlinarith)
    (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hg01)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact n73d_t69_G1_le n73d_t69_u0)
    (Complex.continuous_ofReal.comp
      (n73d_t69_Phi_cont.comp (continuous_const_add _))).measurable
    (Complex.continuous_ofReal.comp (n73d_t69_g_cont.comp (continuous_const_add _))).measurable
    (by
      refine Continuous.aestronglyMeasurable ?_
      exact Complex.continuous_ofReal.comp ((n73d_t69_h_cont hε).comp (by fun_prop)))
    (by
      intro s _
      have h := real_taylor_abs_le (n := 4) (F := n73d_t69_F) (fun k hk x ↦ n73d_t69_dF k hk x)
        (M := 1 / 4) n73d_t69_F4_le n73d_t69_u0 s
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, n73d_t69_F1_u0, n73d_t69_F2_u0]
        at h
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have e4 : s ^ 4 = |s| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
      rw [e4]
      convert h using 2
      simp only [n73d_t69_F, Nat.factorial]
      push_cast
      ring)
    (by
      intro s
      rw [htn, ← Complex.ofReal_sub, ← Complex.ofReal_div, div_self (by positivity : 2 * ε ≠ 0),
        Complex.ofReal_one, mul_one, ofReal_re]
      have h := n73d_t69_concave s
      have : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
      linarith)
    (by
      intro s _
      have h := real_taylor_abs_le (n := 2) (F := n73d_t69_G) (fun k hk x ↦ n73d_t69_dG k hk x)
        (M := 1 / 2) n73d_t69_G2_le n73d_t69_u0 s
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show s ^ 2 = |s| ^ 2 from (sq_abs s).symm]
      convert h using 2
      simp only [n73d_t69_G, Nat.factorial]
      push_cast
      ring)
    (by
      intro s
      rw [Complex.norm_real, Real.norm_of_nonneg (n73d_t69_g_pos _).le]
      have := n73d_t69_g_le (n73d_t69_u0 + s)
      have : 1 ≤ rexp (3 * |s|) := Real.one_le_exp (by positivity)
      nlinarith)
    (by
      intro s
      obtain ⟨θ, hθ0, hθ1, he⟩ := n73d_t69_h_eq hε (n73d_t69_u0 + s)
      rw [Complex.norm_real, Real.norm_of_nonneg (n73d_t69_h_nonneg hε _), n73d_t69_cexp,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, he]
      have hg := n73d_t69_g_le (n73d_t69_u0 + s)
      have hg' := n73d_t69_g_pos (n73d_t69_u0 + s)
      have : rexp θ ≤ 3 := (Real.exp_le_exp.2 hθ1).trans hexp3
      have : 1 ≤ rexp (3 * |s|) := Real.one_le_exp (by positivity)
      have hE := Real.exp_pos (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε))
      have hθ := Real.exp_pos θ
      have h1 : n73d_t69_g (n73d_t69_u0 + s) * rexp θ ≤ 3 := by nlinarith
      calc rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) * n73d_t69_g (n73d_t69_u0 + s) * rexp θ
          = rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) *
              (n73d_t69_g (n73d_t69_u0 + s) * rexp θ) := by ring
        _ ≤ rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε)) * (3 * rexp (3 * |s|)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hE.le
        _ = _ := by ring)
    (by
      intro s _
      obtain ⟨θ, hθ0, hθ1, he⟩ := n73d_t69_h_eq hε (n73d_t69_u0 + s)
      rw [n73d_t69_cexp, ← Complex.ofReal_mul, ← Complex.ofReal_sub, htn]
      simp only [Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, he]
      have hg := n73d_t69_g_le (n73d_t69_u0 + s)
      have hg' := n73d_t69_g_pos (n73d_t69_u0 + s)
      have hE := Real.exp_pos (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε))
      have hθe : rexp θ ≤ 3 := (Real.exp_le_exp.2 hθ1).trans hexp3
      have h1 : 1 ≤ rexp θ := Real.one_le_exp hθ0
      have h2 : rexp θ - 1 ≤ θ * rexp θ := by
        have := Real.add_one_le_exp (-θ)
        rw [Real.exp_neg] at this
        have hθp := Real.exp_pos θ
        rw [← sub_nonneg]
        have : 0 ≤ (θ * rexp θ - (rexp θ - 1)) := by
          have := mul_le_mul_of_nonneg_left this hθp.le
          rw [mul_inv_cancel₀ hθp.ne'] at this
          nlinarith
        linarith
      have h3 : rexp θ - 1 ≤ 6 * ε := by nlinarith
      set E := rexp (n73d_t69_Phi (n73d_t69_u0 + s) / (2 * ε))
      rw [show E * n73d_t69_g (n73d_t69_u0 + s) * rexp θ - E * n73d_t69_g (n73d_t69_u0 + s) =
        E * n73d_t69_g (n73d_t69_u0 + s) * (rexp θ - 1) by ring, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc E * n73d_t69_g (n73d_t69_u0 + s) * (rexp θ - 1) ≤ E * 1 * (6 * ε) := by gcongr
        _ = 3 * (2 * ε) * E := by ring)
  have hM : (2 * π * ((2 * ε : ℝ) : ℂ) / -((-n73d_t69_A : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      cexp (((n73d_t69_Phi n73d_t69_u0 : ℝ) : ℂ) / ((2 * ε : ℝ) : ℂ)) *
        ((n73d_t69_g n73d_t69_u0 : ℝ) : ℂ) =
      ((n73d_t69_M ε : ℝ) : ℂ) := by
    rw [n73d_t69_cexp, n73d_t69_M, Real.sqrt_eq_rpow,
      show 2 * π * ((2 * ε : ℝ) : ℂ) / -((-n73d_t69_A : ℝ) : ℂ) =
        ((4 * π * ε / n73d_t69_A : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity)]
    push_cast; ring
  have hI : ∫ s : ℝ, ((n73d_t69_h ε (n73d_t69_u0 + s) : ℝ) : ℂ) =
      ((∫ u : ℝ, n73d_t69_h ε u : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_add_left_eq_self (fun u ↦ n73d_t69_h ε u) n73d_t69_u0]
  rw [hM, hI, ← Complex.ofReal_sub, htn] at hb
  simp only [Complex.norm_real, Real.norm_eq_abs] at hb
  rw [abs_of_pos (n73d_t69_M_pos hε)] at hb
  linarith

end MockTheta.N73
