module

public import MockTheta.N73GLemma2
public import MockTheta.N67APsi
public import MockTheta.N67ABorel
public import MockTheta.N46G0
public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.WeightedPolyTail
import Mathlib.Tactic

/-!
# v15 Lemma 4′ (expansion in the window)

Notation of `MockTheta.N73GLemma2`: `x ∈ n73g_Sec ε` (the sector of v15 Theorem 2), `t = −2πix`,
`H(s) = n67_a_H x s = C₀·e^{ts²/2}·(1/Φ_b)(bs)/(2cosh πs)` (the `ψ₁*` integrand of v15 §2.1),
`w = i·t·s`, `h₀(s) = 2^{−1/2−is}/(2cosh πs)` (`n73g_h0`).

* `n73g_A`, `n73g_L k`: `A(w) = G(w) + w·ln 2` and `Li_{1−k}(−e^w)`, holomorphic on `|w| ≤ 3`;
  `A(0) = A′(0) = 0`;
* `n73g_Q N λ μ ∈ ℂ[s][t]`: the Taylor polynomial in `t` of the exponent
  `A(w)/t + t/6 + μt + λw − S(t, w)` (with `w = its`), weighted degree `≤ 2m`, no constant term;
  `n73g_T`: its exponential truncated at order `N`, `n73g_P N λ μ m = [tᵐ]n73g_T`;
* `n73g_lemma4`: **Lemma 4′**: for `|s| ≤ |t|^{−1/2}`,
  `e^{t/8 + μt}·H(s)·e^{λw} = h₀(s)·[Σ_{m≤N} tᵐP_m(s) + E]`, `|E| ≤ C|t|^{N+1}(1 + |s|)^{2N+2}`,
  `deg P_m ≤ 2m`, `P₀ = 1`; `λ = μ = 0` is `ψ₁*`, `λ = 1, μ = −½` is `ψ₀*`;
* `n73g_lemma4_whole`: Lemma 4′ together with the conclusion of v14 §2.6 (v15 Theorem 2,
  `N67.n67_a_thm2_whole`).
-/

@[expose] public section

open Complex Set Filter Topology Finset Metric

noncomputable section

namespace MockTheta.N73

open scoped Real Nat
open QSeries.Analytic MockTheta.V189 MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N49
  MockTheta.N62 MockTheta.N66 MockTheta.N67 MockTheta.N69

/-! ### The analytic inputs -/

/-- `A(w) = G(w) + w·ln 2`. -/
def n73g_A (w : ℂ) : ℂ := n73g_G w + (Real.log 2 : ℂ) * w

/-- `Li_{1−k}(−e^w)`. -/
def n73g_L (k : ℕ) (w : ℂ) : ℂ := n69_a_Li k (-cexp w)

lemma n73g_mem_Ud {w : ℂ} (hw : ‖w‖ < π) : -cexp w ∈ Uslit := by
  rw [mem_Ud]
  have hb : |w.im| < π := (abs_im_le_norm w).trans_lt hw
  by_cases hc : 0 < Real.cos w.im
  · left
    rw [neg_re, Complex.exp_re]
    nlinarith [Real.exp_pos w.re]
  · right
    rw [neg_im, Complex.exp_im, neg_ne_zero]
    refine mul_ne_zero (Real.exp_pos _).ne' ?_
    have hb0 : w.im ≠ 0 := fun h ↦ hc (by rw [h, Real.cos_zero]; norm_num)
    rcases lt_or_gt_of_ne hb0 with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi (x := -w.im) (by linarith)
        (by linarith [neg_abs_le w.im])
      rw [Real.sin_neg] at this; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi h (by linarith [le_abs_self w.im])).ne'

lemma n73g_three_lt_pi {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 3) : ‖w‖ < π := by
  rw [mem_closedBall_zero_iff] at hw; linarith [Real.pi_gt_three]

lemma n73g_A_diff : DifferentiableOn ℂ n73g_A (closedBall 0 3) := fun w hw ↦ by
  have hU := n73g_mem_Ud (n73g_three_lt_pi hw)
  have h1 : DifferentiableAt ℂ (fun w ↦ Li2c (-cexp w)) w :=
    (hasDerivAt_Li2c hU).differentiableAt.comp w (differentiableAt_exp.neg)
  have : DifferentiableAt ℂ n73g_A w := by
    unfold n73g_A n73g_G; fun_prop
  exact this.differentiableWithinAt

lemma n73g_L_diff (k : ℕ) : DifferentiableOn ℂ (n73g_L k) (closedBall 0 3) := fun w hw ↦ by
  have hU := n73g_mem_Ud (n73g_three_lt_pi hw)
  have h1 : DifferentiableAt ℂ (n69_a_Li k) (-cexp w) :=
    (n69_a_Li_diff k).differentiableAt (isOpen_Ud.mem_nhds hU)
  exact (h1.comp w differentiableAt_exp.neg).differentiableWithinAt

lemma n73g_A_zero : n73g_A 0 = 0 := by
  simp only [n73g_A, n73g_G, Complex.exp_zero, MockTheta.N46.n46_Li2c_neg_one]; push_cast; ring

lemma n73g_A_deriv_zero : deriv n73g_A 0 = 0 := by
  have hU : -cexp 0 ∈ Uslit := n73g_mem_Ud (by simp [Real.pi_pos])
  have h1 : HasDerivAt (fun w ↦ Li2c (-cexp w)) (fL (-cexp 0) * -cexp 0) 0 := by
    have := (hasDerivAt_Li2c hU).comp (0 : ℂ) ((Complex.hasDerivAt_exp 0).neg)
    exact this
  have h2 : HasDerivAt n73g_A
      (-(2 * (0 : ℂ)) / 2 + fL (-cexp 0) * -cexp 0 + (Real.log 2 : ℂ)) 0 := by
    have := ((((hasDerivAt_pow 2 (0 : ℂ)).neg.div_const 2).add h1).add_const
      ((π : ℂ) ^ 2 / 12)).add ((hasDerivAt_id (0 : ℂ)).const_mul (Real.log 2 : ℂ))
    convert this using 1
    · ext w; simp [n73g_A, n73g_G]
    · simp
  rw [h2.deriv, Complex.exp_zero, fL_eq (by norm_num)]
  rw [show (1 : ℂ) - -1 = ((2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log (by norm_num)]
  ring

/-- A Taylor bound on `|w| ≤ 3/2` for a function holomorphic on `|w| ≤ 3`. -/
lemma n73g_taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 3)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 3 / 2 →
      ‖f w - ∑ j ∈ range n, iteratedDeriv j f 0 / j ! * w ^ j‖ ≤ C * ‖w‖ ^ n := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 3).exists_bound_of_continuousOn
    (hf.continuousOn.mono sphere_subset_closedBall)
  refine ⟨2 * max B 0 / 3 ^ n, by positivity, fun w hw ↦ ?_⟩
  have := norm_sub_taylor_le_of_sphere (by norm_num) hf
    (fun z hz ↦ (hB z hz).trans (le_max_left B 0)) n (z := w) (by linarith)
  refine this.trans (le_of_eq ?_)
  rw [div_pow]; field_simp

/-! ### The polynomials -/

open Polynomial in
/-- Taylor coefficients `aⱼ = A⁽ʲ⁾(0)/j!`. -/
def n73g_a (j : ℕ) : ℂ := iteratedDeriv j n73g_A 0 / j !

/-- Taylor coefficients `l_{k,j}` of `Li_{1−k}(−e^w)` at `0`. -/
def n73g_l (k j : ℕ) : ℂ := iteratedDeriv j (n73g_L k) 0 / j !

/-- `B_{k+1}(½)/(k+1)!`. -/
def n73g_beta (k : ℕ) : ℂ := ((bernoulliFun (k + 1) (1 / 2) : ℝ) : ℂ) / ((k + 1) ! : ℂ)

open Polynomial in
/-- The exponent `A(w)/t + t/6 + μt + λw − S(t, w)`, `w = its`, expanded to order `N` in `t`, as
an element of `ℂ[s][t]`. -/
def n73g_Q (N : ℕ) (lam mu : ℂ) : Polynomial (Polynomial ℂ) :=
  (∑ j ∈ range N, C (C (n73g_a (j + 2)) * (C I * X) ^ (j + 2)) * X ^ (j + 1)) +
    C (C (1 / 6 + mu) + C (lam * I) * X) * X ^ 1 -
    ∑ k ∈ range N, ∑ j ∈ range (N - k),
      C (C (n73g_beta (k + 1) * (-1) ^ (k + 1) * n73g_l (k + 1) j) * (C I * X) ^ j) *
        X ^ (k + 1 + j)

open Polynomial in
/-- `exp` of `n73g_Q`, truncated: `Σ_{n≤N} Q^n/n!`. -/
def n73g_T (N : ℕ) (lam mu : ℂ) : Polynomial (Polynomial ℂ) :=
  ∑ n ∈ range (N + 1), C (C ((n ! : ℂ)⁻¹)) * n73g_Q N lam mu ^ n

/-- The polynomials `P_m(s) = [tᵐ]n73g_T`. -/
def n73g_P (N : ℕ) (lam mu : ℂ) (m : ℕ) : Polynomial ℂ := (n73g_T N lam mu).coeff m

open Polynomial in
lemma n73g_natDeg_mono (c : ℂ) (j : ℕ) : (C c * (C I * X : Polynomial ℂ) ^ j).natDegree ≤ j := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  have : (C I * X : Polynomial ℂ).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  nlinarith

open Polynomial in
lemma n73g_Q_wdeg (N : ℕ) (lam mu : ℂ) : WDeg2 (n73g_Q N lam mu) := by
  unfold n73g_Q
  refine wdeg2_sub (wdeg2_add (wdeg2_sum _ fun j _ ↦ wdeg2_C_mul_X_pow ?_)
    (wdeg2_C_mul_X_pow ?_)) (wdeg2_sum _ fun k _ ↦ wdeg2_sum _ fun j _ ↦ wdeg2_C_mul_X_pow ?_)
  · exact (n73g_natDeg_mono _ _).trans (by omega)
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by norm_num)
  · exact (n73g_natDeg_mono _ _).trans (by omega)

open Polynomial in
lemma n73g_Q_coeff_zero (N : ℕ) (lam mu : ℂ) : (n73g_Q N lam mu).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp [n73g_Q, eval_finsetSum]

open Polynomial in
lemma n73g_T_wdeg (N : ℕ) (lam mu : ℂ) : WDeg2 (n73g_T N lam mu) :=
  wdeg2_sum _ fun n _ ↦ wdeg2_mul (by
    simpa using wdeg2_C_mul_X_pow (c := C ((n ! : ℂ)⁻¹)) (n := 0) (by simp))
    (wdeg2_pow (n73g_Q_wdeg N lam mu) n)

lemma n73g_P_deg (N : ℕ) (lam mu : ℂ) (m : ℕ) : (n73g_P N lam mu m).natDegree ≤ 2 * m :=
  n73g_T_wdeg N lam mu m

open Polynomial in
lemma n73g_P_zero (N : ℕ) (lam mu : ℂ) : n73g_P N lam mu 0 = 1 := by
  unfold n73g_P n73g_T
  rw [finsetSum_coeff, sum_range_succ']
  have h0 : ∀ n : ℕ, (n73g_Q N lam mu ^ (n + 1)).coeff 0 = 0 := fun n ↦ by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, n73g_Q_coeff_zero,
      zero_pow (Nat.succ_ne_zero n)]
  simp [coeff_C_mul, h0]

open Polynomial in
lemma n73g_ev_Q (N : ℕ) (lam mu s t : ℂ) : ev2 s t (n73g_Q N lam mu) =
    (∑ j ∈ range N, n73g_a (j + 2) * (I * s) ^ (j + 2) * t ^ (j + 1)) +
      (1 / 6 + mu + lam * I * s) * t -
      ∑ k ∈ range N, ∑ j ∈ range (N - k),
        n73g_beta (k + 1) * (-1) ^ (k + 1) * n73g_l (k + 1) j * (I * s) ^ j * t ^ (k + 1 + j) := by
  have h1 : ev2 s t (C (C (1 / 6 + mu) + C (lam * I) * X) * X ^ 1) =
      (1 / 6 + mu + lam * I * s) * t := by
    rw [ev2_C_mul_X_pow]; simp
  rw [n73g_Q, map_sub, map_add, h1]
  simp only [map_sum, ev2_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X]

open Polynomial in
lemma n73g_ev_T (N : ℕ) (lam mu s t : ℂ) : ev2 s t (n73g_T N lam mu) =
    ∑ n ∈ range (N + 1), ev2 s t (n73g_Q N lam mu) ^ n / (n ! : ℂ) := by
  simp only [n73g_T, map_sum, map_mul, map_pow]
  refine sum_congr rfl fun n _ ↦ ?_
  have : ev2 s t (C (C ((n ! : ℂ)⁻¹))) = (n ! : ℂ)⁻¹ := by simp [ev2]
  rw [this, div_eq_inv_mul]

/-! ### Assembling the exponential -/

/-- `|e^{q+R}·D − Σ| ≤ K·uⁿ` from `|q| ≤ C_q u`, `|R| ≤ C_R uⁿ`, `|D − 1| ≤ C_D uⁿ` and
`|Σ_{k<n} q^k/k! − Σ| ≤ C_T uⁿ`, for `0 ≤ u ≤ 4`. -/
lemma n73g_assemble {Cq CR CD CT : ℝ} (hCq : 0 ≤ Cq) (hCR : 0 ≤ CR) (hCD : 0 ≤ CD)
    (hCT : 0 ≤ CT) (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 4) {q R D Sig : ℂ}
    (hq : ‖q‖ ≤ Cq * u) (hR : ‖R‖ ≤ CR * u ^ n) (hD : ‖D - 1‖ ≤ CD * u ^ n)
    (hT : ‖(∑ k ∈ range n, q ^ k / (k ! : ℂ)) - Sig‖ ≤ CT * u ^ n) :
    ‖cexp (q + R) * D - Sig‖ ≤
      (Real.exp (4 * Cq + CR * 4 ^ n) * CD + Real.exp (4 * Cq) * Real.exp (CR * 4 ^ n) * CR +
        Cq ^ n * Real.exp (4 * Cq) + CT) * u ^ n := by
  have hun : u ^ n ≤ 4 ^ n := pow_le_pow_left₀ hu0 hu n
  have hun0 : 0 ≤ u ^ n := pow_nonneg hu0 n
  have hq4 : ‖q‖ ≤ 4 * Cq := hq.trans (by nlinarith)
  have hR4 : ‖R‖ ≤ CR * 4 ^ n := hR.trans (mul_le_mul_of_nonneg_left hun hCR)
  have hnexp : ∀ z : ℂ, ‖cexp z‖ ≤ Real.exp ‖z‖ := fun z ↦ by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (re_le_norm z)
  have hL : ‖cexp (q + R)‖ ≤ Real.exp (4 * Cq + CR * 4 ^ n) :=
    (hnexp _).trans (Real.exp_le_exp.2 ((norm_add_le _ _).trans (add_le_add hq4 hR4)))
  have hEq : ‖cexp q‖ ≤ Real.exp (4 * Cq) := (hnexp _).trans (Real.exp_le_exp.2 hq4)
  have h1 : ‖cexp (q + R) * (D - 1)‖ ≤ Real.exp (4 * Cq + CR * 4 ^ n) * (CD * u ^ n) := by
    rw [norm_mul]; exact mul_le_mul hL hD (norm_nonneg _) (Real.exp_pos _).le
  have h2 : ‖cexp (q + R) - cexp q‖ ≤
      Real.exp (4 * Cq) * (CR * u ^ n * Real.exp (CR * 4 ^ n)) := by
    rw [Complex.exp_add, show cexp q * cexp R - cexp q = cexp q * (cexp R - 1) by ring, norm_mul]
    refine mul_le_mul hEq ?_ (norm_nonneg _) (Real.exp_pos _).le
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp R 1
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one] at this
    exact this.trans (mul_le_mul hR (Real.exp_le_exp.2 hR4) (Real.exp_pos _).le
      (mul_nonneg hCR hun0))
  have h3 : ‖cexp q - ∑ k ∈ range n, q ^ k / (k ! : ℂ)‖ ≤ (Cq * u) ^ n * Real.exp (4 * Cq) :=
    (Complex.norm_exp_sub_sum_le_norm_mul_exp q n).trans (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hq n) (Real.exp_le_exp.2 hq4) (Real.exp_pos _).le
      (by positivity))
  have e : cexp (q + R) * D - Sig = cexp (q + R) * (D - 1) + (cexp (q + R) - cexp q) +
      (cexp q - ∑ k ∈ range n, q ^ k / (k ! : ℂ)) + ((∑ k ∈ range n, q ^ k / (k ! : ℂ)) - Sig) := by
    ring
  rw [e]
  refine norm_add₄_le.trans ?_
  rw [mul_pow] at h3
  nlinarith

/-! ### The integrand in the window -/

/-- `h₀(s) = 2^{−1/2−is}/(2cosh πs)`. -/
def n73g_h0 (s : ℂ) : ℂ :=
  cexp (-((1 / 2 + I * s) * (Real.log 2 : ℂ))) / (2 * Complex.cosh (π * s))

/-- The exact form of `e^{t/8 + μt}·H(s)·e^{λw}` given the left form (2.1′) at `w = its`. -/
lemma n73g_H_form {x s : ℂ} (hx : x ≠ 0) (lam mu E D : ℂ) (K : ℕ)
    (h : n62_s_C0 x * cexp (-((I * n62_s_t x * s) ^ 2 / (2 * n62_s_t x))) *
        n34_e_iPhi x (I * n62_s_t x * s / (2 * π * z9_b x)) =
      cexp (n73g_G (I * n62_s_t x * s) / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) +
        n62_s_t x / 24 - n69_a_S K (n62_s_t x) (I * n62_s_t x * s) + E) * D) :
    cexp (n62_s_t x / 8 + mu * n62_s_t x) * n67_a_H x s * cexp (lam * (I * n62_s_t x * s)) =
      n73g_h0 s * (cexp (n73g_A (I * n62_s_t x * s) / n62_s_t x + n62_s_t x / 6 +
        mu * n62_s_t x + lam * (I * n62_s_t x * s) -
        n69_a_S K (n62_s_t x) (I * n62_s_t x * s) + E) * D) := by
  have ht := n62_s_t_ne hx
  have hb : z9_b x ≠ 0 := MockTheta.Z7.z7_sqrt_ne hx
  have hb2 : z9_b x ^ 2 = x := MockTheta.Z7.z7_sqrt_sq hx
  have hpi0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e1 : n62_s_t x * s ^ 2 / 2 = -((I * n62_s_t x * s) ^ 2 / (2 * n62_s_t x)) := by
    field_simp; linear_combination s ^ 2 * I_sq
  have e2 : z9_b x * s = I * n62_s_t x * s / (2 * π * z9_b x) := by
    rw [eq_div_iff (by simp [hb, hpi0]), n62_s_t]
    linear_combination (2 * π * x * s) * I_sq + (2 * π * s) * hb2
  have hexp : cexp (n62_s_t x / 8 + mu * n62_s_t x) *
      cexp (n73g_G (I * n62_s_t x * s) / n62_s_t x - ((Real.log 2 / 2 : ℝ) : ℂ) +
        n62_s_t x / 24 - n69_a_S K (n62_s_t x) (I * n62_s_t x * s) + E) *
      cexp (lam * (I * n62_s_t x * s)) =
      cexp (-((1 / 2 + I * s) * (Real.log 2 : ℂ))) *
      cexp (n73g_A (I * n62_s_t x * s) / n62_s_t x + n62_s_t x / 6 +
        mu * n62_s_t x + lam * (I * n62_s_t x * s) -
        n69_a_S K (n62_s_t x) (I * n62_s_t x * s) + E) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [n73g_A]; push_cast; field_simp; ring
  unfold n67_a_H n73g_h0
  rw [e1, e2, h]
  linear_combination (D * (2 * Complex.cosh (π * s))⁻¹) * hexp

/-! ### Lemma 4′ -/

/-- `e^{−c/|x|} ≤ n!·|t|ⁿ/(2πc)ⁿ`, `|t| = 2π|x|`. -/
lemma n73g_exp_neg_le {x : ℂ} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Real.exp (-(c / ‖x‖)) ≤ n ! / (2 * π * c) ^ n * ‖n62_s_t x‖ ^ n := by
  have hn := norm_pos_iff.2 hx
  have hpi := Real.pi_pos
  have h := Real.pow_div_factorial_le_exp (x := c / ‖x‖) (by positivity) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, n62_s_norm_t]
  rw [div_le_iff₀ hf] at h
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : n ! / (2 * π * c) ^ n * (2 * π * ‖x‖) ^ n * (c / ‖x‖) ^ n = n ! := by
    rw [mul_assoc, ← mul_pow, show 2 * π * ‖x‖ * (c / ‖x‖) = 2 * π * c by field_simp]
    field_simp
  have hp : 0 ≤ n ! / (2 * π * c) ^ n * (2 * π * ‖x‖) ^ n := by positivity
  calc (1 : ℝ) = n ! / (2 * π * c) ^ n * (2 * π * ‖x‖) ^ n * (c / ‖x‖) ^ n / n ! := by
        rw [e, div_self hf.ne']
    _ ≤ n ! / (2 * π * c) ^ n * (2 * π * ‖x‖) ^ n * (Real.exp (c / ‖x‖) * n !) / n ! := by
        gcongr
    _ = _ := by field_simp

/-- **v15 Lemma 4′ (expansion in the window).** For `N ≥ 0`, `λ, μ ∈ ℂ` and `ε > 0` there are
`C` and `t₀ > 0` such that for all `x` in the sector of Theorem 2 with `|t| ≤ t₀` and all `s`
with `|s| ≤ |t|^{−1/2}`:
`e^{t/8 + μt}·H(s)·e^{λw} = h₀(s)·[Σ_{m≤N} tᵐ·P_m(s) + E]`, `|E| ≤ C·|t|^{N+1}(1 + |s|)^{2N+2}`,
`w = its`, with the polynomials `P_m = n73g_P N λ μ m` of degree `≤ 2m`, `P₀ = 1`, which do not
depend on `t`, `x`, `ε`. (`λ = μ = 0`: `ψ₁*`; `λ = 1`, `μ = −½`: `ψ₀*`.)

Scope: the order is `M = N + 1`; `|s| ≤ |t|^{−1/2}` is written `|t|·|s|² ≤ 1`, and `s` is any
complex number there (not only on the contour ray); `H = n67_a_H` (product formulas for `1/Φ_b`
on both sides of the real axis); the sector is `n73g_Sec ε` and `t₀` depends on `ε`.
[formalises: v15 Lemma 4′ (the expansion)] -/
theorem n73g_lemma4 (N : ℕ) (lam mu : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C t₀ : ℝ, 0 ≤ C ∧ 0 < t₀ ∧ ∀ x ∈ n73g_Sec ε, ‖n62_s_t x‖ ≤ t₀ → ∀ s : ℂ,
      ‖n62_s_t x‖ * ‖s‖ ^ 2 ≤ 1 → ∃ E : ℂ,
        ‖E‖ ≤ C * ‖n62_s_t x‖ ^ (N + 1) * (1 + ‖s‖) ^ (2 * (N + 1)) ∧
        cexp (n62_s_t x / 8 + mu * n62_s_t x) * n67_a_H x s * cexp (lam * (I * n62_s_t x * s)) =
          n73g_h0 s * (∑ m ∈ range (N + 1), (n73g_P N lam mu m).eval s * n62_s_t x ^ m + E) := by
  have hpi := Real.pi_pos
  have hη := n73g_eta_pos hε
  have hσ := n73g_sin_pos hε
  set σ := Real.sin (n73g_e1 ε)
  set η := n73g_eta ε
  have hησ : η ≤ π * σ := mul_le_mul_of_nonneg_left (min_le_right _ _) hpi.le
  have hη3 : η ≤ π * (3 / 10) := mul_le_mul_of_nonneg_left (min_le_left _ _) hpi.le
  -- constants
  obtain ⟨C₂, hC₂, hL2⟩ := n73g_lemma2_disc hε (K := N + 1) (by omega)
  obtain ⟨CA, hCA, hA⟩ := n73g_taylor n73g_A_diff (N + 2)
  have hLt := fun k : ℕ ↦ n73g_taylor (n73g_L_diff (k + 1)) (N - k)
  choose CL hCL0 hCL using hLt
  obtain ⟨Cq, hCq, hQt⟩ := wdeg2_tail_le (n73g_Q_wdeg N lam mu) 1
  obtain ⟨CT, hCT, hTt⟩ := wdeg2_tail_le (n73g_T_wdeg N lam mu) (N + 1)
  set c := π * σ / 2
  have hc : 0 < c := by positivity
  set CR := CA + ∑ k ∈ range N, ‖n73g_beta (k + 1)‖ * CL k + C₂
  have hCR : 0 ≤ CR := by
    have : 0 ≤ ∑ k ∈ range N, ‖n73g_beta (k + 1)‖ * CL k :=
      sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hCL0 k)
    positivity
  set CD := 4 * Real.exp 2 * ((N + 1) ! / (2 * π * c) ^ (N + 1))
  have hCD : 0 ≤ CD := by positivity
  refine ⟨Real.exp (4 * Cq + CR * 4 ^ (N + 1)) * CD +
      Real.exp (4 * Cq) * Real.exp (CR * 4 ^ (N + 1)) * CR + Cq ^ (N + 1) * Real.exp (4 * Cq) + CT,
    min (min ((η / 4) ^ 2) (π ^ 2 * σ / 4)) 1, by positivity, by positivity, ?_⟩
  intro x hx htle s hts
  set t := n62_s_t x with htdef
  set u := ‖t‖ * (1 + ‖s‖) ^ 2 with hudef
  set w := I * t * s with hwdef
  have hx0 := hx.1
  have hxn := norm_pos_iff.2 hx0
  have ht0 := n62_s_t_ne hx0
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have ht1 : ‖t‖ ≤ 1 := htle.trans (min_le_right _ _)
  have htη : ‖t‖ ≤ (η / 4) ^ 2 := htle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htσ : ‖t‖ ≤ π ^ 2 * σ / 4 := htle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu0 : 0 ≤ u := by positivity
  have hu4 : u ≤ 4 := by
    have : (1 + ‖s‖) ^ 2 ≤ 2 * (1 + ‖s‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖s‖)]
    calc u ≤ ‖t‖ * (2 * (1 + ‖s‖ ^ 2)) := mul_le_mul_of_nonneg_left this htn.le
      _ = 2 * ‖t‖ + 2 * (‖t‖ * ‖s‖ ^ 2) := by ring
      _ ≤ 4 := by linarith
  have hwn : ‖w‖ = ‖t‖ * ‖s‖ := by simp [w, norm_mul]
  have hw : ‖w‖ ≤ η / 4 := by
    have h2 : ‖w‖ ^ 2 ≤ (η / 4) ^ 2 := by
      rw [hwn, mul_pow]
      calc ‖t‖ ^ 2 * ‖s‖ ^ 2 = ‖t‖ * (‖t‖ * ‖s‖ ^ 2) := by ring
        _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hts htn.le
        _ ≤ _ := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hw32 : ‖w‖ ≤ 3 / 2 := hw.trans (by nlinarith [Real.pi_lt_d2])
  have hwσ : ‖w‖ ≤ π * σ / 4 := hw.trans (by linarith)
  -- `|t|^{N+1}·|s|^a ≤ u^{N+1}` for `a ≤ 2(N + 1)`
  have hpow : ∀ a : ℕ, a ≤ 2 * (N + 1) → ‖t‖ ^ (N + 1) * ‖s‖ ^ a ≤ u ^ (N + 1) := by
    intro a ha
    rw [hudef, mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖s‖ ^ a ≤ (1 + ‖s‖) ^ a := pow_le_pow_left₀ (norm_nonneg _) (by linarith) a
      _ ≤ (1 + ‖s‖) ^ (2 * (N + 1)) := pow_le_pow_right₀ (by linarith [norm_nonneg s]) ha
  -- the dual factor
  have him := n73g_Sec_im hε hx
  have hsm : Real.exp (-(π * σ / (2 * ‖x‖))) ≤ 1 / 32 := by
    have hx8 : ‖x‖ ≤ π * σ / 8 := by
      have := n62_s_norm_t x; rw [← htdef] at this
      have : 2 * π * ‖x‖ ≤ π ^ 2 * σ / 4 := by linarith
      nlinarith
    have h4 : 4 ≤ π * σ / (2 * ‖x‖) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc Real.exp (-(π * σ / (2 * ‖x‖))) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 32 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h1 := Real.exp_one_gt_d9
        rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add, Real.exp_add]
        have h2 : 7.29 < Real.exp 1 * Real.exp 1 := by nlinarith
        have h3 : 32 < Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by nlinarith
        nlinarith
  obtain ⟨hD, hNd⟩ := n73g_dual_small hx0 hσ him hwσ hsm
  have hDb : ‖n73g_D x w - 1‖ ≤ CD * u ^ (N + 1) := by
    refine hD.trans ?_
    have h1 := n73g_exp_neg_le hx0 hc (N + 1)
    have e : π * σ / (2 * ‖x‖) = c / ‖x‖ := by simp only [c]; field_simp
    rw [e]
    have h2 := hpow 0 (by omega)
    rw [pow_zero, mul_one] at h2
    calc 4 * Real.exp 2 * Real.exp (-(c / ‖x‖))
        ≤ 4 * Real.exp 2 * ((N + 1) ! / (2 * π * c) ^ (N + 1) * ‖t‖ ^ (N + 1)) := by gcongr
      _ ≤ 4 * Real.exp 2 * ((N + 1) ! / (2 * π * c) ^ (N + 1) * u ^ (N + 1)) := by gcongr
      _ = CD * u ^ (N + 1) := by simp only [CD]; ring
  -- the left form at `w`
  obtain ⟨E₂, hE₂, hform⟩ := hL2 x hx w hw hNd
  have hH := n73g_H_form hx0 lam mu E₂ (n73g_D x w) (N + 1) hform
  -- the exponent `Λ = q + R`
  set q := ev2 s t (n73g_Q N lam mu)
  set RA := n73g_A w - ∑ j ∈ range (N + 2), iteratedDeriv j n73g_A 0 / j ! * w ^ j
  set RL := fun k : ℕ ↦ n73g_L (k + 1) w - ∑ j ∈ range (N - k),
    iteratedDeriv j (n73g_L (k + 1)) 0 / j ! * w ^ j
  set R := RA / t - ∑ k ∈ range N, n73g_beta (k + 1) * (-t) ^ (k + 1) * RL k + E₂
  have hsumA : ∑ j ∈ range (N + 2), iteratedDeriv j n73g_A 0 / j ! * w ^ j =
      ∑ j ∈ range N, n73g_a (j + 2) * w ^ (j + 2) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [iteratedDeriv_zero, n73g_A_zero, zero_div, zero_mul, add_zero, n73g_a,
      zero_add, iteratedDeriv_one, n73g_A_deriv_zero]
  have hS : n69_a_S (N + 1) t w = ∑ k ∈ range N, n73g_beta (k + 1) * (-t) ^ (k + 1) *
      ((∑ j ∈ range (N - k), n73g_l (k + 1) j * w ^ j) + RL k) := by
    unfold n69_a_S
    rw [sum_range_succ']
    have hB : bernoulliFun (0 + 1) (1 / 2) = 0 := by
      have := bernoulliFun_eval_half_eq_zero 0; simpa using this
    rw [hB]
    simp only [ofReal_zero, zero_mul, zero_div, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [RL, n73g_l, n73g_beta, n73g_L, add_sub_cancel]
    ring
  have hLam : n73g_A w / t + t / 6 + mu * t + lam * w - n69_a_S (N + 1) t w + E₂ = q + R := by
    have h1 : (∑ j ∈ range N, n73g_a (j + 2) * w ^ (j + 2)) / t =
        ∑ j ∈ range N, n73g_a (j + 2) * (I * s) ^ (j + 2) * t ^ (j + 1) := by
      rw [sum_div]; refine sum_congr rfl fun j _ ↦ ?_
      simp only [w]; rw [div_eq_iff ht0]; ring
    have h2 : ∑ k ∈ range N, n73g_beta (k + 1) * (-t) ^ (k + 1) *
        ((∑ j ∈ range (N - k), n73g_l (k + 1) j * w ^ j) + RL k) =
        (∑ k ∈ range N, ∑ j ∈ range (N - k), n73g_beta (k + 1) * (-1) ^ (k + 1) *
          n73g_l (k + 1) j * (I * s) ^ j * t ^ (k + 1 + j)) +
        ∑ k ∈ range N, n73g_beta (k + 1) * (-t) ^ (k + 1) * RL k := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_add, mul_sum]; congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [w]; rw [neg_pow]; ring
    have hAw : n73g_A w = (∑ j ∈ range N, n73g_a (j + 2) * w ^ (j + 2)) + RA := by
      rw [← hsumA]; simp only [RA]; ring
    simp only [q, R]
    rw [n73g_ev_Q, hS, h2, hAw, add_div, h1]
    simp only [w]; ring
  have hR : ‖R‖ ≤ CR * u ^ (N + 1) := by
    have hRA : ‖RA / t‖ ≤ CA * u ^ (N + 1) := by
      rw [norm_div]
      have := hA w hw32
      rw [div_le_iff₀ htn]
      calc ‖RA‖ ≤ CA * ‖w‖ ^ (N + 2) := this
        _ = CA * (‖t‖ ^ (N + 1) * ‖s‖ ^ (N + 2)) * ‖t‖ := by rw [hwn]; ring
        _ ≤ CA * u ^ (N + 1) * ‖t‖ := by
            gcongr; exact hpow _ (by omega)
    have hRL : ∀ k ∈ range N, ‖n73g_beta (k + 1) * (-t) ^ (k + 1) * RL k‖ ≤
        ‖n73g_beta (k + 1)‖ * CL k * u ^ (N + 1) := by
      intro k hk
      have hk' := mem_range.1 hk
      rw [norm_mul, norm_mul, norm_pow, norm_neg]
      have := hCL k w hw32
      calc ‖n73g_beta (k + 1)‖ * ‖t‖ ^ (k + 1) * ‖RL k‖
          ≤ ‖n73g_beta (k + 1)‖ * ‖t‖ ^ (k + 1) * (CL k * ‖w‖ ^ (N - k)) := by gcongr
        _ = ‖n73g_beta (k + 1)‖ * CL k * (‖t‖ ^ (N + 1) * ‖s‖ ^ (N - k)) := by
            rw [hwn, mul_pow]
            have : ‖t‖ ^ (N + 1) = ‖t‖ ^ (k + 1) * ‖t‖ ^ (N - k) := by
              rw [← pow_add]; congr 1; omega
            rw [this]; ring
        _ ≤ _ := by
            gcongr
            · exact mul_nonneg (norm_nonneg _) (hCL0 k)
            · exact hpow _ (by omega)
    have hE : ‖E₂‖ ≤ C₂ * u ^ (N + 1) := by
      refine hE₂.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
      have := hpow 0 (by omega); rwa [pow_zero, mul_one] at this
    calc ‖R‖ ≤ ‖RA / t‖ + ‖∑ k ∈ range N, n73g_beta (k + 1) * (-t) ^ (k + 1) * RL k‖ + ‖E₂‖ :=
          norm_add_le_of_le (norm_sub_le _ _) le_rfl
      _ ≤ CA * u ^ (N + 1) + (∑ k ∈ range N, ‖n73g_beta (k + 1)‖ * CL k) * u ^ (N + 1) +
          C₂ * u ^ (N + 1) := by
          gcongr
          rw [sum_mul]
          exact (norm_sum_le _ _).trans (sum_le_sum hRL)
      _ = CR * u ^ (N + 1) := by simp only [CR]; ring
  have hq : ‖q‖ ≤ Cq * u := by
    have := hQt s t hu4
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, n73g_Q_coeff_zero,
      Polynomial.eval_zero, sub_zero, pow_one] at this
    exact this
  have hT : ‖(∑ k ∈ range (N + 1), q ^ k / (k ! : ℂ)) -
      ∑ m ∈ range (N + 1), (n73g_P N lam mu m).eval s * t ^ m‖ ≤ CT * u ^ (N + 1) := by
    have := hTt s t hu4
    rw [n73g_ev_T] at this
    exact this
  refine ⟨cexp (q + R) * n73g_D x w -
    ∑ m ∈ range (N + 1), (n73g_P N lam mu m).eval s * t ^ m, ?_, ?_⟩
  · have := n73g_assemble hCq hCR hCD hCT (N + 1) hu0 hu4 hq hR hDb hT
    refine this.trans (le_of_eq ?_)
    rw [hudef, mul_pow, ← pow_mul]; ring
  · rw [hH, hLam]; ring

end MockTheta.N73
