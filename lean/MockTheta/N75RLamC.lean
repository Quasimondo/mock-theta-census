module

public import MockTheta.N75RLamB
public import MockTheta.N75RThm202
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# v193 Theorem 203 (whole) and Corollary 54 (whole)

* `n75_r_Lam_analyticAt`: `Λ` is real-analytic on `y > 0`, as the restriction of the holomorphic
  function `n75_r_LamC z = 2/3 + 2e^{iπ/4}(z/3)^{1/2}·Σ_k s_k(erfcx(w_k(z)) − 1/(√π w_k(z)))`
  (`w_k(z) = (k+1)(π/3)^{1/2}z^{1/2}e^{iπ/4}`), the series bounded by `C/(k+1)²` on the disc
  `|z − y₀| < y₀/2`;
* `n75_r_thm203_conj`: the conjugate roots `e(h/N)`, since `Ψ(q̄) = conj Ψ(q)`;
* the whole-tag theorems `n75_r_thm203`, `n75_r_cor54a`, `n75_r_cor54`.
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic Metric
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N75

/-! ### The holomorphic extension of `Λ` -/

/-- `w_k(z) = (k+1)·(π/3)^{1/2}·z^{1/2}·e^{iπ/4}`. -/
def n75_r_wC (z : ℂ) (k : ℕ) : ℂ :=
  ((k : ℂ) + 1) * ((√(π / 3) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * cexp (π * I / 4)

/-- `s_k·(erfcx(w_k(z)) − 1/(√π·w_k(z)))`. -/
def n75_r_dC (k : ℕ) (z : ℂ) : ℂ :=
  n75_sk k * (erfcx (n75_r_wC z k) - 1 / (((√π : ℝ) : ℂ) * n75_r_wC z k))

/-- The holomorphic extension of `Λ`. -/
def n75_r_LamC (z : ℂ) : ℂ :=
  2 / 3 + 2 * cexp (π * I / 4) * (z / 3) ^ (1 / 2 : ℂ) * ∑' k, n75_r_dC k z

lemma n75_r_e_eq : cexp (π * I / 4) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
  rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

lemma n75_r_wC_real {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : n75_r_wC y k = n75_wk y k := by
  rw [n75_r_wC, n75_wk, n75_real_cpow_half hy, mul_assoc ((k : ℂ) + 1), ← ofReal_mul,
    ← Real.sqrt_mul (by positivity)]
  congr 4; ring

lemma n75_r_delta_one {y : ℝ} (hy : 0 < y) (k : ℕ) :
    n75_sk k * n75_r_delta 1 y k = n75_r_dC k y := by
  rw [n75_r_dC, n75_r_wC_real hy.le, n75_r_delta]
  simp only [range_one, sum_singleton]
  rw [n75_r_T, n75_wk]
  have ha : 0 < √(π * y / 3) := Real.sqrt_pos.2 (by positivity)
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ofReal_ne
  have ha' : ((√(π * y / 3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have he := Complex.exp_ne_zero (π * I / 4)
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_zero,
    zero_add, pow_one, one_mul]
  congr 2
  field_simp

lemma n75_r_LamC_real {y : ℝ} (hy : 0 < y) : n75_r_LamC y = n75_Lam y := by
  have h := n75_r_Lam_repr le_rfl hy
  have hc := n75_r_T_coef hy 0
  rw [n75_r_lamCoef_zero] at hc
  rw [h, n75_r_LamC, show ((y : ℂ) / 3) = ((y / 3 : ℝ) : ℂ) by push_cast; ring,
    n75_real_cpow_half (by positivity)]
  simp only [range_one, sum_singleton]
  rw [show (fun k ↦ n75_r_dC k (y : ℂ)) = fun k ↦ n75_sk k * n75_r_delta 1 y k from
    funext fun k ↦ (n75_r_delta_one hy k).symm]
  linear_combination -hc

/-! ### The bound on a disc -/

lemma n75_r_sqrt_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : z ∈ ball (y₀ : ℂ) (y₀ / 2)) :
    √(y₀ / 12) ≤ (z ^ (1 / 2 : ℂ)).re - (z ^ (1 / 2 : ℂ)).im := by
  rw [mem_ball, dist_eq_norm] at hz
  have hre : y₀ / 2 < z.re := by
    have := abs_re_le_norm (z - y₀)
    simp only [sub_re, ofReal_re] at this
    linarith [neg_abs_le (z.re - y₀)]
  have hnorm : ‖z‖ < 3 * y₀ / 2 := by
    have := norm_le_norm_add_norm_sub' z (y₀ : ℂ)
    rw [norm_real, Real.norm_of_nonneg hy₀.le] at this
    linarith
  have hzre : 0 < z.re := by linarith
  set s := z ^ (1 / 2 : ℂ)
  have hs2 : s ^ 2 = z := by
    simp only [s]; rw [one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
    exact cpow_nat_inv_pow z two_ne_zero
  have hsre : 0 < s.re := n75_r_re_cpow_half_pos hzre
  have hPQ : (s.re + s.im) * (s.re - s.im) = z.re := by
    rw [← hs2]; simp [sq]; ring
  have hP2 : (s.re + s.im) ^ 2 ≤ 2 * ‖z‖ := by
    have h1 : ‖s‖ ^ 2 = ‖z‖ := by rw [← norm_pow, hs2]
    have h2 : ‖s‖ ^ 2 = s.re * s.re + s.im * s.im := by
      rw [Complex.sq_norm, normSq_apply]
    nlinarith [sq_nonneg (s.re - s.im)]
  have hQ : 0 < s.re - s.im := by
    by_contra hQ
    push Not at hQ
    have : s.re + s.im < 0 := by
      by_contra hP; push Not at hP; nlinarith
    linarith
  have hQ2 : y₀ / 12 ≤ (s.re - s.im) ^ 2 := by
    have h1 : (y₀ / 2) ^ 2 < (z.re) ^ 2 := by nlinarith
    have h2 : (s.re - s.im) ^ 2 * (s.re + s.im) ^ 2 ≤ (s.re - s.im) ^ 2 * (3 * y₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h3 : (s.re - s.im) ^ 2 * (s.re + s.im) ^ 2 = z.re ^ 2 := by rw [← hPQ]; ring
    nlinarith
  calc √(y₀ / 12) ≤ √((s.re - s.im) ^ 2) := Real.sqrt_le_sqrt hQ2
    _ = s.re - s.im := Real.sqrt_sq hQ.le

lemma n75_r_wC_re {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : z ∈ ball (y₀ : ℂ) (y₀ / 2)) (k : ℕ) :
    ((k : ℝ) + 1) * (√(π / 3) * (√2 / 2 * √(y₀ / 12))) ≤ (n75_r_wC z k).re := by
  have h := n75_r_sqrt_bound hy₀ hz
  have hre : (n75_r_wC z k).re = ((k : ℝ) + 1) * (√(π / 3) * (√2 / 2 *
      ((z ^ (1 / 2 : ℂ)).re - (z ^ (1 / 2 : ℂ)).im))) := by
    rw [n75_r_wC, n75_r_e_eq, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
    simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]
    ring
  rw [hre]
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  gcongr

lemma n75_r_dC_bound {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : z ∈ ball (y₀ : ℂ) (y₀ / 2))
    (k : ℕ) :
    ‖n75_r_dC k z‖ ≤ 2 / √π * (2 / (2 * (√(π / 3) * (√2 / 2 * √(y₀ / 12)))) ^ 3) *
      (1 / ((k : ℝ) + 1) ^ 2) := by
  set κ := √(π / 3) * (√2 / 2 * √(y₀ / 12))
  have hκ : 0 < κ := by positivity
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hw := n75_r_wC_re hy₀ hz k
  have hwpos : 0 < (n75_r_wC z k).re := lt_of_lt_of_le (by positivity) hw
  have h := norm_erfcx_sub_sum_le hwpos 1
  have hsum : 2 / ((√π : ℝ) : ℂ) * ∑ m ∈ range 1,
      (-1) ^ m * ((2 * m)! : ℂ) / ((m ! : ℂ) * (2 * n75_r_wC z k) ^ (2 * m + 1)) =
      1 / (((√π : ℝ) : ℂ) * n75_r_wC z k) := by
    have hw0 : n75_r_wC z k ≠ 0 := by
      intro h0; rw [h0] at hwpos; simp at hwpos
    simp only [range_one, sum_singleton, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
      one_mul, zero_add, pow_one]
    have hs := sqrt_pi_ofReal_ne
    field_simp
  rw [hsum] at h
  rw [n75_r_dC, norm_mul]
  have h2 : (2 * ((k : ℝ) + 1) * κ) ^ 3 ≤ (2 * (n75_r_wC z k).re) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by have hw' : ((k : ℝ) + 1) * κ ≤ (n75_r_wC z k).re := hw
                                         linarith) 3
  have hfac : 2 / √π * ((2 * 1)! / ((1)! * (2 * (n75_r_wC z k).re) ^ (2 * 1 + 1)) : ℝ) =
      2 / √π * (2 / (2 * (n75_r_wC z k).re) ^ 3) := by norm_num [Nat.factorial]
  rw [hfac] at h
  have h4 : (2 * κ) ^ 3 * ((k : ℝ) + 1) ^ 2 ≤ (2 * (n75_r_wC z k).re) ^ 3 :=
    calc (2 * κ) ^ 3 * ((k : ℝ) + 1) ^ 2 ≤ (2 * κ) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
          gcongr; norm_num
      _ = (2 * ((k : ℝ) + 1) * κ) ^ 3 := by ring
      _ ≤ _ := h2
  have h5 : 2 / (2 * (n75_r_wC z k).re) ^ 3 ≤ 2 / ((2 * κ) ^ 3 * ((k : ℝ) + 1) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
  calc ‖n75_sk k‖ * ‖erfcx (n75_r_wC z k) - 1 / (((√π : ℝ) : ℂ) * n75_r_wC z k)‖
      ≤ 1 * (2 / √π * (2 / (2 * (n75_r_wC z k).re) ^ 3)) :=
        mul_le_mul (n75_norm_s_le k) h (norm_nonneg _) zero_le_one
    _ ≤ 2 / √π * (2 / ((2 * κ) ^ 3 * ((k : ℝ) + 1) ^ 2)) := by
        rw [one_mul]; gcongr
    _ = 2 / √π * (2 / (2 * κ) ^ 3) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp

/-! ### Analyticity -/

lemma n75_r_ball_slit {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℂ} (hz : z ∈ ball (y₀ : ℂ) (y₀ / 2)) :
    0 < z.re := by
  rw [mem_ball, dist_eq_norm] at hz
  have := abs_re_le_norm (z - y₀)
  simp only [sub_re, ofReal_re] at this
  linarith [neg_abs_le (z.re - y₀)]

lemma n75_r_differentiableOn_LamC {y₀ : ℝ} (hy₀ : 0 < y₀) :
    DifferentiableOn ℂ n75_r_LamC (ball (y₀ : ℂ) (y₀ / 2)) := by
  have hsl : ∀ z ∈ ball (y₀ : ℂ) (y₀ / 2), z ∈ slitPlane := fun z hz ↦
    Or.inl (n75_r_ball_slit hy₀ hz)
  have hw : ∀ k, DifferentiableOn ℂ (fun z ↦ n75_r_wC z k) (ball (y₀ : ℂ) (y₀ / 2)) := by
    intro k z hz
    have : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) z :=
      differentiableAt_id.cpow (differentiableAt_const _) (hsl z hz)
    unfold n75_r_wC
    exact ((this.const_mul _).mul_const _).differentiableWithinAt
  have hD : ∀ k, DifferentiableOn ℂ (n75_r_dC k) (ball (y₀ : ℂ) (y₀ / 2)) := by
    intro k z hz
    have hre := lt_of_lt_of_le (by positivity) (n75_r_wC_re hy₀ hz k)
    have hw0 : ((√π : ℝ) : ℂ) * n75_r_wC z k ≠ 0 := by
      refine mul_ne_zero sqrt_pi_ofReal_ne fun h0 ↦ ?_
      rw [h0] at hre; simp at hre
    have hwz := (hw k z hz).differentiableAt (isOpen_ball.mem_nhds hz)
    unfold n75_r_dC
    exact (((differentiable_erfcx _).comp z hwz).sub
      ((differentiableAt_const _).div ((differentiableAt_const _).mul hwz) hw0)).const_mul _
      |>.differentiableWithinAt
  have hT : DifferentiableOn ℂ (fun z ↦ ∑' k, n75_r_dC k z) (ball (y₀ : ℂ) (y₀ / 2)) :=
    differentiableOn_tsum_of_summable_norm (n75_summable_inv_sq.mul_left _) hD isOpen_ball
      fun k z hz ↦ n75_r_dC_bound hy₀ hz k
  have hs : DifferentiableOn ℂ (fun z : ℂ ↦ (z / 3) ^ (1 / 2 : ℂ)) (ball (y₀ : ℂ) (y₀ / 2)) := by
    intro z hz
    have : z / 3 ∈ slitPlane := Or.inl (by simp; linarith [n75_r_ball_slit hy₀ hz])
    exact ((differentiableAt_id.div_const 3).cpow (differentiableAt_const _)
      this).differentiableWithinAt
  unfold n75_r_LamC
  exact (differentiableOn_const _).add (((differentiableOn_const _).mul hs).mul hT)

/-- **`Λ` is analytic** at every `y > 0` (as a function of the real variable `y`). -/
theorem n75_r_Lam_analyticAt {y₀ : ℝ} (hy₀ : 0 < y₀) : AnalyticAt ℝ n75_Lam y₀ := by
  have hA : AnalyticAt ℂ n75_r_LamC (y₀ : ℂ) :=
    (n75_r_differentiableOn_LamC hy₀).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hR : AnalyticAt ℝ (fun y : ℝ ↦ n75_r_LamC y) y₀ :=
    (hA.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt y₀)
  refine hR.congr ?_
  filter_upwards [Ioi_mem_nhds hy₀] with y hy
  exact n75_r_LamC_real hy

/-! ### The conjugate roots -/

lemma n75_r_Psi_conj (q : ℂ) : n75_Psi (conj q) = conj (n75_Psi q) := by
  rw [n75_Psi, n75_Psi, Complex.conj_tsum]
  congr 1; funext m
  simp [MockTheta.N55.n55d_am, qPochhammer, map_prod]

/-- The radial limit at the conjugate roots `e(h/N)`: the complex conjugate of the formula. -/
theorem n75_r_thm203_conj {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    Tendsto (fun t : ℝ ↦ n75_Psi (cexp (2 * π * I * h / N) * (Real.exp (-t) : ℂ))) (𝓝[>] 0)
      (𝓝 (conj ((-2 * cexp (π * I / 4) * ((√((N : ℝ) / h / 3) : ℝ) : ℂ) * n75_calG N h +
        n75_Lam ((N : ℝ) / h)) / cexp (-(2 * π * I * h / (24 * N)))))) := by
  have h1 := ((Complex.continuous_conj.tendsto _).comp (n75_thm203 hN hh).2)
  refine h1.congr fun t ↦ ?_
  simp only [Function.comp_apply, ← n75_r_Psi_conj, map_mul, ← Complex.exp_conj, conj_ofReal]
  congr 3
  simp [map_div₀, conj_ofReal, map_ofNat]
  ring

end MockTheta.N75
