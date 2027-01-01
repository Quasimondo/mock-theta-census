module

public import MockTheta.N55CP42
public import QSeries.Analytic.EulerMaclaurinL1
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# v130 Lemma P106: `log(−Pe^u; P²)∞` by Euler–Maclaurin with offset `½`, uniformly in `u`

`f(v) = log(1 + e^v)`, `σ(v) = e^v/(1 + e^v)`, `P = e^{−ε}`. For `n ≥ 1` the derivative
`f^{(n)}` is `P_{n−1}(σ)` with `P₀ = X`, `P_{k+1} = P_k′·X(1 − X)` (`n74_c_iter`), so for `n ≥ 2`
it is `σ(1 − σ)` times a polynomial in `σ` and is bounded by `C·min(e^v, e^{−v})`; hence
`M_N = ∫_ℝ |f^{(N)}| < ∞`. The proof is that of v130: Euler–Maclaurin with offset `½` on
`[0, ∞)` (`QSeries.Analytic.tendsto_eulerMaclaurin_sum_L1`) for `y ↦ f(u − 2εy)`, the primitive
`Re Li₂(−e^{u−t})` of Lemma P42 of v74 (`MockTheta.N55`), `B_n(½) = 0` for odd `n`, and
`|B_N(x)| ≤ |B_N|` on `[0, 1]` for even `N` (`QSeries.Analytic.abs_bernoulliFun_two_mul_le`).
-/

@[expose] public section

open Real Filter Topology Set Finset MeasureTheory
open MockTheta.V189 MockTheta.N55 QSeries.Analytic

noncomputable section

namespace MockTheta.N74

/-- `f(v) = log(1 + e^v)`. -/
def n74_c_f (v : ℝ) : ℝ := Real.log (1 + rexp v)

/-- `σ(v) = e^v/(1 + e^v)`. -/
def n74_c_sig (v : ℝ) : ℝ := rexp v / (1 + rexp v)

/-- `P₀ = X`, `P_{k+1} = P_k′·X(1 − X)`: `f^{(k+1)} = P_k(σ)`. -/
def n74_c_P : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | k + 1 => Polynomial.derivative (n74_c_P k) * (Polynomial.X * (1 - Polynomial.X))

/-- `Li₂(−e^u)`, the real part of the principal dilogarithm `V189.Li2c`. -/
def n74_c_Li2 (u : ℝ) : ℝ := (Li2c (-((rexp u : ℝ) : ℂ))).re

/-- `Li_{2−n}(−e^u) = −(d/du)^{n−1} log(1 + e^u)` (from `Li₁(−e^u) = −log(1 + e^u)` and
`(d/du)Li_s(−e^u) = Li_{s−1}(−e^u)`). -/
def n74_c_Li (n : ℕ) (u : ℝ) : ℝ := -iteratedDeriv (n - 1) n74_c_f u

/-- `β_n = B_n(½)·2^{n−1}/n!`. -/
def n74_c_beta (n : ℕ) : ℝ := bernoulliFun n (1 / 2) * 2 ^ (n - 1) / n.factorial

lemma n74_c_one_add_pos (v : ℝ) : 0 < 1 + rexp v := by positivity

lemma n74_c_sig_mem (v : ℝ) : n74_c_sig v ∈ Icc (0 : ℝ) 1 := by
  have h := n74_c_one_add_pos v
  refine ⟨by unfold n74_c_sig; positivity, ?_⟩
  rw [n74_c_sig, div_le_one h]; linarith

lemma n74_c_hasDerivAt_f (v : ℝ) : HasDerivAt n74_c_f (n74_c_sig v) v := by
  have h := ((Real.hasDerivAt_exp v).const_add 1).log (n74_c_one_add_pos v).ne'
  exact h

lemma n74_c_hasDerivAt_sig (v : ℝ) :
    HasDerivAt n74_c_sig (n74_c_sig v * (1 - n74_c_sig v)) v := by
  have h1 := n74_c_one_add_pos v
  have h := (Real.hasDerivAt_exp v).div ((Real.hasDerivAt_exp v).const_add 1) h1.ne'
  refine h.congr_deriv ?_
  simp only [n74_c_sig]
  field_simp

lemma n74_c_hasDerivAt_P (k : ℕ) (v : ℝ) :
    HasDerivAt (fun v ↦ (n74_c_P k).eval (n74_c_sig v)) ((n74_c_P (k + 1)).eval (n74_c_sig v))
      v := by
  have h := (Polynomial.hasDerivAt (n74_c_P k) (n74_c_sig v)).comp v (n74_c_hasDerivAt_sig v)
  refine h.congr_deriv ?_
  simp [n74_c_P]

lemma n74_c_iter (k : ℕ) :
    iteratedDeriv (k + 1) n74_c_f = fun v ↦ (n74_c_P k).eval (n74_c_sig v) := by
  induction k with
  | zero =>
    rw [iteratedDeriv_one]
    funext v
    simp [n74_c_P, (n74_c_hasDerivAt_f v).deriv]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext v
    exact (n74_c_hasDerivAt_P k v).deriv

lemma n74_c_hasDerivAt_iter (k : ℕ) (v : ℝ) :
    HasDerivAt (iteratedDeriv k n74_c_f) (iteratedDeriv (k + 1) n74_c_f v) v := by
  rcases k with _ | k
  · rw [iteratedDeriv_zero, n74_c_iter 0]
    simpa [n74_c_P] using n74_c_hasDerivAt_f v
  · rw [n74_c_iter k, n74_c_iter (k + 1)]
    exact n74_c_hasDerivAt_P k v

lemma n74_c_continuous_iter (k : ℕ) : Continuous (iteratedDeriv k n74_c_f) :=
  continuous_iff_continuousAt.2 fun v ↦ (n74_c_hasDerivAt_iter k v).continuousAt

lemma n74_c_continuous_f : Continuous n74_c_f :=
  continuous_iff_continuousAt.2 fun v ↦ (n74_c_hasDerivAt_f v).continuousAt

lemma n74_c_P_eval_zero (k : ℕ) : (n74_c_P k).eval 0 = 0 := by
  cases k <;> simp [n74_c_P]

/-- `σ(1 − σ) ≤ e^v` and `≤ e^{−v}`. -/
lemma n74_c_sig_bound (v : ℝ) :
    n74_c_sig v * (1 - n74_c_sig v) ≤ rexp v ∧
      n74_c_sig v * (1 - n74_c_sig v) ≤ rexp (-v) := by
  have h1 := n74_c_one_add_pos v
  have he := Real.exp_pos v
  have e : n74_c_sig v * (1 - n74_c_sig v) = rexp v / (1 + rexp v) ^ 2 := by
    simp only [n74_c_sig]; field_simp; ring
  rw [e, Real.exp_neg]
  constructor
  · have h2 : 1 ≤ (1 + rexp v) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left h2 he.le]
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ he]; nlinarith

/-- For `N ≥ 2`, `|f^{(N)}(v)| ≤ C·σ(1 − σ)`. -/
lemma n74_c_iter_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ,
    |iteratedDeriv (k + 2) n74_c_f v| ≤ C * (n74_c_sig v * (1 - n74_c_sig v)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Polynomial.derivative (n74_c_P k)).continuous.continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨max C 0, le_max_right _ _, fun v ↦ ?_⟩
  rw [n74_c_iter (k + 1)]
  simp only [n74_c_P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  have hs := n74_c_sig_mem v
  have h0 : 0 ≤ n74_c_sig v * (1 - n74_c_sig v) := mul_nonneg hs.1 (by linarith [hs.2])
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hC _ hs).trans (le_max_left _ _)) h0

lemma n74_c_integrable_iter (k : ℕ) : Integrable (iteratedDeriv (k + 2) n74_c_f) := by
  obtain ⟨C, hC0, hC⟩ := n74_c_iter_bound k
  have hm := (n74_c_continuous_iter (k + 2)).aestronglyMeasurable (μ := volume)
  have h1 : IntegrableOn (iteratedDeriv (k + 2) n74_c_f) (Iic 0) := by
    refine Integrable.mono' ((integrableOn_exp_Iic 0).const_mul C) hm.restrict
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hC v).trans (mul_le_mul_of_nonneg_left (n74_c_sig_bound v).1 hC0)
  have h2 : IntegrableOn (iteratedDeriv (k + 2) n74_c_f) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul C) hm.restrict
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hC v).trans (mul_le_mul_of_nonneg_left (n74_c_sig_bound v).2 hC0)
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma n74_c_tendsto_iter (k : ℕ) : Tendsto (iteratedDeriv k n74_c_f) atBot (𝓝 0) := by
  have hs : Tendsto n74_c_sig atBot (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.div ((Real.tendsto_exp_atBot.const_add 1)) (by norm_num))
    simp only [add_zero, zero_div] at h
    exact h.congr fun v ↦ rfl
  rcases k with _ | k
  · rw [iteratedDeriv_zero]
    have h := ((Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto).comp
      (Real.tendsto_exp_atBot.const_add 1)
    rw [add_zero, Real.log_one] at h
    exact h.congr fun v ↦ rfl
  · rw [n74_c_iter k]
    have h := ((n74_c_P k).continuous.tendsto 0).comp hs
    rw [n74_c_P_eval_zero] at h
    exact h

/-- `log(−Pe^u; P²)∞` as the midpoint sum of `f(u − t)` with step `2ε`. -/
lemma n74_c_log_qPoch (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun k : ℕ ↦ n74_c_f (u - 2 * ε * (k + 1 / 2)))
      (Real.log (qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2))) := by
  have hw : (0 : ℝ) ≤ rexp u := (Real.exp_pos u).le
  rw [n55c_log_qPoch hw hε]
  have e : ∀ k : ℕ, n74_c_f (u - 2 * ε * (k + 1 / 2)) = n55c_g (rexp u) ((2 * k + 1) * ε) :=
    fun k ↦ by
      simp only [n74_c_f, n55c_g, ← Real.exp_add]; ring_nf
  simp_rw [e]
  exact (n55c_sum_bounds hw hε).1.hasSum

/-- **Lemma P106** (v130): for all real `u`, all `ε > 0` and every even `N ≥ 2`,
`log(−Pe^u; P²)∞ = −Li₂(−e^u)/(2ε) − Σ_{n even, 2≤n≤N} β_n·ε^{n−1}·Li_{2−n}(−e^u) + r_N(u, ε)`
with `|r_N(u, ε)| ≤ ((2ε)^{N−1}/N!)·|B_N|·M_N`, `M_N = ∫_ℝ |(d/dv)^N log(1 + e^v)| dv < ∞`.

Scope: `P = e^{−ε}`, `(−Pe^u; P²)∞` is RogersRamanujan's `qPochhammerInf` over `ℝ`;
`Li₂(−e^u)` is the real part of the principal dilogarithm (`n74_c_Li2`, as in Lemma P42 of v74),
`Li_{2−n}(−e^u) = −(d/du)^{n−1}log(1 + e^u)` (`n74_c_Li`), `β_n = B_n(½)2^{n−1}/n!`; the first
conjunct is `M_N < ∞` (integrability), the second the bound for the remainder `r_N` defined
by the identity. The Euler–Maclaurin formula, which the text takes as classical, is proved
(`QSeries.Analytic.tendsto_eulerMaclaurin_sum_L1`); the numerical values of `M_N` in the remarks
are not formalised.
[formalises: v130 Lemma P106] -/
theorem n74_c_lemmaP106 (u : ℝ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 2 ≤ N) (hNe : Even N) :
    Integrable (iteratedDeriv N n74_c_f) ∧
    |Real.log (qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2)) -
        (-(n74_c_Li2 u) / (2 * ε) - ∑ n ∈ (Finset.Icc 2 N).filter Even,
          n74_c_beta n * ε ^ (n - 1) * n74_c_Li n u)| ≤
      (2 * ε) ^ (N - 1) / N.factorial * |(bernoulli N : ℝ)| *
        ∫ v, |iteratedDeriv N n74_c_f v| := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
  have hint := n74_c_integrable_iter j
  refine ⟨hint, ?_⟩
  set h : ℝ := 2 * ε with hh
  have hh0 : 0 < h := by positivity
  set w := rexp u
  have hw : 0 ≤ w := (Real.exp_pos u).le
  set D : ℕ → ℝ → ℂ := fun k y ↦ ((h ^ k * (-1) ^ k * iteratedDeriv k n74_c_f (u - h * y) : ℝ) :
    ℂ) with hD
  have hDd : ∀ k y, HasDerivAt (D k) (D (k + 1) y) y := fun k y ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ u - h * y) (-h) y := by
      simpa using ((hasDerivAt_id y).const_mul h).const_sub u
    have h2 := ((n74_c_hasDerivAt_iter k (u - h * y)).comp y h1).const_mul (h ^ k * (-1) ^ k)
    refine h2.ofReal_comp.congr_deriv ?_
    simp only [hD]
    push_cast
    ring
  have hcont : ∀ k, Continuous (D k) := fun k ↦
    continuous_iff_continuousAt.2 fun y ↦ (hDd k y).continuousAt
  -- integrability and the `L¹` norm of `D_N`
  have hcomp : Integrable (fun y : ℝ ↦ iteratedDeriv (j + 2) n74_c_f (u - h * y)) :=
    (hint.comp_sub_left u).comp_mul_left' hh0.ne'
  have hDint : IntegrableOn (D (j + 2)) (Ioi 0) := by
    have := (hcomp.const_mul (h ^ (j + 2) * (-1) ^ (j + 2))).ofReal (𝕜 := ℂ)
    exact this.integrableOn
  have hL1 : ∫ y in Ioi 0, ‖D (j + 2) y‖ ≤
      h ^ (j + 1) * ∫ v, |iteratedDeriv (j + 2) n74_c_f v| := by
    have e1 : ∀ y, ‖D (j + 2) y‖ = h ^ (j + 2) * |iteratedDeriv (j + 2) n74_c_f (u - h * y)| :=
      fun y ↦ by
        simp only [hD, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, mul_one, abs_of_pos hh0]
    simp_rw [e1]
    rw [integral_const_mul]
    have hle : ∫ y in Ioi 0, |iteratedDeriv (j + 2) n74_c_f (u - h * y)| ≤
        ∫ y, |iteratedDeriv (j + 2) n74_c_f (u - h * y)| :=
      setIntegral_le_integral hcomp.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have heq : ∫ y, |iteratedDeriv (j + 2) n74_c_f (u - h * y)| =
        h⁻¹ * ∫ v, |iteratedDeriv (j + 2) n74_c_f v| := by
      rw [Measure.integral_comp_mul_left (fun x ↦ |iteratedDeriv (j + 2) n74_c_f (u - x)|) h,
        integral_sub_left_eq_self (fun x ↦ |iteratedDeriv (j + 2) n74_c_f x|) volume u,
        abs_of_pos (inv_pos.2 hh0), smul_eq_mul]
    rw [heq] at hle
    calc h ^ (j + 2) * ∫ y in Ioi 0, |iteratedDeriv (j + 2) n74_c_f (u - h * y)| ≤
        h ^ (j + 2) * (h⁻¹ * ∫ v, |iteratedDeriv (j + 2) n74_c_f v|) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by field_simp; ring
  -- the Bernoulli bound
  obtain ⟨i, hi⟩ := hNe
  have hiN : j + 2 = 2 * i := by omega
  have hM : ∀ v ∈ Icc (0 : ℝ) 1, |bernoulliFun (j + 2) v| ≤ |(bernoulli (j + 2) : ℝ)| := by
    intro v hv
    rw [hiN]; exact abs_bernoulliFun_two_mul_le (by omega) hv
  -- limits
  have hlim : ∀ k < j + 2, Tendsto (fun n : ℕ ↦ D k n) atTop (𝓝 0) := by
    intro k _
    have h1 : Tendsto (fun n : ℕ ↦ u - h * n) atTop atBot := by
      have := tendsto_atBot_add_const_left atTop u (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hh0))
      exact this.congr fun n ↦ by simp [sub_eq_add_neg]
    have h2 := ((n74_c_tendsto_iter k).comp h1).const_mul (h ^ k * (-1) ^ k)
    rw [mul_zero] at h2
    have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
    rw [Complex.ofReal_zero] at h3
    exact h3
  have hI : Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..n, D 0 y) atTop
      (𝓝 (((-(n74_c_Li2 u) / h : ℝ) : ℂ))) := by
    have hF : ∀ y, HasDerivAt (fun y ↦ n55c_F w (h * y) / h) (n74_c_f (u - h * y)) y := by
      intro y
      have h1 := ((n55c_hasDerivAt_F hw (h * y)).comp y ((hasDerivAt_id y).const_mul h)).div_const h
      refine h1.congr_deriv ?_
      simp only [n55c_g, n74_c_f, w, mul_one]
      rw [← Real.exp_add, sub_eq_add_neg]
      field_simp
    have e : ∀ n : ℕ, ∫ y in (0 : ℝ)..n, D 0 y =
        ((n55c_F w (h * n) / h - n55c_F w (h * 0) / h : ℝ) : ℂ) := fun n ↦ by
      simp only [hD, pow_zero, one_mul, iteratedDeriv_zero]
      rw [intervalIntegral.integral_ofReal]
      congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
        ((n74_c_continuous_f.comp (by fun_prop : Continuous fun x : ℝ ↦ u - h * x)
          ).intervalIntegrable _ _)
    simp_rw [e]
    have hF0 : n55c_F w (h * 0) = n74_c_Li2 u := by simp [n55c_F, n74_c_Li2, w]
    rw [hF0]
    have h1 : Tendsto (fun n : ℕ ↦ n55c_F w (h * n)) atTop (𝓝 0) :=
      (n55c_tendsto_F w).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hh0)
    have h2 := (h1.div_const h).sub_const (n74_c_Li2 u / h)
    rw [zero_div, zero_sub, ← neg_div] at h2
    exact (Complex.continuous_ofReal.tendsto _).comp h2
  obtain ⟨ρ, hρ, hT⟩ := tendsto_eulerMaclaurin_sum_L1 (D := D) (K := j + 2) (by omega)
    (a := 1 / 2) ⟨by norm_num, by norm_num⟩ (fun k _ y _ ↦ hDd k y)
    (hcont _).continuousOn hDint hM hlim hI
  -- identify the sum
  have hS := (n74_c_log_qPoch u hε)
  have hS' : Tendsto (fun n : ℕ ↦ ∑ k ∈ range n, D 0 (k + 1 / 2)) atTop
      (𝓝 ((Real.log (qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2)) : ℝ) : ℂ)) := by
    have := (Complex.continuous_ofReal.tendsto _).comp hS.tendsto_sum_nat
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_sum, hD, pow_zero, one_mul, iteratedDeriv_zero,
      h]
  have hval := tendsto_nhds_unique hS' hT
  -- the Bernoulli terms
  have hterm : ∀ k ∈ range (j + 2),
      ((bernoulliFun (k + 1) (1 / 2) / (k + 1).factorial : ℝ) : ℂ) * D k 0 =
        ((if Even (k + 1) then n74_c_beta (k + 1) * ε ^ k * n74_c_Li (k + 1) u else 0 : ℝ) :
          ℂ) := by
    intro k _
    simp only [hD, mul_zero, sub_zero]
    split_ifs with hk
    · obtain ⟨r, hr⟩ := hk
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [n74_c_beta, n74_c_Li, Nat.add_sub_cancel, h, mul_pow]
      have : (-1 : ℝ) ^ k = -1 := by
        rw [show k = 2 * r - 1 by omega]
        exact Odd.neg_one_pow ⟨r - 1, by omega⟩
      rw [this]
      ring
    · have hodd : Odd (k + 1) := Nat.not_even_iff_odd.1 hk
      obtain ⟨r, hr⟩ := hodd
      rw [hr, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, bernoulliFun_eval_half_eq_zero]
      simp
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum] at hval
  have hsum : ∑ k ∈ range (j + 2),
      (if Even (k + 1) then n74_c_beta (k + 1) * ε ^ k * n74_c_Li (k + 1) u else 0) =
      ∑ n ∈ (Finset.Icc 2 (j + 2)).filter Even, n74_c_beta n * ε ^ (n - 1) * n74_c_Li n u := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
      (fun n hn ↦ ?_) (fun k _ ↦ by simp)
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk ⊢
      obtain ⟨hk1, r, hr⟩ := hk
      exact ⟨⟨by omega, by omega⟩, r, hr⟩
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, hev⟩ := hn
      exact ⟨n - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
  rw [hsum] at hval
  -- conclude
  set L := Real.log (qPochhammerInf (-(rexp (-ε) * rexp u)) (rexp (-ε) ^ 2))
  set S := ∑ n ∈ (Finset.Icc 2 (j + 2)).filter Even, n74_c_beta n * ε ^ (n - 1) * n74_c_Li n u
  have hρ' : ρ = ((L - (-(n74_c_Li2 u) / h - S) : ℝ) : ℂ) := by
    push_cast at hval ⊢
    linear_combination -hval
  have hnorm : |L - (-(n74_c_Li2 u) / (2 * ε) - S)| = ‖ρ‖ := by
    rw [hρ', Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  refine hρ.trans ?_
  have hKf : (0 : ℝ) < (j + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [show j + 2 - 1 = j + 1 by omega]
  calc |(bernoulli (j + 2) : ℝ)| / (j + 2).factorial * ∫ y in Ioi 0, ‖D (j + 2) y‖ ≤
      |(bernoulli (j + 2) : ℝ)| / (j + 2).factorial *
        (h ^ (j + 1) * ∫ v, |iteratedDeriv (j + 2) n74_c_f v|) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = _ := by ring

end MockTheta.N74
