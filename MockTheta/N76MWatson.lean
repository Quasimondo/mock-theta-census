module

public import MockTheta.LemmaP243
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# Watson's lemma along a segment, uniformly in the function

For `f` holomorphic on `|s| ≤ R` with `|f| ≤ B` on `|s| = R`, a complex end point `c` with
`|c| ≤ R/2`, `Re c ≥ c₀ > 0`, and `0 < t ≤ 1`:
`c∫₀¹ e^{−cx/t}f(cx) dx = Σ_{n<N} f⁽ⁿ⁾(0)tⁿ⁺¹ + O(t^{N+1})` with a constant that depends on
`R, B, c₀, N` only (`n76_m_seg_watson`). The monomials are integrated exactly:
`∫₀¹ e^{−wx}xⁿ dx = n!/wⁿ⁺¹·(1 − e^{−w}Σ_{k≤n} wᵏ/k!)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

/-- `∫₀¹ e^{−wx}xⁿ dx`. -/
def n76_mI (w : ℂ) (n : ℕ) : ℂ := ∫ x in (0 : ℝ)..1, cexp (-(w * x)) * (x : ℂ) ^ n

/-- `Σ_{k≤n} wᵏ/k!`. -/
def n76_mS (w : ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), w ^ k / k.factorial

lemma n76_m_cont_mono (w : ℂ) (n : ℕ) :
    Continuous fun x : ℝ ↦ cexp (-(w * x)) * (x : ℂ) ^ n := by fun_prop

lemma n76_mI_zero {w : ℂ} (hw : w ≠ 0) : n76_mI w 0 = (1 - cexp (-w)) / w := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ -cexp (-(w * x)) / w)
      (cexp (-(w * x)) * (x : ℂ) ^ 0) x := by
    intro x _
    have h := (((hasDerivAt_id' (x : ℂ)).const_mul w).neg.cexp.neg.div_const w).comp_ofReal
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp
  rw [n76_mI, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((n76_m_cont_mono w 0).intervalIntegrable 0 1)]
  push_cast; simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one]; field_simp; ring

lemma n76_mI_succ {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    n76_mI w (n + 1) = ((n + 1) * n76_mI w n - cexp (-w)) / w := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ ↦ -(cexp (-(w * x)) * (x : ℂ) ^ (n + 1)) / w)
      (cexp (-(w * x)) * (x : ℂ) ^ (n + 1) - (n + 1) / w * (cexp (-(w * x)) * (x : ℂ) ^ n))
      x := by
    intro x _
    have h := ((((hasDerivAt_id' (x : ℂ)).const_mul w).neg.cexp.mul
      ((hasDerivAt_id' (x : ℂ)).pow (n + 1))).neg.div_const w).comp_ofReal
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]; push_cast
    field_simp; ring
  have hi1 := (n76_m_cont_mono w (n + 1)).intervalIntegrable (μ := volume) 0 1
  have hi2 := ((n76_m_cont_mono w n).intervalIntegrable (μ := volume) 0 1).const_mul
    (((n : ℂ) + 1) / w)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at h
  rw [n76_mI, n76_mI, eq_div_iff hw]
  push_cast at h
  simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero, neg_zero, zero_div,
    sub_zero] at h
  field_simp at h
  linear_combination h

/-- `∫₀¹ e^{−wx}xⁿ dx = n!/wⁿ⁺¹·(1 − e^{−w}Σ_{k≤n} wᵏ/k!)`. -/
lemma n76_mI_eq {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    n76_mI w n = n.factorial / w ^ (n + 1) * (1 - cexp (-w) * n76_mS w n) := by
  induction n with
  | zero => rw [n76_mI_zero hw, n76_mS]; simp; ring
  | succ n ih =>
    rw [n76_mI_succ hw, ih]
    have hS : n76_mS w (n + 1) = n76_mS w n + w ^ (n + 1) / ((n + 1).factorial : ℂ) := by
      simp only [n76_mS]; rw [Finset.sum_range_succ (n := n + 1)]
    rw [hS, Nat.factorial_succ]
    push_cast
    generalize n76_mS w n = S
    have hf' : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
    ring

/-- The Laplace integral along the segment `[0, c]`: `c∫₀¹ e^{−cx/t}f(cx) dx`. -/
def n76_mSeg (f : ℂ → ℂ) (t : ℝ) (c : ℂ) : ℂ :=
  c * ∫ x in (0 : ℝ)..1, cexp (-(c * x) / t) * f (c * x)

/-- The monomials: `c∫₀¹ e^{−cx/t}(cx)ⁿ dx = n!tⁿ⁺¹(1 − e^{−c/t}Σ_{k≤n}(c/t)ᵏ/k!)`. -/
lemma n76_mSeg_pow {t : ℝ} (ht : 0 < t) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    n76_mSeg (fun s ↦ s ^ n) t c =
      n.factorial * (t : ℂ) ^ (n + 1) * (1 - cexp (-(c / t)) * n76_mS (c / t) n) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hw : c / t ≠ 0 := div_ne_zero hc ht0
  have e : (∫ x in (0 : ℝ)..1, cexp (-(c * x) / t) * (c * x) ^ n) = c ^ n * n76_mI (c / t) n := by
    rw [n76_mI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_pow, show -(c * (x : ℂ)) / t = -(c / t * x) by ring]; ring
  rw [n76_mSeg, e, n76_mI_eq hw]
  generalize (1 - cexp (-(c / t)) * n76_mS (c / t) n) = X
  rw [div_pow]
  field_simp
  ring

/-- `xᴹe^{−ax} ≤ M!/aᴹ` for `x ≥ 0`, `a > 0`. -/
lemma n76_m_pow_exp_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (M : ℕ) :
    x ^ M * Real.exp (-(a * x)) ≤ M.factorial / a ^ M := by
  have h := Real.pow_div_factorial_le_exp (a * x) (by positivity) M
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have he : 0 < Real.exp (a * x) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he (by positivity)]
  rw [div_le_iff₀ hf, mul_pow] at h
  nlinarith [pow_pos ha M]

/-- `e^{−c₀/t}t^{−k} ≤ M!c₀^{−M}t^{M−k}`. -/
lemma n76_m_exp_small {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t) (k M : ℕ) (hkM : k ≤ M) :
    Real.exp (-(c₀ / t)) * (1 / t) ^ k ≤ M.factorial / c₀ ^ M * t ^ (M - k) := by
  have h := n76_m_pow_exp_le hc₀ (le_of_lt (one_div_pos.2 ht)) M
  rw [show c₀ * (1 / t) = c₀ / t by ring] at h
  have e : (1 / t) ^ k = (1 / t) ^ M * t ^ (M - k) := by
    rw [← Nat.sub_add_cancel hkM, pow_add, Nat.add_sub_cancel]
    field_simp
    rw [← mul_pow, one_div_mul_cancel ht.ne', one_pow]
  rw [e]
  have ht' : 0 ≤ t ^ (M - k) := by positivity
  calc Real.exp (-(c₀ / t)) * ((1 / t) ^ M * t ^ (M - k))
      = ((1 / t) ^ M * Real.exp (-(c₀ / t))) * t ^ (M - k) := by ring
    _ ≤ M.factorial / c₀ ^ M * t ^ (M - k) := by gcongr

/-- The bound for `e^{−c/t}Σ_{k≤n}(c/t)ᵏ/k!` with `|c| ≤ R/2`, `Re c ≥ c₀`, `t ≤ 1`. -/
lemma n76_m_expS_le {R c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t) {c : ℂ}
    (hcR : ‖c‖ ≤ R / 2) (hcre : c₀ ≤ c.re) (n N : ℕ) :
    ‖cexp (-(c / t)) * n76_mS (c / t) n‖ ≤
      (∑ k ∈ Finset.range (n + 1), (R / 2) ^ k / k.factorial *
        ((N + 1 + k).factorial / c₀ ^ (N + 1 + k))) * t ^ (N + 1) := by
  have hR : 0 ≤ R / 2 := (norm_nonneg c).trans hcR
  rw [n76_mS, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hre : (-(c / (t : ℂ))).re = -(c.re / t) := by
    rw [show c / (t : ℂ) = c * ((1 / t : ℝ) : ℂ) by push_cast; ring, neg_re, re_mul_ofReal]
    ring
  rw [norm_mul, Complex.norm_exp, hre, norm_div, norm_pow, norm_div, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Complex.norm_natCast]
  have h1 : Real.exp (-(c.re / t)) ≤ Real.exp (-(c₀ / t)) :=
    Real.exp_le_exp.2 (by rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_right hcre ht.le)
  have h2 := n76_m_exp_small hc₀ ht k (N + 1 + k) (by omega)
  rw [show N + 1 + k - k = N + 1 by omega] at h2
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h3 : (‖c‖ / t) ^ k ≤ (R / 2) ^ k * (1 / t) ^ k := by
    rw [← mul_pow]; gcongr; rw [mul_one_div]; gcongr
  calc Real.exp (-(c.re / t)) * ((‖c‖ / t) ^ k / k.factorial)
      ≤ Real.exp (-(c₀ / t)) * ((R / 2) ^ k * (1 / t) ^ k / k.factorial) := by gcongr
    _ = (R / 2) ^ k / k.factorial * (Real.exp (-(c₀ / t)) * (1 / t) ^ k) := by ring
    _ ≤ (R / 2) ^ k / k.factorial * ((N + 1 + k).factorial / c₀ ^ (N + 1 + k) * t ^ (N + 1)) := by
        gcongr
    _ = _ := by ring

/-- **Watson's lemma along a segment**, with a constant depending on `R, B, c₀, N` only. -/
theorem n76_m_seg_watson {R B c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (N : ℕ) :
    ∃ C : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 R) →
      (∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) → ∀ c : ℂ, ‖c‖ ≤ R / 2 → c₀ ≤ c.re →
        ∀ t : ℝ, 0 < t → t ≤ 1 →
          ‖n76_mSeg f t c - ∑ n ∈ Finset.range N, iteratedDeriv n f 0 * (t : ℂ) ^ (n + 1)‖ ≤
            C * t ^ (N + 1) := by
  set D : ℕ → ℝ := fun n ↦ n.factorial * B / R ^ n
  set Q : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (R / 2) ^ k / k.factorial *
    ((N + 1 + k).factorial / c₀ ^ (N + 1 + k))
  refine ⟨D N + ∑ n ∈ Finset.range (N + 1), D n * Q n + R * B * ((N + 1).factorial /
    c₀ ^ (N + 1)), fun f hf hB c hcR hcre t ht ht1 ↦ ?_⟩
  have hc0 : c ≠ 0 := fun h ↦ by rw [h, zero_re] at hcre; linarith
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hdc : DiffContOnCl ℂ f (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball _ hR.ne']
  have hB0 : 0 ≤ B := by
    have h := hB (R : ℂ) (by simp [abs_of_pos hR])
    exact (norm_nonneg _).trans h
  set d : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0
  have hD : ∀ n, ‖d n‖ ≤ D n := fun n ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdc hB
  set e : ℝ → ℂ := fun x ↦ cexp (-(c * x) / t)
  set P : ℝ → ℂ := fun x ↦ ∑ n ∈ Finset.range (N + 1), d n / n.factorial * (c * x) ^ n
  have hcx : ∀ x ∈ uIcc (0 : ℝ) 1, ‖c * (x : ℂ)‖ ≤ R / 2 * x := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_right hcR hx.1
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, c * (x : ℂ) ∈ closedBall (0 : ℂ) R := fun x hx ↦ by
    have h1 := hcx x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [mem_closedBall_zero_iff]; nlinarith [hx.2]
  have hr : ∀ x ∈ uIcc (0 : ℝ) 1, ‖f (c * x) - P x‖ ≤ 2 * B * x ^ (N + 1) := fun x hx ↦ by
    have h1 := hcx x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hz : ‖c * (x : ℂ)‖ ≤ R / 2 := by nlinarith [hx.2]
    have h := QSeries.Analytic.norm_sub_taylor_le_of_sphere hR hf hB (N + 1) hz
    refine h.trans ?_
    have h2 : ‖c * (x : ℂ)‖ / R ≤ x := by
      rw [div_le_iff₀ hR]; nlinarith [hx.1]
    gcongr
  have hfc : ContinuousOn (fun x : ℝ ↦ f (c * x)) (uIcc 0 1) :=
    hf.continuousOn.comp (by fun_prop) fun x hx ↦ hmem x hx
  have hec : Continuous e := by simp only [e]; fun_prop
  have hPc : Continuous P := by simp only [P]; fun_prop
  have hi1 : IntervalIntegrable (fun x ↦ e x * P x) volume 0 1 :=
    (hec.mul hPc).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x ↦ e x * (f (c * x) - P x)) volume 0 1 :=
    (hec.continuousOn.mul (hfc.sub hPc.continuousOn)).intervalIntegrable
  have hsplit : n76_mSeg f t c = (∑ n ∈ Finset.range (N + 1), d n / n.factorial *
      n76_mSeg (fun s ↦ s ^ n) t c) + c * ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x) := by
    have e1 : (∫ x in (0 : ℝ)..1, cexp (-(c * x) / t) * f (c * x)) =
        (∫ x in (0 : ℝ)..1, e x * P x) + ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [e]; ring
    have e2 : (∫ x in (0 : ℝ)..1, e x * P x) = ∑ n ∈ Finset.range (N + 1), d n / n.factorial *
        ∫ x in (0 : ℝ)..1, cexp (-(c * x) / t) * (c * x) ^ n := by
      conv_rhs => arg 2; ext n; rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum fun n _ ↦
        ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(c * x) / t) * (c * x) ^ n)
          |>.intervalIntegrable 0 1).const_mul _]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [e, P, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [n76_mSeg, e1, e2, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [n76_mSeg]; ring
  have hpow : ∀ n, d n / n.factorial * n76_mSeg (fun s ↦ s ^ n) t c =
      d n * (t : ℂ) ^ (n + 1) - d n * (t : ℂ) ^ (n + 1) * (cexp (-(c / t)) * n76_mS (c / t) n) :=
    fun n ↦ by
      have hf0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [n76_mSeg_pow ht hc0]; field_simp
  have hid : n76_mSeg f t c - ∑ n ∈ Finset.range N, d n * (t : ℂ) ^ (n + 1) =
      d N * (t : ℂ) ^ (N + 1) - ∑ n ∈ Finset.range (N + 1), d n * (t : ℂ) ^ (n + 1) *
        (cexp (-(c / t)) * n76_mS (c / t) n) + c * ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x) := by
    rw [hsplit, Finset.sum_congr rfl fun n _ ↦ hpow n, Finset.sum_sub_distrib,
      Finset.sum_range_succ (fun n ↦ d n * (t : ℂ) ^ (n + 1))]
    ring
  rw [hid]
  have htp : ∀ n, t ^ (n + 1) ≤ 1 := fun n ↦ pow_le_one₀ ht.le ht1
  have b1 : ‖d N * (t : ℂ) ^ (N + 1)‖ ≤ D N * t ^ (N + 1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right (hD N) (by positivity)
  have b2 : ‖∑ n ∈ Finset.range (N + 1), d n * (t : ℂ) ^ (n + 1) *
      (cexp (-(c / t)) * n76_mS (c / t) n)‖ ≤ (∑ n ∈ Finset.range (N + 1), D n * Q n) *
        t ^ (N + 1) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h := n76_m_expS_le (R := R) hc₀ ht hcR hcre n N
    have hQ0 : 0 ≤ Q n * t ^ (N + 1) := (norm_nonneg _).trans h
    calc ‖d n‖ * t ^ (n + 1) * ‖cexp (-(c / t)) * n76_mS (c / t) n‖
        ≤ D n * 1 * (Q n * t ^ (N + 1)) := by
          gcongr
          all_goals first | exact hD n | exact htp n
      _ = D n * Q n * t ^ (N + 1) := by ring
  have b3 : ‖c * ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x)‖ ≤
      R * B * ((N + 1).factorial / c₀ ^ (N + 1)) * t ^ (N + 1) := by
    have hpt : ∀ x ∈ Ι (0 : ℝ) 1, ‖e x * (f (c * x) - P x)‖ ≤
        2 * B * ((N + 1).factorial / (c₀ / t) ^ (N + 1)) := fun x hx ↦ by
      have hx' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hx
      have hx0 : 0 ≤ x := by rw [uIcc_of_le zero_le_one] at hx'; exact hx'.1
      have hre : (-(c * (x : ℂ)) / t).re = -(c.re * x / t) := by
        rw [show -(c * (x : ℂ)) / t = c * ((-(x / t) : ℝ) : ℂ) by push_cast; ring,
          re_mul_ofReal]; ring
      rw [norm_mul, Complex.norm_exp, hre]
      have h1 : Real.exp (-(c.re * x / t)) ≤ Real.exp (-(c₀ / t * x)) :=
        Real.exp_le_exp.2 (by
          rw [neg_le_neg_iff, div_mul_eq_mul_div, mul_comm c₀ x, mul_comm c.re x]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcre hx0) ht.le)
      have h2 := n76_m_pow_exp_le (a := c₀ / t) (by positivity) hx0 (N + 1)
      calc Real.exp (-(c.re * x / t)) * ‖f (c * x) - P x‖
          ≤ Real.exp (-(c₀ / t * x)) * (2 * B * x ^ (N + 1)) := by
            gcongr; exact hr x hx'
        _ = 2 * B * (x ^ (N + 1) * Real.exp (-(c₀ / t * x))) := by ring
        _ ≤ 2 * B * ((N + 1).factorial / (c₀ / t) ^ (N + 1)) := by gcongr
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [norm_mul]
    calc ‖c‖ * ‖∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x)‖
        ≤ R / 2 * (2 * B * ((N + 1).factorial / (c₀ / t) ^ (N + 1)) * |1 - 0|) :=
          mul_le_mul hcR h (norm_nonneg _) (by linarith [norm_nonneg c])
      _ = R * B * ((N + 1).factorial / c₀ ^ (N + 1)) * t ^ (N + 1) := by
          rw [div_pow]; field_simp; norm_num
  calc ‖d N * (t : ℂ) ^ (N + 1) - ∑ n ∈ Finset.range (N + 1), d n * (t : ℂ) ^ (n + 1) *
        (cexp (-(c / t)) * n76_mS (c / t) n) + c * ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x)‖
      ≤ ‖d N * (t : ℂ) ^ (N + 1)‖ + ‖∑ n ∈ Finset.range (N + 1), d n * (t : ℂ) ^ (n + 1) *
        (cexp (-(c / t)) * n76_mS (c / t) n)‖ +
          ‖c * ∫ x in (0 : ℝ)..1, e x * (f (c * x) - P x)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by nlinarith

end MockTheta.N76
