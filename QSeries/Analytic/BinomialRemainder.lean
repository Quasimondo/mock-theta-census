module

public import QSeries.Analytic.BesselKMellin
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Alternating binomial remainders and moments of `K₀`

* `binR a k = (a)_k/k!`, the coefficients of `(1 + w)^{−a} = Σ_k (−1)^k binR a k w^k`;
  `binR (1/2) k = (2k)!/(4^k k!²)` (`binR_half`), `binR (3/2) k = (2k+1)!/(4^k k!²)`
  (`binR_three_half`);
* `one_add_rpow_neg_remainder`: for `a > 0`, `w ≥ 0` the remainder after `K` terms has the sign
  `(−1)^K` and absolute value at most `binR a K·w^K` (alternating Taylor bound);
* `besselK_zero_ofReal`: `K₀(x)` is real and nonnegative for real `x`;
* `integral_rpow_besselK_zero`: `∫₀^∞ t^{2k+1}K₀(at) dt = 4^k k!²/a^{2k+2}`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Finset
open scoped Real Nat

/-! ### Binomial coefficients of `(1 + w)^{−a}` -/

/-- `binR a k = a(a + 1)⋯(a + k − 1)/k!`. -/
def binR (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => binR a k * (a + k) / (k + 1)

lemma binR_zero (a : ℝ) : binR a 0 = 1 := rfl

lemma binR_succ (a : ℝ) (k : ℕ) : binR a (k + 1) = binR a k * (a + k) / (k + 1) := rfl

lemma binR_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ binR a k := by
  induction k with
  | zero => simp [binR_zero]
  | succ k ih => rw [binR_succ]; positivity

lemma binR_shift (a : ℝ) (k : ℕ) : a * binR (a + 1) k = (a + k) * binR a k := by
  induction k with
  | zero => simp [binR_zero]
  | succ k ih =>
    rw [binR_succ, binR_succ]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    linear_combination (a + 1 + k) * ih

lemma binR_succ_mul (a : ℝ) (k : ℕ) : binR a (k + 1) * (k + 1) = a * binR (a + 1) k := by
  rw [binR_shift, binR_succ]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma binR_half (k : ℕ) : binR (1 / 2) k = (2 * k)! / (4 ^ k * (k ! : ℝ) ^ 2) := by
  induction k with
  | zero => simp [binR_zero]
  | succ k ih =>
    rw [binR_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma binR_three_half (k : ℕ) : binR (3 / 2) k = (2 * k + 1)! / (4 ^ k * (k ! : ℝ) ^ 2) := by
  induction k with
  | zero => simp [binR_zero]
  | succ k ih =>
    rw [binR_succ, ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
    push_cast
    field_simp
    ring

/-! ### The alternating remainder -/

/-- The remainder `(1 + w)^{−a} − Σ_{k<K} (−1)^k binR a k w^k`. -/
def binRem (a : ℝ) (K : ℕ) (w : ℝ) : ℝ :=
  (1 + w) ^ (-a) - ∑ k ∈ range K, (-1) ^ k * binR a k * w ^ k

lemma hasDerivAt_binRem (a : ℝ) (K : ℕ) {w : ℝ} (hw : -1 < w) :
    HasDerivAt (binRem a (K + 1)) (-a * binRem (a + 1) K w) w := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (-a)) (1 * (-a) * (1 + w) ^ (-a - 1)) w :=
    ((hasDerivAt_id w).const_add 1).rpow_const (Or.inl (ne_of_gt (by simp only [id]; linarith)))
  have h2 : HasDerivAt (fun w : ℝ ↦ ∑ k ∈ range (K + 1), (-1) ^ k * binR a k * w ^ k)
      (∑ k ∈ range (K + 1), (-1) ^ k * binR a k * (k * w ^ (k - 1))) w :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k w).const_mul _
  have e : ∑ k ∈ range (K + 1), (-1) ^ k * binR a k * (k * w ^ (k - 1)) =
      -a * ∑ k ∈ range K, (-1) ^ k * binR (a + 1) k * w ^ k := by
    rw [sum_range_succ', mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun k _ ↦ ?_
    have := binR_succ_mul a k
    push_cast
    linear_combination (-(-1 : ℝ) ^ k * w ^ k) * this
  have h3 := h1.sub h2
  rw [e] at h3
  convert h3 using 1
  · rfl
  · rw [show -a - 1 = -(a + 1) by ring, binRem]
    ring

lemma binRem_zero_right (a : ℝ) (K : ℕ) : binRem a (K + 1) 0 = 0 := by
  rw [binRem, sum_range_succ']
  simp [binR_zero]

/-- **Alternating binomial remainder**: for `a > 0` and `w ≥ 0`,
`0 ≤ (−1)^K((1 + w)^{−a} − Σ_{k<K}(−1)^k binR a k w^k) ≤ binR a K·w^K`. -/
theorem one_add_rpow_neg_remainder (K : ℕ) :
    ∀ {a : ℝ}, 0 < a → ∀ {w : ℝ}, 0 ≤ w →
      0 ≤ (-1) ^ K * binRem a K w ∧ (-1) ^ K * binRem a K w ≤ binR a K * w ^ K := by
  induction K with
  | zero =>
    intro a ha w hw
    simp only [pow_zero, one_mul, binRem, range_zero, sum_empty, sub_zero, binR_zero]
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩
  | succ K ih =>
    intro a ha w hw
    have hd : ∀ v ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt
        (fun v ↦ (-1) ^ (K + 1) * binRem a (K + 1) v)
        ((-1) ^ (K + 1) * (-a * binRem (a + 1) K v)) (interior (Ici 0)) v := by
      intro v hv
      rw [interior_Ici] at hv
      exact ((hasDerivAt_binRem a K (by linarith [mem_Ioi.1 hv])).const_mul _).hasDerivWithinAt
    have hcont : ContinuousOn (binRem a (K + 1)) (Ici 0) := fun v hv ↦
      (hasDerivAt_binRem a K (by linarith [mem_Ici.1 hv])).continuousAt.continuousWithinAt
    have hval : ∀ v ∈ interior (Ici (0 : ℝ)),
        (-1) ^ (K + 1) * (-a * binRem (a + 1) K v) = a * ((-1) ^ K * binRem (a + 1) K v) := by
      intro v _; ring
    have hlow : MonotoneOn (fun v ↦ (-1) ^ (K + 1) * binRem a (K + 1) v) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (continuousOn_const.mul hcont) hd
        fun v hv ↦ by
          rw [hval v hv]
          rw [interior_Ici] at hv
          exact mul_nonneg ha.le (ih (by linarith) (le_of_lt hv)).1
    have hup : MonotoneOn (fun v ↦ binR a (K + 1) * v ^ (K + 1) -
        (-1) ^ (K + 1) * binRem a (K + 1) v) (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        ((continuousOn_const.mul (continuousOn_pow _)).sub (continuousOn_const.mul hcont))
        (f' := fun v ↦ binR a (K + 1) * ((K + 1 : ℕ) * v ^ K) -
          (-1) ^ (K + 1) * (-a * binRem (a + 1) K v)) (fun v hv ↦ ?_) fun v hv ↦ ?_
      · exact (((hasDerivAt_pow (K + 1) v).const_mul _).hasDerivWithinAt).sub (hd v hv)
      · rw [hval v hv]
        rw [interior_Ici] at hv
        have h := (ih (by linarith : 0 < a + 1) (le_of_lt hv)).2
        have e := binR_succ_mul a K
        have h3 : binR a (K + 1) * (((K + 1 : ℕ) : ℝ) * v ^ K) = a * binR (a + 1) K * v ^ K := by
          rw [← e]; push_cast; ring
        rw [h3]
        nlinarith [mul_le_mul_of_nonneg_left h ha.le]
    have h0 : (-1 : ℝ) ^ (K + 1) * binRem a (K + 1) 0 = 0 := by rw [binRem_zero_right, mul_zero]
    refine ⟨?_, ?_⟩
    · have := hlow (mem_Ici.2 le_rfl) hw hw
      simpa [h0] using this
    · have := hup (mem_Ici.2 le_rfl) hw hw
      simp only [h0, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
        zero_pow, mul_zero, sub_zero] at this
      linarith

/-- `|(1 + w)^{−a} − Σ_{k<K}(−1)^k binR a k w^k| ≤ binR a K·w^K` for `a > 0`, `w ≥ 0`. -/
theorem abs_binRem_le (K : ℕ) {a : ℝ} (ha : 0 < a) {w : ℝ} (hw : 0 ≤ w) :
    |binRem a K w| ≤ binR a K * w ^ K := by
  obtain ⟨h1, h2⟩ := one_add_rpow_neg_remainder K ha hw
  have : |binRem a K w| = (-1) ^ K * binRem a K w := by
    rcases neg_one_pow_eq_or ℝ K with h | h
    · rw [h, one_mul, abs_of_nonneg (by simpa [h] using h1)]
    · rw [h, neg_one_mul, abs_of_nonpos (by simpa [h] using h1)]
  rw [this]; exact h2

/-! ### `K₀` on the positive axis -/

/-- `K₀(x) = ½∫ e^{−x cosh u} du` is real for real `x`. -/
def besselKZero (x : ℝ) : ℝ := 1 / 2 * ∫ u : ℝ, Real.exp (-(x * Real.cosh u))

lemma besselK_zero_ofReal (x : ℝ) : besselK 0 (x : ℂ) = (besselKZero x : ℂ) := by
  rw [besselK, besselKZero]
  push_cast
  congr 1
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [zero_mul, add_zero]
  push_cast; rfl

lemma besselKZero_nonneg (x : ℝ) : 0 ≤ besselKZero x :=
  mul_nonneg (by norm_num) (integral_nonneg fun u ↦ (Real.exp_pos _).le)

lemma norm_besselK_zero (x : ℝ) : ‖besselK 0 (x : ℂ)‖ = besselKZero x := by
  rw [besselK_zero_ofReal, Complex.norm_real, Real.norm_of_nonneg (besselKZero_nonneg x)]

lemma cpow_nat_sub_one {t : ℝ} (k : ℕ) :
    (t : ℂ) ^ (((k + 1 : ℕ) : ℂ) - 1) = ((t ^ k : ℝ) : ℂ) := by
  push_cast
  rw [add_sub_cancel_right, cpow_natCast]

/-- `t ↦ t^{2k+1}K₀(at)` is integrable on `(0, ∞)` for `a > 0`. -/
theorem integrableOn_rpow_besselKZero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * k + 1) * besselKZero (a * t)) (Ioi 0) := by
  have h : MellinConvergent (fun t : ℝ ↦ besselK 0 ((a * t : ℝ) : ℂ))
      ((2 * k + 1 + 1 : ℕ) : ℂ) := by
    refine (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ besselK 0 (t : ℂ)) ha).2 ?_
    refine integrableOn_mellin_besselK (ν := 0) ?_
    simp only [zero_re, abs_zero, natCast_re]; positivity
  have h2 : IntegrableOn _ _ _ := h.norm
  refine h2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, norm_mul]
  rw [cpow_nat_sub_one, norm_besselK_zero, Complex.norm_real, Real.norm_of_nonneg
    (pow_nonneg (le_of_lt ht) _)]

/-- **Moments of `K₀`**: `∫₀^∞ t^{2k+1}K₀(at) dt = 4^k k!²/a^{2k+2}` for `a > 0`. -/
theorem integral_rpow_besselKZero {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * k + 1) * besselKZero (a * t) =
      4 ^ k * (k ! : ℝ) ^ 2 / a ^ (2 * k + 2) := by
  have hM := mellin_comp_mul_left (fun t : ℝ ↦ besselK 0 (t : ℂ)) ((2 * k + 1 + 1 : ℕ) : ℂ) ha
  rw [mellin_besselK (ν := 0) (by simp only [zero_re, abs_zero, natCast_re]; positivity)] at hM
  have e : mellin (fun t : ℝ ↦ besselK 0 ((a * t : ℝ) : ℂ)) ((2 * k + 1 + 1 : ℕ) : ℂ) =
      ((∫ t in Ioi (0 : ℝ), t ^ (2 * k + 1) * besselKZero (a * t) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul]
    rw [cpow_nat_sub_one, besselK_zero_ofReal]
    push_cast; ring
  have hG : Gamma (((2 * k + 1 + 1 : ℕ) : ℂ) / 2) = (k ! : ℂ) := by
    rw [show ((2 * k + 1 + 1 : ℕ) : ℂ) / 2 = (k : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  have h2 : (2 : ℂ) ^ (((2 * k + 1 + 1 : ℕ) : ℂ) - 2) = 4 ^ k := by
    rw [show ((2 * k + 1 + 1 : ℕ) : ℂ) - 2 = ((2 * k : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
      pow_mul]; norm_num
  have ha' : (a : ℂ) ^ (-((2 * k + 1 + 1 : ℕ) : ℂ)) = ((a ^ (2 * k + 2))⁻¹ : ℝ) := by
    rw [cpow_neg, cpow_natCast]; push_cast; ring_nf
  simp only [add_zero, sub_zero] at hM
  rw [e, hG, h2, ha', smul_eq_mul] at hM
  apply ofReal_injective
  rw [hM]
  push_cast
  field_simp

end QSeries.Analytic
