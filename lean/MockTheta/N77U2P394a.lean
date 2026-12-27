module

public import QSeries.Analytic.SumIntegralVariation
public import QSeries.Analytic.LogQuarterIntegrals
import Mathlib.Tactic

/-!
# v282 Lemma P394, analytic core: the function `φ(θ) = −log|1 + e^{(−t+i)θ}|`

For `t > 0`, `D(θ) = |1 + e^{(−t+i)θ}|² = 1 + 2e^{−tθ}cos θ + e^{−2tθ}` (`n77_u2_D`),
`φ = −(log D)/2` (`n77_u2_phi`), `φ′` (`n77_u2_phid`):

* `n77_u2_phid_abs_le`: `|φ′| ≤ √(1 + t²)e^{−tθ}/√D`;
* `n77_u2_phid_int_le`: `∫_0^K |φ′| ≤ (√(1 + t²)/t)(1 + r₀²/(1 − r₀))`, `r₀ = e^{−tπ/2}`;
* `n77_u2_Psi_le`: `∫_0^T φ ≤ (9/10)tT²` for `t ≥ π/18`, `T ≥ 0` (the text's case analysis
  on `[0, π/2]`, `[π/2, π]`, `[π, 3π/2]`; beyond `3π/2` we use `φ ≤ −log(1 − r₀)` and
  `−log(1 − r₀) ≤ 2.7πt` in place of the per-period sum).

In the text's variables `θ = cv` and `t = tan ε`.
-/

@[expose] public section

open Real Set Filter Topology Finset MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.N77
/-- `e^{−π²/36} ≥ 0.756`. -/
lemma n77_u2_R1_ge : (0.756 : ℝ) ≤ Real.exp (-(π / 18) * (π / 2)) := by
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_gt_three
  set x := π ^ 2 / 36 with hx
  have hx1 : x ≤ 0.27416 := by rw [hx]; nlinarith
  have hx0 : 0 ≤ x := by positivity
  have h1 : 1 - x / 8 ≤ Real.exp (-(x / 8)) := by linarith [Real.add_one_le_exp (-(x / 8))]
  have h2 : (1 - x / 8) ^ 8 ≤ Real.exp (-(x / 8)) ^ 8 :=
    pow_le_pow_left₀ (by linarith) h1 8
  rw [← Real.exp_nat_mul] at h2
  have e : -(π / 18) * (π / 2) = (8 : ℕ) * -(x / 8) := by rw [hx]; push_cast; ring
  rw [e]
  have h3 : (0.756 : ℝ) ≤ (1 - x / 8) ^ 8 := by
    have : (0.96573 : ℝ) ≤ 1 - x / 8 := by linarith
    calc (0.756 : ℝ) ≤ 0.96573 ^ 8 := by norm_num
      _ ≤ (1 - x / 8) ^ 8 := pow_le_pow_left₀ (by norm_num) this 8
  linarith

/-- `e^{−x} ≤ 1/Σ_{i<n} xⁱ/i!` for `x ≥ 0`. -/
lemma n77_u2_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < ∑ i ∈ range n, x ^ i / i.factorial) :
    Real.exp (-x) ≤ 1 / ∑ i ∈ range n, x ^ i / i.factorial := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hn (Real.sum_le_exp_of_nonneg hx n)

/-- `e^{−π²/36} + e^{−3π²/20} ≤ 1`. -/
lemma n77_u2_numC : Real.exp (-(π / 18) * (π / 2)) + Real.exp (-(27 / 10 * π * (π / 18))) ≤ 1 := by
  have hpi := Real.pi_gt_d6
  have hpi0 := Real.pi_lt_d6
  have hx1 : (0.274155 : ℝ) ≤ π ^ 2 / 36 := by nlinarith
  have hx2 : (1.480437 : ℝ) ≤ 3 * π ^ 2 / 20 := by nlinarith
  have e1 : -(π / 18) * (π / 2) = -(π ^ 2 / 36) := by ring
  have e2 : -(27 / 10 * π * (π / 18)) = -(3 * π ^ 2 / 20) := by ring
  rw [e1, e2]
  have h1 := n77_u2_exp_neg_le (x := π ^ 2 / 36) (by positivity) 4 (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; positivity)
  have h2 := n77_u2_exp_neg_le (x := 3 * π ^ 2 / 20) (by positivity) 5 (by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1 h2
  norm_num at h1 h2
  set a := π ^ 2 / 36
  set b := 3 * π ^ 2 / 20
  have ha : 1 / (1 + a + a ^ 2 / 2 + a ^ 3 / 6) ≤ 0.76037 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hx1 2, pow_le_pow_left₀ (by norm_num) hx1 3]
  have hb : 1 / (1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24) ≤ 0.2317 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hx2 2, pow_le_pow_left₀ (by norm_num) hx2 3,
      pow_le_pow_left₀ (by norm_num) hx2 4]
  have h1' : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2 + a ^ 3 / 6) := by
    convert h1 using 2; ring
  have h2' : Real.exp (-b) ≤ 1 / (1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24) := by
    convert h2 using 2; ring
  linarith

/-- `D(θ) = |1 + e^{(−t+i)θ}|² = 1 + 2e^{−tθ}cos θ + e^{−2tθ}`. -/
def n77_u2_D (t θ : ℝ) : ℝ := 1 + 2 * Real.exp (-t * θ) * Real.cos θ + Real.exp (-t * θ) ^ 2

/-- `φ(θ) = −log|1 + e^{(−t+i)θ}|`. -/
def n77_u2_phi (t θ : ℝ) : ℝ := -Real.log (n77_u2_D t θ) / 2

/-- `φ′(θ)`. -/
def n77_u2_phid (t θ : ℝ) : ℝ :=
  (Real.exp (-t * θ) * (t * Real.cos θ + Real.sin θ) + t * Real.exp (-t * θ) ^ 2) / n77_u2_D t θ

lemma n77_u2_D_eq (t θ : ℝ) :
    n77_u2_D t θ = (Real.cos θ + Real.exp (-t * θ)) ^ 2 + Real.sin θ ^ 2 := by
  have := Real.sin_sq_add_cos_sq θ
  unfold n77_u2_D; nlinarith

lemma n77_u2_D_ge_sin (t θ : ℝ) : Real.sin θ ^ 2 ≤ n77_u2_D t θ := by
  rw [n77_u2_D_eq]; nlinarith [sq_nonneg (Real.cos θ + Real.exp (-t * θ))]

lemma n77_u2_D_ge_one_sub (t θ : ℝ) : (1 - Real.exp (-t * θ)) ^ 2 ≤ n77_u2_D t θ := by
  have h := Real.neg_one_le_cos θ
  have he := Real.exp_pos (-t * θ)
  unfold n77_u2_D; nlinarith

lemma n77_u2_D_ge_one {t θ : ℝ} (hc : 0 ≤ Real.cos θ) : 1 ≤ n77_u2_D t θ := by
  have he := Real.exp_pos (-t * θ)
  unfold n77_u2_D; nlinarith [sq_nonneg (Real.exp (-t * θ))]

lemma n77_u2_D_pos {t : ℝ} (ht : t ≠ 0) (θ : ℝ) : 0 < n77_u2_D t θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · unfold n77_u2_D; simp; norm_num
  · have h1 : Real.exp (-t * θ) ≠ 1 := by
      intro h
      have := Real.exp_eq_one_iff _ |>.1 h
      rcases mul_eq_zero.1 this with h | h
      · exact ht (by linarith)
      · exact hθ h
    have h2 : 0 < (1 - Real.exp (-t * θ)) ^ 2 := by
      have : 1 - Real.exp (-t * θ) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      positivity
    exact h2.trans_le (n77_u2_D_ge_one_sub t θ)

lemma n77_u2_D_hasDerivAt (t θ : ℝ) :
    HasDerivAt (n77_u2_D t) (-(2 * Real.exp (-t * θ) * (t * Real.cos θ + Real.sin θ)) -
      2 * t * Real.exp (-t * θ) ^ 2) θ := by
  have he : HasDerivAt (fun x ↦ Real.exp (-t * x)) (Real.exp (-t * θ) * (-t)) θ := by
    have := ((hasDerivAt_id θ).const_mul (-t)).exp
    simpa using this
  have h := ((he.const_mul 2).mul (Real.hasDerivAt_cos θ)).const_add 1 |>.add (he.pow 2)
  convert h using 1
  · funext x; simp [n77_u2_D]
  · push_cast; ring

lemma n77_u2_phi_hasDerivAt {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (n77_u2_phi t) (n77_u2_phid t θ) θ := by
  have hD := n77_u2_D_pos ht θ
  have h := ((n77_u2_D_hasDerivAt t θ).log hD.ne').neg.div_const 2
  convert h using 1
  · funext x; simp [n77_u2_phi]
  · unfold n77_u2_phid; field_simp; ring

lemma n77_u2_phid_abs_le (t θ : ℝ) (ht : t ≠ 0) :
    |n77_u2_phid t θ| ≤ Real.sqrt (1 + t ^ 2) * Real.exp (-t * θ) / Real.sqrt (n77_u2_D t θ) := by
  have hD := n77_u2_D_pos ht θ
  set ρ := Real.exp (-t * θ) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hsq : Real.sqrt (1 + t ^ 2) * ρ / Real.sqrt (n77_u2_D t θ) =
      Real.sqrt ((1 + t ^ 2) * ρ ^ 2 / n77_u2_D t θ) := by
    rw [Real.sqrt_div' _ hD.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
  rw [hsq]
  apply Real.abs_le_sqrt
  unfold n77_u2_phid
  rw [div_pow, div_le_div_iff₀ (by positivity) hD]
  have hDe := n77_u2_D_eq t θ
  rw [← hρ] at hDe
  have key : (ρ * (t * Real.cos θ + Real.sin θ) + t * ρ ^ 2) ^ 2 ≤ (1 + t ^ 2) * ρ ^ 2 *
      n77_u2_D t θ := by
    rw [hDe]
    have : (ρ * (t * Real.cos θ + Real.sin θ) + t * ρ ^ 2) =
        ρ * (t * (Real.cos θ + ρ) + Real.sin θ) := by ring
    rw [this, mul_pow]
    have cs : (t * (Real.cos θ + ρ) + Real.sin θ) ^ 2 ≤
        (1 + t ^ 2) * ((Real.cos θ + ρ) ^ 2 + Real.sin θ ^ 2) := by
      nlinarith [sq_nonneg (t * Real.sin θ - (Real.cos θ + ρ))]
    nlinarith [sq_nonneg ρ]
  nlinarith [key, hD]


lemma n77_u2_int_exp {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∫ x in a..b, Real.exp (-t * x) = (Real.exp (-t * a) - Real.exp (-t * b)) / t := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x ↦ -Real.exp (-t * x) / t) (Real.exp (-t * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x ↦ Real.exp (-t * x)) (Real.exp (-t * x) * (-t)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-t)).exp
    convert h1.neg.div_const t using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ Real.exp (-t * x)).intervalIntegrable _ _)]
  ring

lemma n77_u2_phid_cont {t : ℝ} (ht : t ≠ 0) : Continuous (n77_u2_phid t) := by
  have hD : Continuous (n77_u2_D t) := by unfold n77_u2_D; fun_prop
  have hN : Continuous fun θ ↦ Real.exp (-t * θ) * (t * Real.cos θ + Real.sin θ) +
      t * Real.exp (-t * θ) ^ 2 := by fun_prop
  exact hN.div hD fun θ ↦ (n77_u2_D_pos ht θ).ne'

/-- Total variation of `φ` on `[0, K]`: at most `(√(1+t²)/t)(1 + r₀²/(1 − r₀))`. -/
theorem n77_u2_phid_int_le {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : 0 ≤ K) :
    ∫ x in (0 : ℝ)..K, |n77_u2_phid t x| ≤ Real.sqrt (1 + t ^ 2) / t *
      (1 + Real.exp (-t * (π / 2)) ^ 2 / (1 - Real.exp (-t * (π / 2)))) := by
  have hpi := Real.pi_pos
  set r₀ := Real.exp (-t * (π / 2)) with hr₀
  have hr0 : 0 < r₀ := Real.exp_pos _
  have hr1 : r₀ < 1 := by rw [hr₀]; exact (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero
  set S := Real.sqrt (1 + t ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hia : ∀ c d : ℝ, IntervalIntegrable (fun x ↦ |n77_u2_phid t x|) volume c d := fun c d ↦
    (continuous_abs.comp (n77_u2_phid_cont ht.ne')).intervalIntegrable c d
  have hie : ∀ (C : ℝ) (c d : ℝ), IntervalIntegrable (fun x ↦ C * Real.exp (-t * x)) volume c d :=
    fun C c d ↦ (by fun_prop : Continuous fun x ↦ C * Real.exp (-t * x)).intervalIntegrable c d
  -- bound on `[0, π/2]`
  have hb1 : ∀ x ∈ Icc (0 : ℝ) (π / 2), |n77_u2_phid t x| ≤ S * Real.exp (-t * x) := by
    intro x hx
    have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩
    refine (n77_u2_phid_abs_le t x ht.ne').trans ?_
    have h1 : 1 ≤ Real.sqrt (n77_u2_D t x) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (n77_u2_D_ge_one hc)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hS (Real.exp_pos (-t * x)).le]
  -- bound on `[π/2, ∞)`
  have hb2 : ∀ x ∈ Icc (π / 2) K, |n77_u2_phid t x| ≤ S / (1 - r₀) * Real.exp (-t * x) := by
    intro x hx
    refine (n77_u2_phid_abs_le t x ht.ne').trans ?_
    have hρ : Real.exp (-t * x) ≤ r₀ := by
      rw [hr₀, Real.exp_le_exp]; nlinarith [hx.1]
    have h1 : 1 - r₀ ≤ Real.sqrt (n77_u2_D t x) := by
      have := Real.sqrt_le_sqrt (n77_u2_D_ge_one_sub t x)
      rw [Real.sqrt_sq (by linarith)] at this
      linarith
    rw [show S / (1 - r₀) * Real.exp (-t * x) = S * Real.exp (-t * x) / (1 - r₀) by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hS (Real.exp_pos _).le) (by linarith) h1
  rcases le_or_gt K (π / 2) with hKp | hKp
  · have h := intervalIntegral.integral_mono_on hK (hia 0 K) (hie S 0 K)
      fun x hx ↦ hb1 x ⟨hx.1, hx.2.trans hKp⟩
    rw [intervalIntegral.integral_const_mul, n77_u2_int_exp ht] at h
    refine h.trans ?_
    have : 0 ≤ r₀ ^ 2 / (1 - r₀) := div_nonneg (sq_nonneg _) (by linarith)
    have he := Real.exp_pos (-t * K)
    simp only [mul_zero, Real.exp_zero] at h ⊢
    rw [mul_div_assoc', div_le_iff₀ ht, div_mul_eq_mul_div, div_mul_cancel₀ _ ht.ne']
    nlinarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hia 0 (π / 2)) (hia (π / 2) K)]
    have h1 := intervalIntegral.integral_mono_on (by positivity) (hia 0 (π / 2)) (hie S 0 (π / 2))
      fun x hx ↦ hb1 x hx
    have h2 := intervalIntegral.integral_mono_on hKp.le (hia (π / 2) K)
      (hie (S / (1 - r₀)) (π / 2) K) fun x hx ↦ hb2 x hx
    rw [intervalIntegral.integral_const_mul, n77_u2_int_exp ht] at h1 h2
    simp only [mul_zero, Real.exp_zero] at h1
    have he := Real.exp_pos (-t * K)
    have e : S / t * (1 + r₀ ^ 2 / (1 - r₀)) = S * ((1 - r₀) / t) +
        S / (1 - r₀) * ((r₀ - 0) / t) := by
      field_simp [show 1 - r₀ ≠ 0 by linarith]; ring
    rw [e]
    have h3 : S / (1 - r₀) * ((r₀ - Real.exp (-t * K)) / t) ≤ S / (1 - r₀) * ((r₀ - 0) / t) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hS (by linarith))
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    linarith

lemma n77_u2_phi_nonpos {t θ : ℝ} (hc : 0 ≤ Real.cos θ) : n77_u2_phi t θ ≤ 0 := by
  unfold n77_u2_phi
  have := Real.log_nonneg (n77_u2_D_ge_one (t := t) hc)
  linarith

lemma n77_u2_phi_le_log_sin {t θ : ℝ} (hs : Real.sin θ ≠ 0) :
    n77_u2_phi t θ ≤ -Real.log |Real.sin θ| := by
  unfold n77_u2_phi
  have h1 : 0 < Real.sin θ ^ 2 := by positivity
  have := Real.log_le_log h1 (n77_u2_D_ge_sin t θ)
  rw [show Real.sin θ ^ 2 = |Real.sin θ| ^ 2 by rw [sq_abs], Real.log_pow] at this
  push_cast at this
  linarith

lemma n77_u2_phi_le_M {t θ : ℝ} (ht : 0 < t) (hθ : π / 2 ≤ θ) :
    n77_u2_phi t θ ≤ -Real.log (1 - Real.exp (-t * (π / 2))) := by
  have hpi := Real.pi_pos
  have hρ : Real.exp (-t * θ) ≤ Real.exp (-t * (π / 2)) := by
    rw [Real.exp_le_exp]; nlinarith
  have hr1 : Real.exp (-t * (π / 2)) < 1 :=
    (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero
  have h1 : 0 < 1 - Real.exp (-t * (π / 2)) := by linarith
  have h2 : (1 - Real.exp (-t * (π / 2))) ^ 2 ≤ n77_u2_D t θ := by
    refine le_trans ?_ (n77_u2_D_ge_one_sub t θ)
    have := Real.exp_pos (-t * θ)
    nlinarith
  unfold n77_u2_phi
  have := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at this
  push_cast at this
  linarith

lemma n77_u2_norm_sq (r θ : ℝ) :
    ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 = 1 + 2 * r * Real.cos θ + r ^ 2 := by
  rw [Complex.sq_norm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.one_im,
    Complex.mul_im]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma n77_u2_phi_le_J {t θ : ℝ} (ht : 0 < t) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) :
    n77_u2_phi t θ ≤
      -Real.log ‖1 + ((Real.exp (-t * (π / 2)) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  set r₀ := Real.exp (-t * (π / 2))
  have hr0 : 0 < r₀ := Real.exp_pos _
  have hρ : r₀ ≤ Real.exp (-t * θ) := by rw [Real.exp_le_exp]; nlinarith
  have hn : 0 < ‖1 + (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ := by
    have h := n77_u2_norm_sq r₀ θ
    have : 0 < ‖1 + (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 := by rw [h]; nlinarith
    by_contra hcn
    have : ‖1 + (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ = 0 := le_antisymm (not_lt.1 hcn)
      (norm_nonneg _)
    have h := n77_u2_norm_sq r₀ θ
    rw [this] at h
    norm_num at h
    nlinarith [mul_nonneg hr0.le hc]
  have hle : ‖1 + (r₀ : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 ≤ n77_u2_D t θ := by
    rw [n77_u2_norm_sq]; unfold n77_u2_D; nlinarith
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at this
  unfold n77_u2_phi
  push_cast at this
  linarith


/-- `L(a) − L(b) ≤ a − b` and `L` increasing, for `L(r) = r − r³/9`. -/
lemma n77_u2_L_lip {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (a - a ^ 3 / 9) - (b - b ^ 3 / 9) ≤ a - b := by
  nlinarith [pow_le_pow_left₀ hb hab 3]

lemma n77_u2_L_mono {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) :
    b - b ^ 3 / 9 ≤ a - a ^ 3 / 9 := by
  have h : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h)]

/-- For `t ≥ π/18`, with `r₀ = e^{−tπ/2}`: `r₀ ≥ e^{−π²/36} − (π/2)(t − π/18)` and the two
numerical inequalities `h₁ ≤ 0`, `h₂ ≤ 0` of the text, and `−log(1 − r₀) ≤ 2.7πt`. -/
lemma n77_u2_num_main {t : ℝ} (ht : π / 18 ≤ t) :
    -(Real.exp (-t * (π / 2)) - Real.exp (-t * (π / 2)) ^ 3 / 9) + π / 2 * Real.log 2 ≤
      9 / 10 * t * (π / 2) ^ 2 ∧
    -(Real.exp (-t * (π / 2)) - Real.exp (-t * (π / 2)) ^ 3 / 9) + π * Real.log 2 ≤
      9 / 10 * t * π ^ 2 ∧
    -Real.log (1 - Real.exp (-t * (π / 2))) ≤ 27 / 10 * π * t := by
  have hpi := Real.pi_gt_d6
  have hpi0 := Real.pi_lt_d6
  have hl2 := Real.log_two_lt_d9
  set R1 := Real.exp (-(π / 18) * (π / 2)) with hR1
  set r₀ := Real.exp (-t * (π / 2)) with hr₀
  have hR1g := n77_u2_R1_ge
  have hr0 : 0 < r₀ := Real.exp_pos _
  have hrR : r₀ ≤ R1 := by rw [hr₀, hR1, Real.exp_le_exp]; nlinarith
  have hR11 : R1 ≤ 1 := by
    rw [hR1]; exact (Real.exp_le_exp.2 (by nlinarith)).trans_eq Real.exp_zero
  -- Lipschitz: `R1 − r₀ ≤ (π/2)(t − π/18)`
  have hlip : R1 - r₀ ≤ π / 2 * (t - π / 18) := by
    have e : r₀ = R1 * Real.exp (-(π / 2 * (t - π / 18))) := by
      rw [hr₀, hR1, ← Real.exp_add]; ring_nf
    have h1 := Real.add_one_le_exp (-(π / 2 * (t - π / 18)))
    have h2 : R1 * (1 - Real.exp (-(π / 2 * (t - π / 18)))) ≤ 1 * (π / 2 * (t - π / 18)) := by
      apply mul_le_mul hR11 (by linarith) _ (by norm_num)
      have : Real.exp (-(π / 2 * (t - π / 18))) ≤ 1 :=
        (Real.exp_le_exp.2 (by nlinarith)).trans_eq Real.exp_zero
      linarith
    rw [e]; linarith
  have hLR1 : (0.70799 : ℝ) ≤ R1 - R1 ^ 3 / 9 := by
    have := n77_u2_L_mono (b := 0.756) (by norm_num) hR1g hR11
    linarith [show (0.70799 : ℝ) ≤ 0.756 - 0.756 ^ 3 / 9 by norm_num]
  have hL := n77_u2_L_lip hr0.le hrR
  have hp3 : π ^ 3 ≥ 3.141592 ^ 3 := pow_le_pow_left₀ (by norm_num) hpi.le 3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · -- `1 − r₀ ≥ e^{−2.7πt}`
    have hC := n77_u2_numC
    have hE : Real.exp (-(27 / 10 * π * t)) ≤ Real.exp (-(27 / 10 * π * (π / 18))) := by
      rw [Real.exp_le_exp]; nlinarith
    have h1 : Real.exp (-(27 / 10 * π * t)) ≤ 1 - r₀ := by linarith
    have := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at this
    linarith

lemma n77_u2_phi_cont {t : ℝ} (ht : t ≠ 0) : Continuous (n77_u2_phi t) :=
  continuous_iff_continuousAt.2 fun x ↦ (n77_u2_phi_hasDerivAt ht x).continuousAt

/-- `∫_{π/2}^{π} max(φ, 0) ≤ (π/2) log 2` and the same on `[π, 3π/2]`. -/
lemma n77_u2_phi_pos_int {t : ℝ} (ht : t ≠ 0) :
    ∫ x in (π / 2)..π, max (n77_u2_phi t x) 0 ≤ π / 2 * Real.log 2 ∧
    ∫ x in π..(3 * π / 2), max (n77_u2_phi t x) 0 ≤ π / 2 * Real.log 2 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun x ↦ max (n77_u2_phi t x) 0 := (n77_u2_phi_cont ht).max continuous_const
  have hpt : ∀ x, Real.sin x ≠ 0 → max (n77_u2_phi t x) 0 ≤ -Real.log (Real.sin x) := by
    intro x hx
    have h1 := n77_u2_phi_le_log_sin (t := t) hx
    rw [Real.log_abs] at h1
    have h2 : Real.log (Real.sin x) ≤ 0 := by
      rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) (Real.abs_sin_le_one x)
    exact max_le h1 (by linarith)
  have hli : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ -Real.log (Real.sin x)) volume a b :=
    fun a b ↦ (intervalIntegrable_log_sin (a := a) (b := b)).neg
  constructor
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := π / 2) (b := π)
      (by linarith) (hc.intervalIntegrable _ _) (hli _ _) fun x hx ↦ hpt x
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) hx.2).ne'
    rw [intervalIntegral.integral_neg, integral_log_sin_pi_div_two_pi] at h
    linarith
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := π)
      (b := 3 * π / 2) (by linarith) (hc.intervalIntegrable _ _) (hli _ _) fun x hx ↦ hpt x (by
        have e : Real.sin x = -Real.sin (x - π) := by rw [Real.sin_sub_pi]; ring
        rw [e]
        exact neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
          (by linarith [hx.2])).ne')
    rw [intervalIntegral.integral_neg, integral_log_sin_pi_three_pi_div_two] at h
    linarith

/-- **The integral bound** `∫_0^T φ ≤ (9/10)tT²` for `t ≥ π/18`, `T ≥ 0`. -/
theorem n77_u2_Psi_le {t : ℝ} (ht : π / 18 ≤ t) {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in (0 : ℝ)..T, n77_u2_phi t x ≤ 9 / 10 * t * T ^ 2 := by
  have hpi := Real.pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hc := n77_u2_phi_cont ht0.ne'
  have hi : ∀ a b : ℝ, IntervalIntegrable (n77_u2_phi t) volume a b :=
    fun a b ↦ hc.intervalIntegrable a b
  have hcp : Continuous fun x ↦ max (n77_u2_phi t x) 0 := hc.max continuous_const
  have hip : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ max (n77_u2_phi t x) 0) volume a b :=
    fun a b ↦ hcp.intervalIntegrable a b
  obtain ⟨hA, hB, hC⟩ := n77_u2_num_main ht
  obtain ⟨hP1, hP2⟩ := n77_u2_phi_pos_int ht0.ne'
  set r₀ := Real.exp (-t * (π / 2)) with hr₀
  have hr0 : 0 < r₀ := Real.exp_pos _
  have hr1 : r₀ < 1 := (Real.exp_lt_exp.2 (by nlinarith)).trans_eq Real.exp_zero
  -- `Ψ(T) ≤ 0` for `T ≤ π/2`
  have hle0 : ∀ T, 0 ≤ T → T ≤ π / 2 → ∫ x in (0 : ℝ)..T, n77_u2_phi t x ≤ 0 := by
    intro T h0 h1
    have := intervalIntegral.integral_mono_on h0 (hi 0 T) (intervalIntegrable_const (c := (0 : ℝ)))
      fun x hx ↦ n77_u2_phi_nonpos (t := t) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1],
        hx.2.trans h1⟩)
    simpa using this
  -- `Ψ(π/2) ≤ −(r₀ − r₀³/9)`
  have hhalf : ∫ x in (0 : ℝ)..(π / 2), n77_u2_phi t x ≤ -(r₀ - r₀ ^ 3 / 9) := by
    have hJ := integral_log_norm_one_add_exp_ge hr0.le hr1
    have hcont : Continuous fun x : ℝ ↦
        -Real.log ‖1 + ((r₀ : ℝ) : ℂ) * Complex.exp (x * Complex.I)‖ := by
      apply Continuous.neg
      apply Continuous.log (by fun_prop)
      intro x h
      have h4 := n77_u2_norm_sq r₀ x
      rw [h] at h4
      have h2 : (1 - r₀) ^ 2 ≤ 1 + 2 * r₀ * Real.cos x + r₀ ^ 2 := by
        have := Real.neg_one_le_cos x; nlinarith
      have h5 : 0 < 1 - r₀ := by linarith
      have h3 : 0 < (1 - r₀) ^ 2 := by positivity
      norm_num at h4; linarith
    have h := intervalIntegral.integral_mono_on (by positivity) (hi 0 (π / 2))
      (hcont.intervalIntegrable _ _) fun x hx ↦ n77_u2_phi_le_J ht0 hx.1 hx.2
    rw [intervalIntegral.integral_neg] at h
    linarith
  -- `∫_{π/2}^T φ ≤ ∫_{π/2}^T φ⁺`
  have hpos : ∀ a b, a ≤ b → ∫ x in a..b, n77_u2_phi t x ≤ ∫ x in a..b, max (n77_u2_phi t x) 0 :=
    fun a b hab ↦ intervalIntegral.integral_mono_on hab (hi a b) (hip a b)
      fun x _ ↦ le_max_left _ _
  have hmono : ∀ a b c, a ≤ b → b ≤ c →
      ∫ x in a..b, max (n77_u2_phi t x) 0 ≤ ∫ x in a..c, max (n77_u2_phi t x) 0 :=
    fun a b c hab hbc ↦ intervalIntegral.integral_mono_interval le_rfl hab hbc
      (Eventually.of_forall fun x ↦ le_max_right _ _) (hip a c)
  have hsplit : ∀ T, ∫ x in (0 : ℝ)..T, n77_u2_phi t x =
      (∫ x in (0 : ℝ)..(π / 2), n77_u2_phi t x) + ∫ x in (π / 2)..T, n77_u2_phi t x :=
    fun T ↦ (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  -- the value range up to `3π/2`
  have hupto : ∀ T, π / 2 ≤ T → T ≤ 3 * π / 2 →
      ∫ x in (0 : ℝ)..T, n77_u2_phi t x ≤ -(r₀ - r₀ ^ 3 / 9) + π / 2 * Real.log 2 +
        (if π ≤ T then π / 2 * Real.log 2 else 0) := by
    intro T h1 h2
    rw [hsplit T]
    have := hpos (π / 2) T h1
    split_ifs with hT
    · have e := intervalIntegral.integral_add_adjacent_intervals (hip (π / 2) π) (hip π T)
      have h3 := hmono π T (3 * π / 2) hT h2
      linarith
    · have h3 := hmono (π / 2) T π h1 (not_le.1 hT).le
      linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt T (π / 2) with h1 | h1
  · exact (hle0 T hT h1).trans (by positivity)
  rcases le_or_gt T (3 * π / 2) with h2 | h2
  · have := hupto T h1.le h2
    split_ifs at this with h3
    · have : π ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hpi.le h3 2
      nlinarith
    · have : (π / 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
      nlinarith
  · have h3 := hupto (3 * π / 2) (by linarith) le_rfl
    simp only [show π ≤ 3 * π / 2 by linarith, ite_true] at h3
    have e := intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 * π / 2)) (hi (3 * π / 2) T)
    have h4 : ∫ x in (3 * π / 2)..T, n77_u2_phi t x ≤ (-Real.log (1 - r₀)) * (T - 3 * π / 2) := by
      have := intervalIntegral.integral_mono_on h2.le (hi _ _)
        (intervalIntegrable_const (c := -Real.log (1 - r₀))) fun x hx ↦
          n77_u2_phi_le_M ht0 (by linarith [hx.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ T - 3 * π / 2)
    rw [← e]
    nlinarith [mul_nonneg ht0.le (sq_nonneg (T - 3 * π / 2)), mul_nonneg ht0.le (sq_nonneg π)]

end MockTheta.N77
