module

public import QSeries.Analytic.LaplaceAllOrdersGauss
public import QSeries.Analytic.LaplaceMonomial
import Mathlib.Tactic

/-!
# Gaussian moments on the half line with a complex parameter, and Gevrey bounds

For `Re b > 0`:

* `∫₀^∞ t^{2n}e^{−bt²} dt = (2n − 1)!!/(2b)^n·(π/b)^{1/2}/2` (`ghm_even`, half of the full-line
  moment `lao_moment_even`);
* `∫₀^∞ t^{2n+1}e^{−bt²} dt = n!/(2b^{n+1})` (`ghm_odd`, substitution `u = t²` in
  `integral_pow_mul_cexp_neg_Ioi`);
* for real `X > 0`: `∫₀^∞ t^{2N}e^{−Xt²} dt ≤ N!/(X^N√X)` (`ghm_real_le`) and, for `m ≤ 2N`,
  `∫₁^∞ t^me^{−Xt²} dt ≤ N!/(X^N√X)` (`ghm_tail_le`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

lemma ghm_integrableOn {b : ℂ} (hb : 0 < b.re) (k : ℕ) (s : Set ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * cexp (-b * t ^ 2)) s :=
  (lao_integrable_pow_cexp hb k).integrableOn

/-- Half-line even moments. -/
theorem ghm_even {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n) * cexp (-b * t ^ 2) =
      ((2 * n - 1).doubleFactorial : ℂ) / (2 * b) ^ n * (π / b) ^ (1 / 2 : ℂ) / 2 := by
  set f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (2 * n) * cexp (-b * t ^ 2)
  have full := lao_moment_even hb n
  have h_eq : ∫ x : ℝ in Iic 0, f x = ∫ x : ℝ in Ioi 0, f x := by
    rw [show (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f (-x) by
      simp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [f]; push_cast; rw [neg_pow, pow_mul]; simp
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi (lao_integrable_pow_cexp hb _),
    compl_Ioi] at full
  change (∫ x in Ioi 0, f x) + (∫ x in Iic 0, f x) = _ at full
  rw [h_eq, ← mul_two] at full
  rw [eq_div_iff two_ne_zero]
  exact full

/-- Half-line odd moments. -/
theorem ghm_odd {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * n + 1) * cexp (-b * t ^ 2) =
      n.factorial / (2 * b ^ (n + 1)) := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ ↦ (y : ℂ) ^ n * cexp (-b * y)) (p := 2)
    two_ne_zero
  rw [integral_pow_mul_cexp_neg_Ioi hb n] at h
  have e : ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      (((x ^ (2 : ℝ) : ℝ) : ℂ) ^ n * cexp (-b * ((x ^ (2 : ℝ) : ℝ) : ℂ))) =
      ∫ x in Ioi (0 : ℝ), 2 * ((x : ℂ) ^ (2 * n + 1) * cexp (-b * x ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, abs_two,
      Complex.real_smul]
    push_cast
    ring
  rw [e, integral_const_mul] at h
  have hb0 : b ^ (n + 1) ≠ 0 := pow_ne_zero _ fun h0 ↦ by simp [h0] at hb
  rw [eq_div_iff (mul_ne_zero two_ne_zero hb0)]
  rw [eq_div_iff hb0] at h
  linear_combination h

lemma ghm_df_le (N : ℕ) : (2 * N - 1).doubleFactorial ≤ 2 ^ N * N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [lao_df_succ, pow_succ, Nat.factorial_succ]
    calc (2 * N + 1) * (2 * N - 1).doubleFactorial ≤ (2 * (N + 1)) * (2 ^ N * N.factorial) :=
          Nat.mul_le_mul (by omega) ih
      _ = 2 ^ N * 2 * ((N + 1) * N.factorial) := by ring

lemma ghm_real_integrableOn {X : ℝ} (hX : 0 < X) (k : ℕ) (s : Set ℝ) :
    IntegrableOn (fun t : ℝ ↦ |t| ^ k * Real.exp (-X * t ^ 2)) s := by
  have h := (lao_integrable_pow_cexp (b := (X : ℂ)) (by simpa using hX) k).norm
  refine (h.congr (ae_of_all _ fun t ↦ ?_)).integrableOn
  simp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  congr 2
  rw [show (-(X : ℂ) * (t : ℂ) ^ 2) = ((-X * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- `∫₀^∞ t^{2N}e^{−Xt²} dt ≤ N!/(X^N√X)`. -/
theorem ghm_real_le {X : ℝ} (hX : 0 < X) (N : ℕ) :
    ∫ t in Ioi (0 : ℝ), |t| ^ (2 * N) * Real.exp (-X * t ^ 2) ≤
      N.factorial / (X ^ N * √X) := by
  have hc := ghm_even (b := (X : ℂ)) (by simpa using hX) N
  have e1 : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (2 * N) * cexp (-(X : ℂ) * t ^ 2) =
      ((∫ t in Ioi (0 : ℝ), |t| ^ (2 * N) * Real.exp (-X * t ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [abs_of_pos (mem_Ioi.1 ht)]
    push_cast
    ring_nf
  have e2 : ((π : ℂ) / X) ^ (1 / 2 : ℂ) = ((√(π / X) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← ofReal_div, ofReal_cpow (by positivity)]
    push_cast; ring_nf
  rw [e1, e2] at hc
  have hv : ∫ t in Ioi (0 : ℝ), |t| ^ (2 * N) * Real.exp (-X * t ^ 2) =
      (2 * N - 1).doubleFactorial / (2 * X) ^ N * √(π / X) / 2 := by
    exact_mod_cast hc
  rw [hv]
  have hdf : ((2 * N - 1).doubleFactorial : ℝ) ≤ 2 ^ N * N.factorial := by
    exact_mod_cast ghm_df_le N
  have hpi : √(π / X) / 2 ≤ 1 / √X := by
    rw [Real.sqrt_div' _ hX.le, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.sqrt_le_sqrt Real.pi_le_four
    rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at this
    nlinarith [Real.sqrt_nonneg X, Real.sqrt_pos.2 hX]
  calc (2 * N - 1).doubleFactorial / (2 * X) ^ N * √(π / X) / 2
      = (2 * N - 1).doubleFactorial / (2 * X) ^ N * (√(π / X) / 2) := by ring
    _ ≤ (2 ^ N * N.factorial) / (2 * X) ^ N * (1 / √X) := by gcongr
    _ = N.factorial / (X ^ N * √X) := by
        rw [mul_pow]; field_simp

/-- `∫₁^∞ t^me^{−Xt²} dt ≤ N!/(X^N√X)` for `m ≤ 2N`. -/
theorem ghm_tail_le {X : ℝ} (hX : 0 < X) {m N : ℕ} (hm : m ≤ 2 * N) :
    ∫ t in Ioi (1 : ℝ), |t| ^ m * Real.exp (-X * t ^ 2) ≤ N.factorial / (X ^ N * √X) := by
  refine le_trans ?_ (ghm_real_le hX N)
  calc ∫ t in Ioi (1 : ℝ), |t| ^ m * Real.exp (-X * t ^ 2)
      ≤ ∫ t in Ioi (1 : ℝ), |t| ^ (2 * N) * Real.exp (-X * t ^ 2) := by
        refine setIntegral_mono_on (ghm_real_integrableOn hX m _) (ghm_real_integrableOn hX _ _)
          measurableSet_Ioi fun t ht ↦ ?_
        have h1 : 1 ≤ |t| := by rw [abs_of_pos (lt_trans one_pos ht)]; exact (mem_Ioi.1 ht).le
        gcongr
    _ ≤ ∫ t in Ioi (0 : ℝ), |t| ^ (2 * N) * Real.exp (-X * t ^ 2) := by
        refine setIntegral_mono_set (ghm_real_integrableOn hX _ _)
          (ae_of_all _ fun t ↦ by positivity) (ae_of_all _ ?_)
        intro t ht
        exact lt_trans one_pos ht

end QSeries.Analytic
