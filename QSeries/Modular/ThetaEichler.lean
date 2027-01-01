module

public import QSeries.Modular.EichlerPeriod
public import QSeries.Modular.ThetaOddChar
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-!
# Theta series of weight 3/2: holomorphy and the termwise Eichler integral

For a bounded sequence `a : ℕ → ℂ` and `M > 0` let `F(z) = Σ_{n ≥ 0} n·a(n)·e^{πin²z/M}`.

* `differentiableOn_theta`: `F` is holomorphic on the upper half-plane;
* `integral_theta_vert`: for `Im τ < 0` and `a(0) = 0`,
  `∫₀^∞ i·(is)^{−1/2}·F(−τ + is) ds = e^{πi/4}·√M·Σ_{n ≥ 0} a(n)·e^{−πin²τ/M}`
  (termwise `Γ(1/2)`-integrals: the Eichler integral of `F` from `−τ` is a theta series of
  weight 1/2).
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology
open scoped Real

noncomputable section

namespace QSeries.Modular

variable {M : ℕ}

theorem norm_theta_term (n : ℕ) (a w : ℂ) :
    ‖(n : ℂ) * a * cexp (π * I * (n : ℂ) ^ 2 * w / M)‖ =
      n * ‖a‖ * Real.exp (-π * (n : ℝ) ^ 2 * w.im / M) := by
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have := norm_cexp_pi_I_sq (n : ℝ) w M
  push_cast at this
  rw [this]

/-- A theta series of weight 3/2 with bounded coefficients is holomorphic on `ℍ`. -/
theorem differentiableOn_theta (hM : 0 < M) {a : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B) :
    DifferentiableOn ℂ (fun z ↦ ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * z / M))
      {z | 0 < z.im} := by
  intro z hz
  have hz' : 0 < z.im := hz
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  set Y := z.im / 2 with hY
  have hY0 : 0 < Y := by positivity
  have hU : IsOpen {w : ℂ | Y < w.im} := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ
      (fun z ↦ ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * z / M))
      {w | Y < w.im} := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ B * ((n : ℝ) ^ 1 * Real.exp (-(π * Y / M) * n)))
      ((Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity)).mul_left B)
      (fun n ↦ (by fun_prop : Differentiable ℂ _).differentiableOn) hU (fun n w hw ↦ ?_)
    have hw' : Y < w.im := hw
    rw [norm_theta_term]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith
    have h2 : -π * (n : ℝ) ^ 2 * w.im / M ≤ -(π * Y / M) * n := by
      rw [div_le_iff₀ hMr]
      have : (n : ℝ) * Y ≤ (n : ℝ) ^ 2 * w.im := by
        have := mul_le_mul h1 hw'.le hY0.le (by positivity)
        linarith
      have := Real.pi_pos
      field_simp
      nlinarith
    calc (n : ℝ) * ‖a n‖ * Real.exp (-π * (n : ℝ) ^ 2 * w.im / M)
        ≤ n * B * Real.exp (-(π * Y / M) * n) := by
          gcongr
          exact ha n
      _ = _ := by ring
  exact ((hd z (show Y < z.im by rw [hY]; linarith)).differentiableAt
    (hU.mem_nhds (show Y < z.im by rw [hY]; linarith))).differentiableWithinAt

/-- `∫₀^∞ s^{−1/2}·e^{−bs} ds = √π·b^{−1/2}`. -/
theorem integral_rpow_neg_half_exp {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-b * s) = √π * b ^ (-(1 / 2 : ℝ)) := by
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2)) one_pos (by norm_num) hb
  simp only [Real.rpow_one] at this
  rw [this, show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show -(-(1 / 2 : ℝ) + 1) / 1 = -(1 / 2) by norm_num]
  ring

theorem integrableOn_rpow_neg_half_exp {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-b * s)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (by norm_num)
    one_pos hb
  simpa only [Real.rpow_one] using this

/-- The kernel of one term: for `n ≥ 1`, `∫₀^∞ s^{−1/2}·e^{−πn²s/M} ds = √M/n`. -/
theorem integral_theta_kernel (hM : 0 < M) {n : ℕ} (hn : 0 < n) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * (n : ℝ) ^ 2 / M) * s) =
      √M / n := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_rpow_neg_half_exp (by positivity)]
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hMr.le,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hnr.le]
  have := Real.sqrt_pos.2 Real.pi_pos
  have := Real.sqrt_pos.2 hMr
  field_simp

theorem cpow_I_mul_neg_half {s : ℝ} (hs : 0 < s) :
    I * (I * (s : ℂ)) ^ (-(1 / 2 : ℂ)) = cexp (π * I / 4) * ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  rw [cpow_neg_half_eq, sqrt_I_mul hs, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  have he : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  have hs' : ((√s : ℝ) : ℂ) ≠ 0 := by simp [(Real.sqrt_pos.2 hs).ne']
  push_cast
  field_simp
  rw [show I * (π : ℂ) / 4 = π * I / 4 by ring, exp_pi_quarter_sq]

/-- **Termwise Eichler integral**: for `Im τ < 0`, bounded `a` with `a(0) = 0`,
`∫₀^∞ i·(is)^{−1/2}·F(−τ + is) ds = e^{πi/4}·√M·Σ a(n)·e^{−πin²τ/M}`. -/
theorem integral_theta_vert (hM : 0 < M) {a : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    (ha0 : a 0 = 0) {τ : ℂ} (hτ : τ.im < 0) :
    ∫ s in Ioi (0 : ℝ), (I * (-τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
      ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-τ + I * s) / M) =
      cexp (π * I / 4) * ((√M : ℝ) : ℂ) *
        ∑' n : ℕ, a n * cexp (-(π * I * (n : ℂ) ^ 2 * τ / M)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  set K : ℕ → ℝ → ℝ := fun n s ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-(π * (n : ℝ) ^ 2 / M) * s)
    with hK
  set A : ℕ → ℂ := fun n ↦
    cexp (π * I / 4) * ((n : ℂ) * a n * cexp (-(π * I * (n : ℂ) ^ 2 * τ / M))) with hA
  set F : ℕ → ℝ → ℂ := fun n s ↦ (I * (-τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
    ((n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-τ + I * s) / M)) with hF
  have hFA : ∀ n, ∀ s : ℝ, 0 < s → F n s = A n * (K n s : ℂ) := by
    intro n s hs
    simp only [hF, hA, hK]
    rw [show -τ + I * s + τ = I * s by ring, cpow_I_mul_neg_half hs]
    have he : cexp (π * I * (n : ℂ) ^ 2 * (-τ + I * s) / M) =
        cexp (-(π * I * (n : ℂ) ^ 2 * τ / M)) *
          ((Real.exp (-(π * (n : ℝ) ^ 2 / M) * s) : ℝ) : ℂ) := by
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      linear_combination (π * (n : ℂ) ^ 2 * s / M) * I_sq
    rw [he]; push_cast; ring
  have hF0 : ∀ s, F 0 s = 0 := fun s ↦ by simp [hF]
  have hA0 : A 0 = 0 := by simp [hA]
  have hKint : ∀ n, 0 < n → IntegrableOn (K n) (Ioi 0) := fun n hn ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact integrableOn_rpow_neg_half_exp (by positivity)
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [show F 0 = fun _ ↦ 0 from funext hF0]; exact integrableOn_zero
    · have h1 : IntegrableOn (fun s ↦ A n * (K n s : ℂ)) (Ioi 0) :=
        (Integrable.ofReal (hKint n h0)).const_mul (A n)
      exact IntegrableOn.congr_fun h1 (fun s hs ↦ (hFA n s hs).symm) measurableSet_Ioi
  have hintF : ∀ n, ∫ s in Ioi (0 : ℝ), F n s = A n * (√M / n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp_rw [hF0, hA0]; simp
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ hFA n s hs), integral_const_mul,
        integral_complex_ofReal, integral_theta_kernel hM h0]
  have hnormF : ∀ n, ∫ s in Ioi (0 : ℝ), ‖F n s‖ = ‖A n‖ * (√M / n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp_rw [hF0, hA0]; simp
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ by
        rw [hFA n s hs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)]),
        integral_const_mul,
        integral_theta_kernel hM h0]
  set r := -π * τ.im / M with hr
  have hr0 : 0 < r := by
    rw [hr]; have := Real.pi_pos
    exact div_pos (by nlinarith) hMr
  have hsum : Summable fun n ↦ ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
    simp_rw [hnormF]
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 0 hr0).mul_left (B * √M)).of_nonneg_of_le
      (fun n ↦ by positivity) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [hA0, norm_zero, zero_mul, CharP.cast_eq_zero, pow_zero, mul_zero,
        Real.exp_zero, mul_one]
      positivity
    · have hn : (0 : ℝ) < n := by exact_mod_cast h0
      have hAn : ‖A n‖ = n * ‖a n‖ * Real.exp (-π * (n : ℝ) ^ 2 * (-τ).im / M) := by
        simp only [hA]
        rw [norm_mul, show cexp (π * I / 4) = cexp (((π / 4 : ℝ) : ℂ) * I) by push_cast; ring_nf,
          Complex.norm_exp_ofReal_mul_I, one_mul, show -(π * I * (n : ℂ) ^ 2 * τ / M) =
            π * I * ((n : ℝ) : ℂ) ^ 2 * (-τ) / M by push_cast; ring, norm_mul, norm_mul,
          Complex.norm_natCast, norm_cexp_pi_I_sq]
      rw [hAn, neg_im]
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith
      have h2 : Real.exp (-π * (n : ℝ) ^ 2 * -τ.im / M) ≤ Real.exp (-r * n) := by
        refine Real.exp_le_exp.2 ?_
        rw [hr, div_le_iff₀ hMr]
        have := Real.pi_pos
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left h1 (by nlinarith : (0 : ℝ) ≤ -τ.im * π)]
      calc (n : ℝ) * ‖a n‖ * Real.exp (-π * (n : ℝ) ^ 2 * -τ.im / M) * (√M / n)
          = ‖a n‖ * √M * Real.exp (-π * (n : ℝ) ^ 2 * -τ.im / M) := by field_simp
        _ ≤ B * √M * Real.exp (-r * n) := by
          gcongr
          exact ha n
        _ = _ := by simp
  have e1 : ∀ s : ℝ, (I * (-τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
      ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-τ + I * s) / M) =
      ∑' n, F n s := fun s ↦ by rw [← tsum_mul_left]
  simp_rw [e1]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hintF]
  rw [← tsum_mul_left]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [hA0, ha0]
  · have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [hA]
    push_cast
    field_simp

end QSeries.Modular
