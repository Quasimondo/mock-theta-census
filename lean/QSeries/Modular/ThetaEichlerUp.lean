module

public import QSeries.Modular.ThetaEichler
public import QSeries.Indefinite.ErfcLaplace
import Mathlib.Tactic

/-!
# The termwise Eichler integral from `−τ̄` (erfc series)

For `Im τ = v > 0`, bounded `a` with `a(0) = 0` and `F(w) = Σ_{n≥1} n·a(n)·e^{πin²w/M}`:

  `∫₀^∞ i·(−τ̄ + is + τ)^{−1/2}·F(−τ̄ + is) ds =
    e^{πi/4}√M·Σ_{n≥0} a(n)·(1 − E(n√(2v/M)))·e^{−πin²τ/M}`

(`integral_theta_vert_up`), the upper-half-plane counterpart of `integral_theta_vert`; termwise it
is `QSeries.Indefinite.integral_exp_div_sqrt_add` (`−τ̄ + is + τ = i(2v + s)`).
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology QSeries.Indefinite
open scoped Real ComplexConjugate

noncomputable section

namespace QSeries.Modular

variable {M : ℕ}

/-- `−τ̄ + is + τ = i(2v + s)`. -/
lemma neg_conj_add_I_mul (τ : ℂ) (s : ℝ) :
    -conj τ + I * s + τ = I * ((2 * τ.im + s : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- **Termwise Eichler integral from `−τ̄`**: for `Im τ > 0`, bounded `a` with `a(0) = 0`,
`∫₀^∞ i(−τ̄ + is + τ)^{−1/2}F(−τ̄ + is) ds = e^{πi/4}√M·Σ a(n)(1 − E(n√(2v)/√M))e^{−πin²τ/M}`. -/
theorem integral_theta_vert_up (hM : 0 < M) {a : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B)
    (ha0 : a 0 = 0) {τ : ℂ} (hτ : 0 < τ.im) :
    ∫ s in Ioi (0 : ℝ), (I * (-conj τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
      ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-conj τ + I * s) / M) =
      cexp (π * I / 4) * ((√M : ℝ) : ℂ) *
        ∑' n : ℕ, a n * ((1 - erfE (n / √M * √(2 * τ.im)) : ℝ) : ℂ) *
          cexp (-(π * I * (n : ℂ) ^ 2 * τ / M)) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 hMr
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  set v := τ.im with hv
  set c : ℕ → ℝ := fun n ↦ n / √M with hc
  have hc2 : ∀ n : ℕ, c n ^ 2 = n ^ 2 / M := fun n ↦ by
    simp only [hc, div_pow, Real.sq_sqrt hMr.le]
  set K : ℕ → ℝ → ℝ := fun n s ↦ rexp (-π * c n ^ 2 * s) / √(2 * v + s) with hK
  set A : ℕ → ℂ := fun n ↦
    cexp (π * I / 4) * ((n : ℂ) * a n * cexp (-(π * I * (n : ℂ) ^ 2 * conj τ / M))) with hA
  set F : ℕ → ℝ → ℂ := fun n s ↦ (I * (-conj τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
    ((n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-conj τ + I * s) / M)) with hF
  have hFA : ∀ n, ∀ s : ℝ, 0 < s → F n s = A n * (K n s : ℂ) := by
    intro n s hs
    have ht : 0 < 2 * v + s := by positivity
    simp only [hF, hA, hK]
    rw [neg_conj_add_I_mul, cpow_I_mul_neg_half ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    have he : cexp (π * I * (n : ℂ) ^ 2 * (-conj τ + I * s) / M) =
        cexp (-(π * I * (n : ℂ) ^ 2 * conj τ / M)) * ((rexp (-π * c n ^ 2 * s) : ℝ) : ℂ) := by
      rw [ofReal_exp, ← Complex.exp_add, hc2]
      congr 1
      push_cast
      linear_combination (π * (n : ℂ) ^ 2 * s / M) * I_sq
    rw [he]; push_cast; ring
  have hF0 : ∀ s, F 0 s = 0 := fun s ↦ by simp [hF]
  have hA0 : A 0 = 0 := by simp [hA]
  have hcpos : ∀ n, 0 < n → 0 < c n := fun n hn ↦ div_pos (by exact_mod_cast hn) hsM
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [show F 0 = fun _ ↦ 0 from funext hF0]; exact integrableOn_zero
    · have h1 : IntegrableOn (fun s ↦ A n * (K n s : ℂ)) (Ioi 0) :=
        (Integrable.ofReal (integrableOn_exp_div_sqrt_add (by positivity) (hcpos n h0))).const_mul
          (A n)
      exact IntegrableOn.congr_fun h1 (fun s hs ↦ (hFA n s hs).symm) measurableSet_Ioi
  have hK0 : ∀ n s, 0 ≤ K n s := fun n s ↦ div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hintK : ∀ n, 0 < n → ∫ s in Ioi (0 : ℝ), K n s =
      rexp (π * c n ^ 2 * (2 * v)) / c n * (1 - erfE (c n * √(2 * v))) := fun n hn ↦
    integral_exp_div_sqrt_add (by positivity) (hcpos n hn)
  have hnormA : ∀ n, ‖A n‖ = n * ‖a n‖ * rexp (-π * n ^ 2 * v / M) := by
    intro n
    simp only [hA]
    rw [norm_mul, show cexp (π * I / 4) = cexp (((π / 4 : ℝ) : ℂ) * I) by push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, pow_two, hv]
    field_simp
  set r := π * v / M with hr
  have hr0 : 0 < r := by positivity
  have hnormF : ∀ n, ∫ s in Ioi (0 : ℝ), ‖F n s‖ ≤ B * √M * rexp (-r * n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp_rw [hF0]; simp; positivity
    have hn : (0 : ℝ) < n := by exact_mod_cast h0
    rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ by
      rw [hFA n s hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK0 n s)]),
      integral_const_mul, hintK n h0, hnormA]
    have hx : 0 ≤ c n * √(2 * v) := by have := hcpos n h0; positivity
    have hE := one_sub_erfE_le hx
    have hsq : (c n * √(2 * v)) ^ 2 = 2 * n ^ 2 * v / M := by
      rw [mul_pow, hc2, Real.sq_sqrt (by positivity)]; ring
    rw [hsq] at hE
    have hE0 : 0 ≤ 1 - erfE (c n * √(2 * v)) := by linarith [erfE_le_one (c n * √(2 * v))]
    have hcn : c n = n / √M := rfl
    calc (n : ℝ) * ‖a n‖ * rexp (-π * n ^ 2 * v / M) *
          (rexp (π * c n ^ 2 * (2 * v)) / c n * (1 - erfE (c n * √(2 * v))))
        ≤ n * B * rexp (-π * n ^ 2 * v / M) *
          (rexp (π * c n ^ 2 * (2 * v)) / c n * rexp (-π * (2 * n ^ 2 * v / M))) := by
          gcongr
          exact ha n
        _ = B * √M * rexp (-π * n ^ 2 * v / M) := by
          rw [hc2, hcn]
          have e : rexp (π * (n ^ 2 / M) * (2 * v)) * rexp (-π * (2 * n ^ 2 * v / M)) = 1 := by
            rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
          have e2 : (n : ℝ) * B * rexp (-π * n ^ 2 * v / M) *
              (rexp (π * (n ^ 2 / M) * (2 * v)) / (n / √M) * rexp (-π * (2 * n ^ 2 * v / M))) =
              B * √M * rexp (-π * n ^ 2 * v / M) *
                (rexp (π * (n ^ 2 / M) * (2 * v)) * rexp (-π * (2 * n ^ 2 * v / M))) := by
            field_simp
          rw [e2, e, mul_one]
        _ ≤ B * √M * rexp (-r * n) := by
          gcongr
          rw [hr]
          have h1 : (n : ℝ) ≤ n ^ 2 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast h0
            nlinarith
          rw [show -(π * v / ↑M) * ↑n = -π * n * v / M by ring]
          apply div_le_div_of_nonneg_right _ hMr.le
          have : 0 ≤ π * v := by positivity
          nlinarith
  have hsum : Summable fun n ↦ ∫ s in Ioi (0 : ℝ), ‖F n s‖ := by
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 0 hr0).mul_left (B * √M)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ (hnormF n).trans_eq ?_
    simp
  have e1 : ∀ s : ℝ, (I * (-conj τ + I * s + τ) ^ (-(1 / 2 : ℂ))) *
      ∑' n : ℕ, (n : ℂ) * a n * cexp (π * I * (n : ℂ) ^ 2 * (-conj τ + I * s) / M) =
      ∑' n, F n s := fun s ↦ by rw [← tsum_mul_left]
  simp_rw [e1]
  rw [← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [hF0, ha0]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ hFA n s hs), integral_const_mul,
    integral_complex_ofReal, hintK n h0]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hsM' : ((√M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsM.ne'
  have hconj : cexp (-(π * I * (n : ℂ) ^ 2 * conj τ / M)) *
      ((rexp (π * (n ^ 2 / M) * (2 * v)) : ℝ) : ℂ) = cexp (-(π * I * (n : ℂ) ^ 2 * τ / M)) := by
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    have hτc : conj τ = τ - 2 * I * v := by
      apply Complex.ext <;> simp [hv]; ring
    rw [hτc]
    push_cast
    linear_combination (2 * π * (n : ℂ) ^ 2 * v / M) * I_sq
  rw [hc2, ← hconj]
  simp only [hA, hc]
  push_cast
  field_simp

end QSeries.Modular
