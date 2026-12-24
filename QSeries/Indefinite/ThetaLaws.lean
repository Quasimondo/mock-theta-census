module

public import QSeries.Indefinite.ShadowCancel
public import QSeries.Modular.ThetaGauss
import Mathlib.Tactic

/-!
# Möbius laws of `θ₃(τ/2)`, `θ₃((τ + 1)/2)` and `θ₄(τ)`

With `θ(τ) = Σ_n e^{πin²τ}` (Mathlib's `jacobiTheta`) we have `θ₃(τ) = θ(2τ)` and
`θ₄(τ) = θ(2τ + 1)` (`th3_eq_jacobiTheta`, `th4_eq_jacobiTheta`); both are nonzero on `ℍ`.
From `QSeries.Modular.jacobiTheta_moebius` (`θ(γτ) = (−i(cτ + d)/c)^{1/2} g(a, c) θ(τ)` for
`b, c` even, `c > 0`) we get, with `s(τ) = (−i(cτ + d)/c)^{1/2}` and `γτ = (aτ + b)/(cτ + d)`:

* `th3_half_moebius`: `θ₃(γτ/2) = s(τ) g(a, c) θ₃(τ/2)` (`b, c` even);
* `th3_half1_moebius`: `θ₃((γτ + 1)/2) = s(τ) g(a + c, c) θ₃((τ + 1)/2)`
  (`c` and `b + d − a − c` even);
* `th4_moebius`: `θ₄(γτ) = √2 s(τ) g(a + c/2, c/2) θ₄(τ)` (`4 ∣ c`, `2b + d − a − c/2` even).
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Modular

namespace QSeries.Indefinite

theorem th3_eq_jacobiTheta (τ : ℂ) : th3 τ = jacobiTheta (2 * τ) := by
  rw [th3, jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  rw [th3Term]; congr 1; ring

theorem th4_eq_jacobiTheta (τ : ℂ) : th4 τ = jacobiTheta (2 * τ + 1) := by
  rw [th4, jacobiTheta]
  refine tsum_congr fun k ↦ ?_
  rw [th4Term]
  have e : π * I * (k : ℂ) ^ 2 * (2 * τ + 1) =
      2 * π * I * τ * (k : ℂ) ^ 2 + (k ^ 2 : ℤ) * (π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]
  congr 1
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow, (Int.even_pow.2 ⟨hk, two_ne_zero⟩).neg_one_zpow]
  · rw [hk.neg_one_zpow, (hk.pow).neg_one_zpow]

theorem jacobiTheta_ne_zero' {z : ℂ} (hz : 0 < z.im) : jacobiTheta z ≠ 0 :=
  jacobiTheta_ne_zero ⟨z, hz⟩

theorem th3_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : th3 τ ≠ 0 := by
  rw [th3_eq_jacobiTheta]; exact jacobiTheta_ne_zero' (by simpa using hτ)

theorem th4_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : th4 τ ≠ 0 := by
  rw [th4_eq_jacobiTheta]; exact jacobiTheta_ne_zero' (by simpa using hτ)

/-- `(2z)^{1/2} = √2·z^{1/2}`. -/
theorem cpow_half_two_mul {z : ℂ} (hz : z ≠ 0) :
    (2 * z) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
  have h2 : (2 * z) ≠ 0 := mul_ne_zero two_ne_zero hz
  rw [cpow_def_of_ne_zero h2, cpow_def_of_ne_zero hz,
    show (2 : ℂ) * z = ((2 : ℝ) : ℂ) * z by norm_num, log_ofReal_mul two_pos hz, add_mul,
    Complex.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num), cpow_def_of_ne_zero (by norm_num),
    ← ofReal_log (by norm_num)]
  push_cast
  ring_nf

/-- `θ₃(γτ/2) = s(τ) g(a, c) θ₃(τ/2)` for `b, c` even. -/
theorem th3_half_moebius {a b d : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hCe : Even (C : ℤ)) (hbe : Even b) {τ : ℂ} (hτ : 0 < τ.im) :
    th3 ((a * τ + b) / (C * τ + d) / 2) =
      (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ) * gaussQ a C * th3 (τ / 2) := by
  rw [th3_eq_jacobiTheta, th3_eq_jacobiTheta, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero, jacobiTheta_moebius hdet hC hCe hbe hτ]

/-- `θ₃((γτ + 1)/2) = s(τ) g(a + c, c) θ₃((τ + 1)/2)` for `c`, `b + d − a − c` even. -/
theorem th3_half1_moebius {a b d : ℤ} {C : ℕ} (hdet : a * d - b * C = 1) (hC : 0 < C)
    (hCe : Even (C : ℤ)) (hbe : Even (b + d - a - C)) {τ : ℂ} (hτ : 0 < τ.im) :
    th3 (((a * τ + b) / (C * τ + d) + 1) / 2) =
      (-I * ((C * τ + d) / C)) ^ (1 / 2 : ℂ) * gaussQ (a + C) C * th3 ((τ + 1) / 2) := by
  have hden : (C : ℂ) * τ + d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [add_im, mul_im, natCast_re, natCast_im, zero_mul, add_zero, intCast_im, zero_im,
      mul_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h1 | h1
    · exact hC.ne' (by exact_mod_cast h1)
    · linarith
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  have hdet' : (a + C) * (d - C) - (b + d - a - C) * C = 1 := by linear_combination hdet
  have h := jacobiTheta_moebius hdet' hC hCe hbe hτ1
  rw [th3_eq_jacobiTheta, th3_eq_jacobiTheta, mul_div_cancel₀ _ two_ne_zero,
    mul_div_cancel₀ _ two_ne_zero]
  have e1 : (a * τ + b) / (C * τ + d) + 1 =
      (((a + C : ℤ) : ℂ) * (τ + 1) + ((b + d - a - C : ℤ) : ℂ)) /
        (C * (τ + 1) + ((d - C : ℤ) : ℂ)) := by
    have hden' : (C : ℂ) * (τ + 1) + ((d - C : ℤ) : ℂ) = C * τ + d := by push_cast; ring
    rw [hden', div_add_one hden]
    congr 1; push_cast; ring
  have e2 : (C : ℂ) * (τ + 1) + ((d - C : ℤ) : ℂ) = C * τ + d := by push_cast; ring
  rw [e1, h, e2]

/-- `θ₄(γτ) = √2 s(τ) g(a + c/2, c/2) θ₄(τ)` for `c = 2C'`, `C'` even,
`2b + d − a − C'` even. -/
theorem th4_moebius {a b d : ℤ} {C' : ℕ} (hdet : a * d - b * (2 * C') = 1) (hC : 0 < C')
    (hCe : Even (C' : ℤ)) (hbe : Even (2 * b + d - a - C')) {τ : ℂ} (hτ : 0 < τ.im) :
    th4 ((a * τ + b) / ((2 * C' : ℕ) * τ + d)) =
      ((√2 : ℝ) : ℂ) * (-I * (((2 * C' : ℕ) * τ + d) / (2 * C' : ℕ))) ^ (1 / 2 : ℂ) *
        gaussQ (a + C') C' * th4 τ := by
  have hden : ((2 * C' : ℕ) : ℂ) * τ + d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Nat.cast_mul, Nat.cast_ofNat, add_im, mul_im, mul_re, re_ofNat, natCast_re,
      im_ofNat, natCast_im, mul_zero, sub_zero, zero_mul, add_zero, intCast_im, zero_im,
      mul_eq_zero, OfNat.ofNat_ne_zero, Nat.cast_eq_zero, false_or] at this
    rcases this with h1 | h1
    · exact hC.ne' (by exact_mod_cast h1)
    · linarith
  have hw : 0 < (2 * τ + 1).im := by simp; linarith
  have hdet' : (a + C') * (d - C') - (2 * b + d - a - C') * C' = 1 := by
    linear_combination hdet
  have h := jacobiTheta_moebius hdet' hC hCe hbe hw
  rw [th4_eq_jacobiTheta, th4_eq_jacobiTheta]
  have e1 : 2 * ((a * τ + b) / ((2 * C' : ℕ) * τ + d)) + 1 =
      (((a + C' : ℤ) : ℂ) * (2 * τ + 1) + ((2 * b + d - a - C' : ℤ) : ℂ)) /
        (C' * (2 * τ + 1) + ((d - C' : ℤ) : ℂ)) := by
    have hden' : (C' : ℂ) * (2 * τ + 1) + ((d - C' : ℤ) : ℂ) = ((2 * C' : ℕ) : ℂ) * τ + d := by
      push_cast; ring
    rw [hden', mul_div_assoc', div_add_one hden]
    congr 1; push_cast; ring
  have e2 : (C' : ℂ) * (2 * τ + 1) + ((d - C' : ℤ) : ℂ) = ((2 * C' : ℕ) : ℂ) * τ + d := by
    push_cast; ring
  rw [e1, h, e2]
  have hC0 : (C' : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have e3 : -I * ((((2 * C' : ℕ) : ℂ) * τ + d) / (C' : ℂ)) =
      2 * (-I * ((((2 * C' : ℕ) : ℂ) * τ + d) / ((2 * C' : ℕ) : ℂ))) := by
    push_cast; field_simp
  rw [e3, cpow_half_two_mul (mul_ne_zero (neg_ne_zero.2 I_ne_zero)
    (div_ne_zero hden (by push_cast; exact mul_ne_zero two_ne_zero hC0)))]

end QSeries.Indefinite
