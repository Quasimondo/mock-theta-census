module

public import MockTheta.N77AD2P409e
public import QSeries.Modular.OddCharHatInv
import Mathlib.Tactic

/-!
# v288 Lemma P409 (3): `g` is a weight-`3/2` unary theta cusp form

For `g(z) = Σ_{n≥1}(−1)ⁿ(n/3)n e^{2πin²z}` (`n77_ad2_g`), with the odd `6`-periodic
coefficient `c(n) = (−1)ⁿ(n/3)` (`n77_ad6_c6`: `c = −1, −1, 1, 1` at `n ≡ 1, 2, 4, 5`):

* `n77_ad6_g_eq`: `g(z) = F_c(12z)` with `F_c(w) = Σ n·c(n)e^{πin²w/6}` (`oddCharTheta 6`);
* `n77_ad6_hat_c6`: `ĉ = −√2·d` with `d(n) = 1, −1` at `n ≡ 1, 5 (mod 6)`, `0` otherwise;
* `n77_ad6_g_T`: `g(z + 1) = g(z)`;
* `n77_ad6_g_fricke`: `g(−1/(144z)) = −√2(−12iz)^{3/2}g^*(z)` with
  `g^*(z) = Σ_{n≥1} n·d(n)e^{2πin²z}` (the `S`-law of `F_c`, `oddCharTheta_S_hat`);
* `n77_ad6_g_cusp`: `|g(z)| ≤ C·e^{−2π Im z}` for `Im z ≥ Y > 0`.
-/

@[expose] public section

open Complex Real
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Modular

/-- `c(n) = (−1)ⁿ(n/3)` on `ℤ`: `−1` at `n ≡ 1, 2`, `1` at `n ≡ 4, 5 (mod 6)`, else `0`. -/
def n77_ad6_c6 (n : ℤ) : ℂ :=
  if n % 6 = 1 ∨ n % 6 = 2 then -1 else if n % 6 = 4 ∨ n % 6 = 5 then 1 else 0

/-- `d(n) = 1` at `n ≡ 1`, `−1` at `n ≡ 5 (mod 6)`, else `0`. -/
def n77_ad6_d6 (n : ℤ) : ℂ := if n % 6 = 1 then 1 else if n % 6 = 5 then -1 else 0

/-- `g^*(z) = Σ_{n≥1} n·d(n)e^{2πin²z}`. -/
def n77_ad6_gstar (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) * n77_ad6_d6 n * cexp (2 * π * I * (n : ℂ) ^ 2 * z)

lemma n77_ad6_c6_periodic : Function.Periodic n77_ad6_c6 ((6 : ℕ) : ℤ) := by
  intro n; simp [n77_ad6_c6, Int.add_emod_right]

lemma n77_ad6_c6_odd (n : ℤ) : n77_ad6_c6 (-n) = -n77_ad6_c6 n := by
  have h0 := Int.emod_nonneg n (show (6 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < 6 by norm_num)
  rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
    with h | h | h | h | h | h <;>
  · have h' : (-n) % 6 = (6 - n % 6) % 6 := by omega
    simp only [n77_ad6_c6, h', h]; norm_num

lemma n77_ad6_c6_nat (n : ℕ) : (-1 : ℂ) ^ n * n77_ad1_chi3 n = n77_ad6_c6 n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 6 ∧ n = r + 6 * k :=
    ⟨n / 6, n % 6, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div n 6).symm⟩
  have hp : (-1 : ℂ) ^ (r + 6 * k) = (-1) ^ r := by
    rw [pow_add, pow_mul]; norm_num
  have hc : n77_ad1_chi3 (r + 6 * k) = n77_ad1_chi3 r := by
    unfold n77_ad1_chi3; rw [show (r + 6 * k) % 3 = r % 3 by omega]
  have hm : (((r + 6 * k : ℕ) : ℤ)) % 6 = r := by push_cast; omega
  rw [hp, hc, n77_ad6_c6, hm]
  interval_cases r <;> norm_num [n77_ad1_chi3]

/-- `g(z) = F_c(12z)`. -/
theorem n77_ad6_g_eq (z : ℂ) : n77_ad2_g z = oddCharTheta 6 n77_ad6_c6 (12 * z) := by
  rw [n77_ad2_g, oddCharTheta]
  refine tsum_congr fun n ↦ ?_
  rw [← n77_ad6_c6_nat]
  have : π * I * (n : ℂ) ^ 2 * (12 * z) / ((6 : ℕ) : ℂ) = 2 * π * I * (n : ℂ) ^ 2 * z := by
    push_cast; ring
  rw [this]; ring

lemma n77_ad6_sin (m : ℤ) (a : ℕ) :
    Real.sin (2 * π * m * a / ((6 : ℕ) : ℝ)) =
      √3 / 2 * sinSixA (2 * m * a) + 1 / 2 * sinSixB (2 * m * a) := by
  rw [← sin_int_mul_pi_div_six]; congr 1; push_cast; ring

/-- `ĉ = −√2·d`. -/
theorem n77_ad6_hat_c6 (m : ℤ) : oddCharHat 6 n77_ad6_c6 m = -(√2 : ℝ) * n77_ad6_d6 m := by
  rw [oddCharHat_eq_sin n77_ad6_c6_periodic n77_ad6_c6_odd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, n77_ad6_sin]
  have h0 := Int.emod_nonneg m (show (6 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 6 by norm_num)
  have hA : ∀ k : ℕ, sinSixA (2 * m * k) = sinSixA (2 * (m % 6) * k) := fun k ↦
    sinSixA_congr (by
      have : (2 * m * k) - (2 * (m % 6) * k) = 12 * ((m / 6) * k) := by
        have := Int.emod_add_mul_ediv m 6; nlinarith
      omega)
  have hB : ∀ k : ℕ, sinSixB (2 * m * k) = sinSixB (2 * (m % 6) * k) := fun k ↦
    sinSixB_congr (by
      have : (2 * m * k) - (2 * (m % 6) * k) = 12 * ((m / 6) * k) := by
        have := Int.emod_add_mul_ediv m 6; nlinarith
      omega)
  simp only [hA, hB, n77_ad6_d6]
  have s6 : ((√6 : ℝ) : ℂ) = (√2 : ℝ) * (√3 : ℝ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have s3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have s2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (√2 : ℝ) ≠ 0 by positivity)
  have s3' : ((√3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (√3 : ℝ) ≠ 0 by positivity)
  have s22 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  generalize hr : m % 6 = r at h0 h1
  push_cast
  rw [s6]
  interval_cases r <;> norm_num [n77_ad6_c6, sinSixA, sinSixB] <;> field_simp <;>
    first | linear_combination (2 : ℂ) * s22 | linear_combination (-2 : ℂ) * s22

/-- `g(z + 1) = g(z)`. -/
theorem n77_ad6_g_T (z : ℂ) : n77_ad2_g (z + 1) = n77_ad2_g z := by
  rw [n77_ad2_g, n77_ad2_g]
  refine tsum_congr fun n ↦ ?_
  congr 1
  rw [show 2 * π * I * (n : ℂ) ^ 2 * (z + 1) = 2 * π * I * (n : ℂ) ^ 2 * z +
    ((n ^ 2 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **Fricke law of `g`**: `g(−1/(144z)) = −√2(−12iz)^{3/2}g^*(z)`. -/
theorem n77_ad6_g_fricke {z : ℂ} (hz : 0 < z.im) :
    n77_ad2_g (-1 / (144 * z)) =
      -(√2 : ℝ) * (-I * (12 * z)) ^ ((3 : ℂ) / 2) * n77_ad6_gstar z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h12 : 0 < (12 * z).im := by simp; linarith
  rw [n77_ad6_g_eq, show 12 * (-1 / (144 * z)) = -1 / (12 * z) by field_simp; ring,
    oddCharTheta_S_hat (by norm_num) n77_ad6_c6_periodic n77_ad6_c6_odd h12]
  have : oddCharTheta 6 (oddCharHat 6 n77_ad6_c6) (12 * z) = -(√2 : ℝ) * n77_ad6_gstar z := by
    rw [oddCharTheta, n77_ad6_gstar, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [n77_ad6_hat_c6]
    have : π * I * (n : ℂ) ^ 2 * (12 * z) / ((6 : ℕ) : ℂ) = 2 * π * I * (n : ℂ) ^ 2 * z := by
      push_cast; ring
    rw [this]; ring
  rw [this]; ring

/-- **`g` is a cusp form at `i∞`**: `|g(z)| ≤ C·e^{−2π Im z}` for `Im z ≥ Y > 0`. -/
theorem n77_ad6_g_cusp {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, Y ≤ z.im → ‖n77_ad2_g z‖ ≤ C * rexp (-(2 * π * z.im)) := by
  have hB : ∀ n, ‖n77_ad6_c6 n‖ ≤ 1 := fun n ↦ by
    unfold n77_ad6_c6; split_ifs <;> simp
  obtain ⟨C, hC0, hC⟩ := oddCharTheta_norm_le (M := 6) (by norm_num) hB
    (Y := 12 * Y) (by positivity)
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  rw [n77_ad6_g_eq]
  have h := hC (12 * z) (by simp; linarith)
  convert h using 3
  simp; ring

end MockTheta.N77
