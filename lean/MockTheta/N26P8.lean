module

public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# Lemma P8 (v54): the `S`-law of the weight-3/2 theta vector `h₃` of the third order

Notation of v54 §1: for `Im z > 0`,
`g₀(z) = Σ_{n∈ℤ} (−1)ⁿ(n + ⅓)e^{3πi(n+⅓)²z}` (`n26_p8_g0`),
`g₁(z) = −Σ_{n∈ℤ} (n + ⅙)e^{3πi(n+⅙)²z}` (`n26_p8_g1`),
`g₂(z) = Σ_{n∈ℤ} (n + ⅓)e^{3πi(n+⅓)²z}` (`n26_p8_g2`), `h₃ = (g₁, g₀, −g₂)ᵀ` (`n26_p8_h3`),
`ρ₃ = [0, 1, 0; 1, 0, 0; 0, 0, −1]` (`n26_p8_rho3`).

The proof is that of the text: `g_i = F_{c_i}` for the odd `12`-periodic `c₁, c₀, c₂` of the text
(`n26_p8_c1`, `n26_p8_c0`, `n26_p8_c2`; `n26_p8_g0_eq_F` etc.), the `S`-law of `F_c` for a
general modulus (`QSeries.Modular.oddCharTheta_S`, Lemma P1 (i) of v51 with `12` for `120`), and
the three sine sums `ĉ₁ = −c₀`, `ĉ₀ = −c₁`, `ĉ₂ = c₂` (`n26_p8_hat_c1`, `n26_p8_hat_c0`,
`n26_p8_hat_c2`).

* `n26_lemmaP8`: Lemma P8, `h₃(−1/z) = −(−iz)^{3/2}·ρ₃·h₃(z)`.
-/

@[expose] public section

open Complex QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N26

/-- `g₀(z) = Σ_{n∈ℤ} (−1)ⁿ(n + ⅓)e^{3πi(n+⅓)²z}` (v54 §1). -/
def n26_p8_g0 (z : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)

/-- `g₁(z) = −Σ_{n∈ℤ} (n + ⅙)e^{3πi(n+⅙)²z}` (v54 §1). -/
def n26_p8_g1 (z : ℂ) : ℂ :=
  -∑' n : ℤ, ((n : ℂ) + 1 / 6) * cexp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z)

/-- `g₂(z) = Σ_{n∈ℤ} (n + ⅓)e^{3πi(n+⅓)²z}` (v54 §1). -/
def n26_p8_g2 (z : ℂ) : ℂ :=
  ∑' n : ℤ, ((n : ℂ) + 1 / 3) * cexp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)

/-- `h₃ = (g₁, g₀, −g₂)ᵀ` (v54 §1). -/
def n26_p8_h3 (z : ℂ) : Fin 3 → ℂ := ![n26_p8_g1 z, n26_p8_g0 z, -n26_p8_g2 z]

/-- `ρ₃ = [0, 1, 0; 1, 0, 0; 0, 0, −1]` (v54 §1). -/
def n26_p8_rho3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

/-! ## The coefficients `c₀, c₁, c₂` -/

/-- `6c₀`: `+1` on `2, 4` and `−1` on `8, 10` (mod 12). -/
def n26_p8_e0 (m : ℤ) : ℤ :=
  if m % 12 = 2 ∨ m % 12 = 4 then 1 else if m % 12 = 8 ∨ m % 12 = 10 then -1 else 0

/-- `6c₁`: `−1` on `1, 7` and `+1` on `5, 11` (mod 12). -/
def n26_p8_e1 (m : ℤ) : ℤ :=
  if m % 12 = 5 ∨ m % 12 = 11 then 1 else if m % 12 = 1 ∨ m % 12 = 7 then -1 else 0

/-- `6c₂`: `+1` on `2, 8` and `−1` on `4, 10` (mod 12). -/
def n26_p8_e2 (m : ℤ) : ℤ :=
  if m % 12 = 2 ∨ m % 12 = 8 then 1 else if m % 12 = 4 ∨ m % 12 = 10 then -1 else 0

/-- `c₀ = +⅙` on `2, 4` and `−⅙` on `8, 10` (mod 12). -/
def n26_p8_c0 (m : ℤ) : ℂ := (n26_p8_e0 m : ℂ) / 6

/-- `c₁ = −⅙` on `1, 7` and `+⅙` on `5, 11` (mod 12). -/
def n26_p8_c1 (m : ℤ) : ℂ := (n26_p8_e1 m : ℂ) / 6

/-- `c₂ = +⅙` on `2, 8` and `−⅙` on `4, 10` (mod 12). -/
def n26_p8_c2 (m : ℤ) : ℂ := (n26_p8_e2 m : ℂ) / 6

theorem n26_p8_e0_periodic : Function.Periodic n26_p8_e0 12 := fun m ↦ by
  simp [n26_p8_e0]

theorem n26_p8_e1_periodic : Function.Periodic n26_p8_e1 12 := fun m ↦ by
  simp [n26_p8_e1]

theorem n26_p8_e2_periodic : Function.Periodic n26_p8_e2 12 := fun m ↦ by
  simp [n26_p8_e2]

theorem n26_p8_e0_neg (m : ℤ) : n26_p8_e0 (-m) = -n26_p8_e0 m := by
  have h0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have h2 : (-m) % 12 = (12 - m % 12) % 12 := by omega
  rw [n26_p8_e0, n26_p8_e0, h2]
  generalize m % 12 = r at h0 h1
  interval_cases r <;> decide

theorem n26_p8_e1_neg (m : ℤ) : n26_p8_e1 (-m) = -n26_p8_e1 m := by
  have h0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have h2 : (-m) % 12 = (12 - m % 12) % 12 := by omega
  rw [n26_p8_e1, n26_p8_e1, h2]
  generalize m % 12 = r at h0 h1
  interval_cases r <;> decide

theorem n26_p8_e2_neg (m : ℤ) : n26_p8_e2 (-m) = -n26_p8_e2 m := by
  have h0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have h2 : (-m) % 12 = (12 - m % 12) % 12 := by omega
  rw [n26_p8_e2, n26_p8_e2, h2]
  generalize m % 12 = r at h0 h1
  interval_cases r <;> decide

/-- A coefficient `e/6` with `e` integer-valued, `12`-periodic and odd. -/
theorem n26_p8_div_periodic {e : ℤ → ℤ} (hper : Function.Periodic e 12) :
    Function.Periodic (fun n : ℤ ↦ (e n : ℂ) / 6) ((12 : ℕ) : ℤ) := fun n ↦ by
  have h := hper n
  simp only [Nat.cast_ofNat, h]

theorem n26_p8_div_neg {e : ℤ → ℤ} (hodd : ∀ n, e (-n) = -e n) (n : ℤ) :
    (fun n : ℤ ↦ (e n : ℂ) / 6) (-n) = -(fun n : ℤ ↦ (e n : ℂ) / 6) n := by
  simp only [hodd, Int.cast_neg, neg_div]

theorem n26_p8_c0_periodic : Function.Periodic n26_p8_c0 ((12 : ℕ) : ℤ) :=
  n26_p8_div_periodic n26_p8_e0_periodic

theorem n26_p8_c1_periodic : Function.Periodic n26_p8_c1 ((12 : ℕ) : ℤ) :=
  n26_p8_div_periodic n26_p8_e1_periodic

theorem n26_p8_c2_periodic : Function.Periodic n26_p8_c2 ((12 : ℕ) : ℤ) :=
  n26_p8_div_periodic n26_p8_e2_periodic

theorem n26_p8_c0_neg (n : ℤ) : n26_p8_c0 (-n) = -n26_p8_c0 n :=
  n26_p8_div_neg n26_p8_e0_neg n

theorem n26_p8_c1_neg (n : ℤ) : n26_p8_c1 (-n) = -n26_p8_c1 n :=
  n26_p8_div_neg n26_p8_e1_neg n

theorem n26_p8_c2_neg (n : ℤ) : n26_p8_c2 (-n) = -n26_p8_c2 n :=
  n26_p8_div_neg n26_p8_e2_neg n

/-! ## The sine sums -/

/-- `ĉ` for `c = e/6`: `ĉ(m) = (Σ_a e(a)A(am) + Σ_a e(a)B(am)/√3)/24`, where
`sin(kπ/6) = (√3/2)A(k) + (1/2)B(k)`. -/
theorem n26_p8_hat {e : ℤ → ℤ} (hper : Function.Periodic e 12) (hodd : ∀ n, e (-n) = -e n)
    (m : ℤ) :
    oddCharHat 12 (fun n ↦ (e n : ℂ) / 6) m =
      (((∑ a ∈ Finset.range 12, e a * sinSixA (a * m) : ℤ) : ℂ) +
        ((∑ a ∈ Finset.range 12, e a * sinSixB (a * m) : ℤ) : ℂ) / (√3 : ℝ)) / 24 := by
  rw [oddCharHat_eq_sin (n26_p8_div_periodic hper) (n26_p8_div_neg hodd)]
  have hs : ∀ a : ℕ, Real.sin (2 * π * m * a / (12 : ℕ)) =
      √3 / 2 * sinSixA (a * m) + 1 / 2 * sinSixB (a * m) := by
    intro a
    rw [← sin_int_mul_pi_div_six]
    congr 1
    push_cast
    ring
  have h12 : (√(12 : ℕ) : ℝ) = 2 * √3 := by
    rw [show ((12 : ℕ) : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h33 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [hs, h12]
  push_cast
  rw [add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  field_simp
  ring

theorem n26_p8_sinSixA_mul (a m : ℤ) : sinSixA (a * m) = sinSixA (a * (m % 12)) :=
  sinSixA_congr (by
    rw [Int.mul_emod, Int.mul_emod a (m % 12), Int.emod_emod_of_dvd _ (dvd_refl _)])

theorem n26_p8_sinSixB_mul (a m : ℤ) : sinSixB (a * m) = sinSixB (a * (m % 12)) :=
  sinSixB_congr (by
    rw [Int.mul_emod, Int.mul_emod a (m % 12), Int.emod_emod_of_dvd _ (dvd_refl _)])

/-- The integer form of the three sine sums: for `(e, e') = (e₁, −e₀), (e₀, −e₁), (e₂, e₂)`,
`Σ_a e(a)·A(am) = 4e'(m)` and `Σ_a e(a)·B(am) = 0`. -/
theorem n26_p8_int (m : ℤ) :
    (∑ a ∈ Finset.range 12, n26_p8_e1 a * sinSixA (a * m) = -4 * n26_p8_e0 m ∧
      ∑ a ∈ Finset.range 12, n26_p8_e1 a * sinSixB (a * m) = 0) ∧
    (∑ a ∈ Finset.range 12, n26_p8_e0 a * sinSixA (a * m) = -4 * n26_p8_e1 m ∧
      ∑ a ∈ Finset.range 12, n26_p8_e0 a * sinSixB (a * m) = 0) ∧
    (∑ a ∈ Finset.range 12, n26_p8_e2 a * sinSixA (a * m) = 4 * n26_p8_e2 m ∧
      ∑ a ∈ Finset.range 12, n26_p8_e2 a * sinSixB (a * m) = 0) := by
  have h0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have he0 : n26_p8_e0 m = n26_p8_e0 (m % 12) := by simp [n26_p8_e0]
  have he1 : n26_p8_e1 m = n26_p8_e1 (m % 12) := by simp [n26_p8_e1]
  have he2 : n26_p8_e2 m = n26_p8_e2 (m % 12) := by simp [n26_p8_e2]
  rw [he0, he1, he2]
  simp only [n26_p8_sinSixA_mul _ m, n26_p8_sinSixB_mul _ m]
  generalize m % 12 = r at h0 h1
  interval_cases r <;> decide

/-- The sine sum `ĉ₁ = −c₀` (v54, proof of Lemma P8). -/
theorem n26_p8_hat_c1 (m : ℤ) : oddCharHat 12 n26_p8_c1 m = -n26_p8_c0 m := by
  have h := n26_p8_hat n26_p8_e1_periodic n26_p8_e1_neg m
  rw [(n26_p8_int m).1.1, (n26_p8_int m).1.2] at h
  rw [show n26_p8_c1 = fun n ↦ (n26_p8_e1 n : ℂ) / 6 from rfl, h, n26_p8_c0]
  push_cast
  ring

/-- The sine sum `ĉ₀ = −c₁` (v54, proof of Lemma P8). -/
theorem n26_p8_hat_c0 (m : ℤ) : oddCharHat 12 n26_p8_c0 m = -n26_p8_c1 m := by
  have h := n26_p8_hat n26_p8_e0_periodic n26_p8_e0_neg m
  rw [(n26_p8_int m).2.1.1, (n26_p8_int m).2.1.2] at h
  rw [show n26_p8_c0 = fun n ↦ (n26_p8_e0 n : ℂ) / 6 from rfl, h, n26_p8_c1]
  push_cast
  ring

/-- The sine sum `ĉ₂ = c₂` (v54, proof of Lemma P8). -/
theorem n26_p8_hat_c2 (m : ℤ) : oddCharHat 12 n26_p8_c2 m = n26_p8_c2 m := by
  have h := n26_p8_hat n26_p8_e2_periodic n26_p8_e2_neg m
  rw [(n26_p8_int m).2.2.1, (n26_p8_int m).2.2.2] at h
  rw [show n26_p8_c2 = fun n ↦ (n26_p8_e2 n : ℂ) / 6 from rfl, h]
  push_cast
  ring

/-! ## `g_i = F_{c_i}` -/

theorem n26_p8_term (n j : ℤ) (z : ℂ) :
    ((n : ℂ) + j / 6) * cexp (3 * π * I * ((n : ℂ) + j / 6) ^ 2 * z) =
      1 / 6 * ((((6 : ℕ) : ℤ) * n + j : ℤ) : ℂ) *
        cexp (π * I * ((((6 : ℕ) : ℤ) * n + j : ℤ) : ℂ) ^ 2 * z / (2 * 6 : ℕ)) := by
  rw [show 3 * π * I * ((n : ℂ) + j / 6) ^ 2 * z =
    π * I * ((((6 : ℕ) : ℤ) * n + j : ℤ) : ℂ) ^ 2 * z / (2 * 6 : ℕ) by push_cast; ring]
  push_cast
  ring

/-- `g₀ = (D_{12,2} − D_{12,8})/6`. -/
theorem n26_p8_g0_eq {z : ℂ} (hz : 0 < z.im) :
    n26_p8_g0 z = (thetaResDeriv 12 2 z - thetaResDeriv 12 8 z) / 6 := by
  have h := tsum_sign_thetaResDeriv (M := 6) (by norm_num) (σ := -1) (by norm_num) 2 hz
  have e : n26_p8_g0 z = 1 / 6 * ∑' n : ℤ, (-1 : ℂ) ^ n * ((((6 : ℕ) : ℤ) * n + 2 : ℤ) : ℂ) *
      cexp (π * I * ((((6 : ℕ) : ℤ) * n + 2 : ℤ) : ℂ) ^ 2 * z / (2 * 6 : ℕ)) := by
    rw [n26_p8_g0, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show (1 : ℂ) / 3 = ((2 : ℤ) : ℂ) / 6 by norm_num, mul_assoc, n26_p8_term]
    ring
  rw [e, h]
  norm_num
  ring

/-- `g₁ = −(D_{12,1} + D_{12,7})/6`. -/
theorem n26_p8_g1_eq {z : ℂ} (hz : 0 < z.im) :
    n26_p8_g1 z = -(thetaResDeriv 12 1 z + thetaResDeriv 12 7 z) / 6 := by
  have h := tsum_sign_thetaResDeriv (M := 6) (by norm_num) (σ := 1) (by norm_num) 1 hz
  have e : n26_p8_g1 z = -(1 / 6 * ∑' n : ℤ, (1 : ℂ) ^ n * ((((6 : ℕ) : ℤ) * n + 1 : ℤ) : ℂ) *
      cexp (π * I * ((((6 : ℕ) : ℤ) * n + 1 : ℤ) : ℂ) ^ 2 * z / (2 * 6 : ℕ))) := by
    rw [n26_p8_g1, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [show (1 : ℂ) / 6 = ((1 : ℤ) : ℂ) / 6 by norm_num, n26_p8_term]
    simp only [one_zpow]
    ring
  rw [e, h]
  norm_num
  ring

/-- `g₂ = (D_{12,2} + D_{12,8})/6`. -/
theorem n26_p8_g2_eq {z : ℂ} (hz : 0 < z.im) :
    n26_p8_g2 z = (thetaResDeriv 12 2 z + thetaResDeriv 12 8 z) / 6 := by
  have h := tsum_sign_thetaResDeriv (M := 6) (by norm_num) (σ := 1) (by norm_num) 2 hz
  have e : n26_p8_g2 z = 1 / 6 * ∑' n : ℤ, (1 : ℂ) ^ n * ((((6 : ℕ) : ℤ) * n + 2 : ℤ) : ℂ) *
      cexp (π * I * ((((6 : ℕ) : ℤ) * n + 2 : ℤ) : ℂ) ^ 2 * z / (2 * 6 : ℕ)) := by
    rw [n26_p8_g2, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show (1 : ℂ) / 3 = ((2 : ℤ) : ℂ) / 6 by norm_num, n26_p8_term]
    simp only [one_zpow]
    ring
  rw [e, h]
  norm_num
  ring

theorem n26_p8_D_refl (a b : ℤ) (h : a + b = 12) (z : ℂ) :
    thetaResDeriv 12 a z = -thetaResDeriv 12 b z := by
  rw [← thetaResDeriv_sub]
  congr 1
  push_cast
  omega

/-- `g₀ = F_{c₀}` (v54, proof of Lemma P8). -/
theorem n26_p8_g0_eq_F {z : ℂ} (hz : 0 < z.im) : n26_p8_g0 z = oddCharTheta 12 n26_p8_c0 z := by
  rw [n26_p8_g0_eq hz, oddCharTheta_eq_sum (by norm_num) n26_p8_c0_periodic
    n26_p8_c0_neg hz]
  have h10 := n26_p8_D_refl 10 2 (by norm_num) z
  have h4 := n26_p8_D_refl 4 8 (by norm_num) z
  simp [Finset.sum_range_succ, n26_p8_c0, n26_p8_e0, h10, h4]
  ring

/-- `g₁ = F_{c₁}` (v54, proof of Lemma P8). -/
theorem n26_p8_g1_eq_F {z : ℂ} (hz : 0 < z.im) : n26_p8_g1 z = oddCharTheta 12 n26_p8_c1 z := by
  rw [n26_p8_g1_eq hz, oddCharTheta_eq_sum (by norm_num) n26_p8_c1_periodic
    n26_p8_c1_neg hz]
  have h11 := n26_p8_D_refl 11 1 (by norm_num) z
  have h5 := n26_p8_D_refl 5 7 (by norm_num) z
  simp [Finset.sum_range_succ, n26_p8_c1, n26_p8_e1, h11, h5]
  ring

/-- `g₂ = F_{c₂}` (v54, proof of Lemma P8). -/
theorem n26_p8_g2_eq_F {z : ℂ} (hz : 0 < z.im) : n26_p8_g2 z = oddCharTheta 12 n26_p8_c2 z := by
  rw [n26_p8_g2_eq hz, oddCharTheta_eq_sum (by norm_num) n26_p8_c2_periodic
    n26_p8_c2_neg hz]
  have h10 := n26_p8_D_refl 10 2 (by norm_num) z
  have h4 := n26_p8_D_refl 4 8 (by norm_num) z
  simp [Finset.sum_range_succ, n26_p8_c2, n26_p8_e2, h10, h4]
  ring

/-! ## Lemma P8 -/

/-- **Lemma P8** (v54): for `Im z > 0`, `h₃(−1/z) = −(−iz)^{3/2}·ρ₃·h₃(z)`, where
`h₃ = (g₁, g₀, −g₂)ᵀ`, `g₀(z) = Σ_{n∈ℤ} (−1)ⁿ(n + ⅓)e^{3πi(n+⅓)²z}`,
`g₁(z) = −Σ_{n∈ℤ} (n + ⅙)e^{3πi(n+⅙)²z}`, `g₂(z) = Σ_{n∈ℤ} (n + ⅓)e^{3πi(n+⅓)²z}` and
`ρ₃ = [0, 1, 0; 1, 0, 0; 0, 0, −1]`.

Scope: `z : ℂ` with `Im z > 0`; `h₃` is the function `n26_p8_h3 : ℂ → Fin 3 → ℂ` with the
components `n26_p8_g1`, `n26_p8_g0`, `−n26_p8_g2` (sums over `ℤ` as `tsum`, absolutely
convergent), `ρ₃ = n26_p8_rho3` acts by `Matrix.mulVec`, and `(−iz)^{3/2}` is the principal
power `Complex.cpow`. No deviation from the text.

[formalises: v54 Lemma P8] -/
theorem n26_lemmaP8 {z : ℂ} (hz : 0 < z.im) :
    n26_p8_h3 (-1 / z) =
      (-(-I * z) ^ ((3 : ℂ) / 2)) • n26_p8_rho3.mulVec (n26_p8_h3 z) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hw : 0 < (-1 / z).im := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.mpr hz0)
  have hA : n26_p8_g1 (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2) * n26_p8_g0 z) := by
    rw [n26_p8_g1_eq_F hw, n26_p8_g0_eq_F hz,
      ← oddCharTheta_S (by norm_num) n26_p8_c0_periodic n26_p8_c0_neg hz,
      show oddCharHat 12 n26_p8_c0 = fun n ↦ -n26_p8_c1 n from
        funext n26_p8_hat_c0, oddCharTheta_neg, neg_neg]
  have hB : n26_p8_g0 (-1 / z) = -((-I * z) ^ ((3 : ℂ) / 2) * n26_p8_g1 z) := by
    rw [n26_p8_g0_eq_F hw, n26_p8_g1_eq_F hz,
      ← oddCharTheta_S (by norm_num) n26_p8_c1_periodic n26_p8_c1_neg hz,
      show oddCharHat 12 n26_p8_c1 = fun n ↦ -n26_p8_c0 n from
        funext n26_p8_hat_c1, oddCharTheta_neg, neg_neg]
  have hC : n26_p8_g2 (-1 / z) = (-I * z) ^ ((3 : ℂ) / 2) * n26_p8_g2 z := by
    rw [n26_p8_g2_eq_F hw, n26_p8_g2_eq_F hz,
      ← oddCharTheta_S (by norm_num) n26_p8_c2_periodic n26_p8_c2_neg hz,
      show oddCharHat 12 n26_p8_c2 = n26_p8_c2 from
        funext n26_p8_hat_c2]
  ext i
  fin_cases i <;>
    simp [n26_p8_h3, n26_p8_rho3, hA, hB, hC]

end MockTheta.N26
