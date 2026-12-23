module

public import MockTheta.N16P306
public import MockTheta.N19IndefA
public import QSeries.AppellLerch.ThetaCube
public import QSeries.AppellLerch.MordellInt
public import QSeries.Modular.ThetaSign
import Mathlib.Tactic

/-!
# The line thetas and the Mordell integrals of the fifth-order laws (v24 Theorems 16, 17)

Ingredients of the proof of the `S`-laws of the fifth-order mock theta functions `f₀`, `f₁`
(`MockTheta.N19Law`), by Zwegers' method for the indefinite theta series of the form
`5a² − 2b²`:

* the line thetas `ϑ_k(u₁, u₂) = e(−k²τ + ku₂)·jacobiTheta₂(u₁ − u₂ + 2kτ, 3τ)` (`n19_line`) at
  the points `u = (τ/2, ±½)`, `(3τ/2, ±½)` (`n19_line_f0`, `n19_line_f1`): by Euler's pentagonal
  number theorem they are `(q; q)_∞`, `q^{−2}(q; q)_∞`, `0`, resp. `0`, `q^{−3}(q; q)_∞`,
  `q^{−9}(q; q)_∞`;
* the Mordell integrals `M₁`, `M₀` of Theorem 17 of v24 (`N16.n16_M`) in terms of
  `h(z; −1/(30x))` (`n19_M0_eq`, `n19_M1_eq`), and the values of `𝔐₀((10k + c)x − ½; 30x)` by
  the reciprocity of the Mordell integral (`n19_mordellM_eq`);
* `(P; P)_∞`, `P = e(−1/x)`, in terms of `(q; q)_∞` (`n19_eta`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N19

open N16 QSeries.Analytic QSeries.Modular QSeries.AppellLerch

lemma n19_qOf_pow (τ : ℂ) (n : ℕ) : qOf τ ^ n = cexp (2 * π * I * (n * τ)) := by
  rw [qOf, ← Complex.exp_nat_mul]; congr 1; ring

lemma n19_exp_half {s : ℂ} (hs : s = 1 / 2 ∨ s = -1 / 2) : cexp (2 * π * I * s) = -1 := by
  rcases hs with rfl | rfl
  · rw [show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]
  · rw [show 2 * (π : ℂ) * I * (-1 / 2) = -(π * I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num

/-- `ϑ_k(u₁, ±½) = e(−k²τ)(−1)^k·j(e(u₁ + (2k + 3/2)τ); q³)`. -/
lemma n19_line_eq {τ : ℂ} (hτ : 0 < τ.im) (u₁ : ℂ) {s : ℂ} (hs : s = 1 / 2 ∨ s = -1 / 2)
    (k : ℤ) : n19_line τ u₁ s k = cexp (2 * π * I * (-(k ^ 2) * τ)) * (-1) ^ k *
      QSeries.AppellLerch.jTheta (qOf τ ^ 3) (cexp (2 * π * I * (u₁ + (2 * k + 3 / 2) * τ))) := by
  have h3 : 0 < (3 * τ).im := by simpa using hτ
  have hm := n19_exp_half hs
  have e1 : cexp (2 * π * I * (3 * τ)) = qOf τ ^ 3 := by
    rw [n19_qOf_pow]; norm_num
  have e2 : -(cexp (2 * π * I * (u₁ - s + 2 * k * τ)) * cexp (π * I * (3 * τ))) =
      cexp (2 * π * I * (u₁ + (2 * k + 3 / 2) * τ)) := by
    have : cexp (2 * π * I * (u₁ - s + 2 * k * τ)) * cexp (π * I * (3 * τ)) *
        cexp (2 * π * I * s) = cexp (2 * π * I * (u₁ + (2 * k + 3 / 2) * τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [← this, hm]; ring
  have e3 : cexp (2 * π * I * (-(k ^ 2) * τ + k * s)) =
      cexp (2 * π * I * (-(k ^ 2) * τ)) * (-1) ^ k := by
    rw [← hm, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
  rw [n19_line, jacobiTheta₂_eq_jTheta _ h3, e1, e2, e3]

/-- The line thetas at `u = (τ/2, ±½)`: `(q; q)_∞`, `q^{−2}(q; q)_∞`, `0`. -/
lemma n19_line_f0 {τ : ℂ} (hτ : 0 < τ.im) {s : ℂ} (hs : s = 1 / 2 ∨ s = -1 / 2) :
    n19_line τ (τ / 2) s 0 = (qOf τ; qOf τ)_∞ ∧
    n19_line τ (τ / 2) s 1 = cexp (2 * π * I * (-2 * τ)) * (qOf τ; qOf τ)_∞ ∧
    n19_line τ (τ / 2) s 2 = 0 := by
  have hq0 := qOf_ne_zero τ
  have hq := norm_qOf_lt_one hτ
  have hq3 := norm_cube_lt_one hq
  have hq30 : qOf τ ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  refine ⟨?_, ?_, ?_⟩
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (τ / 2 + (2 * ((0 : ℤ) : ℂ) + 3 / 2) * τ)) = qOf τ ^ 2 := by
      rw [n19_qOf_pow]; congr 1; push_cast; ring
    rw [e, jTheta_cube_sq hq0 hq]
    simp
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (τ / 2 + (2 * ((1 : ℤ) : ℂ) + 3 / 2) * τ)) =
        qOf τ ^ 3 * qOf τ := by
      rw [← pow_succ, n19_qOf_pow]; congr 1; push_cast; ring
    have e2 : cexp (2 * π * I * (-((1 : ℤ) : ℂ) ^ 2 * τ)) * qOf τ = 1 := by
      rw [qOf, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have e3 : cexp (2 * π * I * (-2 * τ)) * qOf τ ^ 2 = 1 := by
      rw [n19_qOf_pow, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    rw [e, jTheta_mul_q hq30 hq3 hq0, jTheta_cube_self hq0 hq, eq_inv_of_mul_eq_one_left e2,
      eq_inv_of_mul_eq_one_left e3, zpow_one]
    field_simp
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (τ / 2 + (2 * ((2 : ℤ) : ℂ) + 3 / 2) * τ)) =
        (qOf τ ^ 3) ^ (2 : ℤ) := by
      rw [zpow_ofNat, ← pow_mul, n19_qOf_pow]; congr 1; push_cast; ring
    rw [e, jTheta_zpow hq30 hq3, mul_zero]

/-- The line thetas at `u = (3τ/2, ±½)`: `0`, `q^{−3}(q; q)_∞`, `q^{−9}(q; q)_∞`. -/
lemma n19_line_f1 {τ : ℂ} (hτ : 0 < τ.im) {s : ℂ} (hs : s = 1 / 2 ∨ s = -1 / 2) :
    n19_line τ (3 * τ / 2) s 0 = 0 ∧
    n19_line τ (3 * τ / 2) s 1 = cexp (2 * π * I * (-3 * τ)) * (qOf τ; qOf τ)_∞ ∧
    n19_line τ (3 * τ / 2) s 2 = cexp (2 * π * I * (-9 * τ)) * (qOf τ; qOf τ)_∞ := by
  have hq0 := qOf_ne_zero τ
  have hq := norm_qOf_lt_one hτ
  have hq3 := norm_cube_lt_one hq
  have hq30 : qOf τ ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  refine ⟨?_, ?_, ?_⟩
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (3 * τ / 2 + (2 * ((0 : ℤ) : ℂ) + 3 / 2) * τ)) =
        (qOf τ ^ 3) ^ (1 : ℤ) := by
      rw [zpow_one, n19_qOf_pow]; congr 1; push_cast; ring
    rw [e, jTheta_zpow hq30 hq3, mul_zero]
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (3 * τ / 2 + (2 * ((1 : ℤ) : ℂ) + 3 / 2) * τ)) =
        qOf τ ^ 3 * qOf τ ^ 2 := by
      rw [← pow_add, n19_qOf_pow]; congr 1; push_cast; ring
    have e2 : cexp (2 * π * I * (-((1 : ℤ) : ℂ) ^ 2 * τ)) * qOf τ = 1 := by
      rw [qOf, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have e3 : cexp (2 * π * I * (-3 * τ)) * qOf τ ^ 3 = 1 := by
      rw [n19_qOf_pow, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    rw [e, jTheta_mul_q hq30 hq3 (pow_ne_zero 2 hq0), jTheta_cube_sq hq0 hq,
      eq_inv_of_mul_eq_one_left e2, eq_inv_of_mul_eq_one_left e3, zpow_one]
    field_simp
  · rw [n19_line_eq hτ _ hs]
    have e : cexp (2 * π * I * (3 * τ / 2 + (2 * ((2 : ℤ) : ℂ) + 3 / 2) * τ)) =
        qOf τ ^ 3 * (qOf τ ^ 3 * qOf τ) := by
      rw [← pow_succ, ← pow_add, n19_qOf_pow]; congr 1; push_cast; ring
    have e2 : cexp (2 * π * I * (-((2 : ℤ) : ℂ) ^ 2 * τ)) * qOf τ ^ 4 = 1 := by
      rw [n19_qOf_pow, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have e3 : cexp (2 * π * I * (-9 * τ)) * qOf τ ^ 9 = 1 := by
      rw [n19_qOf_pow, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    rw [e, jTheta_mul_q hq30 hq3 (mul_ne_zero hq30 hq0), jTheta_mul_q hq30 hq3 hq0,
      jTheta_cube_self hq0 hq, eq_inv_of_mul_eq_one_left e2, eq_inv_of_mul_eq_one_left e3,
      zpow_ofNat]
    field_simp

/-! ### The Mordell integrals -/

lemma n19_im_30 {x : ℂ} (hx : 0 < x.im) : 0 < (30 * x).im := by
  have : (30 * x).im = 30 * x.im := by simp
  rw [this]; positivity

lemma n19_root_sq (x : ℂ) :
    (-I * (30 * x)) ^ (1 / 2 : ℂ) * (-I * (30 * x)) ^ (1 / 2 : ℂ) = -I * (30 * x) := by
  rw [← sq, one_div, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

lemma n19_root_ne {x : ℂ} (hx : 0 < x.im) : (-I * (30 * x)) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  intro h
  have := n19_root_sq x
  rw [h, mul_zero] at this
  have h2 : -I * (30 * x) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (mul_ne_zero (by norm_num) hx0)
  exact h2 this.symm

/-- `(60t/π)^{1/2}·π/(30t) = (−30ix)^{−1/2}`, `t = −2πix`. -/
lemma n19_const {x : ℂ} (hx : 0 < x.im) :
    (60 * n16_t x / π) ^ (1 / 2 : ℂ) * (π / (3 * (10 * n16_t x))) =
      1 / (-I * (30 * x)) ^ (1 / 2 : ℂ) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hw : -I * (30 * x) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) (mul_ne_zero (by norm_num) hx0)
  have e1 : 60 * n16_t x / π = ((4 : ℝ) : ℂ) * (-I * (30 * x)) := by
    rw [n16_t]; push_cast; field_simp; ring
  have e2 : (π : ℂ) / (3 * (10 * n16_t x)) = 1 / (2 * (-I * (30 * x))) := by
    rw [n16_t]; field_simp; ring
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr := n19_root_sq x
  have hr0 := n19_root_ne hx
  rw [e1, e2, n16_sqrt_real_mul (by norm_num) hw, h4]
  push_cast
  rw [mul_one_div, div_eq_div_iff (mul_ne_zero two_ne_zero hw) hr0]
  linear_combination 2 * hr

/-- The Mordell integral `M₀` of Theorem 17 of v24 (`n16_M x 1`, `r = 1/5`):
`M₀ = (−30ix)^{−1/2}·[h(−2/15) + h(−7/15)]` at `τ = −1/(30x)`. -/
lemma n19_M0_eq {x : ℂ} (hx : 0 < x.im) :
    n16_M x 1 = 1 / (-I * (30 * x)) ^ (1 / 2 : ℂ) *
      (mordellH (-2 / 15) (-1 / (30 * x)) + mordellH (-7 / 15) (-1 / (30 * x))) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : 0 < (10 * n16_t x).re := by
    have : (10 * n16_t x).re = 10 * (n16_t x).re := by simp
    rw [this, n16_t_re]; have := Real.pi_pos; positivity
  have ha : |(3 * (1 / 5 - 1 / 2) : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have h := mordellInt_eq_mordellH ha hα
  have e1 : (2 * ((3 * (1 / 5 - 1 / 2) : ℝ) : ℂ) + 1) / 6 = -2 / 15 := by push_cast; norm_num
  have e2 : (2 * ((3 * (1 / 5 - 1 / 2) : ℝ) : ℂ) - 1) / 6 = -7 / 15 := by push_cast; norm_num
  have e3 : 2 * π * I / (3 * (10 * n16_t x)) = -1 / (30 * x) := by
    rw [n16_t]; field_simp; ring
  rw [e1, e2, e3] at h
  simp only [n16_M, Matrix.cons_val_one, Matrix.cons_val_zero, n16_L]
  rw [h, ← mul_assoc, n19_const hx]

/-- The Mordell integral `M₁` of Theorem 17 of v24 (`n16_M x 0`, `r = 2/5`):
`M₁ = (−30ix)^{−1/2}·[h(1/15) + h(−4/15)]` at `τ = −1/(30x)`. -/
lemma n19_M1_eq {x : ℂ} (hx : 0 < x.im) :
    n16_M x 0 = 1 / (-I * (30 * x)) ^ (1 / 2 : ℂ) *
      (mordellH (1 / 15) (-1 / (30 * x)) + mordellH (-4 / 15) (-1 / (30 * x))) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hα : 0 < (10 * n16_t x).re := by
    have : (10 * n16_t x).re = 10 * (n16_t x).re := by simp
    rw [this, n16_t_re]; have := Real.pi_pos; positivity
  have ha : |(3 * (2 / 5 - 1 / 2) : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> norm_num
  have h := mordellInt_eq_mordellH ha hα
  have e1 : (2 * ((3 * (2 / 5 - 1 / 2) : ℝ) : ℂ) + 1) / 6 = 1 / 15 := by push_cast; norm_num
  have e2 : (2 * ((3 * (2 / 5 - 1 / 2) : ℝ) : ℂ) - 1) / 6 = -4 / 15 := by push_cast; norm_num
  have e3 : 2 * π * I / (3 * (10 * n16_t x)) = -1 / (30 * x) := by
    rw [n16_t]; field_simp; ring
  rw [e1, e2, e3] at h
  simp only [n16_M, Matrix.cons_val_zero, n16_L]
  rw [h, ← mul_assoc, n19_const hx]

/-- `𝔐₀(cx − ½; 30x) = (2(−30ix)^{1/2})^{−1}·e(c²x/60)·h((c − 15)/30; −1/(30x))`
(reciprocity of the Mordell integral). -/
lemma n19_mordellM_eq {x : ℂ} (hx : 0 < x.im) (c : ℂ) :
    mordellM (c * x - 1 / 2) (30 * x) = 1 / (2 * (-I * (30 * x)) ^ (1 / 2 : ℂ)) *
      cexp (2 * π * I * (c ^ 2 * x / 60)) * mordellH ((c - 15) / 30) (-1 / (30 * x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hinv := mordellH_inv ((c - 15) * x) (n19_im_30 hx)
  rw [show (c - 15) * x / (30 * x) = (c - 15) / 30 by field_simp] at hinv
  have hr0 := n19_root_ne hx
  have e0 : cexp (2 * π * I * ((c * x - 1 / 2) / 2 + 1 / 4 - 30 * x / 8)) =
      cexp (2 * π * I * (c ^ 2 * x / 60)) * cexp (-(π * I * ((c - 15) * x) ^ 2 / (30 * x))) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have e1 : 1 / (2 * (-I * (30 * x)) ^ (1 / 2 : ℂ)) * (-I * (30 * x)) ^ (1 / 2 : ℂ) = 1 / 2 := by
    field_simp
  rw [mordellM, show c * x - 1 / 2 + 1 / 2 - 30 * x / 2 = (c - 15) * x by ring, hinv, e0]
  linear_combination (-(cexp (2 * π * I * (c ^ 2 * x / 60)) *
    cexp (-(π * I * ((c - 15) * x) ^ 2 / (30 * x))) * mordellH ((c - 15) * x) (30 * x))) * e1

/-! ### The eta function -/

/-- `e(−1/(24x))·(P; P)_∞ = (−ix)^{1/2}·e(x/24)·(q; q)_∞`, `P = e(−1/x)`, `q = e(x)`. -/
lemma n19_eta {x : ℂ} (hx : 0 < x.im) :
    cexp (2 * π * I * (-1 / x) / 24) * (qOf (-1 / x); qOf (-1 / x))_∞ =
      (-I * x) ^ (1 / 2 : ℂ) * (cexp (2 * π * I * x / 24) * (qOf x; qOf x)_∞) := by
  have hx' : 0 < (-1 / x).im := mordell_inv_im hx
  rw [← eta_eq_qPochhammerInf hx', ← eta_eq_qPochhammerInf hx, eta_neg_inv hx]

end MockTheta.N19
