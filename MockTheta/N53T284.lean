module

public import MockTheta.N53Base
public import MockTheta.N50T282
public import MockTheta.N46P344
public import MockTheta.N43J
import Mathlib.Tactic

/-!
# v255 Theorem 284 (1): the exact decompositions of `S_X(z)` at odd `X`

Notation of v255 §1 (and `N53Base.lean`): `X ≥ 1` odd, `x = 1/X` (`N46.n46_xX X`), `b = √x`,
`z = e^{2πia}` with `0 < a < 1`, `P = n33_P x`, `I(u) = n29_FI (π/18) x u`,
`J(u) = n29_FJ (π/18) x u` (the integrals of v12 along `e^{−iδ}ℝ`, `δ = 10°`),
`S_X(z) = n50_t282_S X z`, `Π = n53_Pi a X`, and

  `Π(1 + ρ₁) := −iPe^{−πia}I((a−1)/b)`,  `Π(1 + ρ₊) := −iPe^{−πia}z^X I((a+1)/b)`,
  `E₀ := iPe^{−πia}z^X I(a/b)`,  `E_J′ := iPe^{−πia}(1 − 2z^X)J(a/b)`.

* `n53_norm_cpow_half`: `|w^{1/2}| = √|w|`;
* `n53_norm_Pi`: `|Π| = |1 + W|·√|W|·√(X/(2|1 + 2W|))·e^κ`, `κ = X·Vol(a)/(2π)`;
* `n53_TJ_mul_norm_Pi`: `T_J·|Π| = 1/(2√2·sin πa)`;
* `n53_t284_one` (tagged): `S_X = Π(1 + ρ₁) + E₀ + E_J′ = Π(1 + ρ₊) + 2E₀ + E_J′` and
  `|E_J′| ≤ |1 − 2z^X|·T_J·|Π|`, from Theorem 282 of v254 (`N50.n50_t282`), Lemma P344
  (`N46.n46_lemmaP344`) and Lemma J of v23 (`N43.n43_lemmaJ`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N46 MockTheta.N50

/-- `|w^{1/2}| = √|w|`. -/
lemma n53_norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  rcases eq_or_ne w 0 with h | h
  · subst h; simp
  · rw [norm_cpow_of_ne_zero h]
    have e1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have e2 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [e1, e2, mul_zero, Real.exp_zero, div_one, Real.sqrt_eq_rpow]

lemma n53_norm_t {X : ℝ} (hX : 0 < X) : ‖n53_t X‖ = 2 * π / X := by
  have hpi := Real.pi_pos
  rw [n53_t, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hX]
  ring

/-- `|Π| = |1 + W|·√|W|·√(X/(2|1 + 2W|))·e^κ`. -/
theorem n53_norm_Pi (a : ℝ) {X : ℝ} (hX : 0 < X) :
    ‖n53_Pi a X‖ = ‖1 + n46_W a‖ * Real.sqrt ‖n46_W a‖ *
      Real.sqrt (X / (2 * ‖1 + 2 * n46_W a‖)) * Real.exp (n53_kappa a X) := by
  have hpi := Real.pi_pos
  have hD : 0 < ‖1 + 2 * n46_W a‖ := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  rw [n53_Pi, norm_mul, norm_mul, norm_mul, n53_norm_cpow_half, n53_norm_cpow_half,
    Complex.norm_exp, n53_re_div_t X hX.ne']
  congr 1
  · congr 1
    rw [norm_div, norm_mul, n53_norm_t hX, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    congr 1
    field_simp
  · congr 1
    rw [n53_kappa, n53_Vol]
    have : (n53_V a (n53_w0 a) + (π : ℂ) ^ 2 / 12).im = (n53_V a (n53_w0 a)).im := by
      simp [← Complex.ofReal_pow]
    rw [this]
    ring

/-- `T_J·|Π| = 1/(2√2·sin πa)`. -/
theorem n53_TJ_mul_norm_Pi {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {X : ℝ} (hX : 0 < X) :
    n53_TJ a X * ‖n53_Pi a X‖ = 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (π * a) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  set A := ‖1 + n46_W a‖ with hA
  set B := ‖n46_W a‖ with hB
  set D := ‖1 + 2 * n46_W a‖ with hDdef
  have hD : 0 < D := norm_pos_iff.2 (n46_one_add_two_W_ne a)
  have hAB : B * A = 1 := n46_norm_W_mul a
  have hB0 : 0 < B := norm_pos_iff.2 (n46_W_ne h0 h1)
  have hA0 : 0 < A := by
    rcases (norm_nonneg (1 + n46_W a)).lt_or_eq with h | h
    · exact h
    · rw [← hA] at h; rw [← h, mul_zero] at hAB; exact absurd hAB zero_ne_one
  rw [n53_norm_Pi a hX, n53_TJ]
  have hDA : ‖(1 + 2 * n46_W a) / (1 + n46_W a)‖ = D / A := norm_div _ _
  rw [hDA]
  set k := n53_kappa a X
  have hL : 0 ≤ Real.exp (-k) * Real.sqrt (D / A) / (2 * Real.sqrt X * Real.sin (π * a)) *
      (A * Real.sqrt B * Real.sqrt (X / (2 * D)) * Real.exp k) := by positivity
  have hR : 0 ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) := by positivity
  refine (sq_eq_sq₀ hL hR).1 ?_
  have e1 := Real.sq_sqrt (show 0 ≤ D / A by positivity)
  have e2 := Real.sq_sqrt hB0.le
  have e3 := Real.sq_sqrt (show 0 ≤ X / (2 * D) by positivity)
  have e4 := Real.sq_sqrt hX.le
  have e5 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e6 : Real.exp (-k) * Real.exp k = 1 := by rw [← Real.exp_add]; simp
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hs2 : 0 < Real.sqrt 2 := by positivity
  simp only [mul_pow, div_pow, e1, e2, e3, e4, e5, one_pow]
  have e7 : Real.exp (-k) ^ 2 * Real.exp k ^ 2 = 1 := by rw [← mul_pow, e6, one_pow]
  field_simp
  nlinarith [e7, hAB]

/-- `e^{2πia}^X = e^{2πiaX}`. -/
lemma n53_zX (a : ℝ) (X : ℕ) : cexp (2 * π * I * a) ^ X = cexp (2 * π * a * X * I) := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

lemma n53_xX_eq (X : ℕ) : n50_t282_x0 X = ((n46_xX X : ℝ) : ℂ) := by
  rw [n50_t282_x0, n46_xX, one_div]

lemma n53_norm_zX (a : ℝ) (X : ℕ) : ‖cexp (2 * π * I * a) ^ X‖ = 1 := by
  rw [norm_pow, Complex.norm_exp]
  simp

/-- **v255 Theorem 284 (1)** (the exact decompositions). Let `X ≥ 1` be odd, `0 < a < 1`,
`z = e^{2πia}`, `x = 1/X`. Then `S_X(z) = Π(1 + ρ₁) + E₀ + E_J′ = Π(1 + ρ₊) + 2E₀ + E_J′` with
`Π(1 + ρ₁) = −iPe^{−πia}I((a−1)/b)`, `Π(1 + ρ₊) = −iPe^{−πia}z^X I((a+1)/b)`,
`E₀ = iPe^{−πia}z^X I(a/b)`, `E_J′ = iPe^{−πia}(1 − 2z^X)J(a/b)`, and
`|E_J′| ≤ |1 − 2z^X|·T_J·|Π|`.

[formalises: v255 Theorem 284 (1)]

Scope: `ρ₁`, `ρ₊` are defined by the text through these products, so the decompositions are
stated with the products themselves. `I = n29_FI (π/18) x`, `J = n29_FJ (π/18) x`, `P = n33_P x`,
`b = z9_b x`, `S_X = n50_t282_S X`, `Π = n53_Pi a X`, `T_J = n53_TJ a X` (as in v255 §0, with
`κ = X·Vol(a)/(2π)`, `Vol = n53_Vol`). The text states it for `X ≥ 3`; `X = 1` is included. -/
theorem n53_t284_one {X : ℕ} (hX : Odd X) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n50_t282_S X (cexp (2 * π * I * a)) =
        -I * n33_P (n46_xX X) * cexp (-(π * I * a)) *
            n29_FI (π / 18) (n46_xX X) ((a - 1) / z9_b (n46_xX X)) +
          I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
            n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) +
          I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (1 - 2 * cexp (2 * π * I * a) ^ X) *
            n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) ∧
    n50_t282_S X (cexp (2 * π * I * a)) =
        -I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
            n29_FI (π / 18) (n46_xX X) ((a + 1) / z9_b (n46_xX X)) +
          2 * (I * n33_P (n46_xX X) * cexp (-(π * I * a)) * cexp (2 * π * I * a) ^ X *
            n29_FI (π / 18) (n46_xX X) (a / z9_b (n46_xX X))) +
          I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (1 - 2 * cexp (2 * π * I * a) ^ X) *
            n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X)) ∧
    ‖I * n33_P (n46_xX X) * cexp (-(π * I * a)) * (1 - 2 * cexp (2 * π * I * a) ^ X) *
        n29_FJ (π / 18) (n46_xX X) (a / z9_b (n46_xX X))‖ ≤
      ‖1 - 2 * cexp (2 * π * I * a) ^ X‖ * n53_TJ a X * ‖n53_Pi a X‖ := by
  have hpi := Real.pi_pos
  have hX0 : 0 < X := hX.pos
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  set x := n46_xX X with hxdef
  have hx : 0 < x := by rw [hxdef, n46_xX]; positivity
  set z := cexp (2 * π * I * a) with hz
  have hz1 : ‖z ^ X‖ = 1 := n53_norm_zX a X
  have hne : 1 - 2 * z ^ X ≠ 0 := by
    intro h0
    have : ‖(2 : ℂ) * z ^ X‖ = 1 := by
      rw [show 2 * z ^ X = 1 by linear_combination -h0, norm_one]
    rw [norm_mul, hz1, Complex.norm_two] at this; norm_num at this
  have h282 := (n50_t282 hX).1 a hne
  rw [n53_xX_eq, ← hxdef, ← hz] at h282
  -- multiply Theorem 282 by `1 − 2z^X`
  have hS : n50_t282_S X z = -I * n33_P x * cexp (-(π * I * a)) *
        n29_FI (π / 18) x ((a - 1) / z9_b x) +
      I * n33_P x * cexp (-(π * I * a)) * z ^ X * n29_FI (π / 18) x (a / z9_b x) +
      I * n33_P x * cexp (-(π * I * a)) * (1 - 2 * z ^ X) * n29_FJ (π / 18) x (a / z9_b x) := by
    rw [div_eq_iff hne] at h282
    rw [h282, mul_assoc, sub_mul, div_mul_cancel₀ _ hne]
    ring
  have h344 := n46_lemmaP344 hX (δ := π / 18) (by positivity) (by linarith) a
  rw [← n53_zX] at h344
  refine ⟨hS, ?_, ?_⟩
  · rw [hS]
    have e : n29_FI (π / 18) x ((a - 1) / z9_b x) = z ^ X * n29_FI (π / 18) x ((a + 1) / z9_b x) -
        z ^ X * n29_FI (π / 18) x (a / z9_b x) := by
      have : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; ring
      have h' : ((a : ℂ) + 1) = ((a + 1 : ℝ) : ℂ) := by push_cast; ring
      linear_combination h344
    rw [e]
    ring
  · have hJ := (n43_lemmaJ hx (δ := π / 18) (by positivity) (by linarith) h0 h1).2.2
    have hT := n53_TJ_mul_norm_Pi h0 h1 hXr
    have hexp : ‖cexp (-(π * I * a))‖ = 1 := by rw [Complex.norm_exp]; simp
    calc _ = ‖1 - 2 * z ^ X‖ * ‖n33_P x * n29_FJ (π / 18) x (a / z9_b x)‖ := by
          rw [show I * n33_P x * cexp (-(π * I * a)) * (1 - 2 * z ^ X) *
              n29_FJ (π / 18) x (a / z9_b x) = (I * cexp (-(π * I * a))) * ((1 - 2 * z ^ X) *
              (n33_P x * n29_FJ (π / 18) x (a / z9_b x))) by ring, norm_mul, norm_mul, norm_mul,
            norm_I, hexp, one_mul, one_mul]
      _ ≤ ‖1 - 2 * z ^ X‖ * (1 / (2 * Real.sqrt 2 * Real.sin (π * a))) :=
          mul_le_mul_of_nonneg_left hJ (norm_nonneg _)
      _ = _ := by rw [← hT]; ring

end MockTheta.N53
