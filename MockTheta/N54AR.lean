module

public import MockTheta.N47T9
public import MockTheta.N51T14
public import MockTheta.N50T282
public import MockTheta.N43J
import Mathlib.Tactic

/-!
# v25 Lemma R3′ and Theorem 18, v27 Lemma J: the small cases `X = 1, 2, 3` and `x ≤ 1`

Notation of v20, v25 (`MockTheta.N47`): `x₀ = 1/X`, `q₀ = e^{2πi/X}`, `b = x₀^{1/2}` (`z9_b`),
`P = n33_P x₀`, and `I(u)`, `J(u)` the integrals of v12 over `L = e^{−10°·i}ℝ` at real `x₀` with
Faddeev's `Φ_b` (`n29_FI (π/18)`, `n29_FJ (π/18)`).

* `n54_a_lemmaR3` (Lemma R3′ of v25): continuity of `I(u(x))`, `J(u(x))` at every real
  `0 < x₀ ≤ 1`; this is `n47_lemmaR3`, which was proved for every `x₀ > 0`.
* `n54_a_thm18` (Theorem 18 of v25): the cases `X = 2` of Theorem 9 (v20) and Theorem 14 (v22),
  where the sums stop at `n = 0` (`n47_thm9`, `n51_thm14` at `M = 1`), and the identities of
  Theorem 11 (v21) at `X = 1` and `X = 3` (`A = A₀ = 1` at `X = 1`; `A = 3`, `A₀ = 0` at `X = 3`),
  from Theorem 282 of v254 (`n50_t282`) at `a = ½` and `a = ½ + x₀`.
* `n54_a_lemmaJ` (Lemma J of v27): Lemma J of v23 for `0 < x ≤ 1` (`n43_lemmaJ`).
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47 MockTheta.N50
  MockTheta.N51 MockTheta.N43 QSeries.Modular

/-! ### Lemma R3′ -/

/-- **Lemma R3′** of v25: for real `0 < x₀ ≤ 1` and every `u` continuous at `x₀`, the integrals
`I(u)`, `J(u)` of v12 over `L = e^{−10°·i}ℝ`, with Faddeev's `Φ_b`, are continuous in `x` at
`x₀`; in particular for `u ∈ {±1/(2b), b ± 1/(2b)}`.

Scope: continuity in a full neighbourhood of `x₀` (the text: on `Im x ≥ 0`), for `u` continuous
at `x₀` (the text: continuous and bounded near `x₀`). `I`, `J` are `n29_FI (π/18)`,
`n29_FJ (π/18)`. The proof is `n47_lemmaR3` (Proposition E of v30), valid for every `x₀ > 0`;
the bound `x₀ ≤ 1` is not used.
[formalises: v25 Lemma R3′] -/
theorem n54_a_lemmaR3 {x₀ : ℝ} (hx₀ : 0 < x₀) (_hx₁ : x₀ ≤ 1) :
    (∀ u : ℂ → ℂ, ContinuousAt u x₀ →
      ContinuousAt (fun x ↦ n29_FI (π / 18) x (u x)) x₀ ∧
      ContinuousAt (fun x ↦ n29_FJ (π / 18) x (u x)) x₀) ∧
    ContinuousAt (fun x ↦ 1 / (2 * z9_b x)) x₀ ∧
    ContinuousAt (fun x ↦ -(1 / (2 * z9_b x))) x₀ ∧
    ContinuousAt (fun x ↦ z9_b x + 1 / (2 * z9_b x)) x₀ ∧
    ContinuousAt (fun x ↦ z9_b x - 1 / (2 * z9_b x)) x₀ :=
  n47_lemmaR3 hx₀

/-! ### Theorem 18 -/

lemma n54_a_q0_two : n47_q0 2 = -1 := by
  rw [n47_q0, show (2 * π * I / ((2 : ℕ) : ℂ)) = π * I by push_cast; ring,
    Complex.exp_pi_mul_I]

lemma n54_a_q0_one : n47_q0 1 = 1 := by
  rw [n47_q0, show (2 * π * I / ((1 : ℕ) : ℂ)) = 2 * π * I by push_cast; ring,
    Complex.exp_two_pi_mul_I]

/-- `ω = e^{2πi/3}`: `ω³ = 1` and `1 + ω + ω² = 0`. -/
lemma n54_a_omega : n47_q0 3 ^ 3 = 1 ∧ 1 + n47_q0 3 + n47_q0 3 ^ 2 = 0 := by
  have h3 : n47_q0 3 ^ 3 = 1 := by
    rw [n47_q0, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * π * I / ((3 : ℕ) : ℂ)) =
      2 * π * I by push_cast; field_simp, Complex.exp_two_pi_mul_I]
  refine ⟨h3, ?_⟩
  have hprim : IsPrimitiveRoot (n47_q0 3) 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    simpa [n47_q0] using this
  have hne : n47_q0 3 ≠ 1 := hprim.ne_one (by norm_num)
  have : (n47_q0 3 - 1) * (1 + n47_q0 3 + n47_q0 3 ^ 2) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · exact h

lemma n54_a_P_ne {x₀ : ℝ} (hx₀ : 0 < x₀) : n33_P x₀ ≠ 0 := by
  unfold n33_P qOf
  have h2 : (((√2 : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (mul_ne_zero h2 (n47_b_ne hx₀))

lemma n54_a_b_one : z9_b (n50_t282_x0 1) = 1 := by
  rw [n50_t282_x0, show (1 / ((1 : ℕ) : ℝ)) = 1 by norm_num, n29_b_real one_pos]
  simp

lemma n54_a_x0_one : n50_t282_x0 1 = 1 := by simp [n50_t282_x0]

lemma n54_a_x0_three : n50_t282_x0 3 = 1 / 3 := by simp [n50_t282_x0]

/-- Theorem 282 of v254 at `z = −1` (`a = ½`): `S_X(−1)/3 = P·[J(1/(2b)) − ⅓I(1/(2b)) −
⅓I(−1/(2b))]` for odd `X`. -/
lemma n54_a_t282_half {X : ℕ} (hX : Odd X) :
    n50_t282_S X (-1) / 3 = n33_P (n50_t282_x0 X) *
      (n29_FJ (π / 18) (n50_t282_x0 X) (1 / (2 * z9_b (n50_t282_x0 X))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 X) (1 / (2 * z9_b (n50_t282_x0 X))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 X) (-(1 / (2 * z9_b (n50_t282_x0 X))))) := by
  have hz : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hzX : (-1 : ℂ) ^ X = -1 := hX.neg_one_pow
  have hne : 1 - 2 * cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) ^ X ≠ 0 := by
    rw [hz, hzX]; norm_num
  have h := (n50_t282 hX).1 _ hne
  have he : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [hz, hzX, he] at h
  set b := z9_b (n50_t282_x0 X)
  have e1 : ((1 / 2 : ℝ) : ℂ) / b = 1 / (2 * b) := by push_cast; ring
  have e2 : (((1 / 2 : ℝ) : ℂ) - 1) / b = -(1 / (2 * b)) := by push_cast; ring
  rw [e1, e2] at h
  rw [show (1 : ℂ) - 2 * -1 = 3 by norm_num] at h
  rw [h]
  linear_combination (-(n33_P (n50_t282_x0 X) *
    (n29_FJ (π / 18) (n50_t282_x0 X) (1 / (2 * b)) -
      (n29_FI (π / 18) (n50_t282_x0 X) (-(1 / (2 * b))) -
        -1 * n29_FI (π / 18) (n50_t282_x0 X) (1 / (2 * b))) / 3))) * I_sq

/-- Theorem 282 of v254 at `z = −q₀` (`a = ½ + x₀`): `q₀·S_X(−q₀)/3 =
e^{πi/X}·P·[J(b + 1/(2b)) − ⅓I(b + 1/(2b)) − ⅓I(b − 1/(2b))]` for odd `X`. -/
lemma n54_a_t282_half_add {X : ℕ} (hX : Odd X) :
    n47_q0 X * n50_t282_S X (-n47_q0 X) / 3 =
      cexp (π * I / X) * n33_P (n50_t282_x0 X) *
      (n29_FJ (π / 18) (n50_t282_x0 X) (z9_b (n50_t282_x0 X) + 1 / (2 * z9_b (n50_t282_x0 X))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 X)
          (z9_b (n50_t282_x0 X) + 1 / (2 * z9_b (n50_t282_x0 X))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 X)
          (z9_b (n50_t282_x0 X) - 1 / (2 * z9_b (n50_t282_x0 X)))) := by
  have hX0 : 0 < X := hX.pos
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX0
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
  set x₀ := n50_t282_x0 X with hx₀
  have hx₀c : x₀ = 1 / (X : ℂ) := by simp [hx₀, n50_t282_x0]
  set a : ℂ := 1 / 2 + x₀ with ha
  have hz : cexp (2 * π * I * a) = -n47_q0 X := by
    rw [ha, hx₀c, n47_q0, show 2 * π * I * (1 / 2 + 1 / (X : ℂ)) = π * I + 2 * π * I / X by
      ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hqX : n47_q0 X ^ X = 1 := by
    rw [n47_q0, ← Complex.exp_nat_mul, show (X : ℂ) * (2 * π * I / X) = 2 * π * I by
      field_simp, Complex.exp_two_pi_mul_I]
  have hzX : (-n47_q0 X) ^ X = -1 := by rw [neg_pow, hqX, hX.neg_one_pow, mul_one]
  have hne : 1 - 2 * cexp (2 * π * I * a) ^ X ≠ 0 := by rw [hz, hzX]; norm_num
  have h := (n50_t282 hX).1 a hne
  rw [hz, hzX] at h
  have hP0 : 0 < (1 / X : ℝ) := by positivity
  set b := z9_b x₀ with hb
  have hb0 : b ≠ 0 := n47_b_ne hP0
  have hsq : b ^ 2 = x₀ := by
    rw [hb, hx₀, n50_t282_x0, n29_b_real hP0, ← ofReal_pow, Real.sq_sqrt hP0.le]
  have e1 : a / b = b + 1 / (2 * b) := by
    rw [ha, ← hsq]; field_simp; ring
  have e2 : (a - 1) / b = b - 1 / (2 * b) := by
    rw [ha, ← hsq]; field_simp; ring
  rw [e1, e2, show (1 : ℂ) - 2 * -1 = 3 by norm_num] at h
  have he : n47_q0 X * cexp (-(π * I * a)) = -I * cexp (π * I / X) := by
    rw [n47_q0, ← Complex.exp_add, ha, hx₀c,
      show 2 * π * I / X + -(π * I * (1 / 2 + 1 / (X : ℂ))) = -(π / 2 * I) + π * I / X by
        ring, Complex.exp_add, Complex.exp_neg (π / 2 * I), Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have key : n47_q0 X * (I * n33_P x₀ * cexp (-(π * I * a))) =
      cexp (π * I / X) * n33_P x₀ := by
    have : n47_q0 X * (I * n33_P x₀ * cexp (-(π * I * a))) =
        I * n33_P x₀ * (n47_q0 X * cexp (-(π * I * a))) := by ring
    rw [this, he]; linear_combination (-(cexp (π * I / X) * n33_P x₀)) * I_sq
  rw [show n47_q0 X * n50_t282_S X (-n47_q0 X) / 3 =
    n47_q0 X * (n50_t282_S X (-n47_q0 X) / 3) by ring, h]
  linear_combination (n29_FJ (π / 18) x₀ (b + 1 / (2 * b)) -
    (n29_FI (π / 18) x₀ (b - 1 / (2 * b)) - -1 * n29_FI (π / 18) x₀ (b + 1 / (2 * b))) / 3) * key

lemma n54_a_S1 (z : ℂ) : n50_t282_S 1 z = 1 := by simp [n50_t282_S]

lemma n54_a_S3_neg_one : n50_t282_S 3 (-1) = 3 := by
  have h3 := n54_a_omega.1
  simp only [n50_t282_S, Finset.sum_range_succ, Finset.sum_range_zero, n47_poch_neg,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num
  linear_combination (n47_q0 3 ^ 3 + n47_q0 3 ^ 2 + n47_q0 3 + 2) * h3

lemma n54_a_S3_neg_omega : n47_q0 3 * n50_t282_S 3 (-n47_q0 3) = 0 := by
  have h3 := n54_a_omega.1
  have hs := n54_a_omega.2
  simp only [n50_t282_S, Finset.sum_range_succ, Finset.sum_range_zero, n47_poch_neg,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  linear_combination (n47_q0 3 ^ 6 + n47_q0 3 ^ 5 + n47_q0 3 ^ 4 + 2 * n47_q0 3 ^ 3 +
    n47_q0 3 ^ 2 + 1) * h3 + hs

/-- **Theorem 18** of v25 (the formulas at roots of unity for `X = 1, 2, 3`), with
`P = 2^{−1/2}e^{π²/(12t) + t/6}/b`, `t = −2πi/X`, `b = X^{−1/2}`:
(a) `X = 2` (`q₀ = −1`, the sums stop at `n = 0`): `1 = P·[J(1/(2b)) + I(1/(2b)) − I(−1/(2b))]`
and `−1 = i·P·[J(b + 1/(2b)) + I(b + 1/(2b)) − I(b − 1/(2b))]`;
(c) `X = 2`, `z = e^{2πia}`: `1 = i·P·e^{−πia}·[J(a/b) − I((a−1)/b) + z²·I(a/b)]`;
(b) `X = 1` (`b = 1`): `⅓ = P·[J(½) − ⅓I(½) − ⅓I(−½)]`, `⅓ = −P·[J(3/2) − ⅓I(3/2) − ⅓I(½)]`;
`X = 3`: `1 = P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]` and
`J(b + 1/(2b)) = ⅓·[I(b + 1/(2b)) + I(b − 1/(2b))]`.

Scope: the identities between the values and the integrals; in (b) the radial limits
`lim ψ₁*(rq₀)`, `lim ψ₀*(rq₀)` (the odd-root rule of v3 at `X = 1, 3`) are not formalised, the
left sides are the values `A/3`, `A₀/3` of the text (`A = A₀ = 1` at `X = 1`, `A = 3`, `A₀ = 0`
at `X = 3`). In (a) the left sides are the radial limits by Lemma R1 (`n47_lemmaR1`). (a), (c)
are `n47_thm9`, `n51_thm14` at `M = 1` (`a ≤ 1` real in (c); the text: `0 < a < 1`); (b) is
Theorem 282 of v254 (`n50_t282`) at `a = ½`, `a = ½ + 1/X`. `I`, `J` are `n29_FI (π/18)`,
`n29_FJ (π/18)` at real `x₀ = 1/X`, `P = n33_P x₀`.
[formalises: v25 Theorem 18 (a, c and the identities of b)] -/
theorem n54_a_thm18 :
    (1 = n33_P (n47_x0 1) * (n29_FJ (π / 18) (n47_x0 1) (1 / (2 * z9_b (n47_x0 1))) +
        n29_FI (π / 18) (n47_x0 1) (1 / (2 * z9_b (n47_x0 1))) -
        n29_FI (π / 18) (n47_x0 1) (-(1 / (2 * z9_b (n47_x0 1))))) ∧
      -1 = I * n33_P (n47_x0 1) *
        (n29_FJ (π / 18) (n47_x0 1) (z9_b (n47_x0 1) + 1 / (2 * z9_b (n47_x0 1))) +
        n29_FI (π / 18) (n47_x0 1) (z9_b (n47_x0 1) + 1 / (2 * z9_b (n47_x0 1))) -
        n29_FI (π / 18) (n47_x0 1) (z9_b (n47_x0 1) - 1 / (2 * z9_b (n47_x0 1))))) ∧
    (∀ a : ℝ, a ≤ 1 → 1 = I * n33_P (n47_x0 1) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_x0 1) (a / z9_b (n47_x0 1)) -
          n29_FI (π / 18) (n47_x0 1) ((a - 1) / z9_b (n47_x0 1)) +
          cexp (2 * π * I * a) ^ 2 * n29_FI (π / 18) (n47_x0 1) (a / z9_b (n47_x0 1)))) ∧
    (1 / 3 = n33_P 1 * (n29_FJ (π / 18) 1 (1 / 2) - 1 / 3 * n29_FI (π / 18) 1 (1 / 2) -
        1 / 3 * n29_FI (π / 18) 1 (-(1 / 2))) ∧
      1 / 3 = -n33_P 1 * (n29_FJ (π / 18) 1 (3 / 2) - 1 / 3 * n29_FI (π / 18) 1 (3 / 2) -
        1 / 3 * n29_FI (π / 18) 1 (1 / 2)) ∧
      1 = n33_P (n50_t282_x0 3) *
        (n29_FJ (π / 18) (n50_t282_x0 3) (1 / (2 * z9_b (n50_t282_x0 3))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 3) (1 / (2 * z9_b (n50_t282_x0 3))) -
        1 / 3 * n29_FI (π / 18) (n50_t282_x0 3) (-(1 / (2 * z9_b (n50_t282_x0 3))))) ∧
      n29_FJ (π / 18) (n50_t282_x0 3) (z9_b (n50_t282_x0 3) + 1 / (2 * z9_b (n50_t282_x0 3))) =
        1 / 3 * (n29_FI (π / 18) (n50_t282_x0 3)
          (z9_b (n50_t282_x0 3) + 1 / (2 * z9_b (n50_t282_x0 3))) +
        n29_FI (π / 18) (n50_t282_x0 3)
          (z9_b (n50_t282_x0 3) - 1 / (2 * z9_b (n50_t282_x0 3))))) := by
  have h9 := n47_thm9 (M := 1) one_pos
  simp only [Finset.sum_range_one, pow_zero, one_mul, qPochhammer_zero, mul_one, n54_a_q0_two,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, pow_one] at h9
  have hi : cexp (π * I / (2 * ((1 : ℕ) : ℂ))) = I := by
    rw [show π * I / (2 * ((1 : ℕ) : ℂ)) = (π / 2 : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  refine ⟨⟨h9.1, ?_⟩, fun a ha ↦ ?_, ?_⟩
  · have h2 := h9.2
    rw [hi] at h2
    exact h2
  · have h := n51_thm14 (M := 1) one_pos ha
    simpa only [Finset.sum_range_one, pow_zero, one_mul, qPochhammer_zero, mul_one,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv] using h
  · have hb1 : (1 : ℂ) + 1 / (2 * 1) = 3 / 2 := by norm_num
    have hb2 : (1 : ℂ) - 1 / (2 * 1) = 1 / 2 := by norm_num
    have hb3 : (1 : ℂ) / (2 * 1) = 1 / 2 := by norm_num
    have h1 := n54_a_t282_half (X := 1) odd_one
    rw [n54_a_S1, n54_a_b_one, n54_a_x0_one, hb3] at h1
    have h2 := n54_a_t282_half_add (X := 1) odd_one
    rw [n54_a_S1, n54_a_b_one, n54_a_x0_one, hb1, hb2, n54_a_q0_one,
      show cexp (π * I / ((1 : ℕ) : ℂ)) = -1 by
        rw [show π * I / ((1 : ℕ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]] at h2
    have h3 := n54_a_t282_half (X := 3) (by decide)
    rw [n54_a_S3_neg_one] at h3
    have h4 := n54_a_t282_half_add (X := 3) (by decide)
    rw [n54_a_S3_neg_omega] at h4
    have hP : cexp (π * I / ((3 : ℕ) : ℂ)) * n33_P (n50_t282_x0 3) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (n54_a_P_ne (x₀ := 1 / (3 : ℕ)) (by norm_num))
    refine ⟨h1, by linear_combination h2, by rw [← h3]; norm_num, ?_⟩
    have h5 := (mul_eq_zero.1 (h4.symm.trans (by norm_num))).resolve_left hP
    linear_combination h5

/-! ### Lemma J of v27 -/

/-- **Lemma J** of v27 (Lemma J of v23 for `0 < x ≤ 1`, with the contour turned for each `x`):
for real `0 < x ≤ 1` (`b = √x`), `0 < a < 1` and the kernel integral `J(a/b)` of v12 along
`L = e^{−iδ}ℝ`, `0 < δ < 90°`, with Faddeev's `Φ_b`:
`J(a/b) = ∫_ℝ e^{−πiy² + 2πay/b}/(Φ_b(y)(1 + e^{2πy/b})) dy`, `|J(a/b)| ≤ b/(2 sin πa)` and
`|P·J(a/b)| ≤ 1/(2√2·sin πa)`; the bound is uniform in `x`.

Scope: `n43_lemmaJ`, which holds for every real `x > 0`; the bound `x ≤ 1` is not used.
`J = n29_FJ δ x`, `P = n33_P x`, `1/Φ_b` on `ℝ` is `n34_e_iPhi x`.
[formalises: v27 Lemma J] -/
theorem n54_a_lemmaJ {x δ a : ℝ} (hx : 0 < x) (_hx1 : x ≤ 1) (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (ha0 : 0 < a) (ha1 : a < 1) :
    n29_FJ δ x (a / z9_b x) = ∫ y : ℝ, cexp (-(π * I * y ^ 2) + 2 * π * (a / z9_b x) * y) *
      MockTheta.N34.n34_e_iPhi x y / (1 + cexp (2 * π * y / z9_b x)) ∧
    ‖n29_FJ δ x (a / z9_b x)‖ ≤ Real.sqrt x / (2 * Real.sin (π * a)) ∧
    ‖n33_P x * n29_FJ δ x (a / z9_b x)‖ ≤ 1 / (2 * Real.sqrt 2 * Real.sin (π * a)) :=
  n43_lemmaJ hx hδ hδ2 ha0 ha1

end MockTheta.N54
