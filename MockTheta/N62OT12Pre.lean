module

public import MockTheta.N51T10Fin
public import MockTheta.N54AR
import Mathlib.Tactic

/-!
# v21 Theorem 12 (values): the period sums `A/3`, `A₀/3` at odd `X` as `X → ∞`

Notation of v21: `X` odd, `q₀ = e^{2πi/X}` (`n47_q0 X`), `x = 1/X`,
`A = Σ_{n<X} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`, `A₀ = Σ_{n<X} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`
(`n62_o_A`, `n62_o_A0`; they are `n50_t282_S X (−1)` and `q₀·n50_t282_S X (−q₀)`),
`Lead(x) = 3^{−1/4}(1/(2x))^{1/2}e^{Cl/(2πx)}e^{i(2π/3 − π/(6x))}` (`n51_Lead`, Theorem 10 of v20).

* `n62_o_t12_values`: as `X → ∞` through odd integers, `A/3 = ⅓·Lead(1/X)·(1 + O(1/X))` and
  `A₀/3 = ⅓·e^{2πi/3}·Lead(1/X)·(1 + O(1/X))`.

The proof is that of v21 §3: the identities `A/3 = P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]` and
`A₀/3 = e^{πi/X}P·[J(b + 1/(2b)) − ⅓I(b + 1/(2b)) − ⅓I(b − 1/(2b))]` (Theorem 282 of v254 at
`a = ½`, `½ + 1/X`: `n54_a_t282_half`, `n54_a_t282_half_add`), Theorem 6 of v19 at real `x`
(`n51_thm6`), Lemma J of v23 (`n51_PJ_bounds`) and the algebra of Theorem 10 (`n51_t10_core`).
-/

@[expose] public section

open Complex Finset Filter
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N33 MockTheta.N29 MockTheta.N47 MockTheta.N50 MockTheta.N51 MockTheta.N54
  MockTheta.Z9

/-- `A = Σ_{n<X} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`. -/
def n62_o_A (X : ℕ) : ℂ :=
  ∑ n ∈ range X, (-1) ^ n * n47_q0 X ^ (n * (n + 1) / 2) * (-n47_q0 X; n47_q0 X)_n

/-- `A₀ = Σ_{n<X} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`. -/
def n62_o_A0 (X : ℕ) : ℂ :=
  ∑ n ∈ range X, (-1) ^ n * n47_q0 X ^ ((n + 1) * (n + 2) / 2) * (-n47_q0 X; n47_q0 X)_n

lemma n62_o_A_eq (X : ℕ) : n62_o_A X = n50_t282_S X (-1) := rfl

lemma n62_o_A0_eq (X : ℕ) : n62_o_A0 X = n47_q0 X * n50_t282_S X (-n47_q0 X) := by
  rw [n62_o_A0, n50_t282_S, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [n47_tri_succ, pow_add, neg_pow, pow_succ (n47_q0 X) n]
  ring

/-- The two identities of Theorem 11 (from Theorem 282 of v254), at the real point `x = 1/X`. -/
lemma n62_o_ident {X : ℕ} (hX : Odd X) :
    n62_o_A X / 3 = n33_P ((1 / X : ℝ) : ℂ) *
      (n29_FJ (π / 18) ((1 / X : ℝ) : ℂ) (1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ) (1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ) (-(1 / (2 * z9_b ((1 / X : ℝ) : ℂ))))) ∧
    n62_o_A0 X / 3 = cexp (π * I * ((1 / X : ℝ) : ℂ)) * n33_P ((1 / X : ℝ) : ℂ) *
      (n29_FJ (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) - 1 / (2 * z9_b ((1 / X : ℝ) : ℂ)))) := by
  refine ⟨n54_a_t282_half hX, ?_⟩
  rw [n62_o_A0_eq, n54_a_t282_half_add hX]
  have e : (π : ℂ) * I / X = π * I * ((1 / X : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  rfl

/-- **Theorem 12 of v21 for the values `A/3`, `A₀/3`**: there are `K` and `X₀` such that for
every odd `X ≥ X₀`, `|A/3 − Lead(1/X)/3| ≤ (K/X)·|Lead(1/X)|` and
`|A₀/3 − e^{2πi/3}Lead(1/X)/3| ≤ (K/X)·|Lead(1/X)|`. -/
theorem n62_o_t12_values :
    ∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      ‖n62_o_A X / 3 - n51_Lead (1 / X) / 3‖ ≤ K / X * ‖n51_Lead (1 / X)‖ ∧
      ‖n62_o_A0 X / 3 - cexp (2 * π * I / 3) * n51_Lead (1 / X) / 3‖ ≤
        K / X * ‖n51_Lead (1 / X)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, x₁, hx₁, h6⟩ := n51_thm6 (δ := π / 18) (by positivity) (by linarith)
  obtain ⟨K, hK⟩ := n51_t10_core (B := 3) (C := |C|) (by norm_num) (abs_nonneg _)
  set xm := min x₁ (1 / 4) with hxm
  have hxm0 : 0 < xm := by positivity
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (1 / xm)
  refine ⟨K + π * (1 + K), X₀, fun X hX hXX ↦ ?_⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX.pos
  have hX0r : (X₀ : ℝ) ≤ X := by exact_mod_cast hXX
  set x : ℝ := 1 / X with hxdef
  have hx : 0 < x := by positivity
  have hxle : x ≤ xm := by
    rw [hxdef, div_le_iff₀ hXr]
    rw [div_lt_iff₀ hxm0] at hX₀
    nlinarith
  have hx1 : x ≤ x₁ := hxle.trans (min_le_left _ _)
  have hx4 : x ≤ 1 / 4 := hxle.trans (min_le_right _ _)
  have hx2 : x ≤ 1 / 2 := by linarith
  obtain ⟨g1, g0, d1, d0⟩ := h6 x hx hx1
  have hCa : ∀ y : ℂ, C * x * ‖y‖ ≤ |C| * x * ‖y‖ := fun y ↦ by
    gcongr; exact le_abs_self C
  obtain ⟨T1, T0⟩ := n62_o_ident hX
  rw [← hxdef] at T1 T0
  have hPJ := n51_PJ_bounds hx hx4
  have hu1 : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [show 2 * (π : ℂ) * I / 3 = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hu2 : ‖-cexp (-(2 * π * I / 3))‖ = 1 := by
    rw [norm_neg, show -(2 * (π : ℂ) * I / 3) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hLpos : 0 < ‖n51_Lead x‖ := by
    have := n51_x_Lead_ge hx hx2
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 4) : ℝ) / (2 * π) := by positivity
    nlinarith [norm_nonneg (n51_Lead x)]
  have hKx' : (K + π * (1 + K)) / X = (K + π * (1 + K)) * x := by rw [hxdef]; ring
  rw [hKx']
  -- the core estimate for `S = 3·(A/3)` and for the bracket of `A₀`
  have c1 := hK x hx hx2 (n62_o_A X) (3 * (n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x))))
    (-n29_FI (π / 18) x (1 / (2 * z9_b x))) (n29_FI (π / 18) x (-(1 / (2 * z9_b x))))
    1 (-1) (by simp) (by simp)
    (by linear_combination 3 * T1)
    (by rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]; linarith [hPJ.1])
    (by rw [one_mul]; exact g1.trans (hCa _))
    (by rw [show -n29_FI (π / 18) x (1 / (2 * z9_b x)) - -1 * n51_Md x =
          -(n29_FI (π / 18) x (1 / (2 * z9_b x)) - n51_Md x) by ring, norm_neg]
        exact d1.trans (hCa _))
  set S0 := n33_P x * (3 * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
      n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
      n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x))) with hS0
  have c0 := hK x hx hx2 S0
    (3 * (n33_P x * n29_FJ (π / 18) x (z9_b x + 1 / (2 * z9_b x))))
    (-n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)))
    (n29_FI (π / 18) x (z9_b x - 1 / (2 * z9_b x)))
    (cexp (2 * π * I / 3)) (-cexp (-(2 * π * I / 3))) hu1 hu2
    (by rw [hS0]; ring)
    (by rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]; linarith [hPJ.2])
    (g0.trans (hCa _))
    (by rw [show -n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
          -cexp (-(2 * π * I / 3)) * n51_Md x =
          -(n29_FI (π / 18) x (z9_b x + 1 / (2 * z9_b x)) -
            cexp (-(2 * π * I / 3)) * n51_Md x) by ring, norm_neg]
        exact d0.trans (hCa _))
  have hK0 : 0 ≤ K := by
    have h0 : 0 ≤ K * x * ‖n51_Lead x‖ := (norm_nonneg _).trans c1
    by_contra hneg; push Not at hneg
    have : K * x * ‖n51_Lead x‖ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hx) hLpos
    linarith
  have hL0 : 0 ≤ ‖n51_Lead x‖ := norm_nonneg _
  constructor
  · rw [one_mul] at c1
    have e : n62_o_A X / 3 - n51_Lead x / 3 = (n62_o_A X - n51_Lead x) / 3 := by ring
    rw [e, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have : 0 ≤ π * (1 + K) * x * ‖n51_Lead x‖ := by positivity
    have h3 : 0 ≤ K * x * ‖n51_Lead x‖ := by positivity
    nlinarith
  · have hA0 : n62_o_A0 X = cexp (π * I * x) * S0 := by
      rw [show n62_o_A0 X = 3 * (n62_o_A0 X / 3) by ring, T0, hS0]; ring
    have hSn : ‖S0‖ ≤ (1 + K * x) * ‖n51_Lead x‖ := by
      have := norm_sub_norm_le S0 (cexp (2 * π * I / 3) * n51_Lead x)
      rw [norm_mul (cexp (2 * π * I / 3)) (n51_Lead x), hu1, one_mul] at this
      nlinarith
    have e : n62_o_A0 X / 3 - cexp (2 * π * I / 3) * n51_Lead x / 3 =
        ((S0 - cexp (2 * π * I / 3) * n51_Lead x) + (cexp (π * I * x) - 1) * S0) / 3 := by
      rw [hA0]; ring
    rw [e, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have he := n51_norm_exp_pix_sub x hx.le
    have hKx1 : K * x ≤ K := by
      have : x ≤ 1 := by linarith
      nlinarith
    have hsum : ‖(S0 - cexp (2 * π * I / 3) * n51_Lead x) + (cexp (π * I * x) - 1) * S0‖ ≤
        (K + π * (1 + K)) * x * ‖n51_Lead x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc ‖S0 - cexp (2 * π * I / 3) * n51_Lead x‖ + ‖cexp (π * I * x) - 1‖ * ‖S0‖
          ≤ K * x * ‖n51_Lead x‖ + π * x * ((1 + K * x) * ‖n51_Lead x‖) := by gcongr
        _ ≤ K * x * ‖n51_Lead x‖ + π * x * ((1 + K) * ‖n51_Lead x‖) := by gcongr
        _ = (K + π * (1 + K)) * x * ‖n51_Lead x‖ := by ring
    have : 0 ≤ (K + π * (1 + K)) * x * ‖n51_Lead x‖ := by positivity
    linarith

end MockTheta.N62
