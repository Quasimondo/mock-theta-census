module

public import MockTheta.N50C121
import Mathlib.Tactic

/-!
# v258 Observation M104 (proved by v259 Corollary 121)

At `x = 1/X`, `X` odd, with `I = n29_FI δ x`, `b = z9_b x` and `ω_X = e^{3πi(X−5)/5}`:
`φ·I(b) = ω_X·I(b + 1/b)` (`N50.n50_cor121_two`), `ω_X⁵ = 1`, `I(b − 1/b) = (φ/ω_X − 1)·I(b)`,
`c_X(1/X) = (ω_X − 1)·I(b + 1/b)`; for `5 ∣ X`: `c_X(1/X) = 0` and `I(b + n/b) = φⁿ·I(b)` for all
`n ∈ ℤ`; for `5 ∤ X`: `|c_X(1/X)| = |ω_X − 1|·|I(b + 1/b)|` with `|ω_X − 1| = 2 sin(π/5)`
(`X ≡ ±1 mod 10`) or `2 sin(2π/5)` (`X ≡ ±3 mod 10`).

The recurrence `I(b + (n+1)/b) = I(b + n/b) + I(b + (n−1)/b)` is Lemma P344 at `a = 1/X`
(`N46.n46_lemmaP350` with `θ = 0`).
-/

@[expose] public section

open Complex MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N50
open scoped Real

noncomputable section

namespace MockTheta.N76

/-- `ω_X = e^{3πi(X−5)/5}`. -/
def n76_omega (X : ℕ) : ℂ := cexp (3 * π * I * (X - 5) / 5)

lemma n76_m104_omega_pow (X : ℕ) (hX : Odd X) : n76_omega X ^ 5 = 1 := by
  obtain ⟨t, rfl⟩ := hX
  rw [n76_omega, ← Complex.exp_nat_mul]
  rw [show ((5 : ℕ) : ℂ) * (3 * π * I * (((2 * t + 1 : ℕ) : ℂ) - 5) / 5) =
    ((3 * t - 6 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

lemma n76_m104_omega_ne (X : ℕ) : n76_omega X ≠ 0 := Complex.exp_ne_zero _

/-- `ω_X = 1` iff `5 ∣ X`, for odd `X`. -/
lemma n76_m104_omega_one {X : ℕ} (hX : Odd X) : n76_omega X = 1 ↔ 5 ∣ X := by
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  rw [n76_omega, Complex.exp_eq_one_iff]
  have key : ∀ n : ℤ, (3 * π * I * ((X : ℂ) - 5) / 5 = n * (2 * π * I) ↔
      3 * ((X : ℤ) - 5) = 10 * n) := by
    intro n
    constructor
    · intro h
      have : ((3 * ((X : ℤ) - 5) : ℤ) : ℂ) = ((10 * n : ℤ) : ℂ) := by
        push_cast; apply mul_left_cancel₀ hπ; linear_combination 5 * h
      exact_mod_cast this
    · intro h
      have : ((3 * ((X : ℤ) - 5) : ℤ) : ℂ) = ((10 * n : ℤ) : ℂ) := by rw [h]
      push_cast at this
      linear_combination (π * I / 5) * this
  simp only [key]
  obtain ⟨t, ht⟩ := hX
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h; exact ⟨3 * ((X : ℤ) - 5) / 10, by omega⟩

lemma n76_m104_abs_sin (x : ℝ) (n : ℤ) : |Real.sin (x + n * π)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- `|ω_X − 1| = 2|sin(3π(X − 5)/10)|`. -/
lemma n76_m104_norm_sub (X : ℕ) :
    ‖n76_omega X - 1‖ = 2 * |Real.sin (3 * π * (X - 5) / 10)| := by
  set θ : ℝ := 3 * π * (X - 5) / 10
  have h : n76_omega X - 1 = cexp (θ * I) * (2 * I * Real.sin θ) := by
    rw [n76_omega, Complex.ofReal_sin, Complex.sin]
    have e1 : cexp (θ * I) * cexp (-(θ * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have e2 : cexp (θ * I) * cexp (θ * I) = cexp (3 * π * I * ((X : ℂ) - 5) / 5) := by
      rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
    rw [← e2]
    have e1' : cexp (θ * I) * cexp (-(θ : ℂ) * I) = 1 := by rw [neg_mul]; exact e1
    linear_combination e1' + (cexp (θ * I) ^ 2 - cexp (θ * I) * cexp (-(θ : ℂ) * I)) * I_sq
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_I,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

lemma n76_m104_sin_one {X : ℕ} (h : X % 10 = 1 ∨ X % 10 = 9) :
    |Real.sin (3 * π * (X - 5) / 10)| = Real.sin (π / 5) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X = 10 * k + X % 10 := ⟨X / 10, by omega⟩
  have hs : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rcases h with h | h <;> rw [hk, h] <;> push_cast
  · rw [show 3 * π * (10 * (k : ℝ) + 1 - 5) / 10 = -(π / 5) + ((3 * k - 1 : ℤ) : ℝ) * π by
      push_cast; ring, n76_m104_abs_sin, Real.sin_neg, abs_neg, abs_of_pos hs]
  · rw [show 3 * π * (10 * (k : ℝ) + 9 - 5) / 10 = π / 5 + ((3 * k + 1 : ℤ) : ℝ) * π by
      push_cast; ring, n76_m104_abs_sin, abs_of_pos hs]

lemma n76_m104_sin_three {X : ℕ} (h : X % 10 = 3 ∨ X % 10 = 7) :
    |Real.sin (3 * π * (X - 5) / 10)| = Real.sin (2 * π / 5) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, X = 10 * k + X % 10 := ⟨X / 10, by omega⟩
  have hs : 0 < Real.sin (2 * π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rcases h with h | h <;> rw [hk, h] <;> push_cast
  · rw [show 3 * π * (10 * (k : ℝ) + 3 - 5) / 10 = 2 * π / 5 + ((3 * k - 1 : ℤ) : ℝ) * π by
      push_cast; ring, n76_m104_abs_sin, abs_of_pos hs]
  · rw [show 3 * π * (10 * (k : ℝ) + 7 - 5) / 10 = -(2 * π / 5) + ((3 * k + 1 : ℤ) : ℝ) * π by
      push_cast; ring, n76_m104_abs_sin, Real.sin_neg, abs_neg, abs_of_pos hs]

/-- The recurrence `I_{n+1} = I_n + I_{n−1}` for `I_n = I(b + n/b)` at `x = 1/X`. -/
lemma n76_m104_rec {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) (n : ℤ) :
    n29_FI δ (n46_xX X) (z9_b (n46_xX X) + (n + 1 : ℤ) / z9_b (n46_xX X)) =
      n29_FI δ (n46_xX X) (z9_b (n46_xX X) + n / z9_b (n46_xX X)) +
        n29_FI δ (n46_xX X) (z9_b (n46_xX X) + (n - 1 : ℤ) / z9_b (n46_xX X)) := by
  have hX1 : 1 ≤ X := hX.pos
  have hx := n50_c121_xX_pos hX1
  have hb : z9_b (n46_xX X : ℂ) ≠ 0 := MockTheta.N47.n47_b_ne hx
  have hbb : z9_b (n46_xX X : ℂ) * z9_b (n46_xX X : ℂ) = 1 / X := by
    rw [n29_b_real hx, ← Complex.ofReal_mul, Real.mul_self_sqrt hx.le]; simp [n46_xX]
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  have e : ∀ k : ℤ, ((((1 : ℝ) / X : ℝ) : ℂ) + k) / z9_b (n46_xX X) =
      z9_b (n46_xX X) + k / z9_b (n46_xX X) := by
    intro k
    rw [add_div]; congr 1
    rw [div_eq_iff hb, hbb]; push_cast; ring
  have hz : cexp (((0 : ℝ) : ℂ) * I) = cexp (2 * π * (((1 : ℝ) / X : ℝ) : ℂ) * X * I) := by
    rw [show 2 * π * (((1 : ℝ) / X : ℝ) : ℂ) * X * I = ((1 : ℤ) : ℂ) * (2 * π * I) by
      push_cast; field_simp, Complex.exp_int_mul_two_pi_mul_I]
    simp
  have h := (n46_lemmaP350 hX hδ0 hδ ((1 : ℝ) / X) 0 (by simp [Real.pi_pos.le]) hz
    (fun n ↦ n29_FI δ (n46_xX X) ((((1 : ℝ) / X : ℝ) + n) / z9_b (n46_xX X)))
    (fun n ↦ rfl)).2.1 n
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, inv_one, one_mul] at h
  rw [e, e, e] at h
  push_cast at h ⊢
  exact h

/-- **v258 Observation M104** (proved in v259 Corollary 121). For every odd `X`, at `x = 1/X`,
with `ω_X = e^{3πi(X−5)/5}`: `φ·I(b) = ω_X·I(b + 1/b)`, `ω_X⁵ = 1`,
`I(b − 1/b) = (φ/ω_X − 1)·I(b)` and `c_X(1/X) = (ω_X − 1)·I(b + 1/b)`. If `5 ∣ X`, then
`c_X(1/X) = 0` and `I(b + n/b) = φⁿ·I(b)` for all `n ∈ ℤ`; if `5 ∤ X`, then
`|c_X(1/X)| = |ω_X − 1|·|I(b + 1/b)|` with `|ω_X − 1| = 2 sin(π/5)` for `X ≡ ±1 (mod 10)` and
`2 sin(2π/5)` for `X ≡ ±3 (mod 10)`.

Scope: `x = 1/X` is `N46.n46_xX X`, `I = n29_FI δ x` (any `0 < δ < π/2`), `b = z9_b x`,
`c_X = N50.n50_cX δ X` (as in `N50.n50_cor121_three`); every odd `X ≥ 1` (the text: `X ≥ 3`).
The text's "equivalently `I(b − 1/b) = (ω_X/φ − 1)·I(b)`" is corrected to `(φ/ω_X − 1)`
(`φ·ω_X⁻¹`; at `5 ∣ X` the text's form would give `φ⁻¹ − 1` instead of `φ − 1 = φ⁻¹`).
The numerical evidence (quadrature, check 6) and the consequence for `F` (check 7) are not
formalised.
[formalises: v258 Observation M104] -/
theorem n76_obsM104 {X : ℕ} (hX : Odd X) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2) :
    (Real.goldenRatio : ℂ) * n29_FI δ (n46_xX X) (z9_b (n46_xX X)) =
      n76_omega X * n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) ∧
    n76_omega X ^ 5 = 1 ∧
    n29_FI δ (n46_xX X) (z9_b (n46_xX X) - 1 / z9_b (n46_xX X)) =
      ((Real.goldenRatio : ℂ) / n76_omega X - 1) * n29_FI δ (n46_xX X) (z9_b (n46_xX X)) ∧
    n50_cX δ X (1 / X) =
      (n76_omega X - 1) * n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X)) ∧
    (5 ∣ X → n50_cX δ X (1 / X) = 0 ∧ ∀ n : ℤ,
      n29_FI δ (n46_xX X) (z9_b (n46_xX X) + n / z9_b (n46_xX X)) =
        (Real.goldenRatio : ℂ) ^ n * n29_FI δ (n46_xX X) (z9_b (n46_xX X))) ∧
    (¬ 5 ∣ X → ‖n50_cX δ X (1 / X)‖ = ‖n76_omega X - 1‖ *
        ‖n29_FI δ (n46_xX X) (z9_b (n46_xX X) + 1 / z9_b (n46_xX X))‖ ∧
      (X % 10 = 1 ∨ X % 10 = 9 → ‖n76_omega X - 1‖ = 2 * Real.sin (π / 5)) ∧
      (X % 10 = 3 ∨ X % 10 = 7 → ‖n76_omega X - 1‖ = 2 * Real.sin (2 * π / 5))) := by
  have hX1 : 1 ≤ X := hX.pos
  obtain ⟨-, hA, -, -, -⟩ := n50_cor121_two hX1 hδ0 hδ
  have hrec := n76_m104_rec hX hδ0 hδ
  have hck := n50_cX_k hX hδ0 hδ 1
  simp only [Int.cast_one, one_mul] at hck
  have hω0 := n76_m104_omega_ne X
  have hφ : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast Real.goldenRatio_ne_zero
  generalize z9_b ((n46_xX X : ℝ) : ℂ) = b at *
  generalize n29_FI δ ((n46_xX X : ℝ) : ℂ) = F at *
  have hA' : Real.goldenRatio * F b = n76_omega X * F (b + 1 / b) := hA
  have r0 := hrec 0
  simp only [Int.cast_zero, zero_div, add_zero, zero_add, Int.cast_one, zero_sub,
    Int.cast_neg] at r0
  have hm : F (b - 1 / b) = (Real.goldenRatio / n76_omega X - 1) * F b := by
    have e1 : F (b + 1 / b) = Real.goldenRatio / n76_omega X * F b := by
      rw [div_mul_eq_mul_div, eq_div_iff hω0]; linear_combination -hA'
    rw [show b - 1 / b = b + -1 / b by ring]
    linear_combination e1 - r0
  have hc : n50_cX δ X (1 / X) = (n76_omega X - 1) * F (b + 1 / b) := by
    rw [hck]; linear_combination hA'
  refine ⟨hA', n76_m104_omega_pow X hX, hm, hc, fun h5 ↦ ?_, fun h5 ↦ ?_⟩
  · have hω1 : n76_omega X = 1 := (n76_m104_omega_one hX).2 h5
    refine ⟨by rw [hc, hω1, sub_self, zero_mul], ?_⟩
    rw [hω1, one_mul] at hA'
    have hg : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
      exact_mod_cast Real.goldenRatio_sq
    have hg2 : ∀ n : ℤ, (Real.goldenRatio : ℂ) ^ (n + 1) =
        (Real.goldenRatio : ℂ) ^ n + (Real.goldenRatio : ℂ) ^ (n - 1) := by
      intro n
      have e1 : (Real.goldenRatio : ℂ) ^ (n + 1) = (Real.goldenRatio : ℂ) ^ (n - 1) *
          (Real.goldenRatio : ℂ) ^ 2 := by
        rw [← zpow_natCast, ← zpow_add₀ hφ]; congr 1; push_cast; ring
      have e2 : (Real.goldenRatio : ℂ) ^ n = (Real.goldenRatio : ℂ) ^ (n - 1) *
          (Real.goldenRatio : ℂ) := by
        rw [← zpow_add_one₀ hφ]; congr 1; ring
      rw [e1, e2, hg]; ring
    obtain ⟨G, hG⟩ : ∃ G : ℤ → ℂ, ∀ n : ℤ, G n = F (b + (n : ℂ) / b) := ⟨_, fun _ ↦ rfl⟩
    have hGr : ∀ n : ℤ, G (n + 1) = G n + G (n - 1) := fun n ↦ by
      rw [hG, hG, hG]; exact hrec n
    have hG0 : G 0 = F b := by rw [hG]; simp
    have hG1 : G 1 = Real.goldenRatio * F b := by rw [hG, hA']; simp
    have key : ∀ n : ℤ, G n = (Real.goldenRatio : ℂ) ^ n * F b ∧
        G (n + 1) = (Real.goldenRatio : ℂ) ^ (n + 1) * F b := by
      intro n
      induction n using Int.induction_on with
      | zero => exact ⟨by rw [hG0]; simp, by rw [zero_add, hG1]; simp⟩
      | succ i ih =>
        refine ⟨ih.2, ?_⟩
        rw [hGr, show (i : ℤ) + 1 - 1 = i by ring, ih.1, ih.2, hg2 ((i : ℤ) + 1),
          show (i : ℤ) + 1 - 1 = i by ring]
        ring
      | pred i ih =>
        refine ⟨?_, by rw [show -(i : ℤ) - 1 + 1 = -i by ring]; exact ih.1⟩
        have := hGr (-(i : ℤ))
        have e : G (-(i : ℤ) - 1) = G (-(i : ℤ) + 1) - G (-(i : ℤ)) := by
          linear_combination -this
        rw [e, ih.1, ih.2, hg2 (-(i : ℤ))]
        ring
    intro n
    rw [← hG]; exact (key n).1
  · refine ⟨by rw [hc, norm_mul], fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [n76_m104_norm_sub, n76_m104_sin_one h]
    · rw [n76_m104_norm_sub, n76_m104_sin_three h]

end MockTheta.N76
