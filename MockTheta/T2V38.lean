module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# v38 Observation W: the level-60 sine matrix on `span(u₁, u₇)`

`M = (√(2/60)·sin(πab/60))_{1≤a,b≤59}`, `u₁ = e₁ − e₁₁ − e₁₉ − e₂₉ − e₃₁ − e₄₁ − e₄₉ + e₅₉`,
`u₇ = e₇ − e₁₃ + e₁₇ + e₂₃ + e₃₇ + e₄₃ − e₄₇ + e₅₃`, `𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]` with
`s₁ = sin(π/5)`, `s₂ = sin(2π/5)` (v36). Observation W: `M` maps `span(u₁, u₇)` to itself, and
in the basis `(u₁, −u₇)` it is `−𝒮`.

The proof is exact arithmetic in `ℚ(ζ)`, `ζ = e^{πi/60}`: every sine and the square roots
`√2 = ζ¹⁵ + ζ⁻¹⁵`, `√3 = ζ¹⁰ + ζ⁻¹⁰` are written in `ζ`, and each of the `2·59` coordinates is a
polynomial identity modulo `Φ₁₂₀(ζ) = 0` and `ζ¹²⁰ = 1` (`linear_combination`). `Φ₁₂₀(ζ) = 0`
itself is a combination of `ζ⁶⁰ = −1`, `Φ₃(ζ⁴⁰) = 0` and `Φ₅(ζ²⁴) = 0`.
-/

@[expose] public section

open Finset Complex Real

noncomputable section

namespace MockTheta.T2

/-- The coefficients of `u₁` (`1 ≤ a ≤ 59`; `0` elsewhere). -/
def t2_u1 (a : ℕ) : ℤ :=
  if a = 1 ∨ a = 59 then 1 else
    if a = 11 ∨ a = 19 ∨ a = 29 ∨ a = 31 ∨ a = 41 ∨ a = 49 then -1 else 0

/-- The coefficients of `u₇` (`1 ≤ a ≤ 59`; `0` elsewhere). -/
def t2_u7 (a : ℕ) : ℤ :=
  if a = 7 ∨ a = 17 ∨ a = 23 ∨ a = 37 ∨ a = 43 ∨ a = 53 then 1 else
    if a = 13 ∨ a = 47 then -1 else 0

/-- The sine matrix of level 60 applied to a vector `u = (u_a)_{1≤a≤59}`:
`(M u)_b = √(2/60)·Σ_{a=1}^{59} sin(πab/60)·u_a`. -/
def t2_M (u : ℕ → ℝ) (b : ℕ) : ℝ :=
  √(2 / 60) * ∑ a ∈ Icc 1 59, Real.sin (π * ((a * b : ℕ) : ℝ) / 60) * u a

/-- `𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]`, `s₁ = sin(π/5)`, `s₂ = sin(2π/5)`. -/
def t2_SS : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / √5) • !![Real.sin (2 * π / 5), Real.sin (π / 5); Real.sin (π / 5), -Real.sin (2 * π / 5)]

/-! ## `ζ = e^{πi/60}` -/

/-- `ζ = e^{πi/60}`. -/
def t2_ζ : ℂ := exp (π * I / 60)

local notation "ζ" => t2_ζ

lemma t2_ζ_pow (k : ℕ) : ζ ^ k = exp ((π * k / 60 : ℝ) * I) := by
  rw [t2_ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma t2_prim : IsPrimitiveRoot ζ 120 := by
  have := Complex.isPrimitiveRoot_exp 120 (by norm_num)
  convert this using 1
  rw [t2_ζ]; congr 1; push_cast; ring

lemma t2_h120 : ζ ^ 120 = 1 := t2_prim.pow_eq_one

lemma t2_pow_mod (n : ℕ) : ζ ^ n = ζ ^ (n % 120) := by
  conv_lhs => rw [← Nat.mod_add_div n 120, pow_add, pow_mul, t2_h120, one_pow, mul_one]

lemma t2_h60 : ζ ^ 60 + 1 = 0 := by
  rw [t2_ζ_pow]; push_cast
  rw [show (π : ℂ) * 60 / 60 * I = π * I by ring, Complex.exp_pi_mul_I]; ring

lemma t2_h40 : ζ ^ 80 + ζ ^ 40 + 1 = 0 := by
  have h3 : (ζ ^ 40 - 1) * (ζ ^ 80 + ζ ^ 40 + 1) = 0 := by
    linear_combination t2_h120
  exact (mul_eq_zero.1 h3).resolve_left
    (sub_ne_zero.2 (t2_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)))

lemma t2_h24 : 1 + ζ ^ 24 + ζ ^ 48 + ζ ^ 72 + ζ ^ 96 = 0 := by
  have h5 : (ζ ^ 24 - 1) * (1 + ζ ^ 24 + ζ ^ 48 + ζ ^ 72 + ζ ^ 96) = 0 := by
    linear_combination t2_h120
  exact (mul_eq_zero.1 h5).resolve_left
    (sub_ne_zero.2 (t2_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)))

/-- `Φ₁₂₀(ζ) = 0`. -/
lemma t2_hΦ : ζ ^ 32 + ζ ^ 28 - ζ ^ 20 - ζ ^ 16 - ζ ^ 12 + ζ ^ 4 + 1 = 0 := by
  linear_combination (ζ ^ 80 + ζ ^ 60 + ζ ^ 56 + ζ ^ 36 + ζ ^ 32 - ζ ^ 20) * t2_h60
    + (-ζ ^ 60 - ζ ^ 40 - ζ ^ 36 - ζ ^ 16 - ζ ^ 12 + 1) * t2_h40 + (ζ ^ 4) * t2_h24

lemma t2_inv_pow (k : ℕ) : ζ ^ ((119 * k) % 120) = exp (-((π * k / 60 : ℝ) * I)) := by
  rw [← t2_pow_mod, Complex.exp_neg, ← t2_ζ_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, show 119 * k + k = 120 * k by ring, pow_mul, t2_h120, one_pow]

lemma t2_sin (k : ℕ) :
    (Real.sin (π * k / 60) : ℂ) = (ζ ^ ((119 * k) % 120) - ζ ^ (k % 120)) * I / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, t2_inv_pow, ← t2_pow_mod, t2_ζ_pow]
  push_cast; ring_nf

lemma t2_cos (k : ℕ) :
    (Real.cos (π * k / 60) : ℂ) = (ζ ^ (k % 120) + ζ ^ ((119 * k) % 120)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, t2_inv_pow, ← t2_pow_mod, t2_ζ_pow]
  push_cast; ring_nf

lemma t2_sqrt2 : ((√2 : ℝ) : ℂ) = ζ ^ 15 + ζ ^ 105 := by
  have h := t2_cos 15
  rw [show π * ((15 : ℕ) : ℝ) / 60 = π / 4 by push_cast; ring, Real.cos_pi_div_four] at h
  norm_num at h
  linear_combination h

lemma t2_sqrt3 : ((√3 : ℝ) : ℂ) = ζ ^ 10 + ζ ^ 110 := by
  have h := t2_cos 10
  rw [show π * ((10 : ℕ) : ℝ) / 60 = π / 6 by push_cast; ring, Real.cos_pi_div_six] at h
  norm_num at h
  linear_combination h

lemma t2_s1 : (Real.sin (π / 5) : ℂ) = (ζ ^ 108 - ζ ^ 12) * I / 2 := by
  have h := t2_sin 12
  rwa [show π * ((12 : ℕ) : ℝ) / 60 = π / 5 by push_cast; ring] at h

lemma t2_s2 : (Real.sin (2 * π / 5) : ℂ) = (ζ ^ 96 - ζ ^ 24) * I / 2 := by
  have h := t2_sin 24
  rwa [show π * ((24 : ℕ) : ℝ) / 60 = 2 * π / 5 by push_cast; ring] at h

/-! ## The coordinates -/

/-- `−2i·Σ_a (u₁)_a sin(πab/60)` in `ζ`. -/
def t2_F1 (b : ℕ) : ℂ :=
  (ζ ^ ((119 * (1 * b)) % 120) - ζ ^ ((1 * b) % 120))
    - (ζ ^ ((119 * (11 * b)) % 120) - ζ ^ ((11 * b) % 120))
    - (ζ ^ ((119 * (19 * b)) % 120) - ζ ^ ((19 * b) % 120))
    - (ζ ^ ((119 * (29 * b)) % 120) - ζ ^ ((29 * b) % 120))
    - (ζ ^ ((119 * (31 * b)) % 120) - ζ ^ ((31 * b) % 120))
    - (ζ ^ ((119 * (41 * b)) % 120) - ζ ^ ((41 * b) % 120))
    - (ζ ^ ((119 * (49 * b)) % 120) - ζ ^ ((49 * b) % 120))
    + (ζ ^ ((119 * (59 * b)) % 120) - ζ ^ ((59 * b) % 120))

/-- `−2i·Σ_a (u₇)_a sin(πab/60)` in `ζ`. -/
def t2_F7 (b : ℕ) : ℂ :=
  (ζ ^ ((119 * (7 * b)) % 120) - ζ ^ ((7 * b) % 120))
    - (ζ ^ ((119 * (13 * b)) % 120) - ζ ^ ((13 * b) % 120))
    + (ζ ^ ((119 * (17 * b)) % 120) - ζ ^ ((17 * b) % 120))
    + (ζ ^ ((119 * (23 * b)) % 120) - ζ ^ ((23 * b) % 120))
    + (ζ ^ ((119 * (37 * b)) % 120) - ζ ^ ((37 * b) % 120))
    + (ζ ^ ((119 * (43 * b)) % 120) - ζ ^ ((43 * b) % 120))
    - (ζ ^ ((119 * (47 * b)) % 120) - ζ ^ ((47 * b) % 120))
    + (ζ ^ ((119 * (53 * b)) % 120) - ζ ^ ((53 * b) % 120))

lemma t2_core1 (b : ℕ) (hb : b ∈ Icc 1 59) :
    t2_F1 b = -2 * ((ζ ^ 15 + ζ ^ 105) * (ζ ^ 10 + ζ ^ 110)) *
      ((ζ ^ 96 - ζ ^ 24) * (t2_u1 b : ℂ) - (ζ ^ 108 - ζ ^ 12) * (t2_u7 b : ℂ)) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hb
  interval_cases b
  all_goals simp (config := {decide := true}) only [t2_F1, t2_u1, t2_u7, Nat.reduceMul,
    Nat.reduceMod, ite_true, ite_false, Int.cast_one, Int.cast_neg, Int.cast_zero]
  · linear_combination (-ζ ^ 87 + ζ ^ 83 - ζ ^ 79 - ζ ^ 77 + ζ ^ 73 - ζ ^ 67 - ζ ^ 65
      + ζ ^ 63 + ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + 2*ζ ^ 53 + ζ ^ 51 - ζ ^ 49 - ζ ^ 47
      - ζ ^ 45 + ζ ^ 43 + ζ ^ 41 + ζ ^ 39 - ζ ^ 37 - 2*ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + ζ ^ 21 - ζ ^ 15 + ζ ^ 11 + ζ ^ 9 - ζ ^ 5 + ζ) * t2_hΦ
      + (2*ζ ^ 191 - 2*ζ ^ 119 + 2*ζ ^ 101 + 2*ζ ^ 91 + 2*ζ ^ 71 - 2*ζ ^ 29 - 2*ζ ^ 19
      + 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 87 + ζ ^ 83 - ζ ^ 79 - ζ ^ 77 + ζ ^ 73 - ζ ^ 67 - ζ ^ 65
      + ζ ^ 63 + ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + 2*ζ ^ 53 + ζ ^ 51 - ζ ^ 49 - ζ ^ 47
      - ζ ^ 45 + ζ ^ 43 + ζ ^ 41 + ζ ^ 39 - ζ ^ 37 - 2*ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + ζ ^ 21 - ζ ^ 15 + ζ ^ 11 + ζ ^ 9 - ζ ^ 5 + ζ) * t2_hΦ
      + (2*ζ ^ 191 - 2*ζ ^ 119 + 2*ζ ^ 101 + 2*ζ ^ 91 + 2*ζ ^ 71 - 2*ζ ^ 29 - 2*ζ ^ 19
      + 2*ζ) * t2_h120

lemma t2_core7 (b : ℕ) (hb : b ∈ Icc 1 59) :
    t2_F7 b = 2 * ((ζ ^ 15 + ζ ^ 105) * (ζ ^ 10 + ζ ^ 110)) *
      ((ζ ^ 108 - ζ ^ 12) * (t2_u1 b : ℂ) + (ζ ^ 96 - ζ ^ 24) * (t2_u7 b : ℂ)) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hb
  interval_cases b
  all_goals simp (config := {decide := true}) only [t2_F7, t2_u1, t2_u7, Nat.reduceMul,
    Nat.reduceMod, ite_true, ite_false, Int.cast_one, Int.cast_neg, Int.cast_zero]
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination (-ζ ^ 87 + ζ ^ 83 - ζ ^ 79 - ζ ^ 77 + ζ ^ 73 - ζ ^ 67 - ζ ^ 65
      + ζ ^ 63 + ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + 2*ζ ^ 53 + ζ ^ 51 - ζ ^ 49 - ζ ^ 47
      - ζ ^ 45 + ζ ^ 43 + ζ ^ 41 + ζ ^ 39 - ζ ^ 37 - 2*ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + ζ ^ 21 - ζ ^ 15 + ζ ^ 11 + ζ ^ 9 - ζ ^ 5 + ζ) * t2_hΦ
      + (2*ζ ^ 191 - 2*ζ ^ 119 + 2*ζ ^ 101 + 2*ζ ^ 91 + 2*ζ ^ 71 - 2*ζ ^ 29 - 2*ζ ^ 19
      + 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 87 + ζ ^ 83 - ζ ^ 79 - ζ ^ 77 + ζ ^ 73 - ζ ^ 67 - ζ ^ 65
      + ζ ^ 63 + ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + 2*ζ ^ 53 + ζ ^ 51 - ζ ^ 49 - ζ ^ 47
      - ζ ^ 45 + ζ ^ 43 + ζ ^ 41 + ζ ^ 39 - ζ ^ 37 - 2*ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + ζ ^ 21 - ζ ^ 15 + ζ ^ 11 + ζ ^ 9 - ζ ^ 5 + ζ) * t2_hΦ
      + (2*ζ ^ 191 - 2*ζ ^ 119 + 2*ζ ^ 101 + 2*ζ ^ 91 + 2*ζ ^ 71 - 2*ζ ^ 29 - 2*ζ ^ 19
      + 2*ζ) * t2_h120
  · linear_combination
  · linear_combination (ζ ^ 81 - ζ ^ 77 - ζ ^ 75 + ζ ^ 73 + 2*ζ ^ 71 - 2*ζ ^ 67
      - ζ ^ 65 + ζ ^ 63 + 2*ζ ^ 61 - 2*ζ ^ 57 - ζ ^ 55 + ζ ^ 53 + 3*ζ ^ 51 - 3*ζ ^ 47
      - 2*ζ ^ 45 + 2*ζ ^ 43 + 3*ζ ^ 41 - 3*ζ ^ 37 - ζ ^ 35 + ζ ^ 33 + 2*ζ ^ 31
      - 2*ζ ^ 27 - ζ ^ 25 + ζ ^ 23 + 2*ζ ^ 21 - 2*ζ ^ 17 - ζ ^ 15 + ζ ^ 13 + ζ ^ 11
      - ζ ^ 7) * t2_hΦ
      + (2*ζ ^ 203 + 2*ζ ^ 113 - 2*ζ ^ 107 + 2*ζ ^ 103 + 2*ζ ^ 83 - 2*ζ ^ 17
      + 2*ζ ^ 13 - 2*ζ ^ 7) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (ζ ^ 87 - ζ ^ 83 + ζ ^ 79 + ζ ^ 77 - ζ ^ 73 + ζ ^ 67 + ζ ^ 65
      - ζ ^ 63 - ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - 2*ζ ^ 53 - ζ ^ 51 + ζ ^ 49 + ζ ^ 47
      + ζ ^ 45 - ζ ^ 43 - ζ ^ 41 - ζ ^ 39 + ζ ^ 37 + 2*ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - ζ ^ 21 + ζ ^ 15 - ζ ^ 11 - ζ ^ 9 + ζ ^ 5 - ζ) * t2_hΦ
      + (-2*ζ ^ 191 + 2*ζ ^ 119 - 2*ζ ^ 101 - 2*ζ ^ 91 - 2*ζ ^ 71 + 2*ζ ^ 29
      + 2*ζ ^ 19 - 2*ζ) * t2_h120
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination
  · linear_combination (-ζ ^ 81 + ζ ^ 77 + ζ ^ 75 - ζ ^ 73 - 2*ζ ^ 71 + 2*ζ ^ 67
      + ζ ^ 65 - ζ ^ 63 - 2*ζ ^ 61 + 2*ζ ^ 57 + ζ ^ 55 - ζ ^ 53 - 3*ζ ^ 51 + 3*ζ ^ 47
      + 2*ζ ^ 45 - 2*ζ ^ 43 - 3*ζ ^ 41 + 3*ζ ^ 37 + ζ ^ 35 - ζ ^ 33 - 2*ζ ^ 31
      + 2*ζ ^ 27 + ζ ^ 25 - ζ ^ 23 - 2*ζ ^ 21 + 2*ζ ^ 17 + ζ ^ 15 - ζ ^ 13 - ζ ^ 11
      + ζ ^ 7) * t2_hΦ
      + (-2*ζ ^ 203 - 2*ζ ^ 113 + 2*ζ ^ 107 - 2*ζ ^ 103 - 2*ζ ^ 83 + 2*ζ ^ 17
      - 2*ζ ^ 13 + 2*ζ ^ 7) * t2_h120

/-! ## Observation W -/

lemma t2_sum_u1 (f : ℕ → ℝ) : ∑ a ∈ Icc 1 59, f a * (t2_u1 a : ℝ) =
    f 1 - f 11 - f 19 - f 29 - f 31 - f 41 - f 49 + f 59 := by
  rw [← Finset.sum_subset (s₁ := ({1, 11, 19, 29, 31, 41, 49, 59} : Finset ℕ))
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; simp only [mem_Icc]; omega)
    (by
      intro x _ hx'
      simp only [mem_insert, mem_singleton, not_or] at hx'
      have : t2_u1 x = 0 := by unfold t2_u1; split_ifs <;> omega
      simp [this])]
  simp [t2_u1]
  ring

lemma t2_sum_u7 (f : ℕ → ℝ) : ∑ a ∈ Icc 1 59, f a * (t2_u7 a : ℝ) =
    f 7 - f 13 + f 17 + f 23 + f 37 + f 43 - f 47 + f 53 := by
  rw [← Finset.sum_subset (s₁ := ({7, 13, 17, 23, 37, 43, 47, 53} : Finset ℕ))
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; simp only [mem_Icc]; omega)
    (by
      intro x _ hx'
      simp only [mem_insert, mem_singleton, not_or] at hx'
      have : t2_u7 x = 0 := by unfold t2_u7; split_ifs <;> omega
      simp [this])]
  simp [t2_u7]
  ring

lemma t2_key1 (b : ℕ) (hb : b ∈ Icc 1 59) :
    ∑ a ∈ Icc 1 59, Real.sin (π * ((a * b : ℕ) : ℝ) / 60) * (t2_u1 a : ℝ) =
      -2 * (√2 * √3) * (Real.sin (2 * π / 5) * t2_u1 b - Real.sin (π / 5) * t2_u7 b) := by
  rw [t2_sum_u1 (fun a ↦ Real.sin (π * ((a * b : ℕ) : ℝ) / 60))]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, t2_sin, t2_sqrt2, t2_sqrt3, t2_s1, t2_s2]
  have h := t2_core1 b hb
  simp only [t2_F1] at h
  linear_combination (I / 2) * h

lemma t2_key7 (b : ℕ) (hb : b ∈ Icc 1 59) :
    ∑ a ∈ Icc 1 59, Real.sin (π * ((a * b : ℕ) : ℝ) / 60) * (t2_u7 a : ℝ) =
      2 * (√2 * √3) * (Real.sin (π / 5) * t2_u1 b + Real.sin (2 * π / 5) * t2_u7 b) := by
  rw [t2_sum_u7 (fun a ↦ Real.sin (π * ((a * b : ℕ) : ℝ) / 60))]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast, t2_sin, t2_sqrt2, t2_sqrt3, t2_s1, t2_s2]
  have h := t2_core7 b hb
  simp only [t2_F7] at h
  linear_combination (I / 2) * h

lemma t2_sqrt_eq : √(2 / 60) * (√2 * √3) = (√5)⁻¹ := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num), ← Real.sqrt_inv]
  norm_num

/-- **Observation W** (v38): the sine matrix `M = (√(2/60)·sin(πab/60))_{1≤a,b≤59}` of level 60
maps `span(u₁, u₇)` to itself, and in the basis `(u₁, −u₇)` it is `−𝒮`,
`𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]`: for every coordinate `1 ≤ b ≤ 59`,
`M u₁ = −(𝒮₁₁ u₁ + 𝒮₂₁ (−u₇))` and `M (−u₇) = −(𝒮₁₂ u₁ + 𝒮₂₂ (−u₇))`.

Scope: vectors are functions on `{1, …, 59}` (`t2_u1`, `t2_u7`), `M` acts by `t2_M`; the
remarks after the observation (characters, false theta functions, the search over sign
patterns) are not formalised. Proof by exact arithmetic in `ℚ(e^{πi/60})` (the identity (F0) of
v51 restricted to `1 ≤ m ≤ 59`).

[formalises: v38 Observation W] -/
theorem observationW (b : ℕ) (hb : b ∈ Icc 1 59) :
    t2_M (fun a ↦ (t2_u1 a : ℝ)) b =
        -(t2_SS 0 0 * t2_u1 b + t2_SS 1 0 * (-(t2_u7 b : ℝ))) ∧
      t2_M (fun a ↦ -(t2_u7 a : ℝ)) b =
        -(t2_SS 0 1 * t2_u1 b + t2_SS 1 1 * (-(t2_u7 b : ℝ))) := by
  have e := t2_sqrt_eq
  simp only [t2_M, t2_SS, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    smul_eq_mul, mul_neg, Finset.sum_neg_distrib, t2_key1 b hb, t2_key7 b hb]
  constructor
  · linear_combination (-2 * (Real.sin (2 * π / 5) * t2_u1 b - Real.sin (π / 5) * t2_u7 b)) * e
  · linear_combination (-2 * (Real.sin (π / 5) * t2_u1 b + Real.sin (2 * π / 5) * t2_u7 b)) * e

end MockTheta.T2
