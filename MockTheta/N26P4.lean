module

public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# Lemma P4 (v52): the theta pair `g^{AB}` under `z → −4/z`

Notation of v52 (and v38 §2, v51): `χ_A = +1` on `1, 11, 19, 29`, `−1` on `31, 41, 49, 59`
(mod 60), `χ_B = +1` on `7, 13, 17, 23`, `−1` on `37, 43, 47, 53` (mod 60) (`n26_p4_chiA`,
`n26_p4_chiB`), `χ^{AB} = (χ_A, −χ_B)ᵀ` (`n26_p4_chiAB`),
`g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120}` (`n26_p4_gAB`),
`𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]`, `s_j = sin(jπ/5)` (`n26_p4_S`), `J₀ = [0, −1; 1, 0]`
(`n26_p4_J0`).

* `n26_p4_F3`: the finite identity (F3),
  `(−i/√60)·Σ_{a mod 60} χ^{AB}(a)·e^{2πima/60} = 𝒮J₀·χ^{AB}(m)` for all `m ∈ ℤ`;
* `n26_p4_law`: `g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z)` for `Im z > 0`;
* `n26_p4_lemmaP1_i`: Lemma P1 (i) of v51 (the case `M = 120` of the general `S`-law);
* `n26_p4_cusp`: `g^{AB}` is exponentially small at the cusp `0` in every sector;
* `n26_lemmaP4`: Lemma P4.

The proof of the law is that of the text in a slightly shorter form: `g^{AB}(z) = F_c(z/2)` with
`c = χ^{AB}` and the modulus `60` (instead of the modulus `120` and the even `m`), the `S`-law
of `F_c` for a general modulus (`QSeries.Modular.oddCharTheta_S_inv`, Lemma P1 (i) of v51 with
`60` for `120`) and (F3). (F3) is proved through `sin(kπ/6)`, `sin(kπ/5)` as integer
combinations of `√3/2, 1/2` and `s₁, s₂`, and a check of integer identities for `m mod 60`.
-/

@[expose] public section

open Complex QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N26

/-- `χ_A`: `+1` on `n ≡ 1, 11, 19, 29`, `−1` on `n ≡ 31, 41, 49, 59` (mod 60) (v38 §2). -/
def n26_p4_chiA (n : ℤ) : ℤ :=
  if n % 60 = 1 ∨ n % 60 = 11 ∨ n % 60 = 19 ∨ n % 60 = 29 then 1
  else if n % 60 = 31 ∨ n % 60 = 41 ∨ n % 60 = 49 ∨ n % 60 = 59 then -1 else 0

/-- `χ_B`: `+1` on `n ≡ 7, 13, 17, 23`, `−1` on `n ≡ 37, 43, 47, 53` (mod 60) (v38 §2). -/
def n26_p4_chiB (n : ℤ) : ℤ :=
  if n % 60 = 7 ∨ n % 60 = 13 ∨ n % 60 = 17 ∨ n % 60 = 23 then 1
  else if n % 60 = 37 ∨ n % 60 = 43 ∨ n % 60 = 47 ∨ n % 60 = 53 then -1 else 0

/-- `χ^{AB} = (χ_A, −χ_B)ᵀ` (v52). -/
def n26_p4_chiAB (n : ℤ) : Fin 2 → ℂ := ![(n26_p4_chiA n : ℂ), -(n26_p4_chiB n : ℂ)]

/-- `g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120}` (v52; summed over `n ≥ 0`, the term `n = 0`
is `0`). -/
def n26_p4_gAB (z : ℂ) : Fin 2 → ℂ := fun i ↦
  ∑' n : ℕ, (n : ℂ) * n26_p4_chiAB n i * cexp (π * I * (n : ℂ) ^ 2 * z / 120)

/-- `𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]`, `s_j = sin(jπ/5)` (v51). -/
def n26_p4_S : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 / √5 : ℝ) : ℂ) • !![((Real.sin (2 * π / 5) : ℝ) : ℂ), ((Real.sin (π / 5) : ℝ) : ℂ);
    ((Real.sin (π / 5) : ℝ) : ℂ), -((Real.sin (2 * π / 5) : ℝ) : ℂ)]

/-- `J₀ = [0, −1; 1, 0]` (v52). -/
def n26_p4_J0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- `χ_A` with complex values. -/
def n26_p4_cA (n : ℤ) : ℂ := (n26_p4_chiA n : ℂ)

/-- `χ_B` with complex values. -/
def n26_p4_cB (n : ℤ) : ℂ := (n26_p4_chiB n : ℂ)

/-! ## The characters -/

theorem n26_p4_chiA_emod (m : ℤ) : n26_p4_chiA (m % 60) = n26_p4_chiA m := by
  simp [n26_p4_chiA]

theorem n26_p4_chiB_emod (m : ℤ) : n26_p4_chiB (m % 60) = n26_p4_chiB m := by
  simp [n26_p4_chiB]

theorem n26_p4_cA_periodic : Function.Periodic n26_p4_cA ((60 : ℕ) : ℤ) := fun m ↦ by
  simp [n26_p4_cA, n26_p4_chiA]

theorem n26_p4_cB_periodic : Function.Periodic n26_p4_cB ((60 : ℕ) : ℤ) := fun m ↦ by
  simp [n26_p4_cB, n26_p4_chiB]

theorem n26_p4_chiA_neg (m : ℤ) : n26_p4_chiA (-m) = -n26_p4_chiA m := by
  have h0 := Int.emod_nonneg m (show (60 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 60 by norm_num)
  have h2 : (-m) % 60 = (60 - m % 60) % 60 := by omega
  rw [n26_p4_chiA, n26_p4_chiA, h2]
  generalize m % 60 = r at h0 h1
  interval_cases r <;> decide

theorem n26_p4_chiB_neg (m : ℤ) : n26_p4_chiB (-m) = -n26_p4_chiB m := by
  have h0 := Int.emod_nonneg m (show (60 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 60 by norm_num)
  have h2 : (-m) % 60 = (60 - m % 60) % 60 := by omega
  rw [n26_p4_chiB, n26_p4_chiB, h2]
  generalize m % 60 = r at h0 h1
  interval_cases r <;> decide

theorem n26_p4_cA_neg (m : ℤ) : n26_p4_cA (-m) = -n26_p4_cA m := by
  simp [n26_p4_cA, n26_p4_chiA_neg]

theorem n26_p4_cB_neg (m : ℤ) : n26_p4_cB (-m) = -n26_p4_cB m := by
  simp [n26_p4_cB, n26_p4_chiB_neg]

theorem n26_p4_sum_cA (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range 60, n26_p4_cA a * f a =
      f 1 + f 11 + f 19 + f 29 - f 31 - f 41 - f 49 - f 59 := by
  simp [Finset.sum_range_succ, n26_p4_cA, n26_p4_chiA]
  ring

theorem n26_p4_sum_cB (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range 60, n26_p4_cB a * f a =
      f 7 + f 13 + f 17 + f 23 - f 37 - f 43 - f 47 - f 53 := by
  simp [Finset.sum_range_succ, n26_p4_cB, n26_p4_chiB]
  ring

/-! ## The finite identity (F3) -/

theorem n26_p4_sin_pair (x y : ℝ) :
    Real.sin (x - y) + Real.sin (x + y) = 2 * Real.cos y * Real.sin x := by
  rw [Real.sin_sub, Real.sin_add]; ring

theorem n26_p4_trigA (θ : ℝ) :
    Real.sin (1 * θ) + Real.sin (11 * θ) + Real.sin (19 * θ) + Real.sin (29 * θ)
        - Real.sin (31 * θ) - Real.sin (41 * θ) - Real.sin (49 * θ) - Real.sin (59 * θ) =
      2 * Real.cos (5 * θ) * (Real.sin (6 * θ) + Real.sin (24 * θ) - Real.sin (36 * θ)
        - Real.sin (54 * θ)) := by
  have h1 := n26_p4_sin_pair (6 * θ) (5 * θ)
  have h2 := n26_p4_sin_pair (24 * θ) (5 * θ)
  have h3 := n26_p4_sin_pair (36 * θ) (5 * θ)
  have h4 := n26_p4_sin_pair (54 * θ) (5 * θ)
  rw [show 6 * θ - 5 * θ = 1 * θ by ring, show 6 * θ + 5 * θ = 11 * θ by ring] at h1
  rw [show 24 * θ - 5 * θ = 19 * θ by ring, show 24 * θ + 5 * θ = 29 * θ by ring] at h2
  rw [show 36 * θ - 5 * θ = 31 * θ by ring, show 36 * θ + 5 * θ = 41 * θ by ring] at h3
  rw [show 54 * θ - 5 * θ = 49 * θ by ring, show 54 * θ + 5 * θ = 59 * θ by ring] at h4
  linear_combination h1 + h2 - h3 - h4

theorem n26_p4_trigB (θ : ℝ) :
    Real.sin (7 * θ) + Real.sin (13 * θ) + Real.sin (17 * θ) + Real.sin (23 * θ)
        - Real.sin (37 * θ) - Real.sin (43 * θ) - Real.sin (47 * θ) - Real.sin (53 * θ) =
      2 * Real.cos (5 * θ) * (Real.sin (12 * θ) + Real.sin (18 * θ) - Real.sin (42 * θ)
        - Real.sin (48 * θ)) := by
  have h1 := n26_p4_sin_pair (12 * θ) (5 * θ)
  have h2 := n26_p4_sin_pair (18 * θ) (5 * θ)
  have h3 := n26_p4_sin_pair (42 * θ) (5 * θ)
  have h4 := n26_p4_sin_pair (48 * θ) (5 * θ)
  rw [show 12 * θ - 5 * θ = 7 * θ by ring, show 12 * θ + 5 * θ = 17 * θ by ring] at h1
  rw [show 18 * θ - 5 * θ = 13 * θ by ring, show 18 * θ + 5 * θ = 23 * θ by ring] at h2
  rw [show 42 * θ - 5 * θ = 37 * θ by ring, show 42 * θ + 5 * θ = 47 * θ by ring] at h3
  rw [show 48 * θ - 5 * θ = 43 * θ by ring, show 48 * θ + 5 * θ = 53 * θ by ring] at h4
  linear_combination h1 + h2 - h3 - h4

/-- `cos(mπ/6) = (√3/2)·A(m + 3) + (1/2)·B(m + 3)`. -/
theorem n26_p4_cos_six (m : ℤ) :
    Real.cos (5 * (π * m / 30)) = √3 / 2 * sinSixA (m + 3) + 1 / 2 * sinSixB (m + 3) := by
  rw [← sin_int_mul_pi_div_six, ← Real.sin_add_pi_div_two]
  congr 1
  push_cast
  ring

theorem n26_p4_sin_five (k m : ℤ) (j : ℝ) (h : j = 6 * k) :
    Real.sin (j * (π * m / 30)) =
      Real.sin (π / 5) * sinFiveA (k * m) + Real.sin (2 * π / 5) * sinFiveB (k * m) := by
  rw [← sin_int_mul_pi_div_five, h]
  congr 1
  push_cast
  ring

/-- The integer identities behind (F3), first component. -/
theorem n26_p4_intA (m : ℤ) :
    sinSixA (m + 3) * (sinFiveA (1 * m) + sinFiveA (4 * m) - sinFiveA (6 * m)
        - sinFiveA (9 * m)) = 4 * n26_p4_chiA m ∧
      sinSixA (m + 3) * (sinFiveB (1 * m) + sinFiveB (4 * m) - sinFiveB (6 * m)
        - sinFiveB (9 * m)) = 4 * n26_p4_chiB m ∧
      sinSixB (m + 3) * (sinFiveA (1 * m) + sinFiveA (4 * m) - sinFiveA (6 * m)
        - sinFiveA (9 * m)) = 0 ∧
      sinSixB (m + 3) * (sinFiveB (1 * m) + sinFiveB (4 * m) - sinFiveB (6 * m)
        - sinFiveB (9 * m)) = 0 := by
  have h0 := Int.emod_nonneg m (show (60 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 60 by norm_num)
  rw [← n26_p4_chiA_emod, ← n26_p4_chiB_emod,
    sinSixA_congr (show (m + 3) % 12 = (m % 60 + 3) % 12 by omega),
    sinSixB_congr (show (m + 3) % 12 = (m % 60 + 3) % 12 by omega),
    sinFiveA_congr (show (1 * m) % 10 = (1 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (4 * m) % 10 = (4 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (6 * m) % 10 = (6 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (9 * m) % 10 = (9 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (1 * m) % 10 = (1 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (4 * m) % 10 = (4 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (6 * m) % 10 = (6 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (9 * m) % 10 = (9 * (m % 60)) % 10 by omega)]
  generalize m % 60 = r at h0 h1
  interval_cases r <;> decide

/-- The integer identities behind (F3), second component. -/
theorem n26_p4_intB (m : ℤ) :
    sinSixA (m + 3) * (sinFiveA (2 * m) + sinFiveA (3 * m) - sinFiveA (7 * m)
        - sinFiveA (8 * m)) = -4 * n26_p4_chiB m ∧
      sinSixA (m + 3) * (sinFiveB (2 * m) + sinFiveB (3 * m) - sinFiveB (7 * m)
        - sinFiveB (8 * m)) = 4 * n26_p4_chiA m ∧
      sinSixB (m + 3) * (sinFiveA (2 * m) + sinFiveA (3 * m) - sinFiveA (7 * m)
        - sinFiveA (8 * m)) = 0 ∧
      sinSixB (m + 3) * (sinFiveB (2 * m) + sinFiveB (3 * m) - sinFiveB (7 * m)
        - sinFiveB (8 * m)) = 0 := by
  have h0 := Int.emod_nonneg m (show (60 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 60 by norm_num)
  rw [← n26_p4_chiA_emod, ← n26_p4_chiB_emod,
    sinSixA_congr (show (m + 3) % 12 = (m % 60 + 3) % 12 by omega),
    sinSixB_congr (show (m + 3) % 12 = (m % 60 + 3) % 12 by omega),
    sinFiveA_congr (show (2 * m) % 10 = (2 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (3 * m) % 10 = (3 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (7 * m) % 10 = (7 * (m % 60)) % 10 by omega),
    sinFiveA_congr (show (8 * m) % 10 = (8 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (2 * m) % 10 = (2 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (3 * m) % 10 = (3 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (7 * m) % 10 = (7 * (m % 60)) % 10 by omega),
    sinFiveB_congr (show (8 * m) % 10 = (8 * (m % 60)) % 10 by omega)]
  generalize m % 60 = r at h0 h1
  interval_cases r <;> decide

theorem n26_p4_sqrt60 : (√(60 : ℕ) : ℝ) = 2 * √3 * √5 := by
  rw [show ((60 : ℕ) : ℝ) = 2 ^ 2 * 3 * 5 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- The sine sum of `χ_A`:
`Σ_{a mod 60} χ_A(a)·sin(2πma/60) = 4√3·(s₁χ_A(m) + s₂χ_B(m))`. -/
theorem n26_p4_realA (m : ℤ) :
    Real.sin (2 * π * m * (1 : ℕ) / (60 : ℕ)) + Real.sin (2 * π * m * (11 : ℕ) / (60 : ℕ))
      + Real.sin (2 * π * m * (19 : ℕ) / (60 : ℕ)) + Real.sin (2 * π * m * (29 : ℕ) / (60 : ℕ))
      - Real.sin (2 * π * m * (31 : ℕ) / (60 : ℕ)) - Real.sin (2 * π * m * (41 : ℕ) / (60 : ℕ))
      - Real.sin (2 * π * m * (49 : ℕ) / (60 : ℕ)) - Real.sin (2 * π * m * (59 : ℕ) / (60 : ℕ)) =
      4 * √3 * (Real.sin (π / 5) * n26_p4_chiA m + Real.sin (2 * π / 5) * n26_p4_chiB m) := by
  have e : ∀ a : ℕ, Real.sin (2 * π * m * a / (60 : ℕ)) = Real.sin (a * (π * m / 30)) := by
    intro a; congr 1; push_cast; ring
  rw [e, e, e, e, e, e, e, e]
  push_cast
  rw [n26_p4_trigA, n26_p4_cos_six, n26_p4_sin_five 1 m 6 (by norm_num),
    n26_p4_sin_five 4 m 24 (by norm_num), n26_p4_sin_five 6 m 36 (by norm_num),
    n26_p4_sin_five 9 m 54 (by norm_num)]
  obtain ⟨h1, h2, h3, h4⟩ := n26_p4_intA m
  have h1' : (sinSixA (m + 3) : ℝ) * (sinFiveA (1 * m) + sinFiveA (4 * m) - sinFiveA (6 * m)
      - sinFiveA (9 * m)) = 4 * n26_p4_chiA m := by exact_mod_cast h1
  have h2' : (sinSixA (m + 3) : ℝ) * (sinFiveB (1 * m) + sinFiveB (4 * m) - sinFiveB (6 * m)
      - sinFiveB (9 * m)) = 4 * n26_p4_chiB m := by exact_mod_cast h2
  have h3' : (sinSixB (m + 3) : ℝ) * (sinFiveA (1 * m) + sinFiveA (4 * m) - sinFiveA (6 * m)
      - sinFiveA (9 * m)) = 0 := by exact_mod_cast h3
  have h4' : (sinSixB (m + 3) : ℝ) * (sinFiveB (1 * m) + sinFiveB (4 * m) - sinFiveB (6 * m)
      - sinFiveB (9 * m)) = 0 := by exact_mod_cast h4
  linear_combination √3 * Real.sin (π / 5) * h1' + √3 * Real.sin (2 * π / 5) * h2'
    + Real.sin (π / 5) * h3' + Real.sin (2 * π / 5) * h4'

/-- The sine sum of `χ_B`:
`Σ_{a mod 60} χ_B(a)·sin(2πma/60) = 4√3·(s₂χ_A(m) − s₁χ_B(m))`. -/
theorem n26_p4_realB (m : ℤ) :
    Real.sin (2 * π * m * (7 : ℕ) / (60 : ℕ)) + Real.sin (2 * π * m * (13 : ℕ) / (60 : ℕ))
      + Real.sin (2 * π * m * (17 : ℕ) / (60 : ℕ)) + Real.sin (2 * π * m * (23 : ℕ) / (60 : ℕ))
      - Real.sin (2 * π * m * (37 : ℕ) / (60 : ℕ)) - Real.sin (2 * π * m * (43 : ℕ) / (60 : ℕ))
      - Real.sin (2 * π * m * (47 : ℕ) / (60 : ℕ)) - Real.sin (2 * π * m * (53 : ℕ) / (60 : ℕ)) =
      4 * √3 * (Real.sin (2 * π / 5) * n26_p4_chiA m - Real.sin (π / 5) * n26_p4_chiB m) := by
  have e : ∀ a : ℕ, Real.sin (2 * π * m * a / (60 : ℕ)) = Real.sin (a * (π * m / 30)) := by
    intro a; congr 1; push_cast; ring
  rw [e, e, e, e, e, e, e, e]
  push_cast
  rw [n26_p4_trigB, n26_p4_cos_six, n26_p4_sin_five 2 m 12 (by norm_num),
    n26_p4_sin_five 3 m 18 (by norm_num), n26_p4_sin_five 7 m 42 (by norm_num),
    n26_p4_sin_five 8 m 48 (by norm_num)]
  obtain ⟨h1, h2, h3, h4⟩ := n26_p4_intB m
  have h1' : (sinSixA (m + 3) : ℝ) * (sinFiveA (2 * m) + sinFiveA (3 * m) - sinFiveA (7 * m)
      - sinFiveA (8 * m)) = -4 * n26_p4_chiB m := by exact_mod_cast h1
  have h2' : (sinSixA (m + 3) : ℝ) * (sinFiveB (2 * m) + sinFiveB (3 * m) - sinFiveB (7 * m)
      - sinFiveB (8 * m)) = 4 * n26_p4_chiA m := by exact_mod_cast h2
  have h3' : (sinSixB (m + 3) : ℝ) * (sinFiveA (2 * m) + sinFiveA (3 * m) - sinFiveA (7 * m)
      - sinFiveA (8 * m)) = 0 := by exact_mod_cast h3
  have h4' : (sinSixB (m + 3) : ℝ) * (sinFiveB (2 * m) + sinFiveB (3 * m) - sinFiveB (7 * m)
      - sinFiveB (8 * m)) = 0 := by exact_mod_cast h4
  linear_combination √3 * Real.sin (π / 5) * h1' + √3 * Real.sin (2 * π / 5) * h2'
    + Real.sin (π / 5) * h3' + Real.sin (2 * π / 5) * h4'

theorem n26_p4_scal : 1 / (√(60 : ℕ) : ℝ) * (4 * √3) = 2 / √5 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h5 : (0 : ℝ) < √5 := by positivity
  rw [n26_p4_sqrt60]
  field_simp
  ring

/-- (F3), first component: `χ̂_A = (2/√5)·(s₁χ_A + s₂χ_B)`. -/
theorem n26_p4_hatA (m : ℤ) :
    oddCharHat 60 n26_p4_cA m = ((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (π / 5) : ℝ) * n26_p4_cA m + (Real.sin (2 * π / 5) : ℝ) * n26_p4_cB m) := by
  rw [oddCharHat_eq_sin n26_p4_cA_periodic n26_p4_cA_neg, n26_p4_sum_cA, ← n26_p4_scal,
    n26_p4_cA, n26_p4_cB]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (n26_p4_realA m)
  simp only [ofReal_add, ofReal_sub] at h
  rw [h]
  push_cast
  ring

/-- (F3), second component: `χ̂_B = (2/√5)·(s₂χ_A − s₁χ_B)`. -/
theorem n26_p4_hatB (m : ℤ) :
    oddCharHat 60 n26_p4_cB m = ((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (2 * π / 5) : ℝ) * n26_p4_cA m - (Real.sin (π / 5) : ℝ) * n26_p4_cB m) := by
  rw [oddCharHat_eq_sin n26_p4_cB_periodic n26_p4_cB_neg, n26_p4_sum_cB, ← n26_p4_scal,
    n26_p4_cA, n26_p4_cB]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (n26_p4_realB m)
  simp only [ofReal_add, ofReal_sub] at h
  rw [h]
  push_cast
  ring

/-- `𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁]` applied to a vector. -/
theorem n26_p4_SJ_mulVec (v : Fin 2 → ℂ) :
    (n26_p4_S * n26_p4_J0).mulVec v =
      ![((2 / √5 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) * v 0 - (Real.sin (2 * π / 5) : ℝ) * v 1),
        ((2 / √5 : ℝ) : ℂ) * (-((Real.sin (2 * π / 5) : ℝ) : ℂ) * v 0
          - (Real.sin (π / 5) : ℝ) * v 1)] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, n26_p4_S, n26_p4_J0]
    ring
  · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, n26_p4_S, n26_p4_J0]
    ring

/-- **(F3)** (v52 §1): `(−i/√60)·Σ_{a mod 60} χ^{AB}(a)·e^{2πima/60} = 𝒮J₀·χ^{AB}(m)` for all
`m ∈ ℤ`. -/
theorem n26_p4_F3 (m : ℤ) :
    (fun i ↦ -I / (√60 : ℝ) * ∑ a ∈ Finset.range 60,
      n26_p4_chiAB a i * cexp (2 * π * I * m * a / 60)) =
      (n26_p4_S * n26_p4_J0).mulVec (n26_p4_chiAB m) := by
  have hA := n26_p4_hatA m
  have hB := n26_p4_hatB m
  simp only [oddCharHat, Nat.cast_ofNat, n26_p4_cA, n26_p4_cB] at hA hB
  rw [n26_p4_SJ_mulVec]
  ext i
  fin_cases i
  · simp only [n26_p4_chiAB, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hA]
    ring
  · simp only [n26_p4_chiAB, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul, Finset.sum_neg_distrib, mul_neg, hB]
    ring

/-! ## The transformation law -/

theorem n26_p4_gAB_zero (z : ℂ) : n26_p4_gAB z 0 = oddCharTheta 60 n26_p4_cA (z / 2) := by
  simp only [n26_p4_gAB, oddCharTheta, n26_p4_chiAB, n26_p4_cA, Matrix.cons_val_zero]
  refine tsum_congr fun n ↦ ?_
  rw [show π * I * (n : ℂ) ^ 2 * (z / 2) / (60 : ℕ) = π * I * (n : ℂ) ^ 2 * z / 120 by
    push_cast; ring]

theorem n26_p4_gAB_one (z : ℂ) : n26_p4_gAB z 1 = -oddCharTheta 60 n26_p4_cB (z / 2) := by
  simp only [n26_p4_gAB, oddCharTheta, n26_p4_chiAB, n26_p4_cB, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [show π * I * (n : ℂ) ^ 2 * (z / 2) / (60 : ℕ) = π * I * (n : ℂ) ^ 2 * z / 120 by
    push_cast; ring]
  ring

theorem n26_p4_im_inv {w : ℂ} (hw : 0 < w.im) : 0 < (-1 / w).im := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_im] at hw; exact lt_irrefl _ hw
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hw (normSq_pos.mpr hw0)

/-- `F_{χ_A}(w) = (−iw)^{−3/2}·(2/√5)·(s₁F_{χ_A}(−1/w) + s₂F_{χ_B}(−1/w))` (modulus 60). -/
theorem n26_p4_FA_S {w : ℂ} (hw : 0 < w.im) :
    oddCharTheta 60 n26_p4_cA w = (-I * w) ^ (-(3 : ℂ) / 2) * (((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (π / 5) : ℝ) * oddCharTheta 60 n26_p4_cA (-1 / w)
        + (Real.sin (2 * π / 5) : ℝ) * oddCharTheta 60 n26_p4_cB (-1 / w))) := by
  rw [oddCharTheta_S_inv (by norm_num) n26_p4_cA_periodic n26_p4_cA_neg hw,
    show oddCharHat 60 n26_p4_cA = fun n ↦
      (((2 / √5 : ℝ) : ℂ) * (Real.sin (π / 5) : ℝ)) * n26_p4_cA n
        + (((2 / √5 : ℝ) : ℂ) * (Real.sin (2 * π / 5) : ℝ)) * n26_p4_cB n from
      funext fun n ↦ by rw [n26_p4_hatA]; ring,
    oddCharTheta_lin (by norm_num) n26_p4_cA_periodic n26_p4_cB_periodic _ _ (n26_p4_im_inv hw)]
  ring

/-- `F_{χ_B}(w) = (−iw)^{−3/2}·(2/√5)·(s₂F_{χ_A}(−1/w) − s₁F_{χ_B}(−1/w))` (modulus 60). -/
theorem n26_p4_FB_S {w : ℂ} (hw : 0 < w.im) :
    oddCharTheta 60 n26_p4_cB w = (-I * w) ^ (-(3 : ℂ) / 2) * (((2 / √5 : ℝ) : ℂ) *
      ((Real.sin (2 * π / 5) : ℝ) * oddCharTheta 60 n26_p4_cA (-1 / w)
        - (Real.sin (π / 5) : ℝ) * oddCharTheta 60 n26_p4_cB (-1 / w))) := by
  rw [oddCharTheta_S_inv (by norm_num) n26_p4_cB_periodic n26_p4_cB_neg hw,
    show oddCharHat 60 n26_p4_cB = fun n ↦
      (((2 / √5 : ℝ) : ℂ) * (Real.sin (2 * π / 5) : ℝ)) * n26_p4_cA n
        + (-(((2 / √5 : ℝ) : ℂ) * (Real.sin (π / 5) : ℝ))) * n26_p4_cB n from
      funext fun n ↦ by rw [n26_p4_hatB]; ring,
    oddCharTheta_lin (by norm_num) n26_p4_cA_periodic n26_p4_cB_periodic _ _ (n26_p4_im_inv hw)]
  ring

theorem n26_p4_half_im {z : ℂ} (hz : 0 < z.im) : 0 < (z / 2).im := by
  rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]
  linarith

/-- The transformation law of Lemma P4 (v52): `g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z)` for
`Im z > 0` (principal power). -/
theorem n26_p4_law {z : ℂ} (hz : 0 < z.im) :
    n26_p4_gAB z = (-I * z / 2) ^ (-(3 : ℂ) / 2) •
      (n26_p4_S * n26_p4_J0).mulVec (n26_p4_gAB (-4 / z)) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl _ hz
  have hw := n26_p4_half_im hz
  have e1 : -4 / z / 2 = -1 / (z / 2) := by field_simp; ring
  have e2 : -I * (z / 2) = -I * z / 2 := by ring
  have hA := n26_p4_FA_S hw
  have hB := n26_p4_FB_S hw
  rw [e2] at hA hB
  rw [n26_p4_SJ_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      n26_p4_gAB_zero, n26_p4_gAB_one, e1, hA]
    ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, n26_p4_gAB_zero, n26_p4_gAB_one, e1, hB]
    ring

/-- Lemma P1 (i) of v51 (not tagged here): for an odd `120`-periodic `c`,
`F_c(z) = (−iz)^{−3/2}·F_ĉ(−1/z)` for `Im z > 0`, where `F_c(z) = Σ_{n≥1} n·c(n)·e^{πin²z/120}`
and `ĉ(m) = (−i/√120)·Σ_{a mod 120} c(a)·e^{2πima/120}`. The case `M = 120` of
`QSeries.Modular.oddCharTheta_S_inv`, which holds for every modulus (as used in v52, v54). -/
theorem n26_p4_lemmaP1_i {c : ℤ → ℂ} (hper : Function.Periodic c ((120 : ℕ) : ℤ))
    (hodd : ∀ n, c (-n) = -c n) {z : ℂ} (hz : 0 < z.im) :
    oddCharTheta 120 c z =
      (-I * z) ^ (-(3 : ℂ) / 2) * oddCharTheta 120 (oddCharHat 120 c) (-1 / z) :=
  oddCharTheta_S_inv (by norm_num) hper hodd hz

/-! ## The cusp `0` -/

theorem n26_p4_norm_cA_le (n : ℤ) : ‖n26_p4_cA n‖ ≤ 1 := by
  rw [n26_p4_cA, n26_p4_chiA]; split_ifs <;> simp

theorem n26_p4_norm_cB_le (n : ℤ) : ‖n26_p4_cB n‖ ≤ 1 := by
  rw [n26_p4_cB, n26_p4_chiB]; split_ifs <;> simp

/-- `|F_{χ_A}(w)| + |F_{χ_B}(w)| ≤ C·e^{−π·Im w/60}` for `Im w ≥ Y > 0` (modulus 60). -/
theorem n26_p4_N_le {Y : ℝ} (hY : 0 < Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, Y ≤ w.im →
      ‖oddCharTheta 60 n26_p4_cA w‖ + ‖oddCharTheta 60 n26_p4_cB w‖ ≤
        C * Real.exp (-π * w.im / 60) := by
  obtain ⟨CA, hCA, hA⟩ := oddCharTheta_norm_le (M := 60) (by norm_num) n26_p4_norm_cA_le hY
  obtain ⟨CB, hCB, hB⟩ := oddCharTheta_norm_le (M := 60) (by norm_num) n26_p4_norm_cB_le hY
  refine ⟨CA + CB, add_nonneg hCA hCB, fun w hw ↦ ?_⟩
  have h1 := hA w hw
  have h2 := hB w hw
  simp only [Nat.cast_ofNat] at h1 h2
  rw [add_mul]
  linarith

/-- In the sector `δ ≤ arg z ≤ π − δ`: `z ≠ 0` and `Im z ≥ |z|·sin δ`. -/
theorem n26_p4_sector {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {z : ℂ} (h1 : δ ≤ z.arg)
    (h2 : z.arg ≤ π - δ) : z ≠ 0 ∧ ‖z‖ * Real.sin δ ≤ z.im := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, arg_zero] at h1; linarith
  refine ⟨hz0, ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs : Real.sin δ ≤ Real.sin z.arg := by
    rcases le_total z.arg (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub z.arg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [Complex.sin_arg, le_div_iff₀ hn] at hs
  linarith

theorem n26_p4_coef_le (a b : ℂ) (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    ‖((2 / √5 : ℝ) : ℂ) * ((s : ℂ) * a + (t : ℂ) * b)‖ ≤ ‖a‖ + ‖b‖ := by
  have h5 : (2 : ℝ) ≤ √5 := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : |2 / √5| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]
    exact h5
  have h2 : ‖(s : ℂ) * a + (t : ℂ) * b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg a)
    have := mul_le_mul_of_nonneg_right ht (norm_nonneg b)
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |2 / √5| * ‖(s : ℂ) * a + (t : ℂ) * b‖ ≤ 1 * (‖a‖ + ‖b‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The law as a bound: `|g^{AB}(z)_i| ≤ |(−iz/2)^{−3/2}|·(|F_{χ_A}(−2/z)| + |F_{χ_B}(−2/z)|)`. -/
theorem n26_p4_norm_le_law {z : ℂ} (hz : 0 < z.im) (i : Fin 2) :
    ‖n26_p4_gAB z i‖ ≤ ‖(-I * z / 2) ^ (-(3 : ℂ) / 2)‖ *
      (‖oddCharTheta 60 n26_p4_cA (-1 / (z / 2))‖ +
        ‖oddCharTheta 60 n26_p4_cB (-1 / (z / 2))‖) := by
  have hw := n26_p4_half_im hz
  have e2 : -I * (z / 2) = -I * z / 2 := by ring
  have hA := n26_p4_FA_S hw
  have hB := n26_p4_FB_S hw
  rw [e2] at hA hB
  fin_cases i
  · simp only [Fin.zero_eta, n26_p4_gAB_zero, hA, norm_mul]
    rw [← norm_mul]
    exact mul_le_mul_of_nonneg_left
      (n26_p4_coef_le _ _ _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)) (norm_nonneg _)
  · simp only [Fin.mk_one, n26_p4_gAB_one, hB, norm_neg, norm_mul]
    rw [← norm_mul, sub_eq_add_neg, ← neg_mul, ← ofReal_neg]
    refine mul_le_mul_of_nonneg_left (n26_p4_coef_le _ _ _ _ (Real.abs_sin_le_one _) ?_)
      (norm_nonneg _)
    rw [abs_neg]
    exact Real.abs_sin_le_one _

theorem n26_p4_norm_le_direct (z : ℂ) (i : Fin 2) :
    ‖n26_p4_gAB z i‖ ≤
      ‖oddCharTheta 60 n26_p4_cA (z / 2)‖ + ‖oddCharTheta 60 n26_p4_cB (z / 2)‖ := by
  fin_cases i
  · simp only [Fin.zero_eta, n26_p4_gAB_zero]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · simp only [Fin.mk_one, n26_p4_gAB_one, norm_neg]
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem n26_p4_norm_u (z : ℂ) :
    ‖(-I * z / 2) ^ (-(3 : ℂ) / 2)‖ = (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) * ‖z‖ ^ (-(3 / 2 : ℝ)) := by
  rw [show -(3 : ℂ) / 2 = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have h : ‖-I * z / 2‖ = 1 / 2 * ‖z‖ := by
    rw [norm_div, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_ofNat]; ring
  rw [h, Real.mul_rpow (by norm_num) (norm_nonneg z)]

theorem n26_p4_im_dual {z : ℂ} (hz0 : z ≠ 0) : (-1 / (z / 2)).im = 2 * z.im / ‖z‖ ^ 2 := by
  rw [show -1 / (z / 2) = ((-2 : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp, im_ofReal_mul,
    inv_im, Complex.normSq_eq_norm_sq]
  ring

/-- The cusp clause of Lemma P4 (v52): `g^{AB}` is exponentially small at the cusp `0` in every
sector `δ ≤ arg z ≤ π − δ`: there are `C, c > 0` with
`|g^{AB}(z)_i| ≤ C·|z|^{−3/2}·e^{−c/|z|}` for all `z` in the sector and `i = 1, 2`. -/
theorem n26_p4_cusp {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℂ, δ ≤ z.arg → z.arg ≤ π - δ → ∀ i,
      ‖n26_p4_gAB z i‖ ≤ C * ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖) := by
  have hσ0 : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  set σ := Real.sin δ with hσ
  obtain ⟨C₁, hC₁, h₁⟩ := n26_p4_N_le (Y := 2 * σ) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := n26_p4_N_le (Y := σ / 2) (by positivity)
  set c : ℝ := π * σ / 30 with hc
  set b : ℝ := π * σ / 120 with hb
  set K : ℝ := (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) with hK
  have hc0 : 0 < c := by positivity
  have hb0 : 0 < b := by positivity
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  set T : ℝ := C₂ * (2 * Real.exp c / b ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨K * C₁ + T + 1, c, by positivity, hc0, fun z hz1 hz2 i ↦ ?_⟩
  obtain ⟨hz0, hzim⟩ := n26_p4_sector hδ hδ' hz1 hz2
  have hx : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have him : 0 < z.im := lt_of_lt_of_le (by positivity) hzim
  have hP : 0 < ‖z‖ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  have hPE : 0 ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖) := by positivity
  rcases le_total ‖z‖ 1 with hle | hge
  · -- near the cusp: the law
    have hw : 2 * σ / ‖z‖ ≤ (-1 / (z / 2)).im := by
      rw [n26_p4_im_dual hz0, div_le_div_iff₀ hx (by positivity)]
      nlinarith
    have hw' : 2 * σ ≤ (-1 / (z / 2)).im := by
      refine le_trans ?_ hw
      rw [le_div_iff₀ hx]
      nlinarith
    have h4 : Real.exp (-π * (-1 / (z / 2)).im / 60) ≤ Real.exp (-c / ‖z‖) := by
      refine Real.exp_le_exp.2 ?_
      have e : -c / ‖z‖ = -π * (2 * σ / ‖z‖) / 60 := by rw [hc]; field_simp; ring
      have := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
      rw [e]
      linarith
    calc ‖n26_p4_gAB z i‖
        ≤ ‖(-I * z / 2) ^ (-(3 : ℂ) / 2)‖ * (‖oddCharTheta 60 n26_p4_cA (-1 / (z / 2))‖ +
          ‖oddCharTheta 60 n26_p4_cB (-1 / (z / 2))‖) := n26_p4_norm_le_law him i
      _ ≤ K * ‖z‖ ^ (-(3 / 2 : ℝ)) * (C₁ * Real.exp (-c / ‖z‖)) := by
        rw [n26_p4_norm_u]
        exact mul_le_mul_of_nonneg_left
          ((h₁ _ hw').trans (mul_le_mul_of_nonneg_left h4 hC₁)) (by positivity)
      _ = K * C₁ * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖)) := by ring
      _ ≤ (K * C₁ + T + 1) * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖)) :=
        mul_le_mul_of_nonneg_right (by linarith) hPE
      _ = _ := by ring
  · -- away from the cusp: the series
    have e2 : (z / 2).im = z.im / 2 := by
      rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]; ring
    have hw' : σ / 2 ≤ (z / 2).im := by rw [e2]; nlinarith
    have h4 : Real.exp (-π * (z / 2).im / 60) ≤ Real.exp (-(b * ‖z‖)) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hzim Real.pi_pos.le
      rw [e2, hb]
      linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ b * ‖z‖ by positivity)
    have h5 : Real.exp (-(b * ‖z‖)) ≤ 2 / b ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      have e3 : Real.exp (-(b * ‖z‖)) * Real.exp (b * ‖z‖) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (-(b * ‖z‖))
      have e4 : 2 / b ^ 2 * (‖z‖ ^ 2)⁻¹ = 2 / (b * ‖z‖) ^ 2 := by field_simp
      have h9 : 0 ≤ Real.exp (-(b * ‖z‖)) * (b * ‖z‖) := by positivity
      have h10 := mul_le_mul_of_nonneg_left hq hpos.le
      rw [e3] at h10
      rw [e4, le_div_iff₀ (by positivity)]
      nlinarith
    have h6 : (‖z‖ ^ 2)⁻¹ ≤ ‖z‖ ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le hge (show (-2 : ℝ) ≤ -(3 / 2) by norm_num)
      rwa [Real.rpow_neg hx.le, Real.rpow_two] at this
    have h7 : 1 ≤ Real.exp c * Real.exp (-c / ‖z‖) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := div_le_self hc0.le hge
      rw [neg_div]
      linarith
    have h8 : Real.exp (-(b * ‖z‖)) ≤
        2 * Real.exp c / b ^ 2 * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖)) := by
      calc Real.exp (-(b * ‖z‖)) ≤ 2 / b ^ 2 * (‖z‖ ^ 2)⁻¹ := h5
        _ ≤ 2 / b ^ 2 * ‖z‖ ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = 2 / b ^ 2 * ‖z‖ ^ (-(3 / 2 : ℝ)) * 1 := (mul_one _).symm
        _ ≤ 2 / b ^ 2 * ‖z‖ ^ (-(3 / 2 : ℝ)) * (Real.exp c * Real.exp (-c / ‖z‖)) := by
          gcongr
        _ = _ := by ring
    calc ‖n26_p4_gAB z i‖
        ≤ ‖oddCharTheta 60 n26_p4_cA (z / 2)‖ + ‖oddCharTheta 60 n26_p4_cB (z / 2)‖ :=
          n26_p4_norm_le_direct z i
      _ ≤ C₂ * Real.exp (-(b * ‖z‖)) := (h₂ _ hw').trans (mul_le_mul_of_nonneg_left h4 hC₂)
      _ ≤ C₂ * (2 * Real.exp c / b ^ 2 * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖))) :=
        mul_le_mul_of_nonneg_left h8 hC₂
      _ = T * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖)) := by rw [hT]; ring
      _ ≤ (K * C₁ + T + 1) * (‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hPE
      _ = _ := by ring

/-! ## Lemma P4 -/

/-- **Lemma P4** (v52): for `Im z > 0`: `g^{AB}(z) = (−iz/2)^{−3/2}·𝒮J₀·g^{AB}(−4/z)`, where
`g^{AB}(z) = Σ_{n≥1} n·χ^{AB}(n)·e^{πin²z/120}`, `χ^{AB} = (χ_A, −χ_B)ᵀ` with the characters
modulo 60 of v38, `𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂]`, `s_j = sin(jπ/5)`, `J₀ = [0, −1; 1, 0]`. In
particular `g^{AB}` is exponentially small at the cusp `0` in every sector
`δ ≤ arg z ≤ π − δ`.

Scope: both clauses. The law: `z : ℂ` with `Im z > 0`; `g^{AB} = n26_p4_gAB : ℂ → Fin 2 → ℂ`
(the series as `tsum` over `n ≥ 0`, the term `n = 0` is `0`; `χ_A, χ_B` are `n26_p4_chiA`,
`n26_p4_chiB`), `𝒮 = n26_p4_S`, `J₀ = n26_p4_J0`, the product `𝒮J₀` acts by `Matrix.mulVec`,
and `(−iz/2)^{−3/2}` is the principal power `Complex.cpow`. The cusp clause is stated as an
explicit bound: for every `δ ∈ (0, π/2]` there are `C, c > 0` with
`|g^{AB}(z)_i| ≤ C·|z|^{−3/2}·e^{−c/|z|}` for both components `i` and all `z` with
`δ ≤ arg z ≤ π − δ` (`Complex.arg`; all such `z`, not only those near `0`).

[formalises: v52 Lemma P4] -/
theorem n26_lemmaP4 :
    (∀ z : ℂ, 0 < z.im → n26_p4_gAB z = (-I * z / 2) ^ (-(3 : ℂ) / 2) •
      (n26_p4_S * n26_p4_J0).mulVec (n26_p4_gAB (-4 / z))) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ π / 2 → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ z : ℂ, δ ≤ z.arg → z.arg ≤ π - δ → ∀ i,
        ‖n26_p4_gAB z i‖ ≤ C * ‖z‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-c / ‖z‖) :=
  ⟨fun _ hz ↦ n26_p4_law hz, fun _ hδ hδ' ↦ n26_p4_cusp hδ hδ'⟩

end MockTheta.N26
