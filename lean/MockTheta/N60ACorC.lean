module

public import MockTheta.N60ALemmaP1
import Mathlib.Tactic

/-!
# Corollary C (v51), the finite identities

Notation of v51 §2 and Theorem 28 (ii) of v36: `D₁ = diag(e^{πi/120}, e^{49πi/120})`,
`χ^{AB} = (χ_A, −χ_B)ᵀ` (`N26.n26_p4_chiAB`), `ε_k(n) = (−1)^{(n−1)/2}·cos(πkn/15)` for odd
`n ≥ 1` (`n60a_eps`), `v(n) = (ε₄ + ε₁, ε₇ + ε₂)ᵀ(n)` (`n60a_v`).

* `n60a_corC_twist`: `D₁⁻¹·e^{πin²/120}·χ̂(n) = χ^{AB}(n)` for all `n ∈ ℤ` (an identity of
  integers for `n mod 120`: `χ_A(n) = χ₁(n)·(−1)^{(n²−1)/120}`,
  `χ_B(n) = χ₇(n)·(−1)^{(n²−49)/120}`);
* `n60a_corC_v`: `v(n) = (√15/2)·𝒮·χ^{AB}(n)` for odd `n ≥ 1` (through
  `cos 4x + cos x = 2cos(5x/2)cos(3x/2)`, `cos 7x + cos 2x = 2cos(9x/2)cos(5x/2)`, the sines
  at multiples of `π/6`, `π/5` and integer identities for `n mod 60`).
-/

@[expose] public section

open Complex Finset QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N60

open MockTheta.N26

/-- `D₁⁻¹ = diag(e^{−πi/120}, e^{−49πi/120})` (`D₁` of Theorem 28 (ii) of v36). -/
def n60a_D1inv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![cexp (-(π * I / 120)), cexp (-(49 * π * I / 120))]

/-- `ε_k(n) = (−1)^{(n−1)/2}·cos(πkn/15)` (v51 §2, `n` odd). -/
def n60a_eps (k : ℝ) (n : ℕ) : ℝ := (-1) ^ ((n - 1) / 2) * Real.cos (π * k * n / 15)

/-- `v(n) = (ε₄ + ε₁, ε₇ + ε₂)ᵀ(n)` (v51 §2). -/
def n60a_v (n : ℕ) : Fin 2 → ℂ :=
  ![((n60a_eps 4 n + n60a_eps 1 n : ℝ) : ℂ), ((n60a_eps 7 n + n60a_eps 2 n : ℝ) : ℂ)]

/-! ## The twist `D₁⁻¹·e^{πin²/120}` -/

theorem n60a_sq_emod240 (n : ℤ) : n ^ 2 % 240 = (n % 120) ^ 2 % 240 := by
  have e := Int.emod_add_ediv_mul n 120
  have e2 : n ^ 2 = (n % 120) ^ 2 + 240 * ((n % 120) * (n / 120) + 60 * (n / 120) ^ 2) := by
    nth_rewrite 1 [← e]; ring
  rw [e2, Int.add_mul_emod_self_left]

theorem n60a_twist_int (n : ℤ) :
    n26_p4_chiA n = n60a_chi1 n * (if n ^ 2 % 240 = 121 then -1 else 1) ∧
      n60a_chi1 n * ((n ^ 2 % 240 - 1) * (n ^ 2 % 240 - 121)) = 0 ∧
      n26_p4_chiB n = n60a_chi7 n * (if n ^ 2 % 240 = 169 then -1 else 1) ∧
      n60a_chi7 n * ((n ^ 2 % 240 - 49) * (n ^ 2 % 240 - 169)) = 0 := by
  have h0 := Int.emod_nonneg n (show (120 : ℤ) ≠ 0 by norm_num)
  have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < 120 by norm_num)
  have hA : n26_p4_chiA n = n26_p4_chiA (n % 120) := by
    rw [← n26_p4_chiA_emod n, ← n26_p4_chiA_emod (n % 120), Int.emod_emod_of_dvd _ (by norm_num)]
  have hB : n26_p4_chiB n = n26_p4_chiB (n % 120) := by
    rw [← n26_p4_chiB_emod n, ← n26_p4_chiB_emod (n % 120), Int.emod_emod_of_dvd _ (by norm_num)]
  rw [hA, hB, n60a_sq_emod240, ← n60a_chi1_emod, ← n60a_chi7_emod]
  generalize n % 120 = r at h0 h1
  interval_cases r <;> decide

theorem n60a_exp_sq240 (n j : ℤ) (h : n ^ 2 % 240 = j) :
    cexp (π * I * (n : ℂ) ^ 2 / 120) = cexp (π * I * j / 120) := by
  rw [← cexp_add_int_mul (π * I * j / 120) (n ^ 2 / 240)]
  congr 1
  have e := Int.emod_add_ediv_mul (n ^ 2) 240
  rw [h] at e
  have e' : ((n : ℂ)) ^ 2 = (j : ℂ) + ((n ^ 2 / 240 : ℤ) : ℂ) * 240 := by
    exact_mod_cast e.symm
  rw [e']
  ring

/-- **Corollary C** (v51), the finite identity: `D₁⁻¹·e^{πin²/120}·χ̂(n) = χ^{AB}(n)`. -/
theorem n60a_corC_twist (n : ℤ) :
    n60a_D1inv.mulVec (cexp (π * I * (n : ℂ) ^ 2 / 120) • n60a_chiHat n) = n26_p4_chiAB n := by
  obtain ⟨hA, hA', hB, hB'⟩ := n60a_twist_int n
  have hj0 := Int.emod_nonneg (n ^ 2) (show (240 : ℤ) ≠ 0 by norm_num)
  set j := n ^ 2 % 240 with hj
  have hE := n60a_exp_sq240 n j hj.symm
  ext i
  fin_cases i
  · simp only [n60a_D1inv, Matrix.mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, n60a_chiHat, n26_p4_chiAB, hE, n60a_c1, hA]
    rcases mul_eq_zero.1 hA' with h | h
    · simp [h]
    rcases mul_eq_zero.1 h with h | h
    · rw [show j = 1 by linarith, ← mul_assoc, ← Complex.exp_add,
        show -(π * I / 120) + π * I * ((1 : ℤ) : ℂ) / 120 = 0 by push_cast; ring]
      simp
    · rw [show j = 121 by linarith, ← mul_assoc, ← Complex.exp_add,
        show -(π * I / 120) + π * I * ((121 : ℤ) : ℂ) / 120 = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
      simp
  · simp only [n60a_D1inv, Matrix.mulVec_diagonal, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, n60a_chiHat, n26_p4_chiAB, hE,
      n60a_c7, hB]
    rcases mul_eq_zero.1 hB' with h | h
    · simp [h]
    rcases mul_eq_zero.1 h with h | h
    · rw [show j = 49 by linarith, ← mul_assoc, ← Complex.exp_add,
        show -(49 * π * I / 120) + π * I * ((49 : ℤ) : ℂ) / 120 = 0 by push_cast; ring]
      simp
    · rw [show j = 169 by linarith, ← mul_assoc, ← Complex.exp_add,
        show -(49 * π * I / 120) + π * I * ((169 : ℤ) : ℂ) / 120 = π * I by push_cast; ring,
        Complex.exp_pi_mul_I]
      simp

/-! ## The vector `v(n)` -/

/-- The integer identities behind `v(n) = (√15/2)·𝒮·χ^{AB}(n)` (`n = 2j + 1`). -/
theorem n60a_v_int (j : ℕ) :
    (-1) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveA (2 - j) = -n26_p4_chiB (2 * j + 1) ∧
      (-1) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveB (2 - j) = n26_p4_chiA (2 * j + 1) ∧
      sinSixB (2 * j + 1 + 3) = 0 ∧
      (-1) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveA (1 - 3 * j) = n26_p4_chiA (2 * j + 1) ∧
      (-1) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveB (1 - 3 * j) = n26_p4_chiB (2 * j + 1) := by
  have hj := Nat.mod_add_div j 30
  set r := j % 30 with hr
  set q := j / 30
  have hr30 : r < 30 := Nat.mod_lt _ (by norm_num)
  have e1 : ((-1 : ℤ)) ^ j = (-1) ^ r := by
    rw [← hj, pow_add, pow_mul]; norm_num
  have jz : (j : ℤ) = r + 30 * q := by exact_mod_cast hj.symm
  rw [e1, sinSixA_congr (show (2 * (j : ℤ) + 1 + 3) % 12 = (2 * (r : ℤ) + 1 + 3) % 12 by omega),
    sinSixB_congr (show (2 * (j : ℤ) + 1 + 3) % 12 = (2 * (r : ℤ) + 1 + 3) % 12 by omega),
    sinFiveA_congr (show (2 - (j : ℤ)) % 10 = (2 - (r : ℤ)) % 10 by omega),
    sinFiveB_congr (show (2 - (j : ℤ)) % 10 = (2 - (r : ℤ)) % 10 by omega),
    sinFiveA_congr (show (1 - 3 * (j : ℤ)) % 10 = (1 - 3 * (r : ℤ)) % 10 by omega),
    sinFiveB_congr (show (1 - 3 * (j : ℤ)) % 10 = (1 - 3 * (r : ℤ)) % 10 by omega),
    ← n26_p4_chiA_emod, ← n26_p4_chiB_emod,
    show (2 * (j : ℤ) + 1) % 60 = (2 * (r : ℤ) + 1) % 60 by omega]
  clear_value r q
  interval_cases r <;> decide

theorem n60a_cos_pair (x y : ℝ) :
    Real.cos (x + y) + Real.cos (x - y) = 2 * Real.cos x * Real.cos y := by
  rw [Real.cos_add, Real.cos_sub]; ring

theorem n60a_sqrt15 : √15 / 2 * (2 / √5) = √3 := by
  have h5 : (0 : ℝ) < √5 := by positivity
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.sqrt_mul (by norm_num)]
  field_simp

/-- **Corollary C** (v51), the vector `v`: `v(n) = (√15/2)·𝒮·χ^{AB}(n)` for odd `n ≥ 1`. -/
theorem n60a_corC_v (n : ℕ) (hn : Odd n) :
    n60a_v n = ((√15 / 2 : ℝ) : ℂ) • n26_p4_S.mulVec (n26_p4_chiAB n) := by
  obtain ⟨j, rfl⟩ := hn
  have hj : (2 * j + 1 - 1) / 2 = j := by omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := n60a_v_int j
  have c6 := n26_p4_cos_six (2 * j + 1)
  rw [i3] at c6
  have c10 := sin_int_mul_pi_div_five (2 - j)
  have c30 := sin_int_mul_pi_div_five (1 - 3 * j)
  set x : ℝ := π * (2 * j + 1) / 30 with hx
  have e6 : (5 * (π * ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / 30)) = 5 * x := by rw [hx]; push_cast; ring
  rw [e6] at c6
  have e10 : ((2 - (j : ℤ) : ℤ) : ℝ) * π / 5 = π / 2 - 3 * x := by rw [hx]; push_cast; ring
  have e30 : ((1 - 3 * (j : ℤ) : ℤ) : ℝ) * π / 5 = π / 2 - 9 * x := by rw [hx]; push_cast; ring
  rw [e10, Real.sin_pi_div_two_sub] at c10
  rw [e30, Real.sin_pi_div_two_sub] at c30
  have p1 := n60a_cos_pair (5 * x) (3 * x)
  have p2 := n60a_cos_pair (9 * x) (5 * x)
  have a4 : Real.cos (π * 4 * ((2 * j + 1 : ℕ) : ℝ) / 15) = Real.cos (5 * x + 3 * x) := by
    congr 1; rw [hx]; push_cast; ring
  have a1 : Real.cos (π * 1 * ((2 * j + 1 : ℕ) : ℝ) / 15) = Real.cos (5 * x - 3 * x) := by
    congr 1; rw [hx]; push_cast; ring
  have a7 : Real.cos (π * 7 * ((2 * j + 1 : ℕ) : ℝ) / 15) = Real.cos (9 * x + 5 * x) := by
    congr 1; rw [hx]; push_cast; ring
  have a2 : Real.cos (π * 2 * ((2 * j + 1 : ℕ) : ℝ) / 15) = Real.cos (9 * x - 5 * x) := by
    congr 1; rw [hx]; push_cast; ring
  have r1 : ((-1 : ℝ) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveA (2 - j) : ℝ) =
      -(n26_p4_chiB (2 * j + 1) : ℝ) := by exact_mod_cast i1
  have r2 : ((-1 : ℝ) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveB (2 - j) : ℝ) =
      (n26_p4_chiA (2 * j + 1) : ℝ) := by exact_mod_cast i2
  have r4 : ((-1 : ℝ) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveA (1 - 3 * j) : ℝ) =
      (n26_p4_chiA (2 * j + 1) : ℝ) := by exact_mod_cast i4
  have r5 : ((-1 : ℝ) ^ j * sinSixA (2 * j + 1 + 3) * sinFiveB (1 - 3 * j) : ℝ) =
      (n26_p4_chiB (2 * j + 1) : ℝ) := by exact_mod_cast i5
  have hs := n60a_sqrt15
  have v0 : n60a_eps 4 (2 * j + 1) + n60a_eps 1 (2 * j + 1) = √15 / 2 * (2 / √5) *
      (Real.sin (2 * π / 5) * n26_p4_chiA (2 * j + 1) -
        Real.sin (π / 5) * n26_p4_chiB (2 * j + 1)) := by
    rw [n60a_eps, n60a_eps, hj, a4, a1, ← mul_add, p1, hs]
    push_cast at c6 c10 ⊢
    rw [c6, c10]
    linear_combination √3 * Real.sin (π / 5) * r1 + √3 * Real.sin (2 * π / 5) * r2
  have v1 : n60a_eps 7 (2 * j + 1) + n60a_eps 2 (2 * j + 1) = √15 / 2 * (2 / √5) *
      (Real.sin (π / 5) * n26_p4_chiA (2 * j + 1) +
        Real.sin (2 * π / 5) * n26_p4_chiB (2 * j + 1)) := by
    rw [n60a_eps, n60a_eps, hj, a7, a2, ← mul_add, p2, hs]
    push_cast at c6 c30 ⊢
    rw [c6, c30]
    linear_combination √3 * Real.sin (π / 5) * r4 + √3 * Real.sin (2 * π / 5) * r5
  rw [n60a_S_mulVec]
  ext i
  fin_cases i
  · simp only [n60a_v, Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      n26_p4_chiAB, Matrix.cons_val_one, Matrix.cons_val_fin_one, v0]
    push_cast; ring
  · simp only [n60a_v, Fin.mk_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      n26_p4_chiAB, Matrix.cons_val_one, Matrix.cons_val_fin_one, v1]
    push_cast; ring

/-- **Corollary C** of v51 (the finite identities): `D₁⁻¹·e^{πin²/120}·χ̂(n) = χ^{AB}(n)` for
all `n`, and (FB) reads `v(n) = (√15/2)·𝒮·χ^{AB}(n)` for odd `n`.

Scope: `D₁⁻¹ = diag(e^{−πi/120}, e^{−49πi/120})` (`n60a_D1inv`), `χ̂ = n60a_chiHat`,
`χ^{AB} = (χ_A, −χ_B)ᵀ = N26.n26_p4_chiAB`, `𝒮 = N26.n26_p4_S`, `v = n60a_v` with
`ε_k(n) = (−1)^{(n−1)/2}·cos(πkn/15)`; `n ∈ ℤ` in the first identity, odd `n ∈ ℕ` in the
second. The integral formula for `𝐋(α)` (which uses Lemma P2 and the substitutions of §2) is not
formalised.

[formalises: v51 Corollary C (finite identities)] -/
theorem n60_corollaryC :
    (∀ n : ℤ, n60a_D1inv.mulVec (cexp (π * I * (n : ℂ) ^ 2 / 120) • n60a_chiHat n) =
      n26_p4_chiAB n) ∧
    (∀ n : ℕ, Odd n → n60a_v n = ((√15 / 2 : ℝ) : ℂ) • n26_p4_S.mulVec (n26_p4_chiAB n)) :=
  ⟨n60a_corC_twist, n60a_corC_v⟩

end MockTheta.N60
