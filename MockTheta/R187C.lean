module

public import MockTheta.R187
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# v187 Lemma P183 (c): roots of even order, over `ℂ`

`|(−ζ; ζ)_{M−1}|² = M` at a primitive root `ζ` of order `N = 2M`, and
`(−ζ; ζ)_{M−1} = M^{1/2}·e(−(M−1)/8)` at `ζ = e(−1/N)`.
-/

@[expose] public section

open Finset Polynomial ComplexConjugate

namespace MockTheta.RK

/-- `Π_{k ≠ 0, M} (1 + ζ^k) = M`, the product over `1 ≤ k ≤ M − 1` times that over
`M + 1 ≤ k ≤ 2M − 1`. -/
lemma rk_prod_even {F : Type*} [Field F] {ζ : F} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M))
    (hM : 0 < M) :
    (∏ j ∈ range (M - 1), (1 + ζ ^ (j + 1))) * ∏ j ∈ range (M - 1), (1 + ζ ^ (M + (j + 1))) =
      M := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hζM : ζ ^ (M' + 1) = -1 := by
    have := hζ.pow_of_dvd (by omega : M' + 1 ≠ 0) (dvd_mul_left (M' + 1) 2)
    rw [Nat.mul_div_cancel _ hM] at this
    exact this.eq_neg_one_of_two_right
  have hP := X_pow_sub_C_eq_prod hζ (α := 1) (a := 1) (by omega) (one_pow _)
  rw [two_mul, prod_range_add, prod_range_succ', prod_range_succ'] at hP
  simp only [mul_one, pow_zero, map_one, add_zero, hζM, map_neg] at hP
  set Q : F[X] := (∏ j ∈ range M', (X - C (ζ ^ (j + 1)))) *
    ∏ j ∈ range M', (X - C (ζ ^ (M' + 1 + (j + 1)))) with hQ
  have h1 : (X ^ 2 - 1 : F[X]) * Q = (X ^ 2 - 1) * ∑ j ∈ range (M' + 1), (X ^ 2) ^ j := by
    rw [mul_comm (X ^ 2 - 1 : F[X]) (∑ j ∈ range (M' + 1), _), geom_sum_mul, ← pow_mul,
      show 2 * (M' + 1) = M' + 1 + (M' + 1) by ring, hP, hQ]
    ring
  have hne : (X ^ 2 - 1 : F[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero (R := F) two_pos 1
  have h2 := congrArg (eval (-1 : F)) (mul_left_cancel₀ hne h1)
  simp only [hQ, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_pow] at h2
  norm_num at h2
  have e : ∀ x : F, -1 - x = (-1) * (1 + x) := fun x ↦ by ring
  simp_rw [e, prod_mul_distrib, prod_const, card_range] at h2
  rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h2
  rw [Nat.add_sub_cancel, h2]
  push_cast; ring

open Complex in
/-- `|(−ζ; ζ)_{M−1}|² = M` at a primitive root of order `2M` in `ℂ`. -/
lemma rk_P183c_norm {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    normSq (∏ j ∈ range (M - 1), (1 + ζ ^ (j + 1))) = M := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hc : conj ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  have hconj : conj (∏ j ∈ range (M - 1), (1 + ζ ^ (j + 1))) =
      ∏ j ∈ range (M - 1), (1 + ζ ^ (M + (j + 1))) := by
    rw [map_prod, ← prod_range_reflect (fun j ↦ 1 + ζ ^ (M + (j + 1)))]
    refine prod_congr rfl fun j hj ↦ ?_
    simp only [mem_range] at hj
    rw [map_add, map_one, map_pow, hc, inv_pow]
    congr 1
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_add, show j + 1 + (M + (M - 1 - 1 - j + 1)) = 2 * M by omega, hζ.pow_eq_one]
  have h := rk_prod_even hζ hM
  rw [← hconj, mul_conj] at h
  exact_mod_cast h

open Complex in
lemma rk_one_add_exp (θ : ℝ) :
    1 + exp (-(2 * θ) * I) = exp (-θ * I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
  push_cast
  rw [Complex.cos, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← exp_add, ← exp_add,
    show -(θ : ℂ) * I + θ * I = 0 by ring, show -(θ : ℂ) * I + -θ * I = -(2 * θ) * I by ring,
    exp_zero]

open Complex Real in
/-- **Lemma P183 (c)**, the value at `ζ = e(−1/N)`: `(−ζ; ζ)_{M−1} = M^{1/2}·e(−(M−1)/8)`. -/
lemma rk_P183c_value {M : ℕ} (hM : 0 < M) :
    ∏ j ∈ range (M - 1), (1 + Complex.exp (-(2 * π * I) / (2 * M)) ^ (j + 1)) =
      (Real.sqrt M : ℂ) * Complex.exp (2 * π * I * (-((M : ℂ) - 1) / 8)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- each factor
  have hfac : ∀ j : ℕ, 1 + Complex.exp (-(2 * π * I) / (2 * M)) ^ (j + 1) =
      Complex.exp (-(π * (j + 1) / (2 * M) : ℝ) * I) *
        ((2 * Real.cos (π * (j + 1) / (2 * M)) : ℝ) : ℂ) := fun j ↦ by
    rw [← rk_one_add_exp, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  simp_rw [hfac]
  rw [prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod]
  set R : ℝ := ∏ j ∈ range (M - 1), 2 * Real.cos (π * (j + 1) / (2 * M)) with hR
  have hRpos : 0 < R := prod_pos fun j hj ↦ by
    simp only [mem_range] at hj
    refine mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by
      have : 0 < π * ((j : ℝ) + 1) / (2 * M) := by positivity
      linarith [Real.pi_pos], ?_⟩)
    rw [div_lt_iff₀ (by positivity)]
    have : (j : ℝ) + 1 < M := by exact_mod_cast (show j + 1 < M by omega)
    nlinarith [Real.pi_pos]
  -- the phase
  have hsum : ∑ j ∈ range (M - 1), (-(π * ((j : ℝ) + 1) / (2 * M) : ℝ) : ℂ) * I =
      2 * π * I * (-((M : ℂ) - 1) / 8) := by
    have hg := sum_range_id_mul_two M
    have hs : ∑ j ∈ range (M - 1), ((j : ℂ) + 1) = (M : ℂ) * (M - 1) / 2 := by
      have e : ∑ j ∈ range (M - 1), ((j : ℂ) + 1) = ∑ j ∈ range M, (j : ℂ) := by
        obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rw [Nat.add_sub_cancel, sum_range_succ']; push_cast; simp
      rw [e]
      have : ((∑ i ∈ range M, i : ℕ) : ℂ) * 2 = (M : ℂ) * ((M - 1 : ℕ) : ℂ) := by
        exact_mod_cast hg
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linear_combination this / 2
    rw [← sum_mul]
    push_cast
    rw [sum_neg_distrib]
    have e2 : ∑ x ∈ range (M - 1), (π : ℂ) * ((x : ℂ) + 1) / (2 * M) =
        π / (2 * M) * ∑ x ∈ range (M - 1), ((x : ℂ) + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [e2, hs]
    field_simp
    ring
  -- the modulus
  have hprim : IsPrimitiveRoot (Complex.exp (-(2 * π * I) / (2 * M))) (2 * M) := by
    have := (Complex.isPrimitiveRoot_exp (2 * M) (by omega)).inv
    rw [← Complex.exp_neg, ← neg_div] at this
    exact_mod_cast this
  have hnorm := rk_P183c_norm hprim hM
  simp_rw [hfac] at hnorm
  rw [prod_mul_distrib, ← Complex.exp_sum, ← Complex.ofReal_prod, ← hR, ← sum_mul] at hnorm
  simp_rw [← Complex.ofReal_neg] at hnorm
  rw [← Complex.ofReal_sum, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, Complex.normSq_ofReal] at hnorm
  have hR2 : R = Real.sqrt M := by
    rw [← Real.sqrt_sq hRpos.le]; congr 1; linarith
  rw [hsum, hR2]
  ring

open Complex Real in
/-- **Lemma P183** (v187), whole: parts (a) and (b) and the first claim of (c) as in
`lemmaP183_ab` (over any field `F`), and the rest of (c) over `ℂ`: at a primitive root `ζ` of
even order `N = 2M`, `|(−ζ; ζ)_{M−1}|² = M`, and for `ζ = e(−1/N)`,
`(−ζ; ζ)_{M−1} = M^{1/2}·e(−(M−1)/8)`.

Scope: as for `lemmaP183_ab` (arbitrary sequences satisfying the recurrences, `V_e° = rk_Vo`);
`(−ζ; ζ)_{M−1} = Π_{j<M−1}(1 + ζ^{j+1})`, `|·|² = normSq`, `e(x) = exp(2πix)`.

[formalises: v187 Lemma P183] -/
theorem lemmaP183 {F : Type*} [Field F] :
    ((∀ {q : F}, q ≠ 0 → (∀ m : ℤ, 1 + q ^ m ≠ 0) → ∀ (k : ℤ) {a V W : ℤ → F}, a 0 = 1 →
        (∀ m ≤ 0, a m * (1 + q ^ m) = -a (m - 1) * q ^ m) → V 0 = 1 →
        (∀ m, V m - V (m - 1) = 2 * rk_cz q k m) → W 0 = 1 →
        (∀ m, W m - W (m - 1) = 2 * rk_cz q (1 - k) m) → ∀ i : ℕ,
        a (-1 - i) = -2 * (-1) ^ i * ∏ j ∈ range i, (1 + q ^ (j + 1)) ∧ V (-1 - i) = 1 - W i) ∧
      (∀ {ζ : F} {N : ℕ}, IsPrimitiveRoot ζ N → Odd N → (2 : F) ≠ 0 →
        ∀ (k : ℤ) {a V W : ℤ → F},
        a 0 = 1 → (∀ m, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) → V 0 = 1 →
        (∀ m, V m - V (m - 1) = 2 * rk_cz ζ k m) → W 0 = 1 →
        (∀ m, W m - W (m - 1) = 2 * rk_cz ζ (1 - k) m) →
        (∀ m : ℤ, a (m + N) = -a m / 2) ∧
        (∀ m : ℤ, V (m + N) - rk_Vo ζ N k = -(V m - rk_Vo ζ N k)) ∧
        ∏ j ∈ range (N - 1), (1 + ζ ^ (j + 1)) = 1 ∧ rk_Vo ζ N k + rk_Vo ζ N (1 - k) = 1) ∧
      (∀ {ζ : F} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ {a : ℤ → F},
        (∀ m ≤ 0, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) → ∀ m : ℤ, m < -M → a m = 0)) ∧
    (∀ {ζ : ℂ} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      normSq (∏ j ∈ range (M - 1), (1 + ζ ^ (j + 1))) = M) ∧
    (∀ {M : ℕ}, 0 < M →
      ∏ j ∈ range (M - 1), (1 + Complex.exp (-(2 * π * I) / (2 * M)) ^ (j + 1)) =
        (Real.sqrt M : ℂ) * Complex.exp (2 * π * I * (-((M : ℂ) - 1) / 8))) :=
  ⟨lemmaP183_ab, fun hζ hM ↦ rk_P183c_norm hζ hM, fun hM ↦ rk_P183c_value hM⟩

end MockTheta.RK
