module

public import MockTheta.BlrRoots
public import MockTheta.ForMathlib.GaussAlternating
import Mathlib.Tactic

/-!
# v251 Lemma P340 (1): the two-variable congruence for `v_κ^{(M)}(x; q)`

In a commutative ring with `q·q⁻¹ = 1` (`qi`), with `H_m(x) = Σ_i [m; i]_q xⁱ`,
`v_κ^{(M)}(x) = q^κ Σ_{l<M} (q)_l q^{l+1} H_{κ+l}(x)` and the polynomials
`π₀ = 0`, `π_{κ+1}(x) = q π_κ(qx) + qx π_κ(x) + q^{κ+1}x^κ`:
`v_κ^{(M)}(x) ≡ π_κ(x) + x^κ Σ_{n<M} (q)_n q^{−n(n+1)−κn} xⁿ (mod (q)_M)` for every `κ` and `M`.
The proof of v251: induction on `κ` from Theorem 274 of v250 (`blc_274a`), with
`H_{m+1}(x) = H_m(qx) + x H_m(x)` (the `q`-Pascal rule).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.BlrRoots

variable {R : Type*} [CommRing R]

/-- `H_{m+1}(x) = H_m(qx) + x·H_m(x)`. -/
lemma rk_H_succ (q : R) (m : ℕ) (x : R) :
    blc_H q (m + 1) x = blc_H q m (q * x) + x * blc_H q m x := by
  rw [blc_H, sum_qChoose_succ_mul, blc_H, blc_H, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- `v_κ^{(M)}(x) = q^κ Σ_{l<M} (q)_l q^{l+1} H_{κ+l}(x)`. -/
def rk_v340 (q : R) (κ M : ℕ) (x : R) : R :=
  q ^ κ * ∑ l ∈ range M, (q; q)_l * q ^ (l + 1) * blc_H q (κ + l) x

/-- `π₀ = 0`, `π_{κ+1}(x) = q π_κ(qx) + qx π_κ(x) + q^{κ+1}x^κ`. -/
def rk_π340 (q : R) : ℕ → R → R
  | 0, _ => 0
  | κ + 1, x => q * rk_π340 q κ (q * x) + q * x * rk_π340 q κ x + q ^ (κ + 1) * x ^ κ

/-- `x^κ Σ_{n<M} (q)_n q^{−n(n+1)−κn} xⁿ`, with `q⁻¹ = qi`. -/
def rk_G340 (q qi : R) (κ M : ℕ) (x : R) : R :=
  x ^ κ * ∑ n ∈ range M, (q; q)_n * qi ^ (n * (n + 1) + κ * n) * x ^ n

lemma rk_v340_succ (q : R) (κ M : ℕ) (x : R) :
    rk_v340 q (κ + 1) M x = q * rk_v340 q κ M (q * x) + q * x * rk_v340 q κ M x := by
  simp only [rk_v340, show ∀ l, κ + 1 + l = κ + l + 1 from fun l ↦ by ring, rk_H_succ, mul_add,
    sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun l _ ↦ by ring

section unit

variable {q qi : R} (hq : q * qi = 1)
include hq

lemma rk_pow_cancel (a b : ℕ) : q ^ a * qi ^ (a + b) = qi ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, hq, one_pow, one_mul]

/-- The `G`-part of the induction step, for `M + 1 ≥ 1`. -/
lemma rk_G340_step (κ M : ℕ) (x : R) :
    q * rk_G340 q qi κ (M + 1) (q * x) + q * x * rk_G340 q qi κ (M + 1) x =
      q ^ (κ + 1) * x ^ κ + rk_G340 q qi (κ + 1) (M + 1) x -
        (q; q)_(M + 1) * (x ^ (κ + M + 1) * qi ^ (M * M + κ * M + 2 * M)) := by
  induction M with
  | zero =>
    simp only [rk_G340, zero_add, range_one, sum_singleton, qPochhammer_zero,
      mul_zero, pow_zero, mul_one, add_zero, qPochhammer_one, mul_pow]
    ring
  | succ M ih =>
    have e1 : q ^ (κ + 1 + (M + 1)) * qi ^ ((M + 1) * (M + 1 + 1) + κ * (M + 1)) =
        qi ^ (M * M + κ * M + 2 * M) := by
      rw [show (M + 1) * (M + 1 + 1) + κ * (M + 1) =
        (κ + 1 + (M + 1)) + (M * M + κ * M + 2 * M) by ring, rk_pow_cancel hq]
    have e2 : q * qi ^ ((M + 1) * (M + 1 + 1) + κ * (M + 1)) =
        q ^ (M + 1 + 1) * qi ^ ((M + 1) * (M + 1) + κ * (M + 1) + 2 * (M + 1)) := by
      have := rk_pow_cancel hq (M + 1) ((M + 1) * (M + 1 + 1) + κ * (M + 1))
      rw [show (M + 1) * (M + 1) + κ * (M + 1) + 2 * (M + 1) =
        (M + 1) + ((M + 1) * (M + 1 + 1) + κ * (M + 1)) by ring, ← this]
      ring
    have e3 : (M + 1) * (M + 1 + 1) + (κ + 1) * (M + 1) =
        (M + 1) * (M + 1) + κ * (M + 1) + 2 * (M + 1) := by ring
    simp only [rk_G340] at ih ⊢
    have hP : (q; q)_(M + 1 + 1) = (q; q)_(M + 1) * (1 - q * q ^ (M + 1)) := qPochhammer_succ'
    rw [sum_range_succ _ (M + 1), sum_range_succ _ (M + 1), sum_range_succ _ (M + 1), hP, e3]
    rw [mul_pow] at ih ⊢
    have hx : x ^ (κ + 1) * x ^ (M + 1) = x ^ (κ + (M + 1) + 1) := by rw [← pow_add]; ring_nf
    linear_combination ih + (x ^ (κ + (M + 1)) * (q; q)_(M + 1)) * e1 +
      (x ^ (κ + (M + 1) + 1) * (q; q)_(M + 1)) * e2 -
      ((q; q)_(M + 1) * qi ^ ((M + 1) * (M + 1) + κ * (M + 1) + 2 * (M + 1))) * hx

/-- **Lemma P340** (v251), part 1: for every `κ ≥ 0` and `M`, in a commutative ring with
`q·q⁻¹ = 1`, `v_κ^{(M)}(x) ≡ π_κ(x) + x^κ Σ_{n<M} (q)_n q^{−n(n+1)−κn} xⁿ (mod (q)_M)`.

[formalises: v251 Lemma P340 (1)]

Scope: any commutative ring `R` with `q·qi = 1` (`qi = q⁻¹`) and any `x : R`, so in particular
`ℤ[q, q⁻¹, x]`; the congruence as `∃ c, v = π + G + (q)_M·c`; `π_κ` as a function of `x`
(`rk_π340`); every `M` (at `M = 0` it is empty). Part 2 (`π_κ(1; q)` is the `π_κ` of v154) is
not formalised here. -/
theorem lemmaP340_1 (κ M : ℕ) (x : R) : ∃ c : R,
    rk_v340 q κ M x = rk_π340 q κ x + rk_G340 q qi κ M x + (q; q)_M * c := by
  rcases M with _ | M
  · exact ⟨-rk_π340 q κ x, by simp [rk_v340, rk_G340]⟩
  induction κ generalizing x with
  | zero =>
    obtain ⟨c, hc⟩ : ∃ c, ∑ n ∈ range (M + 1), (q; q)_n * q ^ (n + 1) * blc_H q n x =
        ∑ i ∈ range (M + 1), (q; q)_i * qi ^ (i * (i + 1)) * x ^ i + (q; q)_(M + 1) * c :=
      ⟨_, (blc_274a hq (M + 1) x).trans (sub_eq_add_neg _ _ |>.trans (by rw [neg_mul_eq_mul_neg]))⟩
    refine ⟨c, ?_⟩
    simp only [rk_v340, rk_π340, rk_G340, pow_zero, one_mul, zero_add, zero_mul, add_zero]
    rw [hc]
  | succ κ ih =>
    obtain ⟨c1, h1⟩ := ih (q * x)
    obtain ⟨c2, h2⟩ := ih x
    have hG := rk_G340_step hq κ M x
    refine ⟨q * c1 + q * x * c2 - x ^ (κ + M + 1) * qi ^ (M * M + κ * M + 2 * M), ?_⟩
    rw [rk_v340_succ, h1, h2, rk_π340]
    linear_combination hG

end unit

end MockTheta.BlrRoots
