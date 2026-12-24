module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# The divisor function `λ(n) = Σ_{d ∣ n} min(d, n/d)`

`lamMin n = λ(n) = Σ_{d ∣ n} min(d, n/d)` is the arithmetic function in the Kronecker–Hurwitz
class number relations `Σ_s H(4n − s²) = 2σ(n) − λ(n)`, `Σ_s H(M − s²) = σ(M)/3 − λ(M)/2`
(`M` odd), and its generating function `Σ λ(n)qⁿ = Σ_{a,b≥1} min(a, b)q^{ab}` is the mock modular
part of `H(τ)θ(τ)`. Here:

* `sum_max_add_lamMin`: `Σ_{d ∣ n} max(d, n/d) + λ(n) = 2σ(n)`, so `2σ(n) − λ(n) = Σ max`;
* `two_mul_lamMin_add_sum_dist`: `2λ(n) + Σ_{d ∣ n} |d − n/d| = 2σ(n)` (with `|x − y|` as
  `(x − y) + (y − x)` in `ℕ`);
* `lamMin_eq_card`: `λ(n) = #{(d, k) : d ∣ n, 1 ≤ k ≤ min(d, n/d)}`, the coefficient form of
  `Σ_{a,b≥1} min(a,b)q^{ab} = Σ_{k≥1} Σ_{a,b≥k} q^{ab}`;
* `lamMin_eq_small`: `λ(n) = 2Σ_{d∣n, d² < n} d + Σ_{d∣n, d² = n} d`, the coefficient form of
  `Σ_{a,b≥1} min(a,b)q^{ab} = Σ_m m q^{m²} + 2Σ_a a q^{a²+a}/(1 − q^a)`;
* `lamMin_prime`, `lamMin_sq_prime`, `lamMin_one`: small cases.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace QSeries.ClassNumber

/-- `λ(n) = Σ_{d ∣ n} min(d, n/d)` (`λ(0) = 0`). -/
def lamMin (n : ℕ) : ℕ := ∑ d ∈ n.divisors, min d (n / d)

lemma lamMin_one : lamMin 1 = 1 := by decide

/-- `Σ_{d ∣ n} max(d, n/d) + λ(n) = 2σ(n)`. -/
theorem sum_max_add_lamMin (n : ℕ) :
    ∑ d ∈ n.divisors, max d (n / d) + lamMin n = 2 * σ 1 n := by
  unfold lamMin
  rw [← sum_add_distrib, sigma_one_apply, two_mul]
  have h := Nat.sum_div_divisors n id
  simp only [id] at h
  conv_rhs => arg 2; rw [← h]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun d _ ↦ by simp [max_add_min]

/-- `2λ(n) + Σ_{d ∣ n} |d − n/d| = 2σ(n)` (so `λ(n) = σ(n) − ½Σ_{d∣n}|d − n/d|`). -/
theorem two_mul_lamMin_add_sum_dist (n : ℕ) :
    2 * lamMin n + ∑ d ∈ n.divisors, ((d - n / d) + (n / d - d)) = 2 * σ 1 n := by
  rw [← sum_max_add_lamMin, two_mul, add_assoc, add_comm]
  congr 1
  rw [lamMin, ← sum_add_distrib]
  exact sum_congr rfl fun d _ ↦ by
    rcases le_total d (n / d) with h | h <;> simp [h]

/-- `λ(n)` counts the pairs `(d, k)` with `d ∣ n` and `1 ≤ k ≤ min(d, n/d)`. -/
theorem lamMin_eq_card (n : ℕ) :
    lamMin n = #(n.divisors.sigma fun d ↦ Icc 1 (min d (n / d))) := by
  rw [card_sigma, lamMin]
  simp

/-- `λ(n) = 2Σ_{d∣n, d² < n} d + Σ_{d∣n, d² = n} d` (`n ≥ 1`). -/
theorem lamMin_eq_small {n : ℕ} (hn : 0 < n) :
    lamMin n = 2 * ∑ d ∈ n.divisors, (if d * d < n then d else 0) +
      ∑ d ∈ n.divisors, (if d * d = n then d else 0) := by
  have hsw : ∑ d ∈ n.divisors, (if n < d * d then n / d else 0) =
      ∑ d ∈ n.divisors, (if d * d < n then d else 0) := by
    rw [← Nat.sum_div_divisors n (fun e ↦ if e * e < n then e else 0)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    have hq : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd0]
    simp only [hq]
    have : n < d * d ↔ k * k < n := by
      subst hk
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    simp [this]
  rw [two_mul, add_assoc]
  nth_rw 2 [← hsw]
  rw [lamMin, ← sum_add_distrib, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hq : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd0]
  rw [hq]
  rcases lt_trichotomy (d * d) n with h | h | h
  · have h1 : d ≤ k := by subst hk; nlinarith
    have h2 : ¬ n < d * d := by omega
    rw [min_eq_left h1]; split_ifs <;> omega
  · have h1 : d = k := by subst hk; nlinarith
    rw [← h1, min_self]; split_ifs <;> omega
  · have h1 : k ≤ d := by subst hk; nlinarith
    have h2 : ¬ d * d < n := by omega
    rw [min_eq_right h1]; split_ifs <;> omega

/-- `λ(p) = 2` for a prime `p`. -/
lemma lamMin_prime {p : ℕ} (hp : p.Prime) : lamMin p = 2 := by
  rw [lamMin, hp.divisors, sum_pair (Ne.symm hp.one_lt.ne')]
  simp [Nat.div_self hp.pos, hp.one_lt.le]

/-- `λ(p²) = p + 2` for a prime `p`. -/
lemma lamMin_sq_prime {p : ℕ} (hp : p.Prime) : lamMin (p ^ 2) = p + 2 := by
  rw [lamMin, Nat.divisors_prime_pow hp, sum_map, sum_range_succ, sum_range_succ,
    sum_range_one]
  have h1 := hp.one_lt
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.div_one, pow_one]
  rw [show p ^ 2 / p = p by rw [pow_two, Nat.mul_div_cancel _ hp.pos],
    Nat.div_self (by positivity)]
  have h2 : 1 < p ^ 2 := by nlinarith
  simp [h2.le]
  omega

end QSeries.ClassNumber
