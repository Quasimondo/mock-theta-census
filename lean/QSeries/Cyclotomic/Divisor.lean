module

public import QSeries.Cyclotomic.QPochhammer
public import QSeries.Cyclotomic.Product
import Mathlib.Tactic

/-!
# Window divisors of `q`-Pochhammer symbols

Combining the single-`d` window bounds of `QSeries.Cyclotomic.QPochhammer` over coprime
cyclotomic factors gives one divisor polynomial for all windows of length `≥ M`:

* `prod_cyclotomic_pow_div_dvd_qPochhammer`: `∏_{d ∈ S} Φ_d^{⌊M/d⌋} ∣ (Xˢ; X^δ)_n` in `ℤ[X]` for
  `n ≥ M`, if each `d ∈ S` is positive and divides some `s + δi`;
* `prod_cyclotomic_pow_div_dvd_qPochhammer_neg`: `∏_{r ∈ S} Φ_{2r}^{⌊M/(2r)⌋} ∣ (−Xˢ; X^δ)_n` if
  each `r ∈ S` is positive and `s + δi ≡ r (mod 2r)` for some `i`;
* the two standard cases: `∏_{d ≤ M odd} Φ_d^{⌊M/d⌋}` divides every window `(Xˢ; X²)_n` with
  `n ≥ M`, and `∏_{d ≤ M even} Φ_d^{⌊M/d⌋}` divides every window `(−Xˢ; X)_n` with
  `n ≥ M`.

Degrees of these divisors are in `QSeries.Cyclotomic.Degree`, their size at `|x| ≤ 1/2` in
`QSeries.Cyclotomic.LogBound`.
-/

@[expose] public section

open Finset Polynomial

namespace QSeries.Cyclotomic

/-- `∏_{d ∈ S} Φ_d^{⌊M/d⌋}` divides `(Xˢ; X^δ)_n` in `ℤ[X]` for every `n ≥ M`, provided every
`d ∈ S` is positive and the congruence `s + δi ≡ 0 (mod d)` is solvable. -/
theorem prod_cyclotomic_pow_div_dvd_qPochhammer {S : Finset ℕ} {s δ : ℕ}
    (hS : ∀ d ∈ S, 0 < d ∧ ∃ i₀, d ∣ s + δ * i₀) {M n : ℕ} (hn : M ≤ n) :
    ∏ d ∈ S, cyclotomic d ℤ ^ (M / d) ∣ qPochhammer ((X : ℤ[X]) ^ s) (X ^ δ) n :=
  prod_cyclotomic_pow_dvd_int (f := id) (Set.injOn_id _) fun d hd ↦ by
    obtain ⟨hd0, i₀, hi₀⟩ := hS d hd
    exact cyclotomic_pow_div_dvd_qPochhammer hd0 hi₀ hn

/-- `∏_{r ∈ S} Φ_{2r}^{⌊M/(2r)⌋}` divides `(−Xˢ; X^δ)_n` in `ℤ[X]` for every `n ≥ M`, provided
every `r ∈ S` is positive and `s + δi ≡ r (mod 2r)` is solvable. -/
theorem prod_cyclotomic_pow_div_dvd_qPochhammer_neg {S : Finset ℕ} {s δ : ℕ}
    (hS : ∀ r ∈ S, 0 < r ∧ ∃ i₀, (s + δ * i₀) % (2 * r) = r) {M n : ℕ} (hn : M ≤ n) :
    ∏ r ∈ S, cyclotomic (2 * r) ℤ ^ (M / (2 * r)) ∣ qPochhammer (-(X : ℤ[X]) ^ s) (X ^ δ) n :=
  prod_cyclotomic_pow_dvd_int (f := (2 * ·)) (fun _ _ _ _ h ↦ by simpa using h) fun r hr ↦ by
    obtain ⟨hr0, i₀, hi₀⟩ := hS r hr
    exact cyclotomic_pow_div_dvd_qPochhammer_neg hr0 hi₀ hn

/-- `∏_{d ≤ M odd} Φ_d^{⌊M/d⌋}` divides `(Xˢ; X²)_n = ∏_{i<n} (1 − X^{s+2i})` for every `s` and
`n ≥ M`. -/
theorem prod_cyclotomic_pow_div_odd_dvd (s : ℕ) {M n : ℕ} (hn : M ≤ n) :
    ∏ d ∈ (Icc 1 M).filter Odd, cyclotomic d ℤ ^ (M / d) ∣
      qPochhammer ((X : ℤ[X]) ^ s) (X ^ 2) n := by
  refine prod_cyclotomic_pow_div_dvd_qPochhammer (fun d hd ↦ ?_) hn
  obtain ⟨_, ⟨c, rfl⟩⟩ := mem_filter.1 hd
  exact ⟨by omega, s * c, ⟨s, by ring⟩⟩

/-- `∏_{d ≤ M even} Φ_d^{⌊M/d⌋}` divides `(−Xˢ; X)_n = ∏_{i<n} (1 + X^{s+i})` for every `s` and
`n ≥ M`. -/
theorem prod_cyclotomic_pow_div_even_dvd (s : ℕ) {M n : ℕ} (hn : M ≤ n) :
    ∏ d ∈ (Icc 1 M).filter Even, cyclotomic d ℤ ^ (M / d) ∣
      qPochhammer (-(X : ℤ[X]) ^ s) (X ^ 1) n := by
  refine prod_cyclotomic_pow_dvd_int (f := id) (Set.injOn_id _) fun d hd ↦ ?_
  obtain ⟨h1, ⟨r, rfl⟩⟩ := mem_filter.1 hd
  have hr : 0 < r := by have := (mem_Icc.1 h1).1; omega
  rw [id, ← two_mul]
  refine cyclotomic_pow_div_dvd_qPochhammer_neg hr (i₀ := 2 * r * s + r - s) ?_ hn
  have : s ≤ 2 * r * s + r := by nlinarith
  rw [one_mul, show s + (2 * r * s + r - s) = r + 2 * r * s by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end QSeries.Cyclotomic
