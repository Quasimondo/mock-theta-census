module

public import QSeries.Cyclotomic.Window
public import QSeries.Cyclotomic.Factors
public import RogersRamanujan.NumberTheory.QTheory.Defs
import Mathlib.Tactic

/-!
# Cyclotomic factors of `q`-Pochhammer windows

For `s, δ : ℕ` the `q`-Pochhammer symbols `(Xˢ; X^δ)_n = ∏_{i<n} (1 − X^{s+δi})` and
`(−Xˢ; X^δ)_n = ∏_{i<n} (1 + X^{s+δi})` (RogersRamanujan's `qPochhammer`) are divisible by a
power of `Φ_d` that is read off the exponents `s + δi`:

* `cyclotomic_pow_dvd_qPochhammer`: `Φ_d ^ #{i < n : d ∣ s + δi} ∣ (Xˢ; X^δ)_n`;
* `cyclotomic_pow_dvd_qPochhammer_neg`: `Φ_{2r} ^ #{i < n : s + δi ≡ r (mod 2r)} ∣ (−Xˢ; X^δ)_n`;
* `cyclotomic_pow_div_dvd_qPochhammer`, `cyclotomic_pow_div_dvd_qPochhammer_neg`: if the
  congruence is solvable at all, the count is at least `⌊n/d⌋` (resp. `⌊n/(2r)⌋`), so
  `Φ_d ^ ⌊M/d⌋` divides every window `(X^{s+δk}; X^δ)_n` of length `n ≥ M`.

A window starting at the `k`-th factor is `(X^{s+δk}; X^δ)_n`, so the shift is part of `s`.
Over `ℚ` the count in the first item is the exact `Φ_d`-adic valuation (`1 − Xᵐ` is squarefree);
that is not formalised here.
-/

@[expose] public section

open Finset Polynomial

namespace QSeries.Cyclotomic

variable {R : Type*} [CommRing R]

lemma qPochhammer_X_pow (s δ n : ℕ) :
    qPochhammer ((X : R[X]) ^ s) (X ^ δ) n = ∏ i ∈ range n, (1 - (X : R[X]) ^ (s + δ * i)) := by
  unfold qPochhammer
  exact prod_congr rfl fun i _ ↦ by ring

lemma qPochhammer_neg_X_pow (s δ n : ℕ) :
    qPochhammer (-(X : R[X]) ^ s) (X ^ δ) n = ∏ i ∈ range n, (1 + (X : R[X]) ^ (s + δ * i)) := by
  unfold qPochhammer
  exact prod_congr rfl fun i _ ↦ by ring

/-- `c ^ #{i < n : P i} ∣ ∏_{i<n} f i` if `c ∣ f i` whenever `P i`. -/
lemma pow_card_filter_dvd_prod {M : Type*} [CommMonoid M] {c : M} (P : ℕ → Prop)
    [DecidablePred P] (f : ℕ → M) (hf : ∀ i, P i → c ∣ f i) (n : ℕ) :
    c ^ ((range n).filter P).card ∣ ∏ i ∈ range n, f i := by
  rw [← prod_filter_mul_prod_filter_not (range n) P, ← prod_const]
  exact dvd_mul_of_dvd_left (prod_dvd_prod_of_dvd _ _ fun i hi ↦ hf i (mem_filter.1 hi).2) _

/-- `Φ_d ^ #{i < n : d ∣ s + δi}` divides `(Xˢ; X^δ)_n = ∏_{i<n} (1 − X^{s+δi})`. -/
theorem cyclotomic_pow_dvd_qPochhammer (d s δ n : ℕ) :
    cyclotomic d R ^ ((range n).filter fun i ↦ d ∣ s + δ * i).card ∣
      qPochhammer ((X : R[X]) ^ s) (X ^ δ) n := by
  rw [qPochhammer_X_pow]
  exact pow_card_filter_dvd_prod _ _ (fun i hi ↦ cyclotomic_dvd_one_sub_X_pow R hi) n

/-- `Φ_{2r} ^ #{i < n : s + δi ≡ r (mod 2r)}` divides `(−Xˢ; X^δ)_n = ∏_{i<n} (1 + X^{s+δi})`. -/
theorem cyclotomic_pow_dvd_qPochhammer_neg {r : ℕ} (hr : 0 < r) (s δ n : ℕ) :
    cyclotomic (2 * r) R ^ ((range n).filter fun i ↦ (s + δ * i) % (2 * r) = r).card ∣
      qPochhammer (-(X : R[X]) ^ s) (X ^ δ) n := by
  rw [qPochhammer_neg_X_pow]
  exact pow_card_filter_dvd_prod _ _
    (fun i hi ↦ cyclotomic_two_mul_dvd_one_add_X_pow R hr hi) n

/-- `#{i < n : d ∣ s + δi} ≥ ⌊n/d⌋` as soon as `d ∣ s + δi₀` for some `i₀`. -/
theorem div_le_card_dvd {d s δ i₀ : ℕ} (hd : 0 < d) (h₀ : d ∣ s + δ * i₀) (n : ℕ) :
    n / d ≤ ((range n).filter fun i ↦ d ∣ s + δ * i).card := by
  refine div_le_card_filter_of_periodic (P := fun i ↦ d ∣ s + δ * i) hd (fun i ↦ ?_) h₀ n
  have : (s + δ * i) % d = (s + δ * (i % d)) % d := by
    conv_lhs => rw [← Nat.mod_add_div i d]
    rw [mul_add, ← add_assoc, show δ * (d * (i / d)) = d * (δ * (i / d)) by ring,
      Nat.add_mul_mod_self_left]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, this]

/-- `#{i < n : s + δi ≡ r (mod 2r)} ≥ ⌊n/(2r)⌋` as soon as the congruence has a solution. -/
theorem div_le_card_mod_eq {r s δ i₀ : ℕ} (hr : 0 < r) (h₀ : (s + δ * i₀) % (2 * r) = r)
    (n : ℕ) : n / (2 * r) ≤ ((range n).filter fun i ↦ (s + δ * i) % (2 * r) = r).card := by
  refine div_le_card_filter_of_periodic (P := fun i ↦ (s + δ * i) % (2 * r) = r) (by omega)
    (fun i ↦ ?_) h₀ n
  have : (s + δ * i) % (2 * r) = (s + δ * (i % (2 * r))) % (2 * r) := by
    conv_lhs => rw [← Nat.mod_add_div i (2 * r)]
    rw [mul_add, ← add_assoc, show δ * (2 * r * (i / (2 * r))) = 2 * r * (δ * (i / (2 * r))) by
      ring, Nat.add_mul_mod_self_left]
  rw [this]

/-- **Window divisor, `(Xˢ; X^δ)_n`.** If `d ∣ s + δi₀` for some `i₀` (e.g. `gcd(d, δ) = 1`),
then `Φ_d ^ ⌊M/d⌋` divides `(Xˢ; X^δ)_n` for every `n ≥ M`. -/
theorem cyclotomic_pow_div_dvd_qPochhammer {d s δ i₀ : ℕ} (hd : 0 < d) (h₀ : d ∣ s + δ * i₀)
    {M n : ℕ} (hn : M ≤ n) :
    cyclotomic d R ^ (M / d) ∣ qPochhammer ((X : R[X]) ^ s) (X ^ δ) n :=
  (pow_dvd_pow _ ((Nat.div_le_div_right hn).trans (div_le_card_dvd hd h₀ n))).trans
    (cyclotomic_pow_dvd_qPochhammer d s δ n)

/-- **Window divisor, `(−Xˢ; X^δ)_n`.** If `s + δi₀ ≡ r (mod 2r)` for some `i₀`, then
`Φ_{2r} ^ ⌊M/(2r)⌋` divides `(−Xˢ; X^δ)_n` for every `n ≥ M`. -/
theorem cyclotomic_pow_div_dvd_qPochhammer_neg {r s δ i₀ : ℕ} (hr : 0 < r)
    (h₀ : (s + δ * i₀) % (2 * r) = r) {M n : ℕ} (hn : M ≤ n) :
    cyclotomic (2 * r) R ^ (M / (2 * r)) ∣ qPochhammer (-(X : R[X]) ^ s) (X ^ δ) n :=
  (pow_dvd_pow _ ((Nat.div_le_div_right hn).trans (div_le_card_mod_eq hr h₀ n))).trans
    (cyclotomic_pow_dvd_qPochhammer_neg hr s δ n)

end QSeries.Cyclotomic
