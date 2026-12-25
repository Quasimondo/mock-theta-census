module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Counting in windows of consecutive integers

Elementary counting used to bound the multiplicity of a factor in a product over a window
`a, a + 1, …, a + L − 1` of consecutive indices.

* `pow_dvd_prod_window`: if `c ∣ f i` whenever `p ∣ i + e + 1`, then
  `c ^ (⌊(a + L + e)/p⌋ − ⌊(a + e)/p⌋)` divides `∏_{i < L} f (a + i)` (the exponent is the exact
  number of such `i` in the window);
* `div_le_window_count`: that number is at least `⌊M/p⌋` for every `M ≤ L`;
* `pow_div_dvd_prod_window`: the residue-class form, `c ^ ⌊L/p⌋ ∣ ∏_{i < L} f (a + i)` if
  `c ∣ f i` for all `i ≡ r (mod p)`;
* `div_le_card_filter_of_periodic`: a predicate on `ℕ` that is periodic mod `p` and holds
  somewhere holds for at least `⌊n/p⌋` of `0, …, n − 1`.

These work in any commutative monoid.
-/

@[expose] public section

open Finset

namespace QSeries.Cyclotomic

variable {R : Type*} [CommMonoid R]

/-- **Window divisibility.** If `c ∣ f i` whenever `p ∣ i + e + 1`, then
`c ^ (⌊(a + L + e)/p⌋ − ⌊(a + e)/p⌋) ∣ ∏_{i < L} f (a + i)`. The exponent is the number of
`i ∈ [a, a + L)` with `p ∣ i + e + 1`. -/
theorem pow_dvd_prod_window {c : R} {p e : ℕ} (f : ℕ → R)
    (hf : ∀ i, p ∣ i + e + 1 → c ∣ f i) (L a : ℕ) :
    c ^ ((a + L + e) / p - (a + e) / p) ∣ ∏ i ∈ range L, f (a + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmono : (a + e) / p ≤ (a + L + e) / p := Nat.div_le_div_right (by omega)
    rw [prod_range_succ, show a + (L + 1) + e = (a + L + e) + 1 by omega, Nat.succ_div]
    split_ifs with h
    · rw [show (a + L + e) / p + 1 - (a + e) / p = ((a + L + e) / p - (a + e) / p) + 1 by
        omega, pow_succ]
      exact mul_dvd_mul ih (hf _ (by simpa only [add_assoc] using h))
    · rw [add_zero]; exact dvd_mul_of_dvd_left ih _

/-- Any `L ≥ M` consecutive integers contain at least `⌊M/p⌋` elements of each residue class
mod `p`: `⌊M/p⌋ ≤ ⌊(a + L + e)/p⌋ − ⌊(a + e)/p⌋`. -/
theorem div_le_window_count {a L M p e : ℕ} (hL : M ≤ L) :
    M / p ≤ (a + L + e) / p - (a + e) / p := by
  have h1 := Nat.div_add_div_le_add_div (x := a + e) (y := L) (z := p)
  have h2 : M / p ≤ L / p := Nat.div_le_div_right hL
  rw [show a + e + L = a + L + e by omega] at h1
  omega

/-- **Window divisibility, residue-class form.** If `c ∣ f i` for every `i ≡ r (mod p)`, then
`c ^ ⌊M/p⌋ ∣ ∏_{i < L} f (a + i)` for every window of length `L ≥ M`. -/
theorem pow_div_dvd_prod_window {c : R} {p r : ℕ} (hp : 0 < p) (f : ℕ → R)
    (hf : ∀ i, i % p = r % p → c ∣ f i) {M L : ℕ} (hL : M ≤ L) (a : ℕ) :
    c ^ (M / p) ∣ ∏ i ∈ range L, f (a + i) := by
  set e := p - 1 - r % p
  have hr : r % p < p := Nat.mod_lt _ hp
  refine (pow_dvd_pow _ (div_le_window_count (a := a) (e := e) hL)).trans
    (pow_dvd_prod_window f (fun i hi ↦ hf i ?_) L a)
  obtain ⟨k, hk⟩ := hi
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · omega⟩
  have hi' : i = r % p + p * t := by rw [mul_add, mul_one] at hk; omega
  rw [hi', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- A predicate that is periodic mod `p` (`P i ↔ P (i % p)`) and holds at some `i₀` holds for at
least `⌊n/p⌋` of the indices `0, …, n − 1`. -/
theorem div_le_card_filter_of_periodic {P : ℕ → Prop} [DecidablePred P] {p : ℕ} (hp : 0 < p)
    (hP : ∀ i, P i ↔ P (i % p)) {i₀ : ℕ} (h₀ : P i₀) (n : ℕ) :
    n / p ≤ ((range n).filter P).card := by
  set r := i₀ % p
  have hr : r < p := Nat.mod_lt _ hp
  have hPr : P r := (hP i₀).1 h₀
  have himg : ((range (n / p)).image fun j ↦ r + p * j) ⊆ (range n).filter P := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have hj' := mem_range.1 hj
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
    · have : p * (j + 1) ≤ p * (n / p) := Nat.mul_le_mul_left _ hj'
      have := Nat.mul_div_le n p
      rw [mul_comm p (n / p)] at this
      nlinarith
    · rw [hP, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]; exact hPr
  calc n / p = ((range (n / p)).image fun j ↦ r + p * j).card := by
        rw [card_image_of_injective _ fun x y h ↦ by
          simpa [hp.ne'] using (Nat.add_left_cancel h)]
        simp
    _ ≤ _ := card_le_card himg

end QSeries.Cyclotomic
