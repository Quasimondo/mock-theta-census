module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Even and odd parts of a series

For a summable `f : ℕ → R` in a complete normed ring, the sums over the even and over the odd
indices are the even and the odd part of `ε ↦ Σ_n εⁿ f(n)` at `ε = ±1`:

* `two_mul_tsum_even`: `2·Σ_n f(2n) = Σ_n f(n) + Σ_n (−1)ⁿ f(n)`;
* `two_mul_tsum_odd`: `2·Σ_n f(2n + 1) = Σ_n f(n) − Σ_n (−1)ⁿ f(n)`;
* `summable_neg_one_pow_mul`: `Σ_n (−1)ⁿ f(n)` is summable.

Source: `MockTheta/N24Series.lean` (the even and odd parts in `y` of
`H(y; q) = Σ_m y^m q^{m²/4}/(q; q)_m`, v6 §1).
-/

@[expose] public section

namespace QSeries.Analytic

variable {R : Type*} [NormedRing R] [CompleteSpace R] {f : ℕ → R}

/-- With `f`, also `n ↦ (−1)ⁿ f(n)` is summable. -/
theorem summable_neg_one_pow_mul (hf : Summable f) : Summable fun n ↦ (-1 : R) ^ n * f n := by
  have he : Summable fun n ↦ f (2 * n) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun n ↦ f (2 * n + 1) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have he' : HasSum (fun n ↦ (-1 : R) ^ (2 * n) * f (2 * n)) (∑' n, f (2 * n)) := by
    simpa using he.hasSum
  have ho' : HasSum (fun n ↦ (-1 : R) ^ (2 * n + 1) * f (2 * n + 1)) (-∑' n, f (2 * n + 1)) := by
    simpa [pow_succ] using ho.hasSum.neg
  exact (HasSum.even_add_odd (f := fun n ↦ (-1 : R) ^ n * f n) he' ho').summable

/-- `2·Σ_n f(2n) = Σ_n f(n) + Σ_n (−1)ⁿ f(n)`. -/
theorem two_mul_tsum_even (hf : Summable f) :
    2 * ∑' n, f (2 * n) = ∑' n, f n + ∑' n, (-1 : R) ^ n * f n := by
  have he : Summable fun n ↦ f (2 * n) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun n ↦ f (2 * n + 1) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have he' : HasSum (fun n ↦ (-1 : R) ^ (2 * n) * f (2 * n)) (∑' n, f (2 * n)) := by
    simpa using he.hasSum
  have ho' : HasSum (fun n ↦ (-1 : R) ^ (2 * n + 1) * f (2 * n + 1)) (-∑' n, f (2 * n + 1)) := by
    simpa [pow_succ] using ho.hasSum.neg
  have h1 := (HasSum.even_add_odd (f := f) he.hasSum ho.hasSum).tsum_eq
  have h2 := (HasSum.even_add_odd (f := fun n ↦ (-1 : R) ^ n * f n) he' ho').tsum_eq
  generalize ∑' n, f (2 * n) = E at h1 h2 ⊢
  generalize ∑' n, f (2 * n + 1) = O at h1 h2 ⊢
  rw [h1, h2, two_mul]
  abel

/-- `2·Σ_n f(2n + 1) = Σ_n f(n) − Σ_n (−1)ⁿ f(n)`. -/
theorem two_mul_tsum_odd (hf : Summable f) :
    2 * ∑' n, f (2 * n + 1) = ∑' n, f n - ∑' n, (-1 : R) ^ n * f n := by
  have he : Summable fun n ↦ f (2 * n) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun n ↦ f (2 * n + 1) :=
    hf.comp_injective fun a b h ↦ by simpa using h
  have he' : HasSum (fun n ↦ (-1 : R) ^ (2 * n) * f (2 * n)) (∑' n, f (2 * n)) := by
    simpa using he.hasSum
  have ho' : HasSum (fun n ↦ (-1 : R) ^ (2 * n + 1) * f (2 * n + 1)) (-∑' n, f (2 * n + 1)) := by
    simpa [pow_succ] using ho.hasSum.neg
  have h1 := (HasSum.even_add_odd (f := f) he.hasSum ho.hasSum).tsum_eq
  have h2 := (HasSum.even_add_odd (f := fun n ↦ (-1 : R) ^ n * f n) he' ho').tsum_eq
  generalize ∑' n, f (2 * n) = E at h1 h2 ⊢
  generalize ∑' n, f (2 * n + 1) = O at h1 h2 ⊢
  rw [h1, h2, two_mul]
  abel

end QSeries.Analytic
