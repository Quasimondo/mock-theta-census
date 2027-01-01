module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The unsigned and the alternating sum of `(−ζ; ζ)_i` at `ζ^M = −1`

Over a field `F`, for `ζ` with `ζ^M = −1` and `1 + ζ^j ≠ 0` for `j < M`, let
`P(y) = Σ_{i<M} (−ζ; ζ)_i y^i`. Then `(1 − y)P(y) = 1 + ζyP(ζy)` (`RootPochAlt.fe`), and
unrolling it `M` times from `y = −1` to `y = −ζ^M = 1` gives (`RootPochAlt.alt_sum_eq`)

  `Σ_{i<M} (−1)^i(−ζ; ζ)_i = ½Σ_{k<M} Π_{j<k} (−ζ^{j+1}/(1 + ζ^{j+1}))
      + Π_{j<M} (−ζ^{j+1}/(1 + ζ^j))·Σ_{i<M} (−ζ; ζ)_i`.

The sum on the right is `Σ_k (−1)^kζ^{k(k+1)/2}/(−ζ; ζ)_k`; at `ζ = e(−1/(2M))` its terms are
small except near `k = 0`, which makes the unsigned sum a multiple of the alternating one up
to a bounded error.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities.RootPochAlt

variable {F : Type*} [Field F]

/-- `(1 − y)P(y) = 1 + ζyP(ζy)` for `P(y) = Σ_{i<M} (−ζ; ζ)_i y^i`, when `ζ^M = −1`. -/
lemma fe {ζ : F} {M : ℕ} (hM : 0 < M) (hh : ζ ^ M = -1) (y : F) :
    (1 - y) * ∑ i ∈ range M, (-ζ; ζ)_i * y ^ i =
      1 + ζ * y * ∑ i ∈ range M, (-ζ; ζ)_i * (ζ * y) ^ i := by
  have hs : ∀ i, (-ζ; ζ)_(i + 1) = (-ζ; ζ)_i * (1 + ζ ^ (i + 1)) := by
    intro i; unfold qPochhammer; rw [prod_range_succ]; ring
  have hMz : (-ζ; ζ)_M = 0 := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hs, hh]; ring
  have h0 : (-ζ; ζ)_0 = 1 := by simp [qPochhammer]
  have tel := sum_range_sub' (fun i ↦ (-ζ; ζ)_i * y ^ i) M
  simp only [hMz, h0, zero_mul, sub_zero, pow_zero, mul_one] at tel
  have key : (1 - y) * ∑ i ∈ range M, (-ζ; ζ)_i * y ^ i -
      ζ * y * ∑ i ∈ range M, (-ζ; ζ)_i * (ζ * y) ^ i =
      ∑ i ∈ range M, ((-ζ; ζ)_i * y ^ i - (-ζ; ζ)_(i + 1) * y ^ (i + 1)) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hs]; ring
  rw [tel] at key
  linear_combination key

/-- The unsigned sum against the alternating sum (see the module docstring). -/
theorem alt_sum_eq {ζ : F} {M : ℕ} (hM : 0 < M) (hh : ζ ^ M = -1)
    (hne : ∀ j < M, 1 + ζ ^ j ≠ 0) :
    ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i =
      1 / 2 * ∑ k ∈ range M, ∏ j ∈ range k, (-ζ ^ (j + 1) / (1 + ζ ^ (j + 1))) +
        (∏ j ∈ range M, (-ζ ^ (j + 1) / (1 + ζ ^ j))) * ∑ i ∈ range M, (-ζ; ζ)_i := by
  set Q : ℕ → F := fun k ↦ ∑ i ∈ range M, (-ζ; ζ)_i * (-ζ ^ k) ^ i with hQ
  set c : ℕ → F := fun k ↦ ∏ j ∈ range k, (-ζ ^ (j + 1) / (1 + ζ ^ j)) with hc
  -- the functional equation at `y = −ζ^k`
  have hfe : ∀ k, (1 + ζ ^ k) * Q k = 1 - ζ ^ (k + 1) * Q (k + 1) := by
    intro k
    have h := fe hM hh (-ζ ^ k)
    simp only [hQ]
    rw [show ζ * -ζ ^ k = -ζ ^ (k + 1) by ring] at h
    linear_combination h
  -- one step
  have hstep : ∀ k < M, c k * Q k = c k / (1 + ζ ^ k) + c (k + 1) * Q (k + 1) := by
    intro k hk
    have h1 := hne k hk
    simp only [hc, prod_range_succ]
    generalize ∏ j ∈ range k, (-ζ ^ (j + 1) / (1 + ζ ^ j)) = p
    field_simp
    linear_combination p * hfe k
  have hind : ∀ n ≤ M, Q 0 = ∑ k ∈ range n, c k / (1 + ζ ^ k) + c n * Q n := by
    intro n hn
    induction n with
    | zero => simp [hc]
    | succ n ih =>
      rw [ih (by omega), sum_range_succ, hstep n (by omega)]; ring
  have hcd : ∀ k, c k / (1 + ζ ^ k) =
      1 / 2 * ∏ j ∈ range k, (-ζ ^ (j + 1) / (1 + ζ ^ (j + 1))) := by
    intro k
    induction k with
    | zero => simp [hc]; norm_num
    | succ k ih =>
      simp only [hc, prod_range_succ] at ih ⊢
      rw [mul_div_assoc, ← mul_assoc, ← ih]
      ring
  have h := hind M le_rfl
  simp_rw [hcd] at h
  have hQ0 : Q 0 = ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i := by
    simp only [hQ, pow_zero]; exact sum_congr rfl fun i _ ↦ by ring
  have hQM : Q M = ∑ i ∈ range M, (-ζ; ζ)_i := by
    simp only [hQ, hh, neg_neg, one_pow, mul_one]
  rw [hQ0, hQM, ← mul_sum] at h
  exact h

end QSeries.Identities.RootPochAlt
