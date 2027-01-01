module

public import QSeries.Cyclotomic.Transfer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Non-vanishing at a root of unity from one evaluation modulo a prime

If `P ∈ ℤ[X]` vanishes at a primitive `N`-th root of unity `ω` of a field of characteristic `0`,
then `Φ_N ∣ P` (`QSeries.Cyclotomic.Transfer`), so `P(g) = 0` at every primitive `N`-th root `g`
of `𝔽_p`. Contrapositive: one evaluation `P(g) ≢ 0 (mod p)` proves `P(ω) ≠ 0` at every primitive
`N`-th root of unity at once (`aeval_ne_zero_of_modp`). Kernel-checkable form: `primCheck p g N`
(a `Bool` on natural numbers: `g^N ≡ 1`, `g^l ≢ 1` for `0 < l < N`, modulo `p`) certifies that
`g` is a primitive `N`-th root in `ZMod p` (`isPrimitiveRoot_of_primCheck`), and
`aeval_ne_zero_of_natCast` turns a value `v ∈ ℕ` with `v % p ≠ 0` into the non-vanishing.
Typical use: compute `P(g) mod p` by a recursion on natural numbers, evaluated by
`decide +kernel`, with a lemma identifying its cast in `ZMod p` with `aeval g P`.
-/

@[expose] public section

open Polynomial

namespace QSeries.Cyclotomic

/-- If `P(g) ≠ 0` at a primitive `N`-th root `g` of `ZMod p`, then `P(ω) ≠ 0` at every primitive
`N`-th root of unity `ω` of a field of characteristic `0`. -/
theorem aeval_ne_zero_of_modp {K : Type*} [Field K] [CharZero K] {N : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω N) (hN : 0 < N) {p : ℕ} [Fact p.Prime] {g : ZMod p}
    (hg : IsPrimitiveRoot g N) {P : ℤ[X]} (h : aeval g P ≠ 0) : aeval ω P ≠ 0 :=
  fun h0 ↦ h (aeval_eq_zero_of_cyclotomic hω hN h0 (hg.isRoot_cyclotomic hN))

/-- `g^N ≡ 1` and `g^l ≢ 1` for `0 < l < N`, modulo `p`. -/
def primCheck (p g N : ℕ) : Bool :=
  g ^ N % p == 1 && (List.range N).all fun l ↦ l == 0 || g ^ l % p != 1

lemma natCast_eq_one_iff {p : ℕ} (hp : 1 < p) (n : ℕ) : (n : ZMod p) = 1 ↔ n % p = 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 hp.ne']

/-- `primCheck p g N` certifies that `g` is a primitive `N`-th root of unity in `ZMod p`. -/
theorem isPrimitiveRoot_of_primCheck {p g N : ℕ} (hp : 1 < p) (hN : 0 < N)
    (h : primCheck p g N = true) : IsPrimitiveRoot (g : ZMod p) N := by
  simp only [primCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine IsPrimitiveRoot.mk_of_lt _ hN ?_ fun l hl hlN ↦ ?_
  · rw [← Nat.cast_pow, natCast_eq_one_iff hp]; exact h.1
  · rw [← Nat.cast_pow, ne_eq, natCast_eq_one_iff hp]
    rcases h.2 l hlN with h0 | h1
    · exact absurd h0 hl.ne'
    · exact h1

lemma natCast_ne_zero_iff {p : ℕ} (n : ℕ) : (n : ZMod p) ≠ 0 ↔ n % p ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- The kernel-checkable form: `P(ω) ≠ 0` at a primitive `N`-th root of unity `ω` (characteristic
`0`) from `primCheck p g N` and a natural number `v` with `v ≡ P(g)`, `v ≢ 0 (mod p)`. -/
theorem aeval_ne_zero_of_natCast {K : Type*} [Field K] [CharZero K] {N : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω N) (hN : 0 < N) {p g : ℕ} [hp : Fact p.Prime]
    (hg : primCheck p g N = true) {P : ℤ[X]} {v : ℕ} (hv : aeval (g : ZMod p) P = v)
    (hv0 : v % p ≠ 0) : aeval ω P ≠ 0 :=
  aeval_ne_zero_of_modp hω hN (isPrimitiveRoot_of_primCheck hp.out.one_lt hN hg)
    (hv ▸ (natCast_ne_zero_iff v).2 hv0)

end QSeries.Cyclotomic
