module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# v261 Observation M106: the proved consequence

For `h = ℓ₁^a·ℓ₂^b` with distinct odd primes `ℓ₁`, `ℓ₂` and `a, b ≥ 1`, the conditions
`ℓ₁ ≡ ±1 (mod ℓ₂^b)` and `ℓ₂ ≡ ±1 (mod ℓ₁^a)` cannot hold together: they give `ℓ₁ ≥ ℓ₂^b − 1`
and `ℓ₂ ≥ ℓ₁^a − 1`, so `|ℓ₁ − ℓ₂| ≤ 1` (`n76_obsM106`). The congruences quoted in the
observation for the primes found in `N_r` are checked as well (`n76_obsM106_congr`).
-/

@[expose] public section

namespace MockTheta.N76

/-- `ℓ ≡ ±1 (mod M)` with `ℓ ≥ 2` gives `M ≤ ℓ + 1`. -/
lemma n76_m106_le {l M : ℤ} (hl : 2 ≤ l) (hM : 0 < M)
    (h : l ≡ 1 [ZMOD M] ∨ l ≡ -1 [ZMOD M]) : M ≤ l + 1 := by
  rcases h with h | h
  · have hd : M ∣ l - 1 := (Int.ModEq.dvd h.symm)
    have := Int.le_of_dvd (by omega) hd
    omega
  · have hd : M ∣ l + 1 := by
      have := Int.ModEq.dvd h.symm
      simpa using this
    exact Int.le_of_dvd (by omega) hd

/-- **v261 Observation M106**, its consequence (proved). For distinct odd primes `ℓ₁`, `ℓ₂` and
`a, b ≥ 1`, the two conditions `ℓ₁ ≡ ±1 (mod ℓ₂^b)` and `ℓ₂ ≡ ±1 (mod ℓ₁^a)` do not hold
together.

Scope: the statement of the consequence, for `h = ℓ₁^a·ℓ₂^b` written through its two prime
powers. The computed part of the observation (the 14 pairs `(r, ℓ)` with `ℓ·r ≤ 9999` at which
the criterion of Theorem 293 fails, and which primes divide the norms `N_r`) and the heuristic
are not formalised; the congruences it quotes for those primes are `n76_obsM106_congr`.
[formalises: v261 Observation M106 (the consequence)] -/
theorem n76_obsM106 {l₁ l₂ a b : ℕ} (h₁ : l₁.Prime) (h₂ : l₂.Prime) (h₁2 : l₁ ≠ 2)
    (h₂2 : l₂ ≠ 2) (hne : l₁ ≠ l₂) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ (((l₁ : ℤ) ≡ 1 [ZMOD (l₂ : ℤ) ^ b] ∨ (l₁ : ℤ) ≡ -1 [ZMOD (l₂ : ℤ) ^ b]) ∧
      ((l₂ : ℤ) ≡ 1 [ZMOD (l₁ : ℤ) ^ a] ∨ (l₂ : ℤ) ≡ -1 [ZMOD (l₁ : ℤ) ^ a])) := by
  rintro ⟨c₁, c₂⟩
  have p₁ := h₁.two_le
  have p₂ := h₂.two_le
  have o₁ := h₁.odd_of_ne_two h₁2
  have o₂ := h₂.odd_of_ne_two h₂2
  have e₁ : (l₂ : ℤ) ≤ (l₂ : ℤ) ^ b := by exact_mod_cast Nat.le_self_pow (by omega) l₂
  have e₂ : (l₁ : ℤ) ≤ (l₁ : ℤ) ^ a := by exact_mod_cast Nat.le_self_pow (by omega) l₁
  have f₁ := n76_m106_le (by exact_mod_cast p₁) (by positivity) c₁
  have f₂ := n76_m106_le (by exact_mod_cast p₂) (by positivity) c₂
  obtain ⟨s, hs⟩ := o₁
  obtain ⟨t, ht⟩ := o₂
  have : (l₁ : ℤ) ≠ l₂ := by exact_mod_cast hne
  omega

/-- The congruences of Observation M106 for the primes in `N_r`, `r ≤ 15`: `29 ≡ −1 (mod 5)`,
`338687 ≡ −1 (mod 7)`, `512009 ≡ −1`, `939349 ≡ 1 (mod 9)`, `19997 ≡ −1 (mod 11)`,
`419 ≡ −1 (mod 15)`; `2` has order `3` modulo `7` and `7` has order `3` modulo `57`; the six
numbers are prime. (That they divide `N_r` is not formalised.) -/
theorem n76_obsM106_congr :
    (29 : ℤ) ≡ -1 [ZMOD 5] ∧ (338687 : ℤ) ≡ -1 [ZMOD 7] ∧ (512009 : ℤ) ≡ -1 [ZMOD 9] ∧
    (939349 : ℤ) ≡ 1 [ZMOD 9] ∧ (19997 : ℤ) ≡ -1 [ZMOD 11] ∧ (419 : ℤ) ≡ -1 [ZMOD 15] ∧
    orderOf (2 : ZMod 7) = 3 ∧ orderOf (7 : ZMod 57) = 3 ∧
    Nat.Prime 29 ∧ Nat.Prime 338687 ∧ Nat.Prime 512009 ∧ Nat.Prime 939349 ∧
    Nat.Prime 19997 ∧ Nat.Prime 419 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)

end MockTheta.N76
