module

public import MockTheta.N77FM106C
public import MockTheta.N76CM106
import Mathlib.Tactic

/-!
# v261 Observation M106 whole

The computed part: at the 14 pairs `(r, ℓ)` of §3 at which the criterion of Theorem 293 fails,
it does fail (`¬ n1_Cert r ℓ`, i.e. `ℓ ∣ N_r`), and `ℓ ≡ ±1 (mod r)` except at `(57, 7)`, where `7`
has order `3` modulo `57`; the primes named for `N_r`, `r ≤ 15`, divide `N_r` in the same sense and
satisfy the stated congruences (`2` has order `3` modulo `7`). The consequence is
`N76.n76_obsM106`.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.N76

/-- The 14 pairs `(r, ℓ)` of §3 of v261 at which the criterion fails. -/
def n77_f106_m106_pairs : List (ℕ × ℕ) :=
  [(5, 29), (15, 419), (21, 41), (21, 167), (21, 211), (23, 47), (25, 349), (27, 53), (27, 109),
    (27, 271), (41, 163), (49, 197), (57, 7), (69, 137)]

/-- **Observation M106** of v261. (1) At each of the 14 pairs `(r, ℓ)` (`ℓ·r ≤ 9999`) the
criterion of Theorem 293 fails: `¬ n1_Cert r ℓ`, i.e. `ℓ ∣ N_r`. (2) For all of them except
`(57, 7)`, `ℓ ≡ ±1 (mod r)`; `7` has order `3` modulo `57`. (3) The primes found in `N_r` for
`r ≤ 15` divide `N_r`: `29` (`r = 5`), `2` and `338687` (`r = 7`), `512009` and `939349`
(`r = 9`), `19997` (`r = 11`), `419` (`r = 15`); they are prime, `29 ≡ −1 (mod 5)`,
`338687 ≡ −1 (mod 7)`, `512009 ≡ −1`, `939349 ≡ 1 (mod 9)`, `19997 ≡ −1 (mod 11)`,
`419 ≡ −1 (mod 15)`, and `2` has order `3` modulo `7`. (4) The consequence: for distinct odd
primes `ℓ₁`, `ℓ₂` and `a, b ≥ 1`, `ℓ₁ ≡ ±1 (mod ℓ₂^b)` and `ℓ₂ ≡ ±1 (mod ℓ₁^a)` do not both hold.

Scope: "the criterion fails at `(r, ℓ)`" (`ℓ ∣ N_r`) is `¬ N1.n1_Cert r ℓ`: `A_r`, `B_r` have a
common root over a field of characteristic `ℓ` at an element of order `r`, which the certificates
of `N77FM106C` exhibit in `𝔽_{ℓ^f}`; `N_r` itself (a norm of a resultant) is not defined. Not
formalised: that these 14 are all the failing pairs with `ℓ·r ≤ 9999` (the search of §3, check 4;
the certificates of Corollary 125 (4) use one factor of `Φ_r` and do not give `n1_Cert`); the list
is taken from §3. The heuristic ("a random integer of the real subfield") is not a statement.
[formalises: v261 Observation M106 (given the list of failures of §3)] -/
theorem n77_f106_m106 :
    (∀ e ∈ n77_f106_m106_pairs, ¬ n1_Cert e.1 e.2) ∧
    (∀ e ∈ n77_f106_m106_pairs, e ≠ (57, 7) →
      (e.2 : ℤ) ≡ 1 [ZMOD e.1] ∨ (e.2 : ℤ) ≡ -1 [ZMOD e.1]) ∧ orderOf (7 : ZMod 57) = 3 ∧
    (¬ n1_Cert 5 29 ∧ ¬ n1_Cert 7 2 ∧ ¬ n1_Cert 7 338687 ∧ ¬ n1_Cert 9 512009 ∧
      ¬ n1_Cert 9 939349 ∧ ¬ n1_Cert 11 19997 ∧ ¬ n1_Cert 15 419) ∧
    ((29 : ℤ) ≡ -1 [ZMOD 5] ∧ (338687 : ℤ) ≡ -1 [ZMOD 7] ∧ (512009 : ℤ) ≡ -1 [ZMOD 9] ∧
      (939349 : ℤ) ≡ 1 [ZMOD 9] ∧ (19997 : ℤ) ≡ -1 [ZMOD 11] ∧ (419 : ℤ) ≡ -1 [ZMOD 15] ∧
      orderOf (2 : ZMod 7) = 3 ∧ orderOf (7 : ZMod 57) = 3 ∧
      Nat.Prime 29 ∧ Nat.Prime 338687 ∧ Nat.Prime 512009 ∧ Nat.Prime 939349 ∧
      Nat.Prime 19997 ∧ Nat.Prime 419) ∧
    (∀ {l₁ l₂ a b : ℕ}, l₁.Prime → l₂.Prime → l₁ ≠ 2 → l₂ ≠ 2 → l₁ ≠ l₂ → 1 ≤ a → 1 ≤ b →
      ¬ (((l₁ : ℤ) ≡ 1 [ZMOD (l₂ : ℤ) ^ b] ∨ (l₁ : ℤ) ≡ -1 [ZMOD (l₂ : ℤ) ^ b]) ∧
        ((l₂ : ℤ) ≡ 1 [ZMOD (l₁ : ℤ) ^ a] ∨ (l₂ : ℤ) ≡ -1 [ZMOD (l₁ : ℤ) ^ a]))) := by
  refine ⟨?_, ?_, n76_obsM106_congr.2.2.2.2.2.2.2.1, ⟨n77_f106_fail_5_29, n77_f106_fail_7_2,
    n77_f106_fail_7_338687, n77_f106_fail_9_512009, n77_f106_fail_9_939349, n77_f106_fail_11_19997,
    n77_f106_fail_15_419⟩, n76_obsM106_congr, fun h₁ h₂ h₁2 h₂2 hne ha hb ↦
      n76_obsM106 h₁ h₂ h₁2 h₂2 hne ha hb⟩
  · intro e he
    simp only [n77_f106_m106_pairs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    exacts [n77_f106_fail_5_29, n77_f106_fail_15_419, n77_f106_fail_21_41, n77_f106_fail_21_167,
      n77_f106_fail_21_211, n77_f106_fail_23_47, n77_f106_fail_25_349, n77_f106_fail_27_53,
      n77_f106_fail_27_109, n77_f106_fail_27_271, n77_f106_fail_41_163, n77_f106_fail_49_197,
      n77_f106_fail_57_7, n77_f106_fail_69_137]
  · intro e he hne
    simp only [n77_f106_m106_pairs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> first | exact absurd rfl hne | decide

end MockTheta.N77
