module

public import MockTheta.N77WPairs
public import MockTheta.N77UM106W
import Mathlib.Tactic

/-!
# v261 Observation M106 whole

`n77_ww_m106_search`: in the search of §3 of v261 (check 4) the criterion of Theorem 293 holds at
every tried pair other than the 14 failures, now including `(841, 5)` and `(1257, 5)`
(`N77WPairs`), which `N77.n77_uu_m106_search` left open. `n77_ww_m106`: this together with the
computed part and the consequence of `N77.n77_f106_m106`.
-/

@[expose] public section

namespace MockTheta.N77

open MockTheta.N1

/-- **The failure list of §3 is complete.** In the search of §3 (check 4) of v261, which tries
for each odd `3 ≤ h ≤ 9999` the primes `ℓ ∣ h` in the order of increasing cofactor `r = h/ℓ^a`
until the criterion of Theorem 293 holds (`n77_uu_tried h`, 3600 pairs in all), the criterion holds
(`N1.n1_Cert r ℓ`) at every tried pair `(r, ℓ)` other than the 14 pairs of §3, and each of the 14 is
tried and fails there. -/
theorem n77_ww_m106_search :
    (∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 → ∀ p ∈ n77_uu_tried h,
      p ∈ n77_f106_m106_pairs ∨ n1_Cert p.1 p.2) ∧
    (∀ e ∈ n77_f106_m106_pairs, (∃ h : ℕ, Odd h ∧ h ≤ 9999 ∧ e ∈ n77_uu_tried h) ∧
      ¬ n1_Cert e.1 e.2) := by
  refine ⟨fun h hodd h3 h9 p hp ↦ ?_, n77_uu_m106_search.2⟩
  rcases n77_uu_m106_search.1 h hodd h3 h9 p hp with h1 | h1 | h1
  · exact Or.inl h1
  · right
    simp only [n77_uu_open, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · exact n77_ww_n1_841_5
    · exact n77_ww_n1_1257_5
  · exact Or.inr h1

/-- **v261 Observation M106.** (0) The 14 pairs of §3 are all the failures of the criterion of
Theorem 293 in the search of §3 (`n77_ww_m106_search`). (1) At each of them the criterion fails:
`¬ n1_Cert r ℓ`, i.e. `ℓ ∣ N_r`. (2) For all of them except `(57, 7)`, `ℓ ≡ ±1 (mod r)`; `7` has
order `3` modulo `57`. (3) The primes named for `N_r`, `r ≤ 15`, divide `N_r`, are prime and
satisfy the stated congruences (`2` has order `3` modulo `7`). (4) The consequence: for distinct
odd primes `ℓ₁`, `ℓ₂` and `a, b ≥ 1`, `ℓ₁ ≡ ±1 (mod ℓ₂^b)` and `ℓ₂ ≡ ±1 (mod ℓ₁^a)` do not both
hold.

Scope: "the criterion fails at `(r, ℓ)`" (`ℓ ∣ N_r`) is `¬ N1.n1_Cert r ℓ` (`N_r`, a norm of a
resultant, is not defined); "the 14 pairs with `ℓ·r ≤ 9999` at which the criterion fails" is read
as in §3: the failures among the 3600 pairs tested by the search of check 4 (`n77_uu_tried`). The
other pairs with `ℓ·r ≤ 9999` (7831 in all) are not tested here. The heuristic ("a random integer
of the real subfield") is not a statement.
[formalises: v261 Observation M106 (the 14 pairs read as the failures of the search of §3)] -/
theorem n77_ww_m106 :
    ((∀ h : ℕ, Odd h → 3 ≤ h → h ≤ 9999 → ∀ p ∈ n77_uu_tried h,
      p ∈ n77_f106_m106_pairs ∨ n1_Cert p.1 p.2) ∧
    (∀ e ∈ n77_f106_m106_pairs, ∃ h : ℕ, Odd h ∧ h ≤ 9999 ∧ e ∈ n77_uu_tried h)) ∧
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
        ((l₂ : ℤ) ≡ 1 [ZMOD (l₁ : ℤ) ^ a] ∨ (l₂ : ℤ) ≡ -1 [ZMOD (l₁ : ℤ) ^ a]))) :=
  ⟨⟨n77_ww_m106_search.1, fun e he ↦ (n77_ww_m106_search.2 e he).1⟩, n77_f106_m106⟩

end MockTheta.N77

end
