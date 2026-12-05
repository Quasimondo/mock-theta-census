# Stress test, round 14c: Theorem 136 and Observation M28 (v141); the rest not reached

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v14c.md`.

Scripts: `psi_star/stress14c/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v101` … `v108`, `v125`, `v128`, `v131` … `v141`. Reused, my own round 13d code, including the terms of the rule built directly from v101 (not from Theorem 135).

**Done:** the first two items of Priority 1, Theorem 136 and Observation M28, as tests and as a reading.
**Not done:** Theorem 125, Theorems 129 and 130, Step 2 of Theorem 126 (the rest of Priority 1), and Priorities 2 and 3.

## Summary

**Nothing is violated, and the proof of Theorem 136 has no gap.**

- **Summability (Theorem 136 (a)), with actual orders.** For each ℓ, I took the smallest order of T_ℓ[s, κ] over κ, computed from the rule. The largest s whose terms reach below Q^N:

  | N | s_max for ℓ = 1, 2, 3 | s_max for ℓ = 4 | Lemma P113 (a) allows |
  |---|---|---|---|
  | 50 | 14 | 13 | s ≤ 16 |
  | 100 | 19 | 18 | s ≤ 22 |
  | 200 | 28 | 27 | s ≤ 30 |

  - The smallest orders are exactly s²/4 for ℓ = 1, 2, 3 (0, 4, 16, 36, … at s = 0, 4, 8, …), and s²/4 + s/2 for ℓ = 4. The bound s²/4 − s − 5 is safe, with a margin of s + 5.
  - The cruder bound of Theorem 136 (a) itself, E ≥ 0 and growing, is what the proof uses for summability. It is weaker but sufficient.
- **The collapse (Theorem 136 (c)) holds coefficient by coefficient in the formal u_{−κ}.** For ℓ = 1 … 4 and every κ < 60 (54 series per ℓ), Σ_s T_ℓ[s, κ] from the rule equals h_κ(ℓ) from the sixteen Λ_{ℓ,j} to Q²⁰⁰. The other κ contribute nothing below Q²⁰⁰ (Lemma P113 (b)).
- **Observation M28 holds well beyond its stated ranges.**
  - (a): all sixteen identities (Q)∞Λ_{ℓ,j} = ±Q^c·N(ρ_j, 2ℓ) of the table hold to Q¹⁰⁰⁰ (v141: below Q²⁸⁸).
  - (b): det(Λ_{ℓ,j}) = Q⁻¹ holds to Q⁶⁰⁰ (v141: below Q²¹⁶).
  - Control: Λ_{1,1} against N(1, 4) in place of N(1, 2) fails.
  - Theorem 136 (d): the two minors are 1 + 2Q + 3Q² + … and −1 − 2Q − 4Q² + …, as claimed (±1 + O(Q)).

## Table

| Item | Test | Label |
|---|---|---|
| Theorem 136 (a) | actual orders vs. bounds, N = 50, 100, 200 | **holds** (margin s + 5) |
| Theorem 136 (c) | 4 × 54 coefficient series, exact to Q²⁰⁰ | **holds** |
| Theorem 136 (d) | minors mod Q³ | **holds** |
| Observation M28 (a) | 16 identities to Q¹⁰⁰⁰ | **holds** |
| Observation M28 (b) | det to Q⁶⁰⁰ | **holds** |
| Theorems 125, 129, 130, 126 Step 2 | — | **could not test** (not reached) |
| Priority 2 (Theorem 110, Kronecker, Theorem 113, M15) | — | **could not test** (not reached) |

## Readings

**Theorem 136 and Lemma P113 (v141). Read line by line. Holds.**
- (a): the identity m² − m + j(j−1)/2 + (1 − m)j = m²/2 − m + (j − m)²/2 + j/2 checks by expansion. The expression for e₀ is the one I verified in round 13d.
  - E is an integer and at least −½, hence at least 0, and E → ∞ with the largest index. The other factors (binomials, 1/(Q)_c, u_{j−c}) lie in ℚ[[Q]].
  - So the family is summable in ℚ[[Q]], and regrouping it is legitimate.
  - **No convergence for |Q| < 1 is used anywhere.** The u_j enter as formal series, which answers the pitfall in §3.
- (b): it combines Theorems 131–135, all tested in round 13d. The table of g agrees with my exact check of the collapse.
- (c): two sums are needed:
  - over i: summable by the degree bound of Lemma P113 (b). Its proof (a² − ad ≥ −d²/4 and the reflection) is correct;
  - over s: summable by Lemma P113 (a), whose memberships, such as G_n ∈ Q^{−2n−7}ℤ[Q], follow from the definitions.

  Then the product of two summable families is summable, with sum equal to the product of the sums. Correct.
- (d): a finite computation mod Q, which counts as a certificate. I reproduced it.
- M28 is labelled verified, not proved. The text claims nothing more.

## Not tested

- Priority 1: Theorem 125 (the collapse for k = 3), Theorems 129, 130 (q-Gauss and Lemma P82), Step 2 of Theorem 126.
- Priority 2: Theorem 110 and Kronecker's identity, Theorem 113 and Lemma P104, Observation M15 at higher order.
- Priority 3.
