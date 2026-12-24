# Stress test, round 23e: the congruences mod 4 and mod 8 for the fifth- and tenth-order functions (v235, v244, v245, v247)

24 Dec 2026. **Tester: Claude Opus 5.5**, a session that had not seen the addenda's scripts (the addenda were written by Gemini Neon). Brief: `docs/psi-star-stress-test-brief-v23e.md`. Scripts: `psi_star/stress23e/` (README there), output `psi_star/stress23e/run_log.txt`, branch `stress-test-v23e`.

**Own code.** Nothing from `psi_star/v30`, `v235`, `v244`, `v245`, `v247` was imported, copied or opened, including the check scripts.

**Independent tool:** PARI/GP 2.19 through cypari2, for `qfbhclassno` and `mfsturm`.

**Class numbers.** Hurwitz class numbers are in Zagier's normalisation: H(3) = 1/3, H(4) = 1/2, H(11) = 1, H(59) = 3, all checked. PARI's values agree with my own count of reduced forms for all n ≤ 3000.

## Summary

- **Nothing is violated.** Every bound in the five finite verifications was recomputed, and agrees with the text. Every identity and congruence holds against exact coefficients, far beyond its bound.
- **Priority 1, the bounds.** Index of the group, the weight, and the order to which the identity must be checked:

  | result | group, weight | index | bound (mine) | text |
  |---|---|---|---|---|
  | v244 Lemma P330 | h ∈ M₂(Γ₀(1200), χ₆₀), h² ∈ M₄(Γ₀(1200)) | 2880 | Sturm(M₄) = 960 (PARI: 960), so D ≤ 480 | D ≤ 480 |
  | v245 Lemma P333 | h ∈ M₂(Γ₀(400), χ₂₀), h² ∈ M₄ | 720 | 240 (PARI: 240), so D ≤ 120 | D ≤ 120 |
  | v247 Theorem 270 | h ∈ M₂(Γ₀(160), χ₄₀), h² ∈ M₄, mod 2 | 288 | 96 (PARI: 96), so D ≤ 48 | D ≤ 48 |
  | v245 Theorem 265 | weight 9/2 on Γ₀(40) ∩ {d ≡ ±1 mod 5} | 144 = 72·2 | 54 | 54 |
  | v247 Theorem 269 | weight 3/2 on Γ₀(80) ∩ {d ≡ ±1 mod 5} | 288 = 144·2 | 36 | 36 |

  The levels after the twists also agree with Shimura's rule, level lcm(N, f², f·f(χ)):
  - 240 → 1200 under the χ₅ twist (P330);
  - 80 → 400 (P333);
  - 80 → 160 under the χ₋₄ twist (Theorem 270).
- **Priority 1, the verifications, all exact, with 0 mismatches:**
  - **Lemma P330** (the Hurwitz–Hecke–Rogers class number relation): for all 10 000 values D ≡ 3 (mod 4), (D/5) = 1, D ≤ 10⁵. That is 208 times the bound.
  - **Lemma P333**: for the same 10 000 values of D.
  - **Theorem 270 (1)**: 3c_D(F₁₀) ≡ 3H(D) (mod 2) for all 125 000 values D ≡ 3 (mod 8), D ≤ 10⁶.
  - **Theorem 270 (2)**: on the 50 000 values with (D/5) = 1, the Pell sum vanishes, nh₅(D) is even, and the parity relation holds.
  - **Theorem 265**: all ten 8-dissection product identities, each component to q¹⁹⁹⁹ (37 times the bound). The genuine mock component Φ₃ is not such a product: it differs already at q⁰ (control).
  - **Theorem 269**: both ℚ(√10) identities to q¹⁹⁹⁹ (55 times the bound).
- **Priority 2, the congruences, all exact, with 0 mismatches:**
  - **v235 Theorem 246 / Corollary 100** (which rest on v244 Theorem 263): the mod-4 classification of ψ₀, ψ₁, f₀ (odd n) and f₁ (even n) for n ≤ 10⁵ (300 002 coefficients). All three classes occur in quantity: odd 28%, ≡ 2 23%, ≡ 0 49%.
  - **v245 Theorem 264**: φ₁₀, ψ₁₀ mod 4 for n ≤ 2·10⁵ (400 001 coefficients).
  - **Corollary 108 (1)**: 49 601 cases mod 8.
  - **Theorem 266** and **v247 Corollary 111**: the mod-8 Hurwitz congruences on n ≡ 6, 0, 2, 4 (mod 8), for D ≤ 10⁶ (100 000 coefficients).
- **Priority 3 (part):**
  - **Lemma P332** (Choi's double sums) holds in both of its forms to q⁵⁰⁰⁰ against the definitions of φ₁₀ and ψ₁₀. The citation (Choi 1999) itself was **not checked**.
  - **Lemma P331** holds for all 2 868 788 pairs (D ≡ 11, 59 mod 60, y odd, D ≤ 10⁶).
- **Readings:**
  - v245 Theorem 264, the ideal-factorisation argument in ℚ(i, √5): read line by line, **holds**.
  - The index computations of Theorems 265 and 269: **gap (wording only).** The text says "[PSL₂(ℤ) : Γ̄] = 2·[SL₂(ℤ) : Γ₀(N)] because −I ∈ Γ". The factor 2 is the index [Γ₀(N) : Γ] of the condition d ≡ ±1 (mod 5) in Γ₀(N), not a consequence of −I ∈ Γ. −I ∈ Γ only makes the indices in PSL₂ and SL₂ equal. The number, and with it the bound, is right.
- **One own slip, caught by a mismatch and corrected.** My first test of Theorem 270 (1) summed the Pell solutions only for j ≤ √D. The condition 0 < 2m < 3j allows j up to √(2D), and the truncated sum gave 719 apparent mismatches out of 12 500. With the right range there are none. The slip is in my code, not in the text.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | bounds of P330, P333, T265, T269, T270 | index, weight, Sturm/valence, levels after twists | **holds**: all five as in the text |
| 2 | v244 Lemma P330 | identity, D ≤ 10⁵ (10 000 values) | **holds** |
| 3 | v245 Lemma P333 | identity, D ≤ 10⁵ | **holds** |
| 4 | v247 Theorem 270 (1), (2) | D ≤ 10⁶ | **holds** |
| 5 | v245 Theorem 265 | ten identities to q¹⁹⁹⁹ per component | **holds** |
| 6 | v247 Theorem 269 | two identities to q¹⁹⁹⁹ | **holds** |
| 7 | v235 Thm 246 / Cor 100 (v244 Thm 263) | ψ₀, ψ₁, f₀, f₁ mod 4, n ≤ 10⁵ | **holds** |
| 8 | v245 Theorem 264, Cor 107 | φ₁₀, ψ₁₀ mod 4, n ≤ 2·10⁵ | **holds** (Corollary 107 follows from 264, not tested separately) |
| 9 | v245 Corollary 108 (1) | mod 8 on 49 601 cases | **holds** |
| 10 | v245 Thm 266, v247 Cor 111 | mod-8 Hurwitz congruences, D ≤ 10⁶ | **holds** |
| 11 | v245 Lemma P332 | both forms to q⁵⁰⁰⁰ | **holds** (citation not checked) |
| 12 | v244 Lemma P331 | D ≤ 10⁶ | **holds** |
| R1 | v245 Theorem 264 (proof) | reading | **holds** |
| R2 | index wording in T265, T269 | reading | **gap** (wording; numbers right) |

## Readings

- **v245 Theorem 264: read line by line. Holds.**
  - *The reduction mod 4:* θ₄² ≡ 1, and the pairing (x, y) ↔ (x, −y) in the norm cone of Lemma P332 leaves only y = 0.
  - *r₊(M) in ℤ[(1 + √5)/2] (class number 1):* 2 is inert, p ≡ ±1 (mod 5) splits, 5 ∤ M. The totally positive units are ⟨ε²⟩, so each ideal has a unique generator in the cone |5y| < x.
  - *r₋(M) in ℤ[√−5] (class number 2):* p splits exactly for p ≡ 1, 3, 7, 9 (mod 20). The non-principal primes are 𝔭₂ and those above p ≡ 3, 7. The class of an ideal of norm M is g^{a + Σ_{3,7} e_p}, independent of the choice of primes. With (5/M) = 1 and even exponents at the inert primes, all ideals of norm M are principal.
  - *Representations:* 2N₋ + 1_{M=□} principal ideals.
  - *The parity case analysis:* checked, and confirmed numerically by item 8 on 400 001 coefficients.
- **Theorems 265, 269, Step 3 (the index): gap, wording only.** See the Summary. The rest of Steps 2–3 (the conjugation γ_j, the cancellation of the m_j/5 phases, the matching of multipliers) was read but not redone symbol by symbol. The ten identities hold to 37 times the bound, so a wrong multiplier would have to be one that the identities do not see.

## Not tested

- **Lemma P329** (the two Bailey pairs as exact polynomials), **Lemma P312**, **Lemma P313** (the quartic character) and **(M0), (M1) of Theorem 263** themselves. Item 7 tests their consequence, the classification of Theorem 246, on 300 002 coefficients.
- **Lemma P336** (E_B and the 2-adic argument): only through its consequence in Theorem 270 (1).
- Holomorphic projection constants against the first 50 coefficients: not done separately. The identities they produce (P330, P333) hold to D ≤ 10⁵.
- Readings of Lemma P313 and of the multiplier computations, symbol by symbol.
- Choi 1999 itself.
