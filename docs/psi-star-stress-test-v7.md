# Stress test, round 7: the freedom in the laws and its thresholds (v67–v69)

30 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v7.md`. Subjects: `docs/addendum-v67.md`–`v69.md`. Scripts: `psi_star/stress7/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v49`–`v69`. The inhomogeneous terms come from my own quadratures:
- N, M of the sign twist: round 4;
- N₂ and N₃: round 6b and round 6;
- the period integral P(τ) of Theorem 28: round 6.

Done: Priority 1 in full, and one item of Priority 4 (|τ| > 10). **Not done: Priorities 2 (the complete expansion at q = 1) and 3 (the Habiro test), and the rest of Priority 4** (Theorem 40, Lemma P13, Steps A, B of Theorem 43).

## Summary

**Nothing is violated. Every member of the families of Theorems 53, 55 and 57 satisfies its law, and every known solution stays below its threshold everywhere I looked in the disc.** The thresholds are attained exactly at the cusp 1 by the first member of each family.

- **The families satisfy the laws.**
  - The homogeneous law holds for E(Z)·s^h with E = Z⁷, e^{3Z}, cos 5Z and Z¹² − 7Z³ + 1, and for y_{λ,σ} with four (λ, σ). The points have |Re u| up to 7 and Im u down to 0.03. Agreement is ≤ 2·10⁻²⁸ at 30 digits, except 6·10⁻²¹ for the transcendental E at u = 0.9 + 0.05i, where |Z| is large and e^{3Z} enormous.
  - The full sign-twist law holds for W + E(Z)s^h (E = Z⁵, e^{2Z}, 7) with my own N, M, to the 20 digits of N, M.
  - The same holds for Corollary I (Ŷ + E(Z)𝔣³θ₃χ₀ with my own N₂), Corollary J (F₃₃ + E(Z)θ₃χ₀𝔣^{−16} with my own N₃) and v69 (Φ̃ + E₁(Z)u + E₂(Z)Zũ in Theorem 28 (i) with my own period integral). Agreement is 10⁻²⁰ to 10⁻²⁶.
  - v68's branch convention for 𝔣^a is needed: taking the principal power of 𝔣²⁴ breaks the law for λ = 2/3 at u = 1 + 0.6i and 7 + 9i (error 1.7).
- **The growth of the known solutions** (ε = log 1/|R|; the rate of f is lim ε·log|f| as ε → 0):

  | solution | fastest growth seen, and where | v67–v69's own bound | uniqueness threshold |
  |---|---|---|---|
  | W (v67) | π²/6 at R → +1 | 2 | 5π²/12 = 4.11 |
  | 𝔪(−R) (Cor. I) | 1.27 at R → +1 | ½ + π²/12 = 1.32 | π²/2 = 4.93 |
  | ω(−R) (Cor. J) | 0.99 at R → −1 (ε = 0.22, falling) | 2 | 25π²/12 = 20.6 |
  | φ₀, φ₁/r (v69) | 0.13 at R → +1 | (log 2)²/4 = 0.120, plus a √(π/ε) factor | π²/30 = 0.329 |

  - **W at R → +1:** |W(e^{−ε})| = ¼|ρ₊| to 12 digits and more for ε = 0.1 … 0.0125. This confirms v67's unproved remark: W grows there like e^{(π²/6)/ε}.
  - **W at R → −1** (v67 open item 2): on the radius, y·log|W| (R = −e^{−πy}) = 0.1430, 0.1502, 0.1537, 0.1554 at y = 0.025, 0.0125, 0.0063, 0.0031. That fits π/20 − 0.54y. So **W ≈ 0.58·e^{π/(20y)}, i.e. the rate there is π²/20.** This is a numerical observation, not a proof.
  - The bounds of Lemma P27, Corollaries I, J and Theorem 58 (a) hold on full circles |R| = 0.8 … 0.98 (120 angles each). The largest ratio |f|/bound is 0.51 (φ₀ at ϱ = 0.8), and every maximum is at R → +1, except for ω, whose maximum is at −1.
  - Sampled toward eight boundary points (±1, ±i, e^{±πi/3}, e^{πi/4}, e^{3πi/4}, e^{4πi/5}), no known solution grows faster at any other root of unity than at ±1.
- **The thresholds are sharp, and the cusp estimates hold.**
  - Z^d·s^h on the radius to −1 equals 2^{−12d}|w|^{1/2}e^{π(5/12+2d)Y} up to e^{−π/(6Y)}, for d = 0, 1, 3 and Y up to 63. It does the same off the radius (Re w = 0.5, 3). So E = 1 attains the threshold 5π²/12 exactly, and each power of Z adds 2π².
  - Lemma P28's inequality holds at Im w = 1 for Re w from −7 to 3, with a factor of at least 2.09 to spare.
  - Theorem 55 (c)'s constant is within 5 % of 1 at Im w = 1 and within 10⁻⁴ at Im w = 2. Lemma P30's constants (−18, −6; −24) agree to 0.2 % at Y = 1 and to 10⁻⁷ at Y = 3. ũ's second coordinate is O(q_w^{59/60}) with coefficient 168.
- **Theorem 56 (read):**
  - (i) The valence equation n + ½a + ⅓b + c = 1/6 has no solution.
  - (ii) On Γ₀(2) the orders are at least −1/24 at ∞ and 2/3 at 0 (width 2), against a total of 1/8.
  - (iii) The Wronskian bound gives 7/12 ≤ ¼, false. The multiplier factor (i/τ)^k(−iτ)^k = 1 holds for principal powers, as needed for ρ² = 1.
  - The weight-½ valence formula with a unitary multiplier is applied in the right direction (the order at ∞ is at least the leading exponent). No gap found.
- **Priority 4:** the sign-twist law at τ = 12 − 0.5i and −15 − 0.8i (|P| = 0.989), with N, M from my Theorems 37, 38, holds to 10⁻¹⁹ … 10⁻²³ at 24 digits, and at 11 − 0.15i (|P| = 0.996) to 2.6·10⁻¹⁹.

---

## Table

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v67 Lemma P25] Z(R) = Z(P) | 9 u: 0.3 + 0.8i, −1.4 + 0.6i, −3.3 + 0.7i, 5.2 + 0.4i, 0.9 + 0.05i, −0.5 + 0.04i, 0.02 + 0.03i, 7 + 9i, 1 + 0.6i | 9 | 9·10⁻²⁹ | holds |
| 1.2 | [v67 Thm 53, Lemma P26] E(Z)s^h(R) = ρ₊E(Z)s^h(P) | the 9 u; E = Z⁷, e^{3Z}, cos 5Z, Z¹² − 7Z³ + 1 | 36 | 2·10⁻²⁸ (polynomials); 6·10⁻²¹ (e^{3Z}, cos 5Z at 0.9 + 0.05i, \|Z\| large) | holds |
| 1.3 | [v68 Thm 55 (a)] y_{λ,σ} law, (λ, σ) = (−1/6, −), (−1/8, −), (2/3, −), (3/10, +) | the 9 u | 36 | 1.1·10⁻²⁸ | holds |
| 1.4 | [v68 notation] branch of 𝔣^a | principal power of 𝔣²⁴ instead | 9 | fails (1.7) at 1 + 0.6i and 7 + 9i | as claimed |
| 1.5 | [v67 Thm 53] the full sign-twist law for W + E(Z)s^h, own N, M | τ = 0.3 − 0.6i, −1.6 − 0.5i, 1.7 − 0.4i, 3 − 4i, −0.5 − 0.1i, −0.9 − 1.4i; E = 0, Z⁵, e^{2Z}, 7 | 24 | 1.3·10⁻¹⁷ (E = 7 at 3 − 4i; 2·10⁻¹⁹ for E = 0 there) | holds |
| 1.6 | [v68 Cor. I] Ŷ + E(Z)𝔣³θ₃χ₀ in Theorem 51's law, own N₂ | u = 0.3 + 0.8i, −1.4 + 0.6i, 2.6 + 0.5i, 0.5 + 0.07i, −6 + 2i; E = 0, Z³, e^Z, Z⁹ | 20 | 7.4·10⁻²⁴ | holds |
| 1.7 | [v68 Cor. J] F₃₃ + E(Z)θ₃χ₀𝔣^{−16} in (W3), own N₃ | u = 0.3 + 0.9i, −0.4 + 0.6i, 1.7 + 0.5i, −2.5 + 0.8i; E = 0, Z², e^{−Z} | 12 | 8.4·10⁻²⁰ | holds |
| 1.8 | [v69 Thm 57] (H) for E₁(Z)u + E₂(Z)Zũ; Thm 28 (i) for Φ̃ + it with own P(τ) | u = 0.3 + 0.8i, −1.4 + 0.6i, 2.2 + 0.5i, 0.6 + 0.15i; (E₁, E₂) = (1, 0), (0, 1), (Z³, e^Z) | 24 | (H) 9·10⁻²⁵; law 5·10⁻²³ | holds |
| 1.9 | [v67 §3 remark] \|W(R)\| = ¼\|ρ₊\| as R → +1 | R = e^{−ε}, ε = 0.2 … 0.0125 | 5 | 1.0002 (ε = 0.2), 1 − 2.5·10⁻⁸ (0.1), 1 to 12 digits (≤ 0.05) | holds (numerically; unproved in v67) |
| 1.10 | [v67 Lemma P27, Thm 54 (a)] \|W\| ≤ e^{2/ε} + (5/4)(1 − ϱ)^{−2}e^{(1+π²/12)/ε} | full circles ϱ = 0.8, 0.9, 0.95, 0.97, 0.98, 120 angles | 600 | max ratio 0.012 (at R → +1) | holds |
| 1.11 | [v68 Cor. I] \|𝔪(−R)\| ≤ (5/4)(1 − ϱ)^{−2}e^{(½+π²/12)/ε} | the same | 600 | 0.0195 | holds |
| 1.12 | [v68 Cor. J] \|ω(−R)\| ≤ (1 − ϱ)^{−1}e^{2/ε} | the same | 600 | 0.0022 (at R → −1) | holds |
| 1.13 | [v69 Thm 58 (a)] \|φ₀\|, \|φ₁/r\| ≤ (1 + √(π/ε))e^{(log 2)²/(4ε)} | the same | 1200 | 0.514 (φ₀, ϱ = 0.8) | holds |
| 1.14 | growth rates toward 8 boundary points | ε = 0.2 … 0.0125, θ = 0, π, π/2, π/3, 2π/3, π/4, 3π/4, 4π/5 | 160 | the largest rates are at θ = 0 (W, 𝔪, φ₀) and θ = π (ω); all below their thresholds by a factor ≥ 2.4 | holds |
| 1.15 | [v67 §5 item 2] the rate of W on the radius to −1 | y = 0.05 … 0.003125 | 5 | y·log\|W\| → π/20 (fit π/20 − 0.54y to 4·10⁻⁵) | new observation |
| 1.16 | [v67 Lemma P28] \|s^h\| ≥ ½e^{−π/6}\|w\|^{1/2}e^{5πY/12} for Im w ≥ 1 | w = i, ±0.5 + i, 3 + i, −7 + i, 0.2 + 1.5i, 2i, 0.3 + 4i, 6i | 9 | smallest ratio 2.09 (w = i) | holds |
| 1.17 | [v68 Thm 55 (c)] the constant 2·8^{−δ}2^{−12λ} | the same w, 5 (λ, σ) | 45 | within 4.7 % at Y = 1, 10⁻⁴ at Y = 2, 10⁻¹⁰ at Y ≥ 4 | holds |
| 1.18 | [v68 Thm 55 (d), v67 Thm 54 (b)] Z^d s^h at the rate π²(5/12 + 2d) | on the radius (Y = 7.9 … 63) and off it (Re w = 0.5, 3); d = 0, 1, 3 | 36 | ratio to the prediction 0.9355 … 0.9917, = e^{−π/(6Y)}·(1 + O(e^{−2πY})) | holds; the thresholds are attained |
| 1.19 | [v69 Lemma P30] the constants −18, −6, −24 and O(q_w^{59/60}) | w = i, 0.4 + i, 2i, 0.3 + 3i, −0.5 + 5i | 5 | 0.2 % at Y = 1; 10⁻⁷ at Y = 3 | holds |
| 1.20 | [v68 Thm 56] proof | read: the valence counts in (i), (ii); Proposition W and (iii); multiplier and branch consistency | – | no gap found | correct |
| 4.1 | [v57–v66] the sign-twist law at \|τ\| > 10 near the axis, N, M from my Theorems 37, 38 | τ = 12 − 0.5i, −15 − 0.8i, 11 − 0.15i (\|P\| up to 0.996) | 3 | ≤ 2.6·10⁻¹⁹ at 24 digits | holds |

---

## Findings, by how much depends on them

1. **The uniqueness statements of v67–v69 survive every probe (1.9–1.18).** Each known solution's largest growth is well below its threshold:
   - W: π²/6 at +1 against 5π²/12;
   - 𝔪(−R): 1.27 against π²/2;
   - ω: about 0.9 against 25π²/12;
   - φ₀: (log 2)²/4 against π²/30, the closest pair at a factor of 2.7.

   Each threshold is attained exactly by the first member of its family at the cusp 1. Every proved bound holds on full circles, and the maxima sit at R → +1 (or −1 for ω), where the proofs of the bounds put them.
2. **v67's numerical remark is confirmed (1.9).** |W(e^{−ε})| equals ¼|ρ₊| to 12 digits for ε ≤ 0.05, so the exponent 2 in Lemma P27 cannot go below π²/6. The bound is loose by a factor of about 10⁸ at ϱ = 0.98.
3. **A new observation for v67 §5 item 2 (1.15).** On the radius to R = −1, W ≈ 0.58·e^{π/(20y)} (R = −e^{−πy}), i.e. the rate there is π²/20 = 0.49 in terms of ε. This is measured, not proved. For comparison, ω(−R) on the same radius seems to tend to π/12 in y (π²/12 in ε); that is less certain.
4. **The branch convention of v68 is necessary (1.4)**, as the brief warned. Taking principal powers of 𝔣²⁴ fails at |Re u| ≥ 1.

## Not tested

- **Priority 2** (the complete expansion at q = 1) and **Priority 3** (the Habiro test): not done, for the third round running; time.
- **Priority 4:** Theorem 40's closed form; Lemma P13; Steps A, B of Theorem 43. Only |τ| > 10 was done.
- The growth of the generators u, ũ away from the cusps (only their cusp constants were tested), and the laws of Theorem 16 of v24 (not treated in v69 either).
