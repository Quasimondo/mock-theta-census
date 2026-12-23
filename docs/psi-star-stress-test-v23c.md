# Stress test, round 23c: the odd–even partitions after v213 — the cut series against exact coefficients (v214–v230, v232)

24 Dec 2026. **Tester: Claude Opus 5.5.** Brief: `docs/psi-star-stress-test-brief-v23c.md`. Scripts: `psi_star/stress23c/` (README there), output `psi_star/stress23c/run_log.txt`, branch `stress-test-v23c`.

**Own code.** Nothing from `psi_star/v189` … `v232` was imported or copied. I reused my own earlier code and data, as the brief allows:
- the exact integer series of round 4b;
- β_j, fitted in round 4b at 820 digits (120 values);
- α_j, fitted in round 5 at 300 digits (80 values).

Their accuracy is measured here, not assumed:
- β_j is real for even j and imaginary for odd j. The wrong component of the fit is its error: 10⁻⁴⁵ relative at j = 60, 10⁻¹² at j = 90, 10⁻⁴ at j = 100, useless beyond 105.
- α₀ … α₄ agree with the exact values of the note to 10⁻¹²⁰.

So the tests use J = ⌊√n/2⌋ ≤ 90, that is n ≤ 32 999, for c(n), p(n) and V₁(n), and J ≤ 80, that is n ≤ 26 199, for OE(n). This falls short of the brief's 10⁵. Every test is against exact integers, and the series are evaluated at 170 to 200 digits.

**Scope.** **Priority 1 was done completely, within these n.** From Priority 3 I did Theorem 235 (a) and Corollary 95. Priority 2, the rest of Priority 3, and Priority 4 (rebuilding certificates) were not done: this is the third brief of the round in one session, and the brief's rule for a short time applies. See **Not tested**.

## Summary

- **Nothing is violated.** Every Priority 1 statement holds against the exact coefficients, and every limsup constant is reproduced along the right subsequence.
- **Theorem 231 (v218):** (c − C_J − F₄)·n·e^{−x} lies in [−0.21, 0.21] for 23 values of n from 400 to 32 999 (x = √(Vn)/2).
- **Corollary 82 (a):**
  - At even n where cos(x + π/4) = ±1: |c − C_J|·√n·e^{−x} = 1.1357, 1.1355, 1.1353, … (40 values from n = 3696 to 32 152), falling towards **1.1333 = (a₊ + a₋)/√2**.
  - At odd n with sin(x + π/4) = ±1 it is 0.3600, against (a₊ − a₋)/√2 = 0.3602.
- **Theorem 233 (v220):** (−2p − C_J)·e^{−0.4999√n} falls from 6·10⁻⁴ (n = 400) to 2·10⁻¹⁶ (n = 32 999).
  - The true size is that of **Corollary 91 (c) (v225):** (−2p − C_J)·√n·e^{−√(Vn)/3} stays within ±0.526, against the limsup 3^{−7/12} = 0.5268.
- **Corollary 83 (a) (v219):** ((−1)ⁿV₁ − F₄)·n·e^{−x} lies within ±0.21, the same numbers as Theorem 231, by Ramanujan's identity.
  - That identity, θ₄𝒪 = v₁(−q) − 2P, holds for all 33 000 exact coefficients (control).
- **Theorem 243 (v232):** R₄ = OE − M_J − (−1)ⁿW_J − F₄ satisfies |R₄|·n^{5/4}·e^{−x} ≤ 3.47 at every n tested (n = 400 … 26 199, including 60 consecutive values in five windows). The ratio falls at large n: max 3.47 at n ≈ 1000, 2.30 at 4000, 0.81 at 12 000, 0.39 at 20 000, 0.25 at 26 000.
  - F₄ is the next term: without it, (OE − M_J − (−1)ⁿW_J)·n^{3/4}·e^{−x} has maximum **0.40084** over n = 20 000 … 26 199, against the limsup 0.40042 of **Corollary 97**. Subtracting F₄ lowers the error by the stated power n^{−1/2}, and more.
- **One numerical remark disagrees with the text.** v232 §0 item 6 says the remainder of Theorem 243 has "a pattern of period 4 in n". In my data the pattern at n ≈ 1000 and 4000 has **period 3**: −0.5, −2.9, +3.4, repeating.
  - That is the contribution of the third roots of unity, of the size n^{−3/4}e^{2√(A₀n)/3}, with rate 0.468√n against 0.5037√n.
  - Relative to the bound it is n^{1/2}e^{−0.0357√n}. That factor peaks near n = 800 and decays only slowly, which is why the ratio is still 0.25 at n = 26 000.
  - This does not touch the theorem. It does mean the O(·) constant at moderate n is set by the third roots, not by q = ±i.
- **Theorem 235 (a) (v222):** |β_j|·0.48^j/j! is at most 1 (at j = 0) and decreases to 2·10⁻³⁴ at j = 95. The rate |β_j/β_{j−1}|/j rises to 0.9749 at j = 95: the text has 0.969 at j = 60, and the limit is 1/V = 0.985.
- **Corollary 95 (v230) / 97 (c):** the series M converges, the tail terms falling to 10⁻⁷⁸·e^{0.3√n} at j = 79. |M − M_J|·e^{−0.3√n} ≤ 4·10⁻¹⁰ (n = 400), falling to 10⁻³⁵ (n = 10⁴): far below the stated O(e^{0.3√n}).
- **Readings:** v232 Lemma P303, read line by line, **holds**.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | Thm 231 (v218) | (c − C_J − F₄)·n·e^{−x}, 23 values n = 400 … 32 999 | **holds**, \|·\| ≤ 0.21 |
| 2 | Cor 82 (a) | \|c − C_J\|·√n·e^{−x} along even n with cos(x + π/4) = ±1 (40 values) and odd n with sin = ±1 (38 values) | **holds**: 1.1357 → 1.1333; 0.3600 vs 0.3602 |
| 3 | Thm 233 (v220) | (−2p − C_J)·e^{−0.4999√n} | **holds** (2·10⁻¹⁶ at n = 32 999) |
| 4 | Cor 91 (c) (v225) | (−2p − C_J)·√n·e^{−√(Vn)/3} | **holds**, max 0.526 against 0.5268 |
| 5 | Cor 83 (a), Cor 85 (b) leading term | ((−1)ⁿV₁ − F₄)·n·e^{−x} | **holds**, \|·\| ≤ 0.21 |
| 6 | Thm 243 (v232) | R₄·n^{5/4}e^{−x}, n = 400 … 26 199 (log grid and 60 consecutive n) | **holds**, ≤ 3.47, decreasing at large n |
| 7 | Cor 97 (v232) | max of \|OE − M_J − (−1)ⁿW_J\|·n^{3/4}e^{−x} on n ∈ [20 000, 26 199] (step 31) | **holds**: 0.40084 against 0.40042 |
| 8 | v232 §6 (numerics) | the pattern of the remainder | **gap** (description only): period 3, not 4, at n ≈ 1000 … 4000 |
| 9 | J-dependence | C_J − C_{J−5}, M_J − M_{J−5} (relative to e^{x}) | negligible: 10⁻⁴⁷ and 10⁻⁶¹ at the largest n |
| 10 | Thm 235 (a) (v222) | \|β_j\|·0.48^j/j!, j ≤ 95 | **holds** (max 1 at j = 0) |
| 11 | Cor 95 (v230), Cor 97 (c) | \|M_80 − M_J\|·e^{−0.3√n}, n = 400 … 10⁴ | **holds** (≤ 4·10⁻¹⁰) |
| R1 | v232 Lemma P303 | reading | **holds** |

## Details

**The exact coefficients.** 𝒪, v₁ and P are built as exact integer series to q³²⁹⁹⁹ by repeated division by (1 ± q^e) (3 seconds), with c = θ₄·𝒪 multiplied sparsely. Control: θ₄𝒪 = v₁(−q) − 2P holds coefficient by coefficient.

**The cut series.** C_J(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_j(A₁/n)^{(2j+1)/4}I_{j+1/2}(2√(A₁n))]. M_J and W_J are as in v232 §2, with B_j(A, n) = (A/n)^{(j+1)/2}I_{j+1}(2√(An)), principal powers and A₁ = iV/2.
- F₄ for c(n) is the closed form of v218 Theorem 231.
- F₄ for OE(n) is 2Re{i^{−n}[i·a₊·B₀(iV/8, n) + a₋·B₀(−iV/8, n)]} of v232, evaluated with the Bessel function, not its leading term.
- The cut at J = ⌊√n/2⌋ follows the statements. The difference to J − 5 is printed to show that the cut does not matter at these n.

**Theorem 231 and the related quantities**, at selected n (columns: (c − C_J)√n e^{−x}; (c − C_J − F₄)·n·e^{−x}; (−2p − C_J)√n e^{−√(Vn)/3}):

| n | J | Cor 82 | Thm 231 | Cor 91 (c) |
|---|---|---|---|---|
| 400 | 10 | −0.144 | 0.183 | 0.336 |
| 1411 | 18 | 0.272 | −0.015 | −0.156 |
| 4036 | 31 | 0.228 | 0.173 | 0.202 |
| 9353 | 48 | 0.249 | −0.056 | 0.366 |
| 21 676 | 73 | 1.020 | 0.068 | −0.281 |
| 32 998 | 90 | 0.431 | 0.191 | −0.526 |
| 32 999 | 90 | −0.333 | 0.021 | −0.261 |

**Theorem 243**, R₄·n^{5/4}·e^{−x} at 12 consecutive n:

| n | values |
|---|---|
| 1000 … 1011 | −0.54 −2.99 3.40 −0.42 −2.90 3.36 −0.47 −2.86 3.32 −0.56 −2.80 3.47 |
| 4000 … 4011 | −0.30 −1.86 2.21 −0.39 −1.88 2.30 −0.36 −1.97 2.27 −0.27 −1.94 2.18 |
| 12 000 … 12 011 | 0.81 −0.09 −0.70 0.74 −0.06 −0.62 0.70 −0.14 −0.59 0.78 −0.17 −0.67 |
| 20 000 … 20 011 | −0.34 0.27 0.02 −0.23 0.25 −0.09 −0.20 0.36 −0.11 −0.32 0.39 0.00 |
| 26 000 … 26 011 | −0.08 0.25 −0.10 −0.22 0.25 0.04 −0.22 0.11 0.04 −0.09 0.11 −0.09 |

The period 3 is clear in the first three rows. The third roots of unity carry e^{2√(A₀n)/3}, the term M at q = e^{±2πi/3} (Theorem 228, v216). The remainder does not depend on the cut: M_J − M_{J−5} is 10⁻⁶¹·e^{x} at n = 26 199.

## Readings

- **v232 Lemma P303: read line by line. Holds.**
  - (a): Φ′ = −u − (i/2)log(1 − e^{iu}); ∂ Im Φ/∂y = Re Φ′ = −x + ½ arg(1 − z), with arg(1 − z) ∈ (−π/2, 0] for 0 < x < π, y ≥ 0; Im Φ(x) = ½Cl₂(x) and Cl₂(x) = ∫_x^π log(2 sin(θ/2))dθ ≤ (π − x)log 2.
  - (b): k(y) = −y − ½log(1 − e^{−y}), whose zero is e^{−y} = 1/φ.
  - (c): Φ(π) = −π²/2 + Li₂(−1)/2 = −13π²/24, and A₀ + 13π²/24 = 71π²/120.
  - (e): y₃ ≤ 0.3416·0.6931/5.6 = 0.04228; h(2.8) = 0.39211/12.387 = 0.0317; the monotonicity of h (−2ac < 4bx); H ≤ (Im Φ)²/(4|Re Φ|) for Re Φ < 0; the final bound with X_Λ = 4Λ + 4.
  - Leaned on: Lemma P240 of v210 (for (d)).

## Not tested

- **The range n up to 10⁵.** My coefficients reach J = 90 for β and J = 80 for α, so n ≤ 33 000 and n ≤ 26 200. Going further needs β_j and α_j to j ≈ 160, either exactly (recipe (S) of v213) or by a new fit at about 2000 digits.
- **Corollary 85 (b) with the series C⁽⁴⁾_{J₄} and Theorem 232 (v219).** Both need the coefficients d^±_j at q = ±i, which I do not have. Only the leading term, Corollary 83 (a), was tested.
- **Theorems 234, 236 at the sixth roots with S₆, C⁽⁶⁾.** Tested only through Corollary 91 (c), the limsup of the remainder of Theorem 233.
- **Priority 2:** Theorems 227–230, Corollaries 77–81 (q = i, the orders 3 and 6, the circle).
- **Priority 3, apart from Theorem 235 (a) and Corollary 95:** Theorems 237–240 at q = −1, with Padé–Borel sums; Observations M86–M95.
- **Priority 4:** none of the computer-assisted lemmas (P269, P275, P278, P281, P283, P285, P290, P293, P296, P299) was rebuilt.
- **Readings** other than Lemma P303.
