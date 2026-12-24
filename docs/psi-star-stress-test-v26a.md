# Stress test, round 26a: the circle method for the odd–even partitions (v210–v213) and its constants

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–25d. Brief: `docs/psi-star-stress-test-brief-v26a.md`. Scripts: `psi_star/stress26a/` (README there). Output: `psi_star/stress26a/run_log.txt`. Branch: `stress-test-v26a`.

**Own code.** Nothing from `psi_star/v210` … `v232` (including their check scripts), `stress23c`, `stress24a`, `stress24b` or `stress25a` was imported, copied or opened. No earlier stress code was reused. The only file outside the brief's context that I opened is `psi_star/v45/run_log.txt`, for its printed numbers α_j, β_j (data).

**Tools.** python-flint (nmod_poly, fmpq, fmpz_poly), numpy, mpmath.

## Summary

- **Nothing is violated.** All of Priority 1 was done. Of Priority 2, the constants and remainders of Lemmas P243, P250 and P271 were done; the rest was not.
- **Theorem 226 (a_j = α_j, b_j = β_j) for j < 170, exactly.**
  - The recipe (R) of v190 and the recipe (S) of v45/v213 agree modulo 170 primes of 62 bits, in both embeddings of ℚ(√5) and of ℚ(√−3): 0 mismatches in 57 800 comparisons for each point.
  - The exact values were reconstructed (numerator plus denominator about 1270 digits for α₁₆₀, 1600 for β₁₆₀). Two reconstructions, from 150 and from 170 primes, agree for all 680 numbers.
  - They match v45's printed numbers (j ≤ 14, six digits).
  - Corollary 76 holds for every j < 170: α_j, β_j are rational for even j, and rational multiples of √5 resp. √−3 for odd j.
  - As identities of rational functions, for j < 160 at random points of 𝔽_p, three points and two primes each, no mismatch: Theorem 226 (c_j(y₀) = 2^j a_j(½, ¼; 1/y₀)), Corollary 74 (recipe (S) at A = B = 0 gives the Bernoulli series of 1/(s; Q)_∞), Lemma P254 (the duality, at random (A, B)) and the parity c_j(−y₀/(1 + y₀)) = (−1)^j c_j(y₀).
  - The large-order rates: α_{j+1}/(jα_j) → −0.253305 against −5/(2π²) = −0.253303, and β_{j+1}/(jβ_j) → −0.985283i against 1/V = 0.985278 (j = 168). These are the "true rates" 2π²/5 and V named in v210 §0 item 6 and v211 §0 item 7.
- **Theorem 225** (OE(n) = M_J(n) + (−1)ⁿW_{J′}(n) + O(e^{0.994√n}), J = ⌊0.5162√n⌋, J′ = ⌊√n/4⌋), with exact OE(n) at 23 values of n from 10³ to 10⁵:
  - The error E has log|E|/√n between 0.23 and 0.47, slowly rising: 0.288 at n = 10³, 0.420 at 10⁴, 0.473 at 10⁵.
  - So |E|/e^{0.994√n} is at most 2·10⁻¹⁰ (at n = 1000), and 3·10⁻⁷² at n = 10⁵. The bound holds with a wide margin; the true exponent seems to approach about ½.
  - J and J′ from the definitions (⌊0.26(4n/V)^{1/2}⌋, ⌊(√V/8)(4n/V)^{1/2}⌋) equal ⌊0.5162√n⌋ and ⌊√n/4⌋ at every n tested.
  - Doubling the precision changes E by less than 10⁻⁴⁶ relative.
- **Theorem 221 and Theorems 222/224, Corollary 73** at n = 400 … 15 000. The arc integrals M\*(n), W\*(n) were computed in closed form from the exact coefficients.
  - log|M\* − M_{J(n)}|/√n rises from 0.14 to 0.47 (bound 0.99355).
  - log|W\* − W_{J′}|/√n rises from 0.26 to 0.66 (bound 0.9067 for κ = √V/8). It is the same for κ = 0.05, 0.10, √V/8: the truncation is invisible, and the difference is the arc's own deviation from the series.
  - log|OE − M_J − (−1)ⁿW\*|/√n is the same as the W\* deviation, ≤ 0.66 (bound 0.994).
- **Lemmas P243 (a), P250 (c), P271 (a):** K = 1, attained at j = 0, in all three: |a_j|·0.26^j/j!, |b_j|·0.28^j/j! and |b_j|·0.385^j/j! are largest at j = 0.
- **The remainders of Lemmas P243 (b), P250 (c), P271 (b)**, divided by their bounds without C and t^{−C}, at t = 0.02, 0.013, 0.009 and σ across each lemma's range: at most 8·10⁻³, and bounded as t → 0, for J = 5, 20 and the J ≈ ρϰ (resp. R/|τ|) of the theorems.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v213 Theorem 226 at the two points | (R) against (S) modulo 170 primes, j < 170, exact values | **holds** |
| 2 | v213 Theorem 226 as rational functions; Corollary 74; Lemma P254 | random points of 𝔽_p, j < 160 | **holds** |
| 3 | v213 Corollary 76 | exact α_j, β_j, j < 170 | **holds** |
| 4 | v212 Theorem 225 | exact OE(n), 23 n in [10³, 10⁵] | **holds** (exponent ≤ 0.473 < 0.994) |
| 5 | v210 Theorem 221 | exact M\*(n), n ≤ 15 000 | **holds** (≤ 0.47 < 0.99355) |
| 6 | v211 Theorem 222, v212 Theorem 224 | exact W\*(n), three κ | **holds** (≤ 0.66 < 0.9067) |
| 7 | v210 Corollary 73 (first form) | exact | **holds** (≤ 0.66 < 0.994) |
| 8 | v212 Observation M85 (Priority 3) | = Corollary 74, j < 160 (the text: order 8) | **holds** |
| 9 | Lemmas P243, P250, P271: K | exact coefficients | **holds** (K = 1) |
| 10 | Lemmas P243 (b), P250 (c), P271 (b): remainders | exact g₁, g_i | **holds** (ratio ≤ 8·10⁻³) |
| 11 | Lemmas P238–P242, P244–P249 at new points; v218 facts (i)–(iv), Lemma P270; Corollary 87 (b); M90 (a); Corollary 85 (b) | — | **could not test** (not run) |

## Details

**The coefficients** (`coeffs26.py`, `p1_coeffs.py`).
- Both recipes are graded Gaussian averages. Put X = sY (resp. t = sY) with s² = τ (resp. h). Then S = Σ_k s^k S_k(Y), with deg S_k ≤ k + 2.
- E = e^S is computed by E_k = (1/k)Σ_i i·S_i·E_{k−i}, and c_j = Σ_m [Y^{2m}]E_{2j}·(2m − 1)!!/v^m, with v = Φ″ (R) resp. D = A + y (S).
- Modulo p this takes about 1.3 s for j < 170. For a ∈ ℚ(√5) the two square roots of 5 mod p give both embeddings, so α_j = r_j + s_j√5 with r_j, s_j obtained mod p, then by CRT and rational reconstruction. The same for β_j with √−3.
- The sizes: numerator plus denominator 242, 563, 905, 1268 digits for α_j at j = 40, 80, 120, 160; 330, 726, 1165, 1601 for β_j. The modulus has 3200 digits.
- First values: α₁ = −√5/40, α₂ = 69/3200, α₃ = −1669√5/384000; β₁ = −17√−3/216, β₂ = −4321/31104.

**Exact OE(n)** (`oe26.py`).
- 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m and g_i are computed modulo 26 primes below 2⁴⁰ to N = 200 000, then recombined by CRT (1040 bits against 892 bits for OE(N)).
- Checks: against an fmpz_poly computation for n < 2000; and R_k − I_k = (−1)^k OE(k) for all k (this identity is 𝒪(−q) = Re[(1 + i)g_i] coefficientwise).

**Theorem 225** (`p1_thm225.py`).
- B_j(A, n) = (z/n)^{j+1}I_{j+1}(2z), z = (An)^{1/2}, at dps = 1.405√n/ln 10 + 40.
- Rows of log|E|/√n:

| n | J | J′ | log OE/√n | log\|W\|/√n | log\|E\|/√n |
|---|---|---|---|---|---|
| 1000 | 16 | 7 | 1.1935 | 0.719 | 0.288 |
| 3162 | 29 | 14 | 1.2707 | 0.860 | 0.374 |
| 10000 | 51 | 25 | 1.3209 | 0.911 | 0.420 |
| 31623 | 91 | 44 | 1.3528 | 0.951 | 0.455 |
| 100000 | 163 | 79 | 1.3729 | 0.976 | 0.474 |

**The arc integrals** (`bessel26.py`, `p1_arc.py`).
- M\*(n) = Σ_k OE(k)e^{(n−k)t}sin((n−k)λt)/(π(n−k)), with t = t_n, λ = √15 (k = n: λt/π). W\*(n) is the same with 𝒪(−q), i.e. Re[(1 + i)𝒥].
- Summed to k = 13n: there the terms are below e^{−0.98√n} times the largest. The difference between kmax = 11n and 13n is ≤ 10⁻¹¹ of the measured differences.
- Exponents at n = 400, 1600, 4000, 9000, 15 000:
  - M\* − M_J: 0.145, 0.334, 0.413, 0.452, 0.472;
  - W\* − W_{J′}: 0.264, 0.509, 0.589, 0.611, 0.656.
- Both are below the endpoint sizes of the segment, Re(A/τ_end) + nt_n: 0.565 for M\* and 0.748 for W\*. That is the likely source.

**Remainders** (`p2_remainders.py`). g₁ and g_i were summed from the exact coefficients at dps 0.5/(2.3t) + 40. Ratios remainder/bound:
- P243 (b), σ = 0, 1, 2, √15: ≤ 1.4·10⁻⁸.
- P250 (c), σ = 0 … √15: ≤ 7.7·10⁻³. The largest is at σ = √15, J = 1, constant in t.
- P271 (b), σ = 0.4 … 8: ≤ 1.7·10⁻³.
- For fixed J and σ the ratio does not grow as t decreases, except slowly for P271 at σ = 0.4, J = 5 (1.1·10⁻⁵, 3.3·10⁻⁵, 1.0·10⁻⁴). That is within the factor t^{−C} that the lemma allows.

**My slips.**
- The first version of `p1_arc.py` summed the arc integrals only to k = 8n. That is not enough: the terms there are of size e^{0.45√n}, as large as M\* − M_J. The check kmax = 6n against 8n showed it.
- The first version also added the Gaussian-integer coefficients of g_i as Python complex numbers, which rounds them to doubles. This made W\* wrong beyond n ≈ 2500 (exponents up to 1.13).
- Both are fixed. Only the fixed run is in the log.

## Readings

None: no proof was read line by line in this round. Lemmas P238–P250 and Theorems 221–226 were read when they were checked on 14 Dec 2026.

## Not tested

- **Lemmas P238–P242, P244–P249 at new points** (Priority 2). Only the constants of P243, P250 and P271 were tested.
- **What 25a left** (Priority 2): the elementary facts (i)–(iv) after Lemma P269; Lemma P270; Corollary 87 (b) with more terms; M90 (a); Corollary 85 (b) of v220 (C⁽⁴⁾ against exact (−1)ⁿV₁(n)).
- Theorem 225 beyond n = 10⁵. Theorem 221 beyond n = 15 000: it needs coefficients to 13n.
