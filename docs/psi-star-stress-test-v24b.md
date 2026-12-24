# Stress test, round 24b: the recipes (R) of v215 and (R₃) of v216 against the functions, and the roots of unity against exact coefficients

24 Dec 2026. **Tester: Claude Opus 5.5.**
- Brief: `docs/psi-star-stress-test-brief-v24b.md`.
- Scripts: `psi_star/stress24b/` (README there).
- Output: `psi_star/stress24b/run_log.txt`.
- Branch: `stress-test-v24b`.

**Own code.** Nothing was imported or copied from `psi_star/v189` … `v232` or from their check scripts. I wrote the recipes myself from the texts, in two forms:
- **(R_{N′}),** v216 §4, general N′;
- **(R₄),** v215 §4, the other form at q = ±i.

Reused own material:
- the exact series of round 23c (`psi_star/stress23c/p1.py`);
- the β_j of round 4b and the α_j of round 5, not extended.

## Summary

### Priority 1: the recipe values are the coefficients of the functions

This is the point Lean does not check. Three independent tests:
1. **Residuals on the radius,** t = 0.04 … 0.0025, for J = 1 … 7.
2. **Fits from 𝒪 alone,** with no recipe input, both exponentials at once.
3. **Exact coefficients:** V₁(n), c(n), p(n) and OE(n) up to n = 32 999.

**The two forms of the recipe agree.** (R₂) of v216 and (R₄) of v215 give the same b^±_j for j ≤ 8, to 4·10⁻⁴⁹. N′ = 1 reproduces α₁ = −√5/40, α₂ = 0.0215625, β₁ = −17√3i/216 and the constants.

**Branches.**
- 𝔠_± uses the principal root of 1 − w_±, where Re > 0.
- (R_{N′}) uses principal powers of each factor (1 − w₀ξ^r).
- Checked on d⁺₀ = i(3(2 + √3))^{−1/4} and d⁻₀ = (3(2 − √3))^{−1/4} (both to 2·10⁻⁶¹).

**Closed forms.**
- q = ±i: the forms of v48 for d^±_j/d^±_0, j = 1, 2, 3, hold to 7·10⁻⁵⁹.
- q = ω: Corollary 78 (d₀², d₁/d₀, d₂/d₀) holds to 5·10⁻⁵⁹.
- q = e^{iπ/3}: d⁺₁ = e^{iπ/4}3^{1/12}, d⁻₀ = e^{iπ/4}3^{−1/12} and d⁻₁ = 0.0776109559696(1 − i) all hold.

**Residuals on the radius.** R_J(t) = (𝒪(ζe^{−t}) − the recipe sums with J terms)/t^J minus the next recipe term:
- At q = ±i and e^{iπ/3}: |R_J − next| ≤ (|d⁺_{J+1}| + |d⁻_{J+1}|)·t at every t and J ≤ 7. The quotient lies in 0.22 … 0.99 and oscillates with the phase, as two exponentials must.
- At q = ω: (R_J − d_J)/(t·d_{J+1}) → 1 linearly in t, e.g. 0.9875 at t = 0.0025 for J = 1.

**Independent fits** (least squares, both exponentials at once, two t-ranges; the accuracy is the difference of the two fits):

| root | d₀ agrees to | d₆ agrees to | fit accuracy of d₆ |
|---|---|---|---|
| q = ±i | 3·10⁻²⁰ | 2·10⁻¹ | 20 |
| q = e^{iπ/3} | 2·10⁻²⁷ | 2·10⁻⁴ | 0.14 |
| q = ω | 3·10⁻¹⁹ | 2·10⁻² | 0.8 |

Every d_j with j ≤ 6 agrees with the recipe to within the accuracy of its fit.

**Corollary 79, d⁺₀ = 0, holds.** The fitted d⁺₀ is 2·10⁻²⁷. The accuracy of that fit is 1.4·10⁻²³, and the neighbour d⁺₁ is fitted to 2·10⁻¹⁹. So d⁺₀ = 0 holds to 10⁻²³ on a fit that resolves its neighbours far below that. The recipe gives 4·10⁻⁶¹, and the summands have size 1.02.
- Σ_k a′_kT_k = 2·10⁻⁶¹.
- **The three constants 𝔠(ω, −iω^k) differ by the factors T_k only:** 𝔠/T_k = 1.0582448 + 0.1865971i for all three k, with spread 4·10⁻⁶¹.
- abc = 1 and ab = b − 1 hold.

**Off the real axis** (σ = ±1, ±3), with q_J = ((𝒪e^{−E/τ} − Σ_{j<J}d_jτ^j)/τ^J − d_J)/(τd_{J+1}):
- q = ±i: |q_J − 1| falls like |τ| (0.09 and 0.16 at t = 0.005, σ = ±1).
- q = e^{iπ/3}: also falls like |τ|. At σ = ±3 this is visible only for t ≤ 0.002, because the other exponential, e^{V/(72t)}, is within a factor e^{−0.003/t} of the main term.
- q = ω: the expansion also holds numerically at σ = ±3, outside the range |σ| ≤ 1 of Theorem 228 (a), which there gives only a bound.

### Priority 2

- **The recipe coefficients against exact coefficients up to n = 32 999.** I used the ratio ρ_{J′} = |remainder after J′ terms| / (envelope of the term J′).
  - **Corollary 85 (b),** (−1)ⁿV₁(n) − C⁽⁴⁾_{J′}: ρ ≤ 1.09 for J′ = 1 … 7 at every n ≥ 10 173. At smaller n the higher columns are large only because the next contribution is above the term J′ there.
  - **Theorem 232,** c − C_J − C⁽⁴⁾_{J′}: the same; all columns ≤ 1.03 at n = 32 999.
  - **Theorem 234,** −2p − C_J − C⁽⁶⁾_{J′}: ρ ≤ 1.06 for J′ ≤ 6 at n = 32 999.
  - After C⁽⁶⁾₈, the remainder times e^{−√(Vn)/5} lies in [−0.014, 0.032], the tenth-root level of v221 Observation M87.
- **OE(n) with every root of unity subtracted (`p2_oe.py`).** These are new tests:
  - R₀ = OE − M_J − (−1)ⁿW_J. After Z₄ with 8 recipe terms, the remainder is **exactly periodic with period 3**: 0.336, −0.049, −0.287 in units of n^{−3/4}e^{0.468√n}, identical at n = 1200, 4000, 12 000, 20 000 and 32 000.
  - After also Z₃ (q = ω), the remainder is at the sixth-root level, n^{−3/4}e^{√(Vn)/3}.
  - After also Z₆, the remainder is at most 10⁻⁵·e^{√(Vn)/3}.
  - **The brief's question.** The remainder of Theorem 243 (only F₄ = Z₄,₁ subtracted) has period 3 up to n ≈ 12 000. At 20 000 and 32 000 a period-4 part of the same size is mixed in: the second q = ±i term, j = 1, of relative size n^{−1/2}e^{0.035√n}. So yes, the q = ±i term takes over. It is comparable at n ≈ 2–3·10⁴ and would dominate beyond about 5·10⁴.
- **Theorem 230 (a) and Corollary 81 on the whole circle,** t = 0.05 … 0.005, step t/2:
  - The largest t·log|𝒪| outside the sectors is at θ = 2π/3. It is 0.0563 at t = 0.005, which is π²/180 = 0.0548 plus t·log|d₀| = 0.0014.
  - The largest t·log|θ₄𝒪| outside the sectors at π and ±π/2 is 0.042 at t = 0.005.
  - Both hold.
- **Lemma P267 (v217): read. Holds** (see Readings).

### Not done

- n up to 10⁵ (Theorems 231, 233, 243). This needs β_j, α_j to j ≈ 160 at more digits; I did not compute them.
- v224 Corollary 90 and Observations M90–M92, beyond what round 24a did for Corollary 90.
- Priority 3 (the certificates P269, P275, P278; M86 and Lemma P255 beyond order 60).

See **Not tested**.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | recipes (R₄) of v215, (R₂) and (R₃) of v216 | own implementation, two forms; N′ = 1 against α₁, α₂, β₁ | **holds** (the forms agree to 4·10⁻⁴⁹) |
| 2 | Cor 77, branches | d⁺₀, d⁻₀; principal roots | **holds** (2·10⁻⁶¹) |
| 3 | q = ±i, d^±_j, j ≤ 6 (Thm 227) | radial residuals J ≤ 7; fits from 𝒪; v48 closed forms | **holds**; fit agreement 3·10⁻²⁰ (d₀) … within fit accuracy (d₆) |
| 4 | q = ω, d_j, j ≤ 6 (Thm 228, Cor 78) | as above | **holds**; quotient → 1 linearly in t |
| 5 | q = e^{iπ/3}, d^±_j, j ≤ 6 (Thm 229) | as above | **holds** |
| 6 | Cor 79, d⁺₀ = 0; Σa′_kT_k = 0; the constants ∝ T_k | recipe; fit with neighbour accuracy | **holds**: fit 2·10⁻²⁷ ± 1.4·10⁻²³, d⁺₁ to 2·10⁻¹⁹; 𝔠/T_k equal to 4·10⁻⁶¹ |
| 7 | Thms 227–229 off the axis, σ = ±1, ±3 | q_J → 1 like \|τ\| | **holds**; at e^{iπ/3}, σ = ±3, only for t ≤ 0.002; ω at σ = ±3 also holds (outside the theorem) |
| 8 | Cor 85 (b), Thm 232 | exact V₁, c, n ≤ 32 999, J′ ≤ 7 | **holds** (ρ ≤ 1.09 once above the floor) |
| 9 | Thm 234 (C⁽⁶⁾) | exact p, J′ ≤ 7 | **holds** (ρ ≤ 1.06 for J′ ≤ 6; floor e^{√(Vn)/5} as in M87) |
| 10 | Thm 243 remainder: period 3 or the ±i term? | OE minus all roots, windows of 12 n | **holds**: period 3 is the ω term exactly; the ±i term j = 1 enters from n ≈ 2·10⁴ |
| 11 | Thm 230 (a), Cor 81 | whole circle, 4 values of t | **holds** (0.0563 at t = 0.005, = π²/180 + t·log\|d₀\|) |
| R1 | v217 Lemma P267 | reading | **holds** |

## Details

### recipe.py

The formal series is stored as {(a, k): coefficient} for X^aτ^k, truncated at the doubled weight a + 2k ≤ 2J (J = 8). Li_n(x·e^Y) = Σ_m Li_{n−m}(x)Y^m/m! with Y = X − 2rτ, expanded binomially. The terms X⁰τ^{−1}, X⁰τ⁰, Xτ^{−1} and X²τ^{−1} are removed:
- the X/τ term vanishes to 5·10⁻⁶¹, which is the saddle equation;
- X²/τ gives Φ″.

exp(S) is computed as a power series, and ⟨X^{2m}⟩ = (2m − 1)!!(τ/Φ″)^m.

Precision: the coefficients j ≤ 8 agree to 1.5·10⁻⁴³ at 60 and 90 digits.

Coefficients (60 digits; the first six digits shown here):

| j | d⁺_j at i | d⁻_j at i | d_j at ω | d⁺_j at e^{iπ/3} | d⁻_j at e^{iπ/3} |
|---|---|---|---|---|---|
| 0 | 0.546680i | 1.05610 | 1.23799 + 0.506192i | 0 | 0.645245(1 + i) |
| 1 | 0.519771 | 0.300050i | −0.717427 − 0.418480i | 0.774899(1 + i) | 0.0776110(1 − i) |
| 2 | −2.51756i | −1.21074 | 1.37362 + 1.15626i | 8.18347(1 − i) | 0.509139(1 + i) |
| 3 | −20.1238 | −9.86999i | −7.30659 − 5.53667i | −144.146(1 + i) | −5.83285(1 − i) |
| 4 | 238.944i | 118.886 | 50.1292 + 39.5498i | −3822.998(1 − i) | −120.519(1 + i) |
| 5 | 3780.35 | 1894.93i | −468.055 − 365.793i | 135509(1 + i) | 3482.98(1 − i) |
| 6 | −74676.5i | −37621.0 | 5384.13 + 4215.67i | 6.00546·10⁶(1 − i) | 130006(1 + i) |

The patterns are visible: d⁺_j at i alternates between real and imaginary, and at e^{iπ/3} the coefficients are e^{iπ/4}(−i)^{j−1} times a real number. This is v221 M87 (a).

### The fits

Least squares at 130 digits (200 for e^{iπ/3}). The unknowns are d⁺_0 … d⁺_{K−1} and d⁻_0 … d⁻_{K−1}, on N points of a t-range:

| root | fit 1 | fit 2 |
|---|---|---|
| q = ±i | [0.002, 0.008], K = 20 | [0.0025, 0.01], K = 18 |
| q = e^{iπ/3} | [0.0006, 0.002], K = 24 | [0.0008, 0.0025], K = 22 |
| q = ω | [0.004, 0.016], K = 18 | [0.005, 0.02], K = 16 |

The coefficients at e^{iπ/3} grow fast (d⁺₆ ≈ 6·10⁶), so the fits there need t ≤ 0.0025. A first fit on [0.004, 0.02] gave d⁺₀ only to 4·10⁻⁶, because the series diverges there.

### Exact coefficients

The envelope of the term J′ is the sum of the moduli of its two parts, for example √π·|1 − i|·(|d⁺_{J′}𝔅_{J′}(iV/8)| + |d⁻_{J′}𝔅_{J′}(−iV/8)|), with 𝔅_j(A, n) = (A/n)^{(2j+1)/4}I_{−j−1/2}(2√(An)) as in v192. Examples from the log:

| n | Cor 85 (b), ρ for J′ = 1 … 7 | Thm 234, ρ for J′ = 1 … 7 |
|---|---|---|
| 10 173 | 0.14 0.08 0.30 0.34 0.21 0.10 1.08 | 0.64 0.07 1.44 15.8 193 2018 17928 |
| 32 999 | 0.10 0.13 0.32 0.32 0.15 0.10 0.30 | 0.74 0.06 0.66 1.02 0.85 1.06 13.2 |

For p(n), the large columns at n = 10 173 are where the tenth-root floor, e^{√(Vn)/5}, lies above the term J′.

### OE(n)

The series at q = 1 and −1 are those of round 23c: M_J with J = min(⌊√n/2⌋, 80), and W_J. Above n = 25 600 the α_j stop at j = 79, but (M_J − M_{J−5})·e^{−√(Vn)/3} ≤ 6·10⁻⁴⁴, so this has no effect.

The three root series are Z₄ = 2Re(i^{−n}Σ[d⁺_jB(iV/8) + d⁻_jB(−iV/8)]), Z₃ = 2Re(ω^{−n}Σd_jB(π²/180)) and Z₆ = 2Re(ζ^{−n}Σ[d⁺_jB(iV/18) + d⁻_jB(−iV/18)]), with B(A, n, j) = (A/n)^{(j+1)/2}I_{j+1}(2√(An)). Z₄,₁ equals F₄ of round 23c to 2·10⁻⁵⁷.

## Readings

- **v217 Lemma P267: read. Holds.** Checked:
  - (c): Re Φ₁ = π²/12 − (π/4)|u| − (3/8)u² on |u| ≤ 2π, and −s·Im Φ₁ ≤ sV/2.
  - The step sV/2 ≤ (π/6)s ≤ π²/12 + (π/6)s·e^{−π/(2s)}, by V/2 < π/6 and 1 − e^{−x} ≤ x.
  - b(1) = 0.4657, b(√15) = 0.1359 and b(15) = 0.0349, as stated.
  - (b): κ = (3/8)/(1 + Λ²) in Lemma P190, and the tail |u′| ≥ 8 + 2Λ.
  - (a): only the closedness of the sector inside the right half-plane is used.

## Not tested

- **n up to 10⁵** (Theorems 231, 233, 243 with J = ⌊√n/2⌋). This needs β_j and α_j to j ≈ 160 at more digits than I have: recipe (S) of v213 or a new fit at about 2000 digits. Not done. Everything above stops at n = 32 999.
- **v221 Corollaries 87, 88 and Observation M88:** not tested separately. M87 is consistent with my floor.
- **v224 Corollary 90:** tested in round 24a. **Observations M90–M92:** not tested.
- **Priority 3:**
  - the certificates of Lemmas P269 (v218), P275 (v220) and P278 (v221) were not rebuilt;
  - v214 Observation M86 and Lemma P255 beyond order 60 were not tested. Round 24a located the singularities of the two Borel functions, at V and 2π²/5.
- **The fits and residuals use j ≤ 6, resp. J ≤ 7.** The recipe gives more coefficients, but the fits do not resolve them.
