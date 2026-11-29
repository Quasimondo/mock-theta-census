# Stress test, round 4b: the theta-weighted sums (addenda v46, v47)

29 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v4b.md`. Subject: `docs/addendum-v46.md`, `docs/addendum-v47.md`. Scripts: `psi_star/stress4b/` (README, complete output in `run_log.txt`). The paper of Folsom, Males, Rolen and Storzer (*Oscillating asymptotics and conjectures of Andrews*, arXiv:2305.16654) was read from arXiv in this session; the comparison in Priority 2 is with the paper, not with v47's quotation of it.

## Summary

**No claim was violated. The second conjecture of v47 holds, and its remainder is explained to 2·10⁻¹¹.**

- **Ramanujan's and Andrews' identities** (v46) hold exactly to q²⁹⁹⁹⁹, by my own code. The printed form of (1.9), with v₁ on the left, fails at q³, as v46 says.
- **The second conjecture.** Since c(n) = (−1)ⁿV₁(n) − 2p(n) exactly, its two parts are one statement: R(n) = −2p(n) − C(n) is smaller than C(n).
  - C(n) was built from my own expansion at q = −1, fitted independently of v45.
  - −2p(n)/C(n) − 1 falls from 8·10⁻⁶ at n = 200 to 5.7·10⁻³⁰ at n = 10⁴ and 1.2·10⁻⁴¹ at n = 2·10⁴.
  - (c − C)/((−1)ⁿV₁) − 1 falls from −0.075 at n = 400 to −2.3·10⁻¹¹ at n = 2·10⁴.
  - My numbers reproduce v47's §4 table where they overlap.
- **The source of the remainder.** The answer to the brief's question is: *not* the pair of roots of OE(n).
  - P carries no exponential at q = ±i, nor at any root of order 3, 4, 5, 8 or 12.
  - Its exponentials sit only at the roots of order 6 (±i·Cl₂/18) and order 10 (±i·Cl₂/50), and presumably at all orders ≡ 2 mod 4.
  - The contributions of the orders 6 and 10, each computed from its own fitted expansion, reproduce R(n) to 4·10⁻⁵ at n = 5000, 3.6·10⁻⁸ at n = 10⁴ and 2.4·10⁻¹¹ at n = 2·10⁴.
  - What is left grows like e^{0.12√n}, as the order-14 roots would.
- **FMRS against the numbers.** At q = ±i the constants γ^± of Theorem 1.2 (3) and their coefficients of z and z² agree with my fits to 10⁻⁴¹, **with the phase**: on the rays the theorem uses, with principal √(2πi/(∓z)), γ^± come out real and positive.
  - Theorem 1.3 holds at the level of its error term: √n·|V₁ − main|/envelope ≤ 0.25 for 500 ≤ n ≤ 2·10⁴.
  - The full contribution of q = ±i leaves V₁(n) − Z_i = O(n^{−1/2}e^{√(|V|n/2)}), the paper's error term, with a constant ≈ 1.
- **Round 4's constants at q = ±i are FMRS's.** Round 4 (F2) found 𝒪(i·e^{−w}) = C₊e^{iCl₂/(8w)}(…) + C₋e^{−iCl₂/(8w)}(…) with C₊ = 0.5466795137i and C₋ = 1.0561037220, unidentified. They are 2i·γ⁻ and 2·γ⁺, so

  C₊ = i/(3(2+√3))^{1/4},  C₋ = 1/(3(2−√3))^{1/4}.

  Their first coefficients agree too (−0.9507773712i and 0.2841107046i). This closes an identification left open in round 4.

---

## Table

"value" = the relative residual of an identity, or the quantity stated.

### Priority 1: the second conjecture

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| 1.1 | [v47 §3] c(n) = (−1)ⁿV₁(n) − 2p(n) (the identity that makes the two statements one) | exact, n < 20 001 | all | exact | holds |
| 1.2 | the expansion at q = −1: β_j of G(i; e^{−ε}), fitted here (not v45's) | 151 Chebyshev nodes in ε ∈ [1/2000, 1/500], 820 digits; second fit; cross-check from 𝒪(−e^{−w}) on arg w = 1.2 | j ≤ 120 | the two fits agree to 180 digits (j = 0), 123 (j = 16), 39 (j = 60). The ray cross-check agrees to 10⁻⁷⁸ (j = 0) … 10⁻⁴⁵ (j = 10) | – (input) |
| 1.3 | −2p(n) = C(n) + (smaller), C(n) summed to its smallest term | n = 100 … 20 000 | 19 n | −2p/C − 1: 2.5·10⁻⁴ (100), −8.5·10⁻⁶ (200), −1.3·10⁻⁶ (400), −7.2·10⁻⁹ (800), −1.4·10⁻¹² (1600), 8.3·10⁻¹⁷ (3000), 1.7·10⁻²⁴ (6000), 5.7·10⁻³⁰ (10⁴), 1.2·10⁻⁴¹ (2·10⁴) | holds |
| 1.4 | c(n) = C(n) + (−1)ⁿV₁(n) + (smaller) | same | 19 n | (c − C)/((−1)ⁿV₁) − 1: −0.075 (400), −5.1·10⁻³ (800), −1.0·10⁻³ (1600), −4.5·10⁻⁵ (3000), 1.9·10⁻⁷ (6000), 2.5·10⁻⁸ (10⁴), −2.3·10⁻¹¹ (2·10⁴) | holds |
| 1.5 | v47's transform with I_{k+1/2} (the exact transform of w^{k−1/2}e^{A/w+nw} has I_{−(k+1/2)}) | same | 19 n | difference 2.4·10⁻⁸ at n = 100, 7·10⁻¹³ at 200, 10⁻¹⁷ at 400, below 10⁻⁴⁸ from 3000 | holds (immaterial) |
| 1.6 | the remainder R(n) = −2p(n) − C(n): size | same | 19 n | log\|R\|/√n = 0.13 (400), 0.22 (1600), 0.25 (3000), 0.28 (10⁴), 0.30 (2·10⁴) | – |
| 1.7 | which roots carry exponentials in −2P = θ₄𝒪 − v₁(−q) | rays arg w = ±1.2, t = 1/400, 1/800, 1/1600, at e(1/3), e(1/4), e(1/5), e(1/6), e(1/8), e(3/8), e(1/10), e(3/10), e(1/12), e(5/12) | 20 | order 6: B = 0.052553 (prediction Cl₂·sin 1.2/18 = 0.052554), prefactor t^{−1/2} on one side, t^{+1/2} on the other; order 10: B = 0.01892 (0.018919), t^{−1/2}; all others: \|B\| ≤ 10⁻⁴ (no exponential) | – (F2) |
| 1.8 | the expansions at the roots of order 6 and 10, prefactor w^{−1/2} | order 6: t ∈ [1/8000, 1/2400], degree 40; order 10: [1/12000, 1/4000], degree 36; 320 digits; second ray | 6 series | the two rays agree to 4·10⁻⁴⁰ (order 6), 2·10⁻²¹ (order 10) in a₀. At e(1/6) the leading coefficient of the +iCl₂/18 series vanishes (4·10⁻⁴⁴): that exponential starts at w^{+1/2}. All a₀ have phases ±π/4, ±3π/4 | – |
| 1.9 | R(n) = Z₆(n) + Z₁₀(n) + (smaller) | n = 400 … 20 000 | 16 n | R/(Z₆ + Z₁₀) − 1: 4.9·10⁻³ (400), 7·10⁻⁴ (1600), 9·10⁻⁵ (3000), 1.3·10⁻⁵ (6000), 3.6·10⁻⁸ (10⁴), 7.9·10⁻¹⁰ (1.5·10⁴), −2.4·10⁻¹¹ (2·10⁴); what is left: log\|R − Z₆ − Z₁₀\|/√n = 0.12 at 2·10⁴ (order 14 would give 0.144 minus the n^{−3/4}) | found (F2) |

### Priority 2: v₁ against FMRS

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| 2.1 | [FMRS Theorem 1.2 (2), (3)] v₁(ζe^{−z}) = e^{V/z}√(2πi/z)γ⁺(z) + e^{−V/z}√(2πi/(−z))γ⁻(z), ζ = ±i, V = iCl₂/8, principal roots | rays arg z = ±1.2 (fit) and ±1.0 (second fit), t ∈ [1/6000, 1/2000], degree 40, 320 digits | 4 series | γ⁺(0) = 0.52805186100667 (real, positive, imaginary part 5·10⁻⁷³), γ⁻(0) = 0.27333975686071; against 1/(2(3(2 ∓ √3))^{1/4}): 6·10⁻⁴², 1.6·10⁻⁴¹ | holds, with the phase |
| 2.2 | the coefficients of z and z² of γ^± | same | 4 | (1/3 ∓ 77√3/216)i: 1.1·10⁻⁴¹; −89449/31104 ± 647√3/648: 2.3·10⁻⁴¹, 3·10⁻⁶² | holds |
| 2.3 | γ^±_(1/4)(z) = conj γ^∓_(3/4)(z) | first 6 coefficients | 12 | 4.2·10⁻³⁹ | holds |
| 2.4 | [FMRS Theorem 1.3] V₁(n) = main term·(1 + O(n^{−1/2})) + O(n^{−1/2}e^{√(\|V\|n/2)}) | exact V₁(n), n = 500, 507, …, 20 000 (2786 n), and 20 listed n from 100 | 2806 | sup √n·\|V₁ − main\|/(e^{√(2\|V\|n)}/√n) = 0.2507 (n = 584); at n = 2·10⁴: 0.108 | holds |
| 2.5 | the full contribution Z_i of q = ±i (Bessel transform of the fitted γ^±(z), optimal truncation) against V₁(n) | n = 100 … 20 000 | 20 | V₁/Z_i − 1: 5·10⁻⁴ (1000), 4·10⁻⁷ (3000), −8·10⁻¹⁰ (6000), 1.2·10⁻¹¹ (10⁴), −9·10⁻¹⁷ (2·10⁴); (V₁ − Z_i)/(n^{−1/2}e^{√(\|V\|n/2)}) between −0.92 and 1.84 | holds (the error term is the next layer, roots of order 8) |
| 2.6 | round 4's constants at q = ±i (F2 of v4) against 2iγ⁻, 2γ⁺ | 14 digits of C±; e₁^± against the coefficients of z | 4 | all digits agree: 0.54667951372142, 1.0561037220133; −0.9507773712i, 0.2841107046i | new identification (F3) |

### Priority 3: the identities

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 3.1 | [v46 §2] θ₄·𝒪 = v₁(−q) − 2P | exact integer series | to q²⁹⁹⁹⁹ | exact | holds |
| 3.2 | [v46 §1] Andrews (1.8), (1.9) (with (q²;q²)_m), (1.10), (1.11) | exact | to q²⁹⁹⁹⁹ | exact | holds |
| 3.3 | (1.9) as printed in the introduction (with (−q²;q²)_m, i.e. v₁ on the left) | exact | – | fails first at q³ | as v46 says (negative control) |
| 3.4 | the zeros of V₁(n) (FMRS: 24 values up to 198, checked there to 5·10⁶) | exact | n < 30 000 | the same 24 values, no other | holds |

---

## Findings, ordered by how much depends on them

**F1. The second conjecture holds, and it is one statement.** Ramanujan's identity gives c(n) = (−1)ⁿV₁(n) − 2p(n) exactly, so "c = C + (−1)ⁿV₁ + (smaller)" and "−2p = C + (smaller)" have the same remainder R(n) = −2p(n) − C(n).

- C(n) is the transform of the expansion at q = −1. I built it from my own fit of G(i; e^{−ε}) (round 4's method, recomputed here) and checked it against a second route through 𝒪(−e^{−w}) on a ray.
- C(n) matches −2p(n) to 1.2·10⁻⁴¹ at n = 20 000. The relative error falls like e^{(0.30−1.007)√n}, as a remainder of size e^{0.30√n} requires.
- v47 writes the transform with I_{k+1/2}. The exact transform of w^{k−1/2}e^{A/w + nw} has I_{−(k+1/2)}. The two differ by (2/π)(−1)^k K_{k+1/2}, which is immaterial: 7·10⁻¹³ at n = 200, nothing visible from n = 3000 on.
- The brief noted that θ₄·𝒪 has no dominant smooth term. In c(n) the layers are, in order:
  - C(n), from q = −1, of size e^{1.007√n};
  - (−1)ⁿV₁(n), from q = ±i through v₁(−q), of size e^{0.504√n};
  - R(n), from the orders 6 and 10, of sizes e^{0.336√n} and e^{0.201√n}.

  Each layer was matched separately (F2, 2.5).

**F2. The remainder comes from the roots of order 6 and 10, not from the fourth or third roots.** The brief asked whether the pair of roots of round 4 (q = ±i and e^{±2πi/3}) explains this remainder too. It does not:

- **q = ±i.** On both rays, −2P = θ₄𝒪 − v₁(−q) has no exponential at q = ±i (|B| ≤ 3·10⁻⁶ against 0.118 for 𝒪 alone). The fourth-root layer of θ₄𝒪 is exactly the expansion of v₁(−q), so it cancels in P. This is what v47 §5 suspected.
- **q = e^{±2πi/3}.** θ₄ is exponentially small at the roots of odd order (e^{−π²/(36w)} against 𝒪's e^{π²/(180w)}), so the third roots contribute nothing growing either.
- **What remains.** Exponentials sit at the orders ≡ 2 mod 4 only:
  - At e(±1/6): ±i·Cl₂/18. Here the series of +iCl₂/18 has a vanishing leading term: it starts at w^{+1/2} where the other starts at w^{−1/2} (a₀ = 4·10⁻⁴⁴).
  - At e(±1/10), e(±3/10): ±i·Cl₂/50.
  - The pattern is ±i·Cl₂/(2(m/2)²) at order m, which is also the q = −1 exponent at m = 2.
  - The first point explains the "irregularity" at e(1/6) that round 4 left open: there one side's exponent fitted to −0.0008 + 0.0554i instead of +iCl₂/18 = 0.0564i. The cause is that series' extra factor w (relative to the other side), which the three-point fit there did not model.
- **The match.** With the six fitted series and the transform of F1, the contributions Z₆ + Z₁₀ reproduce R(n): 4.9·10⁻³ at n = 400, 3.6·10⁻⁸ at 10⁴, 2.4·10⁻¹¹ at 2·10⁴.
- **What is left** grows like e^{0.12√n} at n = 2·10⁴. That is consistent with the order-14 roots (Re 2√(iCl₂/98) = 0.144, minus the n^{−3/4} factor), though I did not fit them.
- **The order of the layers in p(n)** is q = −1, then the order-6 roots, then the order-10 roots, and so on. There is no q = ±i layer at all.

**F3. FMRS hold with the phase, and they identify round 4's constants.**

- On the rays of Theorem 1.2, with principal square roots √(2πi/z) and √(2πi/(−z)), my fits give γ^±_(1/4)(0) real and positive. They agree with the stated closed forms to 10⁻⁴¹, and so do the coefficients of z and z².
- So the branch that v47 left untracked is the principal one. No extra phase appears, and Theorem 1.3's main term then holds at the level of its stated error: √n times the relative deviation stays below 0.25 for 500 ≤ n ≤ 2·10⁴.
- Transforming the full fitted series leaves V₁ − Z_i of the size of the paper's second error term n^{−1/2}e^{√(|V|n/2)}, with a constant between −0.9 and 1.8. That is the next layer, the roots of order 8.
- **Round 4's constants.** Through θ₄·𝒪 = v₁(−q) − 2P and θ₄(ie^{−w}) = ((1 − i)/2)·√(π/w)·(1 + …), round 4's expansion of 𝒪 at q = i is FMRS's expansion of v₁ at q = −i, divided by θ₄. All printed digits agree:
  - C₊ = 2i·γ⁻ = i/(3(2+√3))^{1/4};
  - C₋ = 2·γ⁺ = 1/(3(2−√3))^{1/4};
  - the coefficients e₁^± = −0.9507773712i and 0.2841107046i are the coefficients of z of γ⁻ and γ⁺ with z → −z.

  The relations C₋² ± |C₊|² = √2, √(2/3), found numerically in round 4, follow. So the fourth-root layer of OE(n) found in round 4 is given in closed form by FMRS's constants.

**F4. The identities hold, with a negative control.** All five identities hold exactly to q²⁹⁹⁹⁹: θ₄·𝒪 = v₁(−q) − 2P, and (1.8) to (1.11) of v46. The version of (1.9) printed in the introduction of Andrews' paper fails at q³, as v46 says. The zeros of V₁(n) below 30 000 are exactly FMRS's 24 values up to 198.

---

## Not tested

- **The roots of order 14 and beyond** (only their expected size against what is left, F2), and **the roots of order 8** in V₁ beyond the size of the error (2.5).
- **Closed forms** of the order-6 and order-10 constants (mp.identify on |a₀|², |a₀|⁴ with √3, √5, √15 found nothing). Only their phases (multiples of π/4) were seen exactly.
- **FMRS Theorem 1.1** (Andrews' Conjectures 3 and 4 on the signs of V₁(n)) and **formula (4)** (the sum over all roots of order divisible by 4): not tested beyond 2.4, 2.5 and 3.4.
- **`gen.py`** was not used or compared. The brief asked for the constants by another method, and 2.1–2.2 compare directly with the paper.
- **Proofs.** As in round 4, the expansions are tested numerically, not derived.
