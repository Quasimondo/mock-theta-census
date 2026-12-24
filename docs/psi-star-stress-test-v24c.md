# Stress test, round 24c: the z-family at roots of unity of any order — growth, special points and the zeros of the amplitude (v231, v234, v236, v237, v241, v246)

24 Dec 2026. **Tester: Claude Opus 5.5.**
- Brief: `docs/psi-star-stress-test-brief-v24c.md`.
- Scripts: `psi_star/stress24c/` (README there).
- Output: `psi_star/stress24c/run_log.txt`.
- Branch: `stress-test-v24c`.

**Own code.** Nothing was imported or copied from `psi_star/v231` … `v246`, their check scripts or `census3/psi1_amp.py`. All objects were written from the texts: the saddle, A, 𝔤, 𝔏, F_[m] and the Schur polynomials. The finite-field certificate uses python-flint `nmod_poly`, with primes of my own choice.

## Summary

### Priority 1: every growth statement holds

Tested at m = 1, 3, 5, 7, 15, 25 (odd) and m = 2 … 12 (even), with T = m²t from 0.04 down to 0.005 (to 0.00125 near the sign change of κ₁). F was summed directly, at enough digits to carry e^{π²/(60T)}.

- **v231 Corollary 96 and Theorem 241.** For κ₁ > 0 and A ≠ 0, D = log|F| − 4π²κ₁/T − ½log(1/t) is constant to 4 digits at every tested point, and |F/𝔏 − 1| falls like t.
  - Example: 1.6·10⁻⁶ at m = 25, h = 1, T = 0.005.
  - Near the edge, at α = 0.106 (κ₁ = 1.1·10⁻⁴), D settles once T ≤ 0.0025.
- **For κ₁ < 0, F is bounded.**
- a₀ = 0.107365841812 and κ₁(0) = 1/240 hold.
- **v236 Theorem 247.**
  - (a): E = |F − 𝔏 − F_[m]/(1 − 2z^m)| / (t·max(1, |prefactor·e^{V/T}|)) is bounded at all 23 odd points, on both sides of a₀. The largest value is 106, at m = 25, α = ½.
  - α = ½ (z^m = −1): F − F_[m]/3 = O(t).
  - (b): beyond a₀, |F − F_[m]/(1 − 2z^m)|/t is bounded, and B = F + f₁/(2z) falls to 10⁻²³ … 10⁻²⁵.
  - Close to a₀ (α = 0.109, κ₁ = −1.3·10⁻⁴) the O(t) of (b) is reached only when T ≪ |Φ\*|. At T = 0.005 the quotient is still 1556; it falls (604 at T = 0.00125) while the full form (a) stays bounded. This is the expected behaviour at the edge, not a failure.
- **v231 Theorem 242 (even order).** |F − finite sum|/t converges at eight points with m = 2 … 12.
- **v237 Theorem 249.** The rate t^{1/2}e^{π²/(60m²t)} holds:
  - |F(ζ; ζe^{−t})|/(t^{1/2}e^{π²/(60m²t)}) converges at m = 5, 15, 25, 35.
  - At m = 5 it gives 0.45860 at T = 0.005, against the text's constant 0.4588292975, approaching.
  - The full formula with (2πm²t/β)^{1/2}·(𝔤/m²)·z dA/dz matches to 5.6·10⁻⁴ … 7.1·10⁻⁴ at T = 0.005, falling like t, **provided z·dA/dz is taken along the saddle branch y = y(z), with (z/y)dy/dz = −1/β.** My first version held y fixed and missed by a factor 0.6–1.6. The text's proof says the same, and the v237 check note does so explicitly.
- **v241 Theorem 259.**
  - (a): |ψ₀/prediction − 1| falls like t, at 6·10⁻⁷ … 8·10⁻⁵ by T = 0.005, in all three growing classes.
  - The table of |𝔤V₁|/(m/2)^{1/2} holds exactly: 0.618034, 1, 1.175571 and 0.
  - In the fourth class ψ₀ → −(ψ₀)_[m](ζ) with error O(t).
  - (b), the even order, holds.
- **The points where A = 0** (z = 1, 5 | m, h ≡ ±2), which Corollary 96 excludes: there F stays bounded (0.38, 0.55, 1.25, 1.20 at m = 5, 15, 25).

### Priority 2

- **v246 Corollary 109, rebuilt, and extended to m ≤ 1001.**
  - For every odd 3 ≤ m ≤ 1001 (500 orders, 203 380 fractions) the smallest prime p ≡ 1 (mod m) above 10⁶ certifies (★). No retry was needed.
  - At every one of these primes, Q_m is monic of degree d with Q_m(0) = 1, and gcd(Q_m, Q_m\*) over F_p equals F_m exactly (u + 1 at m = 3, (u − η)(u − η⁻¹) at 5 | m, 1 otherwise).
  - Control: the two accidental primes named in v246 (p = 59 at m = 29, p = 6133 at m = 511) give a gcd of degree 2 here too, so the detector works.
  - **Why F_p suffices.** Q̃ = Q/F_m and Q̃\* are monic in ℤ[ζ][u]. Reduction ζ ↦ q commutes with the resultant of monic polynomials, so deg gcd_{F_p} = deg F_m forces φ(Res(Q̃, Q̃\*)) ≠ 0. Then Res ≠ 0 in ℤ[ζ], so it is nonzero under every embedding.
- **v234 Observation M97 (a),** odd m ≤ 45. Polyroots of T_m/x at 50 and 90 digits found 6240 roots, 162 of them on the unit circle (the same at both precisions).
  - The zeros of A with |w| < 1 are exactly the 80 expected ones (z = 1 for h ≡ ±2 and z = ζ for h ≡ ±1, 5 | m), and no others.
  - The only other unit-circle hits are the two roots with |w| = 1 at m = 3, z³ = −1, as the text says.
  - Every zero is one of those of Theorems 267, 268.
- **v231 Observation M96.**
  - (a): |A(h/m; 1)| < 10⁻³⁰ exactly at the 40 family fractions with m ≤ 45 (2·10⁻⁵¹ at 90 digits). Elsewhere |A| ≥ 0.852329 (at 1/3).
  - **(b): c₁ depends on α, and it is complex.** The text does not say so. Richardson in t gives:

    | α | 0 | 0.05 | 0.09 | 0.1 |
    |---|---|---|---|---|
    | c₁ | 0.18333333 = 11/60 | 0.183414 − 0.003976i | 0.183616 − 0.007298i | 0.18369 − 0.00816i |
    | \|c₁\| | 0.18333 | 0.18346 | 0.18376 | 0.18387 |

    The text's 0.1835, 0.1838, 0.1839 are |c₁| to four digits. Its 0.1834 at α = 0 is 11/60 = 0.18333 not yet converged: my raw values at t = 0.004 … 0.0005 run 0.18340 → 0.18334.
- **v237 Observation M99 (a).**
  - The 136 fractions all have S′_{m−1}(1; ζ) ≠ 0 (and S_{m−1}(1; ζ) = 0). The smallest |S′| is 2 sin(π/5) = 1.175570505.
  - The valuations: I computed the exact norm of S′ over ℤ[ζ_m] (rounding error 0) and its 5-adic valuation. v₅(Norm)/φ(r) is 1 at m = 5, 15, 35, 45, 55 and 9 at m = 25, 75. This is consistent with the claimed 𝔭₅-adic valuations 1 and 9, if they are the same at every prime above 5.

### Priority 3 (readings)

Lemmas P300 and P301, the proof of Corollary 96, and the step from Lemmas P334, P335 and Theorems 267, 268 to Corollary 109: all hold.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v231 Cor 96, Thm 241 | 23 odd points (m ≤ 25), T to 0.005 (0.00125 at the edge) | **holds**; D constant to 4 digits, \|F/𝔏 − 1\| ∝ t |
| 2 | v236 Thm 247 (a) | E bounded on both sides of a₀; α = ½ form | **holds** (E ≤ 106) |
| 3 | v236 Thm 247 (b) | \|F − F_[m]/(1 − 2z^m)\|/t, B → 0 | **holds**; at α = 0.109 only for T ≪ \|Φ\*\| (edge) |
| 4 | v231 Thm 242 | even m = 2 … 12 | **holds** |
| 5 | v237 Thm 249 | m = 5, 15, 25, 35: rate and full formula | **holds** (z dA/dz along the saddle branch); m = 5 constant 0.458829 |
| 6 | v241 Thm 259 (a), table, (b) | four classes mod 5; even m | **holds** |
| 7 | A = 0 at z = 1 | F at 5 \| m, h ≡ ±2 | F bounded (outside Cor 96) |
| 8 | v246 Cor 109 | own primes, all odd m ≤ 1001; controls | **holds** (certified, gcd = F_m exactly) |
| 9 | v234 M97 (a) | odd m ≤ 45, two precisions | **holds** (80 zeros, all expected) |
| 10 | v231 M96 (a) | odd m ≤ 45 | **holds** |
| 11 | v231 M96 (b) | c₁ by Richardson | **holds, different constant**: c₁ is complex and α-dependent; the text's values are \|c₁\|, and 0.1834 at α = 0 is 11/60 = 0.18333 |
| 12 | v237 M99 (a) | 136 fractions; norms | **holds** |
| R1 | v231 Lemmas P300, P301 | reading | **holds** |
| R2 | v231 Cor 96 from Thms 241, 242 | reading | **holds** |
| R3 | v246 Cor 109 from P334, P335, Thms 267–268 | reading | **holds** |

## Details

### Corollary 96 and Theorem 241

D at T = 0.005 for each tested point; the limits match log|(2π/(m²β))^{1/2}𝔤A|:

| m, h, α | D at T = 0.005 |
|---|---|
| 1, 0, any | 0.4108 … 0.4115 |
| 3, 1, 0.03 | −0.6686 |
| 5, 2, 0.05 | −3.1628 (\|A\| = 0.11) |
| 15, 2, 0.03 | −4.2814 |
| 25, 1, 0.025 | −1.0423 |

### Theorem 249

| m, h | \|F/pred − 1\|, T = 0.04 → 0.005 | coefficient |
|---|---|---|
| 5, 1 | 0.34, 7.7·10⁻³, 1.1·10⁻³, 5.6·10⁻⁴ | 0.458829 |
| 15, 1 | 1.1, 2.5·10⁻², 1.4·10⁻³, 6.9·10⁻⁴ | 0.820153 |
| 35, 4 | 1.8, 4.1·10⁻², 1.1·10⁻³, 5.7·10⁻⁴ | 1.400814 |

### Corollary 109

T_m comes from the recurrence of v234 Lemma P309, and Q_m(u) = (η/u)·T_m(u/η). q is the first g^{(p−1)/m} of exact order m. All 500 orders took 0.3 s.

## Readings

- **v231 Lemma P300: read. Holds.**
  - (a): the zeros of the products need |Im x| ≥ π/T, because m is odd.
  - The count of the factors per residue class.
  - n(n + 1)/2 ≡ r(r + 1)/2 (mod m), because jm(jm + 2r + 1) is even.
  - (b): |1 − u| ≥ sin((π − y₁)/m).
  - The Li₂ shift θt·log(1 − v), and Σ_ρ Li₂(−ζ^ρY) = Li₂(−Y^m)/m for odd m.
- **v231 Lemma P301: read. Holds.** It is the residue theorem with 1/(e^{2πix} − 1) on the region between Γ(−η₋) and Γ(η₊), and the decay C/(1 + |x|²) for the vertical sides.
- **Corollary 96 from Theorems 241, 242: read. Holds.** (a) and (c) are Theorem 241 with Lemma P302 (b): Φ\* is strictly decreasing, Φ\*(0) = π²/60 and Φ\*(½) = −π²/3. (b) is Theorem 242.
- **The step to Corollary 109: read. Holds.**
  - gcd(AF, BF) = F·gcd(A, B).
  - Q̃ and Q̃\* are monic, so the reduction commutes with the resultant.
  - Irreducibility of Φ_m makes ζ ↦ q a ring homomorphism.
  - One non-vanishing reduction covers all embeddings.
  - Lemmas P334 and P335 themselves are in Lean and were not reread.

## Not tested

- **v234 Observation M97 (b)** (W_j = A(h/m; ζ^j) for all j) numerically. It is implied by (★), which I certified for m ≤ 1001.
- **v237 Observation M99 (b)** (the moving-z growth at h ≡ ±2).
- **The 𝔭₅-adic valuations of M99 prime by prime.** I tested only the valuation of the norm.
- **m > 35** in the growth statements (the pitfall suggests m ≤ 45). The largest m here is 35 (Theorem 249) and 25 (Corollary 96, Theorem 247).
- **Even m in Theorem 247.** The theorem is for odd m only; Theorem 242 covers even m.
