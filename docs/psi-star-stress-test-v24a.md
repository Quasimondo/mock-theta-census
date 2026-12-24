# Stress test, round 24a: the computer-assisted lemmas of v222–v230, and the statements at q = −1 and q = 1 against direct computation

24 Dec 2026. **Tester: Claude Opus 5.5.**
- Brief: `docs/psi-star-stress-test-brief-v24a.md`.
- Scripts: `psi_star/stress24a/` (README there).
- Output: `psi_star/stress24a/run_log.txt`.
- Branch: `stress-test-v24a`.

**Own code.** Nothing was imported or copied from `psi_star/v189` … `v232` or from their check scripts. From the texts I took only the data that define the contours: rectangles, rays, points, directions, constants and grids. Every enclosure comes from my own interval library (`ivlib.py`; python-flint 0.9, Arb, 80 bits; 220 bits for interval Newton).

Reused own material:
- the β_j of round 4b, with the parity-corrected loader of round 23c (useful to j ≈ 90);
- the α_j of round 5 (80 values);
- the exact series P, O, θ₄O and the cut series C_J of `psi_star/stress23c/p1.py`.

I did not extend any of these.

## Summary

### Priority 1: all seven certificates rebuilt

All seven certificates were rebuilt with my own interval code, and all seven certify: P281, P283, P285 (a)–(f), P290 (b), P293 (i)–(iv), P296 (b), (c), and P299.

The sampled true margins agree with the texts:

| lemma | quantity | mine | text |
|---|---|---|---|
| P281 | min \|f\| on ∂G′ | 0.4833 | 0.4833 |
| P281 (c) | min π\|û\| + \|f\| | 0.6807 | 0.6801 |
| P283 | max N/(1 + s²) | 0.026324 at s = 8.164 | 0.026324 at s = 8.165 |
| P285 (c) | arg f on the ray | 59.70° … 65.65° | |
| P285 (c) | \|δ\| | ≤ 0.0786 | ≤ 0.08 |
| P285 (d), statement (K) | smallest D on the text's nodes | 0.0408, 0.0698, 0.1618 at σ = 0.35, 0.5, 1 | the same |
| P285 (e1)–(e7) | margins | equal to the text's to ±0.002 | |
| P285 (f) | max γ | 0.397152 at σ = 2.517 | |
| P290 | min h″e^{\|λ\|} | √3/4 | √3/4 |
| P293 | min h/min(λ², \|λ\|) | 0.0737 at λ = −1.91 (φ = 15°) | 0.074 |
| P296 | g/r on Γ₋ at φ = ψ₀ | 0.0395 at r = 0.90 | 0.0395 at r = 0.9 |
| P296 | g′ on Γ₋ | −0.0024 at r = 0.48 | −0.002 |
| P299 | min \|f̃\| on ∂G̃ | 2.0104 | 2.01045 |

**Branch cuts.** Arb returns a finite hull for Li₂(e^{iû}) on a box that crosses the cut, and does not flag it. The self-test in the log shows this: `[2 ± 0.88] + [± 1.17]j`. So every evaluation goes through an explicit detector. The continued branches of v228 and v230 are typed in. Below the real axis they agree with the principal branch on the strip to 7.6·10⁻²³.

**Cover and joints.**
- The boundary certificates cover each rectangle side by side, with shared corner points.
- The region certificates bisect from a full grid of the rectangle.
- The σ-ranges [0.35, 20] of (K) and (e) are covered by contiguous intervals.
- P293 (ii) covers ½ ≤ |λ| ≤ 13 and joins (i) at ½ and (iii)/(iv) at 12, 13.
- P296 (c) covers [0, 0.15] ∪ [0.15, 6] and joins the convexity tail at 6.

**Three places where my first run failed. None is a gap in the texts:**
- (K) failed at one point where f(u) ≈ −0.36i, with arg −90°. My test lacked the half-plane test Im(e^{−i·arg}Ξ) < 0. After that was added, (K) certifies on 59 991 boxes.
- P290 failed at φ = π/2, where the ball of cos(π/2) contains tiny negative numbers times e^{20}. With cos φ enclosed by its values at the ends, clipped at 0, as the text says, it certifies.
- γ < 0.3975 (the true margin is only 0.00035) fails on my coarse σ-grid through interval dependency. It certifies by bisection on 671 intervals.

**Two rounding slips without effect:**
- P296 (iv) says |Im û| ≥ 5.74 at r = 6 on Γ₋. The value is 5.7389. The proof needs only ≥ 4.
- v223 M89 says "R ≥ 0.586". The value is 0.5866.

### Priority 2: every statement holds at every tested point inside its range

- **Theorem 235 / the radius 0.48.** The nearest singularity of 𝔟_i is at ξ = iV, with |ξ| = V = 1.01494.
  - Domb–Sykes gives 1.01492 and the exponent −½.
  - The Padé poles accumulate at the same point.
  - So no singularity lies inside the disc of radius 0.48: the nearest one is 0.535 outside it. The radius 0.48 comes from the rectangle, not from 𝔟_i.
- **Theorems 237 and 238, up to the imaginary axis.**
  - G(±i; q) was summed directly at 60 points: |τ| = 0.3 … 0.02, arg τ = 0° … 89°.
  - θ₋/|τ| = 0.109 … 0.136 at every arg, including 85° and 89°.
  - r_J/|τ|^J stays bounded uniformly for J = 1, 2, 4: the constants are 0.14, 0.15 and ≤ 2.3.
  - The relations of Corollaries 92 (a) and 93 (a) are exact to 10⁻¹⁴⁰.
- **Theorem 239 and Corollary 94.**
  - The constant needed in (b) is at most 0.086 at every point and every J ≤ 90.
  - |r_{J₀}|·e^{γ₀𝗄} ≤ 0.24 and decreases.
  - **But the error at the cut is far smaller than e^{−0.362/|τ|}.** At |τ| = 0.02 it is 5·10⁻¹⁷ against e^{−0.362/|τ|} = 1.4·10⁻⁸. The smallest error, at the optimal J, is about e^{−V/|τ|}.
  - So 0.362 is a valid rate but not the true one. It comes from R = 0.48 and γ₀.
- **Theorem 236 / Corollary 91 (b), against exact p(n) up to n = 32 999.**
  - (−2p − C_J − S₆)·n·e^{−x} lies in [−0.67, 0.54] at all tested n.
  - In the four windows of 60 consecutive n it falls to ±0.157 at n ≈ 33 000.
  - C_J does not depend on J in the allowed range (to 10⁻³⁷·e^{x}).
- **Theorem 240 / Corollary 95.**
  - The Borel function of the α_j has its nearest singularity at −3.94781 (Domb–Sykes). This is 2π²/5 = 3.94784, the text's "true rate". The Padé poles agree.
  - So 1.95 is safely inside: it is 49% of the true radius.
  - Theorem 240 (a) together with Lemma P298 (b) implies that the Galois conjugate of α_j is (−1)^jα_j. PSLQ confirms this for j ≤ 18: α_j is rational for even j and a rational multiple of √5 for odd j. Beyond j = 18 the integers exceed the accuracy of my α_j.
- **Corollaries 89–94.**
  - Corollary 89 (c): the arithmetic holds.
  - Corollary 90: the bracket error times n is ≤ 0.0034 up to n = 33 000. The κ-term has the amplitude √2κ = 0.097.
  - Corollary 92 (b) and the bounds for |p| ≤ ½ hold (0.1792, 0.6893, 0.3362). For (c), (d), the switch of the leading term at σ = π²/V is seen at σ = 9, 10.5.
  - Corollary 93 (b): it holds, but C(J, p₀) is large near φ = π/12: up to 6·10⁷ for J = 8. It is the exponentially small recessive term e^{−V sin φ/|τ|}/|τ|^J, as the statement allows.
  - Corollary 94 (c) holds at every point of 𝒰₀.

### Priority 3

- **Observation M95.** The Padé–Borel sum along 45° equals K₊ to the Padé spread, at 5 points up to arg 89°. The sum along 135° differs from it by exactly i·K₋, to 10⁻¹⁰ … 10⁻¹³.
- **Observation M89.** All numbers agree, except one margin: mine is 0.0026 at σ = 17.94, the text's 0.0013. Mine is the larger, and the v223 check note also has 0.0026.
- **Readings:**
  - P291, P294, P297: hold.
  - P298: read only in its consequence for the coefficients.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v222 Lemma P281 (a) | boundary of G′: 494 segments; winding number; \|f′\| ≤ 6 on 256 boxes | **holds** (certified 0.4820, winding number 2); sampled 0.4833 |
| 2 | P281 (c), the data at x₀ | π\|û\| + \|f\| ≥ 0.5 on 273 boxes; f(x₀) = f′(x₀) = 0; 𝗌′ = (√3/2)^{1/2}e^{iπ/12} | **holds** (certified 0.514); sampled 0.6807 |
| 3 | v223 Lemma P283 | grid by bisection (4109 + 2176 boxes); the pieces outside the grid; direct maxima from Φ_i | **holds**; 0.026324 and 0.010580 as in the text |
| 4 | v225 Lemma P285 (a), (b), (c) | boundary of G″ (535 segments); x_♭ and p; the ray with \|f\| and arg on 637 intervals | **holds**; \|f(x_♭)\| = 0.47894; arg f in [59.70°, 66.00°] certified |
| 5 | P285 (d), statement (K) | φ in steps of 0.25° from 19.29° to 87.14°; boxes of G″ ∩ {Im ≥ 0} | **holds** (certified, 59 991 boxes); D sampled on the text's nodes: 0.0408 / 0.0698 / 0.1618 |
| 6 | P285 (e), (f) | 2000 σ-intervals (e1–e7, the bounds on the Y sets); bisection for γ < 0.3975 | **holds**; true margins 0.0026, 0.0060, 0.0035, 0.0061, 0.0025, 0.0126, 0.0106, 0.00035 |
| 7 | v227 Lemma P290 (b) | F > 0 on [π/12, π/2] × [−20, 20], 291 334 boxes | **holds** (certified); min F = 0.266 |
| 8 | P290 (a), (c), (d) | formula for h″ (1.7·10⁻²⁴); (c) and (d) sampled | **holds**; η = 0.01104; min h/min(λ², \|λ\|) = 0.19 |
| 9 | v228 Lemma P293 | (i)–(iv) for φ = π/12 and π/2; the reduction to the two directions | **holds** (certified); sampled 0.0737, 0.3295 |
| 10 | v229 Lemma P296 (b) | Newton and interval Newton, radius 10⁻⁴⁰ | **holds**; P̂± and the distances as in the text |
| 11 | P296 (c) | both rays, φ = ψ₀ and π/2, (i)–(iv) | **holds** (certified); Γ₋ at ψ₀: g/r = 0.0395 sampled. "\|Im û\| ≥ 5.74" is 5.7389, but only ≥ 4 is needed |
| 12 | P296 (a) | the lifts traced (2000 points each) | **holds** (distances 0.99 and 0.20 ≥ 0.004) |
| 13 | v230 Lemma P299 | boundary of G̃ (554 segments); \|f̃′\| ≤ 7.2; û^σ | **holds** (certified 2.000); sampled 2.0104; f̃″ = 0.690983 |
| 14 | cuts, cover, joints | explicit detector, self-test; contiguous pieces | **holds** |
| 15 | Thm 235 | ratio test, Domb–Sykes, Padé of 𝔟_i | **holds**: the nearest singularity is at \|ξ\| = 1.0149 = V, outside 0.48 |
| 16 | Thm 237 | θ₋/\|τ\| at 60 points, arg 0° … 89° | **holds** (0.109 … 0.136) |
| 17 | Thm 238 (c), Cor 93 | r_J/\|τ\|^J, J = 1, 2, 4; Cor 93 (a) exact; (b) with J = 4, 8 | **holds**; the constant of (b) is large near φ = π/12 (exponentially small term) |
| 18 | Thm 239, Cor 94 | C_J needed; \|r_{J₀}\|e^{γ₀𝗄}; Cor 94 (c) | **holds** (C ≤ 0.086); the error at J₀ is far below e^{−0.362/\|τ\|} |
| 19 | Thm 236, Cor 91 (b) | exact p(n), n ≤ 32 999, 24 points and 4 windows of 60 | **holds**; scaled remainder in [−0.67, 0.54] |
| 20 | Thm 240, Cor 95 | Domb–Sykes and Padé of the Borel function of α_j; parity of α_j by PSLQ | **holds**: the singularity is at 3.9478 = 2π²/5; parity for j ≤ 18 |
| 21 | Cor 89 (c), 90, 92 | arithmetic; exact c(n), −2p(n); exact relations, bounds, the switch at σ = π²/V | **holds** |
| 22 | Obs M94, M95 | lateral Padé–Borel sums, 45° and 135° | **holds** (jump i·K₋ to 10⁻¹⁰) |
| 23 | Obs M89 | all numbers | **holds, different constant**: 0.0026 instead of 0.0013; R ≥ 0.5866 instead of 0.586 |
| R1 | v227 Lemma P291 | reading | **holds** |
| R2 | v228 Lemma P294 | reading | **holds** |
| R3 | v229 Lemma P297 | reading | **holds** |

## Details

### The interval library (`ivlib.py`)

- `cut_hit` tests whether a box meets {Re û ∈ 2πℤ, Im û ≤ 0}. `li2e` and `log1me` raise an error there. Self-test:
  - [−0.05, 0.05] × [−0.3, −0.1]: hit;
  - [−0.05, 0.05] × [0.1, 0.3]: no hit;
  - [2π ± 0.1] × [−1, −0.5]: hit;
  - [1, 2] × [−1, 0]: no hit.
- `li2e_cont` follows the continued branch of v228:
  - principal for Im ≥ 0;
  - the inversion form for Im < 0;
  - principal for a ball that straddles Im = 0, but only if its real part lies in (0, 2π).
- Boundary certificates. A segment is accepted when the enclosure of f on the whole segment has radius below its centre's modulus and modulus above the threshold. The winding number is the sum of the principal arguments of the quotients of consecutive end values.
- Region certificates bisect boxes until a test on the enclosure passes.

### Lemma P283

N is enclosed on boxes in (y, s):
- in y, by the centred form N(y_m) + ∂_yN(Y)(Y − y_m), intersected with the direct enclosure;
- in s, at the upper end, since N increases in s;
- divided by 1 + s_lower².

This differs from the text's tangent grid of 8500 × 1569 cells, but proves the same statement.

The pieces outside the grid:
- the discriminant is −1.876;
- the bounds at s = 3 are −0.0847 and −0.1225;
- 10·Cl₂(0.005) = 0.31492 < 0.315.

### Statement (K)

The φ-range [19.29°, 87.14°] was cut into 0.25° intervals. On each, the part Im u ≥ 0 of G″ was bisected until one of four tests passes:
1. ℓ_φ > ℓ₀ on the box;
2. Re(e^{−iφ}F) > γ on the box;
3. Re F < 0;
4. Im(e^{−i·min(φ, 60°)}F) < 0, the half-plane that contains the sector min(φ, θ\*) ≤ arg ≤ 90°.

Here φ, γ and ℓ are enclosed over the φ-interval.

My first version required Re F > 0 together with the fourth test. It then failed at u = −0.9675 + 0.7232i, where f = −0.0003 − 0.3645i. That point is in neither Y set. The half-plane test alone is correct.

### (e5)

The term Re(e^{−iφ}f(x)) + πx̂ cos φ − γ − 0.007 was bisected in x (up to depth 6) for each of the 2000 σ-intervals.
- The certified margin is positive but tiny, by dependency.
- The sampled true margin is 0.00247 at σ = 7.93, x = −1.064.
- The text's certified figure is 0.0075 with its allowances. Mine is that figure plus the allowance 0.007, minus grid effects: consistent.

### Lemma P290 (b)

Boxes in (φ, λ). cos φ is enclosed as [max(0, cos φ_upper), cos φ_lower], and sin φ likewise. The domain is [π/12, π/2], so the part of the ball of π/2 beyond π/2 does not belong to it.
- 291 334 boxes were evaluated, 145 987 certified.
- The minimum of F is 0.266, at φ = π/2, λ = 0.

### Lemma P293

h_φ(λ) = Re[e^{−iφ}f(u_s + λe^{iθ})], with f continued. (ii) uses a centred form with h′ = Re[e^{i(θ−φ)}f′].
- The smallest certified margin is 0.0004 at φ = π/12, against the target 0.05·min(λ², |λ|) taken at the upper end of each interval. The text's "0.0078" measures something else.
- The true quotient is 0.0737.
- (iii): 12.05, 5.77 and 6.36, 3.13. The text has 12.0, 5.8 and 6.4, 3.1.
- (iv): 0.454 and 0.217, as in the text.

### Lemma P296

Interval Newton at 220 bits: N(B) ⊂ B for balls of radius 10⁻⁴⁰ around both points.
- (c): f is continued along Γ₋, which crosses Re û = 0 below the axis at r ≈ 0.16.
- The traced lifts meet the real axis only at x₀. Im u ranges over [0.007, 0.375] on the upper lift and [−0.172, −0.007] on the lower one.

### Theorems 237–239 (`p2_K.py`)

- G(s; q) = Σ s^m q^{m(m+1)/2}/(q²; q²)_m was summed in mpmath at 140 digits, until the terms fall below 10⁻¹⁵⁰ of the largest. Up to about 1300 terms at |τ| = 0.02, arg 89°.
- e₁, o₁, e₂, o₂ were summed from their definitions. e₁e₂ − o₁o₂ = 1 to 10⁻¹⁴⁰.
- At arg 0° (outside 𝒰) the constants are the same.

| \|τ\| | θ₋/\|τ\| at arg 15° … 89° | r₄/\|τ\|⁴ at arg 15° … 89° | optimal J | \|r_J\| at the optimal J |
|---|---|---|---|---|
| 0.3 | 0.119 … 0.109 | 0.64 … 1.98 | 4 | 5·10⁻³ … 1.6·10⁻² |
| 0.1 | 0.131 … 0.125 | 0.86 … 1.64 | 11 | 4·10⁻⁶ … 1.9·10⁻⁵ |
| 0.02 | 0.136 … 0.134 | 0.88 … 0.95 | 52 | 4·10⁻²⁴ |

Theorem 239 (c), J₀ = ⌊0.9γ₀𝗄⌋:

| \|τ\| | J₀ | \|r_{J₀}\| | e^{−0.3621/\|τ\|} |
|---|---|---|---|
| 0.1 | 3 | 4.4·10⁻⁴ | 2.7·10⁻² |
| 0.05 | 6 or 7 | 1–4·10⁻⁷ | 7.2·10⁻⁴ |
| 0.02 | 16 or 17 | 5·10⁻¹⁷ … 1.6·10⁻¹⁶ | 1.4·10⁻⁸ |

### Theorem 236 / Corollary 91

| n | 400 | 1044 | 3999 | 10 437 | 22 483 | 32 999 |
|---|---|---|---|---|---|---|
| (−2p − C_J − S₆)·n·e^{−x} | −0.021 | 0.049 | 0.094 | 0.131 | 0.080 | 0.121 |
| (−2p − C_J)·√n·e^{−x} | 0.336 | 0.316 | 0.528 | 0.454 | −0.180 | −0.261 |

The ranges in the windows of 60 consecutive n:
- 1000–1059: [−0.64, 0.54];
- 6400–6459: [−0.157, 0.157];
- 16 000–16 059: [−0.152, 0.151];
- 32 940–32 999: [−0.157, 0.157].

The text has −0.82 to 0.26 for ten n up to 6402. Mine are within that range at large n.

### Observation M95

| \|τ\|, arg | \|S⁴⁵/k₊ − 1\| | \|(S¹³⁵ − k₊)·C₀e^{iV/2τ}/K₋ − i\| |
|---|---|---|
| 0.1, 60° | 3·10⁻²⁶ | 3·10⁻¹¹ |
| 0.15, 80° | 5·10⁻¹⁹ | 5·10⁻¹³ |
| 0.2, 85° | 7·10⁻¹⁶ | 2·10⁻¹² |
| 0.2, 89° | 2·10⁻¹⁵ | 7·10⁻¹³ |
| 0.3, 87° | 1·10⁻¹² | 1·10⁻¹⁰ |

Each value is within twice the spread between Padé [30/30] and [34/34]. The ray 90° (through the singularity iV) is the Stokes line. K₊ is the sum on its right side, 45°. The text has the jump i to 1.3·10⁻⁸ with its sums.

## Readings

- **v227 Lemma P291: read line by line. Holds.**
  - Σ₁: Re(r²e^{2iθ}/τ) ≥ r²cos φ/|τ|, because 2θ − φ ∈ [−φ, φ].
  - The left half of H: with X = |z̃₀|, r = |p|² and 𝖫 = 2π²cos φ/|τ|, (log X)²/(2𝖫) = x²cos φ/(4|τ|). Half of the Gaussian survives.
  - The order: the discs of radius δ < (π/6)sin φ around 𝖦 cannot contain a pole if they meet Σ₂, because poles are at distance ≥ (π/3)sin φ.
  - Phragmén–Lindelöf with 2 < β < π/φ.
- **v228 Lemma P294: read. Holds.**
  - Re P̂ ≤ π/3 + ¼cot(π/12) = 1.980 < 2, so the distance to the poles is ≥ 4.28 > 1.
  - cos(2ϑ − φ) ≥ min(cos φ, cos(φ − π/6)) > 0 on 0 ≤ ϑ ≤ θ.
  - The bound for 𝔐 on the left half of H is that of P291 without the factor 1/|z̃₀|.
- **v229 Lemma P297: read. Holds.**
  - Step 4: |s| ≤ γ₀ − |f(u)| ≤ π|û| − (0.5 − γ₀), by P281 (c). I certified P281 (c) here.
  - 𝗄 ≥ 0.9285/|τ| ≥ 1.857, 𝗄 − 1 ≥ 0.46𝗄 (needs 𝗄 ≥ 1.852), and 0.46·0.9285 = 0.427 ≥ 0.42.
  - The remark: V sin ψ₀ = 0.9423 > γ₀.
  - In Theorem 239 (a) the factor "5.4" is 1/(1 − γ₀/R) = 5.333: the text rounds up, which is safe.
- **v230 Lemma P298: not read line by line** (see Not tested). I derived its consequence with Theorem 240 (a), σ(α_j) = (−1)^jα_j, and tested it by PSLQ (holds for j ≤ 18).

## Not tested

- Lemma P298 (a), the rationality of ϱ_j and its proof: not read. Only the consequence on the α_j was tested. The functions ϱ_j were not computed, and β₁ was not recovered from them at y = e^{2πi/3}.
- Theorem 238 (d), the lower directions: not tested beyond the symmetry.
- Lemma P299: no Newton search for other critical points of Φ⁽⁻¹⁾ in the strip. The winding number 2 already shows that û^σ is the only zero of f̃ in G̃.
- P290 (c), (d) and P296 (a) are analytic in the texts. I sampled them and did not certify them.
- Lemmas P286 and P287 (v225) and the table of exponents in the proof of Theorem 236 were not recomputed.
- Observation M93 was not tested separately. It is implied by the Corollary 93 rows.
- Corollary 89 (a), (b) are analytic and were not tested.
- Theorem 240 (a): only through the parity of the α_j, j ≤ 18. With α_j of more digits the PSLQ test would go further.
