# Stress test, round 5: addendum v48 (𝒪 at every root of unity, the sum over roots of unity, the dual terms)

30 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v5.md`. Subject: `docs/addendum-v48.md`. Scripts: `psi_star/stress5/` (README, complete output in `run_log.txt`). Own code throughout: `roots.py` is not used, and v48's `layers.pkl` is read only for the rounding test (P3), after a coefficient-by-coefficient comparison with my own fits.

## Summary

**Nothing that v48 claims about the asymptotic expansions, the dual factor or Proposition K is violated. One claim about the counts fails at other n, and the selection rule needs a qualification.**

- **Selection rule and shape (P1): holds for the expansions.**
  - Growth scans with a free exponent: 38 classes of roots with N ≤ 20, on 11 rays up to arg w = ±1.5. In every direction the claimed exponents are there, and nothing larger: the fitted rate matches to 7·10⁻⁵ or better (10⁻⁷ in the rechecks at smaller |w|).
  - Partial sums by residue for 4 | N: every one of the 54 partial sums (N = 4, 8, 12, 16, all classes) is a single exponential on both sides. B/(±2Cl₂ sin θ/N²) = ±1 to 3.6·10⁻⁵. The sign alternates with r.
  - The fitted series is the same on every ray, to 10⁻²⁴ … 10⁻³⁵ for even N up to arg w = ±1.45.
  - **But for odd N there is more beyond all orders:**
    - The non-principal saddle x = (3 + √5)/2 is present, on the sheet with Φ = −4π²/15 − 3π² (v48 §5's own list). Its exponent is E′ = −31π²/(20N²) = E − 8π²/(5N²).
    - It is switched on with opposite signs on the two sides of the real axis. At q = 1 the factor is 1 ∓ i·e^{−8π²/(5w)}, to 2·10⁻⁴; at N = 3, 5, 7 it is a constant of modulus about 1.
    - It is invisible on |arg w| ≤ 1.3, where v48 looked, and reaches 10⁻² relative at N = 5, |w| = 1/100, arg w = 1.5.
    - It changes neither the expansions nor the counts (E′ < 0 gives no growth). It does mean that "only the principal saddles, in every direction" is true of the expansion, not of the function: the even-N dual terms have an odd-N counterpart.
- **The dual factor (P2): holds, in the w-plane, independently of the counts, and further than v48 claimed.**
  - Method: on rays arg w = ±1.555 … ±1.5655 the dual nome is larger than the truncation error of the primary series by 10²⁰ or more. So (exact/primary − 1) measures the factor directly.
  - At q = −1: d₁ … d₉ = −1, 0, −2, 0, −2, +1, −3, +1, −3. These are the coefficients of 𝒪(−p), to 6·10⁻¹⁷ for d₁ and 2·10⁻⁶ for d₆ (and 9 % for d₉). That includes p⁵ … p⁹, which v48 never tested separately.
  - At q = i: d₁ = −i to 6·10⁻¹⁷ (v48: a fit with a 7 % residual), d₃ = +2i.
  - v48's guessed pattern 𝒪(ζ̄·e^{−4π²/(N²w)}) also holds at **N = 6 and N = 8** (new), on both exponentials, through p⁹.
  - The test as the brief posed it (Borel–Padé at real w) gives the coefficient of p as −1 (to 10⁻³), but an apparent **+p²**. That p² is robust under the Padé order, and moving the Laplace contour above the Borel singularity near π² + iCl₂ changes the O(p) term by order 1. So at real w the dual coefficients depend on the resummation: this is the brief's caveat, and it materializes. v48's factor is the one seen from directions near the imaginary axis.
  - Proposition K: the proof is correct, and the identity holds to 10⁻³¹ at 11 points, including |p| = 0.84, Re x = −3.5 and |q| = 0.78. The real-q form holds too.
- **The counts (P3): the order of the layers holds; "rounding gives OE(n)" does not hold in general.**
  - With v48's 34 terms, |OE(n) − sum| ≥ ½ at **31 of 418** values of n ≤ 6001. The worst is 0.80, at n = 5986.
  - Every n from 1000 to 1100 rounds correctly, the worst being 0.48. The eight n of v48 §8 are reproduced to every printed digit.
  - At n = 40 000 the remainder is 534.6, of the size of the first omitted terms (D₂,₆ about 4·10², Z₃₂ about 10³).
- **Closed forms (P4): all hold.**
  - N = 3 (c₀² and c₁ … c₄ over c₀), N = 4 (c₀ and c₁ … c₃ over c₀, both exponentials, including the c₃ that is not in FMRS) and N = 6 (both exponentials) agree to 60 digits, the precision of my claimed values. The two fits agree to 10⁻⁵⁷ … 10⁻⁷³.
  - The zero at e(1/6) is |c₀⁺| = 4·10⁻⁸¹. No other zero for even N ≤ 22 or N = 30; the nearest miss is e(1/16) with |c₀⁺| = 0.031.
  - For odd N ≤ 21, **every** elementary symmetric function of (√5/2)|c₀|² is an integer, not only the sum and the product.
- **Large orders (P5): all four Stokes constants hold.** 1/π at q = 1 (4·10⁻¹⁴), 1/(2π) at q = −1 (8·10⁻¹⁵), and 0.0823846607888 and 0.307463739828 at q = i (2·10⁻¹³, the precision of the claimed values). The last two are |c₀^∓|/(2π|c₀^±|) of the closed forms.

---

## Table

### Priority 1: selection rule and shape

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v48 §2, §3] the exponents at every root: growth scan with a free exponent, log\|𝒪\| = B/t + a log t + … | 38 classes (N ≤ 12, 14, 16, 18, 20, all p); 11 rays arg w ∈ {0, ±0.6, ±1.2, ±1.3, ±1.4, ±1.5}; t from 1/200 to 1/12 800 (to 1/102 400 for the rechecks) | 418 rays | B/B_claimed − 1 ≤ 7·10⁻⁵ for N ≤ 8 and even N ≤ 20. For odd N ≥ 9 on ±1.5 it was 3·10⁻² at first, and 10⁻⁷ at 16× smaller \|w\|. Power a = 0.00 except e(1/6) on its + side, a = +1.00 (the zero), and e(1/16) on its + side, a = 0.05–0.10 at coarse t (\|c₀\| = 0.031, \|c₁/c₀\| = 270), 0.000 at fine t | holds |
| 1.2 | [v48 §2] 4 \| N: each partial sum over m ≡ r (mod N/2) is one exponential | N = 4, 8, 12, 16, every class, every r; rays ±0.6, ±1.2 | 54 sums × 4 rays | B/(2Cl₂ sin θ/N²) = ±1 to 3.6·10⁻⁵, a = 0.00, on both sides (growth on one side, decay on the other). Sign by r, for e(1/4): −+; e(1/8): +−+−; e(3/8): −+−+; e(1/12), e(5/12): −+−+−+; e(1/16), e(5/16): +−…; e(3/16), e(7/16): −+… | holds |
| 1.3 | the same expansion on every ray (an extra exponential above the fit precision would break this) | 13 classes; coefficients c₀ … c₅ fitted on each ray against arg w = 1.2 | 9 + 18 + … | even N (4, 6, 8, 10, 12, 16) up to ±1.45: 10⁻²⁴ … 10⁻³⁵; odd N on \|θ\| ≤ 1.2: 10⁻¹⁸ … 10⁻³⁵; odd N on ±1.45: 10⁻¹⁴ (N = 5), 20 (N = 7), 5·10⁹ (N = 9), because of 1.4 | holds (even N); see 1.4 (odd N) |
| 1.4 | the brief: "is anything else present above 10⁻⁶?" Odd N: D = 𝒪 − (primary, optimally truncated) | N = 1, 3, 5 (p = 1, 2), 7, 9; rays 1.2 … 1.55, both signs | 6 classes × 8 rays | D far above the truncation for \|θ\| ≥ 1.4. Exponent by local logarithmic derivative: E′ = −1.699762 (N = 3; −31π²/180 = −1.699765), −0.611916 (N = 5, both p; −31π²/500 = −0.611916), −0.31138 (N = 7; −0.31220). Coefficient: ∓i at q = 1 (−1.0002i at \|w\| = 1/40 on arg w = 1.5, +i on −1.5); modulus 0.999 at N = 3 and 7. Relative size e^{−8π²cosθ/(5N²\|w\|)}: 10⁻² at N = 5, \|w\| = 1/100, θ = 1.5 | **present** (F1) |
| 1.5 | N odd: a second exponential of larger real part, e.g. E = 0.4935 − 0.168i at N = 3 | θ = 0 … ±1.5 | – | B equals π²/(20N²)·cos θ to 10⁻⁷: no exponential with larger Re(E e^{−iθ}) in any direction. At t = 1/200 such a term would have to be below e^{−88} relative | absent (holds) |

### Priority 2: the dual factor

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v48 §7] at q = −1 the expansion is multiplied by 𝒪(−p), p = e^{−π²/w}; measured in the w-plane | rays ±1.555, ±1.5591, ±1.563, ±1.5655, \|w\| = 1/60 … 1/100 (\|p\| from 1.7·10⁻⁷ to 0.043; truncation ≤ 2·10⁻²⁸, other exponential ≤ 4·10⁻²⁷); both exponentials; least squares for d₁ … d₉ | 44 points × 2 | −1, 0, −2, 0, −2, +1, −3, +1, −3 to 6·10⁻¹⁷, 5.6·10⁻¹⁴, 6.8·10⁻¹², 4.3·10⁻¹⁰, 2.9·10⁻⁸, 2.2·10⁻⁶, 7.3·10⁻⁵, 1.9·10⁻³, 9·10⁻²; residual 9·10⁻¹⁶\|p\| | holds |
| 2.2 | the same, direction scan | arg w = 1.48, 1.50, 1.52, 1.54 at \|w\| = 1/40 | 4 × 2 | d₁ = −1.0103 (1.48, where \|p\| is near the truncation), −1.0000033 (1.50), −1.0000000 (1.52, 1.54) | holds |
| 2.3 | [brief] Borel–Padé at real w ∈ [0.3, 2]: exact − resummed = (−p − 2p³ − …)·resummed? | diagonal Padé [M/M] of the Borel transform, M = 18 … 27; Laplace contour on the real axis, at ±0.05 rad, at 0.2 and 0.4 rad | 7 w | contour on the real axis: r/p = −1.0013 (0.3), −0.99985 (0.4), −1.00008 (0.5), −1.00006 (0.7), −0.99992 (1.0), −0.99915 (1.4), −0.99287 (2.0). The deviation at 1.4 and 2 is **+p²**: (r + p)/p² = 0.97 … 1.03 for every M. Contour above the Padé pole near π² + iCl₂ (0.2, 0.4 rad): the O(p) term changes by order 1 | coefficient of p holds; p² term resummation-dependent (F2) |
| 2.4 | [v48 §7] Proposition K: 𝒪(−q) = ½(1+i)J₁A₃(p) + ½(1−i)J₋₁B₁(p), with J by quadrature | 11 x: (0.3, 0.8), (1, 1), (3, 0.5) with \|p\| = 0.84, (4, 1.5), (−2, 0.4), (−0.7, 0.3), (0.7, 0.12) with \|q\| = 0.69, (−1.3, 0.15), (0, 2.5), (0.05, 0.08) with \|q\| = 0.78, (−3.5, 0.9); 30 digits | 11 | 7.2·10⁻³¹ (with A₃ = B₁ = 1 the error is 10⁻¹³ … 1.1) | holds |
| 2.5 | the proof (v48 §7) | read: Proposition J for k = ±1, the 2 × 2 inversion, the determinant identity, the sign patterns | – | correct. The determinant identity holds to 10⁻³³ … 10⁻⁴¹ at \|p\| = 0.9 … 0.97 | holds |
| 2.6 | real q: 𝒪(−q) = Re[(1+i)J₁]/A₁(p) | x = iy, y = 0.15 … 6 (p up to 0.59) | 5 | 3·10⁻³¹ | holds |

### Priority 3: the counts

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 3.1 | [v48 §6] the order of the layers N = 1, 2, 4, 3, 6, 5, 8, 10, 7, 12, D₂,₁, 9, … with own layers (N ≤ 12, duals at N = 2, 4) | exact OE(n), n = 2000 … 12 001 | 8 n | remainder/term − 1 at n = 12 000: Z₄ 0.02, Z₃ 10⁻⁷, Z₆ 0.017, Z₅ −0.04, Z₈ 0.004, Z₇ −0.03, D₂,₁ 0.26, Z₉ 0.32. Each is the relative size of the next layer; after Z₉ the next is the omitted Z₁₄, about e^{−0.012√n} ≈ 0.26 of Z₉, against 0.32 found. For Z₁₀ (close to Z₇) and Z₁₂ (close to D₂,₁) the ratio is not informative, as the brief says | holds |
| 3.2 | v48's layers (`layers.pkl`) against my own fits | every class with N ≤ 12; coefficients j < 40 (N ≤ 2), 30 (N ≤ 4), 12 | 33 | 1.5·10⁻⁷² (q = 1), 1.7·10⁻³² (q = −1), 2·10⁻¹³ (q = i), ≤ 2·10⁻⁹ elsewhere (limited by my fits) | agree |
| 3.3 | [v48 §8] "|OE(n) − sum of 34 terms| < 0.4, so rounding gives OE(n)" | all n from 1000 to 1100; 300 random n ≤ 6000 (seed 5); n = 2000 … 6000 by 250; v48's eight n | 418 | fails at **31** n: 24 (0.53), 1785 (0.57), 2253, 2254, 2433, 2457, 2478, …, 5986 (−0.80). Max per range: [10, 500) 0.53; [500, 1000) 0.40; [1000, 1101) 0.48; [1101, 2000) 0.58; [2000, 3000) 0.62; [3000, 4000) 0.67; [4000, 5000) 0.61; [5000, 6001] 0.80. v48's eight n reproduced (0.0026, −0.0707, …) | **violated** as a general statement (holds at the eight n and on 1000–1100) |
| 3.4 | the remainder at n = 40 000 against the omitted terms | n = 40 000, 40 001 | 2 | 534.6 and −530.1 (v48: 5.3·10²); D₂,₆ about 4·10², Z₃₂ about 1.7·10³, D₂,₇ about 1.4·10² (sizes with constants set to 1) | holds (of that size) |

### Priority 4: closed forms and zeros

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 4.1 | [v48 §3] N = 3: c₀², c₁/c₀ … c₄/c₀ | degree 60, 200 digits, two fits | 5 | 1.3·10⁻⁶¹ against the claims at 60 digits; fits agree to 1.5·10⁻⁶⁷ (c₁/c₀) … 6·10⁻⁵⁷ (c₄/c₀) | holds |
| 4.2 | N = 4: c₀, c₁/c₀ … c₃/c₀ for ±iCl₂/8 (c₃/c₀ not in FMRS) | same | 8 | 3.2·10⁻⁶¹ | holds |
| 4.3 | N = 6, −iCl₂/18: c₀ = e^{πi/4}3^{−1/12}, c₁/c₀ = −5√3 i/72, c₂/c₀ = 101/128, c₃/c₀ = 19480177√3 i/3732480 | same | 4 | 1.7·10⁻⁶¹ | holds |
| 4.4 | [v48 §4] N = 6, +iCl₂/18: c₀ = 0, c₁ = e^{πi/4}3^{1/12}, c₂/c₁ = −439√3 i/72, c₃/c₁ = −642881/3456 | same | 4 | \|c₀\| = 4·10⁻⁸¹ (the second fit 8·10⁻⁷⁷); c₁ 1.1·10⁻⁷⁵; c₂/c₁ 1.7·10⁻⁷⁰; c₃/c₁ 1.6·10⁻⁶⁵ | holds |
| 4.5 | a zero at other roots? | every class of N = 6, 8, 10, 12, 14, 16, 18, 20, 22, 30, both exponentials; degree 30, 100 digits | 60 | only e(1/6) (+), 4·10⁻⁵² at 100 digits. Smallest others: e(1/16)+ 0.031, e(3/22)+ 0.139, e(1/10)− 0.236, e(1/20)− 0.250 | holds (no other zero) |
| 4.6 | [v48 §3] N odd: v = (√5/2)\|c₀\|² over p < N/2: integer sum and product; and the symmetric functions in between | N = 3 … 21 | 10 | all elementary symmetric functions are integers, off by ≤ 1.1·10⁻¹⁰. Sum, product: N = 17: 179, 242659; N = 19: 332, 165871; N = 21: 569, 1677019 (N ≤ 15 as in v48) | holds, and more |

### Priority 5: large orders and the dual terms at q = ±i

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 5.1 | [v48 §5] Stokes constants: c_j S^j/(c₀Γ(j)) → K, Richardson in 1/j, only coefficients on which two fits agree to 10⁻²⁰ | q = 1 (68 agreed coefficients), q = −1 (46), q = i, both exponentials (46) | 4 | 1/π: 3.9·10⁻¹⁴; 1/(2π): 8.3·10⁻¹⁵; 0.0823846607888: 2.4·10⁻¹³; 0.307463739828: 1.9·10⁻¹³ (the closed forms \|c₀^∓\|/(2π\|c₀^±\|) give 0.08238466078878 and 0.3074637398281) | holds |
| 5.2 | [v48 §7] at q = ±i the first dual coefficient ∓i | as 2.1 at N = 4, both exponentials | 44 × 2 | d₁ = −i to 6·10⁻¹⁷; d₂ = 0, d₃ = 2i, …, d₉ as 𝒪(−i·p′) to 9 % | holds (to 6·10⁻¹⁷ instead of 7 %) |
| 5.3 | the pattern 𝒪(ζ̄·e^{−4π²/(N²w)}) at N = 6 and 8 (untested in v48) | as 2.1 at e(1/6), e(1/8), e(3/8), both exponentials | 44 × 6 | d₁ = e(−p/N) to 6·10⁻¹⁷; d₃ = 2ζ̄³ to 7·10⁻¹²; d₅, d₆, d₇ to 3·10⁻⁸, 2·10⁻⁶, 7·10⁻⁵ | holds |

---

## Findings, ordered by how much depends on them

**F1. The selection rule holds for the expansions. For odd N the function also contains a non-principal saddle beyond all orders.**

v48 §2 says: "In every direction |arg w| < π/2 the expansion consists of the principal saddles only." As a statement about the asymptotic expansion it holds:
- the growth scan finds the claimed exponents and nothing larger, on rays up to ±1.5 (1.1);
- every partial sum for 4 | N is one exponential, on both sides (1.2);
- for even N the series fitted on different rays agree to 10⁻²⁴ or better (1.3).

As a statement that nothing else is present it fails for odd N, including q = 1. Near the imaginary axis the direct sum differs from the optimally truncated primary series by far more than the truncation error. The difference is one exponential:
- **Exponent.** E′ = −31π²/(20N²) = E − 8π²/(5N²) (N = 1, 3, 5 to 6–7 digits, N = 7 to 3·10⁻³).
- **Origin.** It is v48's own second saddle x = (3 + √5)/2 on the sheet j = 1 of §5: Φ = −4π²/15 − 3π² gives Φ/2 + π²/12 = −31π²/20 at N = 1.
- **Coefficient.** At q = 1 it is −i on arg w > 0 and +i on arg w < 0, to 2·10⁻⁴ at |w| = 1/40, with a slowly varying correction: 𝒪(e^{−w}) = e^{π²/(20w)}f(w)·(1 ∓ i·e^{−8π²/(5w)}(1 + O(w)) + …). That is a Stokes jump across the real axis: the Borel transform at q = 1 has a singularity at +8π²/5, four times farther than −2π²/5 and on the other side, so the large orders cannot show it. At N = 3, 5, 7 the coefficient has modulus 0.999 … 1.00 and a phase that depends on p and on the side.
- **Size.** Relative to the primary term it is e^{−8π²cos θ/(5N²|w|)}: below 10⁻²⁵ on |arg w| ≤ 1.2 at the |w| v48 used, but 10⁻² at N = 5, |w| = 1/100, arg w = 1.5.

What depends on it: nothing in the counts. E′ is real and negative, so its Bessel transform oscillates without growth, at O(n^{−3/4}). Nothing in the asymptotic expansions either. But the rule should say "to all orders" rather than "only the principal saddles". And the picture of v48 §7, dual terms at even N only, is incomplete: odd N has its counterpart, with nome e^{−8π²/(5N²w)} and a coefficient that changes sign across the real axis, where the even-N factors 𝒪(ζ̄·e^{−4π²/(N²w)}) are seen on both sides with the same coefficients. The other candidate the brief named (E = 0.4935 − 0.168i at N = 3) is absent (1.5).

**F2. The dual factor 𝒪(ζ̄·e^{−4π²/(N²w)}) holds in the w-plane at N = 2, 4, 6, 8. At real w the dual coefficients depend on the resummation.**

The method needs no counts and no Borel sum. On rays arg w ≈ ±1.56 the dual nome has modulus e^{−4π²cos θ/(N²|w|)}. With cos θ ≈ 0.006–0.016 this is between 10⁻⁷ and 0.04, while the primary series truncated at its smallest term is accurate to 10⁻²⁷ (its Borel singularity is at distance 4Cl₂/N², far less than 4π²cos θ/N²). So r = exact/primary − 1 is the dual factor minus 1. A least-squares fit of r by Σd_k p^k over 44 points gives:
- **At q = −1**, on both exponentials: d₁ … d₉ = −1, 0, −2, 0, −2, +1, −3, +1, −3, the coefficients of 𝒪(−p) = 1 − p − 2p³ − 2p⁵ + p⁶ − 3p⁷ + p⁸ − 3p⁹. d₁ is fixed to 6·10⁻¹⁷ and d₆ to 2·10⁻⁶. These are the brief's p⁵, p⁶, p⁷, tested separately and not through the counts.
- **At q = i**: −i, 0, 2i, …, i.e. 𝒪(−i·p′), on both exponentials, with d₁ to 6·10⁻¹⁷. v48 had −0.12 − 1.01i and −0.04 − 1.05i from a fit.
- **At e(1/6), e(1/8), e(3/8)**, which v48 did not test: d_k = OE(k)·ζ̄^k on both exponentials.

So v48's guessed pattern holds at every even N tested.

The test as the brief posed it, at real w, gives a different picture, and the brief's caveat explains why:
- The Borel–Padé sum along the real axis (diagonal Padé of the Borel transform from 58 own coefficients, Laplace integral on [0, ∞)) leaves a difference of −p·(1 − p + …). The coefficient of p is −1 to 10⁻⁴ … 10⁻³, but there is a robust **+p²**: (r + p)/p² = 0.97 … 1.03 at w = 1.4 and 2 for Padé orders 18 … 27.
- The Padé transform has a pole near π² + iCl₂ = 9.87 + 1.01i, the Borel singularity that belongs to the dual term of the other exponential. Moving the Laplace contour above it (0.2 rad) changes the O(p) term by order 1: r/p goes from −0.999 to about −0.03…+0.03.
- So at real w "the factor" is not well defined at O(p): it depends on which side of the singularities at π²T + ikCl₂ (and on the axis at π²T) the primary series is summed.

In the directions where the decomposition is unambiguous, near the imaginary axis, the factor is exactly 𝒪(ζ̄·p_N) through p⁹. That is also the decomposition the counts use, since the transfer integrates e^{(E − π²T)/w} term by term. v48's statement should say in which directions it holds.

**F3. "Rounding gives OE(n)" is not true in general.**

v48 §8 lists eight n ≤ 2001 with |OE(n) − sum| < 0.4 ("so rounding gives OE(n) exactly"), and 0.18 and −0.67 at 6000 and 6001. My evaluation of v48's 34 terms reproduces all of these to the printed digits. Before using the layers I compared them coefficient by coefficient with my own fits, to 10⁻⁷² … 2·10⁻⁹ (3.2).

At 418 other n the difference exceeds ½ at 31 of them, about 7 %:
- below 500 at n = 24 (0.53);
- from n = 1785 on, more often: 0.58 max on [1101, 2000), 0.62 on [2000, 3000), 0.67 on [3000, 4000), 0.80 on [5000, 6001] (n = 5986).

All 101 values from 1000 to 1100 round correctly (max 0.48). The rms grows from 0.21 to 0.35. So the 34-term sum is a good approximation, not an exact formula by rounding. The size of the error is that of the omitted terms (D₂,₆ and Z₃₂ have rates 0.066 and 0.063, so e^{0.065√6000}·n^{−3/4} ≈ 0.25 per term), which is what one expects.

At n = 40 000 the remainder is 534.6, as v48 says, and of the size of the omitted terms.

**F4. The order of the layers and v48's coefficients are confirmed by an independent route.** My own fits, on rays and from direct sums, give the same expansions as `roots.py` to 10⁻⁹ or better at every class with N ≤ 12 (3.2). With my own layers the counts at n = 2000 … 12 001 show each remainder/term − 1 at the size of the following layer through Z₉ (3.1). The sixth roots come before the fifth: at n = 12 000 the remainder before Z₆ is Z₆·(1 + 0.017), the 1.7 % being Z₅ and what follows. Z₁₀ is not separable from Z₇ by this ratio (their rates differ by 0.0008), as the brief warned.

**F5. The closed forms and the integers hold, and the integer pattern is stronger.**
- **Closed forms.** All of v48 §3 and §4 hold to 60 digits: N = 3 to c₄, N = 4 to c₃, N = 6 to c₃ on both exponentials, and the zero c₀⁺ = 0 at e(1/6) to 10⁻⁸¹.
- **No other zero** among 60 constants at even N up to 22 and N = 30. The nearest miss is e(1/16) with |c₀⁺| = 0.031 and |c₁/c₀| = 270, which is also why the growth fits there showed a ≈ 0.1 at coarse |w| (1.1).
- **The integers.** For odd N ≤ 21 all elementary symmetric functions of v(ζ) = (√5/2)|c₀(ζ)|² are integers, for instance N = 17: (179, 4720, 52848, 303010, 919525, 1411402, 995784, 242659). So the v(ζ) are the roots of a monic integer polynomial: algebraic integers, as v48 suspected from the sum and product.

**F6. Large orders.** v48's four Stokes constants are reproduced from my own coefficients to 10⁻¹³ … 10⁻¹⁵, using only coefficients on which two independent fits agree to 10⁻²⁰. The two at q = i equal |c₀^∓|/(2π|c₀^±|) of the closed forms to all 12 printed digits.

**Three errors of my own** were caught on the way and are fixed; they are listed in `psi_star/stress5/README.md`:
- a precision estimate that was too low when the loss exceeded 30 digits (a spurious floor at 10⁻⁷⁵ in the partial sums);
- an exponent evaluated at 15 digits (a residual 2·10⁻⁸|p| that looked like a w-dependent dual coefficient);
- claimed values built at 15 digits.

None of them is in the final numbers.

---

## Not tested

- **The roots of order N ≥ 9 for the odd-N term of F1.** Its exponent is confirmed at N = 1, 3, 5 (and N = 7 to 3·10⁻³); at N = 9 the windows I used are too coarse (2N|w| not small). Its coefficient was not identified in closed form beyond ∓i at q = 1.
- **Whether the odd-N term has a dual series like 𝒪(·)** (only its first coefficient was seen), and its effect on the counts beyond the argument that it does not grow.
- **The dual series at N ≥ 10**, and N = 6, 8 beyond p⁹.
- **The counts with my own layers beyond N = 12.** The rounding test uses v48's layers for N = 13 … 30, after the comparison 3.2 for N ≤ 12.
- **A derivation** of the selection rule, of the dual factor, or of the odd-N term; everything here is numerical.
- **Lateral Borel sums at real w in a form that settles the p² term.** The Padé transform does not resolve the singularities near π²T, so the real-w test (2.3) shows the ambiguity but cannot fix a convention.
