# Mock theta search: addendum v50 (the integrality test of the Habiro ring for the saddle series of the project)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the test left open in `docs/related-arithmetic.md` §3.3. It needed saddle series to about 20 orders with exact coefficients; the expansion routine of v48 gives them to any order. Scripts and output are in `psi_star/v50/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v50/check_v50.py`; a spot check of §2). The saddle series of R₀ and R₁ were computed with v45's `formal.py`, exact arithmetic over ℚ(√−3), a different code from `roots.py` with ball arithmetic and rational reconstruction used here. To order 16 in u = q − 1: f itself has every prime up to 17 in its denominators, f(h)f(−h) only 3, and f(h)f(−h) = 1 − ((1 ± √−3)/27)u² + ((1 ± √−3)/27)u³ + (5(1 ± √−3)/243)u⁴ + … for R₀ and R₁, as in §2. The first coefficients differ from §2 by a rational constant (a₁ = −1/12 + √−3/54 against −1/24 + √−3/54 for R₀), i.e. by the elementary factor e^{ch}, which cancels in f(h)f(−h). Control: at the Rogers–Ramanujan saddle the series is e^{−h/60} and f(h)f(−h) = 1. The remark of §4 also holds in v45's exact series at q = 1: to w²⁰ the coefficient of wᵏ is rational for k even and a rational multiple of √5 for k odd, so S^σ(w) = S(−w). Not checked here: the figure-eight knot, G(i), G(ir), the golden saddle, the traces of §3.

Labels: **verified** (exact rational arithmetic to a stated order; no proof), **literature (not read here)**: the prediction of Garoufalidis–Scholze–Wheeler–Zagier, *The Habiro ring of a number field* (arXiv:2412.04241), as reported in `docs/related-arithmetic.md` §3 by the other instance, which read the paper. I could not open the paper in this session, so the precise form of their statement is taken from that report. One formula for the figure-eight knot is **from memory** and marked so.

---

## 0. Summary

1. **The prediction.** For the perturbative series f(h) = 1 + a₁h + a₂h² + … at a saddle of a Nahm sum, the coefficients lie in a number field and their denominators grow factorially. The symmetrisation f(h)·f(−h), written in u = q − 1 with q = e^{−h}, should have coefficients that are integral away from finitely many primes. For the figure-eight knot the product is in ℤ[1/3][[u]].
2. **The test passes for every saddle series of the project that I tried (verified to order 30).**
   - R₀, R₁ (the Nahm sums behind ψ₁\*, ψ₀\*): f(h)f(−h) has denominators that are powers of 3 only. For f itself every prime up to 31 occurs.
   - G(i), G(ir) (the sums of the sign twist at y = −q^{1/2}, and of 𝒪(−q), v40–v48): powers of 2 and 3 only.
   - G(1) = 𝒪(q) at the golden saddle: f itself is already integral away from 2, 3, 5.
3. **Over fields of higher degree (verified to order 16, by traces).** For Σ sᵏq^{k²}/(q;q)_k with s a primitive root of unity of order N = 2, 3, 4, 6, 5, 8, 12, the trace of f(h)f(−h) over all saddles has denominators only at the primes 3; 13; 17; 3, 7; 5, 41; 257; 241. These are the primes dividing the norm of 1 + 4s, the discriminant of the saddle equation sx² + x − 1 = 0. The traces of f and of f² have every prime up to 17.
4. **The pipeline is validated on the figure-eight knot:** it reproduces 11/(72√−3) and 697/(2(72√−3)²) and gives f(h)f(−h) = 1 − u²/27 + u³/27 − 4u⁴/243 − …, powers of 3 only, to order 30.
5. **A remark for v49.** At q = 1 the series at the second saddle is the first one at −w: S^σ(w) = S(−w). So the second state integral of Proposition K′ is asymptotically the first one continued to −w, that is, to q → 1/q.

What this is: a numerical confirmation, in a case their theorems may or may not cover as stated (half-integral A, a phase, the base q²), that the saddle series of the family have the arithmetic of the Habiro ring. What it is not: a test of the full structure (the series at all roots of unity and their gluing), see §5.

---

## 1. The test

**The series.** For Σ_k sᵏQ^{Ak²/2 + Bk}/(Q;Q)_k-type sums (and the figure-eight sum with (Q;Q)_k²), Q = e^{−h}, `roots.series` of v48 gives the Laplace expansion at a saddle x₀: (prefactor)·e^{Φ₀/h}·(1 + a₁h + a₂h² + …). Here f(h) = 1 + a₁h + … is that series, including the elementary factor e^{ch} that comes with it. In f(h)·f(−h) the exponential and the elementary factor cancel.

**Exact coefficients.** The a_j lie in ℚ(√−3) (tetrahedron saddles) or ℚ(√5) (golden saddles). They are computed in ball arithmetic at 6000 bits and reconstructed as rational numbers by continued fractions from 1200 digits. For ℚ(√−3) the two coordinates are the real part and the imaginary part over √3. For ℚ(√5) they come from the series at the two conjugate saddles. The denominators of a₃₀ have 81 to 114 digits, far below the 595 digits at which the reconstruction would stop being unique.

**The re-expansion.** h = −log(1 + u), in exact rational arithmetic. Then the primes below 400 in the denominators are listed; in every case below they account for the whole denominator.

**Why it discriminates.** For each series the same analysis is applied to f itself, to f(h)·f̄(−h) and (in §3) to the traces of f and f²: there every prime up to the order occurs.

---

## 2. Results at order 30 (verified; `h1_habiro.py`)

Primes in the denominators of the coefficients in u = q − 1:

| series | saddle | a₁ | f | f(h)f(−h) | f(h)·f̄(h) | f(h)·f̄(−h) |
|---|---|---|---|---|---|---|
| figure-eight knot, Σ(−1)ᵏq^{k(k+1)/2}/(q;q)_k² | e^{πi/3} | 1/12 + (11/216)√−3 | 2, …, 31 | 3 | 2, 3 | 2, …, 31 |
| R₀ = Σ(−1)ᵏq^{k²}/(q;q)_k | e^{πi/3} | −1/24 + (1/54)√−3 | 2, …, 31 | 3 | 2, 3 | 2, …, 31 |
| R₁ = Σ(−1)ᵏq^{k²+k}/(q;q)_k | e^{πi/3} | 7/24 + (1/54)√−3 | 2, …, 31 | 3 | 2, 3 | 2, …, 31 |
| G(i) = Σ iᵐr^{m(m+1)/2}/(r²;r²)_m | e^{−πi/3} | 1/24 − (17/432)√−3 | 2, …, 31 | 2, 3 | 2, 3 | 2, …, 31 |
| G(ir) = Σ iᵐr^{m(m+3)/2}/(r²;r²)_m | e^{−πi/3} | −1/24 + (19/432)√−3 | 2, …, 31 | 2, 3 | 2, 3 | 2, …, 31 |
| G(1) = 𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m | (3 − √5)/2 | 1/24 − (1/80)√5 | 2, 3, 5 | 2, 5 | 2, 3, 5 | 2, 5 |
| control: Σ q^{k²}/(q;q)_k (Rogers–Ramanujan) | (√5 − 1)/2 | 1/40 | 2, 5 | none | 2, 5 | none |

("2, …, 31" means every prime from 2 to 31. f̄ is the series at the complex conjugate saddle, or at the Galois conjugate saddle for ℚ(√5). For G the variable is Q = r², so u = r² − 1.)

- **R₀, R₁.** f(h)f(−h) = 1 − ((1 ± √−3)/27)·u² + ((1 ± √−3)/27)·u³ + (5(1 ± √−3)/243)·u⁴ − …, in ℤ[√−3][1/3]. This is the prediction of §3.3 of `related-arithmetic.md` for ψ₁\*, with ℤ[1/3] as for the figure-eight knot.
- **The figure-eight knot.** After removing the elementary factor e^{h/12}, the first two coefficients are −11/(72√−3) and 697/(2(72√−3)²). Up to the sign of h (or the choice between the two conjugate saddles) these are the known first coefficients 11/(72√−3), 697/(2(72√−3)²) of the series of the figure-eight knot (**from memory**; the reconstruction returns these rationals exactly). f(h)f(−h) = 1 − u²/27 + u³/27 − 4u⁴/243 − u⁵/243 − 25u⁶/19683 + ….
- **f·f̄ at the same h** is also integral away from 6. That is the product over the two Galois-conjugate saddles; their classes in the Bloch group add to zero.
- **The golden saddle.** There f itself is integral away from 30. The class of the golden saddle is torsion (`related-arithmetic.md` §1), which is the case where the report says a power of the series itself lies in the ring.
- **The control.** The Rogers–Ramanujan sum is modular, its series is e^{h/40}, and f(h)f(−h) = 1.

---

## 3. Phases of order N, by traces (verified to order 16; `h2_trace.py`)

For f_s(q) = Σ sᵏq^{k²}/(q;q)_k with s a primitive N-th root of unity the saddles are the roots of sx² + x − 1 = 0, in a field of degree 2φ(N). Summing f(h)f(−h) over all saddles and all primitive s gives a series with rational coefficients, the trace. If f(h)f(−h) is integral away from a finite set of primes, so is its trace.

| N | field (polynomial of x) | discriminant | primes in the trace of f(h)f(−h) | controls (traces of f, f²) |
|---|---|---|---|---|
| 2 | x² − x + 1 | −3 | 3 | 2, …, 17 |
| 3 | x⁴ − x³ + 2x² − 2x + 1 | 3²·13 | 13 | 2, …, 17 |
| 4 | x⁴ + x² − 2x + 1 | 2⁴·17 | 17 | 2, …, 17 |
| 6 | x⁴ + x³ − 2x + 1 | 3³·7 | 3, 7 | 2, …, 17 |
| 5 | degree 8 | 5⁷·41 | 5, 41 | 2, …, 17 and 41 |
| 8 | degree 8 | 2¹⁶·257 | 257 | 2, …, 17 and 257 |
| 12 | degree 8 | 2⁸·3⁴·241 | 241 | 2, …, 17 and 241 |

- The primes are those dividing the norm of 1 + 4s: 3; 13; 17; 21 = 3·7; 205 = 5·41; 257; 241. 1 + 4s is the discriminant of the saddle equation, so these are the primes at which two saddles meet.
- N = 3, 4, 6 are the quartic fields of `related-arithmetic.md` §1 (discriminants 117, 272, 189), which belong to the family at z = e^{2πi/3}, i, e^{2πi/6}. The sums tested here are the rank-one Nahm sums with that saddle equation, not the family's own series at those z; I did not set up the family's series there.

---

## 4. A remark for v49: the second saddle is the first one at −w

In v49 §2 the series at the second saddle x = (3 + √5)/2 was found to be S^σ, the series S with √5 → −√5, and S^σ has coefficients (−1)ʲd_j. So

  S^σ(w) = S(−w)

as formal series (40 coefficients, 6·10⁻⁶⁰; proved for all coefficients in v213, Corollary 76, together with the same statement for the complex conjugate series at q = −1). Hence the asymptotic statements of v49 §3 read

  J₀(w) ~ c₀·e^{π²/(20w)}·S(w),  J₂(w) ~ c₀·e^{π²/(20·(−w))}·S(−w):

the second state integral is, to all orders, the first one with w → −w, that is q → 1/q. This fits the observation of the other instance (from Bringmann–Folsom–Rhoades, `related-dual-false-theta.md`) that 𝒪(1/q) = G(−1; q) term by term, and the second line of Proposition K′, which expresses G(−1; q) by the same two integrals. In the table of §2 it is the reason why, for the golden saddle, f(h)f(−h) and the norm f·f̄ are both rational.

---

## 5. What is not tested

- **The full Habiro structure.** An element of the Habiro ring is a collection of series at all roots of unity, compatible under Frobenius. Only q = 1 is tested here. The expansions of v48 at roots of unity ζ would be the material for the rest. The integers of v48 §3 (for odd N the numbers (√5/2)|c₀(ζ)|² are algebraic integers; round 5: all symmetric functions up to N = 21) look like part of this, and I did not try to derive them from it.
- **Whether the theorems of the paper cover these sums as stated** (A = ½ with the base q², phases). The test does not depend on that.
- **The family 𝔉 at general z.** `related-arithmetic.md` §3.1 notes that in the z-direction there is no Nahm equation. The series tested here are the Nahm parts (R₀, R₁, G) that appear in the laws of the family, not 𝔉 itself.
- **Order.** 30 (§2) and 16 (§3). Higher orders are a matter of run time.

---

## 6. Scripts (`psi_star/v50/`)

- `habiro_lib.py`: saddle series, rational reconstruction, series over ℚ(√d), re-expansion in u, primes in denominators.
- `h1_habiro.py`: §2. `h2_trace.py`: §3.
- `run_log.txt`: complete output. `README.md`: how to run.
