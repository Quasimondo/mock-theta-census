# Mock theta search: addendum v226 (the odd-even partitions: the dual factor at q = −1 resolved numerically: the two functions G(±i; q) carry the even and the odd terms of 𝒪(−p); two combinations of them with series in the dual nome are the Borel sums of the two saddle series; so the state integrals of Proposition K are single Borel-summed saddles on one side of the real axis, the leading exponential carries 𝒪(−p) and the other one A₃(p))

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v225.md`. Task: a way into the question why the expansion of 𝒪 at q = −1 is multiplied by 𝒪(−p) (v48 §7, v49 §8 item 1; question 3 of the note): first the factor for G(i; q) and G(−i; q) one at a time, then the coefficients of the second exponential, with the Borel sums themselves.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v226/check_v226.py`; own code: G(±i; q) summed directly in Arb balls at up to 9849 bits, the β_j from my own `recipe_ball` of `psi_star/v214/check_v214.py`, e₁, o₁, e₂, o₂ from their definitions; nothing from `stokes.py` or `large_orders.py`). **Observation M93** at six of the 21 points (|τ| = 1/40, 1/50; log|p| = −9.2, −4.6, −3.2): |F_i − e₁(p)| = 1.0 to 1.1·10⁻¹⁸ and 4.1 to 4.4·10⁻²³, |F_{−i} + o₁(p)| = 2.3·10⁻¹⁸ and 9.1 to 9.3·10⁻²³, as in the table, 7 to 18 times the last term, independent of p. My J* is the index of the smallest term (41, 51; the sum stops before it); the table's 42, 52 seem to count that term; the size of the last term (1.5·10⁻¹⁹, 5.1·10⁻²⁴) agrees. |τ| = 1/60 was not computed (it needs β_j beyond j = 60). The candidates of §1 at |p| = 0.04: |F_i − 𝒪(−p)| = 0.041, |F_i − e₂| = 6.77·10⁻⁵ = |p|³, |F_{−i} + o₂| = 0.040 and 0.042. §2 (a) and (c) hold at the six points to the same accuracy; (b) and (d) are algebra and were read. The least-squares fit of §1 was not repeated. **Observation M94** (checked the same day, after it was added; same script): (a) at the six points and at log|p| = −2.5, K₋ = o₁G(i) + e₁G(−i) equals the cut 𝔖₋ to 7.3·10⁻²⁰ and 2.6·10⁻²⁴, half the last term, while |K₋/G(i; q)| is 2.3·10⁻¹⁸ and 9.1·10⁻²³; |K₋/𝔖₋ − A₁𝒪(−p)| ≈ |p|²; K₊ = 𝔖₊ to 1.1·10⁻¹⁸ and 4.4·10⁻²³. (b) Against my own Padé–Borel sums (Padé [29/29] and [26/26] from my β_j, j ≤ 60, rays 35°, 45°, 55°) at four points of the table (|τ| = 0.1 at 60°, 0.15 at 80°, 0.2 at 85°, 0.3 at 87°): |K₋/𝔖^B₋ − 1| = 7·10⁻³⁹ to 1.3·10⁻²⁵ and |K₊/𝔖^B₊ − 1| = 2·10⁻²⁷ to 8·10⁻¹⁴, each within the spread of my sums, which is larger than in the text because I have 60 coefficients, not 110; the coefficient |(K₊ − 𝔖^B₊)/K₋| is 1.3·10⁻²³ to 2.6·10⁻¹² (text: below 2·10⁻¹³ with the longer series). (c) At |τ| = 1/30 (30°, 45°) and 1/40 (45°): |(G(i) − 𝔖₊)/𝔖₋| = 1.7·10⁻⁸, 1.2·10⁻⁵, 5.4·10⁻⁷ and G(−i)/𝔖₋ = 1 to 2.5·10⁻¹⁵, 2.3·10⁻¹⁵, 7.9·10⁻²⁰, as in the text. §3: e₁e₂ − o₁o₂ = 1 at all points of (a) (to 10⁻⁸⁸); the algebra of §3 (a) to (d) was read; no gap. No slips of mine.

Labels: **numerical** (computed at the stated points with the stated precision; no proof), **derivation** (follows by algebra from the statements named), **proved** (in the addendum named), **heuristic**.

Notation. G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m, q = e^{−τ}; 𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q); G(±i; e^{−τ}) is the function g_{±i}(τ) of v189 to v225. The dual nome is p = e^{−π²/τ}. V = Cl₂(π/3), β_j the coefficients of the series at q = −1. The two formal series are

    S₊ = (2/√3)^{1/2}·e^{iV/(2τ)}·Σ_j β_jτ^j,        S₋ = (2/√3)^{1/2}·e^{−iV/(2τ)}·Σ_j conj(β_j)·τ^j;

𝔖_±(τ) denotes such a series cut at its smallest term (J* ≈ V/|τ| terms; relative error of the order e^{−V/|τ|}), and 𝔖^B_±(τ) its Borel sum: (2/√3)^{1/2}e^{±iV/(2τ)}·τ^{−1}∫₀^{∞e^{iψ}} e^{−ξ/τ}B_±(ξ)dξ with B₊(ξ) = Σ β_jξ^j/j!, continued along the ray (here: for arg τ between 60° and 87°, along rays ψ = 35°, 45°, 55°, which give the same values). The "upper directions" are those of τ near the positive imaginary axis, more generally 0 < arg τ < π/2 away from the real axis; the "lower" ones their mirror images. The series in the dual nome:

    e₁(p), o₁(p): the parts with even and with odd n of G(i; p) = Σ_n iⁿp^{n(n+1)/2}/(p²; p²)_n:    e₁ = 1 − p³ − p⁵ − 2p⁷ − …,    o₁ = i·(p + p³ + p⁵ − p⁶ + …),
    e₂(p), o₂(p): the same for G(ip; p) = Σ_n iⁿp^{n(n+3)/2}/(p²; p²)_n:    e₂ = 1 − p⁵ − p⁷ − …,    o₂ = i·(p² + p⁴ + p⁶ + …),
    B₁ = e₁ + i·o₁ = 𝒪(−p) = 1 − p − 2p³ − …,    A₁ = e₁ − i·o₁,    A₃ = e₂ − i·o₂ = 1 + p² + p⁴ − p⁵ + …,    e₁e₂ − o₁o₂ = 1  (Theorem 31 of v41),

and the matrix W(p) = [[e₁, −o₁], [−o₂, e₂]] of Proposition J of v43: (J₁, J₋₁)ᵀ = W(p)·(G(i; q), G(−i; q))ᵀ for its two state integrals. (These are the series of the proof of Proposition K of v48; there q = e^{πix}, p = e^{−πi/x}, which is p = e^{−π²/τ} for q = e^{−τ}.) Two combinations are used throughout:

    K₊(τ) = e₂(p)·G(i; q) + o₂(p)·G(−i; q),        K₋(τ) = o₁(p)·G(i; q) + e₁(p)·G(−i; q)        (K₊(τ) = conj J₋₁(τ̄),  K₋(τ) = conj J₁(τ̄)).

---

## 0. Summary

1. **Observation M93 (the dual factor, one function at a time; numerical: 21 points, errors 10⁻¹⁸ to 10⁻²⁷; §1).** On rays arg τ = θ with 1.547 ≤ θ ≤ 1.566, |τ| = 1/40, 1/50, 1/60, |p| from 10⁻⁴ to 0.04: G(i; q) = e₁(p)·𝔖₊(τ)·(1 + ε) and G(−i; q) = −o₁(p)·𝔖₊(τ) + ε′·𝔖₊(τ), with |ε|, |ε′| at most 20 times the relative size of the last term of the series, independent of p. So G(i; q) carries only the terms with even n of 𝒪(−p), and G(−i; q) those with odd n.
2. **Observation M94 (the two Borel sums; numerical; §2).** In the upper directions

       K₊(τ) = 𝔖^B₊(τ),        K₋(τ) = 𝔖^B₋(τ).

   Tested: (a) K₋ against the cut series 𝔖₋ at 12 points near the imaginary axis (|τ| = 1/40, 1/50, |p| from 10⁻⁴ to 0.082): equal to 7·10⁻²⁰ and 3·10⁻²⁴, half the last term of the series, although K₋ is smaller than each of its two terms by the factor e^{−V/|τ|} ≈ 10⁻¹⁸, 10⁻²²; (b) K₊ and K₋ against Padé–Borel sums at 9 points with |τ| = 0.1 to 0.3, arg τ = 60° to 87° (|p| up to 0.18, |𝔖₋/𝔖₊| up to 0.03): K₊/𝔖^B₊ − 1 between 5·10⁻³⁴ and 6·10⁻¹⁵, K₋/𝔖^B₋ − 1 between 3·10⁻⁵² and 6·10⁻³³, in each case within the accuracy of the sums; the coefficient of 𝔖₋ in K₊ − 𝔖^B₊ is below 2·10⁻¹³.
3. **The complete expansion (derivations, given Observation M94 and e₁e₂ − o₁o₂ = 1; §3).** In the upper directions

       (G(i; q), G(−i; q))ᵀ = W(p)ᵀ·(𝔖^B₊, 𝔖^B₋)ᵀ:    G(i; q) = e₁𝔖^B₊ − o₂𝔖^B₋,    G(−i; q) = −o₁𝔖^B₊ + e₂𝔖^B₋,
       𝒪(−q) = ½(1 + i)·𝒪(−p)·𝔖^B₊(τ) + ½(1 − i)·A₃(p)·𝔖^B₋(τ).

   Its first column is Observation M93. In the lower directions, by complex conjugation, 𝒪(−q) = ½(1 + i)·A₃(p)·𝔖^B₊ + ½(1 − i)·𝒪(−p)·𝔖^B₋, which is Proposition K of v48 with J₁ = 𝔖^B₊ and J₋₁ = 𝔖^B₋: **below the real axis the two state integrals of Proposition K are the Borel sums of the two saddle series**. Above it, (J₁, J₋₁)ᵀ = W·Wᵀ·(𝔖^B₊, 𝔖^B₋)ᵀ: the passage across the real axis multiplies the pair of Borel sums by the symmetric matrix W(p)W(p)ᵀ of series in the dual nome.
4. **What this answers.** "The factor 𝒪(−p) on both exponentials" (v48 §7, round 5 of the stress test) is one statement seen from two sides: in each half-plane the leading exponential carries 𝒪(−p) and the other one carries A₃(p) = 1 + p² + …, which could not be seen before because it has the size of the error of the cut series. And q = −1 does not differ from q = 1 in kind (v49 §8 item 1): the state integrals are single saddles here too, but only on one side of the real axis; v48 looked at them on the other side and on the real axis, where J₁ = A₁(p)·𝒪(−p)·𝔖₊ − …. With Proposition K (proved), the whole law of the dual factor at q = −1 follows from the one statement of Observation M94.
5. **What is not proved.** Observations M93 and M94 as stated. (v227 proves the half of M94 about K₋ to the leading order, uniformly up to the imaginary axis: Theorem 237; and M93 in the form of ratios: Corollary 92. v228 proves that K₊ has the series S₊ as its asymptotic expansion to all orders, uniformly up to the imaginary axis: Theorem 238; with it the formulas of item 3 hold as asymptotic statements, which is the dual factor law: Corollary 93. That K_± are Borel sums exactly remains an observation.) M94 is a statement of a standard kind (a state integral is the Borel sum of its saddle series in a half-plane); the tools would be those of v218 and v225 with the Laplace integral taken to infinity. The directions between about ±6° around the real axis, where the Borel transforms have singularities, are not examined. What the terms with A₃(p) contribute to the counts OE(n) is not examined.

---

## 1. The measurement

**Observation M93 (numerical: `psi_star/v226/stokes.py`).** At the 21 points τ = |τ|e^{iθ} with |τ| ∈ {1/40, 1/50, 1/60} and θ chosen so that log|p| ∈ {−9.2, −8.1, −6.9, −5.8, −4.6, −3.9, −3.2}, with F_i = G(i; q)/𝔖₊(τ) and F_{−i} = G(−i; q)/𝔖₊(τ):

| 1/\|τ\| | J* | last term (relative) | \|F_i − e₁(p)\| | \|F_{−i} + o₁(p)\| |
|---|---|---|---|---|
| 40 | 42 | 1.5·10⁻¹⁹ | 1.0·10⁻¹⁸ to 1.1·10⁻¹⁸ | 2.3·10⁻¹⁸ |
| 50 | 52 | 5.1·10⁻²⁴ | 4.1·10⁻²³ to 4.4·10⁻²³ | 9.1·10⁻²³ to 9.3·10⁻²³ |
| 60 | 62 | 1.8·10⁻²⁸ | 1.6·10⁻²⁷ to 1.7·10⁻²⁷ | 3.6·10⁻²⁷ |

for all seven values of |p| in each row (the differences do not depend on p; |F_i − 1| runs from 10⁻¹² to 6.8·10⁻⁵ and |F_{−i}| from 10⁻⁴ to 0.041). The functions G(±i; q) are summed directly (up to 13 000 bits and 20 000 terms; ball arithmetic, radii below 10⁻⁴⁰), the β_j are exact (the engine of v214), e₁ and o₁ are summed to p⁶⁰.

*Without the candidates:* a least-squares fit of the coefficients of p¹, …, p⁷ to the 21 values gives 0, 0, −1, 0, −1, 0, −2 for F_i − 1 and −i, 0, −i, 0, −i, i, −i for F_{−i} (errors below 10⁻⁴ for the first five, 10⁻³ for the sixth, 0.03 for the seventh). *Other candidates:* at |p| = 0.04, F_i differs from 𝒪(−p) by 0.041 and from e₂(p) (the even part of G(ip; p)) by 6.8·10⁻⁵ = |p|³; F_{−i} differs from −o₂(p) by 0.040.

The size of the differences, about 7 and 15 times the last term, is what the cut of the series and the other exponential leave; it says nothing about their coefficients.

---

## 2. The two Borel sums

**Observation M94 (numerical: `psi_star/v226/borel.py`).** In the upper directions K₊(τ) = 𝔖^B₊(τ) and K₋(τ) = 𝔖^B₋(τ).

*(a) K₋ against the cut series (part A; ball arithmetic).* At |τ| = 1/40 and 1/50, arg τ chosen so that log|p| ∈ {−9.2, −6.9, −4.6, −3.9, −3.2, −2.5}:

| 1/\|τ\| | last term (relative) | \|K₋/𝔖₋ − 1\| | \|K₋/𝔖₋ − A₁(p)𝒪(−p)\| | \|K₊/𝔖₊ − 1\| | \|K₋/G(i; q)\| |
|---|---|---|---|---|---|
| 40 | 1.5·10⁻¹⁹ | 7.3·10⁻²⁰ (all six p) | 1.0·10⁻⁸ to 7.3·10⁻³ (≈ \|p\|²) | 1.0·10⁻¹⁸ to 1.1·10⁻¹⁸ | 2.3·10⁻¹⁸ |
| 50 | 5.1·10⁻²⁴ | 2.6·10⁻²⁴ (all six p) | 1.0·10⁻⁸ to 5.7·10⁻³ | 4.1·10⁻²³ to 4.4·10⁻²³ | 9.1·10⁻²³ |

The last column shows the cancellation: K₋ is 10⁻¹⁸ to 10⁻²² times its two terms, and still equals 𝔖₋ to half its last term. So the parts of G(i; q) and G(−i; q) with the leading exponential are in the ratio e₁ : −o₁ to a relative accuracy of about e^{−2V/|τ|} (10⁻³⁷, 10⁻⁴⁶), far beyond what Observation M93 could show.

*(b) Both against Borel sums (part B; mpmath, 60 digits).* The Borel transforms B_± are replaced by their Padé approximants [40/40], [50/50], [55/55] from the exact β_j, j ≤ 110, and the Laplace integrals are taken along ψ = 35°, 45°, 55°; the "spread" is the largest relative difference among these sums.

| \|τ\| | arg τ | \|p\| | \|𝔖₋/𝔖₊\| | spread (𝔖^B₊; 𝔖^B₋) | \|K₊/𝔖^B₊ − 1\| | \|(K₊ − 𝔖^B₊)/K₋\| | \|K₋/𝔖^B₋ − 1\| |
|---|---|---|---|---|---|---|---|
| 0.10 | 60° | 3.7·10⁻²² | 1.5·10⁻⁴ | 9·10⁻³⁰; 2·10⁻⁵⁰ | 4.8·10⁻³⁴ | 3.2·10⁻³⁰ | 2.6·10⁻⁵² |
| 0.10 | 80° | 3.6·10⁻⁸ | 4.4·10⁻⁵ | 8·10⁻²⁶; 3·10⁻⁵¹ | 1.2·10⁻²⁹ | 2.7·10⁻²⁵ | 6.3·10⁻⁵³ |
| 0.15 | 80° | 1.1·10⁻⁵ | 1.2·10⁻³ | 5·10⁻²¹; 2·10⁻⁴³ | 9.9·10⁻²⁴ | 8.1·10⁻²¹ | 2.1·10⁻⁴⁴ |
| 0.15 | 85° | 3.2·10⁻³ | 1.1·10⁻³ | 4·10⁻²⁰; 1·10⁻⁴³ | 8.3·10⁻²³ | 7.3·10⁻²⁰ | 2.3·10⁻⁴⁴ |
| 0.20 | 80° | 1.9·10⁻⁴ | 6.4·10⁻³ | 5·10⁻¹⁸; 2·10⁻³⁸ | 4.5·10⁻²⁰ | 7.0·10⁻¹⁸ | 3.5·10⁻³⁹ |
| 0.20 | 85° | 0.0136 | 6.0·10⁻³ | 3·10⁻¹⁷; 2·10⁻³⁸ | 2.5·10⁻¹⁹ | 4.2·10⁻¹⁷ | 3.8·10⁻³⁹ |
| 0.20 | 87° | 0.0756 | 5.9·10⁻³ | 5·10⁻¹⁷; 2·10⁻³⁸ | 5.1·10⁻¹⁹ | 8.6·10⁻¹⁷ | 4.0·10⁻³⁹ |
| 0.30 | 85° | 0.0569 | 0.0315 | 9·10⁻¹⁴; 2·10⁻³² | 3.7·10⁻¹⁵ | 1.2·10⁻¹³ | 6.2·10⁻³³ |
| 0.30 | 87° | 0.179 | 0.0312 | 2·10⁻¹³; 2·10⁻³² | 6.3·10⁻¹⁵ | 2.0·10⁻¹³ | 6.2·10⁻³³ |

The seventh column is the coefficient that a multiple of 𝔖₋ in K₊ − 𝔖^B₊ would have; it is zero to the accuracy of the sums, at points where p is as large as 0.18. (The sums of S₋ are far more accurate than those of S₊, because the Borel transform of S₋ has its nearest singularity at −iV, on the other side.)

*(c) The order p⁰ at moderate directions (part C).* At |τ| = 1/30, arg τ = 30° and 45°, and |τ| = 1/40, arg τ = 45°, where p is negligible and |𝔖₋/𝔖₊| = 2·10⁻⁷, 4·10⁻¹⁰, 3·10⁻¹³ is far above the last term of the series (4·10⁻¹⁵, 10⁻¹⁹): (G(i; q) − 𝔖₊)/𝔖₋ = 10⁻⁸, 10⁻⁵, 10⁻⁷ in modulus (zero within the error of 𝔖₊), and G(−i; q)/𝔖₋ = 1 to 10⁻¹⁵. So in G(i; q) the second exponential has no term of the order p⁰.

---

## 3. What follows

All of this is algebra on Observations M93 and M94 (with the proved identities e₁e₂ − o₁o₂ = 1 of v41 and Propositions J, K of v43, v48) and holds in their directions, with their accuracy.

(a) *The complete expansion.* (K₊, K₋)ᵀ = [[e₂, o₂], [o₁, e₁]]·(G(i; q), G(−i; q))ᵀ, and the matrix has the determinant e₁e₂ − o₁o₂ = 1 and the inverse [[e₁, −o₂], [−o₁, e₂]] = W(p)ᵀ. With M94:

    G(i; q) = e₁(p)·𝔖^B₊ − o₂(p)·𝔖^B₋,        G(−i; q) = −o₁(p)·𝔖^B₊ + e₂(p)·𝔖^B₋        (upper directions).

The first column is Observation M93. The second says: in G(i; q) the other exponential begins with −i·p², in G(−i; q) it carries 1 − p⁵ − ….

(b) *The sum.* 𝒪(−q) = ½(1 + i)G(i; q) + ½(1 − i)G(−i; q) = ½(1 + i)(e₁ + i·o₁)·𝔖^B₊ + ½(1 − i)(e₂ − i·o₂)·𝔖^B₋ = ½(1 + i)·𝒪(−p)·𝔖^B₊ + ½(1 − i)·A₃(p)·𝔖^B₋. The first term is the statement of v48 §7 as measured by round 5 (through p⁹); the second is new.

(c) *The lower directions.* G(−i; e^{−τ}) = conj G(i; e^{−τ̄}), p(τ̄) = conj p(τ); e₁, e₂ have real and o₁, o₂ imaginary coefficients; conj 𝔖^B₊(τ̄) is the Borel sum of S₋ at τ and conversely. So for τ in the lower directions K₋(τ̄) = 𝔖^B₋(τ̄) becomes J₁(τ) = e₁G(i; q) − o₁G(−i; q) = 𝔖^B₊(τ), and K₊(τ̄) = 𝔖^B₊(τ̄) becomes J₋₁(τ) = e₂G(−i; q) − o₂G(i; q) = 𝔖^B₋(τ). **Below the real axis the two state integrals of Proposition J are the Borel sums of the two series**, and Proposition K of v48, 𝒪(−q) = ½(1 + i)·J₁·A₃(p) + ½(1 − i)·J₋₁·𝒪(−p), is the complete expansion there: the leading exponential (now e^{−iV/(2τ)}) carries 𝒪(−p), the other one A₃(p).

(d) *Across the real axis.* The identities of Proposition J hold for all τ with Re τ > 0. In the upper directions (J₁, J₋₁)ᵀ = W·(G(i), G(−i))ᵀ = W(p)W(p)ᵀ·(𝔖^B₊, 𝔖^B₋)ᵀ with

    W·Wᵀ = [[e₁² + o₁², −(e₁o₂ + o₁e₂)], [−(e₁o₂ + o₁e₂), e₂² + o₂²]],    e₁² + o₁² = A₁(p)·𝒪(−p) = 1 − p² − 2p³ − …,

a symmetric matrix of the determinant 1. So the Borel sums of the lower directions, continued to the upper ones, are W·Wᵀ times the Borel sums there. The entry A₁·𝒪(−p) is the factor of J₁ that v48 §7 inferred from the counts.

(e) *The even and odd parts* (from M93, as before). e₁(q) = ½(G(i; q) + G(−i; q)), o₁(q) = ½(G(i; q) − G(−i; q)); their parts with the leading exponential in the upper directions are ½𝔖₊·G(−i; p) and ½𝔖₊·G(i; p): (e₁, o₁)ᵀ(q) = 𝔖₊(τ)·½[[1, −1], [1, 1]]·(e₁, o₁)ᵀ(p) + (terms with 𝔖₋).

---

## 4. Remarks

1. **How the result was reached, and what was excluded.** After Observation M93 two candidates for the second exponential were at hand: (i) the coefficients (o₁, e₁) of the lower directions, (ii) the transposed matrix of Proposition J. They differ in K₋: under (i) K₋ = A₁(p)𝒪(−p)·𝔖₋, under (ii) K₋ = 𝔖₋. Part A decides: (i) is off by |p|² (7·10⁻³ at |p| = 0.08), (ii) holds to 10⁻¹⁹. A third candidate came from the integral of remark 2 with the product over k ≤ 0, K₊ + i·K₋ = 𝔖^B₊; it would put −i·𝔖₋ of the order p⁰ into G(i; q), and part C excludes it.

2. **The combinations as integrals (derivation).** With 𝔦(u) = e^{−u²/(2τ)}e^{iu/2}/(i·e^{iu}; Q)_∞, the integrand of g_i (Lemma P184 of v189), and z̃₀ = e^{−π(u+π/2)/τ}: the shift u → u − nπ gives ∫𝔦·z̃₀ⁿ du = (−i)ⁿp^{−n(n−1)/2}·∫𝔦_n du, where 𝔦_n is the integrand of g_i for even n and of g_{−i} for odd n. With Euler's identity (x; p²)_∞ = Σ_n (−1)ⁿp^{n(n−1)}xⁿ/(p²; p²)_n, term by term:

       ∫ 𝔦·(z̃₀p²; p²)_∞ du ∝ K₊,        ∫ 𝔦·i·z̃₀·(z̃₀p²; p²)_∞ du ∝ K₋,        ∫ 𝔦·(z̃₀; p²)_∞ du ∝ K₊ + i·K₋

   (the same factor (2πτ)^{−1/2}e^{τ/8} everywhere). The product (z̃₀; p²)_∞ = Π_{k≤0}(1 − z̃_k) is the dual factor of Lemma P268 of v218, which makes the integrand the Borel-summed one in the strip between the lines through û = 0 and û = 2π; (z̃₀p²; p²)_∞ does the same in the strip to the left of it, which contains the saddle û = −π/3 of the function with −i. So K₋ is the integral of the integrand that is Borel-summed around the saddle of G(−i; q): that it is the Borel sum 𝔖^B₋ is what one expects. That K₊, the integral with the product of the left strip, and not K₊ + i·K₋ with the product of the strip of the saddle û = π/3, is 𝔖^B₊ in the upper directions is the less obvious half; in the lower directions the roles are exchanged. This is a description, not a proof. The three integral formulas are proved in Lemma P288 of v227 (the term-by-term integration written out), and Theorem 237 of v227 makes the description a proof for K₋ to the leading order: after a translation by 2π its integrand is 𝔐/z̃₀ in the strip of the saddle û = 5π/3, and the line through that saddle in the direction of τ is a line of descent. For K₊ the description does not turn into a proof in this way (v227 §7, remark 2). The formulas were checked numerically at τ = 0.35·e^{70°i} (`integrals.py`: the integral of 𝔦 gives G(i; q) to 2·10⁻³⁶, the second gives K₊ to 2·10⁻³⁶, the third K₋ to 2·10⁻²³).

3. **Why earlier tests did not see this.** The factor of the second exponential multiplies a term of the relative size e^{−V sin θ/|τ|}, which near the imaginary axis is the size of the error of the cut series: invisible in v48, round 5 and Observation M93. It becomes accessible in two ways used here: a combination in which the leading exponential cancels exactly (K₋), and Borel sums instead of cut series.

4. **What did not work / was not done.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the factor 𝒪(−p) on G(i; q) alone | \|F_i − 𝒪(−p)\| = 0.041 at \|p\| = 0.04 | the factor of v48 belongs to the sum 𝒪(−q), not to its two parts |
| the series of G(ip; p) on the leading exponential | \|F_i − e₂\| = \|p\|³, \|F_{−i} + o₂\| = 0.040 | the first row of W on the leading exponential; the second row belongs to the other one |
| the second exponential with the coefficients of the lower directions (o₁, e₁) | K₋/𝔖₋ would be A₁(p)𝒪(−p); off by \|p\|² | excluded |
| K₊ + i·K₋ (the product over k ≤ 0) as the Borel sum of S₊ | would give G(i; q) ∋ −i·𝔖₋ at the order p⁰; (G(i; q) − 𝔖₊)/𝔖₋ = 10⁻⁸ at arg τ = 30° | excluded; the Borel sum is K₊ |
| the moments ∫𝔐·z̃₀ⁿ of the model function by the saddle point method, by hand | no consistent result: their saddles lie where \|z̃₀\| > 1 | replaced by the exact shift of remark 2 |
| Padé–Borel sums of S₊ near its singular direction (ray at 85° to 87°) | not used: the singularity at iV lies 3° to 5° from the ray | the sums are taken along 35° to 55°; they are the same function of τ |

5. **For the second instance.** An own computation of K₋/𝔖₋ at a few points of part A (own sum of G, own β_j), and of one Borel sum of part B by another method (another order of the approximant, or a conformal map). The algebra of §3. Whether the statement extends down to arg τ near 6°, and what happens between −6° and 6°.

---

## 5. Open

1. **A proof of Observation M94**: that K₋ (the integral of remark 2 with the product of the left strip and the weight i·z̃₀) is the Borel sum of S₋, and K₊ that of S₊, in the upper directions. With Propositions J and K this would prove the whole dual factor law at q = −1, Observation M93 included. Done in v227 for K₋ to the leading order (Theorem 237: K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + O(|τ|)) for π/12 ≤ arg τ < π/2, uniformly in p), with the consequence that G(−i; q) and 𝒪(−q) are series in p times G(i; q) up to exponentially small terms (Corollary 92). Done in v228 for K₊ as an asymptotic expansion to all orders (Theorem 238), with the dual factor law as a consequence (Corollary 93); v228 also finds that the candidate K₊ + i·K₋ excluded in §4 remark 1 is the other lateral Borel sum of S₊ (Observation M95). *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemmas P412–P414, Theorems 338–339, Corollary 159 continue $K_+, K_-$ to $\mathbb{C} \setminus i\mathbb{R}_{\le 0}$ and prove $K_- = \mathfrak{S}_-^{B,\psi}$ for $\psi \in (2^\circ, 178^\circ)$, $K_+ = \mathfrak{S}_+^{B,\psi}$ for all $\psi \in (\arctan(V/\pi^2), \frac{\pi}{2})$, $K_+ + i K_- = \mathfrak{S}_+^{B,\psi}$ for all $\psi \in (\frac{\pi}{2}, 145.5^\circ)$, the exact Stokes multiplier $+i$, and the exact resurgent dual-factor law on $\operatorname{Re}\tau > 0$.)*
2. **The directions near the real axis** (|arg τ| below about 6°), where the Borel transforms have the singularities π²k and π²k ± iV: how W·Wᵀ is built up there.
3. **The counts.** Conjecture 3 of the note has the dual terms with 𝒪(−p) on both exponentials; the terms with A₃(p) on the smaller exponential of each half of the arc are not in it. What they contribute to OE(n), and whether they are what is missing for an exact formula (v49 §8 item 4), is not examined.
4. **The other roots of even order** (N = 4, 6, 8) and q = 1 (Proposition K′ of v49): the analogous matrices.
5. **The literature.** Stokes matrices of state integrals as products of matrices of q-series in the dual nome are known for knots (Garoufalidis, Gu and Mariño; from memory, not looked up), and the Borel summability of state integrals has been proved in some cases; no search was made for this addendum. A search was made on 14 Dec 2026 (recorded in v228 §8 item 6 and in `docs/novelty-markers.md`): the mechanism is known, the nearest theorem is that of Fantini–Wheeler (arXiv:2410.20973) for integer parameters, and this sum, with half-integer parameters, was not found.

---

## Scripts

`psi_star/v226/stokes.py` with `run_log.txt` (Observation M93; 3 checks, 2.5 minutes), `psi_star/v226/borel.py` with `run_log_borel.txt` (Observation M94; 3 checks, 4.5 minutes; python-flint, mpmath), `psi_star/v226/integrals.py` with `run_log_integrals.txt` (remark 2 of §4; a few seconds), `psi_star/v226/README.md`. The first two import the engine of `psi_star/v214/large_orders.py`.
