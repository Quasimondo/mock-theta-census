# Mock theta search: addendum v226 (the odd-even partitions: the dual factor at q = −1 for the two functions G(i; q) and G(−i; q) separately; the factor 𝒪(−p) is the sum of two pieces, and the even and odd parts of G(i; ·) obey a law with a constant matrix; numerical)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v225.md`. Task: a first way into the question why the expansion of 𝒪 at q = −1 is multiplied by 𝒪(−p) (v48 §7, v49 §8 item 1; question 3 of the note): measure the factor for G(i; q) and G(−i; q) one at a time.

Not yet checked by the second instance.

Labels: **numerical** (computed at the stated points with the stated precision; no proof), **derivation** (follows by algebra from the statement named), **proved** (in the addendum named), **heuristic**.

Notation. G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m, q = e^{−τ}; 𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q); G(±i; e^{−τ}) is the function g_{±i}(τ) of v189 to v225. The dual nome is p = e^{−π²/τ}. V = Cl₂(π/3), β_j the coefficients of the series at q = −1, and

    𝔖₊(τ) = (2/√3)^{1/2}·e^{iV/(2τ)}·Σ_{j<J*} β_jτ^j,        𝔖₋(τ) = (2/√3)^{1/2}·e^{−iV/(2τ)}·Σ_{j<J*} conj(β_j)·τ^j,

cut at the smallest term (J* ≈ V/|τ|; the relative error of such a sum is of the order e^{−V/|τ|}, which is also the relative size of the other exponential near the imaginary axis). e₁(p) and o₁(p) are the parts with even and with odd n of G(i; p) = Σ_n iⁿp^{n(n+1)/2}/(p²; p²)_n:

    e₁(p) = 1 − p³ − p⁵ − 2p⁷ − 2p⁹ − …,        o₁(p) = i·(p + p³ + p⁵ − p⁶ + p⁷ − p⁸ + p⁹ − …),        e₁ + i·o₁ = 𝒪(−p),    e₁ ± o₁ = G(±i; p).

(These are the series e₁, o₁ of the proof of Proposition K of v48; there q = e^{πix}, p = e^{−πi/x}, which is p = e^{−π²/τ} for q = e^{−τ}.)

---

## 0. Summary

1. **Observation M93 (the dual factor, one function at a time; numerical: 21 points, errors 10⁻¹⁸ to 10⁻²⁷; §1).** On rays arg τ = θ with 1.547 ≤ θ ≤ 1.566 (near the positive imaginary axis), |τ| = 1/40, 1/50, 1/60, |p| from 10⁻⁴ to 0.04:

       G(i; q) = e₁(p)·𝔖₊(τ)·(1 + ε),        G(−i; q) = −o₁(p)·𝔖₊(τ) + ε′·𝔖₊(τ),

   with |ε|, |ε′| at most 20 times the relative size of the last term of the series (1.5·10⁻¹⁹, 5·10⁻²⁴, 2·10⁻²⁸ for the three values of |τ|), independent of p. So the function G(i; q) carries only the terms with even n of 𝒪(−p), and G(−i; q), which has no term of the order p⁰ on this exponential, carries the terms with odd n.
2. **What follows (derivations, given Observation M93; §2).** (a) The factor 𝒪(−p) on 𝒪(−q), found in v48 and by round 5 of the stress test, is ½(1 + i)[e₁ + i·o₁]: the sum of the two pieces. (b) Near the negative imaginary axis, by complex conjugation: G(−i; q) = e₁(p)·𝔖₋ and G(i; q) = o₁(p)·𝔖₋. (c) For the even and odd parts e₁(q), o₁(q) of G(i; q) itself:

       e₁(q) = ½·𝔖₊(τ)·G(−i; p),    o₁(q) = ½·𝔖₊(τ)·G(i; p),    that is    (e₁, o₁)ᵀ(q) = 𝔖₊(τ)·M·(e₁, o₁)ᵀ(p),    M = ½·[[1, −1], [1, 1]],

   near the positive imaginary axis, and with 𝔖₋ and the transposed matrix near the negative one: a law under τ → π²/τ with a constant matrix, the series 𝔖_± in the place of an automorphy factor. (d) With Proposition J of v43: the state integrals are J₁ = A₁(p)·𝒪(−p)·𝔖₊ and J₋₁ = −(e₂o₁ + o₂e₁)(p)·𝔖₊ there; the first is what v48 §7 had inferred from the counts.
3. **What this does to the question.** "Why 𝒪(−p)?" becomes: why does G(i; q) see exactly the even terms of its own dual series, and G(−i; q) the odd ones. That is the shape one expects if the n-th term of the dual series belongs to the saddle of the function with the sign (−1)ⁿ·i (the shift of the integration variable by π that exchanges i and −i; §3): **heuristic**, not derived.
4. **What is not known.** The coefficient of the other exponential 𝔖₋ in the same directions: it is of the size of the error of 𝔖₊ and cannot be seen by this method. Two candidates are named in §3. No proof of anything here.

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

## 2. What follows

All of this is algebra on Observation M93 and holds with its errors, in its directions.

(a) 𝒪(−q) = ½(1 + i)G(i; q) + ½(1 − i)G(−i; q) = 𝔖₊·[½(1 + i)e₁ − ½(1 − i)o₁] = ½(1 + i)·𝔖₊·(e₁ + i·o₁) = ½(1 + i)·𝔖₊(τ)·𝒪(−p). This is the statement of v48 §7 as measured by round 5 (through p⁹, the first coefficient to 6·10⁻¹⁷). Observation M93 is finer: it holds for the two functions separately.

(b) G(−i; e^{−τ}) = conj G(i; e^{−τ̄}), p(τ̄) = conj p(τ), e₁ has real and o₁ imaginary coefficients, and conj 𝔖₊(τ̄) = 𝔖₋(τ). So for τ near the negative imaginary axis: G(−i; q) = e₁(p)·𝔖₋(τ), G(i; q) = o₁(p)·𝔖₋(τ).

(c) G(±i; q) = e₁(q) ± o₁(q), so e₁(q) = ½(G(i; q) + G(−i; q)) = ½𝔖₊·(e₁ − o₁)(p) = ½𝔖₊(τ)·G(−i; p) and o₁(q) = ½𝔖₊·(e₁ + o₁)(p) = ½𝔖₊(τ)·G(i; p). In the lower directions: e₁(q) = ½𝔖₋·G(i; p), o₁(q) = −½𝔖₋·G(−i; p).

(d) Proposition J of v43 (proved): J₁ = e₁(p)G(i; q) − o₁(p)G(−i; q), J₋₁ = e₂(p)G(−i; q) − o₂(p)G(i; q). With M93: J₁ = (e₁² + o₁²)·𝔖₊ = (e₁ − i·o₁)(e₁ + i·o₁)·𝔖₊ = A₁(p)·𝒪(−p)·𝔖₊, and J₋₁ = −(e₂o₁ + o₂e₁)·𝔖₊. In the matrix form of Proposition J, (J₁, J₋₁)ᵀ = W(p)·(G(i; q), G(−i; q))ᵀ with W = [[e₁, −o₁], [−o₂, e₂]] (det W = 1, Theorem 31 of v41): the vector (e₁, −o₁) of M93 is the first row of W.

---

## 3. Remarks

1. **The second exponential.** In the upper directions G(i; q) and G(−i; q) also contain 𝔖₋ with some series in p; relative to 𝔖₊ it has the size e^{−V sin θ/|τ|}, the size of the error of the cut series, so the method of §1 cannot see it. Two candidates, **heuristic**, neither tested: (i) the coefficients of the lower directions, (G(i), G(−i)) = (e₁𝔖₊ + o₁𝔖₋, −o₁𝔖₊ + e₁𝔖₋), which would mean that nothing changes between the two sectors and that J₁ = A₁·𝒪(−p)·𝔖₊ has no part with 𝔖₋ at all; (ii) the transposed matrix of Proposition J, (G(i), G(−i))ᵀ = W(p)ᵀ·(𝔖₊, 𝔖₋)ᵀ, which would make (J₁, J₋₁)ᵀ = W·Wᵀ·(𝔖₊, 𝔖₋)ᵀ with a symmetric matrix of series in the dual nome (a shape known for state integrals of knots: Garoufalidis, Gu and Mariño; from memory, not looked up). Between the two sectors lie the directions near the real axis, where the Borel transform has singularities (v49 §1: near π² + iV), so (i) is not automatic. To decide, the Borel sum itself is needed, to an accuracy beyond e^{−V/|τ|}: for instance through the exact integrand of Lemma P268 of v218.

2. **Why the parity of n could matter (heuristic).** By Lemma P268 of v218 the integrand of g_i is a model function divided by the product Π(1 − z̃_k) = (z̃₀; p²)_∞ in the dual variable z̃₀ = e^{−πû/τ}, and 1/(z̃₀; p²)_∞ = Σ_n z̃₀ⁿ/(p²; p²)_n: the denominators of the dual series. The factor z̃₀ⁿ shifts the Gaussian of the integrand by nπ, and a shift by π changes i·e^{iu} into −i·e^{iu}, the function G(i; ·) into G(−i; ·), whose saddle has the exponent −iV/2. So the terms with even n would go with e^{iV/(2τ)} and those with odd n with e^{−iV/(2τ)}, as in M93. A calculation of the first moments along these lines did not close (the recurrence between the moments that follows from the quasi-periodicity of the model has negative powers of p, and the expansion in z̃₀ is not valid on the left part of the contour); it is recorded here as the place to continue, not as a derivation.

3. **What did not work / was not done.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the factor 𝒪(−p) on G(i; q) alone | \|F_i − 𝒪(−p)\| = 0.041 at \|p\| = 0.04 | the factor of v48 belongs to the sum 𝒪(−q), not to its two parts |
| the series of G(ip; p) (the second row of Proposition J) on this exponential | \|F_i − e₂\| = \|p\|³, \|F_{−i} + o₂\| = 0.040 | the first row of W, not the second |
| the coefficient of 𝔖₋ | hidden: its size equals the error of the cut series | needs a Borel sum, remark 1 |
| the moments of the model function with z̃₀ⁿ (remark 2), by hand | no consistent first-order result | not pursued in this session |

4. **For the second instance.** An own computation of F_i and F_{−i} at a few points (own sum of G, own β_j), and the algebra of §2 (c), (d). Whether the directions 1.547 ≤ θ ≤ 1.566 can be widened (round 5 saw the factor of the sum from θ = 1.50 on at |w| = 1/40).

---

## 4. Open

1. **The coefficients of 𝔖₋** in the upper directions (remark 1), and with them the full expansion of the two state integrals J₁, J₋₁.
2. **A proof of Observation M93.** The tools would be those of v218 and v225 with the dual product kept instead of estimated (remark 2).
3. **The same at the other roots of even order** (N = 4, 6, 8: the factor of the sum is 𝒪(ζ̄·p_N), round 5), and the analogue at q = 1, where Proposition K′ of v49 has the two series A and B.
4. **Whether the law of §2 (c)** is an instance of the quantum modularity of Nahm sums of Garoufalidis and Zagier and of Wheeler (the matrix M and the cocycle); no literature search was made for this addendum.

---

## Scripts

`psi_star/v226/stokes.py` with `run_log.txt` (3 checks, 2.5 minutes; python-flint, numpy; it imports the engine of `psi_star/v214/large_orders.py`), `psi_star/v226/README.md`.
