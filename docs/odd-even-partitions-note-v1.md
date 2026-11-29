# The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron

*A note for readers who know the subject. Version 1, 29 November 2026.*
*Mario Klingemann, with Claude (Anthropic). The mathematics and the text were produced by an AI system in a session directed by M. K.; a second AI instance recomputed part of the numbers with its own code (the exact OE(n), the first two terms of M, and the parity term). No human expert has checked any of it. Repository with all scripts and logs: https://github.com/Quasimondo/mock-theta-census (addenda v43 to v46 in `docs/`).*

**Status in one sentence.** The formulas below are derived formally (no error bounds) and agree with the exact values of OE(n) for n up to 6000 to all the digits one can hope for; they are a conjecture with strong numerical evidence, not a theorem.

---

## 1. Setting

OE(n) is the number of partitions of n whose parts alternate in parity, with the smallest part odd (Andrews [A]). Its generating function is

  𝒪(q) = Σ_{n≥0} OE(n)·qⁿ = Σ_{m≥0} q^{m(m+1)/2}/(q²;q²)_m,

a Nahm sum (A = ½, B = ¼ in the nome q²) that is not modular (Zagier's list [Z]). Jang [J] proved

  OE(n) ~ e^{π√(n/5)} / (2√5·n^{3/4}),

by a Tauberian argument, and remarks that the circle method is hard here for lack of bounds at the other roots of unity.

## 2. The claim

Let Cl₂ = Cl₂(π/3) = 1.0149416…, the volume of the regular ideal tetrahedron, and

  A₀ = π²/20, A₁ = i·Cl₂/2.

**Conjecture.** As n → ∞,

  OE(n) = M(n) + (−1)ⁿ·W(n) + O(e^{c√n}) for some c < √Cl₂ = 1.0075,

where M and W are the asymptotic series (I_ν the modified Bessel function)

  M(n) = √(2/√5)·Σ_{j≥0} α_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)),
  W(n) = Re{ (1 + i)·√(2/√3)·Σ_{j≥0} β_j·(A₁/n)^{(j+1)/2}·I_{j+1}(2√(A₁n)) },

with

  α = 1, −√5/40, 69/3200, −1669√5/384000, 155187/20480000, …  (in ℚ(√5)),
  β = 1, −(17√3/216)·i, −4321/31104, (16874869√3/100776960)·i, 25218124997/29023764480, …  (in ℚ(√−3)).

All coefficients are computable exactly; the two series diverge factorially and are meant in the sense of optimal truncation.

In leading order:

- M(n) ~ e^{π√(n/5)}/(2√5·n^{3/4}), which is Jang's theorem;
- W(n) ~ (Cl₂/(6π²))^{1/4}·n^{−3/4}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + 3π/8).

So the counts for even and odd n differ by an oscillating term of exponential size e^{1.0075√n}, below the main term e^{1.4050√n} but far above everything else we see.

## 3. Where it comes from

Two singular points of 𝒪 on the unit circle, q = 1 and q = −1.

- **q = 1.** 𝒪(e^{−ε}) = √(2/√5)·e^{π²/(20ε)}·Σ α_j εʲ. The saddle of the Nahm sum is X = (3 − √5)/2, the root of X^{1/2} + X = 1.
- **q = −1.** For real ε, 𝒪(−e^{−ε}) = Re[(1 + i)·G(ε)] with G(ε) = Σ_m iᵐ·e^{−εm(m+1)/2}/(e^{−2ε};e^{−2ε})_m = √(2/√3)·e^{i·Cl₂/(2ε)}·Σ β_j εʲ. The twist by i moves the saddle to X = e^{−πi/3}, a root of (1 − X)² = −X, and the exponent becomes purely imaginary. On the radius, 𝒪 is bounded at q = −1 and oscillates: 𝒪(−e^{−ε}) ≈ (2/3^{1/4})·cos(Cl₂/(2ε) + π/4). Off the radius each of the two conjugate exponentials is large on one side.
- **The coefficients of the two expansions** come from the standard formal procedure: Euler–Maclaurin for the q-Pochhammer symbol, the sum over m replaced by an integral (one Fourier mode of the Poisson sum), Laplace expansion at the saddle. Everything is a polynomial in y = X/(1 − X). As a test, the same program returns exactly the coefficients of e^{−h/60} and e^{11h/60} for the two Rogers–Ramanujan functions.
- **From generating function to coefficients**: (1/2πi)·∫ εʲ·e^{B/ε + nε} dε = (B/n)^{(j+1)/2}·I_{j+1}(2√(Bn)), applied term by term at each of the two points.

**What is proved.** One statement only: near q = 1 and q = −1 the functions 𝒪 and G equal an elementary factor times a state integral of Faddeev's quantum dilogarithm, up to explicit corrections that are exponentially small in 1/ε (repository, addendum v43, Proposition J; it rests on a factorisation theorem for these integrals proved in addendum v12). This is the known pattern for state integrals and Nahm sums (Garoufalidis–Kashaev; Garoufalidis–Zagier [GZ]). The asymptotic expansions of those integrals in sectors, and bounds on the rest of the circle, are not done.

## 4. Evidence

OE(n) was computed exactly (integers) up to n = 6100. With 15 terms of each series:

| n | OE/M₀ − 1 | OE/M₁ − 1 | OE/M₁₄ − 1 | (OE − M₁₄)/((−1)ⁿ·W) |
|---|---|---|---|---|
| 100 | 5.0·10⁻³ | 8.6·10⁻³ | 8.5·10⁻³ | 1.029 |
| 400 | −2.3·10⁻³ | −4.3·10⁻⁴ | −4.6·10⁻⁴ | 1.0000048 |
| 1600 | −9.5·10⁻⁴ | 6.0·10⁻⁶ | −1.6·10⁻⁷ | 1.0000000015 |
| 3200 | −6.8·10⁻⁴ | 3.2·10⁻⁶ | −1.4·10⁻¹¹ | 1 + 5·10⁻¹² |
| 6000 | −5.0·10⁻⁴ | 1.7·10⁻⁶ | −5.4·10⁻¹⁴ | 1 + 5·10⁻¹⁷ |

(M_K is the main series truncated after the term j = K; M₀ is the first Bessel term.) Once M is taken with enough terms, the error stops improving exactly at the level of W, and what is left is (−1)ⁿ·W(n). For small n the effect is visible to the eye: OE(n)/M(n) − 1 is +0.0085 at n = 100 and −0.0095 at n = 101.

The generating functions: the truncated expansions agree with the directly summed series to 7·10⁻³¹ (q = 1) and 3·10⁻²² (q = −1) at ε = 1/128.

The remainder OE − M − (−1)ⁿW has log|·|/√n between 0.1 and 0.42 for n from 200 to 6000, slowly rising. Along the radius, 𝒪 grows at roots of unity of odd order k like e^{π²/(20k²ε)} (checked for k = 3, 5) and stays bounded at even order (checked up to 12); the third roots of unity would give e^{0.47√n}.

## 5. Relation to the literature

- **Andrews [A]** introduced OE(n) and proved four identities of Ramanujan for 𝒪. Two of them combine to θ₄(q)·𝒪(q) = v₁(−q) − 2P(q), with v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m and P(q) = Σ_{n≥1} (−1)^{n−1} q^{2n²}/(−q;q²)_{2n}. The paper contains no asymptotics.
- **Folsom, Males, Rolen and Storzer [FMRS]** determine the oscillating asymptotics of the coefficients of v₁, governed by the same dilogarithm value D(e^{πi/3}) = Cl₂. As far as we understand their result, the coefficients of v₁ grow like e^{(√Cl₂/2)·√n}. Numerically the coefficients of θ₄·𝒪 and of P both grow like e^{√Cl₂·√n}, so the identity above involves a cancellation. We have not worked out how our W relates to their theorem.
- **Jang [J]**: the leading term of M, and the equal leading behaviour of the four parts of 𝒪 by m mod 4. In our language these four parts are combinations of the four twisted sums Σ sᵐ·q^{m(m+1)/2}/(q²;q²)_m with s⁴ = 1, and the three with s ≠ 1 are of smaller order as q → 1.
- **Zagier [Z], Garoufalidis–Zagier [GZ]**: asymptotics of Nahm sums at roots of unity. We expect that our two expansions are instances of their theory, and that a proof of the conjecture is within reach of their methods combined with Wright's circle method. We did not compare formulas.

## 6. Questions

1. Is the parity term known, or does it follow from published results (in particular from [FMRS] through Ramanujan's identities)?
2. Is there a combinatorial reason for an oscillation in √n between the counts for even and odd n?
3. The coefficients β_j grow like j!/Cl₂ʲ: the two exponentials e^{±i·Cl₂/(2ε)} at q = −1 are each other's Borel singularities. Does the Borel sum of the two series, with the corrections from the other roots of unity, give an exact formula of Rademacher type?

## 7. How to check

`psi_star/v45/formal.py` (exact coefficients, no external modules) and `psi_star/v45/t1_test.py` (the tables above; needs mpmath) run in a few seconds. `psi_star/v43/j1_jang.py` checks the state-integral formula by numerical integration. `psi_star/v46/a1_andrews.py` checks Ramanujan's four identities to q³⁰⁰⁰.

## References

- [A] G. E. Andrews, Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions, Adv. Math. 53 (1984), 55–74.
- [FMRS] A. Folsom, J. Males, L. Rolen, M. Storzer, Oscillating asymptotics and conjectures of Andrews, arXiv:2305.16654.
- [GZ] S. Garoufalidis, D. Zagier, Asymptotics of Nahm sums at roots of unity, Ramanujan J. 55 (2021).
- [J] M.-J. Jang, Asymptotic behavior of odd-even partitions, Electron. J. Combin. 24 (2017), P3.62; arXiv:1703.01837.
- [Z] D. Zagier, The dilogarithm function, in: Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3–65.
