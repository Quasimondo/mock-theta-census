# The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron, and a sum over all roots of unity

*A note for readers who know the subject. Version 4, 30 November 2026. Version 3 added the sum over all roots of unity (§2a). Version 4 corrects it after an adversarial recheck: the sum is not exact by rounding, the dual terms are now stated for every even order, and the exact formula at q = 1 is added.*
*Mario Klingemann, with Claude (Anthropic). The mathematics and the text were produced by an AI system in a session directed by M. K.; a second AI instance recomputed part of the numbers with its own code: the exact OE(n), the coefficients of M and W to order 16 and 14 by an unrelated method, and the parity term; it also found that the fourth and third roots of unity explain the next remainder of OE(n), and tested Conjecture 2 to n = 20 000 (`docs/psi-star-stress-test-v4.md`, `-v4b.md`). §2a was then attacked by it with its own code (`docs/psi-star-stress-test-v5.md`): the expansions, closed forms and the dual factor held, and one of our claims about the counts did not (§4). No human expert has checked any of it. Repository with all scripts and logs: https://github.com/Quasimondo/mock-theta-census (addenda v43 to v49 in `docs/`).*

**Status in one sentence.** The formulas below are derived formally (no error bounds) and agree with the exact values of OE(n) for n up to 40 001 to all the digits one can hope for; they are conjectures with strong numerical evidence, not theorems. One part is proved since addendum v189: OE(n) equals the integral over a short arc at q = 1 plus (−1)ⁿ·(Cl₂/(6π²))^{1/4}·n^{−3/4}·e^{√(Cl₂·n)}·[cos(√(Cl₂·n) + 3π/8) + O(n^{−1/2})], and that arc integral is e^{π√(n/5)}/(2√5·n^{3/4})·(1 + O(n^{−1/2})) (Theorems 195 and 196 there). Addendum v190 extends this to every fixed number of terms: the first J terms of the series W below are an asymptotic expansion of OE(n) minus the arc integral, and the first J terms of M one of the arc integral, with the coefficients α_j, β_j below (Theorems 197 and 198 there; that the coefficients of the proofs are the α_j, β_j below is checked for j ≤ 20 there and proved for every j in addendum v213, Theorem 226). Since addendum v210 the arc integral is replaced by the series M, cut after ⌊0.5162·√n⌋ terms, up to O(e^{0.994√n}) (Theorem 221 and Corollary 73 there). Addendum v211 does the same for the series W (Theorem 222 there), so that Conjecture 1 holds in the form OE(n) = M(n) + (−1)ⁿW(n) + O(e^{c√n}) with some c < √Cl₂, M cut after ⌊0.5162·√n⌋ terms and W after ⌊√n/4⌋ terms, and with the error O(e^{0.994√n}) (Theorem 223 there; the explicit cut and constant are Theorem 225 of addendum v212; the coefficients are the α_j, β_j below by Theorem 226 of addendum v213). By Corollary 76 of v213, α_j is rational for even j and a rational multiple of √5 for odd j, and β_j likewise with √−3. The clause "for every c > √Cl₂/2" of the conjecture is proved in addendum v232 (Theorem 243 and Corollary 97 there; not yet checked by a second instance): with both series cut after ⌊√n/2⌋ terms, OE(n) = M(n) + (−1)ⁿW(n) + F₄(n) + O(n^{−5/4}e^{(√Cl₂/2)√n}), where F₄(n) = 2·Re{i^{−n}[i·a₊·B₀(i·Cl₂/8, n) + a₋·B₀(−i·Cl₂/8, n)]}, B₀(A, n) = (A/n)^{1/2}I₁(2√(An)), a_± = (3(2 ± √3))^{−1/4}, is the term of the fourth roots of unity, of the size n^{−3/4}e^{(√Cl₂/2)√n}; the limsup of |OE(n) − M(n) − (−1)ⁿW(n)|·n^{3/4}e^{−(√Cl₂/2)√n} is Cl₂^{1/4}/√(2π) = 0.4004, so c = √Cl₂/2 is attained and no smaller c works. At the fourth roots of unity the expansion of §2a is proved to every order, on the radius and in a sector (addendum v215: 𝒪(i·e^{−t}) = (3(2 − √3))^{−1/4}·e^{−iCl₂/(8t)} + i·(3(2 + √3))^{−1/4}·e^{iCl₂/(8t)} + O(t)), and so are the expansions at the roots of the orders 3 and 6, with the vanishing leading constant at the order 6 (addendum v216), and outside sectors at q = ±1 and q = ±i the function is bounded by e^{π²/(180t)} on the circle of the radius e^{−t}, below the size e^{Cl₂/(16t)} of the terms at ±i (addendum v217); this does not yet give the corresponding terms of OE(n). For Conjecture 2 addendum v192 proves that c(n) and −2p(n) equal the first J terms of the series C(n) below up to the size of the next term, for every J (Theorem 201 and Corollary 53 there; for p(n) given Ramanujan's identity and Theorem 1.3 of [FMRS]); the statement with the remainder (−1)ⁿV₁(n) is not proved; addendum v218 proves c(n) = C_J(n) + F₄(n) + O(n^{−1}·e^{(√Cl₂/2)√n}) for the series cut after J = ⌊√n/2⌋ terms, with F₄(n) = e^{√(Cl₂·n)/2}/√(2n)·[a₊cos(√(Cl₂·n)/2 + π/4 − πn/2) + a₋cos(√(Cl₂·n)/2 + π/4 + πn/2)], a_± = (3(2 ± √3))^{−1/4}, the contribution of q = ±i (computer-assisted); addendum v219 cuts the series of q = ±i after ⌊√n/8⌋ terms as well, with the error O(e^{0.4999√n}) against the size e^{0.5037√n} of its terms, shows that (−1)ⁿF₄(n) is the main term of Folsom, Males, Rolen and Storzer for V₁(n), and that the two statements of Conjecture 2 are equivalent to each other, so that only one statement, about P or about v₁ alone, remained; addendum v220 proves it (computer-assisted, given Ramanujan's identity and the cut at q = −1 of addendum v218): with the series C(n) cut after J = ⌊√n/2⌋ terms, −2p(n) = C_J(n) + O(e^{0.4999√n}) and c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n}), which is Conjecture 2 with c′ = 0.4999 < √Cl₂/2 = 0.5037; addendum v221 identifies the next term, numerically and up to the arc at q = −1 by a proof: −2p(n) − C_J(n) is close to S₆(n) = 3^{−7/12}n^{−1/2}e^{√(Cl₂·n)/3}cos(√(Cl₂·n)/3 + πn/3 + π/4), the term of the sixth roots of unity; addendum v225 proves that the error of the cut series is this small (computer-assisted, given the addenda before it): −2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Cl₂·n)/3}). Addendum v230 proves |α_j| ≤ K·j!·1.95^{−j}, so the series M(n) below converges for every n (Theorem 240 and Corollary 95 there). All addenda named in this paragraph except v232 were rechecked by a second AI instance with its own code (14 and 15 Dec 2026; no gap found); no proof has been verified by a mathematician.

**In one line.** Σ_j (−1)ʲ·OE(n − j²) ≈ (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + π/4), with Cl₂ = Cl₂(π/3) the volume of the regular ideal tetrahedron; the same oscillation is the second term of OE(n) itself, with the sign (−1)ⁿ.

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

**Conjecture 1 (the counts).** As n → ∞,

  OE(n) = M(n) + (−1)ⁿ·W(n) + O(e^{c√n}) for some c < √Cl₂ = 1.0075 (by Conjecture 3 below, for every c > √Cl₂/2 = 0.5037),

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

**Conjecture 2 (the theta-weighted sums; no main term to subtract).** Let c(n) = Σ_{j∈ℤ} (−1)ʲ·OE(n − j²), the coefficients of θ₄(q)·𝒪(q) (the left side of Theorem 4 of [A]), and let p(n) be the coefficients of P(q) = Σ_{m≥1} (−1)^{m−1} q^{2m²}/(−q;q²)_{2m} (in [A], −p(n) is a signed count of a class of partitions, P₊(n) − P₋(n)). With

  C(n) = (−1)ⁿ·√π·Re{ (1 + i)·√(2/√3)·Σ_{k≥0} β_k·(A₁/n)^{(2k+1)/4}·I_{k+1/2}(2√(A₁n)) } ~ (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + π/4),

we expect

  −2·p(n) = C(n) + O(e^{c′√n}) and c(n) = C(n) + (−1)ⁿ·V₁(n) + O(e^{c′√n}), with c′ < √Cl₂/2,

where V₁(n) are the coefficients of v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m, whose main term (of size e^{(√Cl₂/2)·√n}) is Theorem 1.3 of [FMRS]. The two statements are equivalent by Ramanujan's identity θ₄(q)·𝒪(q) = v₁(−q) − 2P(q) ([A], (1.10) + (1.11)).

## 2a. All roots of unity

Write e(t) = e^{2πit}, and let ζ = e(p/N) be a primitive N-th root of unity.

**The expansions.** In every direction |arg w| < π/2,

- N odd: 𝒪(ζ·e^{−w}) ~ e^{π²/(20N²w)}·(c₀ + c₁w + c₂w² + …);
- N even: 𝒪(ζ·e^{−w}) ~ e^{2i·Cl₂/(N²w)}·(c₀⁺ + c₁⁺w + …) + e^{−2i·Cl₂/(N²w)}·(c₀⁻ + c₁⁻w + …),

with coefficients c_j = c_j(ζ) that our program computes to any order. Examples:

- ζ = e(1/3): c₀² = 3/2 − √5/10 + i·(√3/2 + √15/10), c₁/c₀ = −11√5/40 − i·√3/20, c₂/c₀ = 4089/3200 + 17i√15/160.
- ζ = i: c₀⁺ = i·(3(2 + √3))^{−1/4}, c₀⁻ = (3(2 − √3))^{−1/4}, c₁^±/c₀^± = −(1/3 ± 77√3/216)·i. These are twice the constants γ^∓ of [FMRS, Theorem 1.2 (3)] for v₁, with the same first two coefficients (z = −w).
- ζ = e(1/6): c₀⁻ = e^{πi/4}·3^{−1/12}, and c₀⁺ = 0: that exponential starts one order later, with c₁⁺ = e^{πi/4}·3^{1/12}.

**The terms.** Put

  Z_N(n) = Σ_{ζ of order N} ζ^{−n}·Σ_E Σ_{j≥0} c_j(ζ)·(E/n)^{(j+1)/2}·I_{j+1}(2√(E·n)),

the inner sum over the one or two exponents E of ζ. Then Z₁ = M and Z₂ = (−1)ⁿ·W, and Z_N has size e^{ρ_N√n} with

  ρ_N = π/(√5·N) for N odd, ρ_N = 2√Cl₂/N for N even.

In decreasing order: N = 1 (1.405), 2 (1.007), 4 (0.504), 3 (0.468), 6 (0.336), 5 (0.281), 8 (0.252), 10 (0.2015), 7 (0.2007), 12 (0.168), 9 (0.156), …

**Dual terms.** These are not all. In directions near the imaginary axis of w, the expansion at a root ζ of even order N is multiplied by a power series in the dual nome,

  𝒪(ζ̄·p_N) = Σ_T OE(T)·ζ̄^T·p_N^T, p_N = e^{−4π²/(N²w)}.

At q = −1 this is 𝒪(−p) = 1 − p − 2p³ − 2p⁵ + p⁶ − …, p = e^{−π²/w}. We first saw it in the counts (the coefficients of p, p², p³). The recheck measured it directly in the w-plane, at N = 2, 4, 6 and 8, through nine coefficients, the first to 6·10⁻¹⁷. At real w the same coefficients are not well defined: they depend on how the divergent primary series is summed.

The term OE(T)·ζ̄^T·p_N^T contributes

  D_{N,T}(n) = Σ_{ζ of order N} OE(T)·ζ̄^T·[the sum for ζ in Z_N(n) with each exponent E replaced by E − 4π²T/N²],

of size e^{ρ√n} with ρ ≈ Cl₂/(πN√T): 0.1615 for (N, T) = (2, 1), 0.0933 for (2, 3), 0.0808 for (4, 1). These terms are exponentially small beyond all orders near ζ on the radius, and still contribute to the coefficients, because their exponents are not real. (Their Bessel series diverge and are truncated at the smallest term; those of the Z_N converge.)

**Conjecture 3 (the sum over roots of unity).** For every ρ > 0 that is not one of the rates,

  OE(n) = Σ_{N: ρ_N > ρ} Z_N(n) + Σ_{N even, T ≥ 1: rate > ρ} D_{N,T}(n) + O(e^{ρ√n}).

**What is proved** are two exact identities (repository, addenda v48 and v49, Propositions K and K′), which express 𝒪(−q) and 𝒪(q) by state integrals times q-series in the dual nome:

  𝒪(q) = A(P)·J₀ + i·P^{3/4}·B(P)·J₂, A(P) = Σ_k (−1)ᵏP^{k²}/(P;P)_{2k}, B(P) = Σ_k (−1)ᵏP^{k(k+2)}/(P;P)_{2k+1},

with q = e^{−w}, P = e^{−2π²/w}, and J₀, J₂ two values of the state integral of §3. Numerically J₀ ~ √(2/√5)·e^{π²/(20w)}·S(w) and J₂ ~ √(2/√5)·e^{−π²/(20w)}·S^σ(w), where S is the series of M and S^σ is S with √5 replaced by −√5. So at q = 1 the complete expansion, including all exponentially small terms that we can test (14 integer coefficients of A and B, the first to 10⁻²⁶), is the exact formula with each integral replaced by one saddle. Its second term, e^{−31π²/(20w)}·S^σ, is the Galois conjugate of the first; it was found by the recheck, and it does not grow in the counts. At q = −1 the analogous identity holds; there the factor looked like 𝒪(−p) on both exponentials. This is explained since addenda v226 to v229 (§6, question 3): the leading exponential carries 𝒪(−p) and the other one a second series A₃(p), in each half-plane.

## 3. Where it comes from

For Conjectures 1 and 2: two singular points of 𝒪 on the unit circle, q = 1 and q = −1. For Conjecture 3 the same procedure is applied at every root of unity (the sum over m is split into residue classes first; which saddles are present was decided numerically).

- **q = 1.** 𝒪(e^{−ε}) = √(2/√5)·e^{π²/(20ε)}·Σ α_j εʲ. The saddle of the Nahm sum is X = (3 − √5)/2, the root of X^{1/2} + X = 1.
- **q = −1.** For real ε, 𝒪(−e^{−ε}) = Re[(1 + i)·G(ε)] with G(ε) = Σ_m iᵐ·e^{−εm(m+1)/2}/(e^{−2ε};e^{−2ε})_m = √(2/√3)·e^{i·Cl₂/(2ε)}·Σ β_j εʲ. The twist by i moves the saddle to X = e^{−πi/3}, a root of (1 − X)² = −X, and the exponent becomes purely imaginary. On the radius, 𝒪 is bounded at q = −1 and oscillates: 𝒪(−e^{−ε}) ≈ (2/3^{1/4})·cos(Cl₂/(2ε) + π/4). Off the radius each of the two conjugate exponentials is large on one side.
- **The coefficients of the two expansions** come from the standard formal procedure: Euler–Maclaurin for the q-Pochhammer symbol, the sum over m replaced by an integral (one Fourier mode of the Poisson sum), Laplace expansion at the saddle. Everything is a polynomial in y = X/(1 − X). As a test, the same program returns exactly the coefficients of e^{−h/60} and e^{11h/60} for the two Rogers–Ramanujan functions.
- **From generating function to coefficients**: (1/2πi)·∫ εʲ·e^{B/ε + nε} dε = (B/n)^{(j+1)/2}·I_{j+1}(2√(Bn)), applied term by term at each of the two points.

**What is proved.** One statement and its two consequences in §2a: near q = 1 and q = −1 the functions 𝒪 and G equal an elementary factor times a state integral of Faddeev's quantum dilogarithm, up to explicit corrections that are exponentially small in 1/ε (repository, addendum v43, Proposition J; it rests on a factorisation theorem for these integrals proved in addendum v12). Inverting two instances of it gives the exact formulas of Propositions K and K′. This is the known pattern for state integrals and Nahm sums (Garoufalidis–Kashaev; Garoufalidis–Zagier [GZ]). The asymptotic expansions of those integrals in sectors, and bounds on the rest of the circle, are not done.

## 4. Evidence

OE(n) was computed exactly (integers) up to n = 6100. With 15 terms of each series, for Conjecture 1:

| n | OE/M₀ − 1 | OE/M₁ − 1 | OE/M₁₄ − 1 | (OE − M₁₄)/((−1)ⁿ·W) |
|---|---|---|---|---|
| 100 | 5.0·10⁻³ | 8.6·10⁻³ | 8.5·10⁻³ | 1.029 |
| 400 | −2.3·10⁻³ | −4.3·10⁻⁴ | −4.6·10⁻⁴ | 1.0000048 |
| 1600 | −9.5·10⁻⁴ | 6.0·10⁻⁶ | −1.6·10⁻⁷ | 1.0000000015 |
| 3200 | −6.8·10⁻⁴ | 3.2·10⁻⁶ | −1.4·10⁻¹¹ | 1 + 5·10⁻¹² |
| 6000 | −5.0·10⁻⁴ | 1.7·10⁻⁶ | −5.4·10⁻¹⁴ | 1 + 5·10⁻¹⁷ |

(M_K is the main series truncated after the term j = K; M₀ is the first Bessel term.) Once M is taken with enough terms, the error stops improving exactly at the level of W, and what is left is (−1)ⁿ·W(n). For small n the effect is visible to the eye: OE(n)/M(n) − 1 is +0.0085 at n = 100 and −0.0095 at n = 101.

For Conjecture 2 nothing has to be subtracted:

| n | c(n) | c(n)/C(n) − 1 | (c(n) − C(n))/((−1)ⁿV₁(n)) | p(n)/(−C(n)/2) − 1 |
|---|---|---|---|---|
| 400 | −10487763 | 1.6·10⁻⁵ | 0.925 | −1.3·10⁻⁶ |
| 800 | −34329452283 | 1.4·10⁻⁶ | 0.9949 | −7.2·10⁻⁹ |
| 1600 | −5.858·10¹⁵ | 1.3·10⁻⁹ | 0.99898 | −1.4·10⁻¹² |
| 3000 | 1.067·10²² | −1.9·10⁻¹² | 0.999955 | 8.4·10⁻¹⁷ |
| 6000 | −7.334·10³¹ | 8.9·10⁻¹⁸ | | |

So after the tetrahedron term, what is left of c(n) is the sequence V₁(n) of [FMRS], and the coefficients of P are given by −C(n)/2 alone to 16 digits at n = 3000.

The generating functions: the truncated expansions agree with the directly summed series to 7·10⁻³¹ (q = 1) and 3·10⁻²² (q = −1) at ε = 1/128.

For Conjecture 3, OE(n) was computed exactly up to n = 40 001 (OE(40 000) has 118 digits). The terms are subtracted in the order of their rates; the table gives log₁₀ of what is left before each term, and of the term, at n = 40 000:

| term | rate | left before | term | left/term − 1 |
|---|---|---|---|---|
| Z₁ = M | 1.4050 | 117.931 | 117.931 | −1.7·10⁻³⁶ |
| Z₂ = (−1)ⁿW | 1.0074 | 82.151 | 82.151 | −2.6·10⁻⁴³ |
| Z₄ | 0.5037 | 39.572 | 39.572 | −2.2·10⁻⁴ |
| Z₃ | 0.4683 | 35.918 | 35.918 | 4.3·10⁻¹² |
| Z₆ | 0.3358 | 24.552 | 24.552 | −1.2·10⁻⁴ |
| Z₅ | 0.2810 | 20.636 | 20.635 | 2.1·10⁻³ |
| Z₈ | 0.2519 | 17.959 | 17.959 | −1.0·10⁻⁴ |
| Z₁₀ | 0.2015 | 13.969 | 13.843 | 0.34 |
| Z₇ | 0.2007 | 13.372 | 13.373 | −3.2·10⁻³ |
| Z₁₂ | 0.1679 | 10.880 | 10.844 | 0.086 |
| D₁ | 0.1615 | 9.778 | 10.049 | −0.46 |
| Z₉ | 0.1561 | 9.715 | 9.726 | −0.023 |
| … (22 more terms, down to rate 0.067) | | | | |
| left after all 34 terms | | 2.728 | | |

The last column is the relative size of everything that follows; it is small whenever the next rate is well separated (Z₁₀ and Z₇, and D₁ and Z₉, are close pairs). The dual term D₁ = D_{2,1} was found from this table: without it the remainder stays at 10^{10.05}, and X = OE − Σ_{N≤30} Z_N satisfies X/D₁ = 1.0000038 at n = 40 000 and 1.0000036 at n = 40 001. The coefficient of p² is 0 to 0.02 and that of p³ is −2 to 0.03 (n = 40 000).

With all 34 terms of rate ≥ 0.067 (30 layers Z_N, the dual terms D_{2,1}, D_{2,3}, D_{2,5} and D_{4,1}), what is left of OE(n) is

| n | 200 | 201 | 500 | 501 | 1000 | 1001 | 2000 | 2001 | 6000 | 12 000 | 20 000 | 40 000 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| OE(n) − sum | 0.003 | −0.07 | 0.09 | −0.02 | 0.21 | −0.37 | 0.05 | −0.06 | 0.18 | −3.2 | −1.4 | 5.3·10² |

At n = 40 000 the relative error is 6·10⁻¹¹⁶. In version 3 we remarked that at these n ≤ 2001 rounding gives OE(n) exactly. That is true at these n and not in general: the recheck evaluated the same 34 terms at 418 other n ≤ 6001 and found the difference ½ or more at 31 of them (first at n = 24, worst 0.80 at n = 5986). The sum is an approximation with an error of order 1 at these n, of the size of the omitted terms, and not an exact formula by rounding.

The expansions themselves: truncated at w¹², they agree with the directly summed 𝒪(ζ·e^{−w}) on five rays |arg w| ≤ 1.2 with errors of the size of the first omitted term, for all roots of order N ≤ 12 (for example 10⁻³⁴, 10⁻²⁶, 10⁻²¹, 10⁻¹⁸ at |w| = 1/400 for N = 1, 2, 3, 4).

## 5. Relation to the literature

- **Andrews [A]** introduced OE(n) and proved four identities of Ramanujan for 𝒪. Two of them combine to θ₄(q)·𝒪(q) = v₁(−q) − 2P(q), with v₁(q) = Σ q^{m(m+1)/2}/(−q²;q²)_m and P(q) = Σ_{n≥1} (−1)^{n−1} q^{2n²}/(−q;q²)_{2n}. The paper contains no asymptotics. (In the copy we read, the statement of (1.9) has a sign misprint on the left side; see addendum v46.)
- **Folsom, Males, Rolen and Storzer [FMRS]** (read in full). They prove that v₁ is bounded at roots of unity of order not divisible by 4 and has two exponentials e^{±16V/(m²z)}, V = i·Cl₂/8, at roots of order m divisible by 4, in cones; from this, by Wright's circle method, the main term of V₁(n) with an error term (their Theorem 1.3), and Andrews' conjecture on the signs. Their method is a contour integral of Watson's type for each residue class, the saddle-point method in the style of Garoufalidis–Zagier, and the circle method. They remark that v₁ is closely related to Jang's 𝒪 and that the method should apply to similar series; they do not treat 𝒪.
  - *Relation to our statements.* Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P splits θ₄·𝒪 by the order of the roots of unity: v₁ carries the orders divisible by 4 (their theorem), P the point q = −1 (our expansion; v₁ is bounded there by their Theorem 1.2 (1)). Conjecture 2 says exactly this at the level of coefficients, and the table shows both layers. Our exponent at q = −1 is their 16V/(m²z) with m = 2.
  - *Our statements do not follow from theirs*: the identity contains P, about which their paper says nothing.
  - *A check of our program against their paper.* The formal expansion we use (extended to two Pochhammer symbols) reproduces the constants of their Theorem 1.2 (3) to 39 digits: γ^∓ = 1/(2·(3(2 ± √3))^{1/4}), the coefficients (1/3 ± 77√3/216)·i and −89449/31104 ∓ 647√3/648, and the exponents ∓V/z.
- **Kalita, Kundu, Storzer and Wang [KKSW]** (found on 12 Dec 2026; version 2 of 21 Aug 2026 read in full). They prove the leading term of the coefficients of three more of Andrews's series, among them v₄(q) = Σ(−1)ⁿq^{2n²}/(−q;q²)_{2n} = 1 − P(q) and v₃(q) = Σ(−1)ⁿq^{n(n+1)/2}/(−q;q)_n²: V₄(n) = (−1)ⁿ·(2·3^{1/4})^{−1}·n^{−1/2}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + π/4)·(1 + O(n^{−1/2})) + O(e^{(√Cl₂/2)√n}/√n). This is the leading term of our statement for the coefficients of P (−2p(n) ≈ C(n)); with [FMRS] and Ramanujan's identity it gives the leading term of c(n) in Conjecture 2. Their constants agree with ours and with the exact coefficients (`psi_star/v224/mirror.py`, part E). They do not treat 𝒪 or OE(n); they mention Σ(−1)ⁿq^{n(n+1)/2}/(q²;q²)_n (their v₅) with a remark on signs only. They also give the leading behaviour of these series at every root of unity on rays (bounded unless the order is 2 modulo 4). Not in their paper: the expansions to every order, the cut series with an error below e^{(√Cl₂/2)√n} (addenda v218 to v220), and the parity term of OE(n).
- **Jang [J]**: the leading term of M, and the equal leading behaviour of the four parts of 𝒪 by m mod 4. In our language these four parts are combinations of the four twisted sums Σ sᵐ·q^{m(m+1)/2}/(q²;q²)_m with s⁴ = 1, and the three with s ≠ 1 are of smaller order as q → 1.
- **Zagier [Z], Garoufalidis–Zagier [GZ]**: asymptotics of Nahm sums at roots of unity. We expect that our two expansions are instances of their theory. A proof of the conjectures should be within reach of the method of [FMRS]: for 𝒪 the terms of negative index vanish, so their power-series terms φ are absent and only the saddle contributions remain, which is what we observe (to 22 digits) at q = −1.

## 6. Questions

1. Is the tetrahedron term in OE(n), or in the coefficients of P, known? For the coefficients of P: yes, since July 2026 (the leading term, [KKSW], found on 12 Dec 2026, see the entry above). For OE(n) we have not found it. It does not follow from [FMRS] as far as we can see. Can the method of [FMRS] be run for 𝒪 at q = ±1 to prove Conjectures 1 and 2?
2. Is there a combinatorial reason for an oscillation in √n between the counts for even and odd n?
3. With the terms of all roots of unity and the dual terms, the sum is within about 1 of OE(n) for n ≤ 6000 (§4), but not exact by rounding. Is there an exact formula of Rademacher type? The dual terms show that it cannot consist of the primary terms alone, and their series diverge, so it would need a prescription for summing them. Why is the dual series at a root of even order the function 𝒪 itself, at ζ̄·p_N? (Answered at q = −1, numerically in addendum v226 and with proofs in v227 to v229: two combinations of the functions G(±i; q) that make up 𝒪(−q), with series in the dual nome, are the Borel sums of the two saddle series; so in each half-plane the leading exponential carries 𝒪(−p) and the other one the second series A₃(p) of the exact identity, and the state integrals of that identity are single saddles on one side of the real axis. A proof of this one statement would give the dual factor at q = −1. Addendum v227 proves half of it: the combination that carries the smaller exponential is the integral of one function over one line through one saddle, with the size and the leading term of the second saddle series, uniformly up to the imaginary axis; so G(−i; q) and 𝒪(−q) are −o₁(p)/e₁(p) and ½(1 + i)·𝒪(−p)/e₁(p) times G(i; q) up to exponentially small terms, where e₁, o₁ are the parts with even and odd n of the dual series. Addendum v228 proves the other half as an asymptotic expansion: G(i; q) = e₁(p)·√(2/√3)·e^{iV/(2τ)}(Σβ_jτ^j + O(|τ|^J)) uniformly when τ → 0 with |p| ≤ p₀ < 1, and therefore 𝒪(−q) = ½(1 + i)·𝒪(−p)·√(2/√3)·e^{iV/(2τ)}(Σβ_jτ^j + O(|τ|^J)) plus the smaller exponential times A₃(p): at q = −1 the dual factor on the leading exponential is proved to be 𝒪(−p), to all orders. Addendum v229 sharpens the error: with about 0.35/|τ| terms of the series it is at most a constant times e^{−0.362/|τ|}, uniformly in p (observed: about e^{−Cl₂/|τ|}, the size of the smallest term). Open there: that the combinations are Borel sums exactly, and the same question at the other roots of even order. In the literature this is the structure of a holomorphic quantum modular form (Garoufalidis and Zagier): a series in q equals series in the dual nome times state integrals. For integer parameters Fantini and Wheeler (arXiv:2410.20973) prove that such integrals are the Borel sums of their saddle series; our integrals have half-integer parameters and are not covered by their statement, and a search of 14 Dec 2026 did not find the series 𝒪 or the factor 𝒪(−p) there. So the law at q = −1 is a new case of a known mechanism. The tool of the proofs is known as well: the quotient of the infinite product by a product in the dual nome is Faddeev's quantum dilogarithm, and its form as a Laplace integral along a ray that may be turned is Theorem 1.3 of [GK] (for real arguments also Theorem 3.8 of [AM]; both found on 14 Dec 2026, after the proofs were written, and read in full). What the proofs add is its use on lines of steepest descent with bounds uniform up to the imaginary axis.)
4. For N odd the numbers (√5/2)·|c₀(ζ)|² over the roots of order N have integer sum and product for N ≤ 15 (2; 5, 5; 11, 13; 15, 19; …). Is there a closed formula for c₀(ζ), as for the cyclic quantum dilogarithm in [GZ]?

## 7. How to check

`psi_star/v45/formal.py` (exact coefficients, no external modules) and `psi_star/v45/t1_test.py` (the tables above; needs mpmath) run in a few seconds. `psi_star/v43/j1_jang.py` checks the state-integral formula by numerical integration. `psi_star/v46/a1_andrews.py` checks Ramanujan's four identities to q³⁰⁰⁰. `psi_star/v47/c1_theta.py` is the table for Conjecture 2, and `psi_star/v47/f1_fmrs.py` the comparison with the constants of [FMRS]. For the exact formula at q = 1 and the Galois-conjugate term: `psi_star/v49/q1_conjugate.py` and `k2_dual1.py`. For §2a: `psi_star/v48/roots.py` computes the expansion at any root of unity (needs python-flint), `s2_rule.py` tests it against direct sums, `c1_closed.py` gives the closed forms, and `n1_counts.py` is the table of §4 (about 20 minutes).

## References

- [A] G. E. Andrews, Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions, Adv. Math. 53 (1984), 55–74.
- [AM] M. Aljanabi, K. Mondal, Quantum modularity and resurgence of the q-Pochhammer symbol, arXiv:2611.36965 (2026).
- [FMRS] A. Folsom, J. Males, L. Rolen, M. Storzer, Oscillating asymptotics and conjectures of Andrews, arXiv:2305.16654v5 (2026).
- [GK] S. Garoufalidis, R. Kashaev, Resurgence of Faddeev's quantum dilogarithm, IRMA Lect. Math. Theor. Phys. 33 (2021), 257–271; arXiv:2008.12465.
- [GZ] S. Garoufalidis, D. Zagier, Asymptotics of Nahm sums at roots of unity, Ramanujan J. 55 (2021).
- [J] M.-J. Jang, Asymptotic behavior of odd-even partitions, Electron. J. Combin. 24 (2017), P3.62; arXiv:1703.01837.
- [KKSW] J. Kalita, D. Kundu, M. Storzer, X. Wang, On a conjecture of Andrews and almost alternating sign patterns, arXiv:2607.01210 (2026).
- [Z] D. Zagier, The dilogarithm function, in: Frontiers in Number Theory, Physics, and Geometry II, Springer, 2007, 3–65.
