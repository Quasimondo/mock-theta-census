# The Maass forms of Bringmann, Lovejoy and Rolen: two q-series for every component, and the negative halves for k = 2 (v1)

Consolidated from addenda v104–v122, v125, v128 and v131–v143 of this repository, with the definitions of v101 §1 and v103 §1 (3 Dec 2026; v110–v114 added the same evening, v115–v122, v125 and v128 on 4 Dec, v131 to v142 on 5 Dec, v143 on 6 Dec). §0 was written by Claude Fable 5.2 at the request of Mario Klingemann. The proofs are by Claude Fable 5.2; a note by another model on the valence bound (v106), two reviews by another model (v105, v107) and the notes by another model that contain the statements of v117 and v119, all passed on by Mario Klingemann, are credited where they enter.

**Status.** Every proof below was written by one AI model. No statement has been verified by a mathematician. A second model (Claude Opus) rechecked numerically, with its own code, the statements of v104–v108 that its notes at the top of those addenda list; it read the proofs and did not check them line by line. Not checked by it: Corollary 9, the proof details (D1)–(D4) of Theorem 113, Observation M15 for k = 3, 4, the ternary space of v105 §5, the derivation of (†) in v108 §2, and all of v109 to v112, v121, v122, v125, v128, v137 to v140 and v143 (v113 to v120 it spot-checked on 4 Dec, v131 to v136 and v141 on 5 Dec, v142 on 6 Dec, see the notes there). A third model (ChatGPT) read the proofs of Theorems 122, 123 and of Lemma P102, and then of Lemma P90, Theorem 120 and the lemmas of v16, v19 underneath; it found two constants rounded the wrong way and a missing case in the proof of Lemma P90 (ii), which are corrected in the text reproduced here (v123, v124); it then read v121 to v124 as a whole and found a gap in Step 3 of the proof of Theorem 124, which is repaired in the text reproduced here (v126), and then two slips in the tail of Step 5 as written out there (v127). On 5 Dec it read v131 to v135 as one chain in this document and reported no gap; it had taken part in that work (v131, v132, v134, v135), so this is a second reading by a participant, and it did not rerun the scripts. "Proved" means that a complete argument is written; "proved, given X" names what is used from outside the argument; "verified" means exact power series to the stated order, or numerics to the stated precision.

**What this document is.** One account of what was found between 1 and 3 Dec 2026 about the vector-valued Maass forms that K. Bringmann, J. Lovejoy and L. Rolen attach to their series F₁(k, ℓ; q) and F₃(k, ℓ; q) (*On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783; "the paper" below). §0 states the results once, in one notation, with the chain of dependencies, the one conjecture, and the step that is missing for its proof at k = 2. Parts 1–7 are the proofs, taken unchanged from the addenda and put in logical order; headings are demoted and prefixed with their source, e.g. "[v105 §1]". The main document of the repository is `docs/zfamily-theorems-v1.md`; this one continues its topic "the member y = q" (addenda v85–v103, not consolidated) and can be read without it, given the three facts listed in §0.1.

---

## 0. Results and map

### 0.0 In brief

- **Two q-series for every component (all k; Theorem 113, Corollary 9; proved, given Lemma 3.1 of the paper and Bailey's lemma).** The vector of Maass forms for F₁(k, ·) and F₃(k, ·) has k(k+1) components (α, β). The paper gives q-hypergeometric series for the positive coefficients of 2k of them (α = 2k + 1: F₁; α = 1: F₃). Here every component gets two: A_α and B_α, the series of F₃ and F₁ with one more Laurent polynomial in qⁿ in the summand. Each equals ∓ the series of positive coefficients up to an explicit Laurent polynomial in q.
- **A conjecture for the negative coefficients (all k; Observation M15, which contains M11).** Read the same series at q = 1/Q, sum over n first, and replace the divergent sums over n by the lattice values u_j of the case k = 1. The result is ± the series of negative coefficients of the same component, up to the same Laurent polynomial read at 1/Q. Verified as exact power series for all 38 components with k = 2, 3, 4, each with both series: 76 identities (to Q³⁰⁰ for k = 2, 3, to Q¹⁰⁰ for k = 4). For k = 1 it is a theorem (v96). Not proved for k ≥ 2.
- **k = 2: the rule collapses (Theorems 111, 114, Lemma P83; proved).** For each of the six components the multiple sum of the rule is a combination of two single sums over the lattice values, with Rogers' four series z₀₀, z₀₁, z₁₀, z₁₁ as coefficients; the 2 × 2 matrix of these coefficients has determinant 1.
- **k = 2: the homogeneous part is modular (Theorems 112, 115–118, Corollary 8; proved, given three classical inputs and an exact computation).** Along the three-term relation of k = 1 the rule is 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*. The pairings behind 𝒜\*, ℬ\* are characters of the Virasoro minimal model M(5,7), and (Q)∞𝒜\*, (Q)∞ℬ\* are single theta series of modulus 35, for all six components (twelve identities, proved through the valence formula on Γ(840)). The classical identities of Schur and Rogers that enter are proved in the notes.
- **k = 2: the homogeneous part has the right transformation (Theorem 119; proved, given classical formulas, by an exact computation in ℚ(ζ₁₄₀)).** The 6 × 2 matrix m of theta quotients built from 𝒜\*, ℬ\* intertwines the transformation matrices of the vectors of k = 1 and k = 2: m(z)W₁ = W₂m(−1/z).
- **What is missing for k = 2.** One relation, (†) of §0.2 E, for the six remainders 𝒞\*. It is equivalent to the conjecture for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) (Corollary 10): no further hypothesis is needed, and (†) is no weaker than the conjecture. (†) is not proved, and I see no short route to it (§0.5). The route through state integrals was followed two steps (Theorems 120, 121); it leads to an exact formula with a correction term, not to (†). At the points where the formula meets k = 2 the correction contains Ramanujan's tenth order mock theta functions (Lemma P93).
- **k = 3: the same structure (Theorems 125, 126, proved; Theorems 127 to 129, proved; Theorem 130, proved, given the q-Gauss sum; Observation M26 (d): Theorem 136 for k = 4, numerical for k = 5).** The triple sum of the rule collapses to three single sums over the lattice values of k = 1, with coefficient series that are theta quotients of modulus 28 in Q^{1/2} and of modulus 14 in Q; the 3 × 3 matrix has determinant −1, and the conjecture for k = 3 is equivalent to three identities for single sums. The homogeneous parts are characters of the minimal model M(5,9) at the nome Q^{1/2}, where k = 2 has M(5,7) at the nome Q. Numerically the collapse to k single sums persists for k = 4, 5. So the structure found for k = 2 belongs to the family, and the relation that is missing for k = 2 is the first of a family of relations of one kind.

### 0.1 Setting and notation

**The paper's objects (literature, read).** k ≥ 1, 1 ≤ ℓ ≤ k, χ = ℓ − 1. H_n(k, ℓ; b; q), b ∈ {0, 1}, are the polynomials of (1.1) of the paper (written out in Part 1; H_n(1, 1; b; q) = 1), and

  F₁(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ H_n(k, ℓ; 0; q),   F₃(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2} (q)_{n−1} H_n(k, ℓ; 1; q).

**Components and cone sums.** p = 2k + 3, p′ = 2k + 1, β = 2k − 2ℓ + 1. A component is a pair (α, β) of odd integers with 1 ≤ α ≤ 2k + 1, 1 ≤ β ≤ 2k − 1. With X = 2pn + α, Y = 2p′ν + β (n, ν ∈ ℤ) and Q(a) = α²/(8p) − β²/(8p′):

  𝒩⁺(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν} q^{X²/(8p) − Y²/(8p′) − Q(a)},   𝒩⁻(Q) = Σ_{|X| ≤ |Y|} w·(−1)^{n+ν} Q^{Y²/(8p′) − X²/(8p) + Q(a)}   (w = ½ on |X| = |Y|, else 1).

Both have integer exponents. q is the variable of the positive coefficients and Q that of the negative ones: in the period picture of v99, 𝒩⁺ is read at q = e(x) for Im x > 0 and 𝒩⁻ at Q = e(−x) for Im x < 0, so Q plays the role of 1/q. (x)ₙ = (x; q)ₙ or (x; Q)ₙ according to the side.

**Three facts from earlier addenda, used as given.**

- (F1) *The vector (Theorem 108 of v99; proved there, given Zwegers' theorem as quoted in the paper and the paper's criterion).* q^{Q(a)}𝒩⁺ and Q^{−Q(a)}𝒩⁻ are the series of positive and of negative coefficients of a Maass form u_{α,β} of eigenvalue ¼, and the vector U_k = (u_{α,β}) satisfies U_k(−1/τ) = W_k·U_k(τ) with W_k = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)). The forms of the paper are α = 2k + 1 (𝒩⁺ = F₁(k, ℓ; q)) and α = 1 (𝒩⁺ = −F₃(k, ℓ; q)).
- (F2) *The lattice values of k = 1 (Theorems 94, 103 of v92, v96; proved there, given the chain of v96 §4).* Power series u_j ∈ ℚ[[Q]], j ∈ ℤ (the coefficients are half-integers: u₀ = Q/2 + Q² + Q³/2 + …), with u₀ = ½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}, the three-term relation u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}, and u₀ = −𝒩⁻_{(3,1)}, u₋₁ = −Q·𝒩⁻_{(1,1)} for k = 1. So u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ for κ ≥ 0 with polynomials a_κ, b_κ, c_κ in Q (Part 1), and Λ denotes the functional Λ[x^κ] = u_{−κ} on power series in x.
- (F3) *The period relation (Theorem 109 of v99 and Lemma P71 of v94; proved there, given (F1)).* Used only in §0.2 E and §0.5.

**The rule (definition; v101).** At q = 1/Q the summands of the series below are Q^{−n(n+1)}(Q)ₙ, resp. Q^{−n²}(Q)_{n−1}, times a Laurent polynomial in Qⁿ with coefficients in ℤ[Q, Q⁻¹]. The rule sums over n first and puts, for all j ∈ ℤ,

  Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}(Q)ₙ := u_j,   Σ_{n≥1} Q^{jn}·Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}.

For a series S of the two families below, rule(S) is the resulting sum over the remaining indices; it is a formal power series in Q in all cases computed (for k = 2 this is part of the proof of Theorem 111, for F₁(3, ℓ) and F₃(3, ℓ) of the proof of Theorem 125; otherwise for k ≥ 3 the convergence is verified, not proved).

**Further notation for k = 2.** Rogers' series z₀₀ = Σ_j Q^{j²}/(Q)_{2j}, z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1}, z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j}, z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1}; N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}), so that N(r, s)/(Q)∞ is a character of M(5,7) up to a power of Q; f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}; T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}); ω(x) = Σ_{s≥0} Q^{s²/4}xˢ/(Q)_s.

### 0.2 The statements

**A. Two series for every component (all k).** Let 𝒯₁, 𝒯₂ be the linear maps on Laurent polynomials in x with 𝒯₁x = x, 𝒯₁[x^{−j}(x)_{j+1}] = x^{−j}(1 − x)(xq^{−j})_{2j+1} and 𝒯₂[x^{−j}(qx)_j] = x^{−j}(xq^{1−j})_{2j} (j ≥ 0). For α = 2j + 3 (j ≥ −1) let φ_α be the Laurent polynomial with 𝒯₁φ_α = x^{−j}(1 + x^α)/(1 + x), and for m ≥ 1 let ψ_m be the one with exponents in [1 − m, 0] and 𝒯₂ψ_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²); they exist and are unique. The first ones: φ₁ = x, φ₃ = 1, φ₅ = x⁻¹ + q⁻¹(1 − x), φ₇ = x⁻² + (q⁻¹ + q⁻²)x⁻¹ − q⁻¹ − q⁻²x; ψ₁ = 1, ψ₂ = 1 + x⁻¹, ψ₃ = x⁻² + (1 + q⁻¹)x⁻¹. Put

  A_α(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n−1)/2} (q)_{n−1} φ_α(qⁿ) H_n(k, ℓ; 1; q),   B_α(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ ψ_m(qⁿ) H_n(k, ℓ; 0; q)   (α = p − 2m).

So A₁ = F₃ and B_{2k+1} = F₁.

- **Theorem 113 (proved, given Lemma 3.1 of the paper and Bailey's lemma).** For |q| < 1: A_α = −Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν} q^{pn²/2 − αn/2 − (p′ν²+βν)/2}(1 + q^{αn}) for odd α ≥ 1, and B_α = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{pn²/2 + αn/2 − (p′ν²+βν)/2}(1 − q^{m(2n+1)}) for α = p − 2m.
- **Lemma P104 (proved; v128, after a note by another model).** φ₁ = x, φ_{2j+3}(x) = x + Σ_{r=0}^{j} q^{−(r+1)(j−r)}[j + r + 2; 2r + 2]·x^{−r}(x)_{r+1} for j ≥ 0, and ψ_m(x) = Σ_{r=0}^{m−1} q^{−r(m−1−r)}[m + r; 2r + 1]·x^{−r}(qx)_r, with Gaussian binomial coefficients. (In the variables x + x⁻¹ and x⁻¹ + qx the images under 𝒯₁, 𝒯₂ are a Newton basis and the targets are polynomials of Chebyshev type.) Hence A_{2j+3} = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}H_n(k, ℓ; 1; q)·[qⁿ(q)_{n−1} + Σ_r q^{−(r+1)(j−r)−rn}[j + r + 2; 2r + 2](q)_{n+r}] and B_{p−2m} = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}H_n(k, ℓ; 0; q)·Σ_r q^{−r(m−1−r)−rn}[m + r; 2r + 1](q)_{n+r}.
- **Corollary 9 (proved, given Theorem 113).** For odd 1 ≤ α ≤ 2k + 1, with d = (α − β)/2 and e = (β − α)/2 (empty sums are 0):

    A_α = −𝒩⁺ − Σ_{i=1}^{d−1} q^{−i(d−i)},   B_α = +𝒩⁺ + Σ_{i=0}^{e} q^{−i(e−i)}.

**B. The conjecture (all k).**

- **Observation M15 (verified exactly: k = 2, 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰; 76 identities; not proved).** For every k ≥ 2, every ℓ and every odd 1 ≤ α ≤ 2k + 1:

    rule(A_α(k, ℓ)) = +𝒩⁻(Q) − Σ_{i=1}^{d−1} Q^{i(d−i)},   rule(B_α(k, ℓ)) = −𝒩⁻(Q) + Σ_{i=0}^{e} Q^{i(e−i)}.

  The cases B_{2k+1} and A₁ are Observation M11 of v101 (the forms of the paper; there verified to Q⁶⁰⁰ for k = 2, 3, and in the contour form of v102 to Q³⁰⁰ for k = 4, 5). With Corollary 9: the pair (series, rule of the series) is (∓𝒩⁺, ±𝒩⁻) up to one Laurent polynomial read at q and at 1/Q.
- **k = 1 (proved, given (F2)).** H_n = 1, the components are (3, 1) and (1, 1), and the four series are B₃ = F₁, A₁ = F₃, A₃ and B₁. The rule gives rule(B₃) = u₀ = −𝒩⁻_{(3,1)}, rule(A₁) = −Q⁻¹u₋₁ = 𝒩⁻_{(1,1)}, rule(A₃) = −u₀ = 𝒩⁻_{(3,1)}, and rule(B₁) = u₀ + u₁ = 1 + Q⁻¹u₋₁ = 1 − 𝒩⁻_{(1,1)} by the three-term relation at j = 1. These are the four formulas of M15 (the Laurent polynomial is 1 in the last and 0 in the others). So for k = 1 the statement is Theorem 103 of v96.
- **What supports it besides the 76 identities.** (i) At every root of unity both sides have the same limit, formally term by term (v101 §0 item 3, given Theorem 107 of v98 and Corollary 6 of v99). (ii) The rule respects the linear relation between the two families: rule(A_α) + rule(B_α) is the Laurent polynomial of A_α + B_α at 1/Q, although the two families use different polynomials H_n. (iii) For k = 2 the homogeneous part of the rule transforms as the conjecture requires (Theorem 119). None of these is a proof.

**C. k = 2: the collapse.** Six single sums over the lattice values:

  𝔲₊ = Σ_{i≥0} Q^{i²−i}u_{−2i}/(Q)_{2i},  𝔲₋ = Σ_{i≥0} Q^{i²}u_{−2i−1}/(Q)_{2i+1}   (α = 5);
  𝔴₊ = Σ_{i≥0} Q^{i²−2i}u_{−2i}/(Q)_{2i},  𝔴₋ = Σ_{i≥0} Q^{i²−i}u_{−2i−1}/(Q)_{2i+1}   (α = 3);
  𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}u_{−2i}/(Q)_{2i−1},  𝔳₋ = Σ_{i≥0} Q^{(i−1)²}u_{−2i−1}/(Q)_{2i}   (α = 1).

- **Theorem 111 (proved).** As formal power series in Q: rule(F₁(2, 1)) = z₀₀𝔲₊ − z₀₁𝔲₋, rule(F₁(2, 2)) = z₁₀𝔲₋ − Q·z₁₁𝔲₊, rule(F₃(2, 1)) = −Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋), rule(F₃(2, 2)) = Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋).
- **Theorem 114 (proved, given Theorem 111).** rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋, rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋.
- **Lemma P83 (proved).** With E, O the even and odd parts of ω and r = Q^{1/2}: E(x)E(rx) − O(x)O(rx) = 1 for all x. At x = 1: z₀₀z₁₀ − Q·z₀₁z₁₁ = 1.
- **One kernel (proved; a comparison of exponents).** The weights of the three pairs of sums are the Taylor coefficients of Q^{1/4}ω(x/Q^{1/2}), Q·ω(x/Q) and Q·x·ω(x/Q). So all six rules are Rogers' series times values of y ↦ Λ[ω(xy)] and of its tilt at y = Q^{−1/2}, Q⁻¹.
- **Equivalent form of the conjecture for k = 2 (proved equivalence).** By Lemma P83 the matrix of Theorem 111 is invertible over ℤ[[Q]], and M11 for F₁(2, 1), F₁(2, 2) is equivalent to

    (★)  𝔲₊ = −z₁₀·𝒩⁻_{(5,3)} − z₀₁·𝒩⁻_{(5,1)},   𝔲₋ = −Q·z₁₁·𝒩⁻_{(5,3)} − z₀₀·𝒩⁻_{(5,1)},

  single sums over the lattice values of k = 1 on the left, the two negative cone sums of k = 2 on the right. The analogues for α = 3 are (★₃) of v105 §3, and for α = 1 the same with 𝔳_±.
- **Lemma P89 (proved).** On the positive side the polynomials are bilinear in the same function at the nome q: H_n(2, 1; 0; q) = E(r)E(−q^{n+1}) + O(r)O(−q^{n+1}) and q^{1/4}H_n(2, 2; 0; q) = O(1)E(−q^{n+1}) + E(1)O(−q^{n+1}).

**D. k = 2: the homogeneous part.** By linearity, rule(S) = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* for each of the six series S = F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ), where 𝒜\*, ℬ\*, 𝒞\* are the formulas of C with a_κ, b_κ, c_κ in place of u_{−κ}.

- **Theorems 112, 115 (proved, given Cauchy's summation).** The six sums of C with a_κ, resp. b_κ, in place of u_{−κ} are, times (Q)∞:

  | α | sums | even κ: with a, with b | odd κ: with a, with b |
  |---|---|---|---|
  | 5 | 𝔲_± | N(1,1), Q·N(3,1) | Q⁴N(4,1), N(2,1) |
  | 3 | 𝔴_± | N(1,2), N(3,2) | Q³N(4,2), N(2,2) |
  | 1 | 𝔳_± | Q²N(1,3), Q·N(3,3) | Q³N(4,3), Q·N(2,3) |

  (The last row uses N(r, s) = N(5 − r, 7 − s).) The second index is s = (7 − α)/2 throughout, and the first is r = 1, 3 for even κ and r = 4, 2 for odd κ: the three values of α are the three values of the second index of the characters χ_{r,s} of M(5,7). (Lemmas P82, P84 are the finite identities behind this; the label "given Schur's identities" in the addenda is discharged by Lemma P88.)
- **Corollary 8 (proved, given Cauchy's summation).** (Q)∞𝒜\* and (Q)∞ℬ\* are combinations z·N − Q^e·z′·N′ of two products of a Rogers series and a character (the table is in Part 5).
- **Theorem 118 (proved, given Cauchy's summation).** Rogers' identities as theta series: (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄. **Lemmas P87, P88 (proved).** The finite identity Σ_λ (−1)^λ Q^{λ(3λ+1)/2}[N; ⌊(N − 3λ)/2⌋] = 1 and Schur's two polynomial identities for the Rogers–Ramanujan polynomials, all by Pascal's rule.
- **Theorems 116, 117 (proved, given Cauchy's summation, the theorem on theta series of lattice cosets, Serre's valence formula, and an exact computation to Q¹⁸⁵⁰⁰).** For the six components of k = 2:

  | series | (Q)∞𝒜\* | (Q)∞ℬ\* |
  |---|---|---|
  | F₁(2, 1) | f(1) + Q³f(29) | −f(15) |
  | F₁(2, 2) | −Q·f(15) | f(13) − Q²f(27) |
  | A₃(2, 1) | f(9) + Q·f(19) | −Q⁻¹f(5) |
  | A₃(2, 2) | −f(5) | Q·f(23) + Q³f(33) |
  | F₃(2, 1) | −f(11) + Q³f(31) | Q·f(25) |
  | F₃(2, 2) | Q²·f(25) | −Q⁻¹f(3) + f(17) |

  The rows of F₁ and F₃ are Observation M14 of v103. The values of a are exactly the odd numbers from 1 to 33 that are not multiples of 7; 15, 5 and 25 occur twice. **Lemma P86 (proved, given Serre's valence formula for the full modular group)** is the bound used: a form of weight 1 on Γ(840) whose translates are holomorphic at ∞ and that vanishes beyond Q¹⁸⁴³² is zero.

**E. k = 2: the transformation, and what remains.** Let Q = e(z), Im z > 0; N_k(z) = (Q^{−Q_k(a)}𝒩⁻_a)_a the vector of negative halves (2 components for k = 1, 6 for k = 2), D_k = diag(e(−Q_k(a))), ε_a = −1 for α = 5 and +1 for α = 3, 1. Define the 6 × 2 matrix and the vector

  m(z)_{a,(3,1)} = −ε_a·e((Q₁(3,1) − Q₂(a))z)·𝒜\*_a,   m(z)_{a,(1,1)} = −ε_a·e((Q₁(1,1) + 1 − Q₂(a))z)·ℬ\*_a,   ĉ(z)_a = ε_a·e(−Q₂(a)z)·𝒞\*_a.

By D every entry of m is a combination of the series Σ_s (−1)ˢe(z(70s + a)²/280) divided by η(z). The conjecture for k = 2 says N₂ = m·N₁ + ĉ.

- **Theorem 119 (proved, given the classical transformation formulas of η and of unary theta series, and an exact computation).** m(z)·W₁ = W₂·m(−1/z) and m(z + 1) = D₂·m(z)·D₁⁻¹. The first is an identity of 204 constants in ℚ(ζ₁₄₀), computed exactly. (As Observation M16 it was first verified to 80 digits.)
- **The remaining relation (derivation, v108 §2; not proved).** Given Theorem 119 and (F3), the relation of the conjecture is equivalent to

    (†)  ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)   (Im z > 0),

  with Ψ_k the period function of the vector of k. **Corollary 10 (proved, given Theorem 119, W₂² = 1 from (F1), and (F2)):** (†) holds for all z in the upper half plane if and only if N₂ = m·N₁ + ĉ. The operator g ↦ g(z) + z⁻¹W₂g(−1/z) is injective, because applying Δ(z) = −z⁻¹W₂Δ(−1/z) twice gives Δ = −W₂²Δ = −Δ; no condition at the cusps and no use of z ↦ z + 1 is needed (an audit by another model, passed on by Mario Klingemann, pointed this out; an earlier version of this document said the hypotheses of the uniqueness argument were not rechecked).

**F. Complements.**

- **Lemma P85 (proved; a computation).** The exponents of the four products in (★)×(Q)∞ are one ternary quadratic form in two coordinate systems: 14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′², and one wall of the cone of k = 2 is a wall of the cone of k = 1. On the half of the lattice points where both measures are supported they have the same sign (verified on a box).
- **Theorem 120 (Observation M17 of v109; proved, given the inversion relation of Faddeev's quantum dilogarithm Φ_b).** ω is a block of a state integral: for Im x > 0, b² = x, Q = e(x), Q̃ = e(−1/x) and all u, ∫ Φ_b(y)e^{−πiy²/2+2πiuy}dy is an explicit factor times EẼ + EÕ + OẼ − OÕ, with E, O the even and odd parts of ω at the nome Q and Ẽ, Õ at the nome Q̃. **Lemma P90 (proved)** is the estimate that closes the contour.
- **Theorem 121 (proved, given Theorem 87 of v86 and the inversion relation).** Insert one of the three off-lattice solutions Ĝ^{(k)} of the equation of k = 1 (v86; all three take the values u_j on the lattice) at z = −e^{−2πb(y−c_b)}. Then the integral, over the boundary of a cone along the two lattice directions, is the same expression with Λ applied to E and O (the rule term ℛ) plus a correction 𝒞_k: the sum over the poles of the solution inside the cone. **Lemma P91 (proved, given Theorem 87 of v86):** in the plane of y the poles of the three solutions lie on the three half-period shifts of the lattice of poles of Φ_b. Their residues are values of ω (derivation, verified): the function Hi of v85, v86 is ω, which is the function H of Theorem 32 of v42. 𝒞_k is not zero for any k, is as large as ℛ or larger, and changes with the contour (verified; **Observation M18**).
- **Lemma P92 (proved).** At the special points u_{j,N} = i(1 − 4N)/(4b) + i(2j + 1)b/4 the arguments are Y = Q^{−j/2}, Ỹ = ±Q̃^{1/2−N}; the factors of ℛ in Q̃ are then Rogers' series at Q̃, and ℛ at N = 0, 1 determines the sums of k = 2 (j = 1: 𝔲_±; j = 2: 𝔴_±; j = 1, 3: 𝔳_±). The relation (★) is equivalent to Λ[ω(sQ^{−1/2}x)] = −ω(sQ^{1/2})·𝒩⁻_{(5,3)} − s·Q^{−1/4}ω(s)·𝒩⁻_{(5,1)} (s = ±1), and to a relation between ℛ at u_{1,N} and the integral of Theorem 120 at u_{−1,N}, u_{0,N} with the two negative cone sums as coefficients (proved equivalence).
- **Lemma P93 (proved; a computation) and Observation M19 (verified to q³⁰⁰).** At the special points the series of 𝒞_k in the nome Q̃ are: for k = 2 the tenth order mock theta functions χ, X at Q̃ and the false theta functions X₁, χ₁; for k = 3 the tenth order functions ψ, φ at Q̃^{1/2} and their sign-twisted companions, which are false theta functions; for k = 1 the same at −Q̃^{1/2}. So 𝒞_k = (series in Q)·(mock) + (series in Q)·(false) there, against ℛ = (sums of k = 2)·(Rogers).
- **Lemma P94 (proved) and Observation M21 (verified to Q¹²⁰).** For k = 2 and j = 1 the two series in Q are the values at ±1 of one double sum, with the inverse of the Andrews–Gordon matrix of modulus 7 as quadratic form. With p = Q^{1/2}: S₊ = (1 − p)[α₊ν(−p) + β₊(1 + 2ψ(p))] + γ₊ with the third order mock theta functions ν, ψ and products α₊, β₊ of modulus 14 in Q; S₋ is the same with false theta functions. The remainders γ_± are sums of Laurent polynomials against the weights of ω and are not identified. This is the pattern rule = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* of k = 2 once more, with third order mock theta functions in the place of the lattice values of k = 1.
- **Lemma P95 (proved).** The recurrence behind this split has a second distinguished solution ℱ̃, the one that is a power series in 1/y, with ℱ̃(1) = −(1 − p)ν(p) and ℱ̃(1/p) = −(1 − p)(φ(p) − 1). ℱ − ℱ̃ = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞), a theta quotient; at y = 1, 1/p this gives ν(p) + ν(−p) and φ(p) + 2ψ(p) as products. So S_± = (modular) + G′(±1) with one explicit double sum G′. For the equation of k = 1 there is no solution in powers of 1/z (the resonance of v89), so this move does not carry over to (†) as it stands.
- **Lemma P96 (proved), Observation M22 (verified) and Corollary 11 (derivation).** G′(ε) = (1 − p)·Σ_{n,s≥0} (−ε)^{n+1}p^{n+sn+s(s+3)/2}(p; p²)_n/(p²; p²)_s, a sum over values of ω off the lattice. At roots of unity of odd order G′(±1) grows with the real exponent (π²/6)(3/10)/(k²t). At those of even order, on rays tilted by α against the radius, G′(±1) and S_± grow like exp(2Cl₂(π/3)·sin|α|/(k²|t|)): an imaginary exponent, the volume of the ideal tetrahedron, measured to four digits. Near x = 1 this is the law of ψ₁\* near x = 0 (Theorem 19 of v28). Given the measured law, S_± and G′(±1) are not modular, mock modular or false theta objects, nor finite sums of products of such. A fit to Hecke-type and Appell–Lerch sums, run for the record, finds nothing.
- **Lemma P97 (proved) and Observation M23 (verified; proved in part by Theorems 122 to 124, see the bullets below).** Where the tetrahedron comes from. At p = −e^{−t} the blocks of both sums are a_n = ½Σ_σ (1 − σi(−1)ⁿ)·W(σi·p₀^{n+1}), values of ω at imaginary argument. The saddle-point equation of W is x² − x + 1 = 0, with the action ±i·Cl₂(π/3): W(σi·Q^c) = 2^{1/2}3^{−1/4}·e^{−σiπc/3}·exp(σi·Cl₂/T)·(1 + O(t)), T = 2t (for the block that decays on a tilted ray only away from the tangent, tan|α| < π²/Cl₂; see Theorem 122). On tilted rays G(ε) and G′(ε) are 𝔄_ε^σ·exp(σi·Cl₂/T)·(1 + O(t)) with one explicit amplitude. All of this agrees with direct summation to corrections that halve with |t|. None of it was proved in v116; the formula for W is a theorem on the rays 1.107 ≤ |α| < π/2 (Theorems 122, 123), and the formulas for G(±1), G′(±1) on the ray arg x = arctan ½ with o(1) in place of O(t) (Theorem 124). The real exponent 5/7 of G′(1) is the action (5/14)·π²/6 at a stationary point on y³ + y² − 2y − 1 = 0.
- **Lemma P98 (proved; after notes by another model).** G′(ε) = −ε(1 − p)·F(ε, p) for the two-variable function F(T, Y) = Σ (−T)ⁿpⁿ(p; p²)_n·ω₀(Ypⁿ), which satisfies two functional equations, is meromorphic in T with simple poles at T = −p^{−r}, and becomes entire after multiplication by (−Tp; p)∞. The member F₁(T) = F(T, p) satisfies a q-difference equation of order four in T whose inhomogeneous terms are Ω₁ + (p² − p)T·Ω₀ with Ω₀ = ω₀(1), Ω₁ = ω₀(p); so F₁ = Ω₁U + Ω₀V with two series U, V with coefficients in ℤ[p]. The family 𝔉(z, y; q) of this project has order two and one inhomogeneous term.
- **Theorem 122 (proved, given Theorem 120 and the lemmas of v16, v19), Lemma P99 (proved), Corollary 12 (proved, given the Lemma of v28).** The integral of Theorem 120 at the imaginary arguments, by Laplace's method on the line Im w = 2π/3: with A_c = W(i·Q^c), B_c = W(−i·Q^c) and the even and odd parts Ẽ, Õ of the dual series at Ỹ_c = −i·e^{2πic}·Q̃^{1/4}, A_c·Ẽ + B_c·Õ = 2^{1/2}3^{−1/4}·e^{−iπc/3}·exp(i·Cl₂(π/3)/t)·(1 + O(|t|)) for x → 0, 0 < arg x ≤ arctan ½. With the Wronskian identity ω₀(Y)ω₀(−pY) + ω₀(−Y)ω₀(pY) = 2 this gives max(|B_n|, |B_{n+1}|) ≥ 2^{−1/2}3^{1/4}·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)): the growing blocks grow at least at the rate of the tetrahedron. So ω₀(±1), ω₀(±p) are not all of modular growth at p = −1. Observation M23 (a) is corrected for the decaying block near the tangent. The asymptotics of the growing block itself, and the law for G′(±1) and S_±, remain open.
- **Lemma P100 (proved; after a note by another model) and Observation M24 (verified).** U = ½[ω₀(−1)F(T, p) + ω₀(1)F(−T, −p)] and V = ½[ω₀(−p)F(T, p) − ω₀(p)F(−T, −p)]; X_n, Y_n, U, V in closed form with Gaussian binomial coefficients; the operator of order four has the slopes 1/3 (three times) and 1 at T = 0. U(±1), V(±1) grow like (p; p²)∞ times a growing block, so the two terms of F₁ = Ω₁U + Ω₀V cancel to leading order.
- **Theorem 123 (proved, given Theorem 120 and the lemmas of v16, v19), Corollary 13 (proved, given Theorems 122, 123 and the Lemma of v28).** The growing block. With N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c), the combination that Theorem 120 gives at the parameter shifted by iπ: N_c = 2^{1/2}3^{−1/4}·e^{iπc/3}·exp(−i·Cl₂(π/3)/t)·(1 + O(|t|)) for x → 0, 0 < arg x ≤ arctan ½. The proof shifts the variable by 2πi, which turns the integral into that of Theorem 122 with a kernel 1/(1 + ξ²), and applies Laplace's method at the second saddle point, −2πi/3. On every ray in that range this gives both blocks: B_c = W(−i·Q^c) has the asymptotics of N_c, and A_c = W(i·Q^c) is the formula of Theorem 122 plus i·2^{1/2}3^{−1/4}·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t). So each of ω₀(±p^{n+1}), in particular each of ω₀(±1), ω₀(±p), lacks modular growth at p = −1. Open is only the passage to the infinite sums G′(±1), S_±.
- **Lemma P101 (proved, given the theorem of Phragmén and Lindelöf), Lemma P102 (proved, given the estimates in the proofs of Theorems 122, 123), Theorem 124 (proved, given Corollary 13, Lemmas P102, P95 and two inequalities, which Lemma P103 certifies), Corollary 14 (proved, given these and the Lemma of v28), Observation M25 (verified).** One ray is enough: if f has modular growth at the cusp and |f| ≤ C·|x|^{−B}·e^{K/|t|} on the radius, then limsup |t|·log|f| ≤ K·sin ε on every ray. On the ray arg x = arctan ½: G(±1) = 𝔄_±·exp(−i·Cl₂(π/3)/t)·(1 + o(1)) and the same for G′(±1), with 𝔄_± = (κ/2)·[1/(1 ∓ ½e^{−iπ/6}) − i/(1 ± ½e^{−iπ/6})], κ = 2^{1/2}3^{−1/4}. The proof splits the sum over r: fixed r by Corollary 13; r up to 0.4/|t| by the contours of Theorems 122, 123, on which the factor e^{cv} has modulus 1 at the saddle point for real c, with the bound 2^{−r/2} for the coefficients (from a note by another model); the rest by absolute values, which is where the two inequalities enter. **Lemma P103 (proved, given the interval arithmetic of mpmath; computer-assisted)** certifies them: enclosures of the two functions at grid nodes, analytic bounds on the cells, an adaptive grid; the bounds are 0.8168, 0.2650, 1.5116 against 0.82, 0.27, 1.6. On the radius |G(±1)| ≤ C·|t|⁻¹·e^{π²/(6|t|)} and |G′(±1)| ≤ C·|t|⁻²·e^{11π²/(60|t|)}, and (π²/6)·sin ε, (11π²/60)·sin ε are below Cl₂·cos ε on that ray. So S₊, S₋, G′(1), G′(−1) do not have modular growth at Q^{1/2} = −1 and are not modular, mock modular or false theta objects, or finite sums of products of such. Near the tangent the largest terms of the double sum exceed the sum exponentially (at 2° by exp(0.6/|t|)), so there the bound by absolute values fails.
- **Observation M20 (verified to 10⁻²⁴).** The regularised sums 𝒰_μ of v89 take the lattice values on average over the directions μ and Q/μ; the three solutions of v86 are the self-paired members of this family.

**G. k = 3 (v125).** r = Q^{1/2}; ⟨X⟩ is the part of X ∈ ℚ((r)) in integer powers of Q; χ = 0, 1, 2 for ℓ = 1, 2, 3. Coefficient series: Z₁(r) = Σ_t r^{2t²}(−r; Q)_t/(Q)_{2t}, Z₂(r) = r·Σ_{t≥1} r^{2t²−2t}(−r; Q)_t/(Q)_{2t−1}, Z₃(r) = r·Σ_t r^{2t²+2t}(−r; Q)_t/(Q)_{2t}; ζ₁ = Σ_a Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1}, ζ₂ = Σ_a Q^{a²}(−Q; Q)_a/(Q)_{2a}, ζ₃ = Q·Σ_a Q^{a²+2a}(−Q; Q)_a/(Q)_{2a+1}. Lattice sums: 𝔘(r) = Σ_i r^{i²−2i}(−r; Q)_i u_{−2i}/(Q)_{2i}, 𝔘° = Σ_i Q^{i(i−1)/2}(−Q; Q)_i u_{−2i−1}/(Q)_{2i+1}; 𝔙(r) = Σ_i r^{i²−4i}(−r; Q)_i u_{−2i−1}/(Q)_{2i}, 𝔙° = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}u_{−2i}/(Q)_{2i−1}.

- **Theorem 125 (proved).** rule(F₁(3, ℓ)) = (−1)^χ·(⟨Z_ℓ(r)𝔘(r)⟩ − ζ_ℓ𝔘°) and rule(F₃(3, ℓ)) = (−1)^{χ+1}·(⟨r⁻³Z_ℓ(r)𝔙(r)⟩ − ζ_ℓ𝔙°), as formal power series in Q. In the coefficient of u_{−κ} the sum over the difference of the two inner indices is a q-binomial sum restricted to one parity; it is half the sum of two finite products, each of which splits into a factor in κ and a factor in the remaining index.
- **The matrix and the form (★₃) (proved).** With Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} and 𝔘 = 𝔘_e + r·𝔘_o: (R_{3,1}, −R_{3,2}, R_{3,3})ᵀ = 𝐙·(𝔘_e, Q·𝔘_o, −𝔘°)ᵀ with 𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ). The constant term of det 𝐙 is −1, so 𝐙 is invertible over ℤ[[Q]], and M11 for F₁(3, ℓ), ℓ = 1, 2, 3, is equivalent to (𝔘_e, Q·𝔘_o, −𝔘°)ᵀ = 𝐙⁻¹·(−𝒩⁻_{(7,5)}, 𝒩⁻_{(7,3)}, −𝒩⁻_{(7,1)})ᵀ. The six middle components (α = 5, 3) have the same coefficients with shifted lattice values.
- **Observation M26 (proved in part: (a) is Theorem 126; (b) is Theorems 127 to 129; (c) is Theorem 130; (d) is Theorem 136 for k = 4 and numerical for k = 5).** (a) det 𝐙 = −1. (b) (Q)∞Z_ℓ(r) = r^{[ℓ>1]}Σ_n (−1)^{⌊n/2⌋}r^{n(7n+c_ℓ)/2} with c_ℓ = −1, −5, 3, and (Q)∞ζ_ℓ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞, (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞. (c) With a_κ, b_κ in place of u_{−κ} the sums 𝔘, 𝔘°, 𝔙, 𝔙° are (−r; Q)∞/(Q)∞ or (−Q; Q)∞/(Q)∞ times numerators of characters χ_{ρ,σ} of M(5,9) at the nome r, with σ = (9 − α)/2 and ρ = 1, 3 (with a, b) for 𝔘 and ρ = 4, 2 for 𝔘°. (d) For k = 4, 5 the coefficients of u_{−κ} in R_{k,ℓ}, 1 ≤ ℓ ≤ k, span a space of dimension ⌈k/2⌉ on even κ and ⌊k/2⌋ on odd κ (60 digits, two values of Q).
- **Theorem 126 (proved; v131, from a proof by another model).** Let A_±(x) = Σ_n Q^{n²}(∓r; Q)_n·xⁿ/(Q)_{2n}, E = ½(A₊ + A₋), O = (A₊ − A₋)/(2r), C(x) = Σ_n Q^{n²}(−Q; Q)_n·xⁿ/(Q)_{2n+1}. Then E(x) − O(Qx) − (1 + Qx)E(Q²x) + O(Q³x) = 0, Q·O(x) − E(Qx) − Q(1 + Qx)O(Q²x) + E(Q³x) = 0 and C(x) − C(Qx) − Q(1 + x)C(Q²x) + Q·C(Q³x) = 0; the determinant D(x) with the rows (E(x), O(x), C(Qx)), (Q·O(x/Q), E(x/Q), C(x)), (Q·O(Qx), E(Qx), Q·C(Q²x)) satisfies D(Qx) = D(x), so D(x) = D(0) = −1 for all x; and det 𝐙 = D(1) = −1, 𝐙⁻¹ = −adj 𝐙. This is the argument of Lemma P83 one size up, and it uses no theta identity. The three product formulas for (Q)∞ζ_ℓ in Observation M26 (b) are Rogers' identities of modulus 14 (classical, from memory).
- **Lemma P107 (proved; v132).** For a sequence α let B_n(α) = Σ_{j=0}^{n} α_j[2n; n−j], T_n = Σ_{k≤n} Q^{−k²}α_k, α′₀ = α₀, α′_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1}. Then B_n(α′) = Qⁿ·B_n(α): a Bailey pair (α, β_n) relative to 1 gives the pair (α′, Qⁿβ_n).
- **Theorem 127 (proved, given Theorem 128; v132, joint work with another model).** With s_m = (−1)^{⌊m/2⌋}: (Q)∞Z₁ = Σ_n s_n r^{n(7n−1)/2}, (Q)∞Z₂ = r·Σ_n s_n r^{n(7n−5)/2}, (Q)∞Z₃ = r·Σ_n s_n r^{n(7n+3)/2}, the formulas of Observation M26 (b) for Z_ℓ; each Z_ℓ is (r²⁸; r²⁸)∞/(Q)∞ times a sum of two triple products of nome r²⁸. Z₁ and Z₃ are limiting Bailey sums for β_n = 1/((r; Q)_n(Q²; Q²)_n) and Qⁿβ_n; Z₂ = Z₁ + Z₃ − S₂ by the equation of Theorem 126, and S₂ is the sum for Q^{2n}β_n. The pairs for Qⁿβ_n and Q^{2n}β_n follow from I(3) by Lemma P107, and I(3) is Theorem 128.
- **Theorem 128 (proved; v133).** The Bailey pair I(3): with α₀ = 1, α_n = s_n r^{n(3n−1)/2} − s_{n−1}r^{n(3n+1)/2}, Σ_{j≤n} α_j[2n; n−j] = (−r; Q)_n for all n. Proof: the recurrence of (−r; Q)_n in n becomes, by Lemma P107 and the relation between [2n−2; n−1−j] and [2n; n−j], the identity (Qⁿ + Q⁻ⁿ − r⁻¹)α_n = 2α′_n − r⁻¹α″_n between explicit sequences, six monomials on each side. No summation theorem and no table is used.
- **Theorem 129 (proved; v134, joint work with another model).** Rogers' identities of modulus 14: (Q)∞ζ₁ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₂ = (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₃ = Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞. One Bailey pair, Σ_{j≤n} η_j[2n; n−j] = (−Q; Q)_n with η_{2j} = (−1)ʲQ^{j(3j−1)}(1 + Q^{2j}), η_{2j+1} = 0, proved as Theorem 128 is; with G_c = Σ Q^{n²+cn}/((Q)_n(Q; Q²)_n): ζ₂ = G₀, ζ₃ = G₀ − G₁, ζ₁ = (1 + Q⁻¹)G₁ − Q⁻¹G₂ (the last by the equation of C in Theorem 126), and G₁, G₂ by Lemma P107. So all nine entries of 𝐙 are theta quotients, proved from the definitions.
- **Lemma P108 (proved, given the q-Gauss sum, classical; v135).** For every integer a, with Π_r = (−r; Q)∞/(Q)∞ and Π_Q = (−Q; Q)∞/(Q)∞: Σ_i r^{i²}(−r; Q)_i/((Q)_{i−a}(Q)_{i+a}) = r^{a²}Π_r; Σ_i Q^{i(i+1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = Q^{a(a+1)/2}Π_Q; and the sums with the weights of 𝔙 and 𝔙°, H_a = Σ_i r^{i²−2i}(1 − Q^{2i+1})(−r; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = r⁻¹(r^{(a−1)²} + r^{a²} + r^{(a+1)²} + r^{(a+2)²})Π_r and K_a = Σ_i Q^{i(i−3)/2}(1 − Qⁱ)(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = Q⁻¹(Q^{(a−1)(a−2)/2} + Q^{a(a−1)/2} + Q^{a(a+1)/2} + Q^{(a+1)(a+2)/2})Π_Q.
- **Theorem 130 (proved, given Lemma P82 and the q-Gauss sum; v135, joint work with another model).** The eight pairings of Observation M26 (c): 𝔘[a] = Π_r·N(1,1), 𝔘[b] = Π_r·r·N(3,1), 𝔘°[a] = Π_Q·Q³·N(4,1), 𝔘°[b] = Π_Q·N(2,1), 𝔙[a] = Π_r·r³·N(4,4), 𝔙[b] = Π_r·N(2,4), 𝔙°[a] = Π_Q·N(1,4), 𝔙°[b] = Π_Q·Q⁻¹·N(3,4). The expansions of Lemma P82 turn each pairing into a sum over j of differences of the sums of Lemma P108.
- **Observation M27 (verified in v136; proved: (a) is Theorem 135, (b), (c) are Corollary 17, (d) is Theorem 136; with another model).** k = 4. Let T_ℓ[s, κ] be the part of the rule for F₁(4, ℓ) with j = s and coefficient u_{−κ}; it is (−1)ˢQ^{F}P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s), M = (s + κ − χ)/2, with a finite double sum P of two q-binomials. For each parity of κ the rows T_ℓ[s, ·], over all ℓ and s, span a space of dimension 2 (exact at two rational Q for s ≤ 20, κ ≤ 25). Basis for ℓ = 1: w_i = Q^{i²−i}P_{i,2i}/(Q)_{2i}, w′_i = Q^{i²−i+1}P_{i+1,2i}/((Q)_{2i}(Q)₂) for κ = 2i; v_i = −Q^{i²}P_{i+1,2i+1}/((Q)_{2i+1}(Q)₁), v′_i = −Q^{i²+2}P_{i+2,2i+1}/((Q)_{2i+1}(Q)₃) for κ = 2i + 1. So the collapse for k = 4 has the form of Theorem 125 term by term, with four kernel weights that are the weight of k = 2 times polynomials in 1/Q; these are not hypergeometric terms. The coefficient series are identified numerically in Observation M28.
- **Lemma P109 (proved; v137).** With w = 1/z, R_n = Σ_a Q^{2a²}wᵃ[n; 2a], S_n = −Σ_a Q^{2a²−2a+1}wᵃ[n; 2a−1], F_m = wᵐΣ_d Q^{(2m+1)d}R_d/(Qw; Q)_{2d}, H_m = wᵐΣ_d Q^{(2m+2)d}S_d/(Qw; Q)_{2d}: (a) Σ_{i≥−m} zⁱK(i, m) = F_m/(1 − z) for K(i, m) = P_{i+m,2i}, and the same with J = K − L and H_m, where L has [d+1; 2a] in place of [d; 2a]; (b) R_{d+1} = (1 + Q)R_d − Q(1 − Q^{2d−1}w)R_{d−1}; (c) F_{m+2} = (1 + Q)F_{m+1} − Q(1 − Q^{2m+1})F_m − Q^{2m+2}H_m + Qwᵐ(1 − w)(1 − w/Q) and H_{m+2} = (1 + Q)H_{m+1} − Q(1 − Q^{2m+2})H_m − Q^{2m+4}F_{m+1}; (d) F₁ = F₀ − H₀ − (1 − w) and H₁ = (1 + Q)H₀ − Q²F₀, each by a telescoping certificate.
- **Theorem 131 (proved, given Lemma P109; v137, with another model).** For all i, m ≥ 0 the four relations of Lemma P109 (c), (d) hold for K(i, m), J(i, m) in place of F_m, H_m without the inhomogeneous terms. Hence K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0)) with C_m = K(0, m), D_m = K(1, m): the array has rank exactly 2. K(i, m)(Q) = K(m, i)(1/Q). K(i, 2) = (1 + Q + Q²)K(i, 1) − Q·K(i, 0).
- **Corollary 15 (proved, given Theorem 131 and Observation M27 (a); v137).** T₁[2m, 2i] = A_m·w_i + B_m·w′_i with A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m}, B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}.
- **Lemma P110 (proved; v137).** For P^{(ε,δ)}_{M,κ} = Σ Q^{2(a²−ad+d²)+(ε−δ)a+(ε+2δ−κ)d}[d+ε; 2a+ε][M+a+ε+δ; 2d+ε+δ]: (C1) P^{(ε,δ)}_{M+1} = P^{(ε,δ)}_M + Q^{M+1}P^{(ε,δ−1)}_{M+1} (M ≥ −ε − δ); (C2) P^{(1,δ)}_M = P^{(0,δ+1)}_M + Q^{3+2δ−κ}P^{(1,δ+2)}_{M−2}; (C3) P^{(0,δ)}_M = Q^{6+3δ−2κ}P^{(1,δ+3)}_{M−3} + Q^{2+2δ−κ}P^{(0,δ+2)}_{M−2} + [M+δ; δ]; (C4) K(i, 1) − K(i, 0) = Q^{i+1}P^{(0,−1)}_{i+1,2i} = Q^{2−2i}P^{(1,1)}_{i−1,2i}.
- **Lemma P111 (proved, given Lemma P109; v138).** For K°(i, m) = P_{i+m+1,2i+1}, J° = K° − L° (L° with [d+1; 2a]), ℱ_m = w^{m+1}Σ_d Q^{(2m+2)d}R_d/(Qw; Q)_{2d}, ℋ_m = w^{m+1}Σ_d Q^{(2m+3)d}S_d/(Qw; Q)_{2d}: (a) Σ_{i≥−m−1} zⁱK°(i, m) = ℱ_m/(1 − z) and the same for J°, ℋ_m; (b) ℱ_{m+2} = (1 + Q)ℱ_{m+1} − Q(1 − Q^{2m+2})ℱ_m − Q^{2m+3}ℋ_m + Qw^{m+1}(1 − w)(1 − w/Q), ℋ_{m+2} = (1 + Q)ℋ_{m+1} − Q(1 − Q^{2m+3})ℋ_m − Q^{2m+5}ℱ_{m+1}; (c) one telescoping certificate with two free parameters; (d) Qℋ₀ = (1 + Q − Q²)ℱ₀ − ℱ₁ + (w − 1)(w + Q² − Q), Qℋ₁ = (1 + Q − Q⁴)ℱ₀ − (1 + Q²)ℱ₁ + (w − 1)((1 + Q²)w + Q² − Q).
- **Theorem 132 (proved, given Lemma P111; v138, with another model).** For all i, m ≥ 0 the relations of Lemma P111 (b), (d) hold for K°(i, m), J°(i, m) without the inhomogeneous terms. Hence K°(i, m) = A_m·U_i + B_m·V_i with U_i = P_{i+1,2i+1}, V_i = P_{i+2,2i+1} and A_m, B_m ∈ ℤ[Q] from the system; the rank is exactly 2 (the determinant at i = 0, 1 is 1). K°(i, m)(Q) = K°(m, i)(1/Q).
- **Corollary 16 (proved, given Theorem 132 and Observation M27 (a); v138).** T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i with A°_m = Q^{m²+m}(Q)₁A_m/(Q)_{2m+1}, B°_m = Q^{m²+m−2}(Q)₃B_m/(Q)_{2m+1}. With Corollary 15: parts (b), (c) of Observation M27 for ℓ = 1.
- **Lemma P112 (proved, given Lemma P111; v139).** J°(i, −1) = J°(i, 0) + Q·U_i for i ≥ 0 (the system of v138 at m = −1).
- **Theorem 133 (proved, given Theorems 131, 132 and Lemma P112; v139, with another model).** ℓ = 2: P^{(1,0)}_{i+m,2i} = Q^{i−m−2}(J(i, m) − J(i, m+1)) and P^{(1,0)}_{i+m,2i+1} = Q^{i−m−1}(J°(i, m−1) − J°(i, m)), termwise; so P^{(1,0)}_{i+m,2i} ∈ Qⁱ·span(K(i, 0), J(i, 0)) and P^{(1,0)}_{i+m,2i+1} ∈ Qⁱ·span(U_i, V_i) with explicit coefficients, P^{(1,0)}_{i,2i+1} = QⁱU_i, rank exactly 2 in both parities.
- **Theorem 134 (proved, given Theorem 133 and Lemma P110; v139).** ℓ = 3, 4: P^{(1,1)}_{M−2,κ} = Q^{κ−1}[Q^{−M}(P^{(1,0)}_{M,κ} − P^{(1,0)}_{M−1,κ}) − P^{(0,0)}_{M,κ}]; so the arrays of P^{(1,1)} lie in Q^{2i} times the spaces of ℓ = 1, with rank exactly 2.
- **Corollary 17 (proved, given Theorems 131 to 134 and Observation M27 (a); v139).** Parts (b), (c) of Observation M27: for every ℓ and s, T_ℓ[s, 2i] = A_{ℓ,s}w_i + B_{ℓ,s}w′_i and T_ℓ[s, 2i+1] = A°_{ℓ,s}v_i + B°_{ℓ,s}v′_i with coefficients free of i.
- **Theorem 135 (proved; v140, proof by another model).** Part (a) of Observation M27: T_ℓ[s, κ] = (−1)ˢQ^F·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s), M = (s + κ − χ)/2, from the rule by eliminating m and the identity e₀ + s(s−1)/2 + (1 − m)s = F + H + ½Σχ_r(χ_r − 1). With Corollaries 15 to 17: parts (a) to (c) of Observation M27.
- **Lemma P113 (proved, given Theorems 131, 132; v141).** The coefficients of the terms as functions of s have order at least s²/4 − s − 5 in Q; the weights Q^{i²−i}K(i, 0), Q^{i²−i}K(i, 1), Q^{i²}U_i, Q^{i²}V_i have order at least i²/3 − i − 1.
- **Theorem 136 (proved, given Theorems 131 to 135 and Lemma P113; v141).** In ℚ((Q)) the terms of the rule for F₁(4, ℓ) are a summable family, and R_{4,ℓ} = Λ_{ℓ,1}𝔏₁ + Λ_{ℓ,2}𝔏₂ + Λ_{ℓ,3}𝔏₃ + Λ_{ℓ,4}𝔏₄ with 𝔏₁ = Σ_i Q^{i²−i}K(i, 0)u_{−2i}/(Q)_{2i}, 𝔏₂ the same with J(i, 0), 𝔏₃ = Σ_i Q^{i²}U_iu_{−2i−1}/(Q)_{2i+1}, 𝔏₄ the same with V_i − (1 + Q)U_i, and sixteen explicit single sums Λ_{ℓ,j} over s (table in v141). The coefficients of u_{−κ} span a space of dimension exactly 2 for each parity of κ. This is part (d) of Observation M27 and part (d) of Observation M26 for k = 4.
- **Observation M28 (verified in v141; proved in v142: (a) is Theorem 138; (b) is Theorem 139, proved, given the Macdonald identity of type C₄ from the literature).** (a) (Q)∞Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ), ρ_j = 1, 3, 2, 4, with monomials η_{ℓ,j} (table in v141) and N(ρ, σ) = Σ_n [Q^{n(45n+9ρ−5σ)} − Q^{(5n+ρ)(9n+σ)}] the numerators of the sixteen characters of the minimal model M(5,9). (b) det (Λ_{ℓ,j}) = Q⁻¹. So the conjecture for F₁(4, 1), …, F₁(4, 4) is equivalent to four identities for the single sums 𝔏_j.
- **Lemma P114 (proved; v142).** X_L(r, s) = Σ_k {Q^{k(20k+5r−4s)}[L; (L−r+s)/2 − 5k] − Q^{(4k+r)(5k+s)}[L; (L−r−s)/2 − 5k]} (L ≡ r − s mod 2; for 1 ≤ r ≤ 3, 1 ≤ s ≤ 4 the finitized characters of M(4,5)) satisfies X_L(r, s) = X_{L−1}(4−r, 5−s) + Q^{(L−r+s)/2}X_{L−1}(r−1, s), X_L(0, s) = 0 and X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ 4.
- **Theorem 137 (proved; v142).** Each of the sixteen coefficient sequences of Theorem 136 is a monomial times X_s(ℓ, ρ): (−1)ˢQ^g·coef_{ℓ,j}(s) = η_{ℓ,j}Q^{(s²−(ℓ−ρ_j)²)/4}X_s(ℓ, ρ_j). In particular a_m = K(0, m) = X_{2m}(1, 1), one of Melzer's polynomial identities for M(4,5). Also c_{m+1} − c_m = −Qa_{m+1} + Q(1 − Q^{2m+1})a_m and three relations of the same kind.
- **Lemma P115 (proved, given the Durfee rectangle identity, classical; v142).** Σ_{L≡r−s mod 2} Q^{L²/4}X_L(r, s)/(Q)_L = Q^{(r−s)²/4}N(s, 2r)/(Q)∞ for all integers r, s.
- **Theorem 138 (proved, given the Durfee rectangle identity, classical; v142).** (Q)∞Λ_{ℓ,j} = η_{ℓ,j}N(ρ_j, 2ℓ): part (a) of Observation M28.
- **Theorem 139 (proved, given the Macdonald identity of type C₄, literature (read); v142).** det (Λ_{ℓ,j}) = Q⁻¹: part (b) of Observation M28. For every k the same argument gives det (Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) = Q^{−k(k+1)(2k+1)/6}(Q)∞^k for the characters of M(k+1, 2k+1) (a derivation; verified for k ≤ 5).
- **Corollary 18 (proved, given Theorem 131 of v137 and Theorem 132 of v138; v142).** J(i, m+1) − J(i, m) = −Q·K(i, m+1) + Q(1 − Q^{2m+1})·K(i, m), and the same for J°, K° with Q^{2m+2}: the systems of Theorems 131, 132 have order three.
- **Corollary 19 (proved, given Theorem 136 of v141, the Durfee rectangle identity and the Macdonald identity of type C₄; v142).** R_{4,ℓ} = (1/(Q)∞)Σ_j η_{ℓ,j}N(ρ_j, 2ℓ)𝔏_j, with an invertible matrix.
- **Lemma P116 (proved; v143)** and **Lemma P117 (proved, given the Durfee rectangle identity, classical; v143).** Lemmas P114, P115 for every k: X^{(k)}_L(r, s), the finitized characters of M(k, k+1), satisfy X_L(r, s) = X_{L−1}(k−r, k+1−s) + Q^{(L−r+s)/2}X_{L−1}(r−1, s), and Σ_L Q^{L²/4}X_L(r, s)/(Q)_L = Q^{(r−s)²/4}N^{(k)}(s, 2r)/(Q)∞ with the numerators of M(k+1, 2k+1).
- **Observation M29 (verified for 2 ≤ k ≤ 7; v143).** With T_ℓ[s, κ] the terms of the rule for F₁(k, ℓ) with j = s and coefficient u_{−κ}: (−1)ˢ(Q)_s(Q)_κT_ℓ[s, κ] = Σ_{ρ≡κ+1 mod 2} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}X_s(ℓ, ρ)(Q)·X_κ(1, ρ)(1/Q); for F₃ the same with X_{κ−1}(1, k+1−ρ)(1/Q) and another exponent. About 9000 exact cases each.
- **Theorem 140 (part (a) proved; part (b) proved, given Theorem 131 of v137, Theorem 132 of v138, Theorem 136 of v141 and Theorem 137 of v142; v143).** M29 holds for k = 2, and its F₁ part for k = 4; K(i, 0), −J(i, 0), U_i, V_i − (1 + Q)U_i are X_κ(1, ρ)(1/Q) for ρ = 1, 3, 2, 4.
- **Corollary 20 (a derivation, given Observation M29 for the k in question and the summability of the terms; v143).** R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ with C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, det C = Q^{k(k−1)/4}: one invertible matrix of characters of M(k+1, 2k+1) for F₁ and F₃, and k single sums over the lattice values for each.
- **Interpretation.** For general k the inner sums of the rule are fermionic forms of finitized characters of the unitary minimal model M(k, k+1) (for k = 4 this is Theorem 137; for 2 ≤ k ≤ 7 it is Observation M29 of v143, exact in the cases computed); for k = 3 this is the free fermion of the Ising model, which is the source of the finite products.

### 0.3 The chain of dependencies

| statement | rests on | from outside the notes |
|---|---|---|
| Theorem 113, Corollary 9 | the two Bailey pairs of the paper | Lemma 3.1 of the paper (read; rechecked for k = 2, n ≤ 6 by the second model), Bailey's lemma in the limit ρ₂ → ∞ |
| Theorems 111, 114, Lemmas P83, P89 | the definition of the rule (v101 §1) | none |
| Lemmas P87, P88 | Pascal's rule | none |
| Theorem 118 | Lemma P87 | Cauchy's summation Σ Q^{n(n+N)}/((Q)ₙ(Q)_{n+N}) = 1/(Q)∞ |
| Lemmas P82, P84, Theorems 112, 115, Corollary 8 | Lemma P88 | Cauchy's summation |
| Lemma P86 | the norm over the cosets of Γ(N) | Serre, *A Course in Arithmetic*, ch. VII §3.1, Theorem 3 (read) |
| Theorems 116, 117 | Theorems 111, 112, 114, 115, 118, Lemma P86, the computation to Q¹⁸⁵⁰⁰ | the theorem on theta series of lattice cosets (B. Schoeneberg 1939; not read; checked against the statement in arXiv:2512.15334, Theorem 7.2, and tested numerically on Γ(840)) |
| Theorem 119 | Theorems 116, 117 (they define m), W_k of (F1) | η(−1/z) = √(z/i)·η(z) and Poisson summation for Σ_{M≡c (140)} e(zM²/280) (classical, from memory; both checked to 30 digits) |
| Lemma P90, Theorem 120 | the residues of Φ_b | the inversion relation Φ_b(y)Φ_b(−y) = Φ_b(0)²e^{πiy²} (classical, from memory; checked to 30 digits) |
| Lemma P91, Theorem 121 | Lemma P90, Theorem 120 | Theorem 87 of v86 (the three solutions; proved there given three classical properties of Appell–Lerch sums) |
| Lemma P92 | Lemma P83, Theorem 121 (for the form of ℛ) | none |
| Lemma P93 | the values of F on the shifted lattices (v110 §3) | the definitions of the tenth order mock theta functions (read: arXiv:2502.03074, arXiv:2007.03664) |
| Lemma P94 | Lemma P93 for the form of the series | the definitions of the third order mock theta functions ν, ψ (read: arXiv:1709.03213, arXiv:1208.1330) |
| Lemma P95 | Lemma P94 | Euler's identity; the definition of φ (read: arXiv:1208.1330) |
| Lemma P96 | Lemma P95 | the q-binomial theorem, Euler's identity |
| Corollary 11 | Observation M22 (verified, not proved) | the Lemma of v28 §1 (growth of modular, mock modular and false theta objects) |
| Lemma P97 | the definitions of v113, v115 | — |
| Lemma P98 | Lemma P96 | Euler's expansions |
| Lemma P99 | Theorem 120 | the transformation of Dedekind's eta function |
| Theorem 122 | Theorem 120, Lemma P99 | Lemmas Φ, S, F of v16; Lemma L of v19; Lemma P90 of v110 |
| Corollary 12 | Theorem 122, Lemma P99 | the Lemma of v28 §1 |
| Lemma P100 | Lemmas P98, P99 | the recurrence of the Gaussian binomial coefficients |
| Theorem 123 | Theorem 120, the estimates of Theorem 122 | Lemmas Φ, S, F of v16; Lemmas B, L of v19 |
| Corollary 13 | Theorems 122, 123 | the Lemma of v28 §1 |
| Lemma P101 | — | the theorem of Phragmén and Lindelöf for a sector (classical) |
| Lemma P102 | the estimates in the proofs of Theorems 122, 123; Lemmas P96, P97, P99 | the value of the dilogarithm at (3 − √5)/2 (classical) |
| Theorem 124 | Corollary 13, Lemma P102, Lemma P95; Lemma P103 for the inequalities (I), (I′) | — |
| Lemma P103 | the definitions of v121 §4 | the interval arithmetic of mpmath, IEEE extended precision |
| Theorem 125, the matrix and (★₃) | the definition of the rule (v101 §1) | the q-binomial theorem |
| Theorem 126 (det 𝐙 = −1) | the series Z_ℓ, ζ_ℓ of §0.2 G | nothing |
| Lemma P107 | — | nothing |
| Theorem 127 (the theta formulas for Z_ℓ) | Lemma P107, the equation of Theorem 126, Theorem 128 | the Durfee rectangle identity, the triple product |
| Theorem 128 (the Bailey pair I(3)) | Lemma P107, the sequences α′, α″ of Theorem 127 (i) as explicit sequences | nothing |
| Theorem 129 (the third column) | Lemma P107, the equation (e3) of Theorem 126, relation (2) of the proof of Theorem 128 | the Durfee rectangle identity, the triple product |
| Lemma P108 | — | the q-Gauss sum (classical, from memory) |
| Theorem 130 (the pairings for k = 3) | Lemma P82 (with Lemma P88 for Schur's identities), Lemma P108 | the q-Gauss sum |
| Lemma P109 | — | Pascal's rule; Σ_N [N; k]y^N = y^k/(y; Q)_{k+1} |
| Theorem 131 (rank two of P_{i+m,2i}) | Lemma P109 | — |
| Lemma P110 | (C4) uses Theorem 131 (a) | Pascal's rule |
| Corollary 15 | Theorem 131, Observation M27 (a) | — |
| Lemma P111 | Lemma P109 (b) | Σ_N [N; k]y^N = y^k/(y; Q)_{k+1} |
| Theorem 132 (rank two of P_{i+m+1,2i+1}) | Lemma P111 | — |
| Corollary 16 | Theorem 132, Observation M27 (a) | — |
| Lemma P112 | Lemma P111 | — |
| Theorem 133 (ℓ = 2) | Theorems 131, 132, Lemma P112 | Pascal's rule |
| Theorem 134 (ℓ = 3, 4) | Theorem 133, Lemma P110 | — |
| Corollary 17 (M27 (b), (c)) | Theorems 131 to 134, Theorem 135 (M27 (a)) | — |
| Theorem 135 (M27 (a), the terms for k = 4) | the rule of v101 | — |
| Lemma P113 | Theorems 131, 132 | — |
| Theorem 136 (M27 (d), the collapse for k = 4) | Theorems 131 to 135, Lemma P113 | — |
| Lemma P104 | the definitions of 𝒯₁, 𝒯₂, φ_α, ψ_m | Pascal's rule for Gaussian binomial coefficients |
| Corollary 14 | Theorem 124, Lemmas P101, P102 | the Lemma of v28 §1 |
| k = 1 of the conjecture | (F2) | the chain of v96 §4 |
| Corollary 10 | Theorem 119, (F1) for W₂² = 1 and the definition of Ψ_k, (F2) | none |
| Observation M15 (k ≥ 2), (†) | not proved | |

Theorems 111–118 concern the rule only: they hold whether or not the conjecture does. Theorem 119 uses the matrices W₁, W₂ of (F1), which know nothing of the rule; this is why it is a test of the conjecture.

### 0.4 Where a referee should look first

1. **Theorem 113, the specialisations of ρ₁** (Part 2, details (D1), (D2)): Bailey's lemma is used at ρ₁ = q^{1+j}, where a factor of the infinite product vanishes; the argument is analytic continuation in ρ₁. The bijectivity of 𝒯₁, 𝒯₂ on the stated spaces carries the definition of φ_α, ψ_m.
2. **Corollary 9, the boundary of the cone** (Part 2, (D4)): the comparison of the summation set of the Hecke form with the cone, including the diagonal families that give the Laurent polynomials.
3. **Theorems 116, 117, the hypotheses of the valence bound** (Part 6): that each term is by itself a form on Γ(840) with trivial multiplier (level 420 for the lattice 15m² + 35s², 840 for 6m² + 70s²), that all SL₂(ℤ)-translates are holomorphic at ∞ (Lemma P86 needs this), and that the fractional powers of Q in front agree within each identity. A reviewer (another model) singled out this point; the numerical test of Part 6 was added in reply.
4. **Theorem 119, the reduction to constants** (Part 7): the linear independence of the 17 theta series, and the classical formulas quoted from memory.
5. **The convergence of rule(S) as a formal power series** for k ≥ 3: verified, not proved, except for F₁(3, ℓ), F₃(3, ℓ) (Step 6 of the proof of Theorem 125).

### 0.5 What is open

1. **The conjecture (M15) for k ≥ 2**, in particular M11, the statement for the forms of the paper.
2. **(†)** for k = 2; by Corollary 10 it is the conjecture for six of the twelve series of k = 2 in another form. The six remainders are sums of polynomials (nothing divergent enters them), and above the axis the same series of rational functions satisfy the analogous relation (by Theorem 113 and the paper); a proof would have to carry this from q to 1/q. A first test that I proposed carries no information (Part 7, [v109 §1]). The route through a two-dimensional state integral (Part 7, [v109 §3]) has three steps. Its second step was tried in v110 with the three solutions of v86: the integral is the rule term plus a correction (Theorem 121), so the route would need the transformation of that correction as well. At the special points the correction is (series in Q)·(tenth order mock theta function) + (series in Q)·(false theta function) (Lemma P93); the series in Q split into modular products times third order mock theta functions or false theta functions, plus remainders (Lemma P94, Observation M21). The remainders are not mock theta objects: they grow with the volume of the ideal tetrahedron as an imaginary exponent where Q^{1/2} tends to −1 (Observation M22, Corollary 11; Part 7, [v115 §2–§3]; proved from one ray at Q^{1/2} = −1 in [v121 §4–§5], Theorem 124 and Corollary 14). My assessment (Part 7, [v113 §3]): the structure is recognisable, but the remainders block a transformation law here just as they do in (†).
3. **The corrections 𝒞_k of Theorem 121:** the double sums G′(±1) of Lemma P95 carry everything in the series in Q that is not modular. They are not mock theta objects (Corollary 14: proved from the asymptotics on one ray at Q^{1/2} = −1, Theorem 124, whose two inequalities are certified by interval arithmetic, Lemma P103; Corollary 11 had derived it from the measured law of Observation M22), so the attempts listed in open item 2 of v114 could not succeed, and the fit of v115 §4 confirms it. Open: the law of Observation M22 in the other directions and at the other cusps (both steps of [v116 §4] are done on the ray arg x = arctan ½ only; near the tangent no bound by absolute values exists, Observation M25, and the split of Lemma P98 into U(±1), V(±1) does not help, Observation M24); whether G′(±1) or S_± belong to a third order analogue of the family 𝔉(z, y; q) of this project (Lemma P98 gives the two-variable function and its equations; a state integral for it and the series U(±1), V(±1) are open); what the tetrahedron volume in S_± means for (†); Theorem 121 for general contours (Observation M18); a kernel with zeros on the poles of the solutions; proofs of Observations M19, M20, M21.
4. **The positive-side counterparts of 𝒜\*, ℬ\*** are not theta series over (q)∞; not identified.
5. **Whether the series A_α, B_α are known.** (The closed form for φ_α, ψ_m that stood here is Lemma P104.)
6. **k ≥ 3.** The collapse for k = 3 is Theorem 125 (Part 8), and the homogeneous parts are identified (Observation M26 (b), (c): differences of products of two theta series, which is what v103 §0 item 5 saw). Observation M26 (a), (b), (c) are Theorems 126 to 130. Open: the remainders 𝒞\* of k = 3 and the analogue of (†); the six middle components as single sums of their own; the kernels of k = 4, 5 in closed form and a proof that the collapse holds for every k.
7. **Independent checks** of the items listed under "Status".

### 0.6 Relation to the literature

The paper has F₁ and F₃ (and F₂, F₄ for a second family, not treated here). In its §4, question 1) asks for q-hypergeometric interpretations of the negative coefficients of its forms and says that the authors could not find suitable Bailey pairs; question 2) asks the same for the positive or negative coefficients of the other components of the vector-valued forms **(literature, read)**. Theorem 113 with Corollary 9 answers question 2) for the positive coefficients, with the paper's own pairs. Observation M15 would answer both questions for the negative coefficients, in the form: the same multiple sums at 1/q with the lattice values of k = 1, which are double sums. A search by another model found no earlier statement of the series A_α, B_α; I have not searched further, and this is no claim of priority. That sums over Rogers–Ramanujan polynomials give characters of M(5,7) (Theorems 112, 115) is, I believe, in the literature on the Bailey flow between minimal models (Foda–Quano; Berkovich–McCoy–Schilling; from memory, not looked up); the proofs here do not use it. Schur's and Rogers' identities are classical; they are proved here only to make the chain self-contained.

### 0.7 Numerical checks

Each addendum has its table and its scripts with complete run logs: `psi_star/v104` (the collapse, the pairings, the eight identities to Q³⁰⁰⁰), `psi_star/v105` (`components.py`: Theorem 113, Corollary 9 and Observation M15 for all components with k ≤ 4; `audit.py`: the Bailey steps one by one, the bases, the sets of Corollary 9 for k ≤ 8; `alpha3.py`; `ternary.py`), `psi_star/v106` (`m14.py`: the twelve identities to Q¹⁸⁵⁰⁰; `modularity_test.py`), `psi_star/v107` (`finite.py`: exact polynomial checks), `psi_star/v108` (`intertwine.py`, `exact.py`), `psi_star/v109` (`double.py`), `psi_star/v110` (`family.py`: Theorems 120, 121, Observation M18; `factor.py`: the correction for k = 2 in closed form), `psi_star/v111` (`special.py`: Lemmas P92, P93; `series.py`: Observation M19; `average.py`: Observation M20), `psi_star/v113` (`qside.py`: Lemma P94, Observation M21), `psi_star/v114` (`second.py`: Lemma P95), `psi_star/v115` (`forms.py`: Lemma P96; `cusps.py`, `splus.py`: Observation M22; `coeffs.py`, `hecke.py`: the growth of the coefficients and the fit), `psi_star/v116` (`blocks.py`: Lemma P97, Observation M23 (a); `sums.py`: Observation M23 (b), (c) and the heptagonal point), `psi_star/v117` (`family.py`: Lemma P98), `psi_star/v118` (`theorem.py`: Lemma P99, Theorem 122, Corollary 12), `psi_star/v119` (`companion.py`: Lemma P100; `growth.py`: Observation M24), `psi_star/v120` (`growing.py`: Theorem 123, Corollary 13), `psi_star/v121` (`ray.py`: Theorem 124, Lemma P102, the inequalities (I), (I′), Observation M25; `spiral.py`: the sum in the other order), `psi_star/v122` (`prove_v121_inequalities.py`: the certificate of Lemma P103, by another model; `check_certificate.py`: its check), `psi_star/v125` (`collapse3.py`: Theorem 125, the matrix, Observation M26 (a) to (c), the middle components, to Q¹⁰⁰; `rank.py`: Observation M26 (d)), `psi_star/v128` (`closed_forms.py`: Lemma P104 and the steps of its proof, exactly), `psi_star/v131` (`casoratian.py`: the equations and the determinant of Theorem 126, exactly), `psi_star/v132` (`bailey.py`: the Bailey pairs to n = 40, the lemma, the theta sums), `psi_star/v133` (`i3.py`: the six-term identity to n = 2000), `psi_star/v134` (`rogers14.py`: the pair, the lemma and the theta sums for the third column), `psi_star/v135` (`pairings.py`: the six sums and the eight pairings), `psi_star/v136` (`rank4.py`: the ranks and weights for k = 4), `psi_star/v137` (`system.py`: the system of Theorem 131 on the finite sums, the two certificates, rank two, Lemma P110; exact, nothing truncated), `psi_star/v138` (`odd.py`: the same for Theorem 132, with the certificate with two parameters), `psi_star/v139` (`all_l.py`: Theorems 133, 134 and Corollary 17 at the level of the sums), `psi_star/v140` (`terms.py`: Theorem 135), `psi_star/v141` (`coeffs.py`: Theorem 136, Observation M28), `psi_star/v142` (`bailey.py`: Lemmas P114, P115, Theorems 137 to 139, Corollary 18, the Macdonald identity numerically), `psi_star/v143` (`allk.py`: Lemmas P116, P117, Observation M29 for k = 2, …, 7, Theorem 140). The second model's scripts are `psi_star/v106/check_v104_106.py`, `psi_star/v107/check_v107.py`, `psi_star/v108/check_v108.py`.

### 0.8 Concordance

| statement | addendum | here |
|---|---|---|
| the rule, the formulas for R_{k,ℓ}, R^{(3)}_{k,ℓ} (rule(F₁), rule(F₃)); Observation M11 | v101 §1 | Part 1 |
| the split, a_κ, b_κ, c_κ; Observation M14 as found | v103 §1 | Part 1 |
| Theorem 113, Corollary 9; Observation M15 | v105 §1, §2 | Part 2 |
| Theorem 111, Lemma P83, (★) | v104 §1, §2 | Part 3 |
| Lemma P87, Theorem 118, Lemma P88 | v107 §1–§3 | Part 4 |
| Lemma P82, Theorem 112, Corollary 8 | v104 §3, §4 | Part 5 |
| Theorem 114, Lemma P84, Theorem 115 | v105 §3 | Part 5 |
| Lemma P86, Theorems 116, 117 | v106 §1–§3 | Part 6 |
| Observation M16, Theorem 119, (†) | v108 §1, §2 | Part 7 |
| Lemma P85; what was tried for (★) | v105 §4–§6 | Part 7 |
| Observation M17, Lemma P89; the empty test | v109 §1–§3 | Part 7 |
| Lemma P90, Theorem 120; Lemma P91, Theorem 121, Observation M18; the correction | v110 §1–§4 | Part 7 |
| Lemmas P92, P93, Observations M19, M20; the special points | v111 §1–§4 | Part 7 |
| Corollary 10 | v112 §1 | Part 7 |
| Lemma P94, Observation M21; the series in Q of the correction | v113 §1–§3 | Part 7 |
| Lemma P95; the second solution and the new remainder | v114 §1–§2 | Part 7 |
| Lemma P96, Observation M22, Corollary 11; the growth of the double sums | v115 §1–§3 | Part 7 |
| Lemma P97, Observation M23; the saddle points and what a proof needs | v116 §1–§4 | Part 7 |
| Lemma P98; the two-variable function behind G′ | v117 §1–§3 | Part 7 |
| Lemma P99, Theorem 122, Corollary 12; the integral at the imaginary arguments | v118 §1–§4 | Part 7 |
| Lemma P100, Observation M24; the series U, V | v119 §1–§2 | Part 7 |
| Theorem 123, Corollary 13; the growing block | v120 §1–§3 | Part 7 |
| Lemmas P101, P102, Theorem 124, Corollary 14, Observation M25; the sums on one ray | v121 §1–§6 | Part 7 |
| Lemma P103; the two inequalities certified | v122 §1 | Part 7 |
| Theorem 125, the form (★₃), Observation M26; k = 3 | v125 §1–§4 | Part 8 |
| Theorem 126; det 𝐙 = −1 for k = 3 | v131 §1–§3 | Part 8 |
| Lemma P107, Theorem 127; the theta formulas for Z_ℓ | v132 §1–§4 | Part 8 |
| Theorem 128; the Bailey pair I(3) | v133 §1–§3 | Part 8 |
| Theorem 129; Rogers' identities of modulus 14 for ζ_ℓ | v134 §1–§3 | Part 8 |
| Lemma P108, Theorem 130; the pairings for k = 3 | v135 §1–§3 | Part 8 |
| Observation M27; k = 4 term by term | v136 §1–§3 | Part 8 |
| Lemmas P109, P110, Theorem 131, Corollary 15; rank two for k = 4, ℓ = 1, even κ and s | v137 §1–§4 | Part 8 |
| Lemma P111, Theorem 132, Corollary 16; the same for odd κ and s | v138 §1–§3 | Part 8 |
| Lemma P112, Theorems 133, 134, Corollary 17; ℓ = 2, 3, 4 and all ℓ jointly | v139 §1–§3 | Part 8 |
| Theorem 135; the terms T_ℓ[s, κ] for k = 4 | v140 §1–§2 | Part 8 |
| Lemma P113, Theorem 136, Observation M28; the collapse for k = 4 and the coefficient series | v141 §1–§2 | Part 8 |
| Lemmas P114, P115, Theorems 137 to 139, Corollaries 18, 19; the coefficients as finitized characters of M(4,5), the sixteen series, the determinant | v142 §1–§6 | Part 8 |
| Lemmas P116, P117, Observation M29, Theorem 140, Corollary 20; every k: the terms as bilinear forms in finitized characters of M(k, k+1) | v143 §1–§4 | Part 8 |
| Lemma P104; closed forms for φ_α, ψ_m | v128 §1–§2 | Part 2 |

In the addenda, T_{2,ℓ} = −𝒩⁻_{(5,β)} and T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}, R_{k,ℓ} = rule(F₁(k, ℓ)), R^{(3)}_{k,ℓ} = rule(F₃(k, ℓ)), and N_a^± are the cone sums with the fractional powers q^{Q(a)}, Q^{−Q(a)}. The labels in §0.2 and in the addenda are the current ones; how they changed when v106 and v107 were written is in the git history.

---
