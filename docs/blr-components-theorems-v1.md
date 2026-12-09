# The Maass forms of Bringmann, Lovejoy and Rolen: two q-series for every component, and the negative coefficients from both, for every k (v1)

Consolidated from addenda v104–v122, v125, v128 and v131–v158 of this repository, with the definitions of v101 §1 and v103 §1 (3 Dec 2026; v110–v114 added the same evening, v115–v122, v125 and v128 on 4 Dec, v131 to v142 on 5 Dec, v143 to v158 on 6 Dec). §0 was written by Claude Fable 5.2 at the request of Mario Klingemann. The proofs are by Claude Fable 5.2; a note by another model on the valence bound (v106), two reviews by another model (v105, v107) and the notes by another model that contain the statements of v117 and v119, all passed on by Mario Klingemann, are credited where they enter.

**Status.** Every proof below was written by one AI model. No statement has been verified by a mathematician. A second model (Claude Opus) rechecked numerically, with its own code, the statements of v104–v108 that its notes at the top of those addenda list; it read the proofs and did not check them line by line. Not checked by it: Corollary 9, the proof details (D1)–(D4) of Theorem 113, Observation M15 for k = 3, 4, the ternary space of v105 §5, the derivation of (†) in v108 §2, and Theorem 121 with Observations M18, M20 of v110, v111, which need the off-lattice solutions of v86 (v113 to v120 it spot-checked on 4 Dec, v131 to v136 and v141 on 5 Dec, v109 to v112, v121 to v127, v137 to v140 and v142 to v158 on 6 Dec, see the notes there). A third model (ChatGPT) read the proofs of Theorems 122, 123 and of Lemma P102, and then of Lemma P90, Theorem 120 and the lemmas of v16, v19 underneath; it found two constants rounded the wrong way and a missing case in the proof of Lemma P90 (ii), which are corrected in the text reproduced here (v123, v124); it then read v121 to v124 as a whole and found a gap in Step 3 of the proof of Theorem 124, which is repaired in the text reproduced here (v126), and then two slips in the tail of Step 5 as written out there (v127). On 5 Dec it read v131 to v135 as one chain in this document and reported no gap; it had taken part in that work (v131, v132, v134, v135), so this is a second reading by a participant, and it did not rerun the scripts. "Proved" means that a complete argument is written; "proved, given X" names what is used from outside the argument; "verified" means exact power series to the stated order, or numerics to the stated precision.

**What this document is.** One account of what was found between 1 and 3 Dec 2026 about the vector-valued Maass forms that K. Bringmann, J. Lovejoy and L. Rolen attach to their series F₁(k, ℓ; q) and F₃(k, ℓ; q) (*On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783; "the paper" below). §0 states the results once, in one notation, with the chain of dependencies, the one conjecture, and the step that is missing for its proof at k = 2. Parts 1–7 are the proofs, taken unchanged from the addenda and put in logical order; headings are demoted and prefixed with their source, e.g. "[v105 §1]". The main document of the repository is `docs/zfamily-theorems-v1.md`; this one continues its topic "the member y = q" (addenda v85–v103, not consolidated) and can be read without it, given the three facts listed in §0.1.

---

## 0. Results and map

### 0.0 In brief

- **Two q-series for every component (all k; Theorem 113, Corollary 9; proved, given Lemma 3.1 of the paper and Bailey's lemma).** The vector of Maass forms for F₁(k, ·) and F₃(k, ·) has k(k+1) components (α, β). The paper gives q-hypergeometric series for the positive coefficients of 2k of them (α = 2k + 1: F₁; α = 1: F₃). Here every component gets two: A_α and B_α, the series of F₃ and F₁ with one more Laurent polynomial in qⁿ in the summand. Each equals ∓ the series of positive coefficients up to an explicit Laurent polynomial in q.
- **The negative coefficients (all k; Observation M15, which contains M11; a conjecture until 6 Dec 2026, now proved, given the chain of §0.3).** Read the same series at q = 1/Q, sum over n first, and replace the divergent sums over n by the lattice values u_j of the case k = 1. The result is ± the series of negative coefficients of the same component, up to the same Laurent polynomial read at 1/Q. Verified as exact power series for all 38 components with k = 2, 3, 4, each with both series: 76 identities (to Q³⁰⁰ for k = 2, 3, to Q¹⁰⁰ for k = 4). For k = 1 it is a theorem (v96). For every k ≥ 2 it is proved for the three series F₁ = B_{2k+1}, A₃ and F₃ = A₁, which have no Laurent polynomial (Corollary 27 of v151); so M11, the statement for the forms of the paper, is proved for every k. It is also proved for every series B_α of every k, with its Laurent polynomial (Theorem 147 of v152), and for every series A_α (Theorem 148 of v153). So the statement holds for all 2k(k+1) series of every k (Corollary 28).
- **k = 2: the rule collapses (Theorems 111, 114, Lemma P83; proved).** For each of the six components the multiple sum of the rule is a combination of two single sums over the lattice values, with Rogers' four series z₀₀, z₀₁, z₁₀, z₁₁ as coefficients; the 2 × 2 matrix of these coefficients has determinant 1.
- **k = 2: the homogeneous part is modular (Theorems 112, 115–118, Corollary 8; proved, given three classical inputs and an exact computation).** Along the three-term relation of k = 1 the rule is 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*. The pairings behind 𝒜\*, ℬ\* are characters of the Virasoro minimal model M(5,7), and (Q)∞𝒜\*, (Q)∞ℬ\* are single theta series of modulus 35, for all six components (twelve identities, proved through the valence formula on Γ(840)). The classical identities of Schur and Rogers that enter are proved in the notes.
- **k = 2: the homogeneous part has the right transformation (Theorem 119; proved by an exact computation in ℚ(ζ₁₄₀)).** The 6 × 2 matrix m of theta quotients built from 𝒜\*, ℬ\* intertwines the transformation matrices of the vectors of k = 1 and k = 2: m(z)W₁ = W₂m(−1/z).
- **k = 2 is proved (Theorem 145 of v150, 6 Dec 2026; checked by the second model the same day, `psi_star/v150/check_v150.py`).** The rules of the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) are the negative cone sums; this includes the two forms of the paper with k = 2. The proof does not go through (†): it writes the lattice values of k = 1 as constant terms (Theorem 144), turns the six single sums of the collapse into double sums over a, b ≥ 0 with theta coefficients, reduces the coefficients to signed powers of Q by the determinant z₀₀z₁₀ − Q·z₀₁z₁₁ = 1, and folds the quadrant along a = b onto the cone. (†) of §0.2 E, which is equivalent to these six identities (Corollary 10), follows. Before that, (†) had been the missing relation; the route through state integrals was followed two steps (Theorems 120, 121) and leads to an exact formula with a correction term, not to (†). At the points where the formula meets k = 2 the correction contains Ramanujan's tenth order mock theta functions (Lemma P93).
- **Every k is proved for the forms of the paper (Theorem 146 and Corollary 27 of v151, 6 Dec 2026; checked by the second model the same day, `psi_star/v151/check_v151.py`, and the chain under Corollary 27 (Corollary 21 of v144, Theorem 141 of v145) with the rules summed from their tuples for k ≤ 5, `psi_star/v145/check_v144_145.py`).** For every k ≥ 2 and every ℓ the rules of F₁(k, ℓ), A₃(k, ℓ), F₃(k, ℓ) are the negative cone sums −𝒩⁻_{(2k+1,β)}, +𝒩⁻_{(3,β)}, +𝒩⁻_{(1,β)}. The chain: the multiple sum of the rule collapses to the characters of M(k+1, 2k+1) times single sums over the lattice values weighted by finitized characters of M(k, k+1) (Theorems 141, 143, Corollary 21); the lattice values are moments against Θ·E (Theorem 144); paired with Θ alone the finitized characters give the numerator of the Weyl–Kac character of level k − 1, by the orthogonality of the q-Hermite polynomials (Lemma P135); the sum over the characters of M(k+1, 2k+1) is then the product of two theta series in other coordinates (Lemma P136), which leaves signed powers of Q; folding gives the cone (Lemma P134). No identity of Rogers or Andrews–Gordon type is used; for k = 2 this is a second proof of Theorem 145.
- **k = 3: the same structure (Theorems 125, 126, proved; Theorems 127 to 129, proved; Theorem 130, proved, given the q-Gauss sum; Observation M26 (d): Theorem 136 for k = 4, Corollary 23 for every k).** The triple sum of the rule collapses to three single sums over the lattice values of k = 1, with coefficient series that are theta quotients of modulus 28 in Q^{1/2} and of modulus 14 in Q; the 3 × 3 matrix has determinant −1, and the conjecture for k = 3 is equivalent to three identities for single sums. The homogeneous parts are characters of the minimal model M(5,9) at the nome Q^{1/2}, where k = 2 has M(5,7) at the nome Q. The collapse to k single sums holds for every k, with the characters of M(k+1, 2k+1) as coefficients (Theorem 143, Corollary 23: the multiple sums of the rule are sums over paths in a strip of k heights). So the structure found for k = 2 belongs to the family, and the relation that was missing for k = 2 is the first of a family of relations of one kind (Observation M30 (a)), which are proved together in v151 (Theorem 146).

### 0.1 Setting and notation

**The paper's objects (literature, read).** k ≥ 1, 1 ≤ ℓ ≤ k, χ = ℓ − 1. H_n(k, ℓ; b; q), b ∈ {0, 1}, are the polynomials of (1.1) of the paper (written out in Part 1; H_n(1, 1; b; q) = 1), and

  F₁(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ H_n(k, ℓ; 0; q),   F₃(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2} (q)_{n−1} H_n(k, ℓ; 1; q).

**Components and cone sums.** p = 2k + 3, p′ = 2k + 1, β = 2k − 2ℓ + 1. A component is a pair (α, β) of odd integers with 1 ≤ α ≤ 2k + 1, 1 ≤ β ≤ 2k − 1. With X = 2pn + α, Y = 2p′ν + β (n, ν ∈ ℤ) and Q(a) = α²/(8p) − β²/(8p′):

  𝒩⁺(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν} q^{X²/(8p) − Y²/(8p′) − Q(a)},   𝒩⁻(Q) = Σ_{|X| ≤ |Y|} w·(−1)^{n+ν} Q^{Y²/(8p′) − X²/(8p) + Q(a)}   (w = ½ on |X| = |Y|, else 1).

Both have integer exponents. q is the variable of the positive coefficients and Q that of the negative ones: in the period picture of v99, 𝒩⁺ is read at q = e(x) for Im x > 0 and 𝒩⁻ at Q = e(−x) for Im x < 0, so Q plays the role of 1/q. (x)ₙ = (x; q)ₙ or (x; Q)ₙ according to the side.

**Three facts from earlier addenda, used as given.**

- (F1) *The vector (Theorem 108 of v99; proved there, given Zwegers' theorem as quoted in the paper and the paper's criterion; the quotation was compared with Zwegers' preprint arXiv:1002.1175 on 6 Dec 2026 and is faithful, `docs/library.md`).* q^{Q(a)}𝒩⁺ and Q^{−Q(a)}𝒩⁻ are the series of positive and of negative coefficients of a Maass form u_{α,β} of eigenvalue ¼, and the vector U_k = (u_{α,β}) satisfies U_k(−1/τ) = W_k·U_k(τ) with W_k = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)). The forms of the paper are α = 2k + 1 (𝒩⁺ = F₁(k, ℓ; q)) and α = 1 (𝒩⁺ = −F₃(k, ℓ; q)).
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

- **Observation M15 (verified exactly: k = 2, 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰; 76 identities; proved, given Theorem 147 (the series B_α) and Theorem 148 (the series A_α), for every k).** For every k ≥ 2, every ℓ and every odd 1 ≤ α ≤ 2k + 1:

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

  single sums over the lattice values of k = 1 on the left, the two negative cone sums of k = 2 on the right. The analogues for α = 3 are (★₃) of v105 §3, and for α = 1 the same with 𝔳_±. All three hold (Corollary 26 of v150).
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

- **Theorem 119 (proved; computer-assisted: an exact computation, with the transformation formulas of η and of unary theta series proved by Poisson summation or cited).** m(z)·W₁ = W₂·m(−1/z) and m(z + 1) = D₂·m(z)·D₁⁻¹. The first is an identity of 204 constants in ℚ(ζ₁₄₀), computed exactly. (As Observation M16 it was first verified to 80 digits.)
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
- **Observation M26 (proved: (a) is Theorem 126; (b) is Theorems 127 to 129; (c) is Theorem 130; (d) is Theorem 136 for k = 4 and Corollary 23 for every k).** (a) det 𝐙 = −1. (b) (Q)∞Z_ℓ(r) = r^{[ℓ>1]}Σ_n (−1)^{⌊n/2⌋}r^{n(7n+c_ℓ)/2} with c_ℓ = −1, −5, 3, and (Q)∞ζ_ℓ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞, (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞. (c) With a_κ, b_κ in place of u_{−κ} the sums 𝔘, 𝔘°, 𝔙, 𝔙° are (−r; Q)∞/(Q)∞ or (−Q; Q)∞/(Q)∞ times numerators of characters χ_{ρ,σ} of M(5,9) at the nome r, with σ = (9 − α)/2 and ρ = 1, 3 (with a, b) for 𝔘 and ρ = 4, 2 for 𝔘°. (d) For k = 4, 5 the coefficients of u_{−κ} in R_{k,ℓ}, 1 ≤ ℓ ≤ k, span a space of dimension ⌈k/2⌉ on even κ and ⌊k/2⌋ on odd κ (60 digits, two values of Q).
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
- **Observation M29 (verified for 2 ≤ k ≤ 7 in v143; proved for every k: Theorem 143 of v146).** With T_ℓ[s, κ] the terms of the rule for F₁(k, ℓ) with j = s and coefficient u_{−κ}: (−1)ˢ(Q)_s(Q)_κT_ℓ[s, κ] = Σ_{ρ≡κ+1 mod 2} Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}X_s(ℓ, ρ)(Q)·X_κ(1, ρ)(1/Q); for F₃ the same with X_{κ−1}(1, k+1−ρ)(1/Q) and another exponent. About 9000 exact cases each.
- **Theorem 140 (part (a) proved; part (b) proved, given Theorem 131 of v137, Theorem 132 of v138, Theorem 136 of v141 and Theorem 137 of v142; v143).** M29 holds for k = 2, and its F₁ part for k = 4; K(i, 0), −J(i, 0), U_i, V_i − (1 + Q)U_i are X_κ(1, ρ)(1/Q) for ρ = 1, 3, 2, 4.
- **Corollary 20 (proved, given Theorems 141 and 143; v143).** R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ with C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, det C = Q^{k(k−1)/4}: one invertible matrix of characters of M(k+1, 2k+1) for F₁ and F₃, and k single sums over the lattice values for each.
- **Lemma P118 (proved; v144).** X_L(k+1, s) = −Q^{s−k−1}(1 − Q^L)X_{L−1}(1, k+1−s); so the sums of F₃ and of A₃ are the rows r = k + 1 and r = k of 𝔑_{r,ρ} = Σ_{κ≡ρ+r mod 2} Q^{(κ²−2κ−(ρ−r)²)/4}X_κ(r, ρ)(1/Q)·u_{−κ}/(Q)_κ, and that of F₁ is the row r = 1.
- **Corollary 21 (proved, given Theorems 141 and 143; v144).** The rules of all series A_α, B_α collapse with the same matrix C; the weight of the series acts on the lattice values only.
- **Observation M30 (verified for 2 ≤ k ≤ 8; v144).** For every component (α, β) = (2k+3−2r, 2k+1−2ℓ): Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(α,β)}, 238 identities below Q¹⁵⁰, without Laurent polynomials; the collapsed rules of A_α, B_α equal the right sides of Observation M15 (476 identities); for k = 5 the rule itself agrees with ∓𝒩⁻ below Q⁷⁶ and Q⁵⁶. For k = 1 it is the definition of u₀, u₋₁.
- **Lemma P119 (proved; v145).** ord u_{−κ} ≥ κ; X_L(r, s) ∈ ℤ[Q] for 1 ≤ r, s ≤ k, and deg X_L(r, s) ≤ (L² − (r − s)²)/4 for every integer r.
- **Theorem 141 (proved; v145).** For every k ≥ 2: e₀ = e₀′ = Σ_{i≤k−2}(n_i² − n_i + χ_in_i) + m² + m(χ_{k−1} − 1); every term of the rules for F₁, F₃ and for all A_α, B_α is Q^E times a power series (times a fixed Laurent polynomial for the tilted ones) with E ≥ 0 and E → ∞; the κ-th term of 𝔑_{r,ρ} has order at least κ/2. So the rules are summable families, the single sums converge, and given Observation M29 the collapsed formulas of Corollaries 20, 21 hold.
- **Theorem 142 (proved, given Theorem 125 and the Durfee rectangle identity; v145).** k = 3: X_{2i}(1, 1) + r·X_{2i}(1, 3) = (−r; Q)_i and X_{2i+1}(1, 2) = (−Q; Q)_i for the finitized characters of M(3,4); (Q)∞Z₁ = N(1, 2) + rQ·N(3, 2), (Q)∞Z₂ = r·N(3, 4) + Q·N(1, 4), (Q)∞Z₃ = r·N(3, 6) + Q³·N(1, 6), (Q)∞ζ_ℓ = N(2, 2), N(2, 4), Q·N(2, 6) with the numerators N of M(4,7), a second proof of Theorems 127 and 129; and the collapse of Theorem 125 is R_{3,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ, R^{(3)}_{3,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ, so Corollaries 20, 21 hold for k = 3 without Observation M29.
- **Corollary 22 (proved, given the Durfee rectangle identity; v145).** k = 2: (Q)∞(z₀₀, z₀₁, z₁₀, z₁₁) = N(1, 2), N(2, 2), N(2, 4), N(1, 4), the numerators of M(3,5); Theorem 111 is Corollary 20 for k = 2; Observation M30 (a) for k = 2 is equivalent to Observation M15 for F₁, A₃, F₃, hence, by Corollary 10, to (†).
- **Observation M31 (verified below Q¹¹⁰, v145; proved in part: the structure is Theorem 151 of v157).** With a_κ, b_κ in place of u_{−κ}: for k = 2 the twelve sums 𝔑_{r,ρ} are characters of M(5,7) (Theorems 112, 115); for k = 3, 4, 5 none is a theta series over (Q)∞, and all have coefficients of absolute value at most 4 over (Q)∞² (for k = 3, rows 1 and 4, they are Theorem 130). The totals Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ}[a], [b] lose one factor (Q)∞: coefficients 0, ±1 over (Q)∞ for k = 2 (Theorems 116, 117), at most 3 over (Q)∞² for k = 3, 4.
- **Lemmas P120, P121, P122 (proved; known: P120 is the finitized formula of Andrews, Baxter and Forrester, P121 and P122 are the path transform of Foda and Welsh, arXiv:math/9811156, read backwards; v146).** The paths of L steps in the strip [1, k] from ρ to r, with an up-step as tail and Q^{u/2} for every straight vertex u, have the generating function Q^{(r−ρ)(r−ρ+1)/4}X_L(r, ρ). The cuttings of a word of length C into R alternating blocks, by half the sum of the cuts, have the generating function Q^{W/2}[C + 𝔡; C]. Taking one step from every run of a path in [1, w+1] is a bijection onto the pairs of a path in [1, w] and a cutting of it.
- **Theorem 143 (proved; the path sums are the restricted generating functions of Foda and Welsh, the cut at s and Observation M29 were not found in the four papers read; v146).** For every k ≥ 2: the sum Φ(m, N) of Q^{e₀}Π[n_{i+1} − n_i + c_i; c_i] over the tuples of the rule for F₁(k, ℓ) with n_{k−1} = m, c = N is Q^{−(N−ℓ+1)/4}Σ_g Q^{W(g)/2} over the paths g of N steps in [1, k] from ℓ to 1 with m runs of up-steps, W(g) the sum of the positions of the turning vertices; for F₃ the same with the paths from ℓ to k and Q^{(N−k+ℓ)/4}. Cutting the path at the vertex s gives Observation M29, both parts, for all ℓ, s, κ.
- **Corollary 23 (proved, given the Durfee rectangle identity; v146).** For every k ≥ 2 and every component the collapsed formulas of Corollaries 20, 21 hold; det C ≠ 0; the coefficients of the lattice values in R_{k,1}, …, R_{k,k} span a space of dimension exactly ⌈k/2⌉ on even κ and ⌊k/2⌋ on odd κ (Observation M26 (d) for every k); Observation M11 for F₁(k, ·) is equivalent to k identities 𝔐_ρ = −Σ_ℓ (C⁻¹)_{ρ,ℓ}𝒩⁻_{(2k+1, 2k+1−2ℓ)} for single sums over the lattice values.
- **Observation M32 (verified; v147).** The dual sequence of the remainder c_κ (the α of the Bailey pair with β the remainder, relative to 1 and to Q), and that of the lattice values u_{−κ}, is 2Q^{⌈r/2⌉−1}(Q)∞Σ_{j≤J}(−1)ʲQ^{jr−(5j²+7j)/2}(1 − Q^{2j+1}) below the term j = J + 1, for J up to about r/5: with Q^{r²/4} the indefinite form (r/2 + j)² − 7j²/2. (12 ≤ r ≤ 121 for the remainder, r ≤ 40 for the lattice values.)
- **Observation M33 (verified for κ ≤ 12 below Q³⁶, v147; proved, given Theorem 149 of v154, which is this statement for every κ).** With S(z) = Σ_n (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}), s = Q^{1/2}, Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞ and the q-Hermite polynomials H_κ(z) = Σ_m [κ; m]z^{κ−2m}: Q^{κ/2}·CT[½Θ(z)S(z)H_κ(z)/((sz; Q)∞(s/z; Q)∞)] = 2u_{−κ} + π_κ with polynomials π_κ, π_κ(1) = 2^κ − 1. So the lattice values are, up to a polynomial, moments of one convergent series in two variables, and every single sum of the collapse is a constant term of a theta function against it.
- **Theorem 144 (v149; found as Observation M34 (a) of v148, verified there for κ ≤ 60 below Q²⁹⁸).** With E(z) = 1/((sz; Q)∞(s/z; Q)∞) and L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1} = Σ_{a≥0} x^{a+1}/(1 − xQᵃ): u_{−κ} = −½·Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)]. for every κ ≥ 0. So the generating function of the lattice values of k = 1 against the q-Hermite polynomials is −½·E(z)·(L(sz) + L(s/z)). Proof: the two starting values by folding the quadrant a, b ≥ 0 along a = b onto the cones of P₁, P₃ (Lemma P130); the three-term relation from a two-term recurrence for the moments of L against Θ alone, x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_m·Σ_j (−1)ʲQ^{j(j+1)/2}[m + j; j] (Lemmas P126, P127), carried to Θ·E by the q-Mehler formula and a triangular transform (Lemmas P128, P129). Observation M34 (b) of v148 says that the generating function of the π_κ is E(z)·(S(z) + L(sz) + L(s/z)); given the theorem it is Observation M33, and it is Corollary 29 of v154.
- **Theorem 145 (proved, given Theorems 111, 114, 118, 144 and Lemma P83; v150).** rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)}, rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)} for ℓ = 1, 2, β = 5 − 2ℓ: Observation M15 for the six series of k = 2, and Observation M11 for k = 2. **Lemma P131:** with Theorem 144, (Q)∞ times each of 𝔲_±, 𝔴_±, 𝔳_± is a double sum Σ_{a,b≥0} Q^{ab+n/2}(T_ε(n + j) − T_ε(n − j − 2)), n = a + b + 1, with theta series T_ε(m) = Σ_N Q^{(N−m)²/4}τ(N). **Lemmas P132, P133:** T₀(m), T₁(m) are signed powers of Q times the theta series of Rogers' identities, and in the combinations of the collapse only z₀₀z₁₀ − Q·z₀₁z₁₁ = 1 enters; the six rules are ∓½Q^{−j/2}Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)) with b₃(m) = ±Q^{m(m+2)/10}, b₁(m) = ±Q^{(m²+2m+2)/10} on two residue classes mod 5. **Lemma P134 (proved; every k):** for odd P ≥ 3, p = P + 2, α = P − 2j, 𝒩⁻_{(α,β)} = ½Q^{−j/2}Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)) with b_β(m) = (−1)^{⌊m/P⌋}Q^{m(m+2)/(2P)+((P−2)²−β²)/(8P)} for m + 1 ≡ ±(P − β)/2 mod P and 0 otherwise: the terms with a ≥ b are the points of the cone. **Corollary 26:** (★), Observation M30 (a) for k = 2 and (†) hold.
- **Theorem 146 (proved, given Theorem 144, Lemmas P119, P126, P134; v151).** For every k ≥ 1, every row 1 ≤ r ≤ k + 1 and every ℓ: Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)} (Observation M30 (a) for every k). **Corollary 27 (proved, given Theorem 146 and Corollary 21):** for every k ≥ 2, rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}, rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)}, rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}; Observations M11, M13 hold for every k, and M15 for these three series. **Lemma P135 (proved):** with Y_κ(r, ρ) = Q^{(κ²−(ρ−r)²)/4}X̃_κ(r, ρ) = Σ_j (Q^{(k+1)j²−ρj}[κ; (κ−r+ρ)/2 − (k+1)j] − Q^{(k+1)j²+ρj}[κ; (κ−r−ρ)/2 − (k+1)j]) and μ_{N,κ} = CT[Θ·z^N·H_κ]: Σ_κ [κ; (κ+t)/2]μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}, and Σ_κ Y_κ(r, ρ)μ_{N,κ}/(Q)_κ is the coefficient of z^N in G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), ϑ_ρ(z) = Σ_j Q^{(k+1)j²−ρj}z^{ρ−2(k+1)j}; the series 𝒳_{r,ρ} = Σ_κ Y_κH_κ/(Q)_κ converges, Θ·𝒳_{r,ρ} = G_{r,ρ} and 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}. **Lemma P136 (proved, given the Jacobi triple product):** Σ_ρ (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹J(z)B_β(z) with J = Σ_n (−1)ⁿQ^{n²/2}zⁿ = (Q)∞/E and B_β = Σ_m b_β(m)z^{−m}. **Lemma P137 (proved, given Theorem 144):** 𝔑_{r,ρ} = −½Σ_n γ_n sⁿ CT[zⁿ·E·G_{r,ρ}], and Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −½Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + r − 1) − b_β(n − r − 1)) for every integer r.
- **Theorem 147 (proved, given Corollary 21, Theorems 144, 146, Lemmas P104, P135 to P137; v152).** For every k ≥ 2, every ℓ and every odd α: rule(B_α(k, ℓ)) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}, e = (β − α)/2: Observation M15 for every B_α. **Lemma P138 (proved):** at q = 1/Q the weights satisfy ψ̃_{r+1}(x) = (x⁻¹ + x/Q)ψ̃_r(x) + (1 − x/Q)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x), and ψ̃_r(1) = γ_r = Σ_{i<r} Q^{i(r−1−i)}. **Lemma P139 (proved):** with 𝒟G = G + Q⁻¹x(1 − x/Q)G(x/Q) (so that Λ_v[𝒟G] = G(1) is the three-term relation), 𝐙F = s((x/Q)F + x⁻¹(F − F(Qx))) and τ(H_κ) = s^{−κ}x^κ: [(x⁻¹ + x/Q)ψ + (1 − x/Q)ψ(x/Q)]F = ψ·s⁻¹𝐙F + 𝒟(x⁻¹ψ·F(Qx)), τ((z + 1/z)f) = 𝐙τf, and for every solution v of the three-term relation Λ_v[ψ̃_r·τf] = M_v[s^{1−r}U_{r−1}f] + (τ(P_r f))(Q) with P_r = Σ_{m<r} γ_m s^{1+m−r}U_{r−m−1}. **Lemma P140 (proved; used in v153 for A_α):** m_j(x′) = φ̃_{2j+3}(x′)/x′ satisfies m_j = (x′⁻¹ + x′)m_{j−1} + (1 − x′)m_{j−1}(x′/Q) − m_{j−2}, and Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)f] + constants, with τ″(H_λ) = (x/Q)^{λ+1}.
- **Theorem 148 (proved, given Corollary 21, Theorem 144, Lemmas P124, P134, P135, P136, P140; v153).** For every k ≥ 2, every ℓ and every odd α: rule(A_α(k, ℓ)) = +𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}, d = (α − β)/2. **Corollary 28:** Observation M15 holds for all 2k(k+1) series of every k, and Observation M30 (a), (b). **Lemma P141 (proved):** with 𝐓H_λ = s^{−λ−1}H_{λ+1}: H_κ(z/s) − H_κ(sz) = (z − z⁻¹)s^{−κ}(1 − Q^κ)H_{κ−1}, and CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)CT[Θ·U_{N−1}f]. **Lemma P142 (proved):** s^{−ρ}(ϑ_{k+1−ρ} − ϑ_{−(k+1−ρ)})(z) = −z^{−k−1}(ϑ_ρ − ϑ_{−ρ})(z/s); the sums of Y_κ(1, k+1−ρ) against Q^{−λ−1}u_{−λ−1} with the polynomial U_c, times C_{ℓ,ρ}s^{−ρ} and summed over ρ, are −½Σ_n γ_n sⁿw_c(n) with w_c(n) = s^{−k−1}Σ_{i≤c} (s^{c−2i}b_β(n + k − c + 2i) − s^{2i−c}b_β(n − k − 2 − c + 2i)). **Lemma P143 (proved):** with 𝒲(a) = s^{−a}Σ_{a′,b′≥0} Q^{a′b′+n/2}(b_β(n + a) − b_β(n − a − 2)): 𝒲(a) = 2𝒩⁻_{(P−2a,β)} for 0 ≤ a ≤ k and 𝒲(P − a) = 𝒲(a) + 2([ℓ ≥ a + 1] + [ℓ ≥ a]) for 1 ≤ a ≤ k. **Lemma P144 (proved):** m_n(x′ = 1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n.
- **Theorem 149 (proved, given Lemma P80 of v102; v154).** For every κ ≥ 0: Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)] = 2u_{−κ} + π_κ; this is Observation M33 for every κ. **Corollary 29 (proved, given Theorems 144, 149):** Π(z) = Σ_κ H_κ(z)Q^{−κ/2}π_κ/(Q)_κ = E(z)·(S(z) + L(sz) + L(s/z)) (Observation M34 (b)), and 2u_{−κ} = Q^κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1) − π_κ with H_m(1) = Σ_j [m; j]. **Lemmas P145 to P147 (proved; P147 given Lemma P80 of v102):** with 𝓔_n = E/((sz; Q)_{n+1}(s/z; Q)_{n+1}) and y^{(n)}_κ = Q^{κ/2}·CT[½Θ𝓔_nH_κ], Qⁿy^{(n)}_{κ+1} − y^{(n)}_κ = −((Q)∞/(Q)_n²)·Q^κH_κ(1), hence y^{(n)}_κ = ((Q)∞/(Q)_n²)·Q^κ·Σ_l Q^{(n+1)l}H_{κ+l}(1) (P145; it also follows from Carlitz's extension of the q-Mehler formula and the q-Gauss sum, so it is not new); the moments of Θ·E·S are v_κ = Q^κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1), and v_{κ+2} = Q^{κ+2}(v_κ + h_κ − 1) + Q·v_{κ+1} with h_κ = Σ_m [κ; m]Qᵐ (P146); v₀ = 2u₀ and v₁ = 2u₋₁ + Q (P147).
- **Lemma P148 (proved, given Lemmas P135, P136; v155) and Observation M37 (verified; v155).** For a symmetric series f with the moments x_κ = Q^{κ/2}·CT[½Θ·E·f·H_κ]: Σ_ρ C_{ℓ,ρ}·Σ_κ Q^{−κ/2}Y_κ(r, ρ)x_κ/(Q)_κ = ½·CT[f(z)·θ_r(z)] with θ_r(z) = (z^r − z^{−r})z⁻¹B_β(z); so every row sum is a constant term against one theta function, and −4·𝒩⁻_{(2k+3−2r,β)} = s^{1−r}·CT[S·θ_r] − s^{1−r}·CT[(S + L(sz) + L(s/z))·θ_r] for 1 ≤ r ≤ k + 1. The second term is a polynomial for k = 1 and is not one for 2 ≤ k ≤ 5 (68 cases below Q¹²⁰: positive, growing coefficients; no sparse product with (Q)∞ or (Q²; Q²)∞); a partner made of partial theta functions, which is S for k = 1, fails as well. So the method of v154 gives no form of the negative coefficients of k ≥ 2 without the lattice values.
- **Theorem 150 (proved, given Lemma P135; v156).** The coefficients ξ_d of 𝒳_{1,ρ}(z) = Σ_κ Y_κ(1, ρ)H_κ(z)/(Q)_κ satisfy ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d, ξ_{−d} = ξ_d, and ξ_d = 0 unless d ≡ ρ − 1 mod 2, for every k; this is Observation M36 (a). **Corollary 30:** for k ≥ 2, 𝒳_{1,ρ}(z) = Σ_{d₀=0}^{2k−3} ξ_{d₀}·Σ_n Q^{(k−1)n²+d₀n}z^{d₀+2(k−1)n}, and ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k−1)) − C. **Lemmas P149, P150 (proved):** the proof is formal. The numerator N = z⁻¹(ϑ_ρ − ϑ_{−ρ}) vanishes at ±s^m for every m, so it is divisible, among series with Gaussian coefficients, by (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²) (P149); hence ord ξ_d ≥ |d| − C (P150), and then the substitutions z → s^{±1}y are homomorphisms into a ring of Laurent series without zero divisors, in which the quasi-periodicities of N and of the denominator can be divided.
- **Theorem 151 (proved, given Lemma P82 of v104, Lemma P135 and Theorem 150; v157).** The homogeneous parts for every k: with the theta functions 𝒜(z) = Σ_j Q^{10j²+2j}(z^{−10j} − z^{−10j−2}) + Q^{3/2}Σ_j Q^{10j²+8j}(z^{−10j−3} − z^{−10j−5}) and ℬ(z) = Σ_j Q^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + Q^{−1/2}Σ_j Q^{10j²+4j}(z^{−10j−1} − z^{−10j−3}), a_κ = Q^{κ/2}CT[𝒜H_κ] and b_κ = Q^{κ/2}CT[ℬH_κ] (Lemma P151), so 𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] and 𝔑_{r,ρ}[b] = CT[ℬ·𝒳_{r,ρ}]; for k ≥ 2 these are Σ_{d₀} ξ_{d₀} times sums of r single theta series with the quadratic part 5(k−1)(2k+3)m². **Lemma P152 (proved, given Lemma P153 of v158, the expansion of the reciprocal of a theta function):** (Q)∞³·ξ_d = Σ_j Q^{(k+1)j²−ρj}(h((ρ−1−2(k+1)j−d)/2) − h((−ρ−1+2(k+1)j−d)/2)) with h(m) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nm} for m ≥ 0 and −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+n|m|} for m < 0: double sums of Hecke type. **Observation M38 (verified):** (Q)∞²ξ_{d₀} has only the coefficients 0, ±1 for k ≤ 5 and growing coefficients for k = 6, 7, 8, while (Q)∞² times the homogeneous parts keeps coefficients of absolute value ≤ 3 for k ≤ 7; so their smallness is a cancellation between the residues d₀ and is not explained.
- **Observation M36 (verified for k ≤ 8, v151; proved, given Theorem 150 of v156, which is (a) for every k, and Theorem 152 of v158, which is (b)).** The coefficients ξ_d of 𝒳_{1,ρ} satisfy ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d, and for k = 3 they are powers of Q times the characters of the Ising model over (Q)∞: 𝒳_{1,ρ} is the Weyl–Kac character of level k − 1 (interpretation).
- **Theorem 152 (proved, given Lemma P135 and, for k = 2, Theorem 150; v158).** The first row of the kernel in closed form. k = 2: 𝒳_{1,ρ}(z) = (1/(Q)∞)·Σ_n Q^{n²+(ρ−1)n}z^{ρ−1+2n}. k = 3, with ϑ_± = Σ_m (±1)^m Q^{m²/2}z^{2m} and s = Q^{1/2}: 𝒳_{1,1} = ((−s; Q)∞ϑ₊ + (s; Q)∞ϑ₋)/(2(Q)∞), 𝒳_{1,3} = ((−s; Q)∞ϑ₊ − (s; Q)∞ϑ₋)/(2s(Q)∞), 𝒳_{1,2} = ((−Q; Q)∞/(Q)∞)·Σ_m Q^{m(m+1)/2}z^{2m+1}; the proof is the Jacobi triple product and the uniqueness of the kernel. The coefficients are powers of Q times ½((−s; Q)∞ + (s; Q)∞), ((−s; Q)∞ − (s; Q)∞)/(2s), (−Q; Q)∞ over (Q)∞, the three Ising characters: Observation M36 (b). **Corollary 31:** with Theorem 151, the homogeneous parts of k = 2 (Theorems 112, 115 again) and of all four rows of k = 3. **Lemma P153 (proved, given Jacobi's identity for (Q)∞³):** Θ″·R = (Q)∞³ for the formal series R = Σ_{m≥0} h(m)z^{−2m} + Σ_{m≥1} h(−m)z^{2m}, from the relation Q^m r_m + Q r_{m−1} = Q^m of its coefficients. **Lemma P154 (proved):** the coefficient of z^N in S(z) = Σ_n (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}) is s^{|N|}Σ_i w_iQ^{i|N|} with w_i = Q^{−i(i+1)}(𝒫_i/(Q)∞ − 1), 𝒫_i the partial sums of the pentagonal series; by a telescoping sum.
- **Corollary 25 (proved, given Lemma P80 of v102; v149).** Q^κ(Q)∞·Σ_n γ_n(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −Q^{κ/2}·Σ_m [κ; m]·Σ_n γ_n Q^{n/2}θ_{n+κ−2m}, γ_n = Σ_{j<n} Q^{j(n−1−j)}: the double sums of v102 with (Q)∞/(Q)_N are sums of signed powers of Q.
- **Lemmas P123 to P125 (proved; v148).** Θ(z)E(z) is a product of two theta series and CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2), τ(N) = (−1)^{⌊N/3⌋}Q^{N(N+2)/6} for N ≢ 2 mod 3 and 0 otherwise (P123). L(x) = x²L(Qx) + x(1 + x)/(1 − x), and L(sz) − L(s/z) is a quotient of products (P124; the second part is Kronecker's identity). Observation M34 (a) is equivalent to its cases κ = 0, 1 and CT[Θ·E·L(sz)·((z + z⁻¹ − s)H_{κ+1} − H_κ)] = 2Q·s^κ for κ ≥ 0 (P125); all three are proved in v149.
- **Corollary 24 (proved, given Theorem 144; v148).** u_{−κ} = −½·Q^{κ/2}·Σ_m [κ; m]·Σ_{a,b≥0} Q^{ab+n/2}θ_{n+κ−2m} with n = a + b + 1 and θ_N = τ(N) − τ(N − 2); in particular P₁ = ½·Σ_{a,b≥0} Q^{ab+n/2}θ_n (checked against the cone sum below Q¹⁰⁰⁰), a sum over a cone of the form (a² + 8ab + b²)/6 of discriminant 60. The dual sequence of the lattice values is given exactly by such sums.
- **Observation M35 (verified; v148).** π_κ = −c_κ + π̃_κ (proved), π̃_κ(1) = 2^κ − F_{κ+1} (proved). The dual sequence of π̃ is that of Observation M32 with the partial sums Σ_{|n|≤j} (−1)ⁿQ^{n(3n−1)/2} in place of (Q)∞ and the opposite sign, below the turn (12 ≤ r ≤ 82). For k = 2 the single sums with c, π, π̃ in place of the lattice values are, times (Q)∞, series with small coefficients that are not sparse.
- **Interpretation.** For general k the inner sums of the rule are fermionic forms of finitized characters of the unitary minimal model M(k, k+1) (Theorem 143; for k = 4 also Theorem 137); for k = 3 this is the free fermion of the Ising model, which is the source of the finite products.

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
| Theorem 119 | Theorems 116, 117 (they define m), W_k of (F1) | η(−1/z) = √(z/i)·η(z) and Poisson summation for Σ_{M≡c (140)} e(zM²/280) (classical: Poisson summation, proved in v108 §1; Dedekind's law, Siegel 1954, also derived by Poisson from Euler's pentagonal theorem; both checked to 40 digits) |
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
| Lemma P119, Theorem 141 (summability for every k) | the rule of v101, the definition of the tilted rules (v105), Lemma P118 | — |
| Theorem 142 (k = 3 in the language of v143) | Theorem 125, Lemmas P116, P117 | the Durfee rectangle identity |
| Corollary 22 (k = 2) | Lemmas P116, P117, Theorems 111, 140, 141, Lemma P118 | the Durfee rectangle identity |
| Lemma P120 | Lemma P116 | — |
| Lemmas P121, P122 | — | the generating function of the partitions in a box |
| Theorem 143 (M29 for every k) | the rule of v101, Theorem 141 (a), Lemmas P120, P121, P122 | — |
| Corollary 23 (the collapse for every k) | Theorems 141, 143, Lemmas P117, P118, P120 | the Durfee rectangle identity |
| Lemma P123 | — | the Jacobi triple product, Euler's pentagonal number theorem |
| Lemma P124 | — | Kronecker's identity (from memory; checked numerically) |
| Lemma P125 | the three-term relation of the lattice values (v103) | the three-term recurrence of the q-Hermite polynomials |
| Corollary 24 | Theorem 144, Lemma P123 | — |
| Lemma P126 | — | the Jacobi triple product, the q-binomial theorem |
| Lemma P127 | Lemma P126, Lemma P124 (i) | — |
| Lemma P128 | Lemma P127 | the q-Mehler formula (proved there) |
| Lemma P129 | — | — |
| Lemma P130 | Lemma P123, the definition of the cone sums of k = 1 | — |
| Theorem 144 (the lattice values of k = 1 as moments) | Lemmas P127 to P130 | — |
| Corollary 25 | Theorem 144, Lemma P80 of v102, Theorem 103 of v96 | — |
| Lemma P104 | the definitions of 𝒯₁, 𝒯₂, φ_α, ψ_m | Pascal's rule for Gaussian binomial coefficients |
| Corollary 14 | Theorem 124, Lemmas P101, P102 | the Lemma of v28 §1 |
| k = 1 of the conjecture | (F2) | the chain of v96 §4 |
| Corollary 10 | Theorem 119, (F1) for W₂² = 1 and the definition of Ψ_k, (F2) | none |
| Lemmas P131, P132, P133 | Theorem 144, Lemma P123, Theorem 118, Lemma P83 | the Durfee rectangle identity |
| Lemma P134 (the folding, every k) | the definition of the cone sums | — |
| Theorem 145 (the conjecture for k = 2, six series) | Theorems 111, 114, 118, 144, Lemmas P83, P131 to P134 | — |
| Corollary 26 ((★), M30 (a) for k = 2, (†)) | Theorem 145, Lemma P83, Corollary 22, Corollary 10 | — |
| Lemma P135 (the finitized characters against Θ) | Lemma P126 | — |
| Lemma P136 (the collapse as a product of two theta series) | the Jacobi triple product | — |
| Lemma P137 (the row sums as double sums) | Theorem 144, Lemmas P119, P135, P136 | — |
| Theorem 146 (M30 (a) for every k and every row) | Lemmas P134, P137 | — |
| Corollary 27 (the conjecture for F₁, A₃, F₃ of every k; M11) | Theorem 146, Corollary 21 (Theorems 141, 143) | — |
| Lemma P138 (the weights ψ_r at 1/Q: recurrence, value at 1) | Lemma P104, Lemma P124 | — |
| Lemma P139 (multiplication by ψ̃_r and the three-term relation) | Lemmas P126, P138 | — |
| Theorem 147 (M15 for every B_α, every k) | Corollary 21, Theorems 144, 146, Lemmas P135 to P137, P139 | — |
| Lemma P140 (the weights φ_α at 1/Q) | Lemma P104 | — |
| Lemma P141 (raising the index as a divided difference) | Lemma P126 | — |
| Lemma P142 (the row sums with the raised index) | Theorem 144, Lemmas P135, P136, P141 | — |
| Lemma P143 (the double sums for a and P − a) | Lemma P134 | — |
| Lemma P144 (the values m_n(1/Q)) | Lemmas P124, P140 | — |
| Theorem 148 (M15 for every A_α, every k) | Corollary 21, Lemmas P140, P142 to P144 | — |
| Corollary 28 (M15 for every k) | Theorems 147, 148 | — |
| Theorem 149 (M33 for every κ) | Lemmas P145 to P147; Lemma P80 of v102 | — |
| Corollary 29 (M34 (b)) | Theorems 144, 149 | — |
| Lemma P148 (the row sums as constant terms against θ_r) | Lemmas P135, P136 | — |
| Theorem 150 (M36 (a): the first row of the kernel consists of theta functions) | Lemmas P135, P149, P150 | — |
| Theorem 151 (the homogeneous parts for every k) | Lemma P82, Lemma P135, Theorem 150, Lemma P151 | — |
| Theorem 152 (the kernel for k = 2, 3 in closed form; M36 (b)) | Lemma P135, Theorem 150 | the Jacobi triple product, Euler's pentagonal number theorem |
| Lemma P152 (the kernel coefficients as double sums of Hecke type) | Lemma P135, Lemma P153 | Jacobi's identity for (Q)∞³ |

Theorems 111–118 concern the rule only: they hold whether or not the conjecture does. Theorem 119 uses the matrices W₁, W₂ of (F1), which know nothing of the rule; this is why it is a test of the conjecture.

### 0.4 Where a referee should look first

1. **Theorem 113, the specialisations of ρ₁** (Part 2, details (D1), (D2)): Bailey's lemma is used at ρ₁ = q^{1+j}, where a factor of the infinite product vanishes; the argument is analytic continuation in ρ₁. The bijectivity of 𝒯₁, 𝒯₂ on the stated spaces carries the definition of φ_α, ψ_m.
2. **Corollary 9, the boundary of the cone** (Part 2, (D4)): the comparison of the summation set of the Hecke form with the cone, including the diagonal families that give the Laurent polynomials.
3. **Theorems 116, 117, the hypotheses of the valence bound** (Part 6): that each term is by itself a form on Γ(840) with trivial multiplier (level 420 for the lattice 15m² + 35s², 840 for 6m² + 70s²), that all SL₂(ℤ)-translates are holomorphic at ∞ (Lemma P86 needs this), and that the fractional powers of Q in front agree within each identity. A reviewer (another model) singled out this point; the numerical test of Part 6 was added in reply. The inputs are taken from sources that were read: (S) from the restatement in arXiv:2512.15334 (Theorem 7.2, specialised to Γ(840) and the two lattices in the source check; holomorphy at the cusps because every SL₂(ℤ)-translate is a combination of coset theta series), the valence bound from Serre through Lemma P86; Schoeneberg 1939 itself was not read (library B16).
4. **Theorem 119, the reduction to constants** (Part 7): the linear independence of the 17 theta series (shown in the proof), the two transformation formulas (proved or cited in the proof, 6 Dec 2026), and the exact computation itself.
5. **The convergence of rule(S) as a formal power series** for k ≥ 3: proved for every k and every series A_α, B_α (Theorem 141 of v145: the exponent of a term, in closed form, is non-negative and tends to infinity); for F₁(3, ℓ), F₃(3, ℓ) also Step 6 of the proof of Theorem 125.

### 0.5 What is open

1. **The conjecture (M15) is settled for every k** (Corollary 28: Theorem 147 of v152 for the series B_α, Theorem 148 of v153 for the series A_α; M11, the statement for the forms of the paper, is Corollary 27 of v151; for k = 2 also Theorem 145). Open around it (v144, v145 and v150 to v153 were checked by the second model on 6 Dec): a search of the literature for Theorems 146 to 148 and Lemmas P135, P139, P141 to P143; a reading of the whole chain (v143 to v153) by a mathematician; and whether the negative coefficients have a q-hypergeometric form without the lattice values of k = 1 (the moments of the series S of v154 do not give one for 2 ≤ k ≤ 5: Observation M37 of v155).
2. **(†)** for k = 2 holds (Corollary 26 (d) of v150); by Corollary 10 it is the conjecture for six of the twelve series of k = 2 in another form. It was not proved on the routes described in the rest of this item, which is kept as a record of what was tried. The six remainders are sums of polynomials (nothing divergent enters them), and above the axis the same series of rational functions satisfy the analogous relation (by Theorem 113 and the paper); a proof would have to carry this from q to 1/q. A first test that I proposed carries no information (Part 7, [v109 §1]). The route through a two-dimensional state integral (Part 7, [v109 §3]) has three steps. Its second step was tried in v110 with the three solutions of v86: the integral is the rule term plus a correction (Theorem 121), so the route would need the transformation of that correction as well. At the special points the correction is (series in Q)·(tenth order mock theta function) + (series in Q)·(false theta function) (Lemma P93); the series in Q split into modular products times third order mock theta functions or false theta functions, plus remainders (Lemma P94, Observation M21). The remainders are not mock theta objects: they grow with the volume of the ideal tetrahedron as an imaginary exponent where Q^{1/2} tends to −1 (Observation M22, Corollary 11; Part 7, [v115 §2–§3]; proved from one ray at Q^{1/2} = −1 in [v121 §4–§5], Theorem 124 and Corollary 14). My assessment (Part 7, [v113 §3]): the structure is recognisable, but the remainders block a transformation law here just as they do in (†).
3. **The corrections 𝒞_k of Theorem 121:** the double sums G′(±1) of Lemma P95 carry everything in the series in Q that is not modular. They are not mock theta objects (Corollary 14: proved from the asymptotics on one ray at Q^{1/2} = −1, Theorem 124, whose two inequalities are certified by interval arithmetic, Lemma P103; Corollary 11 had derived it from the measured law of Observation M22), so the attempts listed in open item 2 of v114 could not succeed, and the fit of v115 §4 confirms it. Open: the law of Observation M22 in the other directions and at the other cusps (both steps of [v116 §4] are done on the ray arg x = arctan ½ only; near the tangent no bound by absolute values exists, Observation M25, and the split of Lemma P98 into U(±1), V(±1) does not help, Observation M24); whether G′(±1) or S_± belong to a third order analogue of the family 𝔉(z, y; q) of this project (Lemma P98 gives the two-variable function and its equations; a state integral for it and the series U(±1), V(±1) are open); what the tetrahedron volume in S_± means for (†); Theorem 121 for general contours (Observation M18); a kernel with zeros on the poles of the solutions; proofs of Observations M19, M20, M21.
4. **The positive-side counterparts of 𝒜\*, ℬ\*** are not theta series over (q)∞; not identified.
5. **Whether the series A_α, B_α are known.** (The closed form for φ_α, ψ_m that stood here is Lemma P104.)
6. **k ≥ 3.** The collapse for k = 3 is Theorem 125 (Part 8), and the homogeneous parts are identified (Observation M26 (b), (c): differences of products of two theta series, which is what v103 §0 item 5 saw). Observation M26 (a), (b), (c) are Theorems 126 to 130. Since v143 to v146 the collapse is a theorem for every k and every component (Theorems 141, 143, Corollary 23): the kernels are finitized characters of M(k, k+1) at 1/Q, the rank is ⌈k/2⌉ + ⌊k/2⌋, and the rule of every component, the middle ones included, is the matrix of characters of M(k+1, 2k+1) times single sums over the lattice values. These single sums, in the form of the rows 𝔑_{r,ρ}, give the negative coefficients of every component without a correction polynomial: Observation M30 (a), proved for every k and every row (Theorem 146 of v151). The homogeneous parts for k = 3, 4, 5 are not theta series over (Q)∞ (Observation M31). Open: the middle series A_α, B_α (item 1); the homogeneous parts for k ≥ 4 in closed form. (Until v150 this item named as a possible route the generating function of the lattice values, −½·E(z)·(L(sz) + L(s/z)) of Theorem 144, against which the single sums are constant terms of theta series; that is the route that worked: v150 for k = 2, v151 for every k.)
7. **Independent checks** of the items listed under "Status".

### 0.6 Relation to the literature

The paper has F₁ and F₃ (and F₂, F₄ for a second family, not treated here; the paper was read in full by the second model on 6 Dec 2026, and its definition (1.4) of F₄ has a misprint, see `docs/library.md`). In its §4, question 1) asks for q-hypergeometric interpretations of the negative coefficients of its forms and says that the authors could not find suitable Bailey pairs; question 2) asks the same for the positive or negative coefficients of the other components of the vector-valued forms **(literature, read)**. Theorem 113 with Corollary 9 answers question 2) for the positive coefficients, with the paper's own pairs. Questions 3) to 5) of its §4 (quantum modularity of the series Ũ_k^{(ℓ)}(−1; q), the modularity implied by their triple-sum expansions, Hecke characters) are not touched here. For the negative coefficients, question 1) is answered for the forms of the paper and every k by Corollary 27 of v151 (for k = 2 also Theorem 145 of v150), in the form: the same multiple sums at 1/q with the lattice values of k = 1, which are double sums; Observation M15 would answer question 2) for the remaining components, and is proved for A₃ as well. (Li–Ngo–Rhoades, *Renormalization and quantum modular forms*, read 6 Dec 2026, obtain the negative half from the positive one for σ and some other series by a sum of tails; their construction needs convergent terms at 1/q and does not apply to the series of the paper.) A search by another model found no earlier statement of the series A_α, B_α; I have not searched further, and this is no claim of priority. That sums over Rogers–Ramanujan polynomials give characters of M(5,7) (Theorems 112, 115) is, I believe, in the literature on the Bailey flow between minimal models (Foda–Quano; Berkovich–McCoy–Schilling; from memory, not looked up); the proofs here do not use it. Schur's and Rogers' identities are classical; they are proved here only to make the chain self-contained.

### 0.7 Numerical checks

Each addendum has its table and its scripts with complete run logs: `psi_star/v104` (the collapse, the pairings, the eight identities to Q³⁰⁰⁰), `psi_star/v105` (`components.py`: Theorem 113, Corollary 9 and Observation M15 for all components with k ≤ 4; `audit.py`: the Bailey steps one by one, the bases, the sets of Corollary 9 for k ≤ 8; `alpha3.py`; `ternary.py`), `psi_star/v106` (`m14.py`: the twelve identities to Q¹⁸⁵⁰⁰; `modularity_test.py`), `psi_star/v107` (`finite.py`: exact polynomial checks), `psi_star/v108` (`intertwine.py`, `exact.py`), `psi_star/v109` (`double.py`), `psi_star/v110` (`family.py`: Theorems 120, 121, Observation M18; `factor.py`: the correction for k = 2 in closed form), `psi_star/v111` (`special.py`: Lemmas P92, P93; `series.py`: Observation M19; `average.py`: Observation M20), `psi_star/v113` (`qside.py`: Lemma P94, Observation M21), `psi_star/v114` (`second.py`: Lemma P95), `psi_star/v115` (`forms.py`: Lemma P96; `cusps.py`, `splus.py`: Observation M22; `coeffs.py`, `hecke.py`: the growth of the coefficients and the fit), `psi_star/v116` (`blocks.py`: Lemma P97, Observation M23 (a); `sums.py`: Observation M23 (b), (c) and the heptagonal point), `psi_star/v117` (`family.py`: Lemma P98), `psi_star/v118` (`theorem.py`: Lemma P99, Theorem 122, Corollary 12), `psi_star/v119` (`companion.py`: Lemma P100; `growth.py`: Observation M24), `psi_star/v120` (`growing.py`: Theorem 123, Corollary 13), `psi_star/v121` (`ray.py`: Theorem 124, Lemma P102, the inequalities (I), (I′), Observation M25; `spiral.py`: the sum in the other order), `psi_star/v122` (`prove_v121_inequalities.py`: the certificate of Lemma P103, by another model; `check_certificate.py`: its check), `psi_star/v125` (`collapse3.py`: Theorem 125, the matrix, Observation M26 (a) to (c), the middle components, to Q¹⁰⁰; `rank.py`: Observation M26 (d)), `psi_star/v128` (`closed_forms.py`: Lemma P104 and the steps of its proof, exactly), `psi_star/v131` (`casoratian.py`: the equations and the determinant of Theorem 126, exactly), `psi_star/v132` (`bailey.py`: the Bailey pairs to n = 40, the lemma, the theta sums), `psi_star/v133` (`i3.py`: the six-term identity to n = 2000), `psi_star/v134` (`rogers14.py`: the pair, the lemma and the theta sums for the third column), `psi_star/v135` (`pairings.py`: the six sums and the eight pairings), `psi_star/v136` (`rank4.py`: the ranks and weights for k = 4), `psi_star/v137` (`system.py`: the system of Theorem 131 on the finite sums, the two certificates, rank two, Lemma P110; exact, nothing truncated), `psi_star/v138` (`odd.py`: the same for Theorem 132, with the certificate with two parameters), `psi_star/v139` (`all_l.py`: Theorems 133, 134 and Corollary 17 at the level of the sums), `psi_star/v140` (`terms.py`: Theorem 135), `psi_star/v141` (`coeffs.py`: Theorem 136, Observation M28), `psi_star/v142` (`bailey.py`: Lemmas P114, P115, Theorems 137 to 139, Corollary 18, the Macdonald identity numerically), `psi_star/v143` (`allk.py`: Lemmas P116, P117, Observation M29 for k = 2, …, 7, Theorem 140), `psi_star/v144` (`middle.py`: Observation M30 for all components, k = 2, …, 8), `psi_star/v145` (`answers.py`: Theorems 141, 142, Corollary 22, Observation M31), `psi_star/v146` (`paths.py`: Lemmas P120 to P122, Theorem 143 for k ≤ 8, by enumeration of the paths), `psi_star/v147` (`dual.py`: Observations M32, M33), `psi_star/v148` (`corr.py`: Observations M34, M35, Lemmas P123, P124, the double sums of Corollary 24 for P₁ and Q·P₃), `psi_star/v149` (`proof.py`: every step of the proof of Theorem 144, Corollary 25), `psi_star/v150` (`k2.py`: every step of the proof of Theorem 145; Lemma P134 for P ≤ 11), `psi_star/v151` (`proof.py`: every step of the proof of Theorem 146, and the theorem from the definitions for k ≤ 8; `kernel.py`: the Laurent coefficients of the kernel, Observation M36), `psi_star/v152` (`bfamily.py`: every step of the proof of Theorem 147, the theorem from the definitions for k ≤ 7, Lemma P140), `psi_star/v153` (`afamily.py`: every step of the proof of Theorem 148, the theorem from the definitions for k ≤ 7), `psi_star/v154` (`moments.py`: every step of the proof of Theorem 149, the theorem for κ ≤ 60 below Q⁴⁰⁰, Corollary 29 from the definitions), `psi_star/v155` (`rows.py`: Lemma P148 for k = 2 from the characters, Observation M37 for k ≤ 5 below Q¹²⁰), `psi_star/v156` (`theta.py`: every step of the proof of Theorem 150, the theorem for k ≤ 12 below Q²⁰⁰), `psi_star/v157` (`homog.py`: Lemma P151 as polynomials, Theorem 151 from the definition for k ≤ 7, Lemma P152, Observation M38), `psi_star/v158` (`closed.py`: Lemma P153 coefficient by coefficient, the telescoping identity of Lemma P154 as rational functions, Theorem 152 against the kernel computed by division). The second model's scripts are `psi_star/v106/check_v104_106.py`, `psi_star/v107/check_v107.py`, `psi_star/v108/check_v108.py`.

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
| Observation M30, Lemma P118, Corollary 21; the middle components: one formula for all components | v144 §1–§2 | Part 8 |
| Lemma P119, Theorems 141, 142, Corollary 22, Observation M31; summability for every k, k = 3 and k = 2 in the language of v143, the homogeneous parts | v145 §1–§4 | Part 8 |
| Lemmas P120 to P122, Theorem 143, Corollary 23; Observation M29 proved for every k by paths in a strip; the collapse for every k | v146 §1–§4 | Part 8 |
| Observations M32, M33; the dual sequences of the remainder and of the lattice values; the lattice values as q-Hermite moments | v147 §1–§3 | Part 8 |
| Observations M34, M35, Lemmas P123 to P125, Corollary 24; the generating function of the lattice values in closed form; the lattice values as double sums | v148 §1–§4 | Part 8 |
| Lemmas P126 to P130, Theorem 144, Corollary 25; the proof of Observation M34 (a) | v149 §1–§4 | Part 8 |
| Lemmas P131 to P134, Theorem 145, Corollary 26; the conjecture for k = 2 | v150 §1–§5 | Part 8 |
| Lemmas P135 to P137, Theorem 146, Corollary 27, Observation M36; the conjecture for F₁, A₃, F₃ of every k | v151 §1–§5 | Part 8 |
| Lemmas P138 to P140, Theorem 147; the conjecture for every B_α | v152 §1–§4 | Part 8 |
| Lemmas P141 to P144, Theorem 148, Corollary 28; the conjecture for every A_α | v153 §1–§4 | Part 8 |
| Lemmas P145 to P147, Theorem 149, Corollary 29; Observation M33 (M34 (b)) for every κ | v154 §1–§4 | Part 8 |
| Lemma P148, Observation M37; the method of v154 for k ≥ 2, a negative result | v155 §1–§2 | Part 8 |
| Lemmas P149, P150, Theorem 150, Corollary 30; Observation M36 (a) for every k | v156 §1–§3 | Part 8 |
| Lemmas P151, P152, Theorem 151, Observation M38; the homogeneous parts for every k (Observation M31 in part) | v157 §1–§4 | Part 8 |
| Lemmas P153, P154, Theorem 152, Corollary 31; the kernel for k = 2, 3 in closed form (Observation M36 (b)) | v158 §1–§3 | Part 8 |
| Lemma P104; closed forms for φ_α, ψ_m | v128 §1–§2 | Part 2 |

In the addenda, T_{2,ℓ} = −𝒩⁻_{(5,β)} and T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)}, R_{k,ℓ} = rule(F₁(k, ℓ)), R^{(3)}_{k,ℓ} = rule(F₃(k, ℓ)), and N_a^± are the cone sums with the fractional powers q^{Q(a)}, Q^{−Q(a)}. The labels in §0.2 and in the addenda are the current ones; how they changed when v106 and v107 were written is in the git history.

---

## Formalised in Lean

Generated from `lean/lean-status.json` (written by the Lean instance; status from `#print axioms`) and the verdicts of `docs/lean-review.md` (the second instance's comparison of each Lean statement with the addendum). "In part" lists the parts that are formalised; "given …" repeats a proviso of the review: the formal statement then holds given that input, which is not formalised. The text below is the addenda's and is not changed.

| result | addendum | Lean |
|---|---|---|
| Corollary 8 | v104 | Lean: in part (products; table) ([file](../lean/MockTheta/Theorem111.lean#L517); [review](../docs/lean-review.md#v104-corollary-8)) |
| Lemma P82 | v104 | Lean: proved ([file](../lean/MockTheta/SchurForms.lean#L409); [review](../docs/lean-review.md#v104-lemma-p82)) |
| Lemma P83 | v104 | Lean: proved ([file](../lean/MockTheta/LemmaP83.lean#L251); [review](../docs/lean-review.md#v104-lemma-p83)) |
| Theorem 111 | v104 | Lean: proved ([file](../lean/MockTheta/Theorem111.lean#L471); [review](../docs/lean-review.md#v104-theorem-111)) |
| Theorem 112 | v104 | Lean: proved ([file](../lean/MockTheta/Characters.lean#L479); [review](../docs/lean-review.md#v104-theorem-112)) |
| Corollary 9 | v105 | Lean: proved ([file](../lean/MockTheta/Corollary9.lean#L613); [review](../docs/lean-review.md#v105-corollary-9)) |
| Lemma P84 | v105 | Lean: proved ([file](../lean/MockTheta/SchurForms.lean#L239); [review](../docs/lean-review.md#v105-lemma-p84)) |
| Theorem 113 | v105 | Lean: proved, given Lemma 3 ([file](../lean/MockTheta/LemmaP104.lean#L405); [review](../docs/lean-review.md#v105-theorem-113)) |
| Theorem 114 | v105 | Lean: proved ([file](../lean/MockTheta/Theorem114.lean#L90); [review](../docs/lean-review.md#v105-theorem-114)) |
| Theorem 115 | v105 | Lean: proved ([file](../lean/MockTheta/Characters.lean#L345); [review](../docs/lean-review.md#v105-theorem-115)) |
| Lemma P87 | v107 | Lean: proved ([file](../lean/MockTheta/Schur.lean#L623); [review](../docs/lean-review.md#v107-lemma-p87)) |
| Lemma P88 | v107 | Lean: proved ([file](../lean/MockTheta/Schur.lean#L335); [review](../docs/lean-review.md#v107-lemma-p88)) |
| Theorem 118 | v107 | Lean: proved ([file](../lean/MockTheta/Characters.lean#L732); [review](../docs/lean-review.md#v107-theorem-118)) |
| Lemma P89 | v109 | Lean: proved ([file](../lean/MockTheta/LemmaP89.lean#L269); [review](../docs/lean-review.md#v109-lemma-p89)) |
| Lemma P104 | v128 | Lean: in part (φ_α; ψ_m) ([file](../lean/MockTheta/LemmaP104.lean#L352); [review](../docs/lean-review.md#v128-lemma-p104)) |
| Theorem 141 | v145 | Lean: in part (a; b) ([file](../lean/MockTheta/Theorem141.lean#L434); [review](../docs/lean-review.md#v145-theorem-141)) |
| Lemma P123 | v148 | Lean: in part (i; ii) ([file](../lean/MockTheta/LemmaP123.lean#L327); [review](../docs/lean-review.md#v148-lemma-p123)) |
| Lemma P124 | v148 | Lean: in part (i, recurrence) ([file](../lean/MockTheta/MomentsK1.lean#L177); [review](../docs/lean-review.md#v148-lemma-p124)) |
| Lemma P126 | v149 | Lean: in part (i; ii, N ≢ m mod 2; ii, j ≥ 0; ii, −m < j < 0; iii, j ≥ 0) ([file](../lean/MockTheta/MomentsK1.lean#L135); [review](../docs/lean-review.md#v149-lemma-p126)) |
| Lemma P127 | v149 | Lean: in part (i; ii; iii) ([file](../lean/MockTheta/MomentsK1.lean#L229); [review](../docs/lean-review.md#v149-lemma-p127)) |
| Lemma P128 | v149 | Lean: in part (ii) ([file](../lean/MockTheta/LemmaP129.lean#L338); [review](../docs/lean-review.md#v149-lemma-p128)) |
| Lemma P129 | v149 | Lean: proved ([file](../lean/MockTheta/LemmaP129.lean#L258); [review](../docs/lean-review.md#v149-lemma-p129)) |
| Lemma P130 | v149 | Lean: proved ([file](../lean/MockTheta/LemmaP130.lean#L540); [review](../docs/lean-review.md#v149-lemma-p130)) |
| Theorem 144 | v149 | Lean: proved ([file](../lean/MockTheta/LemmaP130.lean#L565); [review](../docs/lean-review.md#v149-theorem-144)) |
| Lemma P134 | v150 | Lean: proved ([file](../lean/MockTheta/LemmaP134.lean#L659); [review](../docs/lean-review.md#v150-lemma-p134)) |
| Lemma P135 | v151 | Lean: in part (i; ii; iii; iv, the bound) ([file](../lean/MockTheta/LemmaP135.lean#L293); [review](../docs/lean-review.md#v151-lemma-p135)) |
| Lemma P136 | v151 | Lean: proved ([file](../lean/MockTheta/LemmaP136.lean#L582); [review](../docs/lean-review.md#v151-lemma-p136)) |
| Lemma P137 | v151 | Lean: proved ([file](../lean/MockTheta/LemmaP137.lean#L384); [review](../docs/lean-review.md#v151-lemma-p137)) |
| Theorem 146 | v151 | Lean: proved ([file](../lean/MockTheta/LemmaP137.lean#L403); [review](../docs/lean-review.md#v151-theorem-146)) |
| Lemma P138 | v152 | Lean: proved ([file](../lean/MockTheta/LemmaP138.lean#L542); [review](../docs/lean-review.md#v152-lemma-p138)) |
| Lemma P139 | v152 | Lean: proved ([file](../lean/MockTheta/Theorem147.lean#L331); [review](../docs/lean-review.md#v152-lemma-p139)) |
| Lemma P140 | v152 | Lean: proved ([file](../lean/MockTheta/LemmaP140.lean#L385); [review](../docs/lean-review.md#v152-lemma-p140)) |
| Theorem 147 | v152 | Lean: proved, given Corollary 21 (a) of v144 ([file](../lean/MockTheta/Theorem147.lean#L538); [review](../docs/lean-review.md#v152-theorem-147)) |
| Lemma P141 | v153 | Lean: proved ([file](../lean/MockTheta/LemmaP141.lean#L400); [review](../docs/lean-review.md#v153-lemma-p141)) |
| Lemma P142 | v153 | Lean: proved ([file](../lean/MockTheta/LemmaP142.lean#L943); [review](../docs/lean-review.md#v153-lemma-p142)) |
| Lemma P143 | v153 | Lean: proved ([file](../lean/MockTheta/LemmaP143.lean#L642); [review](../docs/lean-review.md#v153-lemma-p143)) |
| Lemma P144 | v153 | Lean: proved ([file](../lean/MockTheta/LemmaP144.lean#L434); [review](../docs/lean-review.md#v153-lemma-p144)) |
| Theorem 148 | v153 | Lean: proved, given Corollary 21 (a) of v144 ([file](../lean/MockTheta/Theorem148.lean#L385); [review](../docs/lean-review.md#v153-theorem-148)) |


## Part 1. The setting: the rule and the split (v101 §1, v103 §1)

The formulas of the rule for F₁ and F₃ are a computation and are used by Theorem 111. Observation M11 is the case of the forms of the paper of the conjecture of §0.2 B. The split u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ is proved; Observation M14, stated here as it was found, is Theorem 116 of Part 6. The notation u_j, T_{k,ℓ}, R_{k,ℓ} is explained in §0.1 and §0.8; Theorem 103 of v96 and the contour integral of v102, which the remarks mention, are not in this document.

*From `docs/addendum-v101.md`, §1; text unchanged.*

### [v101 §1] The formulas

**The series at 1/Q (proved; a computation).** By (1.1) of the paper, H_n(k, ℓ; b; q) = Σ_{n=n_k≥n_{k−1}≥…≥n₁≥0} Π_{i=1}^{k−1} q^{n_i²+(1−b)n_i}·[n_{i+1} − n_i + c_i; n_{i+1} − n_i]_q with c_i = Σ_{r≤i} (2n_r + χ_r) − b·i. Only the factor i = k − 1 contains n. With [A; B]_{1/Q} = Q^{−B(A−B)}[A; B]_Q and (1/Q; 1/Q)ₙ = (−1)ⁿQ^{−n(n+1)/2}(Q;Q)ₙ, writing m = n_{k−1}, c = c_{k−1}:

  (−1)ⁿq^{n(n+1)/2}(q)ₙ·[n − m + c; n − m]_q at q = 1/Q  =  Q^{−n(n+1)}(Q)ₙ·Q^{−(n−m)c}·(Q^{n−m+1}; Q)_c/(Q;Q)_c,

and (Q^{n−m+1}; Q)_c = Σ_{j=0}^{c} (−1)ʲ[c; j]Q^{j(j−1)/2}Q^{(n−m+1)j}. This polynomial in Qⁿ vanishes for m − c ≤ n < m, and c ≥ m in all cases used, so the sum over n ≥ m is the sum over n ≥ 0.

**The rule for F₁ (b = 0).**

  R_{k,ℓ}(Q) = Σ_{0≤n₁≤…≤n_{k−1}} Q^{e₀}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q;Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2 + (1−m)j}·u_{j−c},

  e₀ = −Σ_{i≤k−1} (n_i² + n_i) − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c.

For k = 2 (one index m, c = 2m + χ, e₀ = m² + (χ − 1)m) this is the formula of §0 item 2. For k = 3: e₀ = n₁² + n₂² + linear terms.

**The rule for F₃ (b = 1).** F₃(k, ℓ; q) = Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2}H_n(k, ℓ; 1; q), and (−1)ⁿq^{n(n+1)/2}(q)_{n−1} at 1/Q is −Q^{−n²}(Q)_{n−1}. Since Σ_{n≥1} zⁿq^{n(n+1)/2}(q)_{n−1} = zq·𝒢(zq; q), the rule is Σ_{n≥1} Q^{jn}Q^{−n²}(Q;Q)_{n−1} := Q^{j−1}u_{j−1}, and

  R^{(3)}_{k,ℓ}(Q) = −Σ Q^{e₀′}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q;Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2 + (1−m)j + j − c − 1}·u_{j−c−1},

with e₀′ = −Σ n_i² − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c and the c_i for b = 1; tuples with some c_i < 0 do not occur (the binomial is 0).

**Observation M11 (verified here exactly to Q⁶⁰⁰; proved, given Corollary 27 of v151, which is this statement for every k ≥ 2; the four identities for k = 2 are also Theorem 145 of v150).** R_{2,ℓ} = T_{2,ℓ} (ℓ = 1, 2), R_{3,ℓ} = T_{3,ℓ} (ℓ = 1, 2, 3), R^{(3)}_{2,ℓ} = T^{(3)}_{2,ℓ}, R^{(3)}_{3,ℓ} = T^{(3)}_{3,ℓ}: ten identities between a multiple sum and a cone sum with weights 1 and ½.

*Remarks.*

1. **k = 1.** The rule gives R_{1,1} = u₀ and R^{(3)}_{1,1} = −Q⁻¹u₋₁, which are T_{1,1} = −P₁ and T^{(3)}_{1,1} = P₃ by Theorem 103 of v96. So M11 at k = 1 is that theorem.
2. **A chain.** In terms of cone sums, M11 expresses the negative cone sum of the lattice with (p, p′) = (2k + 3, 2k + 1) through the two negative cone sums of the lattice (5, 3) (u₀ = −P₁, u₋₁ = −Q·P₃ and the three-term relation). On the positive side the same step is the Bailey chain. A proof of M11 might be found as a chain for the negative cone; I have not looked.
3. **Convergence.** In the cases computed the terms have valuations that grow quadratically in the indices (for k = 2 like m²/2). u_j is of order Q^{−j} for j → −∞ (from the three-term relation). Not written as a proof.
4. **The question of the paper** (its Section 4, item 1) asks for "nice hypergeometric representations" of the negative coefficients and their relation to the F_j. Given M11, for k = 2, 3: the same multiple sum as F_j(k, ℓ; q), read at 1/q, with the innermost sum replaced by the lattice values of 𝒢 at 1/q, which are double sums.

*From `docs/addendum-v103.md`, §1; text unchanged.*

### [v103 §1] The split

From u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}: u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}. So with

  a₀ = 1, a₁ = 0;  b₀ = 0, b₁ = 1;  c₀ = c₁ = 0;
  x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} (x = a, b),  c_{κ+2} = Q^{κ+2}(c_κ − 1) + Q·c_{κ+1},

u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ for κ ≥ 0 **(proved)**. With x_κ = Q^κe_κ the homogeneous relation is e_{κ+2} = e_{κ+1} + Q^κe_κ, the relation of Schur's polynomials for the Rogers–Ramanujan identities **(classical)**.

For each tuple of the outer indices the inner sum of v101 §1 is finite, so it splits exactly. 𝒜\*, ℬ\*, 𝒞\* are the sums of the three parts over the outer indices. That these three sums converge separately is **verified** (the terms have growing valuations in the cases computed), not proved; a single part can begin with a negative power of Q (for F₃(2, 2): ℬ\* begins with −Q⁻¹).

**Observation M14 (verified here to Q³⁰⁰; proved, given Theorem 116 of v106, which is this statement).** For k = 2 the eight series (Q)∞𝒜\*, (Q)∞ℬ\* are the theta series of §0 item 2.

*Remarks.*

1. **Why theta series are plausible (derivation).** In the contour integral of v102, u₀ and u₋₁ are the integrals of Φ₀ and Φ₀·(Q/t). For an entire function φ of x = Q/t, the quasi-periodicity Φ₀(Qt)·Q = t⁻²(1 − t)Φ₀(t) gives ∮ [φ(x) − Q⁻²x(x − Q)φ(x/Q)]·Φ₀ dt = φ(1), the residue at t = Q. So 𝒜\*, ℬ\* are what is left of the kernel Ĥ(x) = Σ_κ h_κx^κ after subtracting such terms: Ĥ(x) = 𝒜\* + ℬ\*x + φ(x) − Q⁻²x(x − Q)φ(x/Q), 𝒞\* = φ(1). They are connection coefficients between the q-difference equation of Ĥ and that of the case k = 1, and connection coefficients of q-difference equations are typically theta quotients (Birkhoff; from memory). **Verified** for F₁(2, 1), F₁(2, 2) (Claude Opus, 6 Dec 2026, `psi_star/v103/check_phi.py`): with h_κ from Theorem 111 of v104 and 𝒜\*, ℬ\* from M14, the coefficients of φ, which the equation determines one by one (φ_n = h_n + Q^{−n}(φ_{n−2} − φ_{n−1})), have growing valuations, val φ_{2m} = (m + 1)(m + 2) as far as computed (m ≤ 10), and φ(1) = 𝒞\* to Q¹⁴⁷. With 𝒜\* or ℬ\* changed by Q⁵ the valuations of φ_n go to −∞. So 𝒜\*, ℬ\* appear to be the only values for which φ(1) converges (only these two perturbations were tried), which is the sense of "connection coefficients" intended here.
2. **Without M11** the observation is a statement about the multiple sums only: an identity of Rogers–Ramanujan type (Schur's polynomials of modulus 5 summed against the polynomials of modulus 7). It should be provable with Bailey pairs; I have not tried. It is proved in v106 by another route (Theorem 116 there).
3. **On the positive side** the same split, F₁(2, ℓ; q) = 𝒜(q)·𝒢(−1; q) + ℬ(q)·𝒢(−q; q) + 𝒞(q), converges too, slowly (the m-th term begins at qᵐ). Its coefficients were computed only to q¹³ and not identified.

---

## Part 2. Two q-series for every component; the conjecture (Theorem 113, Corollary 9, Lemma P104, Observation M15)

For all k. Theorem 113 and Corollary 9 are proved, given Lemma 3.1 of the paper and Bailey's lemma; the details (D1)–(D4) were added after a review. Observation M15 is the conjecture: verified, not proved.

*From `docs/addendum-v105.md`, notation; text unchanged.*

Notation. p = 2k + 3, p′ = 2k + 1, β = 2k − 2ℓ + 1 (1 ≤ ℓ ≤ k), α odd. H_n(k, ℓ; b; q) the polynomials of the paper (v101 §1). For a component (α, β), with X = 2pn + α, Y = 2p′ν + β and Q(a) = α²/(8p) − β²/(8p′):

  𝒩⁺(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν} q^{X²/(8p) − Y²/(8p′) − Q(a)},  𝒩⁻(Q) = Σ_{|X| ≤ |Y|} w·(−1)^{n+ν} Q^{Y²/(8p′) − X²/(8p) + Q(a)}  (w = ½ on |X| = |Y|, else 1),

the series of positive and of negative coefficients of the Maass form u_{α,β} of v99 (Lemma P79 there), with integer exponents: 𝒩⁺ = q^{−Q(a)}N_a⁺, 𝒩⁻ = Q^{Q(a)}N_a⁻. So T_{k,ℓ} = −𝒩⁻ for α = 2k + 1 and T^{(3)}_{k,ℓ} = +𝒩⁻ for α = 1. u_j (j ∈ ℤ) the lattice values of k = 1, a_κ, b_κ, c_κ, z₀₀, z₀₁, z₁₀, z₁₁, 𝔲_±, 𝔳_±, N(r, s) as in v104. Λ is the functional Λ[x^κ] = u_{−κ} on power series in x. (x)ₙ = (x; q)ₙ or (x; Q)ₙ according to the side.

*From `docs/addendum-v105.md`, §1–§2; text unchanged.*

### [v105 §1] Theorem 113: the series and their Hecke forms

**The pairs (literature, read: Lemma 3.1 of the paper).** Relative to a = 1: β_n = H_n(k, ℓ; 1; q) for n ≥ 1, β₀ = 0, α_n = −q^{(k+1)n²−n}(1 − q^{2n})·Σ_{ν=−n}^{n−1} (−1)^ν q^{−(p′ν²+βν)/2}. Relative to a = q: β_n = H_n(k, ℓ; 0; q), α_n = ((1 − q^{2n+1})/(1 − q))·q^{(k+1)n²+kn}·Σ_{|ν|≤n} (−1)^ν q^{−(p′ν²+βν)/2}.

*Where the pairs come from (note of 6 Dec 2026, Claude Opus; Lovejoy 2014 and Hikami–Lovejoy read in full, PDFs uploaded by Mario Klingemann).* The proof of Lemma 3.1 in the paper takes the pair relative to 1 from Hikami–Lovejoy (*Torus knots and quantum modular forms*, §5) and the pair relative to q from Lovejoy, *Bailey pairs and indefinite quadratic forms*, J. Math. Anal. Appl. 410 (2014) 1002–1013, Theorem 1.1 (i), with K → k and ℓ → k − ℓ. **Verified:** Lovejoy's β_n of (1.8) with K = k, ℓ_L = k − ℓ equals H_n(k, ℓ; 0; q) (27 cases, k ≤ 3, n ≤ 4; `psi_star/v105/check_lovejoy_pairs.py`); his α_n of (1.7) is the α_n above (linear coefficient 2(k − ℓ) + 1 = β). Lovejoy's construction (§3, Steps 1–8): from the unit pair relative to 1, alternate a chain step (ρ₁, ρ₂ → ∞) and Lemma 2.3, the "Bailey lattice replacement" of Bressoud–Ismail–Stanton (*Change of base in Bailey pairs*, Prop. 4.1: β_n ↦ qⁿβ_n, the exponent A of the unit-type α raised by one), ℓ_L times; then k − ℓ_L chain steps; the dual pair (Lemma 2.5); Lovejoy's own lattice step (Lemma 2.4, *A Bailey lattice*, PAMS 132 (2004), with a = 1, b → 0: relative to q, β unchanged); then m + 1 chain steps relative to q (part (i) at m = K − 1). For part (ii) Step 7 applies the lattice step of Agarwal–Andrews–Bressoud (Lemma 1.2 there) with a = q and ρ = σ = √q, which leaves β unchanged and only turns α into α_n(1 − q)/(1 − q^{2n+1}) − α_{n−1}q^{2n−1}(1 − q)/(1 − q^{2n−1}). So ℓ enters only through the number ℓ_L = k − ℓ of Bressoud–Ismail–Stanton steps, which put the linear term −Σ_{i≤ℓ_L} n_i into β; the step of Agarwal–Andrews–Bressoud occurs only in the degenerate form that does not change β. The shape of the linear term is the same as in Corollary 4.2 of Agarwal–Andrews–Bressoud, the mechanism is not. **The pair relative to 1 (Hikami–Lovejoy, *Torus knots and quantum modular forms*, read in full, accepted version uploaded by Mario Klingemann).** Their Proposition 5.2 is this pair with t = k, m = ℓ (α′_n has the linear coefficient 2t − (2m − 1) = β), and β_n = −q^{t−n}C^{(t,m)}_{n−1}, where C^{(t,m)}_n are the coefficients of the cyclotomic (Habiro) expansion (5.9) of J^{(t,m)}_N, defined in (5.6); for m = 1, J^{(t,1)}_N is the colored Jones polynomial of the left-handed torus knot T*(2, 2t+1). Their Proposition 5.3 writes C^{(t,m)}_n with Gaussian binomials whose top entries contain χ(m > j): this is (1.1) of Bringmann–Lovejoy–Rolen. **Verified:** H_n(k, ℓ; 1; q) = q^{k−n}·C^{(k,ℓ)}_{n−1}(q), the right side from their bosonic formula (5.10), for k ≤ 4, n ≤ 5, all ℓ (42 cases; `psi_star/v105/check_hikami_lovejoy.py`). So the polynomials of the components of type b = 1 (F₁, …) are the Habiro coefficients of the torus knots T*(2, 2k+1) and of their companions J^{(k,ℓ)}. Their proof of 5.2 (as of 3.1): Lovejoy's Theorem 1.1 (ii) with k = K = t, ℓ → t − m, m = 0 (Steps 1–8 above, with the step of Agarwal–Andrews–Bressoud only in its degenerate form ρ = σ = √q), minus a second pair ((3.11), (3.12) with ℓ = t − m − 1, iterated t times along the chain); the Gaussian form then follows by the q-binomial identities (3.17), (3.18), which turn the linear term −Σ_{i≤t−m} n_i into the χ(m > j) of the top entries. So for the pair relative to 1, too, ℓ enters through the Bressoud–Ismail–Stanton steps; the step of Agarwal–Andrews–Bressoud is used only to pass from the pair relative to q to one relative to 1 with the same β. Related, not used here: the same pair with b = 1/c = x in Bailey's lemma gives their U^{(m)}_t(x; q) and its Hecke form (Theorem 5.6), and U^{(m)}_t(−1; ζ_N) = F^{(m)}_t(ζ_N^{−1}) with Hikami's generalised Kontsevich–Zagier series (Theorem 5.5), quantum modular with the Andrews–Gordon theta functions (5.4).

**Bailey's lemma (classical), ρ₂ → ∞.** Σ_n (ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}β_n = ((aq/ρ₁)∞/(aq)∞)·Σ_n (ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}α_n/(aq/ρ₁)ₙ. Since (y)∞/(y)ₙ = (yqⁿ)∞, the right side is Σ_n ((aq^{n+1}/ρ₁)∞/(aq)∞)(ρ₁)ₙ(−aq/ρ₁)ⁿq^{n(n−1)/2}α_n, which is analytic in ρ₁ also where aq/ρ₁ is a power q^{−i}.

**Family 1 (a = 1).** Write A[φ] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}φ(qⁿ)β_n for a Laurent polynomial φ, and x = qⁿ.

- ρ₁ → 1, after division by 1 − ρ₁ ((2.2) of the paper): A[x] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}·(x/(1 − x))·α_n.
- ρ₁ = q^{1+j}, j ≥ 0: (q^{1+j})ₙ = (q)_{n+j}/(q)_j and (q^{n−j})∞/(q)∞ = 1/(q)_{n−j−1} for n > j, zero for n ≤ j. Multiplied by (q)_j: Σ_{n≥1} (−1)ⁿq^{n(n−1)/2−jn}(q)_{n+j}β_n = Σ_{n>j} (−1)ⁿq^{n(n−1)/2−jn}(q^{n−j})_{2j+1}α_n. Since (q)_{n+j} = (q)_{n−1}(x)_{j+1}, this is A[x^{−j}(x)_{j+1}] = Σ_n (−1)ⁿq^{n(n−1)/2}·x^{−j}(xq^{−j})_{2j+1}·α_n.

So A[φ] = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}·(𝒯₁φ)(qⁿ)·α_n/(1 − qⁿ), with the linear map 𝒯₁x = x, 𝒯₁[x^{−j}(x)_{j+1}] = x^{−j}(1 − x)(xq^{−j})_{2j+1}. The images g satisfy g(1/x) = x⁻²g(x); the functions x, x^{−j}(x)_{j+1} (0 ≤ j ≤ J) are a basis of the Laurent polynomials with exponents in [−J, 1], and their images are a basis of those with exponents in [−J, J + 2] and this symmetry (dimension J + 2; leading exponents). The function x^{−j}(1 + x^{2j+3})/(1 + x) = x^{−j} − x^{1−j} + … + x^{j+2} is one of them. **Definition:** for α = 2j + 3 (j ≥ −1), φ_α is the Laurent polynomial with 𝒯₁φ_α = x^{−j}(1 + x^α)/(1 + x). The first ones:

  φ₁ = x,  φ₃ = 1,  φ₅ = x⁻¹ + q⁻¹(1 − x),  φ₇ = x⁻² + (q⁻¹ + q⁻²)x⁻¹ − q⁻¹ − q⁻²x,  φ₉ = x⁻³ + (q⁻¹ + q⁻² + q⁻³)x⁻² + (q⁻⁴ − q⁻¹)x⁻¹ − q⁻² − q⁻³ − q⁻⁴.

(φ₃ = 1 because (q)_{n−1} = (q)ₙ + qⁿ(q)_{n−1}: 𝒯₁1 = (1 − x)² + x.)

**Family 2 (a = q).** Write B[ψ] = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙψ(qⁿ)β_n. With ρ₁ = q^{1+j}, j ≥ 0, multiplied by (q)_j: B[x^{−j}(qx)_j] = (1 − q)·Σ_n (−1)ⁿq^{n(n+1)/2}·x^{−j}(xq^{1−j})_{2j}·α_n (the factor is (q)_{n+j}/(q)_{n−j}, zero for n < j). Let 𝒯₂[x^{−j}(qx)_j] = x^{−j}(xq^{1−j})_{2j}; the images are the Laurent polynomials with g(1/(qx)) = g(x). **Definition:** ψ_m (m ≥ 1) is the Laurent polynomial with exponents in [1 − m, 0] and 𝒯₂ψ_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²). The first ones:

  ψ₁ = 1,  ψ₂ = 1 + x⁻¹,  ψ₃ = x⁻² + (1 + q⁻¹)x⁻¹,  ψ₄ = x⁻³ + (1 + q⁻¹ + q⁻²)x⁻² + q⁻²x⁻¹ − q⁻¹.

**Theorem 113 (proved, given Lemma 3.1 of the paper and Bailey's lemma).** For k ≥ 1, 1 ≤ ℓ ≤ k, |q| < 1:

- (i) for odd α ≥ 1:  A_α(k, ℓ; q) = −Σ_{n≥1} Σ_{ν=−n}^{n−1} (−1)^{n+ν} q^{pn²/2 − αn/2 − (p′ν²+βν)/2}·(1 + q^{αn});
- (ii) for α = p − 2m, m ≥ 1:  B_α(k, ℓ; q) = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{pn²/2 + αn/2 − (p′ν²+βν)/2}·(1 − q^{m(2n+1)}).

*Proof.* (i) A_α = A[φ_α] = Σ_n (−1)ⁿq^{n(n−1)/2−jn}(1 + q^{αn})α_n/(1 − q^{2n}), and α_n/(1 − q^{2n}) = −q^{(k+1)n²−n}Σ_ν; the exponent of q in n is (k+1)n² − n + n(n−1)/2 − jn = pn²/2 − αn/2. (ii) B_α = B[ψ_m] = (1 − q)Σ_n (−1)ⁿq^{n(n+1)/2+(1−m)n}((1 − q^{m(2n+1)})/(1 − q^{2n+1}))α_n, and the exponent is (k+1)n² + kn + n(n+1)/2 + (1 − m)n = pn²/2 + αn/2. All series converge absolutely for |q| < 1. ∎

For α = 1 and α = 2k + 1 these are the formulas for F₃ and F₁ in Proposition 3.2 of the paper.

**Corollary 9 (proved, given Theorem 113).** For odd 1 ≤ α ≤ 2k + 1 the formulas of §0 item 3 hold.

*Proof.* In (i) the term with q^{αn} is the term of the point −n. So A_α = −Σ_{(n,ν)∈D} (−1)^{n+ν}q^{e(n,ν)} with e(n, ν) = pn²/2 − αn/2 − (p′ν² + βν)/2 = X²/(8p) − Y²/(8p′) − Q(a) for X = 2pn − α, Y = 2p′ν + β (the coset (−α, β); the cone sum of (α, β) equals that of (−α, β) by (n, ν) ↦ (−n, −ν) and ν ↦ −ν), and D = {n ≥ 1, −n ≤ ν ≤ n − 1} ∪ {n ≤ −1, n ≤ ν ≤ −n − 1}. The cone is C = {|n − α/(2p)| > |ν + β/(2p′)|}. For n ≥ 1 it contains ν ∈ [1 − n, n − 1], and ν = −n exactly if αp′ < βp; for n = −m ≤ −1 it contains ν ∈ [−m, m − 1], and ν = m exactly if αp′ > βp; for n = 0 it contains ν = 0 exactly if αp′ > βp. So D = C if αp′ < βp, and otherwise D∖C = {(n, −n): n ≥ 1}, C∖D = {(−m, m): m ≥ 0}, all with sign +, with exponents n² − dn and m² + dm. Σ_{n≥1} q^{n²−dn} − Σ_{m≥0} q^{m²+dm} = Σ_{m=1−d}^{−1} q^{m²+dm} = Σ_{i=1}^{d−1} q^{−i(d−i)}, which is empty for d ≤ 1; and α > β implies αp′ > βp. For (ii): the term with q^{m(2n+1)} is the term of the point −n − 1 with the opposite sign of (−1)ⁿ, so B_α = Σ_{D₂} (−1)^{n+ν}q^{e₂} with X = 2pn + α and D₂ = {n ≥ 0, |ν| ≤ n} ∪ {n ≤ −1, |ν| ≤ −n − 1}. For n ≥ 0 the cone contains ν ∈ [−n, n − 1], and ν = n exactly if αp′ > βp; for n = −m ≤ −1 it contains ν ∈ [1 − m, m − 1], and ν = −m exactly if αp′ < βp. So D₂ = C if αp′ > βp, and otherwise D₂∖C = {(n, n): n ≥ 0}, C∖D₂ = {(−m, −m): m ≥ 1}, with exponents n² − en and m² + em; the difference of the two sums is Σ_{i=0}^{e} q^{−i(e−i)}; and α ≤ β implies αp′ < βp. ∎

*Remarks.*

1. **Consequences.** A_α + B_α is a Laurent polynomial. For instance F₁(k, ℓ; q) = −A_{2k+1}(k, ℓ; q) − Σ_{i=1}^{ℓ−1} q^{−i(ℓ−i)}: a second series for F₁, with the polynomials H_n(k, ℓ; 1; q).
2. **Against v103.** v103 §3 item 3 found that no single tilt q^{in} of the series of F₁ is a component. The components are sums of tilts: B_{2k−1} is the series of F₁ plus its tilt by q^{−n}, and A₃ is the series of F₃ tilted by q^{−n}; the tilts of F₃ were not tried there.
3. **Roots of unity.** A_α and B_α terminate at every root of unity. The argument of Corollary 6 of v99 (not repeated here) then gives for every component: 𝒩⁻(Q) tends to −B_α(ζ⁻¹) + Σ_{i=0}^{e} ζ^{i(e−i)} as Q → ζ. This is what Observation M15 predicts at the roots of unity, as in v101 §0 item 3.
4. **Novelty (literature, read: §4 of the paper).** The paper has F₁ and F₃ only (and F₂, F₄ for its other family). Its question 2) in §4 asks whether there are q-hypergeometric interpretations for the positive or negative coefficients of the other components of the vector-valued forms; its question 1) asks the same for the negative coefficients of the forms of F₁, …, F₄ and says that the authors could not find suitable Bailey pairs for it. Theorem 113 answers question 2) for the positive coefficients, with the paper's own pairs; Observation M15 would answer both questions for the negative coefficients. A search by another model (passed on by Mario Klingemann, 3 Dec 2026) found no earlier statement of these families; I have not searched further, and this is no claim of priority.

**Details of the proof (added 3 Dec 2026, after a review by another model passed on by Mario Klingemann; the points it asked for).**

- (D1) *The specialisations of ρ₁.* For a ∈ {1, q}, r ≥ 0 and ρ ≠ 0 let δ_n(ρ) = (ρ)ₙ(−aq/ρ)ⁿq^{n(n−1)/2} and γ_r(ρ) = Σ_{n≥r} δ_n(ρ)/((q)_{n−r}(aq)_{n+r}). For a Bailey pair, Σ_n δ_n(ρ)β_n = Σ_r α_rγ_r(ρ) by inserting β_n = Σ_{r≤n} α_r/((q)_{n−r}(aq)_{n+r}) and interchanging the sums; this is allowed for our two pairs for every ρ ≠ 0, since |α_r| ≤ 4(r + 1)|q|^{r²/2 − cr} (the exponent (k+1)r² minus p′r²/2 is r²/2), |δ_n(ρ)| ≤ Cⁿ|q|^{n(n−1)/2}, and the denominators are bounded below. The limiting form (2.1) of the paper with ρ₂ → ∞, applied to the pair α_n = δ_{n,r}, says γ_r(ρ) = E_r(ρ) := ((aq^{r+1}/ρ; q)∞/(aq)∞)·(ρ)_r(−aq/ρ)^r q^{r(r−1)/2} for generic ρ. Both sides are analytic in ρ ≠ 0 (the terms of γ_r are Laurent polynomials in ρ, and the series converges uniformly on compact sets), so the equality holds for all ρ ≠ 0, in particular at ρ = q^{1+j}, where a factor of the product may vanish. This gives the two families of identities of §1 without a limit in the final formulas. Each of them is checked separately as a power series (`audit.py`, part 1: k = 2, 3, j ≤ 3).
- (D2) *The bases.* x has lowest term x¹, and x^{−j}(x)_{j+1} has lowest term x^{−j} with coefficient 1 and highest term x¹. So x, x^{−j}(x)_{j+1} (0 ≤ j ≤ J) are J + 2 elements of the space V_J of Laurent polynomials with exponents in [−J, 1] (dimension J + 2) with different lowest exponents: a basis. 𝒯₁ is defined on this basis. The images x and x^{−j}(1 − x)(xq^{−j})_{2j+1} again have the lowest terms x¹ and x^{−j}, so they are independent; they have exponents in [−J, J + 2] and satisfy g(1/x) = x^{−2}g(x) (for the second: (xq^{−j})_{2j+1} = Π_{i=−j}^{j}(1 − xq^i), and x ↦ 1/x maps the product to −x^{−2j−1} times itself). The space W_J of such g has dimension J + 2 (x^{−1}g is a symmetric Laurent polynomial with exponents in [−J−1, J+1]). So 𝒯₁: V_J → W_J is bijective. The target x^{−j} − x^{1−j} + … + x^{j+2} lies in W_j, so φ_α exists and is unique in V_j. For the second family: x^{−j}(qx)_j (0 ≤ j ≤ J) is a basis of the Laurent polynomials with exponents in [−J, 0] (lowest terms x^{−j}); the images x^{−j}Π_{i=1−j}^{j}(1 − xq^i) have lowest terms x^{−j}, exponents in [−J, J], and are invariant under x ↦ 1/(qx); the space of such functions has dimension J + 1; the target x^{1−m}(1 + qx² + … + q^{m−1}x^{2m−2}) lies in it for J = m − 1. Checked symbolically for J ≤ 6 (`audit.py`, part 2).
- (D3) *The end cases.* A₁ and B_{2k+1} are the formulas of Proposition 3.2 of the paper for F₃ and F₁ (φ₁ = x, ψ₁ = 1).
- (D4) *The boundary of the cone.* αp′ = βp does not occur: p and p′ are coprime (odd, difference 2) and 0 < α < p. The comparison of the set D of the Hecke form with the cone in the proof of Corollary 9 is checked on the level of sets for all components with k ≤ 8 (`audit.py`, part 3): D equals the cone, or differs from it exactly by the two diagonal families of the proof.

---

### [v105 §2] Observation M15: the rule on all components

At q = 1/Q: (−1)ⁿq^{n(n+1)/2}(q)ₙ = Q^{−n(n+1)}(Q)ₙ and (−1)ⁿq^{n(n−1)/2}(q)_{n−1} = −Qⁿ·Q^{−n²}(Q)_{n−1}; the weights and the polynomials H_n are Laurent polynomials in Qⁿ with coefficients in ℤ[Q, Q⁻¹] (v101 §1). **The rule of v101:** sum over n first and put

  Σ_{n≥0} Q^{jn}Q^{−n(n+1)}(Q)ₙ := u_j  (family 2),   Σ_{n≥1} Q^{jn}Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}  (family 1),

for all j ∈ ℤ (for j > 0: u₁ = 1 − u₀ + Q⁻¹u₋₁ and u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}).

**Observation M15 (verified here exactly: k = 2 and 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰; proved, given Theorem 147 of v152 (the series B_α) and Theorem 148 of v153 (the series A_α), which together are this statement for every k ≥ 2).** For every k, ℓ and odd 1 ≤ α ≤ 2k + 1:

  rule(A_α(k, ℓ)) = 𝒩⁻(Q) − Σ_{i=1}^{d−1} Q^{i(d−i)},   rule(B_α(k, ℓ)) = −𝒩⁻(Q) + Σ_{i=0}^{e} Q^{i(e−i)}.

*Remarks.*

1. Together with Corollary 9: the pair (series, rule of the series) is, up to one Laurent polynomial read at q and at 1/Q, (∓𝒩⁺, ±𝒩⁻). In particular rule(A_α) + rule(B_α) is the Laurent polynomial of A_α + B_α at 1/Q: the rule respects the linear relation between the two families. This is not obvious from the rule (the two families use different polynomials H_n) and is a test of it.
2. For k = 2 this gives all six components, each twice.

*Added with v128:* the polynomials φ_α, ψ_m of Theorem 113 in closed form.

*From `docs/addendum-v128.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 A: 𝒯₁, 𝒯₂ are the linear maps with 𝒯₁x = x, 𝒯₁[x^{−j}(x)_{j+1}] = x^{−j}(1 − x)(xq^{−j})_{2j+1} and 𝒯₂[x^{−j}(qx)_j] = x^{−j}(xq^{1−j})_{2j} (j ≥ 0); φ_α for α = 2j + 3, j ≥ −1, is defined by 𝒯₁φ_α = x^{−j}(1 + x^α)/(1 + x), and ψ_m for m ≥ 1 by 𝒯₂ψ_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²). (x)ₙ = (x; q)ₙ, and [N; K] is the Gaussian binomial coefficient in q, zero unless 0 ≤ K ≤ N. New: y = x + x⁻¹, z = x⁻¹ + qx, s_r = q^r + q^{−r}, t_r = q^r + q^{1−r}, P_j(y) = Π_{r=1}^{j} (y − s_r), Q_j(z) = Π_{r=1}^{j} (z − t_r).

*From `docs/addendum-v128.md`, §1–§2; text unchanged.*

### [v128 §1] The closed forms

**Lemma P104 (proved).** The two formulas of §0 item 1 hold. Moreover φ_α and ψ_m are the only elements of the domains of 𝒯₁ and 𝒯₂ with the stated images.

*Proof.* *Step 1 (the note): the images.* For j ≥ 0, x^{−j}(1 − x)(xq^{−j})_{2j+1} = x^{−j}(1 − x)²·Π_{r=1}^{j} (1 − xq^r)(1 − xq^{−r}), and (1 − xq^r)(1 − xq^{−r}) = x·(y − s_r). So

  𝒯₁[x^{−j}(x)_{j+1}] = (1 − x)²·P_j(y) = x·(y − 2)·P_j(y).

In the same way x^{−j}(xq^{1−j})_{2j} = x^{−j}·Π_{r=1}^{j} (1 − xq^r)(1 − xq^{1−r}) and (1 − xq^r)(1 − xq^{1−r}) = x·(z − t_r), so 𝒯₂[x^{−j}(qx)_j] = Q_j(z).

*Step 2 (the note): the targets.* Let C₀ = 1, C₁ = y − 1, C_{n+1} = y·C_n − C_{n−1}. Then C_n(y) = x^{−n}(1 + x^{2n+1})/(1 + x) (both sides satisfy the recurrence and agree for n = 0, 1). So the target of φ_{2j+3} is x·C_{j+1}(y). Since C_{j+1}(2) = 1, R_j := (C_{j+1} − 1)/(y − 2) is a polynomial of degree j, and

  x·C_{j+1}(y) = x + x·(y − 2)·R_j(y).

Let D₀ = 0, D₁ = 1, D_m = z·D_{m−1} − q·D_{m−2}. The roots of λ² − zλ + q are x⁻¹ and qx, so D_m(z) = (x^{−m} − (qx)^m)/(x⁻¹ − qx) = x^{1−m}(1 − q^m x^{2m})/(1 − qx²), the target of ψ_m.

*Step 3 (the note): Newton expansions.* The domain of 𝒯₁ is spanned by x and the x^{−r}(x)_{r+1}, r ≥ 0; an element x·c + Σ_r a_r·x^{−r}(x)_{r+1} has the image x·[c + (y − 2)·Σ_r a_rP_r(y)]. The polynomials 1 and (y − 2)P_r(y), r ≥ 0, have different degrees, so they are linearly independent: 𝒯₁ is injective on its domain, and by Step 2 the image is the target of φ_{2j+3} exactly if c = 1 and R_j = Σ_r a_rP_r. The P_r, r ≥ 0, are a basis of the polynomials in y, so the a_r exist and are unique; call them A_{j,r}. In the same way ψ_m = Σ_r B_{m,r}·x^{−r}(qx)_r with D_m = Σ_r B_{m,r}Q_r, uniquely. (The coefficients are the divided differences of R_j at s₁, …, s_{r+1}, resp. of D_m at t₁, …, t_{r+1}; this form is not needed below.)

*Step 4 (the note): recurrences.* From C_{j+1} = yC_j − C_{j−1}: R_j = 1 + y·R_{j−1} − R_{j−2} for j ≥ 1, with R₀ = 1 and R₋₁ = 0. From the definitions y·P_r = P_{r+1} + s_{r+1}P_r and z·Q_r = Q_{r+1} + t_{r+1}Q_r. Comparing coefficients in the Newton bases:

  A_{j,r} = δ_{r,0} + A_{j−1,r−1} + (q^{r+1} + q^{−r−1})·A_{j−1,r} − A_{j−2,r},   A_{0,0} = 1, A_{−1,r} = 0;
  B_{m,r} = B_{m−1,r−1} + (q^{r+1} + q^{−r})·B_{m−1,r} − q·B_{m−2,r},   B_{1,0} = 1, B_{0,r} = 0,

with coefficients outside 0 ≤ r ≤ j, resp. 0 ≤ r ≤ m − 1, equal to 0. These recurrences determine all A_{j,r} and B_{m,r}.

*Step 5: the q-binomial coefficients satisfy them.* For N ≥ 2 and all K:

  (∗)  [N; K] = q^{N−K}·[N − 2; K − 2] + (1 + q^K)·[N − 1; K] − q^K·[N − 2; K].

Indeed, by the two forms of Pascal's rule, [N; K] − [N − 1; K] = q^{N−K}[N − 1; K − 1], [N − 1; K] − [N − 2; K] = q^{N−1−K}[N − 2; K − 1] and [N − 1; K − 1] = [N − 2; K − 2] + q^{K−1}[N − 2; K − 1]; so the right side of (∗) minus [N − 1; K] is q^{N−K}([N − 2; K − 2] + q^{K−1}[N − 2; K − 1]) = q^{N−K}[N − 1; K − 1].

Put B′_{m,r} = q^{−r(m−1−r)}[m + r; 2r + 1]. Multiplying the recurrence for B by q^{r(m−1−r)} turns it into (∗) with N = m + r, K = 2r + 1 (note m − 1 − r = N − K). The initial values agree: B′_{1,0} = 1, B′_{0,r} = [r; 2r + 1] = 0, and B′_{m,r} = 0 for r < 0 and for r > m − 1. So B = B′.

Put A′_{j,r} = q^{−(r+1)(j−r)}[j + r + 2; 2r + 2]. Multiplying the recurrence for A by q^{(r+1)(j−r)} gives, for r ≥ 1, (∗) with N = j + r + 2, K = 2r + 2. For r = 0 the term A_{j−1,−1} is absent and δ_{r,0} stands in its place; after the multiplication it is q^j = q^{N−K}[N − 2; 0], the first term of (∗) with K = 2. The initial values agree: A′_{0,0} = 1, A′_{−1,r} = [r + 1; 2r + 2] = 0, A′_{j,r} = 0 for r > j. So A = A′. ∎

*Remarks.*

1. **The first cases.** j = 1: φ₅ = x + q⁻¹[3; 2](1 − x) + x⁻¹(1 − x)(1 − qx) = x⁻¹ + q⁻¹(1 − x). m = 3: ψ₃ = [3; 1] + q⁻¹[4; 3]·x⁻¹(1 − qx) + x⁻²(1 − qx)(1 − q²x) = x⁻² + (1 + q⁻¹)x⁻¹. These are the polynomials printed in §0.2 A of the consolidated document.
2. **At q = 1** the coefficients are the binomial coefficients C(j + r + 2, 2r + 2) and C(m + r, 2r + 1), and the two expansions are those of Chebyshev polynomials in powers of y − 2 and z − 2 (classical).
3. **In the literature (from memory).** The basis P_r(y) = Π (y − q^r − q^{−r}) is, up to factors, the basis (qx, q/x; q)_r of the Askey–Wilson calculus, and expansions of polynomials in it are the q-Taylor expansions of Ismail and Stanton. So Lemma P104 is an instance of a known kind of expansion; I have not looked for the two formulas themselves.

---

### [v128 §2] The series

By definition A_α = Σ_{n≥1} (−1)ⁿq^{n(n−1)/2}(q)_{n−1}φ_α(qⁿ)H_n(k, ℓ; 1; q) and B_α = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(q)ₙψ_m(qⁿ)H_n(k, ℓ; 0; q) with α = p − 2m. At x = qⁿ: x^{−r}(x)_{r+1} = q^{−rn}(qⁿ)_{r+1} and x^{−r}(qx)_r = q^{−rn}(q^{n+1})_r, and (q)_{n−1}(qⁿ)_{r+1} = (q)_{n+r} = (q)ₙ(q^{n+1})_r. With Lemma P104 this gives the two formulas of §0 item 3 **(proved, a substitution)**.

*Remark.* In these formulas the weight of the n-th term is a combination of the (q)_{n+r}, 0 ≤ r ≤ j or m − 1, where the series of the paper have (q)_{n−1} or (q)ₙ alone. At q = 1/Q, (q)_{n+r} becomes (−1)^{n+r}Q^{−(n+r)(n+r+1)/2}(Q)_{n+r}, so in the rule of v101 the middle components are sums over n of terms with (Q)_{n+r}; whether this gives their single sums directly (the sums 𝔴_± of k = 2, and the missing ones of k = 3, v125 §6 item 3) was not examined.

---

## Part 3. k = 2: the collapse (Theorem 111, Lemma P83, the form (★))

Proved. The components with α = 3 (Theorem 114) follow in Part 5 with their pairings.

*From `docs/addendum-v104.md`, notation; text unchanged.*

Notation of v101 to v103: u_j the lattice values of k = 1; T_{2,ℓ} = −Q^{Q(a)}N_a^− for F₁(2, ℓ), T^{(3)}_{2,ℓ} = +Q^{Q(a)}N_a^− for F₃(2, ℓ); R_{2,ℓ}, R^{(3)}_{2,ℓ} the double sums of v101 §1; a_κ, b_κ, c_κ, 𝒜\*, ℬ\*, 𝒞\* of v103; χ = ℓ − 1. [A; B] is the Gaussian binomial in Q, zero unless 0 ≤ B ≤ A. (x)ₙ = (x;Q)ₙ.

Rogers' four series, and four sums over the lattice values:

  z₀₀ = Σ_j Q^{j²}/(Q)_{2j},  z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1},  z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j},  z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1};

  𝔲₊ = Σ_{i≥0} Q^{i²−i}·u_{−2i}/(Q)_{2i},  𝔲₋ = Σ_{i≥0} Q^{i²}·u_{−2i−1}/(Q)_{2i+1},
  𝔳₊ = Σ_{i≥1} Q^{(i−1)(i−2)}·u_{−2i}/(Q)_{2i−1},  𝔳₋ = Σ_{i≥0} Q^{(i−1)²}·u_{−2i−1}/(Q)_{2i}.

*From `docs/addendum-v104.md`, §1–§2; text unchanged.*

### [v104 §1] The collapse

**Theorem 111 (proved).** The four formulas of §0 item 1 hold in ℚ[[Q]].

*Proof.* By v101 §1, R_{2,ℓ} = Σ_{m≥0} [Q^{m²+(χ−1)m}/(Q)_c]·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j+1)/2−mj}·u_{j−c}, c = 2m + χ. Put κ = c − j and s = j. Then [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), and with m = (s + κ − χ)/2 the exponent is

  m² + (χ − 1)m − ms + s(s+1)/2 = (κ − χ)(κ + χ − 2)/4 + s²/4 + χs/2,

because m² − ms = ((κ − χ)² − s²)/4. For fixed κ ≥ 0 the pairs (m, s) with m ≥ 0, s = 2m + χ − κ ≥ 0 are exactly the s ≥ 0 with s ≡ κ − χ mod 2, and (−1)ˢ = (−1)^{κ−χ}. So the coefficient of u_{−κ} is

  h_κ = (−1)^{κ−χ}·Q^{(κ−χ)(κ+χ−2)/4}/(Q)_κ · Σ_{s≥0, s≡κ−χ (2)} Q^{s²/4+χs/2}/(Q)_s.

The exponent of every term is at least −¼ and tends to infinity with κ + s, and the u_{−κ} are power series, so every power of Q receives finitely many terms and the double sum may be summed by κ first. For χ = 0: the sum over even s is z₀₀ and that over odd s is Q^{1/4}z₀₁; (κ)(κ−2)/4 is i² − i at κ = 2i and i² − ¼ at κ = 2i + 1. For χ = 1: the sum over even s is z₁₀, over odd s it is Q^{3/4}z₁₁; (κ−1)²/4 is i² − i + ¼ at κ = 2i and i² at κ = 2i + 1. This gives the first two formulas.

For F₃, v101 gives R^{(3)}_{2,ℓ} = −Σ_m [Q^{mc−m²}/(Q)_c]·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(2−m)j−c−1}·u_{j−c−1} with c = 2m + χ − 1 ≥ 0. Put κ = c + 1 − j ≥ 1, s = j; [c; s]/(Q)_c = 1/((Q)_s(Q)_{κ−1}), m = (s + κ − χ)/2, and the exponent is ((κ − 3)² − (χ − 1)² − 8)/4 + s²/4 + χs/2. So the coefficient of u_{−κ} is −(−1)^{κ−χ}·Q^{((κ−3)²−(χ−1)²−8)/4}/(Q)_{κ−1} times the same sum over s, and (κ − 3)²/4 is (i−1)(i−2) + ¼ at κ = 2i and (i−1)² at κ = 2i + 1. ∎

*Remarks.*

1. **In the language of v102.** The kernel is Ĥ_{2,ℓ}(x) = Σ_κ h_κx^κ, an explicit entire function: its even and odd parts are those of Σ_κ Q^{(κ−1)²/4}x^κ/(Q)_κ, multiplied by Rogers' series. It satisfies Q²Ĥ(x/Q) − (x² + Q + Q²)Ĥ(x) + Q·Ĥ(Qx) = 0 (from h_κ(1 − Q^{κ−1})(1 − Q^κ) = Q^{κ−2}h_{κ−2}).
2. **The polynomials themselves.** At q = 1/Q, H_n(2, 1; 0; 1/Q) = Q^{−n²−n}·e_{2n+2}(Q), where e_κ are Schur's polynomials (a_κ = Q^κe_κ): the substitution r = n − m turns Σ_m q^{m²+m}[n+m; 2m] into Σ_r q^{(n−r)(n−r+1)}[2n−r; r]. So the polynomial of level k = 2 is the Rogers–Ramanujan polynomial of level k = 1 at the inverse base **(derivation**, with e_κ = Σ_r Q^{r²+r}[κ−2−r; r] for κ ≥ 2 and [A; B] at 1/q equal to q^{−B(A−B)}[A; B]; checked by hand at n = 1**)**.
3. The same computation on the positive side gives F₁(2, ℓ; q) as two single sums over the values 𝒢(−q^κ; q) with coefficients of Rogers' type in q. Not written out or verified.

---

### [v104 §2] The determinant, and M11 for k = 2

**Lemma P83 (proved).** Let r = Q^{1/2}, ω(x) = Σ_{s≥0} Q^{s²/4}xˢ/(Q)_s, and let E, O be its even and odd parts in x. Then E(x)·E(rx) − O(x)·O(rx) = 1 for all x. At x = 1: z₀₀z₁₀ − Q·z₀₁z₁₁ = 1.

*Proof.* Σ_s Q^{s²/4}xˢ(1 − Qˢ)/(Q)_s = Σ_{s≥1} Q^{s²/4}xˢ/(Q)_{s−1} = x·Q^{1/4}·ω(rx), so ω(x) − ω(Qx) = xQ^{1/4}ω(rx). Its even and odd parts: E(x) = E(Qx) + xQ^{1/4}O(rx), O(x) = O(Qx) + xQ^{1/4}E(rx). Let C(x) = E(x)E(rx) − O(x)O(rx). Inserting both, C(x) = E(Qx)E(rx) − O(Qx)O(rx) = C(rx). So C(x) = C(rⁿx) → C(0) = 1 (ω is entire). At x = 1: E(1) = z₀₀, O(1) = Q^{1/4}z₀₁, E(r) = z₁₀, O(r) = Q^{3/4}z₁₁. ∎

**Consequence (proved).** The matrix of the first two formulas of Theorem 111, [z₀₀, −z₀₁; −Q·z₁₁, z₁₀], has determinant 1 and the inverse [z₁₀, z₀₁; Q·z₁₁, z₀₀]. So the pair of statements R_{2,1} = T_{2,1}, R_{2,2} = T_{2,2} (Observation M11 for k = 2 and F₁) is equivalent to

  𝔲₊ = z₁₀·T_{2,1} + z₀₁·T_{2,2},  𝔲₋ = Q·z₁₁·T_{2,1} + z₀₀·T_{2,2}.   (★)

In the contour integral of v102, 𝔲_± = (1/2πi)∮ Φ₀(t)·W_±(Q/t) dt with W₊(x) = Σ_i Q^{i²−i}x^{2i}/(Q)_{2i}, W₋(x) = Σ_i Q^{i²}x^{2i+1}/(Q)_{2i+1}. For F₃ the same holds with 𝔳_± and T^{(3)}.

(★) is proved in v150 (Corollary 26 of Theorem 145), with the lattice values written as the double sums of Theorem 144 of v149; the attempt of v105 did not succeed. It replaces the double sums of M11 by single sums, and it is the form in which the proof for k = 2 was found.

---

## Part 4. The classical identities, proved (Lemmas P87, P88, Theorem 118)

Schur's polynomial identities and Rogers' four identities in the form (Q)∞z = T_a, by Pascal's rule; only Cauchy's summation is quoted. Parts 5 and 6 were written before this part and cite these identities as classical; §4 here says what rests on what now.

*From `docs/addendum-v107.md`, notation; text unchanged.*

Notation. [L; m] is the Gaussian binomial coefficient in Q, zero unless 0 ≤ m ≤ L. ⌊·⌋ is the floor. z₀₀ = Σ_j Q^{j²}/(Q)_{2j}, z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1}, z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j}, z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1}; T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}) (v106 §1). Sums over n, m, λ run over all integers; they are finite.

*From `docs/addendum-v107.md`, §1–§4; text unchanged.*

### [v107 §1] Pascal's rules and Lemma P87

**Pascal's rules (classical).** For L ≥ 1 and every integer c:

  (P1) [L; c] = [L−1; c] + Q^{L−c}[L−1; c−1],   (P2) [L; c] = [L−1; c−1] + Q^c[L−1; c].

Consequence: (P3) [L; m] − [L; m−1] = Q^m[L−1; m] − Q^{L−m+1}[L−1; m−2].

**Cauchy's summation (classical).** For N ≥ 0: Σ_{n≥0} Q^{n(n+N)}/((Q)ₙ(Q)_{n+N}) = 1/(Q)∞. (Every partition contains a largest rectangle with n rows and n + N columns; to its right is a partition with at most n parts, below it one with parts at most n + N.) With i = n + ρ resp. the same for ρ and −ρ−1 this gives, for every integer ρ,

  (C0) Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞,   (C1) Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞,

since [2i; i−ρ]/(Q)_{2i} = 1/((Q)_{i−ρ}(Q)_{i+ρ}) and [2i+1; i−ρ]/(Q)_{2i+1} = 1/((Q)_{i−ρ}(Q)_{i+ρ+1}).

**Lemma P87 (proved).**

(a) P(N) := Σ_λ (−1)^λ Q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋] = 1 for N ≥ 0.

(b) For j ≥ 0:

- (R00) 1 = Σ_n (Q^{6n²−n}[2j; j−3n] − Q^{6n²+5n+1}[2j; j−3n−1]),
- (R01) 1 = Σ_n (Q^{6n²−n}[2j+1; j−3n+1] − Q^{6n²+5n+1}[2j+1; j−3n−1]),
- (R10) Q^j = Σ_n Q^{6n²+2n}([2j; j−3n] − [2j; j−3n−1]),
- (R11) Q^j = Σ_n (Q^{6n²−4n}[2j+1; j−3n+1] − Q^{6n²+8n+2}[2j+1; j−3n−1]).

*Proof.* (a) P(0) = 1 (only λ = 0 contributes). P(N+1) = P(N): write λ = 2m or 2m + 1; the exponents are 6m² + m and 6m² + 7m + 2.

N = 2j. For λ = 2m the lower indices are j − 3m for both N + 1 and N, and by (P1) [2j+1; j−3m] − [2j; j−3m] = Q^{j+3m+1}[2j; j−3m−1]. For λ = 2m + 1 they are j − 3m − 1 and j − 3m − 2, and by (P2) [2j+1; j−3m−1] − [2j; j−3m−2] = Q^{j−3m−1}[2j; j−3m−1]. The two contributions to P(N+1) − P(N) are +Q^{6m²+4m+1+j}[2j; j−3m−1] and −Q^{6m²+4m+1+j}[2j; j−3m−1].

N = 2j + 1. For λ = 2m the lower indices are j + 1 − 3m and j − 3m, and by (P2) [2j+2; j+1−3m] − [2j+1; j−3m] = Q^{j+1−3m}[2j+1; j+1−3m]. For λ = 2m + 1 they are j − 3m − 1 for both, and by (P1) [2j+2; j−3m−1] − [2j+1; j−3m−1] = Q^{j+3m+3}[2j+1; j−3m−2]. The contributions are +Q^{6m²−2m+1+j}[2j+1; j+1−3m] and −Q^{6m²+10m+5+j}[2j+1; j−3m−2]; the second at m − 1 is −Q^{6m²−2m+1+j}[2j+1; j+1−3m].

(b) (R00) is P(2j) = 1 with n = −m in the terms λ = 2m and n = −m − 1 in the terms λ = 2m + 1 (using [L; c] = [L; L−c]); (R01) is P(2j+1) = 1 in the same way. (R10): for j = 0 both sides are 1. For j ≥ 1, by (P3) with L = 2j, m = j − 3n the right side is Q^j·Σ_n (Q^{6n²−n}[2j−1; j−3n] − Q^{6n²+5n+1}[2j−1; j−3n−2]), which is Q^j times the right side of (R01) for j − 1. (R11): after n ↦ n + 1 in the first terms the right side is −Σ_n Q^{6n²+8n+2}([2j+1; j−3n−1] − [2j+1; j−3n−2]), and by (P3) with L = 2j + 1, m = j − 3n − 1 this is −Q^j·Σ_n (Q^{6n²+5n+1}[2j; j−3n−1] − Q^{6n²+11n+5}[2j; j−3n−3]); with n ↦ n − 1 in the second terms this is Q^j times the right side of (R00). ∎

---

### [v107 §2] Theorem 118: Rogers' identities

**Theorem 118 (proved, given Cauchy's summation).** (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄.

*Proof.* Insert Lemma P87 (b) into the series and sum over j by (C0), (C1).

- z₀₀ = Σ_j Q^{j²}·1/(Q)_{2j} with (R00) and (C0) (ρ = 3n, 3n + 1): (Q)∞z₀₀ = Σ_n (Q^{6n²−n+9n²} − Q^{6n²+5n+1+(3n+1)²}) = Σ_n (Q^{15n²−n} − Q^{15n²+11n+2}) = T₂.
- z₁₀ = Σ_j Q^{j²}·Q^j/(Q)_{2j} with (R10) and (C0): (Q)∞z₁₀ = Σ_n (Q^{15n²+2n} − Q^{15n²+8n+1}) = T₁.
- z₀₁ = Σ_j Q^{j²+j}·1/(Q)_{2j+1} with (R01) and (C1) (ρ = 3n − 1, 3n + 1; ρ² + ρ = 9n² − 3n, 9n² + 9n + 2): (Q)∞z₀₁ = Σ_n (Q^{15n²−4n} − Q^{15n²+14n+3}) = T₃.
- z₁₁ = Σ_j Q^{j²+j}·Q^j/(Q)_{2j+1} with (R11) and (C1): (Q)∞z₁₁ = Σ_n (Q^{15n²−7n} − Q^{15n²+17n+4}) = T₄.

The interchange of the two sums is justified by absolute convergence for |Q| < 1 (all terms are power series with non-negative coefficients up to sign, and the exponents grow quadratically in n). ∎

With the quintuple product identity (v106 §2, from Carlitz and Subbarao) T_a is the product (Q^a, Q^{10−a}, Q^{10}; Q^{10})∞(Q^{10−2a}, Q^{10+2a}; Q^{20})∞, the usual form of Rogers' identities; this is not needed below.

---

### [v107 §3] Lemma P88: Schur's polynomial identities

**Lemma P88 (proved).** The two identities of §0 item 3.

*Proof.* For s = 0, 1 and L ≥ 0 let X_s(L) = Σ_n (−1)ⁿ Q^{c_s(n)}[L; ⌊(L−5n)/2⌋ + s], c_s(n) = n(5n+1)/2 − 2sn. The claim is D_κ = X₀(κ−1), e_κ = X₁(κ−1). Initial values: X₀(0) = X₀(1) = 1 = D₁ = D₂ and X₁(0) = 0 = e₁, X₁(1) = 1 = e₂ (only n = 0 contributes). It remains to show X_s(L+1) = X_s(L) + Q^L·X_s(L−1) for L ≥ 1. Write n = 2m or 2m + 1; c_s(2m) = 10m² + m − 4sm, c_s(2m+1) = 10m² + 11m + 3 − 4sm − 2s.

Case A, L = 2j (j ≥ 1). Lower indices for the tops (2j+1, 2j, 2j−1): n = 2m: (a, a, a − 1) with a = j − 5m + s; n = 2m + 1: (b + 1, b, b) with b = j − 5m − 3 + s.

- n = 2m: by (P1), then (P2): [2j+1; a] − [2j; a] − Q^{2j}[2j−1; a−1] = Q^{2j+1−a}[2j; a−1] − Q^{2j}[2j−1; a−1] = Q^{2j+1−a}[2j−1; a−2].
- n = 2m + 1: by (P2), then (P1): [2j+1; b+1] − [2j; b] − Q^{2j}[2j−1; b] = Q^{b+1}[2j; b+1] − Q^{2j}[2j−1; b] = Q^{b+1}[2j−1; b+1].

Since a − 2 = b + 1 = j − 5m − 2 + s and c_s(2m) + 2j + 1 − a = c_s(2m+1) + b + 1 = 10m² + 6m + 1 − 4sm − s + j, the two contributions cancel for every m.

Case B, L = 2j + 1 (j ≥ 0). Lower indices for the tops (2j+2, 2j+1, 2j): n = 2m: (a + 1, a, a) with a = j − 5m + s; n = 2m + 1: (b, b, b − 1) with b = j − 5m − 2 + s.

- n = 2m: by (P2), then (P1): [2j+2; a+1] − [2j+1; a] − Q^{2j+1}[2j; a] = Q^{a+1}[2j+1; a+1] − Q^{2j+1}[2j; a] = Q^{a+1}[2j; a+1].
- n = 2m + 1: by (P1), then (P2): [2j+2; b] − [2j+1; b] − Q^{2j+1}[2j; b−1] = Q^{2j+2−b}[2j+1; b−1] − Q^{2j+1}[2j; b−1] = Q^{2j+2−b}[2j; b−2].

The second at m − 1 has the lower index j − 5m + 1 + s = a + 1 and the exponent c_s(2m−1) + j + 5m − 1 − s = 10m² − 4m + 1 − 4sm + s + j = c_s(2m) + a + 1. So the contribution of n = 2m − 1 cancels that of n = 2m. ∎

---

### [v107 §4] What now rests on what

| statement | before | now |
|---|---|---|
| Lemma P82, Theorem 112 (v104); Lemma P84, Theorem 115 (v105) | given Schur's identities | proved, given Cauchy's summation (Lemma P88) |
| Corollary 8 (v104) | given Schur's and Rogers' identities | proved, given Cauchy's summation (Lemma P88, Theorem 118) |
| Theorems 116, 117 (v106) | given these, the quintuple product, the theorem on theta series of cosets, the valence formula, a computation | given the theorem on theta series of cosets (source check in v106), Serre's valence formula (Lemma P86), the computation; Rogers' series enter as (Q)∞z = T_a by Theorem 118 |

The chain for Observation M14: Theorem 111 (the collapse) → Theorem 112 (characters, by Lemma P88) → Theorem 118 → the twelve identities between theta series → the theorem on theta series of cosets and the valence bound → the computation to Q¹⁸⁵⁰⁰.

---

## Part 5. k = 2: the pairings are characters of M(5,7) (Lemmas P82, P84, Theorems 112, 114, 115, Corollary 8)

Proved, given Cauchy's summation (with Lemma P88 of Part 4 for the identities called "Schur's identities, classical" in the text, and Theorem 118 for Rogers' identities). "Observation M14 in this form" at the end of [v104 §4] is proved in Part 6.

*From `docs/addendum-v104.md`, §3–§4; text unchanged.*

### [v104 §3] The pairings

**Schur's identities (classical, from memory; in Andrews' form; verified here for κ ≤ 51).** Let e_κ, D_κ be defined by y_{κ+2} = y_{κ+1} + Q^κy_κ with e₀ = 1, e₁ = 0 and D₀ = 0, D₁ = 1 (so a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ). Then for κ ≥ 1

  D_κ = Σ_n (−1)ⁿQ^{n(5n+1)/2}[κ−1; ⌊(κ−1−5n)/2⌋],  e_κ = Σ_n (−1)ⁿQ^{n(5n−3)/2}[κ−1; ⌊(κ−1−5n)/2⌋ + 1].

Split by the parity of n and reflected ([A; B] = [A; A − B]) they read

  e_{2i} = Σ_j {Q^{10j²+3j}[2i−1; i−1−5j] − Q^{10j²+7j+1}[2i−1; i−2−5j]},  e_{2i+1} = the same with [2i; i−1−5j], [2i; i−2−5j];
  D_{2i} = Σ_j {Q^{10j²+j}[2i−1; i−1−5j] − Q^{10j²+9j+2}[2i−1; i−3−5j]},  D_{2i+1} = the same with [2i; i−5j], [2i; i−2−5j].

Schur's identities are proved in v107 (Lemma P88 there), by Pascal's rule; so Lemma P82, Theorem 112 and Corollary 8 no longer depend on identities quoted from memory, only on Cauchy's summation (added 2 Dec 2026).

**Lemma P82 (proved, given Lemma P88 of v107 (Schur's identities)).** For i ≥ 0:

- (E1) a_{2i} = Qⁱ·Σ_j Q^{10j²+2j}·([2i; i−5j] − [2i; i−5j−1]);
- (E2) b_{2i} = Qⁱ·Σ_j Q^{10j²+6j}·([2i; i−5j−1] − [2i; i−5j−2]);
- (O1) a_{2i+1} = Q^{i+2}·Σ_j Q^{10j²+8j}·([2i+1; i−5j−1] − [2i+1; i−5j−2]);
- (O2) b_{2i+1} = Qⁱ·Σ_j Q^{10j²+4j}·([2i+1; i−5j] − [2i+1; i−5j−1]).

*Proof.* By the two forms of Pascal's rule, [L; m] − [L; m−1] = Q^m[L−1; m] − Q^{L−m+1}[L−1; m−2] (the terms [L−1; m−1] cancel).

(E1) With L = 2i, m = i − 5j the right side is Q^{2i}·Σ_j {Q^{10j²−3j}[2i−1; i−5j] − Q^{10j²+7j+1}[2i−1; i−5j−2]}. In the first sum replace j by −j and reflect: Q^{10j²+3j}[2i−1; i−1−5j]. This is Q^{2i}e_{2i} = a_{2i}.

(E2) With L = 2i, m = i − 5j − 1: Q^{2i−1}·Σ_j {Q^{10j²+j}[2i−1; i−1−5j] − Q^{10j²+11j+3}[2i−1; i−5j−3]}. In the second sum j ↦ −j − 1 and reflection give Q^{10j²+9j+2}[2i−1; i−3−5j]. This is Q^{2i−1}D_{2i} = b_{2i}.

(O1) With L = 2i + 1, m = i − 5j − 1: Q^{2i+1}·Σ_j {Q^{10j²+3j}[2i; i−5j−1] − Q^{10j²+13j+4}[2i; i−5j−3]}, and j ↦ −j − 1 with reflection turns the second term into Q^{10j²+7j+1}[2i; i−5j−2]. This is Q^{2i+1}e_{2i+1}.

(O2) With L = 2i + 1, m = i − 5j: Q^{2i}·Σ_j {Q^{10j²−j}[2i; i−5j] − Q^{10j²+9j+2}[2i; i−5j−2]}, and j ↦ −j in the first term. This is Q^{2i}D_{2i+1}. ∎

**The summation used (classical; Cauchy).** Σ_{n≥0} Q^{n(n+N)}/((Q)ₙ(Q)_{n+N}) = 1/(Q)∞ for N ≥ 0. Hence for every integer ρ

  Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞,  Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞.

**Theorem 112 (proved, given Lemma P88 of v107 (Schur's identities)).** The eight evaluations of §0 item 4.

*Proof.* Insert Lemma P82 (first two rows) or Schur's identities (last two rows) and sum over i with the summation above.

- Σ_i Q^{i²−i}a_{2i}/(Q)_{2i} = Σ_j Q^{10j²+2j}(Q^{25j²} − Q^{(5j+1)²})/(Q)∞ = Σ_j (Q^{35j²+2j} − Q^{35j²+12j+1})/(Q)∞ = N(1,1)/(Q)∞.
- Σ_i Q^{i²−i}b_{2i}/(Q)_{2i} = Σ_j Q^{10j²+6j}(Q^{(5j+1)²} − Q^{(5j+2)²})/(Q)∞ = Q·N(3,1)/(Q)∞.
- Σ_i Q^{i²}a_{2i+1}/(Q)_{2i+1} = Q²·Σ_j Q^{10j²+8j}(Q^{(5j+1)(5j+2)} − Q^{(5j+2)(5j+3)})/(Q)∞ = Q⁴·N(4,1)/(Q)∞.
- Σ_i Q^{i²}b_{2i+1}/(Q)_{2i+1} = Σ_j Q^{10j²+4j}(Q^{5j(5j+1)} − Q^{(5j+1)(5j+2)})/(Q)∞ = N(2,1)/(Q)∞.
- Σ_{i≥1} Q^{(i−1)(i−2)}a_{2i}/(Q)_{2i−1} = Q²·Σ_L Q^{L²+L}e_{2L+2}/(Q)_{2L+1} = Q²·Σ_j (Q^{35j²+8j} − Q^{35j²+22j+3})/(Q)∞ = Q²·N(1,3)/(Q)∞.
- Σ_i Q^{(i−1)²}a_{2i+1}/(Q)_{2i} = Q²·Σ_i Q^{i²}e_{2i+1}/(Q)_{2i} = Q²·Σ_j (Q^{35j²+13j+1} − Q^{35j²+27j+5})/(Q)∞ = Q³·N(1,4)/(Q)∞.
- Σ_{i≥1} Q^{(i−1)(i−2)}b_{2i}/(Q)_{2i−1} = Q·Σ_L Q^{L²+L}D_{2L+2}/(Q)_{2L+1} = Q·Σ_j (Q^{35j²+6j} − Q^{35j²+34j+8})/(Q)∞ = Q·N(2,4)/(Q)∞.
- Σ_i Q^{(i−1)²}b_{2i+1}/(Q)_{2i} = Q·Σ_i Q^{i²}D_{2i+1}/(Q)_{2i} = Q·Σ_j (Q^{35j²+j} − Q^{35j²+29j+6})/(Q)∞ = Q·N(2,3)/(Q)∞.

In each line the exponents are those of N(r, s) after j ↦ −j where needed. ∎

*Remark.* N(r, s)/(Q)∞ is, up to a power of Q, the character χ_{r,s} of the minimal model M(5,7) (Rocha-Caridi's formula; classical, from memory). The first two rows give the column s = 1 (r = 1, 3, 4, 2), the last two the column s = 3 (r = 1, 2, 3, 4, using χ_{r,s} = χ_{5−r,7−s}). That sums of this kind over Rogers–Ramanujan polynomials give characters of M(5,7) is, I believe, in the literature on the Bailey flow between minimal models (Foda and Quano; Berkovich, McCoy and Schilling); I have not looked it up, and the proof above does not use it.

---

### [v104 §4] The coefficients of v103

**Rogers' identities (classical, from memory as to their source; verified here to Q⁴⁰⁰, the pair (a, b) found by trying all sixteen).** With P(a, b) = (Qᵃ, Q^{10−a}, Q¹⁰; Q¹⁰)∞·(Qᵇ, Q^{20−b}; Q²⁰)∞:

  (Q)∞z₀₀ = P(2, 6),  (Q)∞z₀₁ = P(3, 4),  (Q)∞z₁₀ = P(1, 8),  (Q)∞z₁₁ = P(4, 2).

These are proved in v107 in the form (Q)∞z = theta series (Theorem 118 there), by Pascal's rule (added 2 Dec 2026).

**Corollary 8 (proved, given Lemma P88 of v107 (Schur's identities); the last sentence also given Theorem 118 of v107 (Rogers' identities, as theta series)).** By linearity, 𝒜\*, ℬ\*, 𝒞\* are the right sides of Theorem 111 with a_κ, b_κ, c_κ in place of u_{−κ}. With Theorem 112:

| | (Q)∞·𝒜\* | (Q)∞·ℬ\* |
|---|---|---|
| F₁, ℓ = 1 | z₀₀N(1,1) − Q⁴z₀₁N(4,1) | Q·z₀₀N(3,1) − z₀₁N(2,1) |
| F₁, ℓ = 2 | Q⁴z₁₀N(4,1) − Q·z₁₁N(1,1) | z₁₀N(2,1) − Q²z₁₁N(3,1) |
| F₃, ℓ = 1 | −z₀₀N(1,3) + Q·z₀₁N(1,4) | Q⁻¹·(−z₀₀N(2,4) + z₀₁N(2,3)) |
| F₃, ℓ = 2 | Q·z₁₁N(1,3) − Q·z₁₀N(1,4) | z₁₁N(2,4) − Q⁻¹z₁₀N(2,3) |

So 𝒜\* and ℬ\* are sums of two products (theta series)·(theta series)/(Q)∞², hence modular functions.

**Observation M14 in this form (verified to Q³⁰⁰⁰).** Each entry of the table equals the theta series of M14: for instance P(2,6)·N(1,1) − Q⁴·P(3,4)·N(4,1) = (Q)∞·(f(1) + Q³f(29)), f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}.

*Remarks.*

1. **How a proof of the eight identities would go.** Both sides are modular forms of weight 1 on a congruence subgroup (products of two theta series in one variable, with the exponents N²/60, n²/35 on the left and M²/24, K²/280 on the right), so each identity follows from finitely many coefficients by the valence formula. With the principal congruence subgroup of level 840 the bound is of the order of Q¹⁸⁰⁰⁰, which is within reach by machine since all series are sparse; the level and the multiplier have to be written down with care. Not done here. Done in v106 by this route (Theorem 116 there): the bound is exactly Q¹⁸⁴³², and since every term is a theta series of a coset of a binary lattice, each term is by itself a form on Γ(840) and no multiplier has to be tracked.
2. **Three quadratic fields (derivation).** The left sides are theta series of the binary form 14N² + 24n², the right sides of 35M² + 3K² (both over 840). Their discriminants belong to ℚ(√−21) and ℚ(√−105), which differ by ℚ(√5). So the forms on the two sides are of the kind that has descriptions by two imaginary quadratic fields and a real one; the real field ℚ(√5) is that of the indefinite lattice of k = 1. v105 puts the products in these theta identities and in (★) into one ternary quadratic space (§5 of v105).
3. **What M14 means now.** For k = 2 the homogeneous part of each negative half is (Rogers' series)·(character of M(5,7))·u₀ plus the same with u₋₁. The moduli 20, 35 and the single theta series of modulus 35·(1/2) of v103 are three descriptions of the same modular functions.

*From `docs/addendum-v105.md`, §3; text unchanged.*

### [v105 §3] k = 2: the components with α = 3

**Theorem 114 (proved, given Theorem 111 of v104).** The two formulas of §0 item 5.

*Proof.* By v104 (proof of Theorem 111), rule(F₃(2, ℓ)) = Σ_{κ≥1} h⁽³⁾_κ u_{−κ} with h⁽³⁾_κ = −(−1)^{κ−χ}Q^{((κ−3)²−(χ−1)²−8)/4}·Z_{χ,[κ−χ]}/(Q)_{κ−1}, where Z_{χ,ε} = Σ_{s≡ε (2)} Q^{s²/4+χs/2}/(Q)_s and χ = ℓ − 1. A₃ is the series of F₃ with qⁿ removed, that is with one more factor Qⁿ at 1/Q; so where the rule for F₃ gives Q^{j−1}u_{j−1} it now gives Q^j u_j, and rule(A₃(2, ℓ)) = Q·Σ_{κ≥0} h⁽³⁾_{κ+1} u_{−κ}. The coefficient is (−1)^{κ−χ}Q^{((κ−2)²−(χ−1)²−4)/4}·Z_{χ,[κ+1−χ]}/(Q)_κ. For χ = 0: Z_{0,1} = Q^{1/4}z₀₁, Z_{0,0} = z₀₀, and the coefficient is Q^{i²−2i}z₀₁/(Q)_{2i} for κ = 2i and −Q^{i²−i−1}z₀₀/(Q)_{2i+1} for κ = 2i + 1. For χ = 1: Z_{1,0} = z₁₀, Z_{1,1} = Q^{3/4}z₁₁, and the coefficient is −Q^{i²−2i}z₁₀/(Q)_{2i} and +Q^{i²−i}z₁₁/(Q)_{2i+1}. ∎

**With Observation M15 (verified to Q³⁰⁰; for these two identities proved, Theorem 145 of v150):** 𝒩⁻_{(3,3)} = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ and 𝒩⁻_{(3,1)} = −z₁₀𝔴₊ + z₁₁𝔴₋. The matrix has determinant −Q⁻¹ (Lemma P83 of v104), so equivalently

  𝔴₊ = −Q·z₁₁·𝒩⁻_{(3,3)} − z₀₀·𝒩⁻_{(3,1)},   𝔴₋ = −Q·z₁₀·𝒩⁻_{(3,3)} − Q·z₀₁·𝒩⁻_{(3,1)}.   (★₃)

**One kernel (proved; a comparison of exponents).** Let ω(x) = Σ_{s≥0} Q^{s²/4}xˢ/(Q)_s (v104 §2). The weights of the three pairs of sums are Taylor coefficients:

  Q^{(κ−1)²/4}/(Q)_κ of Q^{1/4}·ω(x/Q^{1/2})  (𝔲_±, α = 5);   Q^{(κ−2)²/4}/(Q)_κ of Q·ω(x/Q)  (𝔴_±, α = 3);   Q^{(κ−3)²/4}/(Q)_{κ−1} of Q·x·ω(x/Q)  (𝔳_±, α = 1).

So Q^{1/4}𝔲₊ + 𝔲₋ = Q^{1/4}Λ[ω(x/Q^{1/2})], Q𝔴₊ + Q^{1/4}𝔴₋ = QΛ[ω(x/Q)], Q^{1/4}𝔳₊ + 𝔳₋ = QΛ[x·ω(x/Q)]: the sums of F₃ are Λ of x times the kernel of α = 3. All six components are Rogers' series (values of the even and odd parts of ω at 1 and Q^{1/2}) times values of the one function y ↦ Λ[ω(xy)] and of its tilt, at y = Q^{−1/2} and Q⁻¹.

**Schur's identities (classical; as in v104 §3).** e_κ = Σ_n (−1)ⁿQ^{n(5n−3)/2}[κ−1; ⌊(κ−1−5n)/2⌋+1], D_κ = Σ_n (−1)ⁿQ^{n(5n+1)/2}[κ−1; ⌊(κ−1−5n)/2⌋], with a_κ = Q^κ e_κ, b_κ = Q^{κ−1}D_κ. They are proved in v107 (Lemma P88 there), so Lemma P84 and Theorem 115 are proved given Cauchy's summation only.

**Lemma P84 (proved, given Lemma P88 of v107 (Schur's identities)).** For i ≥ 0, sums over n ∈ ℤ:

- (E1′) e_{2i} = Σ_n (Q^{10n²−3n}[2i; i−5n] − Q^{10n²+7n+1}[2i; i−5n−1]),
- (E2′) D_{2i} = Σ_n (Q^{10n²+n}[2i; i−5n−1] − Q^{10n²+11n+3}[2i; i−5n−2]),
- (O1′) e_{2i+1} = Σ_n (Q^{10n²−3n}[2i+1; i−5n+2] − Q^{10n²+7n+1}[2i+1; i−5n−2]),
- (O2′) D_{2i+1} = Σ_n (Q^{10n²+n}[2i+1; i−5n+1] − Q^{10n²+11n+3}[2i+1; i−5n−3]).

*Proof.* Schur's sums, split by the parity of the summation index, are the same four expressions with the upper index lowered by 1 and the lower indices (i−5n, i−5n−2), (i−5n−1, i−5n−3), (i−5n+1, i−5n−2), (i−5n, i−5n−3). Use [L; m] = [L−1; m] + Q^{L−m}[L−1; m−1] or [L; m] = [L−1; m−1] + Q^m[L−1; m]. (E1′): the differences are Q^{i+5n}[2i−1; i−5n−1] and Q^{i−5n−1}[2i−1; i−5n−1], with the factors Q^{10n²−3n} and Q^{10n²+7n+1}: both Q^{10n²+2n+i}, and they cancel. (E2′): Q^{i+5n+1}[2i−1; i−5n−2] and Q^{i−5n−2}[2i−1; i−5n−2], both with total exponent 10n²+6n+1+i. (O1′): Q^{i−5n+2}[2i; i−5n+2] with total exponent 10n²−8n+2+i, and Q^{i+5n+3}[2i; i−5n−3] with 10n²+12n+4+i, equal after n ↦ n−1. (O2′): Q^{i−5n+1}[2i; i−5n+1] with 10n²−4n+1+i, and Q^{i+5n+4}[2i; i−5n−4] with 10n²+16n+7+i, equal after n ↦ n−1. ∎

**Theorem 115 (proved, given Lemma P88 of v107 (Schur's identities)).**

  Σ_i Q^{i²−2i}a_{2i}/(Q)_{2i} = N(1,2)/(Q)∞,  Σ_i Q^{i²−2i}b_{2i}/(Q)_{2i} = N(3,2)/(Q)∞,
  Σ_i Q^{i²−i}a_{2i+1}/(Q)_{2i+1} = Q³N(4,2)/(Q)∞,  Σ_i Q^{i²−i}b_{2i+1}/(Q)_{2i+1} = N(2,2)/(Q)∞.

*Proof.* As for Theorem 112 of v104: insert Lemma P84 and use Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞, Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞. For instance Σ_i Q^{i²}e_{2i}/(Q)_{2i} = (Q)∞⁻¹Σ_n (Q^{25n²+10n²−3n} − Q^{(5n+1)²+10n²+7n+1}) = N(1,2)/(Q)∞; the other three in the same way, the last two after writing the lower indices as i − ρ with ρ = 5n − 2, 5n + 2 and ρ = 5n − 1, 5n + 3 (by [L; m] = [L; L − m] where needed). ∎

So rule(A₃(2, ℓ)) = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* with (Q)∞𝒜\* = z₀₁N(1,2) − Q²z₀₀N(4,2), (Q)∞ℬ\* = z₀₁N(3,2) − Q⁻¹z₀₀N(2,2) for ℓ = 1, and −z₁₀N(1,2) + Q³z₁₁N(4,2), −z₁₀N(3,2) + z₁₁N(2,2) for ℓ = 2. These 𝒜\*, ℬ\* are single theta series over (Q)∞ (Theorem 117 of v106), as for F₁ and F₃ (Theorem 116 of v106, Observation M14 of v103).

**The pattern (proved, given Schur's identities; from Theorems 112 and 115).** N(r, s) = N(5 − r, 7 − s). For the component α of k = 2 put s = (7 − α)/2. The sums over even κ pair with a, b to the characters with r = 1, 3; the sums over odd κ to r = 4, 2; the second index is s throughout:

| α | sums | even κ: a, b | odd κ: a, b |
|---|---|---|---|
| 5 (F₁) | 𝔲_± | N(1,1), Q·N(3,1) | Q⁴N(4,1), N(2,1) |
| 3 | 𝔴_± | N(1,2), N(3,2) | Q³N(4,2), N(2,2) |
| 1 (F₃) | 𝔳_± | Q²N(1,3), Q·N(3,3) | Q³N(4,3), Q·N(2,3) |

The matrix W₂ of v99 acts on α through cos(παα′/14), and the S-matrix of M(5,7) acts on s through sin(5πss′/7) (the S-matrix of the minimal models from memory): the index s of the characters is the index α of the components.

---

## Part 6. k = 2: the coefficients are theta series of modulus 35 (Lemma P86, Theorems 116, 117)

Proved, given the theorem on theta series of lattice cosets, Serre's valence formula and the exact computation of [v106 §3]. Where the text uses Rogers' identities and the quintuple product identity to write (Q)∞z as T_a, Theorem 118 of Part 4 gives this directly.

*From `docs/addendum-v106.md`, notation; text unchanged.*

Notation of v103, v104: z₀₀, z₀₁, z₁₀, z₁₁ Rogers' series; N(r, s) = Σ_n (Q^{35n²+(7r−5s)n} − Q^{35n²+(7r+5s)n+rs}); f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}; 𝒜\*, ℬ\* the coefficients of u₀, u₋₁ in the split of the rule for k = 2 (v103 §1).

*From `docs/addendum-v106.md`, §1–§3; text unchanged.*

### [v106 §1] The unary theta series

**Rogers' series (classical; verified to Q³⁰⁰⁰).** For a = 2, 3, 1, 4 and z = z₀₀, z₀₁, z₁₀, z₁₁ respectively:

  (Q)∞·z = (Q^a, Q^{10−a}, Q^{10}; Q^{10})∞·(Q^{10−2a}, Q^{10+2a}; Q^{20})∞ = T_a := Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}).

The first equality is Rogers' identity (v104 §4), proved in v107 in this form, (Q)∞z = T_a directly (Theorem 118 there). The second is the quintuple product identity Σ_n q^{n(3n+1)/2}(z^{−3n} − z^{3n+1}) = (q, z, q/z; q)∞(qz², q/z²; q²)∞ at q ↦ Q^{10}, z = Q^a. (As a check of the form quoted: the terms of order q on both sides are z³ − z⁻².)

Completing squares:

  T_a = Q^{−(5−3a)²/60}·[Σ_{M≡5−3a (30)} − Σ_{M≡5+3a (30)}] Q^{M²/60},   N(r, s) = Q^{−(7r−5s)²/140}·[Σ_{S≡7r−5s (70)} − Σ_{S≡7r+5s (70)}] Q^{S²/140},

  (Q)∞ = Q^{−1/24}·[Σ_{M≡−1 (12)} − Σ_{M≡5 (12)}] Q^{M²/24},   f(a) = Q^{−a²/280}·[Σ_{M≡a (140)} − Σ_{M≡a+70 (140)}] Q^{M²/280}.

(The residue classes modulo 60 of the note are these classes modulo 30 together with their negatives; they are also in v105 §5.)

---

### [v106 §2] Theorem 116

By Corollary 8 of v104 and Rogers' identities, M14 is equivalent to the eight identities

| | identity |
|---|---|
| F₁, ℓ = 1, 𝒜\* | T₂N(1,1) − Q⁴T₃N(4,1) = (Q)∞·(f(1) + Q³f(29)) |
| F₁, ℓ = 1, ℬ\* | Q·T₂N(3,1) − T₃N(2,1) = −(Q)∞·f(15) |
| F₁, ℓ = 2, 𝒜\* | −Q·T₄N(1,1) + Q⁴T₁N(4,1) = −Q·(Q)∞·f(15) |
| F₁, ℓ = 2, ℬ\* | −Q²T₄N(3,1) + T₁N(2,1) = (Q)∞·(f(13) − Q²f(27)) |
| F₃, ℓ = 1, 𝒜\* | −T₂N(1,3) + Q·T₃N(1,4) = (Q)∞·(−f(11) + Q³f(31)) |
| F₃, ℓ = 1, ℬ\* | −T₂N(2,4) + T₃N(2,3) = Q²·(Q)∞·f(25) |
| F₃, ℓ = 2, 𝒜\* | Q·T₄N(1,3) − Q·T₁N(1,4) = Q²·(Q)∞·f(25) |
| F₃, ℓ = 2, ℬ\* | Q·T₄N(2,4) − T₁N(2,3) = (Q)∞·(−f(3) + Q·f(17)) |

(the table of v104 §4 with T_a for the products; the sixth and eighth multiplied by Q).

**Classical theorems used** (first quoted from memory; since 3 Dec 2026 each is taken from a source that was read: (S) from the restatement in arXiv:2512.15334, the quintuple product identity from Carlitz–Subbarao (no longer needed after v107), (V) through Lemma P86 from Serre; see the source checks below).

- (S) Schoeneberg: let L be a positive definite even lattice of even rank 2k, with quadratic form Q_L and dual L′, and let N be its level (the least N with N·Q_L(x) ∈ ℤ for all x ∈ L′). Then for every γ ∈ L′ the series θ_{L+γ}(τ) = Σ_{x∈L+γ} e^{2πiτQ_L(x)} is a holomorphic modular form of weight k on Γ(N), with trivial multiplier, holomorphic at all cusps. (Stated like this for instance in Ebeling's book on lattices and codes, as a step to the theorem on Γ₀(N); I have not looked it up now.)
  **Source check (3 Dec 2026, Claude Fable 5.2; literature, read in part).** The paper is B. Schoeneberg, *Das Verhalten von mehrfachen Thetareihen bei Modulsubstitutionen*, Math. Ann. 116 (1939), 511–523 (not read). A recent statement, read: arXiv:2512.15334, Theorem 7.2 with (1.6) and Remark 7.3 (which attributes it to Schoeneberg's equation (16)): for A = (a b; c d) ∈ SL₂(ℤ) with c > 0 and N | c the Weil representation of the lattice has the entries ρ(A)_{w,v} = δ_{aw,v}·μ(a, c)·e(abQ_L(w)), where for odd a and rank n: μ(a, c) = (−sgn(a)c/|a|)ⁿ·(D/a)·e(n·sgn(a)(1 − a)/8), D the determinant of the Gram matrix; the level is defined there as in (S). For A ∈ Γ(840) and our two lattices (n = 2, D = 2100 and 1680): a ≡ 1 (840) gives aw = w in L′/L, 840 | b gives e(abQ_L(w)) = 1, the first factor is 1 since n is even, e(2·sgn(a)(1 − a)/8) = 1 since 4 | 1 − a, and (D/a) = (21/|a|) resp. (105/|a|) = 1 by reciprocity since |a| ≡ ±1 modulo 840 (and (−1/21) = (−1/105) = 1). So ρ(A) fixes every coset, for c > 0; c < 0 follows by passing to A⁻¹, c = 0 is τ ↦ τ + 840b′. Holomorphy at the cusps: every SL₂(ℤ)-translate of a θ_{L+γ} is a combination of the θ_{L+γ′}. So (S) as used here is confirmed against this source. **Read in full** (6 Dec 2026, Claude Opus, PDF of v1 uploaded by Mario Klingemann): Theorem 7.2 is stated for N | c > 0 and a ≠ 0 with μ_G of (1.6) as transcribed above (for even a it is (a/D), not needed here); it is proved from Theorem 1.1 (2), which rests on Shintani's formula (Proposition 2.1, after Shintani 1975; proofs cited in Zhu 2023 and Cohen–Strömberg Theorem 14.3.7) and the lemmas of §3–§4. The link to theta series, (7.5), is quoted there from Ajouz's thesis (Theorem 2.3.4), not proved; for n = 2 the factor ε⁻ⁿ(cτ + d)^{−n/2} is (cτ + d)⁻¹ without a branch question. The specialisation above (D = 2100, 1680; levels 420, 840; the Kronecker symbols) was redone and is correct; Theorem 7.2 itself and the action of Γ(840) were checked for both lattices directly from Shintani's formula as exact Gauss sums (`psi_star/v106/check_zhu_weil.py`; the lattices are diagonal, so the sums factorise; a matrix of Γ(420) outside Γ(840) fixes the cosets of the first lattice and not those of the second). The paper is a preprint (arXiv v1, 17 Dec 2025). The quintuple product identity **(literature, read)**: L. Carlitz and M. V. Subbarao, *A simple proof of the quintuple product identity*, Proc. Amer. Math. Soc. 32 (1972), 42–44, formula (1.1): Π_{n≥1}(1 − sⁿ)(1 − sⁿt)(1 − s^{n−1}t⁻¹)(1 − s^{2n−1}t²)(1 − s^{2n−1}t⁻²) = Σ_n s^{(3n²+n)/2}(t^{3n} − t^{−3n−1}) for |s| < 1, t ≠ 0, proved there from Jacobi's triple product identity. With s = q, t = 1/z this is the form of §1; it is used at s = Q¹⁰, t = Q^{−a}. The valence formula: Lemma P86 below.
  **Numerical test of the two outside inputs (3 Dec 2026; verified, `modularity_test.py`, 40 digits).** (a) For 16 random matrices A of Γ(840) (general ones, with lower left entries up to 12 600, not only products of conjugates of τ ↦ τ + 840) and 6 random cosets of each of the two lattices: |θ_{L+γ}(Aτ) − (cτ + d)θ_{L+γ}(τ)| < 2·10⁻²⁹, where the values themselves are of size 0.06 to 50. (b) θ_{L+γ}(−1/τ) = (τ/i)·|L′/L|^{−1/2}·Σ_δ e^{−2πiB(γ,δ)}θ_{L+δ}(τ) (Poisson summation; classical) to 10⁻⁴⁰ for 36 cosets of each lattice; with θ_{L+γ}(τ + 1) = e^{2πiQ_L(γ)}θ_{L+γ}(τ) this is the hypothesis of Lemma P86 on the translates f|δ: each is a combination of series θ_{L+δ}, whose exponents are ≥ 0. (c) Control: matrices of Γ(420) outside Γ(840) leave the series of the first lattice invariant (2·10⁻³¹) and not those of the second (error 34); matrices of Γ(210) leave neither invariant (errors 14 and 33). So the levels 420 and 840 are the right ones.
- (V) The valence formula: a nonzero holomorphic modular form of weight k on a subgroup Γ of index μ in PSL₂(ℤ) has kμ/12 zeros on the compactified quotient, counted in local parameters. For Γ(N) the parameter at infinity is e^{2πiτ/N}.

**Lemma P86 (proved, given Serre's valence formula for the full modular group; added 3 Dec 2026).** (V) holds in the form used: let N ≥ 3, k ≥ 1, and let f ≠ 0 be holomorphic on the upper half plane with f|_kγ = f for γ ∈ Γ(N), such that for every δ ∈ SL₂(ℤ) the function f|_kδ is a series in non-negative powers of e^{2πiτ/N}. Then the least exponent of Q = e^{2πiτ} in f is at most kμ/(12N), μ = [PSL₂(ℤ) : Γ(N)].

*Proof.* **Serre's theorem (literature, read; J.-P. Serre, A Course in Arithmetic, chapter VII, §3.1, p. 85):** for a modular function F ≠ 0 of weight 2κ for SL₂(ℤ), v_∞(F) + ½v_i(F) + ⅓v_ρ(F) + Σ* v_p(F) = κ/6; so v_∞(F) ≤ κ/6 if F is holomorphic. Since −1 ∉ Γ(N), the index of Γ(N) in SL₂(ℤ) is m = 2μ. Put F = Π_δ f|_kδ over representatives δ of Γ(N)∖SL₂(ℤ). Each factor depends only on the coset, right multiplication by g ∈ SL₂(ℤ) permutes the cosets, and the slash operators are multiplicative, so F|_{km}g = F; F is holomorphic on the upper half plane, a series in non-negative powers of e^{2πiτ/N} that is invariant under τ ↦ τ + 1, hence a power series in Q, and F ≠ 0. Its weight km = 2kμ is even. So v_∞(F) ≤ kμ/6. The 2N cosets of ±Tʲ, 0 ≤ j < N, are distinct, and f|_k(±Tʲ)(τ) = (±1)^k f(τ + j) has the same least exponent e₀ as f; the other factors have least exponent ≥ 0. So 2N·e₀ ≤ v_∞(F) ≤ kμ/6. ∎

For N = 840, k = 1: e₀ ≤ 185 794 560/(12·840) = 18 432. The hypothesis on f|_kδ holds for the differences Θ of the proof below because every SL₂(ℤ)-translate of a theta series of a coset is a combination of such series (the source check above).

**Theorem 116 (proved, given Corollary 8 of v104, Theorem 118 of v107 for Rogers' identities, (S), (V), and the computation of §3).** The eight identities hold. Hence Observation M14 holds.

*Proof.* By §1 every term on a left side is ±Q^c times Σ_{(M,S)} ±Q^{M²/60+S²/140} over two or four classes of (M, S) modulo 30ℤ × 70ℤ. With M = 30(m + γ₁), S = 70(s + γ₂) this is a combination of the series θ_{L+γ} for L = ℤ², Q_L = 15m² + 35s², γ ∈ L′ = (1/30)ℤ × (1/70)ℤ. On L′ the form is a²/60 + b²/140, so the level is 420. Every term on a right side is ±Q^c times a combination of θ_{L+γ} for Q_L = 6m² + 70s² (from M²/24 with M modulo 12 and M²/280 with M modulo 140), of level 840. In each identity the exponent c is the same for all terms (§3, part 2; exact fractions). So the difference of the two sides is Q^c·Θ with Θ a holomorphic modular form of weight 1 on Γ(840) by (S). The index of Γ(840) in PSL₂(ℤ) is (840³/2)·Π_{p|840}(1 − p⁻²) = 185 794 560, so by (V) a nonzero Θ has order at most 15 482 880 in e^{2πiτ/840}, that is at most 18 432 in Q. The computation shows that the difference of the two sides, a power series in Q, has no term up to Q¹⁸⁵⁰⁰; since c ≤ 13/84, Θ has order above 18 432 and is zero. ∎

**Theorem 117 (proved, given Theorems 114, 115 of v105, Theorem 118 of v107 for Rogers' identities, (S), (V), and the computation of §3).** The table of §0 item 2 holds.

*Proof.* By Theorems 114 and 115 of v105, (Q)∞𝒜\* = z₀₁N(1,2) − Q²z₀₀N(4,2) and (Q)∞ℬ\* = z₀₁N(3,2) − Q⁻¹z₀₀N(2,2) for ℓ = 1, and −z₁₀N(1,2) + Q³z₁₁N(4,2), −z₁₀N(3,2) + z₁₁N(2,2) for ℓ = 2. Multiplied by (Q)∞ (the second also by Q) the claims are

  T₃N(1,2) − Q²T₂N(4,2) = (Q)∞·(f(9) + Q·f(19)),   Q·T₃N(3,2) − T₂N(2,2) = −(Q)∞·f(5),
  −T₁N(1,2) + Q³T₄N(4,2) = −(Q)∞·f(5),   −T₁N(3,2) + T₄N(2,2) = (Q)∞·(Q·f(23) + Q³f(33)).

They are of the same kind as the eight (the same two lattices), the exponents c agree in each (−139/420, −11/84, −11/84, −391/420), and the differences vanish up to Q¹⁸⁵⁰⁰. ∎

The right sides were found from the first coefficients of the left sides divided by (Q)∞.

*Remarks.*

1. **What made the cusps and the multiplier disappear.** The products (Q^b, Q^{20−b}; Q^{20})∞ are modular units, with zeros and poles at cusps; the note planned to compute their orders at all cusps of Γ(840). After the quintuple product identity no modular unit is left: all four kinds of factors are theta series of weight ½, and products of two of them are theta series of binary lattices, to which (S) applies term by term. No common multiplier has to be found either, because each term is by itself a form on Γ(840); only the powers of Q in front have to agree, which the note had checked and §3 checks again.
2. **The bound could be made much smaller** (the differences are forms on a group between Γ(840) and Γ₀(840) with a character), but there is no need.
3. **Credit.** The exact bound, the first check beyond it, the agreement of the exponents and the residue classes of Rogers' products are in the note of the other model. The proof of the theta representations, the reduction to (S) and the computation here are from this session.

---

### [v106 §3] The computation

`psi_star/v106/m14.py` (exact integers; part 1 uses python-flint).

| part | statement | result |
|---|---|---|
| 1 | T_a = the product = (Q)∞ times Rogers' series, a = 1, 2, 3, 4 | equal to Q³⁰⁰⁰ |
| 2 | the exponent c of every term, as a fraction | equal within each identity: −19/420, −71/84, 13/84, −271/420, −199/420, −23/84, −23/84, −31/420; for Theorem 117: −139/420, −11/84, −11/84, −391/420 |
| 3 | levels; index of Γ(840); bound | 420, 840; 185 794 560; Q¹⁸⁴³² |
| 4 | the eight identities of Theorem 116 and the four of Theorem 117, from the theta series only | all coefficients of the differences vanish up to Q¹⁸⁵⁰⁰ |

The committed script of v104 (products instead of theta series) gives the same to Q²⁰⁰⁰⁰ (`python3 theta_identities.py 20000`).

`psi_star/v106/modularity_test.py` (mpmath, 40 digits; added 3 Dec 2026): the invariance of the coset theta series under random matrices of Γ(840), their transformation under τ ↦ −1/τ, and a control with Γ(420) and Γ(210); results in §2. Log: `run_log_modularity.txt`.

---

## Part 7. k = 2: the transformation of the homogeneous part, the remaining relation (†), and what was tried (Theorems 119–124, Corollaries 10–14, Lemmas P85, P89–P103, Observations M16–M25)

Theorem 119 is proved by an exact computation. (†) is a derivation and is not proved. [v105 §4–§6] and [v109 §1–§3] record the attempts: one ternary space for the two cones (Lemma P85, proved), the list of what was tried for (★), a test that turned out to carry no information, and the kernel ω as a block of a state integral (Observation M17, verified; Lemma P89, proved). [v110 §1–§4] proves M17 (Lemma P90, Theorem 120) and computes the same integral with the off-lattice solutions of k = 1 inserted: the rule term plus a correction (Lemma P91, Theorem 121; Observation M18 verified); its §4 is the assessment of the route. [v111 §1–§4] finds the values of u at which this integral meets k = 2 (Lemma P92) and the series of the corrections there: tenth order mock theta functions and false theta functions in the dual nome (Lemma P93, Observation M19); and the averages of the regularised sums (Observation M20). The first version of v110 took these series for new; v111 §4 item 2 corrects that, and v110 is corrected in place. [v113 §1–§3] analyses the series in Q that v111 left open: products of modulus 14 times third order mock theta functions and false theta functions, plus remainders (Lemma P94, Observation M21). [v114 §1–§2] defines the second solution of the recurrence of v113 and rewrites those series as a modular part plus one double sum (Lemma P95). [v115 §1–§3] simplifies the double sum (Lemma P96), measures its growth at roots of unity (Observation M22, verified) and concludes that it is not a mock modular object (Corollary 11, a derivation from the measured law). [v116 §1–§4] finds where that growth comes from: the blocks are values of ω at imaginary argument, with a saddle point at a sixth root of unity (Lemma P97 proved; the asymptotic formulas with amplitudes are Observation M23, verified), and says what a proof still needs. [v117 §1–§3] is the two-variable function F(T, Y) of which G′(±1) are values, with its equations and poles (Lemma P98, proved; the statements are from notes by another model and were checked here). [v118 §1–§4] is the first step of a proof of that growth: the integral of Theorem 120 at the imaginary arguments by Laplace's method (Theorem 122), a Wronskian identity (Lemma P99), a proved lower bound for the growing blocks at the rate of the tetrahedron (Corollary 12), and a correction to Observation M23 (a). [v119 §1–§2] gives the series U, V of Lemma P98 explicitly (Lemma P100, after a note by another model) and finds that they grow with the tetrahedron themselves (Observation M24, verified). [v120 §1–§3] proves the asymptotics of the growing block (Theorem 123: a shift of the variable turns the integral with the other parity into that of Theorem 122 with a kernel, and Laplace's method applies at the second saddle point) and with it the asymptotics of both blocks on rays (Corollary 13); what remains for the growth law of the double sums is the passage from the single blocks to the infinite sums. [v121 §1–§6] makes that passage on one ray (Theorem 124, given two inequalities verified on grids), shows by a lemma of Phragmén–Lindelöf type that one ray and a bound on the radius are enough (Lemma P101), and concludes that S_± and G′(±1) are not modular, mock modular or false theta objects (Corollary 14); it also records where the bound by absolute values fails (Observation M25). [v122 §1] certifies the two inequalities with interval arithmetic (Lemma P103).

*From `docs/addendum-v108.md`, notation; text unchanged.*

Notation. z in the upper half plane, Q = e(z) = e^{2πiz}. Components a = (α, β); Q_k(a) = α²/(8p) − β²/(8p′) with p = 2k + 3, p′ = 2k + 1. N_a^−(Q) = Q^{−Q_k(a)}𝒩⁻_a(Q) the series of negative coefficients of v99 §3 (𝒩⁻ the negative cone sum with integer exponents, v105). N₁(z) = (N⁻_{(3,1)}, N⁻_{(1,1)}) for k = 1 and N₂(z) = (N⁻_a)_a for the six components of k = 2. W_k = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)) and D_k = diag(e(−Q_k(a))) (v99). f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}. u₀ = −𝒩⁻_{(3,1)}, u₋₁ = −Q·𝒩⁻_{(1,1)} (k = 1; Theorem 103 of v96).

*From `docs/addendum-v108.md`, §1–§2; text unchanged.*

### [v108 §1] Observation M16

**Observation M16 (proved, given Theorem 119 of this addendum; verified).** For z = (√(1 − y²)·σ + iy) with (y, σ) = (0.3, +), (0.4, −), (0.6, +): the largest entry of m(z)W₁ − W₂m(−1/z) is below 5·10⁻⁸¹, with entries of m of size up to 1.3 (`intertwine.py`, 80 digits). m(z + 1) = D₂m(z)D₁⁻¹ to 7·10⁻⁸¹ (this one is clear from the exponents).

The points lie on the unit circle, so that Im z = Im(−1/z) is small on both sides: |Q| = 0.15, 0.08, 0.02, and at 80 digits the terms up to Q⁹⁷, Q⁷³, Q⁴⁹ of the theta series are tested. (A first test with Im z about 1 was nearly blind to the theta characteristics: only the first terms matter there.) Controls: with the sign of the two rows α = 3 changed the difference is 2.2; with f(9) replaced by f(11) in one entry it is 7·10⁻¹¹, the size of the first term that changes.

**Theorem 119 (proved; computer-assisted: the exact computation of `exact.py`, with the two transformation formulas below).** m(z)·W₁ = W₂·m(−1/z) for all z in the upper half plane.

*Proof.* Let ϑ_a(z) = Σ_s (−1)ˢe(z(70s + a)²/280) for odd a, so that f(a) = Q^{−a²/280}ϑ_a and (Q)∞ = Q^{−1/24}η. Then ϑ_{−a} = ϑ_a, ϑ_{a+70} = −ϑ_a, hence ϑ_{70−a} = −ϑ_a and ϑ₃₅ = 0: the 17 series with a = 1, 3, …, 33 span all of them, and they are linearly independent, because the exponents M²/280 with M ≡ ±a modulo 70 are pairwise different for different a. In every term of m the powers of Q cancel (exact fractions, part 1 of the script), so m = C·ϑ/η with a 6 × 2 × 17 array C with entries 0, ±1 (18 nonzero).

**The two transformation formulas** (both checked numerically to 30 digits in part 3 of the script; first quoted here from memory, the proof and the references were added on 6 Dec 2026 by the second instance, Claude Opus, after a note by another model passed on by Mario Klingemann, and checked again to 40 digits in `psi_star/v108/check_classical.py`): η(−1/z) = √(z/i)·η(z), with √(z/i) = 1 at z = i; and for the series θ_c(z) = Σ_{M≡c (140)} e(zM²/280): θ_c(−1/z) = √(z/i)·140^{−1/2}·Σ_{k mod 140} e(−ck/140)θ_k(z). *Proof of the second.* Poisson summation for the Gaussian, Σ_n e^{πiτ(n+α)²} = (−iτ)^{−1/2}·Σ_m e^{−πim²/τ}e^{2πimα} (principal branch; Im τ > 0), with τ = −140/z and α = c/140, gives θ_c(−1/z) = Σ_n e^{πiτ(n+α)²} = √(z/(140i))·Σ_m e(zm²/280)e(cm/140); grouping m by its class k modulo 140 and using θ_{−k} = θ_k gives the formula. *The first* is Dedekind's transformation law; a one-page proof is C. L. Siegel, "A simple proof of η(−1/τ) = η(τ)√(τ/i)", Mathematika 1 (1954), 4 (also T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Ch. 3). It also follows from the same Poisson step: by Euler's pentagonal number theorem η(z) = ½·Σ_{n∈ℤ} χ₁₂(n)e(n²z/24), with χ₁₂(n) = 1 for n ≡ ±1, −1 for n ≡ ±5 mod 12 and 0 otherwise, and the Gauss sum Σ_{c mod 12} χ₁₂(c)e(−ck/12) = √12·χ₁₂(k) turns the formula for modulus 12 into η(−1/z) = √(z/i)·η(z). The linear independence of the 17 series ϑ_k used below is shown in the proof above (the classes ±a modulo 70 are disjoint for different odd a ≤ 33, and M² = M′² only for M′ = ±M). Since ϑ_a = θ_a − θ_{a+70}, only odd k contribute, the classes k and k + 70 combine to e(−ak/140)ϑ_k, and k and 70 − k combine to 2cos(πak/70)ϑ_k:

  ϑ_a(−1/z) = √(z/i)·Σ_{k odd, 1≤k≤33} S_{ak}ϑ_k(z),   S_{ak} = (2/√35)·cos(πak/70).

So m(−1/z) = C·S·ϑ(z)/η(z), and by the independence of the ϑ_k the claim is the identity of constant arrays

  Σ_{j′} C[a, j′, k]·W₁[j′, j] = Σ_{a′,b} W₂[a, a′]·C[a′, j, b]·S[b, k]   for the 6 rows a, 2 columns j and 17 values of k,

with W₁ = (2/√5)cos(παα′/10) (α, α′ ∈ {3, 1}; the factor cos(π/6) of β = β′ = 1 is included) and W₂ = (4/√35)cos(παα′/14)cos(πββ′/10). All entries lie in ℚ(ζ), ζ = e(1/140): the cosines are ½(ζⁿ + ζ⁻ⁿ), √5 = ζ²⁸ − ζ⁵⁶ − ζ⁸⁴ + ζ¹¹², and √35·√35 = 35. Both sides are computed in ℚ[x]/(x¹⁴⁰ − 1) with rational coefficients and the difference is reduced modulo the 140th cyclotomic polynomial: it is zero in all 204 cases. ∎

*Remarks.*

1. Control in the exact computation: with f(9) replaced by f(11) the identity fails.
2. **What it tests.** M16 involves all fifteen theta characteristics of Theorems 116, 117, the signs ε_a, and the matrices W₁, W₂ of v99, which come from Zwegers' formula and know nothing of the rule. So it is a test of the whole description of k = 2, independent of the power series comparisons.
3. **The positive side is different.** The corresponding coefficients above the axis (the same series of rational functions read at q) are not theta series over (q)∞: (q)∞ times the coefficient of g₀ in F₁(2, 1; q) is 1 + q² + q³ + … with slowly growing positive coefficients (scratch computation; not identified).

---

### [v108 §2] What remains

**(derivation.)** By v99 (Theorem 109 and its proof), F_k(x) = −N_k(−x) for Im x < 0 satisfies F_k(x) − x⁻¹W_kF_k(−1/x) = Ψ_k(x). With x = −z:

  N_k(z) + z⁻¹W_k·N_k(−1/z) = −Ψ_k(−z)   (Im z > 0, k = 1, 2).

Insert N₂ = mN₁ + ĉ and use M16:

  N₂(z) + z⁻¹W₂N₂(−1/z) = m(z)·[N₁(z) + z⁻¹W₁N₁(−1/z)] + ĉ(z) + z⁻¹W₂ĉ(−1/z) = −m(z)Ψ₁(−z) + ĉ(z) + z⁻¹W₂ĉ(−1/z).

So the relation for k = 2 holds if and only if (†) holds. Conversely, if (†) is proved for the remainders defined by the rule (ĉ from 𝒞\* = Σ_κ h_κc_κ, six explicit series in Q with polynomial c_κ), then the vector R̂ = mN₁ + ĉ built from the rule satisfies the same two relations (under z ↦ −1/z and z ↦ z + 1) as N₂, and the difference is a vector Δ with Δ(z) = −z⁻¹W₂Δ(−1/z), Δ(z + 1) = D₂Δ(z); the uniqueness argument used for k = 1 (Lemma P70 of v93, as in the proof of Theorem 103 of v96) would then give Δ = 0. Its hypotheses for k = 2 are checked in v112 (Corollary 10 there): the uniqueness step is two lines of algebra and needs only W₂² = 1, which is Theorem 108 (c) of v99.

*Remarks.*

1. (†) says that the six series ĉ are, in the language of mock modular forms, objects whose failure of modularity is the explicit function mΨ₁ − Ψ₂. The remainders are sums of polynomials: nothing divergent enters them (v104 §6 item 3).
2. Above the axis the analogous relation holds (it follows from Theorem 113 and the paper), for the same series of rational functions read at q. A proof of (†) would have to explain why the relation survives the passage from q to 1/q for these series. This is the same question as for k = 1, where it was answered by the state integrals; here the series are more explicit.
3. A numerical test of (†) would be a test of M15 in another form and adds nothing to the power series comparisons.

*Added with v112:* the last sentence of [v108 §2] before its remarks is superseded by Corollary 10, which follows here.

*From `docs/addendum-v112.md`, notation; text unchanged.*

Notation of v108: Im z > 0, Q = e(z); N_k(z) the vector of negative halves of k; W_k the matrix of Theorem 108 of v99; Ψ_k = F − x⁻¹W_k·F(−1/x) the period function of the vector of k, with F(x) = −N_k(−x) for Im x < 0 (v99 §3); m(z) and ĉ(z) the matrix of theta quotients and the vector of remainders of the rule for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) (v108 §0); R̂ = m·N₁ + ĉ, the vector of the six rules (by v103, v105 and Theorem 103 of v96, which gives u₀, u₋₁ as the negative halves of k = 1).

*From `docs/addendum-v112.md`, §1; text unchanged.*

### [v112 §1] The statement

**Corollary 10 (proved, given Theorem 119 of v108, Theorem 108 (c) of v99 and Theorem 103 of v96).** The relation

  (†)  ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)   for all z with Im z > 0

holds if and only if R̂ = N₂, that is, if and only if Observation M15 holds for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) (ℓ = 1, 2); this includes Observation M11 for k = 2. (R̂ = N₂ is Theorem 145 of v150, so (†) holds: Corollary 26 (d) there.)

*Proof.* For a vector g of six functions on the upper half plane put (Pg)(z) = g(z) + z⁻¹W₂·g(−1/z). By the definition of Ψ_k on the lower half plane, N_k(z) + z⁻¹W_k·N_k(−1/z) = −Ψ_k(−z) for k = 1, 2. By Theorem 119, W₂·m(−1/z) = m(z)·W₁, so

  (PR̂)(z) = m(z)·[N₁(z) + z⁻¹W₁N₁(−1/z)] + (Pĉ)(z) = −m(z)Ψ₁(−z) + (Pĉ)(z),   (PN₂)(z) = −Ψ₂(−z).

Hence (†) is the statement PR̂ = PN₂. P is injective: if PΔ = 0, then Δ(z) = −z⁻¹W₂·Δ(−1/z) for all z, and applying this at −1/z, Δ(−1/z) = z·W₂·Δ(z), so Δ(z) = −W₂²·Δ(z) = −Δ(z) by W₂² = 1 (Theorem 108 (c) of v99). So Δ = 0. ∎

*Remarks.*

1. **What the audit found.** The argument uses only that the upper half plane is mapped to itself by z ↦ −1/z and that W₂² = 1. No growth condition at the cusps, no expansion in Q, and not the behaviour under z ↦ z + 1. In v108 I had left this open out of caution; there was nothing behind it. W₂² = 1 with the factorisation into a 3 × 3 and a 2 × 2 cosine matrix is Theorem 108 (c) of v99, for all k; the audit rederived it.
2. **The general form.** With (Sg)(z) = z⁻¹N·g(−1/z) one has S² = −N². So g = Sg + ψ implies (1 + N²)g = ψ + Sψ; for N² = 1 this is Lemma P70 of v93. In the proof above N = −W₂.
3. **(†) is the conjecture.** Since P is invertible (its inverse is ½(1 − S′) with (S′g)(z) = z⁻¹W₂g(−1/z)), (†) carries exactly the information of R̂ = N₂. It is a restatement in which the unknown is the period function: ĉ = ½(1 − S′)[mΨ₁(−·) − Ψ₂(−·)]. A proof of (†) needs Ψ₂ on the lower half plane from another source than N₂, for instance its continuation from the upper half plane, where it is given by the positive halves, the q-hypergeometric series of Theorem 113.
4. **The other six series of k = 2.** Observation M15 has two series per component. The six not covered here (B₃(2, ℓ), B₁(2, ℓ), A₅(2, ℓ)) follow from the six above if the rule respects the linear relation A_α + B_α = Laurent polynomial, which is verified and not proved (`docs/blr-components-theorems-v1.md` §0.2 B (ii)).

*From `docs/addendum-v105.md`, §4–§6; text unchanged.*

### [v105 §4] What this gives for a proof of M11 at k = 2

The proof for k = 1 (v94 to v96) needs the whole vector on both sides: the period relation mixes the components. For k = 2 the vector below the axis is now explicit:

  (𝒩⁻_{(5,3)}, 𝒩⁻_{(5,1)}, 𝒩⁻_{(3,3)}, 𝒩⁻_{(3,1)}, 𝒩⁻_{(1,3)}, 𝒩⁻_{(1,1)}) = (fixed matrix of Rogers' series)·(𝔲₊, 𝔲₋, 𝔴₊, 𝔴₋, 𝔳₊, 𝔳₋)   (given M15),

and (𝔲₊, …, 𝔳₋) = (matrix of characters of M(5,7))·(u₀, u₋₁) + 𝔠, with 𝔠 the six sums with c_κ in place of u_{−κ}. The transformation under τ ↦ −1/τ of Rogers' series, of the characters and of (u₀, u₋₁) (Theorem 102 of v96) is known. So the statement to be proved is the transformation of the six functions 𝔠 below the axis; above the axis the same six series of rational functions (terms at q and at 1/Q correspond) have the transformation that Theorem 113 and the paper give them. This is the missing step; I have no proof of it. A necessary condition that can be checked without it: W₂·(Z·Ch)(−1/τ) = (Z·Ch)(τ)·N for the 6 × 2 matrix Z·Ch of modular functions. Done in `addendum-v108.md` (Observation M16: it holds to 80 digits; the remaining statement is (†) there).

---

### [v105 §5] One ternary space

(★)×(Q)∞, with Theorem 112 of v104 and u₀ = −P₁, u₋₁ = −QP₃, reads

  P(1,8)·T_{2,1} + P(3,4)·T_{2,2} + N(1,1)·P₁ + Q²·N(3,1)·P₃ = (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i}.

Rogers' products are theta series **(verified to Q³⁰⁰ in `ternary.py`; classical)**: P(1,8) = Σ_{M≡2 (30)} Q^{(M²−4)/60} − Σ_{M≡22 (30)} Q^{(M²−4)/60}, P(3,4) = Σ_{M≡4 (30)} Q^{(M²−16)/60} − Σ_{M≡16 (30)} Q^{(M²−16)/60}; N(r, s) = Σ_{S≡7r−5s (70)} Q^{(S²−(7r−5s)²)/140} − Σ_{S≡7r+5s (70)} (the same). So the four products are, up to sign, Q^{13/84} times sums over points (M; Y, X), resp. (S; Y′, X′), with exponents

  M²/60 + Y²/40 − X²/56  (Y = 10ν + 3 or 1, X = 14n + 5, |X| ≤ |Y|),   S²/140 + Y′²/24 − X′²/40  (Y′ = 6ν + 1, X′ = 10n + 3 or 1, |X′| ≤ |Y′|).

**Lemma P85 (proved; a computation).** With Y′ = M − 3(X − Y)/2, X′ = 5(X − Y)/2 − M, S = (7Y − 5X)/2 (inverse: M = (5Y′ + 3X′)/2, Y = S + 5(Y′ + X′)/2, X = S + 7(Y′ + X′)/2; determinant ±1):

  14M² + 21Y² − 15X² = 6S² + 35Y′² − 21X′²,   Y − X = −(Y′ + X′).

So the two ternary forms (840 times the exponents) are equivalent over ℚ; the axis of the second cone, (M, Y, X) = (0, 1, 1), lies on the wall Y = X of the first, and that wall is the wall Y′ = −X′ of the second. *Proof:* expand. ∎

**Verified (a box of 121³ points, `ternary.py`).** Symmetrise each of the two lattice measures (signs (−1)^{n+ν} times the signs of the theta series) over the sign changes of its three coordinates, which do not change the four functions. The two supports have the same density (32 classes modulo a lattice of covolume 30·10·14 = 70·6·10 = 4200 on either side, and the map has determinant ±1). Under the map of Lemma P85, half of the support of the first measure lies in the support of the second, and there the two measures have the same sign at every point. The other halves are disjoint. (A search over isometries with entries of denominator at most 2 and numerators up to 12 found only this one, up to the sign changes; scratch computation, not in the scripts.)

*Remarks.*

1. In the picture of the hyperbolic plane (vectors of negative norm are points, vectors of positive norm are geodesics): the two cone sums count, with signs, the lattice geodesics that cross a segment [p₁, p₂] of the closed geodesic of ℚ(√35), resp. a segment [p₁, p₃] of that of ℚ(√15), and the two segments start at the same point p₁. On the common half of the lattice the difference of the two indicator functions is ±1 on the geodesics that cross the third side [p₂, p₃] of the triangle and 0 elsewhere. The right side of (★)×(Q)∞ would have to account for this and for the two disjoint halves; I could not carry this through.

   *Coordinates adapted to the shared wall (a note by another model, ChatGPT, passed on by Mario Klingemann, 6 Dec 2026; the algebra checked here by Claude Opus with sympy, the rest by hand).* Put a = (Y − X)/2, b = (Y + X)/2, c = M + 2(Y − X); a, b are integers since X, Y are odd. Then M = c − 4a, Y = a + b, X = b − a, S = 6a + b, Y′ = c − a, X′ = −c − a, and both sides of Lemma P85 are F(a, b, c) = 14c² − 112ac + 230a² + 72ab + 6b² (the exponent is F/840 up to the common constant). Y² − X² = 4ab and Y′² − X′² = −4ac, so the cones are ab ≥ 0 and ac ≤ 0, with the common wall a = 0 (the point p₁). Off the planes a, b, c = 0 the difference of the indicators is 1_{ab>0} − 1_{ac<0} = sgn(ab)·1_{bc>0}: the third side is the region bc > 0. With the half weights on the walls the difference is 0 on a = 0, ½sgn(ac) on b = 0 (a, c ≠ 0), ½sgn(ab) on c = 0 (a, b ≠ 0). In these coordinates the supports are M ≡ 2, 22 (P(1,8)) or 4, 16 (P(3,4)) mod 30, Y ≡ 3, 1 mod 10, X ≡ 5 mod 14 on the first side and S ≡ 2, 12 (N(1,1)) or 16, 26 (N(3,1)) mod 70, Y′ ≡ 1 mod 6, X′ ≡ 3, 1 mod 10 on the second. This restates the remark, it does not go beyond it: the open step is still to identify the three pieces (the third side on the common half, the two disjoint halves) with the right side (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i}, which is not a lattice sum. A low-order split by the same model (not checked piece by piece here; the totals agree with the right side to Q¹⁵, recomputed): at Q¹ the third side gives 3/2, the first half alone −½, the second half alone −1, total 0; at Q² −3, 1, 1, total −1; so all three pieces are needed from the first term on, and none of them alone resembles the right side.
2. The ternary form is anisotropic exactly at 2 and 3 (**classical computation**, by hand: both forms are isotropic at 5 and 7 and anisotropic at 3): it is the norm form on the trace-zero part of the quaternion algebra of discriminant 6, up to scaling. With (Q)∞ in place of Rogers' products the discriminants do not match (v103 §2); Rogers' series are what puts the two sides into one space.

---

### [v105 §6] What was tried for (★), and what is missing

1. **A Bailey pair for the remainder.** The sequence dual to Q^{−i}c_{2i}/(Q)_{2i} relative to a = 1 was computed for ρ ≤ 9: polynomials with coefficients of absolute value at most 5, not sparse (for a and b they are monomials). So (Q)∞Σ_i Q^{i²−i}c_{2i}/(Q)_{2i} = Σ_ρ Q^{ρ²}γ_ρ with γ_ρ in no closed form. They are not without structure (looked at again on 6 Dec 2026, ρ ≤ 18, `psi_star/v105/dual_remainder.py`): the power series γ_ρ/(Q^{ρ−1}(Q)_{2ρ}) begins 2 − 2Q − 2Q^{2ρ−6} + 2Q^{2ρ−3} − 2Q^{2ρ+1} + 2Q^{4ρ−17} − 2Q^{4ρ−12} + … (exact below Q^{4ρ−6} for 14 ≤ ρ ≤ 18, and below Q^{4ρ−17} for 9 ≤ ρ ≤ 18). It is sparse there, with exponents linear in ρ in families of slope 0, 2, 4, and the leading exponents of the families are 2jρ − (5j² + 7j)/2. Together with the factor Q^{ρ²} this is the quadratic form (ρ + j)² − 7j²/2, an indefinite form with the 7 and the 5 of the cone sums of k = 2. The pattern is worked out in v147 (Observation M32): γ_ρ is 2Q^{ρ−1}(Q)∞·Σ_j (−1)ʲQ^{2jρ−(5j²+7j)/2}(1 − Q^{2j+1}) up to the place where the exponents turn back (j about 2ρ/5), a cut-off piece of an indefinite theta series, and the dual sequence of the lattice values themselves has the same form as a series. (Found again on 6 Dec 2026 by another model, ChatGPT, with the same result: γ₀ = 0, γ₁ = −Q, γ₂ = Q(1 − Q)², γ₃ = Q²(Q + 2)(2Q² − 2Q + 1), γ₄ = −Q³(Q⁸ + 2Q⁶ − 2Q⁵ − 2Q³ + 4Q − 2), checked by Claude Opus.) Relative to a = Q^s instead of 1 (same β, β_n = Σ_r α_r/((Q)_{n−r}(aQ)_{n+r}); proposed by the same model, computed by Claude Opus, `psi_star/v105/tried_bailey_a.py`) it gets worse, not better: for n ≤ 8 the largest coefficients are 4 (s = 0), 8 (s = 1, also with the factor (1 − Q^{2n+1})/(1 − Q) divided out), 59 (s = 2), and 149 at n = 6 for s = 3. Note also that at a ≠ 1 the limiting Bailey lemma evaluates Σ aⁿQ^{n²}β_n, not the target; going back to a = 1 would need a Bailey lattice, which was not set up. An idea of Claude Opus (6 Dec 2026), not tried: a variation of Lovejoy's recipe for the pairs of §1 (unit pair, change of base alternating with chain steps, dual pair, lattice step to a = q, chain steps) as the source of a pair whose β is the remainder; v147 gives the α to compare with, and a second route through a generating function in a second variable (Observation M33) (Agarwal–Andrews–Bressoud, *The Bailey lattice* (1987), Lemma 1.2, verified numerically in `psi_star/v105/check_bailey_lattice.py`; also quoted, with a misprint, in Ding–Sun, arXiv:2403.11608; see `library.md`).
2. **Residues.** In the contour integral of v102 the residues inside the contour are the terms of the divergent series; those outside, at t = Q^{−j}, grow like Q^{−j(j−1)/2}, since Φ₀(Q^{−j}s) = (−1)^j Q^{−j(j−1)/2} s^j Φ₀(s)/(Q/s)_j **(derivation)**. Neither sum converges.
3. **Appell–Lerch sums.** The cone sums here have the weight ½(1 + sgn·sgn) of Zwegers' Maass case, not the difference of signs of the mock case, so the formulas that express Hecke-type double sums by Appell–Lerch sums do not apply.
4. **The ternary lattice** (§5): half of the picture.
5. **The period route** (§4): needs the transformation of the six remainders.

So (★) and M11 for k = 2 were open after this session (they are proved in v150, and M11 for every k in v151). What the session adds for a proof: the vector is complete (§3, §4), and M15 is a much stronger test of the rule than M11 was (76 identities, with two independent series for each component).

*From `docs/addendum-v109.md`, notation; text unchanged.*

Notation. ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q)_s (v104 §2), E and O its even and odd parts in Y; r = q^{1/2}. For Im x > 0: b² = x, q = e(x), q̃ = e(−1/x), c_b = i(b + 1/b)/2, and Faddeev's quantum dilogarithm Φ_b(y) = (−q^{1/2}e^{2πby}; q)∞/(−q̃^{1/2}e^{2πy/b}; q̃)∞.

*From `docs/addendum-v109.md`, §1–§3; text unchanged.*

### [v109 §1] Why the proposed test is empty

By v93 §2 the law of k = 1 holds at every lattice point: u_{−κ}(Q) = ψ^{raw}_κ + A_κũ₀ + B_κũ₋₁ with coefficients given by state integrals at the argument κx. But u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ with polynomials in Q (v103), and ũ₀, ũ₋₁ are independent of them, so A_κ = a_κA₀ + b_κA₁, B_κ = a_κB₀ + b_κB₁ and ψ^{raw}_κ = a_κψ^{raw}₀ + b_κψ^{raw}₁ + c_κ. Hence Σ_κ h_κψ^{raw}_κ = 𝒜\*ψ^{raw}₀ + ℬ\*ψ^{raw}₁ + 𝒞\* identically. The sum over κ can be carried under the integral sign and gives an integral with the kernel K_ℓ in the integrand; its value is known in advance. What (†) needs is the passage from the nome Q to Q̃ for the sum Σ_κ h_κ(Q)c_κ(Q), and the law of k = 1 does not see c_κ. I proposed this test in the previous reply and withdraw it.

---

### [v109 §2] Observation M17 and Lemma P89

**Observation M17.** The statement of §0 item 2; C runs from ∞·e^{i(π−φ)} through 0 to ∞·e^{iφ} (0 < φ < π/2 − arg b; for Re x < 0 the cone of the poles is wider than π/2), below the poles of Φ_b. (Range corrected 3 Dec 2026, after v110; the three test points below satisfy it.)

*Derivation.* Φ_b has simple poles at y = c_b + i(mb + n/b), m, n ≥ 0, with residue −(b/2π)·((q)∞/(q̃)∞)·(−1)ⁿq̃^{n(n+1)/2}/((q)_m(q̃)_n). At such a point e^{−πiy²/2} = e^{−πic_b²/2}·q^{m²/4+m/4}·q̃^{−n²/4−n/4}·i^{m+n}·(−1)^{mn}, and e^{2πiuy} = e^{2πiuc_b}·e^{−2πubm}·e^{−2πun/b}. The sum of the residues is the product of the two series up to the sign (−1)^{mn}, which is −1 exactly for m and n both odd. That the integral equals 2πi times the sum of the residues (the contour can be moved to infinity in the upper sector) is not proved here; it is what the numerical comparison tests. It is proved in v110 (Theorem 120 there), with the estimate that closes the contour.

**Verified** (`double.py`, 30 digits): for (x, u) = (0.9 + 0.5i, 0.2 + 0.1i), (1.3 + 0.8i, −0.15 + 0.25i), (0.6 + 0.4i, 0): the integral, the sum of residues and the closed form agree to 3·10⁻³⁰.

**Lemma P89 (proved).** The two identities of §0 item 3.

*Proof.* H_n(2, ℓ; 0; q) = Σ_{m≥0} q^{m²+m}[n+m+χ; 2m+χ], χ = ℓ − 1 (the terms with m > n vanish). With c = 2m + χ: [n+m+χ; c] = (q^{n−m+1})_c/(q)_c = Σ_{j+s=c} (−1)^j q^{j(j−1)/2+(n−m+1)j}/((q)_j(q)_s). The exponent m² + m + j(j−1)/2 + (1−m)j with m = (s + j − χ)/2 is (s + 1 − χ)²/4 + (j² + 4j − 1)/4. So H_n = q^{−1/4}·Σ_{j,s≥0, j+s≡χ (2)} [q^{(s+1−χ)²/4}/(q)_s]·[q^{j²/4}(−q^{n+1})^j/(q)_j], an absolutely convergent double series. For χ = 1 the first factor is the term of ω(1), for χ = 0 it is q^{1/4} times the term of ω(r). ∎

*Remarks.*

1. With b² = −x for x in the lower half plane the two nomes of M17 are Q and Q̃ of (†). The even and odd parts of ω at special arguments are Rogers' series (v104: z₀₀ = E(1), z₁₀ = E(r), and z₀₁, z₁₁ from O), and the matrix ((1, 1), (1, −1)) is the shape in which their transformation under z ↦ −1/z has to appear. This is consistent with Theorems 116 to 119 and is not a new proof of them.
2. Integrals ∫Φ_b(y)^B e^{−πiAy²}dy are the state integrals attached to Nahm sums; A = ½, B = 1 is the modular Nahm sum Σ q^{n²/4}/(q)ₙ. So the appearance of a factorisation is expected; the point here is the variable u, which carries the argument of the kernel.

---

### [v109 §3] Where this leaves (†)

What a proof along this route would need, in order:

1. **The kernel through the double.** Write K_ℓ(·; Q), a bilinear expression in ω at one nome (Lemma P89 and Theorem 111), through the integral of M17 with the dual argument at special values. This needs the transformation of Rogers' series, which is known.
2. **The family of k = 1 off the lattice.** Then R_{2,ℓ} becomes an integral over y of Φ_b(y)e^{−πiy²/2} times the function of k = 1 at the point −Q^{s(y)} with a complex s(y): the family of v86 off the lattice. Above the axis this is the series 𝒢(z; q), with its law for all z (Theorem 100 of v96). Below the axis three solutions exist off the lattice (v86), and which one enters is open. They are built from the kernel function of k = 2: ω is the function H of Theorem 32 of v42, and Hi of v85, v86 is ω(−ζQ^{1/2}; Q) (noted in v110). Tried in v110 with the three solutions of v86: the integral then equals the rule term plus a correction, a sum over the poles of the solution (Theorem 121 of v110), and the correction does not vanish for any of the three.
3. **The double integral.** Insert the law of the family; the result is a two-dimensional state integral, and (†) would be the statement that it can be evaluated in two ways.

None of the three is done here (step 2 was tried in v110, see above). Step 2 below the axis is the unsettled question of v86 §0 item 8 again. My estimate: this is of the size of v85 to v96, not of a session.

*From `docs/addendum-v110.md`, notation; text unchanged.*

Notation. Im x > 0, b = √x with β = arg b ∈ (0, π/2), Q = e(x) = e^{2πib²}, Q̃ = e(−1/x), c_b = i(b + 1/b)/2. Λ = i(bℤ + b⁻¹ℤ), a lattice in ℂ since b² ∉ ℝ; Λ₊ = i(bℤ_{≥0} + b⁻¹ℤ_{≥0}); for y ∈ ℂ the real coordinates μ(y), ν(y) are defined by y − c_b = i(μb + ν/b). N(y) = (−Q^{1/2}e^{2πby}; Q)∞, D(y) = (−Q̃^{1/2}e^{2πy/b}; Q̃)∞, Φ_b = N/D (Faddeev's quantum dilogarithm, as in v109), with simple poles on P = c_b + Λ₊. F(y) = Φ_b(y)·e^{−πiy²/2+2πiuy}, u ∈ ℂ. ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q)_s with even and odd parts E, O (v104, v109). Contours: C(y₀; θ₁, θ₂) comes in along the ray y₀ + e^{iθ₁}ℝ₊ and leaves along y₀ + e^{iθ₂}ℝ₊; Γ(δ₁, δ₂) = C(y₀; π/2 + β, π/2 − β) with y₀ = c_b − i(δ₁b + δ₂/b), the boundary of the cone y₀ + i(bℝ₊ + b⁻¹ℝ₊). From v86: the three solutions Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} of u(z) = 1 + (z/Q)u(z/Q) − (z/Q²)u(z/Q²), built from Hi and the Appell–Lerch sums Θ_d. u_j = Ĝ(−Qʲ) the lattice values of k = 1 (v101), Λ[x^κ] = u_{−κ} the functional of v105 (not the lattice Λ; it occurs only in the form Λ[·]).

*From `docs/addendum-v110.md`, §1–§4; text unchanged.*

### [v110 §1] The estimate and Theorem 120

**The inversion relation (classical, from memory; verified to 10⁻³⁰ at four points).** Φ_b(y)·Φ_b(−y) = Φ_b(0)²·e^{πiy²}.

**Lemma P90 (proved; its second part given the inversion relation of Φ_b).**

- (i) Let 0 < |q| < 1, v ∈ ℂ and δ = min(1, inf_{n≥0} |1 − vqⁿ|). Then |(v; q)∞| ≥ δ²·|q|^{1/2}·(|q|; |q|)∞²·exp((log⁺|v|)²/(2·log(1/|q|))).
- (ii) Let 0 < ψ < π/2. There are constants C, c₂ depending on x, u, ψ such that for all y with ψ ≤ arg y ≤ π − ψ and ρ = min(1, dist(y, P)) > 0: |F(y)| ≤ C·ρ⁻²·exp(−c₁|y|² + c₂|y|), c₁ = (π/2)·min(sin 2ψ, sin 2β, tan β).

*Proof.* (i) If |v| < 1: |(v; q)∞| ≥ |1 − v|·Π_{n≥1}(1 − |q|ⁿ) ≥ δ·(|q|; |q|)∞, and log⁺|v| = 0. If |v| ≥ 1 write |v| = |q|^{−ν−t} with an integer ν ≥ 0 and 0 ≤ t < 1. For n ≤ ν − 1: |1 − vqⁿ| = |vqⁿ|·|1 − (vqⁿ)⁻¹| with |(vqⁿ)⁻¹| ≤ |q|^{ν−n}, so the product of these factors is at least |v|^ν|q|^{ν(ν−1)/2}·(|q|; |q|)∞ = |q|^{−ν²/2−νt−ν/2}·(|q|; |q|)∞ ≥ |q|^{1/2}·|q|^{−(ν+t)²/2}·(|q|; |q|)∞ (the exponents satisfy −ν²/2 − νt − ν/2 ≤ ½ − (ν + t)²/2, because −ν/2 ≤ ½ − t²/2). The factors n = ν and n = ν + 1 are at least δ each. For n ≥ ν + 2: |vqⁿ| ≤ |q|^{n−ν−1}, and the product is at least (|q|; |q|)∞. Finally |q|^{−(ν+t)²/2} = exp((log|v|)²/(2 log(1/|q|))).

(ii) Write θ = arg y. |e^{2πiuy}| ≤ e^{2π|u||y|} and |e^{−πiy²/2}| = exp((π/2)|y|² sin 2θ). Re(by) = |b||y|cos(θ + β), Re(y/b) = |y|cos(θ − β)/|b|. Three regions.

(a) ψ ≤ θ ≤ π/2 − β. Then Re(by) ≥ 0 and Re(y/b) ≥ 0. By the inversion relation Φ_b(y) = Φ_b(0)²e^{πiy²}·D(−y)/N(−y), with |D(−y)| ≤ (−|Q̃|^{1/2}; |Q̃|)∞ and |N(−y)| ≥ (|Q|^{1/2}; |Q|)∞. So |F(y)| ≤ C·exp(−(π/2)|y|² sin 2θ + 2π|u||y|), and sin 2θ ≥ min(sin 2ψ, sin 2β).

(c) π/2 + β ≤ θ ≤ π − ψ. Then Re(by) ≤ 0 and Re(y/b) ≤ 0, so |N(y)| ≤ (−|Q|^{1/2}; |Q|)∞ and |D(y)| ≥ (|Q̃|^{1/2}; |Q̃|)∞, and |F(y)| ≤ C·exp((π/2)|y|² sin 2θ + 2π|u||y|) with sin 2θ ≤ −min(sin 2ψ, sin 2β).

(b) π/2 − β ≤ θ ≤ π/2 + β, the closed cone i(bℝ₊ + b⁻¹ℝ₊). Then Re(by) ≤ 0, so |N(y)| ≤ (−|Q|^{1/2}; |Q|)∞, and Re(y/b) ≥ 0. Apply (i) to D(y) = (w̃; Q̃)∞, w̃ = −Q̃^{1/2}e^{2πy/b}. With log(1/|Q̃|) = 2π sin 2β/|b|² and log|w̃| = 2π|y|cos(θ − β)/|b| − π sin 2β/|b|²: (log⁺|w̃|)² ≥ (2π|y|cos(θ − β)/|b|)² − 4π²|y| sin 2β/|b|³ (if log|w̃| ≥ 0 expand the square and drop the last term; otherwise the right side is negative). So

  1/|D(y)| ≤ δ⁻²·C·exp(−π|y|² cos²(θ − β)/sin 2β + π|y|/|b|).

With θ = π/2 + t, |t| ≤ β: cos²(θ − β)/sin 2β − ½ sin 2θ = sin²(β − t)/sin 2β + ½ sin 2t = (1 − cos 2β·cos 2t)/(2 sin 2β) ≥ ½·min(tan β, sin 2β): for β ≤ π/4, cos 2β ≥ 0 and cos 2t ≤ 1 give at least (1 − cos 2β)/(2 sin 2β) = ½ tan β; for β ≥ π/4, cos 2β ≤ 0 and cos 2t ≥ cos 2β (because |2t| ≤ 2β < π) give at least (1 − cos² 2β)/(2 sin 2β) = ½ sin 2β. So |F(y)| ≤ C·δ⁻²·exp(−(π/2)·min(tan β, sin 2β)·|y|² + (π/|b| + 2π|u|)|y|). It remains to bound δ = min(1, inf_n |1 − w̃Q̃ⁿ|) below by a multiple of ρ. The n-th factor is 1 − e^ξ with ξ = (2π/b)(y − y\*) for any of its zeros y\* ∈ c_b + i·n/b + ibℤ, so dist(ξ, 2πiℤ) = (2π/|b|)·dist(y, c_b + i·n/b + ibℤ). The zeros with m ≥ 0 lie in P. Those with m ≤ −1 have Re(b·y\*) = −(m + ½)·Im(b²) ≥ ½ Im(b²), while Re(by) ≤ 0; so they are at distance at least ρ₀ = Im(b²)/(2|b|) from y. And |e^ξ − 1| ≥ c₀·min(1, dist(ξ, 2πiℤ)) for an absolute constant c₀ > 0 (for |Re ξ| ≥ 1 it is at least 1 − e⁻¹; otherwise reduce Im ξ to [−π, π] and use that (e^ξ − 1)/ξ has no zero on that compact rectangle). Hence δ ≥ c·ρ. ∎

**Theorem 120 (proved, given the inversion relation of Φ_b).** The statement of §0 item 2.

*Proof.* *The residues.* D vanishes where −Q̃^{n+1/2}e^{2πy/b} = 1 for some n ≥ 0; since e^{2πc_b/b} = −Q̃^{−1/2}, these are the points c_b + i(mb + n/b), m ∈ ℤ. There N(y) = (Q^{m+1}; Q)∞, which is 0 for m ≤ −1 and (Q)∞/(Q)_m for m ≥ 0. The derivative of the vanishing factor is −2π/b, and the other factors of D give Π_{j≠n}(1 − Q̃^{j−n}) = (−1)ⁿQ̃^{−n(n+1)/2}(Q̃)_n(Q̃)∞. So the poles of Φ_b are simple, on P, with

  Res_{y=c_b+i(mb+n/b)} Φ_b = −(b/2π)·((Q)∞/(Q̃)∞)·(−1)ⁿQ̃^{n(n+1)/2}/((Q)_m(Q̃)_n).

At such a point e^{−πiy²/2} = e^{−πic_b²/2}·Q^{m²/4+m/4}·Q̃^{−n²/4−n/4}·i^{m+n}·(−1)^{mn} and e^{2πiuy} = e^{2πiuc_b}·e^{−2πubm}·e^{−2πun/b}. The terms are bounded by C·|Q|^{m²/4}|Q̃|^{n²/4}·R₁^m R₂ⁿ, so the double sum of residues converges absolutely, and it is the product of the series of ω(Y; Q) and ω(Ỹ; Q̃) with the sign (−1)^{mn}, which is the bracket of the statement (v109 §2).

*The contour Γ(δ₁, δ₂), 0 < δ₁, δ₂ ≤ ½.* Then y₀ lies in the closed cone i(bℝ₊ + b⁻¹ℝ₊), so the cone K = y₀ + i(bℝ₊ + b⁻¹ℝ₊) lies in region (b) of the lemma, it contains P in its interior, and its boundary has a positive distance from P. By (ii) the integral over Γ converges absolutely. The lattice Λ has covolume sin 2β, so for R ≥ 1 at most c₃R points p ∈ P have R − 1 ≤ |p − y₀| ≤ R + 2. The radii r ∈ [R, R + 1] with ||p − y₀| − r| < 1/(4c₃R) for some p form a set of measure at most ½; so there is r = r(R) ∈ [R, R + 1] such that the arc A_R = K ∩ {|y − y₀| = r} has distance at least 1/(4c₃R) from P. By (ii), |F| ≤ C·R²·e^{−c₁(R−|y₀|)²+c₂(R+1+|y₀|)} on A_R, and the integral over A_R tends to 0. The residue theorem on K ∩ {|y − y₀| < r(R)} (Γ has K on its left) and R → ∞ give ∫_Γ F = 2πi·Σ_P Res.

*The contours C(y₀; θ₁, θ₂).* Choose δ₁ = δ₂ = δ so small that the apex of Γ(δ, δ) lies in the open sector above C (possible, since c_b ∈ P does). Between C and Γ there is no pole; on the arcs |y| = R between them (ii) applies with ψ = min(θ₂, π − θ₁) and ρ bounded below, since these arcs stay outside K. So the two integrals are equal. ∎

*Remarks.*

1. The cone contour Γ is the natural one for what follows: its two rays run along the two directions of the lattice, between the rows of poles.
2. The decay in the cone comes only from 1/D, whose size away from its zeros is that of a theta function; the constant ½ tan β is what is left after the factor e^{−πiy²/2}, and it tends to 0 as x approaches the positive real axis.

---

### [v110 §2] The solutions of k = 1 in the plane of y; Theorem 121

Let z(y) = −e^{−2πb(y − c_b)}, so that z(c_b + i(μb + ν/b)) = −Q^{−μ}e^{−2πiν}, and G_k(y) = Ĝ^{(k)}(z(y)).

**Lemma P91 (proved, given Theorem 87 of v86).** For k = 1, 2, 3:

- (i) G_k is meromorphic, G_k(y + i/b) = G_k(y), and G_k(y) = 1 + (z(y)/Q)·G_k(y + ib) − (z(y)/Q²)·G_k(y + 2ib).
- (ii) Its poles are at most simple and lie in P_k = c_b + ω_k + Λ, ω₁ = i(b + 1/b)/2, ω₂ = ib/2, ω₃ = i/(2b).
- (iii) G_k(c_b + i(mb + n/b)) = u_{−m} for all m, n ∈ ℤ.
- (iv) |G_k(y)| ≤ C·3^{|μ(y)|}/d(y), d(y) = min(1, dist(y, P_k)).

*Proof.* (i) z(y + i/b) = z(y) and z(y + ib) = z(y)/Q; the equation is Theorem 87 (a). (ii) By v86 §1 Remark 2 the poles of Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} lie on z ∈ Q^{ℤ+1/2}, −Q^{ℤ+1/2}, Q^ℤ. With z = −Q^{−μ}e^{−2πiν} = −e(−x(μ + ν/x)) these are μ + ν/x ∈ (ℤ + ½) + (ℤ + ½)/x, (ℤ + ½) + ℤ/x, ℤ + (ℤ + ½)/x. They are simple in z because the Appell–Lerch sums have simple poles and Hi, Tt are entire; and dz/dy ≠ 0. (iii) z = −Q^{−m} there, and on the lattice the three solutions take the values u_j (v86 §0 item 2, by Theorem 87 (b); the definition of u_j in v101). (iv) d is invariant under Λ. On the compact set −2 ≤ μ ≤ 2, 0 ≤ ν ≤ 1 there are finitely many poles, all simple, so |G_k| ≤ C₀/d there, and by periodicity on the strip −2 ≤ μ ≤ 2. Let a_j = sup{d(y)|G_k(y)| : j ≤ μ(y) < j + 1}. For μ(y) ≥ 0 the equation gives G_k(y + 2ib) = (Q²/z)(1 − G_k(y)) + Q·G_k(y + ib) with |Q²/z| = |Q|^{2+μ} ≤ 1, so a_{j+2} ≤ 1 + a_j + a_{j+1} for j ≥ 0. For μ(y) ≤ −2: |z/Q²| = |Q|^{−μ−2} ≤ 1 and a_j ≤ 1 + a_{j+1} + a_{j+2} for j ≤ −3. Hence a_j ≤ (C₀ + 1)·3^{|j|}. ∎

**Theorem 121 (proved, given Theorem 87 of v86 and the inversion relation of Φ_b).** The statement of §0 item 4; the integral and both sums converge absolutely.

*Proof.* Inside K = y₀ + i(bℝ₊ + b⁻¹ℝ₊), with 0 < δ₁, δ₂ < ½, the poles of F·G_k are the points of P (simple; G_k is finite there by (iii)) and the points of P_k with μ > −δ₁ and ν > −δ₂, which are exactly c_b + ω_k + Λ₊ since the coordinates of ω_k are 0 or ½; there F is holomorphic. No pole lies on Γ. By Lemma P90 (ii) and Lemma P91 (iv), |F·G_k| ≤ C·ρ⁻²·d⁻¹·exp(−c₁|y|² + c₂′|y|) in K, because |μ(y)| ≤ c|y| + c′. The argument of Theorem 120 goes through with radii that avoid P ∪ P_k. The residues at P are those of F times u_{−m}, which gives ℛ(u) by the computation in the proof of Theorem 120 with u_{−m} inserted in the sum over m; the series converge absolutely since |u_{−m}| ≤ C·3^m (by (iv); in fact u_{−m} = O(Q^m)). At p ∈ c_b + ω_k + Λ₊ the residue is F(p)·Res G_k, with |Res G_k| ≤ C·3^{|μ(p)|} by (iv) on a small circle and |F(p)| ≤ C·e^{−c₁|p|²+c₂|p|} by Lemma P90 (ii) (ρ is bounded below on these points). ∎

**Observation M18 (verified to 3·10⁻³¹ at one pair (x, u); not proved).** For δ₁ = δ₂ = ¾ the same formula holds with 𝒞_k the sum over all points of P_k inside the cone, that is with one more row or column or both: the coordinates run over μ ≥ −½, ν ≥ −½. (The proof would need Lemma P90 (ii) on a strip outside region (b); not written.)

*Remarks.*

1. **Three half periods.** By (ii) the three solutions of v86 correspond to the three nonzero half periods of the lattice Λ of the poles of Φ_b. The exchange b ↔ 1/b fixes ω₁ and exchanges ω₂ and ω₃; this is the permutation of Observation M4 of v86 (Theorem 91 of v89). The fourth class, ω = 0, is the lattice itself (the directions ±Q^{1/4} of v86 §1 Remark 1, whose sums have poles on the lattice).
2. **One direction.** A sum Ĝ_d in one direction d has its poles on one shifted lattice too, but it does not take the lattice values: at z = −1, −1/Q, −1/Q² it differs from u₀, u₋₁, u₋₂ by 0.065, 0.036, 0.0016 for d = 0.4 + 0.9i, x = 0.9 + 0.5i, while the mean over d and 1/d agrees to 10⁻³¹ (`factor.py`; this is Theorem 87 (b)). So a direction that varies with y, as the note suggests, is not available in the form of the sums Ĝ_d: only the means over d and 1/d interpolate the lattice values, and their poles lie on two shifted lattices unless d² ≡ d⁻² (the three solutions). For the regularised sums 𝒰_μ of v89 in a general direction I have not checked the lattice values here; v111 does (Observation M20 there, see open item 2).
3. **The integral is not the rule.** By (iii) every G_k interpolates the lattice values, and by Theorem 120 the kernel F picks out the weights of ω. But the periodicity that makes G_k a function of z forces poles on a full shifted lattice, and those inside the cone contribute.

---

### [v110 §3] The residues and the shape of the correction

**The residues of the sums in one direction (derivation; verified to 10⁻²⁶ against contour integrals around 15 poles).** With B = Q^{1/2} and Ĝ_d = ½[Hi(−ζ)𝒯̂_d(ζ) + Hi(ζ)𝒯̂_d(−ζ)], z = −ζ² (v86): the term r of the Appell–Lerch sum Θ_d(ζ) = m(−ζQ^{−1/4}, B, d) has its pole at ζ = −Q^{1/4}B^{1−r}/d. With t = r − 1 this gives, at z = −Q^{1/2−t}/d² (t ∈ ℤ),

  Res_z Ĝ_d = −(Q)∞·Q^{1/2}·(−1)^t·B^{t(t−3)/2}·d^{t−1}·Hi(Q^{1/4}B^{−t}/d)/j(d; B).

Hi(ζ) = Σ_n (−ζ)ⁿQ^{(n²+2n)/4}/(Q)_n = ω(−ζQ^{1/2}; Q). So **the function Hi of v85, v86 is the kernel function ω of k = 2** (it is the function H(ζ) = Σ ζⁿq^{n²/4}/(q)ₙ of Theorem 32 of v42, as v85 notes for Hi; v104 to v109 did not make the connection with ω), the three solutions of k = 1 are ½[ω(ζQ^{1/2})𝒯̂(ζ) + ω(−ζQ^{1/2})𝒯̂(−ζ)], and their residues are values of ω times theta constants. For d = −1 (k = 2), at y = c_b + i((m + ½)b + n/b), t = m + 1, and with dz/dy = −2πbz: the formula of §0 item 5 (**verified to 10⁻³¹**, `factor.py`).

**F on the shifted lattices (proved; a computation).** For p = c_b + i((m + a)b + (n + c)/b) with a, c ∈ {0, ½}, put M = m + a + ½, N′ = n + c + ½, ε_a = e^{2πia}, ε_c = e^{2πic}. Then e^{2πbp} = −ε_c·Q^{m+a+1/2}, e^{2πp/b} = −ε_a·Q̃^{−n−c−1/2}, p = i(Mb + N′/b), and

  F(p) = Q^{M²/4}·e^{πiMN′}·Q̃^{−N′²/4}·e^{−2πu(bM+N′/b)}·(ε_c·Q^{m+a+1}; Q)∞/(ε_a·Q̃^{−n−c}; Q̃)∞.

The two Pochhammer symbols are a function of m times a function of n (for a = ½, c = 0: (Q^{3/2}; Q)∞/(Q^{3/2}; Q)_m and Q̃^{n(n+1)/2}/(2(−Q̃; Q̃)∞(−Q̃; Q̃)_n)). The residue of G_k depends on m only. So 𝒞_k is a sum of products (function of m)·(function of n)·e^{πiMN′}, and the last factor is a sign depending on the parities, as in M17. For k = 2 this is (C₂) of §0 item 5 (**verified to 10⁻³¹** against the sum over the lattice).

*Remarks.*

1. Compared with ℛ: the series in Q of ℛ are Λ of the even and odd parts of ω, with weights Q^{m²/4}Y^m/(Q)_m on the lattice values u_{−m}. The series in Q of 𝒞₂ have the weights Q^{t²/2+t/4}(iY₀)^t/(Q^{3/2}; Q)_{t−1} on the values ω(Q^{3/4−t/2}), which grow like Q^{−t²/4}: double sums in Q without the lattice values. The series in Q̃ are not parts of ω: they have (−Q̃; Q̃)_n in the denominator. At the special values of u they are tenth order mock theta functions and false theta functions (v111, Lemma P93 and Observation M19; corrected 4 Dec 2026).
2. I have not found a relation between 𝒞_k and the remainders 𝒞\* of k = 2 (the two share only the letter).

---

### [v110 §4] What this says about the proposal

1. **The estimate.** Done: Theorem 120. Nothing is lost at infinity, without and with the family.
2. **"Let the contour select the continuation."** Each of the three solutions can be inserted, and the integral is then computed exactly. In no case is it the rule term alone: at x = 0.9 + 0.5i, u = 0.2 + 0.1i, |ℛ| = 0.0072 and |𝒞₁|, |𝒞₂|, |𝒞₃| = 0.0030, 0.0048, 0.0019; at x = 0.3 + 0.8i, u = −0.15 + 0.25i, |ℛ| = 0.0078 and |𝒞_k| = 0.0091, 0.043, 0.0025. The correction is not a multiple of one homogeneous solution: it is a sum over a quadrant of poles, and another admissible contour changes it by rows or columns of that sum (Observation M18: with Γ(¾, ¾) the corrections at the first point are 0.44, 0.21, 0.017). So the contour does not fix a regularisation that yields the rule; the hope of the note's item 5 (the correction vanishes or is the remainder) is not met in this form.
3. **A direction that varies with y.** Not available for the sums of v86 (§2 Remark 2).
4. **What the second evaluation would give.** Inserting the law of the three solutions (Theorem 91 of v89; S fixes the first and exchanges the other two) under the integral is still possible, and by the symmetry b ↔ 1/b of F it would relate ℛ + 𝒞₁ to its dual, and ℛ + 𝒞₂ to the dual of ℛ + 𝒞₃. To reach (†) one then needs the transformation of 𝒞_k as well. So the route now requires the modular behaviour of the series of §3 in exchange for that of the six remainders. (v111 identifies their dual side at the special points; 𝒞_k is then a mixed object, mock times something plus false times something, and no transformation law follows; corrected 4 Dec 2026.) I see no gain.
5. **What is gained.** M17 is a theorem. The off-lattice solutions of k = 1 and the kernel of k = 2 are built from the same function ω (§3). And there is an exact formula for the one integral in which both nomes, the kernel of k = 2 and a true solution of the equation of k = 1 occur together. Whether a kernel with zeros on the poles of G_k can replace F is the natural next question: Φ_b(y)/Φ_b(y − ω_k) has them, but no Gaussian factor is left, and its weights are not those of ω. Not examined.

My assessment: this route should not be pursued further without a new idea. (†) remains the one missing statement for k = 2, as in `docs/blr-components-theorems-v1.md` §0.5.

*From `docs/addendum-v111.md`, notation; text unchanged.*

Notation of v110: Im x > 0, b = √x, Q = e(x), Q̃ = e(−1/x), c_b = i(b + 1/b)/2; F(y) = Φ_b(y)e^{−πiy²/2+2πiuy}; Z(u) = ∫F dy (Theorem 120) with prefactor pref(u) = −ib·e^{−πic_b²/2+2πiuc_b}(Q)∞/(Q̃)∞; ℛ(u), 𝒞_k(u) the rule term and the corrections of Theorem 121; G_k, ω_k, Γ(δ₁, δ₂) as there; ω(Y; q) = Σ q^{s²/4}Y^s/(q)_s = E + O; ω̃(Y) = ω(Y; Q̃); Λ[x^κ] = u_{−κ}. Here: Y₀ = e^{−2πub}, Ỹ₀ = e^{−2πu/b}, p = Q̃^{1/2} = e(−1/(2x)); ρ^{(k)}_m the residue of G_k at c_b + ω_k + i(mb + n/b) (the same for all n). From v104: Rogers' series z₀₀, z₀₁, z₁₀, z₁₁, the sums 𝔲_± of k = 2, the relation (★); 𝒩⁻_{(α,β)} the negative cone sums of k = 2. The tenth order mock theta functions (**literature (read):** arXiv:2502.03074, (5.3)–(5.6); arXiv:2007.03664, §9):

  φ(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1},  ψ(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1},  X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(−q; q)_{2n},  χ(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(−q; q)_{2n+1}.

Their companions here: φ^♭, ψ^♭ are the series of φ, ψ with the extra sign (−1)^{n+1}; X₁(q) = Σ (−1)ⁿq^{n²+n}/(−q; q)_{2n}, χ₁(q) = Σ (−1)ⁿq^{n²+n}/(−q; q)_{2n+1}.

*From `docs/addendum-v111.md`, §1–§4; text unchanged.*

### [v111 §1] The special points

**Lemma P92 (proved).**

- (i) ω(Y) = ω(YQ) + Q^{1/4}Y·ω(YQ^{1/2}). So ω(±Q^{k/2}) for every k ∈ ℤ is a combination of ω(±1) = z₀₀ ± Q^{1/4}z₀₁ and ω(±Q^{1/2}) = z₁₀ ± Q^{3/4}z₁₁ with coefficients in ℤ[Q^{±1/4}].
- (ii) For ε = ±1, a₀ = εQ^{1/2}, a₁ = εQ^{−1/2}: ω(a₀)ω(−a₁) − ω(−a₀)ω(a₁) = −2εQ^{−1/4}.
- (iii) At u = u_{j,N}: Y = i·Q^{1/4}e^{−2πub} = Q^{−j/2} and Ỹ = −i·Q̃^{1/4}e^{−2πu/b} = (−1)^{j+1}Q̃^{1/2−N}; and for every u, ℛ(u)/pref(u) = 𝔈·ω̃(Ỹ) + 𝔒·ω̃(−Ỹ) with 𝔈 = Λ[E(Yx)], 𝔒 = Λ[O(Yx)].
- (iv) With r_N = ℛ(u_{j,N})/pref(u_{j,N}), ε = (−1)^{j+1} and (i), (ii) at the nome Q̃:

    𝔈(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[ω̃(−a₁)r₀ − ω̃(−a₀)r₁],   𝔒(Q^{−j/2}) = −ε(Q̃^{1/4}/2)·[−ω̃(a₁)r₀ + ω̃(a₀)r₁].

  𝔈(Q^{−1/2}) = 𝔲₊, 𝔒(Q^{−1/2}) = Q^{−1/4}𝔲₋; 𝔈(Q⁻¹) = 𝔴₊, 𝔒(Q⁻¹) = Q^{−3/4}𝔴₋; Q^{1/4}𝔳₊ = Q^{9/4}[𝔈(Q^{−3/2}) − 𝔈(Q^{−1/2})], 𝔳₋ = Q^{9/4}[𝔒(Q^{−3/2}) − 𝔒(Q^{−1/2})].

*Proof.* (i) ω(Y) − ω(YQ) = Σ_{s≥1} Q^{s²/4}Y^s/(Q)_{s−1} = Q^{1/4}Y·Σ_{s≥0} Q^{s²/4}(YQ^{1/2})^s/(Q)_s. The values at ±1, ±Q^{1/2} are read off the series (v104 §2). (ii) By (i), ω(a₁) = ω(a₀) + εQ^{−1/4}ω(ε) and ω(−a₁) = ω(−a₀) − εQ^{−1/4}ω(−ε). So the determinant is −εQ^{−1/4}[ω(a₀)ω(−ε) + ω(−a₀)ω(ε)] = −2εQ^{−1/4}[E(Q^{1/2})E(1) − O(Q^{1/2})O(1)] = −2εQ^{−1/4} by Lemma P83 at x = 1 (the bracket is the same for both ε). (iii) −2πub = −πi/2 + 2πiN − (j/2 + ¼)·2πix and −2πu/b = (1 − 4N)(−2πi/x)/4 − πi(2j + 1)/2; so e^{−2πub} = −i·Q^{−j/2−1/4} and e^{−2πu/b} = (−i)^{2j+1}Q̃^{1/4−N}. The form of ℛ is Theorem 121 with Ẽ ± Õ = ω̃(±Ỹ). (iv) Solve the two equations r_N = 𝔈·ω̃(a_N) + 𝔒·ω̃(−a_N), N = 0, 1, with the determinant of (ii). The identifications compare exponents: (κ² − 2κ)/4 = i² − i for κ = 2i and i² − ¼ for κ = 2i + 1; (κ² − 4κ)/4 = i² − 2i and i² − i − ¾. For 𝔳_±: the weight of u_{−κ} is the coefficient of x^κ in Q·x·ω(x/Q) (v105 §3), which is Q^{(κ−1)²/4−κ+2}/(Q)_{κ−1} = Q^{9/4}·Q^{κ²/4−3κ/2}(1 − Q^κ)/(Q)_κ. ∎

**(★) in the language of the integral (proved equivalence, given Theorem 120).** (★) of v104 reads 𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)}, 𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}. With E(Q^{1/2}) = z₁₀, O(Q^{1/2}) = Q^{3/4}z₁₁, E(1) = z₀₀, O(1) = Q^{1/4}z₀₁ this is 𝔈 = −E(Q^{1/2})𝒩⁻_{(5,3)} − Q^{−1/4}O(1)𝒩⁻_{(5,1)} and 𝔒 = −O(Q^{1/2})𝒩⁻_{(5,3)} − Q^{−1/4}E(1)𝒩⁻_{(5,1)} at Y = Q^{−1/2}. Adding s times the second to the first gives the first form of §0 item 2. Inserting both into (iii) gives −𝒩⁻_{(5,3)}·[E(Q^{1/2})ω̃(a) + O(Q^{1/2})ω̃(−a)] − Q^{−1/4}𝒩⁻_{(5,1)}·[E(1)ω̃(−a) + O(1)ω̃(a)] with a = Q̃^{1/2−N}; by Theorem 120 the first bracket is Z/pref at Y = Q^{1/2}, Ỹ = a (the point u_{−1,N}) and the second is Z/pref at Y = 1, Ỹ = −a (the point u_{0,N}). Conversely the two equations N = 0, 1 give (★) by (ii). ∎

*Remark.* This is a restatement, not progress on the proof: the three points lie on one line u_{j,N}, j = −1, 0, 1, a step ib/2 apart, and Λ is not an operation on the integral. It shows what a proof through the integral would have to produce: on the left an integral with a solution of the equation of k = 1 inside (minus its correction, by Theorem 121), on the right two integrals without.

---

### [v111 §2] The corrections at the special points

**The corrections for general u (derivation; given the residues ρ^{(k)}_m of v110 §3; verified at the special points to a relative 1.1·10⁻²⁹).** From the values of F on the shifted lattices (v110 §3, proved) and Res G_k = ρ^{(k)}_m:

  (C₃)  𝒞₃(u) = (2πi(−Q; Q)∞/(Q̃^{1/2}; Q̃)∞)·Σ_{m≥0} ρ^{(3)}_m·Q^{(m+½)²/4}Y₀^{m+½}/(−Q; Q)_m · Φ₊((−1)^{m+1}i·Ỹ₀),
  (C₁)  𝒞₁(u) = (2πi(−Q^{3/2}; Q)∞/(−Q̃^{1/2}; Q̃)∞)·Σ_{t≥1} ρ^{(1)}_{t−1}·Q^{t²/4}Y₀^t/(−Q^{3/2}; Q)_{t−1} · Φ₋((−1)^t·Ỹ₀),

with Φ_±(W) = Σ_{ν≥1} Q̃^{ν²/4}W^ν/(±Q̃^{1/2}; Q̃)_ν. For k = 2 it is (C₂) of v110, with 𝔇_± = Σ_n Q̃^{n(n+1)/4}(±Ỹ₀)ⁿ/(−Q̃; Q̃)_n. (Y₀^{m+½} means e^{−2πub(m+½)}.)

**Lemma P93 (proved; a computation).** Let u = u_{j,N}, so Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}, and p = Q̃^{1/2}.

- (k = 2) 𝔇_± = D_e ∓ i(−1)ʲD_o with D_e = Σ_l (−1)^l Q̃^{l²+l−2Nl}/(−Q̃; Q̃)_{2l} and D_o = Q̃^{3/4−N}·Σ_l (−1)^l Q̃^{l²+2l−2Nl}/(−Q̃; Q̃)_{2l+1}. For N = 0: D_e = X₁(Q̃), D_o = Q̃^{−1/4}χ(Q̃). For N = 1: D_e = 2 − χ₁(Q̃) − X₁(Q̃), D_o = Q̃^{−1/4}(X(Q̃) − χ(Q̃)). Hence, by (C₂) (a derivation, verified), for N = 0,

    𝒞₂(u_{j,0}) = c·[(Σ_{t≥1} A_t)·X₁(Q̃) − i(−1)ʲQ̃^{−1/4}·(Σ_{t≥1} (−1)^t A_t)·χ(Q̃)],   A_t = Q^{t²/2−jt/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1},

  with c as in (C₂).
- (k = 3) The argument of Φ₊ is (−1)^{m+1+j}Q̃^{1/4−N}. Φ₊(p^{1/2}) = ψ(p), Φ₊(−p^{1/2}) = ψ^♭(p), Φ₊(p^{−3/2}) = (1 + φ(p) + ψ(p))/p, Φ₊(−p^{−3/2}) = (ψ^♭(p) − 1 − φ^♭(p))/p.
- (k = 1) The argument of Φ₋ is (−1)^{t+j}(−i)Q̃^{1/4−N}. Φ₋(±i·p^{1/2}) = (ψ(−p) ± i·ψ^♭(−p))/(1 ± i).

*Proof.* (k = 2) (∓i(−1)ʲ)ⁿ is (−1)^l for n = 2l and ∓i(−1)ʲ(−1)^l for n = 2l + 1; the exponent of Q̃ is n(n+1)/4 + n(¼ − N). For N = 0 the odd part is Q̃^{3/4}Σ (−1)^l Q̃^{l²+2l}/(−Q̃; Q̃)_{2l+1} = Q̃^{−1/4}χ(Q̃), the even part is X₁ by definition. For N = 1 use the equation of g(W) = Σ_n Q̃^{n²/4}(iW)ⁿ/(−Q̃; Q̃)_n: since (1 + Q̃ⁿ)/(−Q̃; Q̃)_n = 1/(−Q̃; Q̃)_{n−1} for n ≥ 1, g(W) + g(WQ̃) = 2 + i·Q̃^{1/4}W·g(WQ̃^{1/2}). Its even and odd parts in W at W = Q̃^{−1/2} are Σ (−1)^l Q̃^{l²−l}/(−Q̃; Q̃)_{2l} + X₁ = 2 − χ₁ and Σ (−1)^l Q̃^{l²}/(−Q̃; Q̃)_{2l+1} + χ = X. (k = 3) Φ₊(±p^{1/2}) = Σ_{ν≥1} (±1)^ν p^{ν(ν+1)/2}/(p; p²)_ν, which is ψ(p), resp. ψ^♭(p), with ν = n + 1; Φ₊(±p^{−1/2}) is φ(p), resp. φ^♭(p), in the same way. Since (1 − p^{2ν−1})/(p; p²)_ν = 1/(p; p²)_{ν−1}: Φ₊(W) − p⁻¹Φ₊(Wp²) = p^{1/2}W·[1 + Φ₊(Wp)]; at W = ±p^{−3/2} this gives the last two values. (k = 1) Φ₋(±ip^{1/2}) = Σ (±i)^ν p^{ν(ν+1)/2}/(−p; p²)_ν, and (1 + i)·i^ν = (−1)^{ν(ν+1)/2} + i·(−1)^{ν(ν−1)/2}; the series with the first sign is ψ(−p), the one with the second is ψ^♭(−p) (because ν + ν(ν+1)/2 ≡ ν(ν−1)/2 mod 2). ∎

**Observation M19 (verified as power series to q³⁰⁰; not proved here).** The four formulas of §0 item 4. They are sums over half of a one-dimensional lattice with signs, that is, false theta functions in Rogers' sense, for the quadratic forms 5n²/2 and 5n². I expect them to be classical (Rogers' false theta identities; **from memory**, not looked up).

*Remarks.*

1. **Mock and false together.** At W = Q̃^{1/2} the function g has a false theta function as its even part and a mock theta function as its odd part; at W = 1 it is the other way round (X is the even part, χ₁ sits in the odd part). The signs of Theorem 121 pair the two parts with the two parity classes of the residues, so both occur in every 𝒞_k.
2. **The mock partners of Rogers' series.** g is the series of ω with (Q̃)_n replaced by (−Q̃; Q̃)_n and Y by iW. Rogers' four series are the parts of ω at 1 and Q^{1/2}; the same parts of g are X, χ₁, X₁, χ (up to powers of Q̃). So the dual factors of ℛ and of 𝒞₂ are the two versions, modular and mock or false, of the same four sums.
3. **Three solutions, three pairs.** The six tenth order functions are usually arranged as one vector with the entries φ(±q^{1/2}), ψ(±q^{1/2}), X(q), χ(q) and powers of q (**literature (seen in a search result):** arXiv:1912.08565, §3.7, where the entries q^{1/10}φ(±q^{1/2}), q^{−1/10}ψ(±q^{1/2}), q^{−1/40}χ(q) are visible; not read in full). In the dual nome this is exactly the table of §0 item 3: k = 3 ↔ p, k = 1 ↔ −p, k = 2 ↔ p². The substitution p ↦ −p exchanges k = 1 and k = 3 and fixes k = 2. I have not compared this with the permutations of the three solutions under x ↦ x + 1 in v86; under x ↦ −1/x the solutions 2 and 3 are exchanged there, and the tenth order vector is known to mix the pair at q^{1/2} with the pair at q (**from memory**: Gordon and McIntosh; a paper by Moore, arXiv:1207.0909, whose title I have only seen).
4. **The series in Q.** For k = 2, j = 1 the two sums Σ A_t and Σ (−1)^t A_t are power series in Q^{1/2} with integer coefficients: 1 + Q^{1/2} + 2Q + 3Q^{3/2} + Q² + 8Q^{5/2} + 5Q³ + … and −1 − Q^{1/2} + 2Q − Q^{3/2} + Q² − Q³ − Q^{7/2} + Q⁴ − 2Q⁵ + … (`series.py` part 4, forty coefficients each). The coefficients of the first grow like those of a partition function (4446 at Q^{39/2}); those of the second grow slowly (at most 10 in absolute value up to Q^{39/2}). Not identified here. Analysed in v113: they are the values at ±1 of one double sum, and split into products of modulus 14 times third order mock theta functions ν(−Q^{1/2}), ψ(Q^{1/2}) (resp. false theta functions) plus remainders that are not identified.

---

### [v111 §3] Averages of the regularised sums

**Observation M20 (verified to 10⁻²⁴ at two x, two directions and the lattice points z = −1, −1/Q; not proved).** Let 𝒰_μ = K₁ − (z∂_z + λ(−μz) − λ(μ) + ½)R_μ be the regularised sum of v89 at the base Q. For μ outside the three special classes 𝒰_μ(−Qʲ) ≠ u_j (differences from 3·10⁻⁴ to 0.44 in the tests), and

  𝒰_μ(−Qʲ) + 𝒰_{Q/μ}(−Qʲ) = 2u_j.

Also 𝒰_{μQ} = 𝒰_μ (verified), so the pair {μ, Q/μ} depends on μ modulo Q^ℤ only, and the pairs with μ ≡ Q/μ are μ ≡ ±Q^{1/2}, −1: the three solutions of v86 (μ ≡ 1 is excluded in v89).

*Remarks.*

1. With Theorem 92 of v90 (Ĝ_d = 𝒰_μ + τ(d)R_μ, μ = d²Q^{1/2}) and Theorem 87 (b) of v86 (the mean of Ĝ_d and Ĝ_{1/d} takes the lattice values) the observation is equivalent to: τ(d)R_μ + τ(1/d)R_{Q/μ} vanishes on the lattice. I have not derived this.
2. By linearity the law of Theorem 91 of v89 holds for the average if the pairing μ ↔ Q/μ goes over into the pairing of the dual directions; with μ = e^{2πiα} ↦ ν = e^{2πiα/x} of v89 the partner goes to 1/ν, which is the partner of ν modulo the dual nome. Not checked numerically.
3. For Theorem 121 this changes nothing in kind: a member of the family has its poles on two shifted lattices, c_b ± ω + Λ in the plane of y, so its correction is a sum over two quadrants.

---

### [v111 §4] Assessment

1. **What the note asked.** (a) "Express the correction as a lattice sum of ω": done in v110 (C₂) and here (C₁), (C₃). The values of ω enter along one lattice direction only; along the other the series are those of Lemma P93. (b) "Does it have a transformation law": at the special points the dual factors are known functions. The mock theta functions have a transformation under x ↦ −1/x with Mordell integrals (**from memory**); the false theta functions have none in the upper half plane. The series in Q are not identified. So no law can be stated for 𝒞_k, and I would not expect a closed one for an object that mixes the two types. (c) The average: confirmed.
2. **A correction to v110.** In its first version I called the series of the correction new. For the dual nome and the special points this was wrong: they are tenth order mock theta functions and false theta functions. (v110 is corrected in place.)
3. **What I find notable.** The kernel function ω of k = 2 carries Rogers' series, the characters of M(3,5), in both nomes (Theorem 120). The solutions of the equation of k = 1 are built from ω (v110 §3). When such a solution is put into the integral, its poles produce the mock and false partners of those characters, the tenth order functions, with the three solutions matching the three pairs of the tenth order vector. That the tenth order functions are attached to the same modulus as Rogers' series is classical; that they appear here from the Maass forms of the paper is, as far as I know, not in the notes or in the paper. I have not searched the literature for it.
4. **Where this leaves (†).** Not closer by a step that I can name. The integral at a special point is (sums of k = 2)·(Rogers at Q̃) + (unknown series in Q)·(mock, false at Q̃). To use it one would need the series in Q, and then a way to transform the whole integral, which is step 3 of v109 §3 and is not done.
5. **What would decide the next move.** Identify Σ A_t and Σ (−1)^t A_t (and the analogues for k = 1, 3). If they are modular or mock of a recognisable type, the correction is a bilinear form in known functions and a law becomes a definite question. If not, I would stop this line.

*From `docs/addendum-v113.md`, notation; text unchanged.*

Notation. p = Q^{1/2}. From v111: A_t = Q^{t²/2−t/2}·ω(Q^{3/4−t/2}; Q)/(Q^{3/2}; Q)_{t−1} (the case j = 1), S₊ = Σ_{t≥1} A_t, S₋ = Σ_{t≥1} (−1)^t A_t, so that 𝒞₂(u_{1,0}) = c·[S₊·X₁(Q̃) + i·Q̃^{−1/4}S₋·χ(Q̃)] (Lemma P93). Here:

  G(x) = Σ_{r,s≥0} x^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r (p²; p²)_s),   ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r,   w_s = p^{s(s+1)/2}/(p²; p²)_s.

Third order mock theta functions (**literature (read):** arXiv:1709.03213 and arXiv:2101.11779 for ν; arXiv:1208.1330 for ψ): ν(q) = Σ_{n≥0} q^{n²+n}/(−q; q²)_{n+1}, ψ(q) = Σ_{n≥1} q^{n²}/(q; q²)_n.

*From `docs/addendum-v113.md`, §1–§3; text unchanged.*

### [v113 §1] Lemma P94

**Lemma P94 (proved).** The statements of §0 item 1. All sums converge as formal power series in p.

*Proof.* (i) ω(Q^{3/4−t/2}; Q) = Σ_s Q^{s²/4+3s/4−ts/2}/(Q)_s. With r = t − 1 the exponent of Q in A_t is (r² + r)/2 + s²/4 + s/4 − rs/2, that is p^{r²+r−rs+s(s+1)/2}, and (Q^{3/2}; Q)_r = (p³; p²)_r, (Q)_s = (p²; p²)_s. The sign (−1)^t is −(−1)^r. The exponent is (r − s/2)² + r + s²/4 + s/2 ≥ 0 and tends to infinity with r + s. In the variable Q the quadratic part is (2r² − 2rs + s²)/4 = ½(r, s)A(r, s)ᵀ with A = (1, −½; −½, ½), and A·(2, 2; 2, 4) = 1. Summing over r first gives G(ε) = Σ_s w_s·ℱ(εp^{−s}).

(ii) (1 − p^{2r+1})/(p³; p²)_r is 1/(p³; p²)_{r−1} for r ≥ 1 and 1 − p for r = 0. So ℱ(y) − p·ℱ(yp²) = (1 − p) + Σ_{r≥1} y^r p^{r²+r}/(p³; p²)_{r−1} = (1 − p) + yp²·ℱ(yp²).

(iii) Put V_s = ℱ(εp^{−s}). By (ii) at y = εp^{−s−2}: V_{s+2} = (1 − p) + (p + εp^{−s})·V_s. Hence V_{2l} = a_l·V₀ + c_{2l} and V_{2l+1} = b_l·V₁ + c_{2l+1} with a_l = Π_{i<l} (p + εp^{−2i}) = ε^l p^{−l(l−1)}(−εp; p²)_l, b_l = Π_{i<l} (p + εp^{−2i−1}) = ε^l p^{−l²}(−εp²; p²)_l and the c_s of the statement. Multiply by w_{2l} = p^{l(2l+1)}/(p²; p²)_{2l}, resp. w_{2l+1} = p^{(2l+1)(l+1)}/(p²; p²)_{2l+1}, and sum.

(iv) ν(−p) = Σ p^{n²+n}/(p; p²)_{n+1} because n² + n is even, and (p; p²)_{n+1} = (1 − p)(p³; p²)_n. By (ii) at y = 1/p: ℱ(1/p) = (1 − p) + 2p·ℱ(p), and ℱ(p) = Σ_r p^{r²+2r}/(p³; p²)_r = (1 − p)·p⁻¹·Σ_{n≥1} p^{n²}/(p; p²)_n. By (ii) at y = −1/p the factor 1 + yp vanishes. ∎

*Remarks.*

1. **The equation in x.** The note proposed a system of q-difference equations for G(x). (ii) is the part of it in the variable that is summed first; it is inhomogeneous, with the constant 1 − p. In the other variable the corresponding equation is that of ω (Lemma P92 (i)). I have not written a closed system for G(x) at general x.
2. **A known matrix.** (2, 2; 2, 4) is the matrix of the exponent n₁² + 2n₁n₂ + 2n₂² = N₁² + N₂² of the Andrews–Gordon identities of modulus 7 (**from memory**); A is its inverse. The sum here is not a sum of Nahm's type for A: one of the two Pochhammer symbols is (Q^{3/2}; Q)_r, which is (Q; Q)_m continued to the half integers m = r + ½. Sums of a modular type moved to a half-shifted lattice are a familiar source of mock theta functions (**from memory**: Σ q^{n²}/(q; q)_n² = 1/(q; q)∞ against f(q) and ω(q) of the third order).

---

### [v113 §2] Observation M21

**Observation M21 (verified as power series to p²⁴⁰; not proved here).** The four formulas of §0 item 2.

*Remarks.*

1. **Presumably classical.** α_± and β₊ are single sums of the type of Slater's list; products of modulus 28 belong to the identities of Rogers and Selberg of modulus 7 (**from memory**, not looked up). The series Σ (−1)ʲ q^{j(3j+2)}(1 + q^{2j+1}) occurs in identities around ν (**literature (seen in a search result):** arXiv:2101.11779, (1.6)). Hecke-type double sums for exactly the two combinations ν(−q) and 1 + 2ψ(q) are the subject of arXiv:1208.1330 (**literature (seen in a search result)**: its abstract).
2. **The two moduli.** On the side of Q the coefficients have modulus 7 (products of modulus 14 in Q, the false theta series with 21j²); on the side of Q̃ the functions have modulus 5 (Rogers' series, the tenth order functions). For k = 2 the two parameters of the paper are p = 7 and p′ = 5.

---

### [v113 §3] What this says

1. **The correction at the special point.** With Lemma P93, Lemma P94 and Observation M21, for k = 2, j = 1, N = 0:

     𝒞₂ = c·{[(1 − p)(α₊ν(−p) + β₊(1 + 2ψ(p))) + γ₊]·X₁(Q̃) − i·Q̃^{−1/4}·[(1 − p)(α₋·θ^♭ + β₋) + γ₋]·χ(Q̃)},

   θ^♭ = Σ (−1)ʲp^{j(3j+2)}(1 + p^{2j+1}), p = Q^{1/2}. Apart from the remainders every factor is a modular product, a mock theta function of order three or ten, or a false theta function, and the mock ones are paired with the false ones across the two nomes.
2. **The same pattern, one level down.** For k = 2 the rule is Σ_κ (weights of ω)·u_{−κ} and splits along the three-term relation of the u_j into 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*, with theta quotients 𝒜\*, ℬ\* and remainders 𝒞\*. Here G(ε) = Σ_s (weights of ω)·ℱ(εp^{−s}) splits along the recurrence of ℱ into α·ℱ(ε) + β·ℱ(ε/p) + γ, with products α, β and remainders γ. The lattice values of k = 1 are replaced by values of third order mock theta functions.
3. **The remainders.** γ₊ = p³ − p⁴ + p⁵ + p⁷ + 2p¹⁰ + 3p¹² − 3p¹³ + 6p¹⁴ − … and γ₋ = p³ − p⁴ + p⁵ + p⁷ − 2p⁸ + 2p⁹ + 2p¹¹ − … (forty coefficients each in the run log). They depend on the choice of the two base values ℱ(ε), ℱ(ε/p); another choice changes them by a product times a Laurent polynomial. I do not know a choice that makes them recognisable.
4. **For the question of v111 §4 item 5** ("identify the series in Q; if they are modular or mock of a recognisable type, a law becomes a definite question"): the answer is in between. Their homogeneous parts are of a recognisable type. The series themselves are not, because of the remainders, and so I still cannot state a law for 𝒞₂.
5. **What I would and would not do next.** Not: the same analysis for k = 1, 3 and other j; it would give more instances of the same picture. Possibly: look for a normalisation of the remainders (a particular solution of the recurrence of (iii) other than the polynomial one) under which γ becomes a known function; the same idea could then be tried on the remainders 𝒞\* of k = 2, which is where (†) lives. Carried out in v114: the second solution is defined there (the solution of the recurrence that is a power series in 1/y); its difference to ℱ is a theta quotient, so G(ε) is modular plus one double sum G′(ε). The double sum is not identified.

*From `docs/addendum-v114.md`, notation; text unchanged.*

Notation of v113: p = Q^{1/2}; ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r; w_s = p^{s(s+1)/2}/(p²; p²)_s; G(ε) = Σ_s w_s·ℱ(εp^{−s}) (ε = ±1), with S₊ = G(1), S₋ = −G(−1) the two series in Q of the correction of v111; α_ε, β_ε the single sums of Lemma P94. j(x; q) = (x; q)∞(q/x; q)∞(q; q)∞. Third order mock theta functions ν, ψ as in v113 and φ(q) = Σ_{n≥0} q^{n²}/(−q²; q²)_n (**literature (read):** arXiv:1208.1330, arXiv:2202.03329). Here |p| < 1 is a complex number where functions of y are concerned.

*From `docs/addendum-v114.md`, §1–§2; text unchanged.*

### [v114 §1] Lemma P95

**Lemma P95 (proved).**

- (i) ℱ̃ of §0 item 1 converges for y ≠ 0 outside the points −p^{2i+1} (i ≥ 0), where it has at most simple poles, satisfies ℱ̃(y) = (1 − p) + p(1 + yp)·ℱ̃(yp²), and tends to 0 as y → ∞.
- (ii) ℱ̃(1) = −(1 − p)·ν(p), ℱ̃(1/p) = −(1 − p)·(φ(p) − 1), ℱ̃(p) = −(1 − p)·φ(p)/(2p), ℱ̃(−1/p) = −(1 − p)·((p; p²)∞ − 1).
- (iii) ℱ(y) − ℱ̃(y) = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞) for all y ≠ 0. ℱ̃ is the only solution of the recurrence that is meromorphic on y ≠ 0 with poles at most on finitely many orbits and tends to 0 as y → ∞ along |y| = |p|^{−2n}R for a suitable R.
- (iv) G(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p) + G′(ε) as formal power series in p, with ℋ = ℱ − ℱ̃ and G′ as in §0 item 3.

*Proof.* (i) Replace y by y/p² in the recurrence: a solution satisfies f(y) = (f(y/p²) − (1 − p))/(p + y). Iterating k times gives f(y) = −(1 − p)·Σ_{m=1}^{k} Π_{i<m} (p + yp^{−2i})⁻¹ + f(yp^{−2k})·Π_{i<k} (p + yp^{−2i})⁻¹, and Π_{i<m} (p + yp^{−2i})⁻¹ = y^{−m}p^{m(m−1)}/(−p/y; p²)_m. The series of these terms converges (the terms are of size |p|^{m²}|y|^{−m}), its sum is ℱ̃, and by construction it satisfies the recurrence. Each term is O(1/y) for y → ∞. The factor (−p/y; p²)_m vanishes exactly at y = −p^{2i+1}, i < m, to first order.

(ii) At y = 1: Σ_{k≥1} p^{k(k−1)}/(−p; p²)_k = Σ_{n≥0} p^{n²+n}/(−p; p²)_{n+1} = ν(p). At y = 1/p: Σ_{k≥1} p^{k²}/(−p²; p²)_k = φ(p) − 1. At y = p: (−1; p²)_k = 2(−p²; p²)_{k−1}, and the sum is (2p)⁻¹Σ_{n≥0} p^{n²}/(−p²; p²)_n. At y = −1/p: Σ_{k≥1} (−1)^k p^{k²}/(p²; p²)_k = (p; p²)∞ − 1 by Euler's identity Σ_k z^k q^{k(k−1)/2}/(q)_k = (−z; q)∞ with q = p², z = −p.

(iii) Let T(y) = j(−yp²; p²)/(−p/y; p²)∞. From j(xp²; p²) = −x⁻¹j(x; p²) and (−1/(yp); p²)∞ = (1 + 1/(yp))(−p/y; p²)∞ one gets T(yp²) = T(y)/(p(1 + yp)): T solves the homogeneous recurrence. T has simple zeros at y = −p^{2n}, n ∈ ℤ, and simple poles at y = −p^{2i+1}, i ≥ 0. ℋ = ℱ − ℱ̃ solves the homogeneous recurrence too; it is holomorphic on y ≠ 0 except for at most simple poles at y = −p^{2i+1}, i ≥ 0, because ℱ is entire. So ℋ/T is invariant under y ↦ yp², and its only possible poles are simple ones on the single orbit −p^{2ℤ}. A function on the elliptic curve ℂ\*/p^{2ℤ} with at most one simple pole is constant. The constant is found at y = −1/p: ℱ(−1/p) = 1 − p (Lemma P94 (iv)) and (ii) give ℋ(−1/p) = (1 − p)(p; p²)∞, while T(−1/p) = j(p; p²)/(p²; p²)∞ = (p; p²)∞². The special values: j(−p²; p²) = 2(−p²; p²)∞²(p²; p²)∞, j(−p; p²) = (−p; p²)∞²(p²; p²)∞, j(p²; p²) = 0. Uniqueness: two solutions as described differ by c(y)·T(y) with c invariant under y ↦ yp²; on the circles |y| = |p|^{−2n}R that avoid the zeros and poles, |T| grows like a theta function while c takes the same values on each circle, so the difference tends to 0 only if c = 0.

(iv) ℋ_s = ℋ(εp^{−s}) satisfies ℋ_{s+2} = (p + εp^{−s})ℋ_s, so ℋ_{2l} = a_lℋ₀ and ℋ_{2l+1} = b_lℋ₁ with the a_l, b_l of the proof of Lemma P94, and Σ_s w_sℋ_s = α_εℋ(ε) + β_εℋ(ε/p). For s ≥ 0 the value ℱ̃(εp^{−s}) = −(1 − p)Σ_{k≥1} ε^k p^{sk+k(k−1)}/(−εp^{s+1}; p²)_k is a power series in p (for ε = −1 the factors 1 − p^{s+1+2i} do not vanish identically), and the double sum converges formally because the exponent grows with s + k. ∎

*Remarks.*

1. **The two classical identities** in §0 item 2 are known (**from memory**: they are among Ramanujan's and Watson's relations for the third order functions; not looked up). Here they come out of one function of y, at the two points y = 1 and y = 1/p.
2. **The false theta function.** By Observation M21, ℱ(−1) = (1 − p)Σ (−1)ʲp^{j(3j+2)}(1 + p^{2j+1}). By (iii) it is also ℱ̃(−1) = −(1 − p)Σ_{k≥1} (−1)^k p^{k(k−1)}/(p; p²)_k: the two solutions agree at y = −1.

---

### [v114 §2] What this says

1. **The question asked.** A second solution cannot be fixed by its value at y = 1 alone; the recurrence leaves the orbit of y = p free. The condition "a power series in 1/y", equivalently "tends to 0 at infinity", fixes it everywhere. It is the mirror image of the condition that defines ℱ ("a power series in y").
2. **The remainder.** In the normalisation of v113 the non-modular part of S₊ was (1 − p)[α₊ν(−p) + β₊(1 + 2ψ(p))] + γ₊, three pieces of two kinds. Now it is the single double sum G′(1). That is a simpler object to study. Its quadratic form is k² + ks + s²/2, the form of v113 with the opposite sign of the mixed term, and its denominators are not of Nahm's type: the second Pochhammer symbol depends on s. I do not recognise it.
3. **The remainders of k = 2.** There the role of ℱ is played by the solutions of u(z) = 1 + (z/Q)u(z/Q) − (z/Q²)u(z/Q²), whose values on the lattice are the u_j. The mirror condition would be a solution that is a power series in 1/z. There is none: with u = Σ_{n≥0} c_n z^{−n} the coefficient of z gives c₀ = 0 and the constant term gives c₀ = 1. This is the resonance of the member y = q that v89 treats by a regularisation. So the move of this addendum does not carry over to (†) as it stands; whether a regularised version does, I have not examined.

*From `docs/addendum-v115.md`, notation; text unchanged.*

Notation of v113, v114: p = Q^{1/2}, Q = e(x); w_s = p^{s(s+1)/2}/(p²; p²)_s; ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k the second solution of Lemma P95; G′(ε) = Σ_{s≥0} w_s·ℱ̃(εp^{−s}) for ε = ±1; G(ε) = Σ_{r,s≥0} ε^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r(p²; p²)_s), with S₊ = G(1), S₋ = −G(−1) the two series in Q of the correction of v111, and G(ε) = α_εℋ(ε) + β_εℋ(ε/p) + G′(ε) (Lemma P95 (iv)). New here: f(z) = Σ_{n≥0} (p; p²)_n zⁿ; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(p²; p²)_s, which is ω(YQ^{1/4}; Q) of v111; a_n = ω₀(p^{n+1}). Cl₂ = Cl₂(π/3) = 1.0149416…, the volume of the regular ideal tetrahedron. For the growth: p = e(h/k)·e^{−t} with t = |t|·e^{−iα}, |α| < π/2, so α = 0 is the radius and |α| → π/2 is a ray tangent to the unit circle.

*From `docs/addendum-v115.md`, §1–§3; text unchanged.*

### [v115 §1] Lemma P96

**Lemma P96 (proved).** Three forms of the second solution and of the double sums. Let |p| < 1 and f(z) = Σ_{n≥0} (p; p²)_n zⁿ for |z| < 1.

- (i) (1 − z)·f(z) = 1 − pz·f(p²z), and f(z) = (p; p²)∞·Σ_{j≥0} p^j/((p²; p²)_j(1 − zp^{2j})).
- (ii) ℱ̃(y) = −(1 − p)·y^{−1}·f(−p/y) = (1 − p)·Σ_{n≥1} (−1)ⁿp^{n−1}(p; p²)_{n−1}·y^{−n} for |y| > |p|.
- (iii) G′(ε) = (1 − p)·Σ_{n,s≥0} (−ε)^{n+1}·p^{n+sn+s(s+3)/2}·(p; p²)_n/(p²; p²)_s.
- (iv) G′(ε) = (1 − p)·Σ_{n≥0} (−ε)^{n+1}·pⁿ·(p; p²)_n·a_n with a_n = ω₀(p^{n+1}), and a_n = a_{n+2} + p^{n+2}·a_{n+1}, a_n → 1.
- (v) G′(ε) = −ε·(1 − p)·(p; p²)∞·Σ_{s,j≥0} p^{s(s+3)/2+j}/((p²; p²)_s(p²; p²)_j(1 + εp^{s+2j+1})).

Proof. (i) (p; p²)_{n+1} = (p; p²)_n·(1 − p^{2n+1}) gives f(z) = 1 + z·f(z) − pz·f(p²z). For the second formula, (p; p²)_n = (p; p²)∞/(p^{2n+1}; p²)∞ = (p; p²)∞·Σ_j p^{(2n+1)j}/(p²; p²)_j by Euler's identity, and Σ_n zⁿp^{2nj} = 1/(1 − zp^{2j}); the double series converges absolutely for |z| < 1.

(ii) For |y| > |p| put u = −p/y, |u| < 1. By the q-binomial series, 1/(u; p²)_k = Σ_{m≥0} [k+m−1, m]·u^m with Gaussian binomial coefficients in base p². The double series over k ≥ 1, m ≥ 0 converges absolutely, so the terms with k + m = n can be collected: the coefficient of y^{−n} in ℱ̃(y) is

  −(1 − p)·Σ_{k=1}^{n} p^{k(k−1)}·(−p)^{n−k}·[n−1, k−1] = −(1 − p)·(−p)^{n−1}·Σ_{i=0}^{n−1} (−1)^i p^{i²}·[n−1, i] = −(1 − p)·(−p)^{n−1}·(p; p²)_{n−1},

with i = k − 1, since p^{i(i+1)}·(−p)^{−i} = (−1)^i p^{i²}, and by the q-binomial theorem Σ_i (−1)^i q^{i(i−1)/2}·[N, i]_q·X^i = (X; q)_N at q = p², X = p. This is the second expression, and the first is the same series written with f.

(iii) In G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}) the argument has modulus |p|^{−s} ≥ 1 > |p|, so (ii) applies with y^{−n} = εⁿp^{sn}. With n − 1 in place of n: w_s·p^{s(n+1)+n} = p^{n+sn+s(s+3)/2}/(p²; p²)_s. The double series converges absolutely.

(iv) Sum over s first: Σ_s p^{s(s+1)/2+s(n+1)}/(p²; p²)_s = ω₀(p^{n+1}). The recurrence: ω₀(Y) − ω₀(Yp²) = Σ_{s≥1} p^{s(s+1)/2}Y^s/(p²; p²)_{s−1} = pY·ω₀(Yp), at Y = p^{n+1}. This is the recurrence of Lemma P92 (i) of v111.

(v) Sum over n first: Σ_n (−ε)^{n+1}·p^{n(s+1)}·(p; p²)_n = −ε·f(−εp^{s+1}), and (i). ∎

Remarks.

- **Two values.** f(p) = ℱ(−1)/(1 − p) (proved: (ii) at y = −1 and ℱ̃(−1) = ℱ(−1), Lemma P95), which is Σ_j (−1)^j p^{j(3j+2)}(1 + p^{2j+1}), a false theta function, by Observation M21 (verified). And p·f(p²) = 1 − (p; p²)∞ (proved), by telescoping: (p; p²)_n·p^{2n+1} = (p; p²)_n − (p; p²)_{n+1}. With (i), every f(p^{s+1}), s ≥ 0, is a combination of 1 and one of these two with Laurent polynomials as coefficients. So for ε = −1 form (iii) is again a split of the kind of Lemma P94, with another remainder. It was not pursued.
- **What form (iv) shows.** G′(ε) is a sum over the values of ω at the points Q^{(2n+3)/4}, the same values that enter A_t of v113. They are not modular: the modular values of ω are at the powers of Q^{1/2} (Rogers' series z₀₀, …, z₁₁).

---

### [v115 §2] Observation M22

**Observation M22 (verified by direct summation; not proved).** The growth of G′(±1) and of S_± at roots of unity. Let p = e(h/k)·e^{−t}, t = |t|·e^{−iα}.

- (i) *Odd k, radial.* For h/k = 0/1, 1/3, 1/5, 2/5, 1/7, 2/7, 3/7, 1/9, 1/15 and ε = ±1: log|G′(ε)| = (π²/6)·x/(k²t) + b·log t + c with x = 0.2998 … 0.3001; b = 0.97, 1.02 at k = 1 (the factor 1 − p) and |b| ≤ 0.03 otherwise.
- (ii) *Odd k, tilted.* At h/k = 1/3 the slope v(α) = (6/π²)·k²·d log|G′|/d(1/|t|) is 0.2868, 0.2478, 0.1866, 0.1088, 0.0511, 0.0213 at α = 0.3, 0.6, 0.9, 1.2, 1.4, 1.5, against (3/10)·cos α = 0.2866, 0.2476, 0.1865, 0.1087, 0.0510, 0.0212. So the exponent is real.
- (iii) *Even k, radial.* For ε = −1: x = 1.0000 … 1.0004 and |b| ≤ 0.06 at h/k = 1/2, 1/4, 1/6, 1/8, 3/8, 1/10, 3/10, 1/12, 1/14, 3/14, 5/14, 1/16, 1/20, 1/28, 5/28. For ε = +1: x = 0.7143, b = −0.50 at 1/2, 1/4, 1/6, 1/8, 3/8, 1/10, 3/10, 1/12, 5/14, 1/16, 1/20, 5/28, the same numbers to four digits at all of these; at 1/14, 3/14, 1/28 the three-parameter fit fails (the slopes change sign).
- (iv) *Even k, tilted.* At h/k = 1/2, 1/4, 1/6 and for both ε: v(α) = 0.9666, 1.1501, 1.2160, 1.2309 at α = 0.9, 1.2, 1.4, 1.5, against (6/π²)·2Cl₂·sin α = 0.9666, 1.1502, 1.2161, 1.2309 (the last measured value is 1.2308 for ε = −1 at k = 2, 4). For ε = −1 and α = 0.3, 0.6: v = 0.955, 0.825 against cos α = 0.9553, 0.8253.
- (v) *The full series.* For G(1) = S₊ and G(−1) = −S₋, summed directly from the definition, at h/k = 1/2 and 1/4: v(α) = 0.9666, 1.1501, 1.2160 at α = 0.9, 1.2, 1.4, for both. At p → 1 radially the slope is 0.707 for G(1) and 0.285 for G(−1). On the radius at p = −1 the full series G(±1) do not grow at the rate of G′(±1): |t|·log|G(±1)| is between −0.1 and 0.12 for |t| = 0.05 … 0.2 (v121, `psi_star/v121/ray.py`; added 4 Dec 2026).

Remarks.

- **The even cusps (interpretation).** Near an even cusp there are two kinds of terms: one with a real exponent, (π²/6)·x_ε/(k²t), and a pair with the imaginary exponents ±2i·Cl₂/(k²t). On the radius the pair only oscillates. On a tilted ray one of the two grows like exp(2Cl₂·sin|α|/(k²|t|)) and wins for |α| above 0.68 (ε = −1). No real part of that exponent is visible: at α = 1.4 the measured 1.2160 leaves room for less than 0.001·(π²/6).
- **Where x₋ = 1 comes from (heuristic).** Not explained. For n → ∞ the terms of form (iv) tend to pⁿ·(p; p²)∞, and (p; p²)∞ has x = 1 at every even k; but the same term would be there for ε = +1, so this explains nothing (corrected 4 Dec 2026, after v116).
- **The numbers 3/10 and 5/7 (from memory).** ω₀ is a Nahm sum of rank one with A = 1/2 in the base Q; its effective central charge is 3/5, which is 3/10 in p. G(1) is a Nahm sum of rank two whose matrix is the inverse of the matrix (2, 2; 2, 4) of the Andrews–Gordon identities modulo 7; for inverse matrices the effective central charges add up to the rank, so G(1) has 2 − 4/7 = 10/7 in Q, which is 5/7 in p. The measured 0.707 (a two-point slope, without the correction for a power of t) fits. The same 0.7143 appears for G′(1) at the even cusps: it is the action at a stationary point on the cubic of the heptagon (v116 §2; corrected 4 Dec 2026).
- **In the variable x.** For even k = 2k′ the point is Q = e(h/k′)·e^{−2t} with Q^{1/2} on the branch that tends to a root of unity of even order. At k = 2: x − 1 = it/π, so arg(x − 1) = π/2 − α =: ε′ and the law (iv) reads |G′| ≈ exp(Cl₂·cos ε′/(2π|x − 1|)). Theorem 19 (a) of v28 is |ψ₁\*(e(x))| ≈ exp((Cl₂·cos ε − (π²/3)·sin ε)/(2π|x|)) on arg x = ε.

---

### [v115 §3] Corollary 11 and the growth of the coefficients

**Corollary 11 (a derivation here from Observation M22 and the Lemma of v28; the conclusion is proved in v121: Corollary 14 there, given Theorem 124).** The double sums and the series in Q are not mock modular. Suppose that the law of Observation M22 (iv), (v) holds: at p = −e^{−t}, on every ray with 0.9 ≤ |α| < π/2, |t|·log|F| → (Cl₂/2)·sin|α| for F = G′(1), G′(−1), G(1), G(−1). Then none of the four, as a function of x/2 (so that p is the nome), is a weakly holomorphic modular form, a mock modular form in the sense of the Lemma of v28 §1, a false or partial theta function, or a finite sum of products of these, for any weight, level and multiplier system. In particular none is a Hecke-type double sum over a cone with rational data, or an Appell–Lerch sum, divided by a modular form, nor a finite sum of such.

Derivation. The Lemma of v28 §1 says that every function of the classes named has modular growth at 0: |F| ≤ C·|X|^{−B}·exp(D·sin(arg X)/|X|) in every cone, with one D for all cones. The classes are mapped to themselves by SL₂(ℤ) (with a change of group and multiplier), and the bound for partial theta functions depends on the imaginary part only, so the same holds at every cusp; here at X = x/2 − 1/2, where arg X = π/2 − α and |X| = |t|/(2π). So |t|·log|F| ≤ 2πD·cos α + o(1) on the ray, which tends to 0 for |α| → π/2. The law gives (Cl₂/2)·sin|α| → Cl₂/2 > 0. ∎

Remarks.

- **What is assumed.** The law is measured at |α| ≤ 1.5 and |t| ≥ 0.005, to four digits. It is not proved, and the Corollary as derived here is not a theorem. Its conclusion for S₊, S₋, G′(1), G′(−1) has a proof in v121 that does not use Observation M22: the asymptotic formula on the single ray arg x = arctan ½ at p = −1 (Theorem 124 there; in the notation here α = 1.107), a lemma of Phragmén–Lindelöf type by which one ray and a bound on the radius are enough (Lemma P101), and Corollary 14. It rests on two inequalities for explicit functions that are verified on grids (added 4 Dec 2026). A proof would start from form (iii) or (v) of Lemma P96 by the method of v19, v20.
- **Consistency.** G − G′ = α_εℋ(ε) + β_εℋ(ε/p) is a theta quotient times a product, if Observation M21 holds, so G and G′ must have the same imaginary exponent. They do, and the two were summed from different formulas.
- **Series over cones with irrational data** are not excluded, as in v28.

**The screen of v114 explained (heuristic, with a check).** For an eta product M = Π (p^d; p^d)∞^{e_d} put f(k) = Σ_d e_d·gcd(d, k)²/d, so that log|M| = −(π²/6)·f(k)·cos α/(k²|t|) + … at the cusp h/k. A term exp(c/t) at a cusp gives coefficients of size exp(2·Re√(cn)) (circle method, not carried out). For M·G′ this is c = (π²/6)·(3/10 − f(k))/k² at odd k, which is harmless if f(k) ≥ 3/10, and c = (−(π²/6)·f(k) + 2i·Cl₂)/k² at even k, for which Re√c = √((|c| + Re c)/2) is positive whatever f(k) is. So for every eta product M the coefficients of M·G′ should grow like exp(κ√n) with some κ = κ(M) > 0, and the multiplier m of v114, which has f = 1/4 at odd k, is short by 1/20 there. The predicted rates against the measured slopes of log(max|c_n|) in √n, from blocks of 500 coefficients up to p⁴⁰⁰⁰ (the slope lies below the rate because of the power of n):

| M | predicted rate (k) | slope, G′(1) | slope, G′(−1) |
|---|---|---|---|
| 1 | 1.405 (1) | 1.306 | 1.270 |
| m = (p²; p²)³/((p; p)(p⁴; p⁴)) | 0.574 (1) | 0.516 | 0.514 |
| (p; p) | 0.696 (2) | 0.634 | 0.679 |
| (p; p)(p²; p²) | 0.448 (2) | 0.397 | 0.430 |
| (p; p)² | 0.537 (2) | 0.508 | 0.507 |
| (p; p)³ | 0.448 (2) | 0.423 | 0.404 |

The order of the six is reproduced, including that (p; p)² is worse than (p; p)(p²; p²). On the circle |p| = e^{−0.02} the largest values of (p; p)∞·G′(±1) are next to p = −1 and off the radius, at the angle 29/59 of the full turn.

*From `docs/addendum-v116.md`, notation; text unchanged.*

Notation of v115: p = Q^{1/2}; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(p²; p²)_s; a_n = ω₀(p^{n+1}), now for every n ∈ ℤ; G(ε), G′(ε) for ε = ±1, with S₊ = G(1), S₋ = −G(−1). Here always p = −p₀ with p₀ = e^{−t}, Re t > 0, t = |t|·e^{−iα}; Q = p₀² = e^{−T} with T = 2t. W(Y) = Σ_{s≥0} p₀^{s(s+1)/2}Y^s/(Q; Q)_s is ω₀ at the nome p₀, so W(Y) = ω(YQ^{1/4}; Q) with ω of v111. σ = ±1; x_σ = e^{−σiπ/3}; κ = 2^{1/2}·3^{−1/4} = 1.0745699…; Cl₂ = Cl₂(π/3).

*From `docs/addendum-v116.md`, §1–§4; text unchanged.*

### [v116 §1] Lemma P97

**Lemma P97 (proved).** Let p = −p₀ with 0 < |p₀| < 1.

- (i) For every n ∈ ℤ: a_n(−p₀) = ½·Σ_{σ=±1} (1 − σi(−1)ⁿ)·W(σi·p₀^{n+1}).
- (ii) G(ε) = Σ_{r≥0} ε^r·c_r·a_{−r−1} with c_r = p^{r²+r}/(p³; p²)_r, for every p with |p| < 1. At p = −p₀: c_r = p₀^{r²+r}/(−p₀³; Q)_r, which tends to 2^{−r} for p₀ → 1.

Proof. (i) a_n(p) = Σ_s p^{s(s+1)/2+s(n+1)}/(p²; p²)_s, and at p = −p₀ the sign of the s-th term is (−1)^{s(s+1)/2}·(−1)^{s(n+1)}. The sequence (−1)^{s(s+1)/2} = 1, −1, −1, 1, … has period 4 and equals ½·[(1 + i)·i^s + (1 − i)·(−i)^s]. So a_n = ½·Σ_σ (1 + σi)·W(σ(−1)^{n+1}·i·p₀^{n+1}); with σ′ = σ(−1)^{n+1} the coefficient is 1 − σ′i(−1)ⁿ.

(ii) G(ε) = Σ_s w_s·ℱ(εp^{−s}) with ℱ(y) = Σ_r y^r·c_r (v113). The exponent r² + r − rs + s(s+1)/2 is a positive definite form plus linear terms, so the double series converges absolutely, and Σ_s w_s·p^{−rs} = ω₀(p^{−r}) = a_{−r−1}. ∎

Remark (why the two sums differ at the beginning). For p₀ → 1 the coefficients of G′ are (p; p²)_n → 2ⁿ and those of G are c_r → 2^{−r}. With the blocks of §3, of modulus about 1 in n, the first terms of G form a convergent geometric series and those of G′ a divergent one.

---

### [v116 §2] The saddle points

**The blocks (derivation).** In W(σi·Q^c) = Σ_s Q^{s²/4}·(σi·Q^{c+1/4})^s/(Q; Q)_s put x = Q^s = e^ℓ. Then Q^{s²/4} = exp(−ℓ²/(4T)), (σi)^s = exp(−σ(iπ/2)ℓ/T), and 1/(Q; Q)_s = (T/2π)^{1/2}·(1 − x)^{−1/2}·exp((π²/6 − Li₂(x))/T)·(1 + O(T)). So the s-th term is (T/2π)^{1/2}·(1 − x)^{−1/2}·x^{c+1/4}·exp(Φ_σ(ℓ)/T) with Φ_σ as in §0. Φ_σ′ = −ℓ/2 − σiπ/2 + log(1 − x) vanishes where 1 − x = σi·x^{1/2}; squaring, x² − x + 1 = 0. At ℓ = −σiπ/3: Φ_σ = π²/36 − π²/6 + π²/6 − Li₂(e^{−σiπ/3}) = σi·Cl₂, and Φ_σ″ = −(1 + x)/(2(1 − x)). The Gaussian integral over s gives (2/(1 + x_σ))^{1/2}·x_σ^{c+1/4}·exp(σi·Cl₂/T), and (2/(1 + x_σ))^{1/2}·x_σ^{1/4} = 2^{1/2}·3^{−1/4} = κ. This is formula (a). The same 3^{−1/4} is the constant of Theorem 6 of v19.

**The sums (derivation).** Insert (a) into Lemma P97 (ii) with c = −r/2 and c_r → 2^{−r}: G(ε) ≈ (κ/2)·Σ_σ exp(σi·Cl₂/T)·Σ_r (ε/2)^r·(1 + σi(−1)^r)·e^{σiπr/6}, a geometric series with ratio of modulus ½, which gives 𝔄_ε^σ. For G′, with (p; p²)_n → 2ⁿ and 1 − p → 2, the same computation gives G′(ε) ≈ −ε·κ·Σ_σ exp(σi·Cl₂/T)·Σ_n (2ε)ⁿ·½(1 − σi(−1)ⁿ)·e^{−σiπ(n+1)/6}, a divergent geometric series. Summed as a rational function, the sum over n is ½·e^{−σiπ/6}·[1/(1 − 2εe^{−σiπ/6}) − σi/(1 + 2εe^{−σiπ/6})], and −εκ times this equals 𝔄_ε^σ identically. That it must: G − G′ is a theta quotient times a product (Lemma P95, Observation M21) and has no term with an imaginary exponent.

**The interior stationary points (derivation).** With x = Q^s, z = Qⁿ, the terms of form (iii) of Lemma P96 at p = −p₀ have the exponent V/T,

  V = π²/12 + Li₂(−z) − κ′iπ·log z − (log x)²/4 − σ(iπ/2)·log x − (log x)(log z)/2 + π²/6 − Li₂(x),

with κ′ ∈ {0, 1} for the two parities. Stationary in both variables: 1 − x = ±i(xz)^{1/2} and x^{1/2}(1 + z) = ±1. With y = x^{1/2} this is y⁴ − 3y² ± y + 1 = 0, which is (y ∓ 1)(y³ ± y² − 2y ∓ 1) = 0. The cubic has the roots ±2cos(2πk/7), k = 1, 2, 3. At y = 2cos(2π/7), x = y² = 1.55496, z = 1/y − 1 = −0.19806, on one branch of the logarithms, V = (5/14)·π²/6 (verified to 50 digits). On the other branches and at the other two roots the real parts are 3/14 and 13/14 of π²/6 modulo integers (a scan in the scratch work, not in the scripts). Which of them contribute at a given cusp is not derived; that there are three may be behind the dependence on h seen at k = 14, 28 in v115.

---

### [v116 §3] Observation M23

**Observation M23 (verified by direct summation; proved in part: (a) on the rays 1.107 ≤ |α| < π/2 by Theorem 122 of v118, Theorem 123 and Corollary 13 of v120, and (b), (c) on the ray α = 1.107 with o(1) in place of O(t) by Theorem 124 of v121; the rest is open).** Let p = −e^{−t}, t = r·e^{−iα}, T = 2t.

- (a) *Blocks.* For σ = ±1, c ∈ {−1, −½, 0, ½, 1}, α ∈ {0, 0.6, 1.2, 1.4, −1.2}: |W(σi·Q^c)/(κ·e^{−σiπc/3}·exp(σi·Cl₂/T)) − 1| is at most 0.0218, 0.0108, 0.0054 at r = 0.02, 0.01, 0.005; for c = 0 it is 0.0027, 0.0014, 0.0007. As an asymptotic statement for the decaying block (σ = sign α) this is claimed only for |α| < 1.468 (see §0 item 3 (a)). (Range corrected 4 Dec 2026; the numbers here are at |α| ≤ 1.4 and stand, and (b), (c) are not affected.)
- (b) *G′.* For ε = ±1 and α ∈ {0.9, 1.2, 1.4, 1.5, −1.2}, with σ = −sign α: |G′(ε)/(𝔄_ε^σ·(1 + p₀)/2·exp(σi·Cl₂/T)) − 1| = 0.0066, 0.0033, 0.0016 (ε = 1) and 0.0132, 0.0066, 0.0033 (ε = −1) at r = 0.01, 0.005, 0.0025, the same to two digits at all five angles.
- (c) *G.* For ε = ±1 and α ∈ {1.2, 1.4, 1.5, −1.2}: |G(ε)/(𝔄_ε^σ·exp(σi·Cl₂/T)) − 1| = 0.0086, 0.0043, 0.0021 (ε = 1) and 0.0130, 0.0064, 0.0032 (ε = −1) at the same r; at α = 1.5 only r = 0.01, 0.005 (the truncation of the direct double sum used in the script is not sufficient at r = 0.0025 there).

Remarks.

- **On the radius** both signs σ have modulus 1 and the blocks oscillate; (a) holds there as well. On a tilted ray the block with σ = −sign α grows like exp(Cl₂·sin|α|/(2|t|)) and the other decays at the same rate, as long as tan|α| < π²/Cl₂; beyond that angle the decaying block is governed by a dual term and not by (a) (v118; corrected 4 Dec 2026).
- **The factor (1 + p₀)/2 in (b)** is the factor 1 − p of G′; it is 1 + O(t).
- **Interpretation.** The tetrahedron enters through the one-dimensional series ω at imaginary argument, where the two solutions of its saddle-point equation are the sixth roots of unity. The Nahm sum R(w) = Σ wⁿq^{n²}/(q; q)_n of this project at w = −1 has the equation 1 − x′ = −x′², and x′ = 1 − x maps one to the other; the matrices are 2 and 1/2 (from memory: the duality of Nahm sums under inversion of the matrix). So the volume in S_± is the volume in ψ₁\*, seen from the dual side. No exact identity between the two families is known to me.

---

### [v116 §4] What a proof needs

1. **(R1) Formula (a) for c = 0, ½ and σ = ±1** (then for all c ∈ ½ℤ, by the recurrence of the a_n). Theorem 120 of v110 gives the route: for e^{−2πub} = σQ^c the integral ∫ Φ_b(y)e^{−πiy²/2+2πiuy} dy equals a prefactor times ω(Y)·Ẽ(Ỹ) + ω(−Y)·Õ(Ỹ) with Y = σi·Q^{c+1/4} and Ỹ of the order of Q̃^{1/4}, so that Ẽ → 1 and Õ → 0 exponentially in a cone. The term with Õ multiplies the other block; it is negligible as long as Cl₂·sin|α| < π²·cos α, that is |α| < 1.468, and beyond that two values of u give both blocks exactly, as in Lemma P92 (iv). The asymptotics of the integral is Laplace's method at the saddle of §2. This is the analogue of Theorem 6 of v19, with Φ_b in the numerator; the bounds of Lemma B of v19 are stated for 1/Φ_b and would have to be redone. Not carried out here. Done in v118 and v120: v118 carries out (R1) for the combination of the two blocks with dual series (Theorem 122), which gives a proved lower bound for the growing blocks (Corollary 12 of v118). v120 completes (R1): Observation M23 (a), with the range above, is a theorem for both blocks on the rays 1.107 ≤ |α| < π/2 (Theorems 122, 123 and Corollary 13; proved, given Theorem 120 of v110 and lemmas of v16, v19).
2. **(R2) The rest of the sum over r.** With (R1) and dominated convergence the first R terms of G(ε) = Σ_r ε^r c_r a_{−r−1} give 𝔄_ε^σ·exp(σi·Cl₂/T). The terms with r of the order of 1/|t| carry the real exponents of §2, and on a tilted ray they have to be bounded by exp(D·cos α/|t|). The bound by absolute values gives exp(D/(|t|·cos α)), which is useless near the tangent. A proof needs the two-dimensional saddle-point analysis, or an exact formula for G as a state integral with a kernel (the sum over r under the integral of Theorem 120, as in Theorem 121). I do not have either. Done in v121 on the ray arg x = arctan ½ (α = 1.107, σ = −1): Observation M23 (b), (c) holds there with o(1) in place of O(t) (Theorem 124; proved, given the results named there and two inequalities verified on grids). The two-dimensional analysis is not needed on that ray: the bulk is bounded by absolute values there. Near the tangent the bound by absolute values fails (Observation M25 of v121).
3. **For Corollary 11 itself** a weaker statement would do: a lower bound for |G| on a sequence of points on rays arbitrarily close to the tangent. It needs (R2) all the same. Answered in v121 by Lemma P101: one ray is enough.

*From `docs/addendum-v117.md`, notation; text unchanged.*

Notation of v115: q = p², |p| < 1; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(q; q)_s, with ω₀(Y) = ω₀(qY) + pY·ω₀(pY); f(z) = Σ_n (p; q)_n zⁿ; a_n = ω₀(p^{n+1}); G′(ε) of v114. New: Ω_m = ω₀(p^m), so Ω₀ = a_{−1} and Ω₁ = a₀.

*From `docs/addendum-v117.md`, §1–§3; text unchanged.*

### [v117 §1] Lemma P98

**Lemma P98 (proved).** After notes by another model.

- (i) For |Tp| < 1 and every Y, F(T, Y) = Σ_{n≥0} (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(q; q)_s·f(−Tp^{s+1}) converges, and G′(ε) = −ε(1 − p)·F(ε, p). It satisfies (A) and (B) of §0. If a power series Σ_n c_n(Y)Tⁿ satisfies (B), then c_n(Y) = (−1)ⁿpⁿ(p; q)_n·ω₀(pⁿY).
- (ii) Let F_m(T) = F(T, p^m). Then (C) F_m(T) = F_{m+2}(T) + p^{m+1}F_{m+1}(pT); (D) F₀(T) = Ω₀ − pT·F₁(T) + p²T·F₁(p²T); (E) F₁(T) = Ω₁ − pT·F₀(T) + p²T·F₁(pT) + p²T·F₀(p²T) − p³T·F₁(p³T); and the equation of §0 item 2, called (F). With a_n = X_n·a₀ + Y_n·a_{−1} (X₀ = 1, X_{−1} = 0, Y₀ = 0, Y_{−1} = 1, and the recurrence a_{n+2} = a_n − p^{n+2}a_{n+1} for both): F₁ = Ω₁·U + Ω₀·V with U = Σ (−T)ⁿpⁿ(p; q)_n X_n and V likewise with Y_n; if L denotes the left side of (F), L·U = 1 and L·V = (p² − p)T.
- (iii) (G) F(T, Y) = (p; q)∞·Σ_{s,j≥0} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j(1 + Tp^{s+2j+1})); (H) F(T, Y) = Σ_{r≥1} C_r(Y)/(1 + Tp^r) with C_r(Y) = (p; q)∞·Σ_{s+2j+1=r} p^{s(s+1)/2+j}Y^s/((q; q)_s(q; q)_j); (I) Σ_{r≥1} C_r(Y)u^{r−1} = (p; q)∞·ω₀(Yu)/(pu²; q)∞ for |u| < |p|^{−1/2}. The series (H) converges for every T that is not of the form −p^{−r}, so F is meromorphic in T with at most simple poles there, and ℋ(T, Y) = (−Tp; p)∞·F(T, Y) is entire in T and Y. It satisfies (J) ℋ(T, Y) = ℋ(T, qY) + pY(1 + Tp)·ℋ(pT, pY) and (K) ℋ(T, Y) = (−Tp; p)∞·ω₀(Y) − pT·ℋ(T, pY) + p²T(1 + Tp)(1 + Tp²)·ℋ(p²T, pY). Its Taylor coefficients are h_N(Y) = p^{N(N+1)/2}/(p; p)_N·Σ_{n=0}^{N} (p^{−N}; p)_n(p; q)_n pⁿ·ω₀(Ypⁿ).
- (iv) Let ω_e, ω_o be the even and odd parts of ω₀ and F_e, F_o the same sums with ω_e, ω_o. F_e has poles only at T = −p^{−r} with r odd and F_o only with r even; ℋ_e = (−pT; q)∞·F_e and ℋ_o = (−qT; q)∞·F_o are entire, ℋ = (−qT; q)∞·ℋ_e + (−pT; q)∞·ℋ_o, and

    ℋ_e(T, Y) = ℋ_e(T, qY) + pY(1 + pT)·ℋ_o(pT, pY),  ℋ_o(T, Y) = ℋ_o(T, qY) + pY·ℋ_e(pT, pY).

  Their Taylor coefficients are e_N(Y) = p^{N²}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n qⁿ·ω_e(Ypⁿ) and o_N(Y) = p^{N(N+1)}/(q; q)_N·Σ_{n=0}^{N} (q^{−N}; q)_n(p; q)_n pⁿ·ω_o(Ypⁿ), with e_N(Y) − e_N(qY) = p^{N+1}Y·[o_N(pY) + o_{N−1}(pY)] and o_N(Y) − o_N(qY) = p^{N+1}Y·e_N(pY).

Proof. (i) ω₀(Ypⁿ) → 1 and (p; q)_n is bounded, so the first series converges for |Tp| < 1; Σ_n (−T)ⁿpⁿ(p; q)_n p^{ns} = f(−Tp^{s+1}) gives the second, the double series being absolutely convergent. At Y = p, T = ε the first is form (iv) of Lemma P96. (A): the recurrence of ω₀ at Ypⁿ, and Σ_n (−T)ⁿpⁿ(p; q)_n·pYpⁿ·ω₀(Yp^{n+1}) = pY·F(pT, pY). (B) and uniqueness: comparing coefficients of Tⁿ, (B) says c₀ = ω₀(Y) and c_n(Y) = −p(1 − p^{2n−1})·c_{n−1}(pY) for n ≥ 1.

(ii) (C) is (A) at Y = p^m. (D) and (E) are (B) at Y = 1 and Y = p, with F₂(T) = F₀(T) − p·F₁(pT) from (C) in (E). Inserting (D) at T and at p²T into (E) and collecting gives (F). The X_n, Y_n are polynomials in p, so U, V are power series in T with coefficients in ℤ[p], and F₁ = Ω₁U + Ω₀V termwise. The coefficient of Tⁿ in L·g is g_n plus a combination of g_{n−1}, g_{n−2}, so a power series solution of L·g = r is unique. The derivation of (F) uses only the recurrence of the sequence Ω_m, so (F) holds with any solution of that recurrence in its place; for the solutions (X_n) and (Y_n) it reads L·U = 1 and L·V = (p² − p)T. (Both are also verified directly.)

(iii) (G): Lemma P96 (i), f(z) = (p; q)∞·Σ_j p^j/((q; q)_j(1 − zp^{2j})), at z = −Tp^{s+1}. (H): collect r = s + 2j + 1. (I): the sum over s and j factorises, Σ_j (pu²)^j/(q; q)_j = 1/(pu²; q)∞. By (I), |C_r(Y)| ≤ c·ρ^r for every ρ > |p|^{1/2}, locally uniformly in Y, so (H) converges locally uniformly away from the points −p^{−r} and defines the meromorphic continuation; the product (−Tp; p)∞ = Π_{r≥1} (1 + Tp^r) cancels the poles. (J), (K): (A), (B) times (−Tp; p)∞, with (−Tp; p)∞ = (1 + Tp)·(−Tp²; p)∞. Coefficients: Euler's expansion (−Tp; p)∞ = Σ_j p^{j(j+1)/2}T^j/(p; p)_j and p^{(N−n)(N−n+1)/2}/(p; p)_{N−n} = (−1)ⁿ(p^{−N}; p)_n·p^{N(N+1)/2}/(p; p)_N.

(iv) In (G) the terms with s even have r odd and those with s odd have r even. (−pT; q)∞ = (1 + pT)·(−p³T; q)∞ and (−qT; q)∞ at pT is (−p³T; q)∞, which gives the factor 1 + pT in the first equation and 1 in the second, from the two parity parts of (A). Coefficients as in (iii), with (−pT; q)∞ = Σ p^{j²}T^j/(q; q)_j and (−qT; q)∞ = Σ p^{j(j+1)}T^j/(q; q)_j. ∎

---

### [v117 §2] Assessment

- **What is gained (interpretation).** G′(±1) are two values of one function of T that satisfies a linear q-difference equation with polynomial coefficients. Everything that is not polynomial in p enters through the two numbers Ω₀ = ω₀(1), Ω₁ = ω₀(p). At p = −e^{−t} these are, by Lemma P97 of v116, combinations of ω at the imaginary arguments ±i and ±i·p₀, the carriers of the exponent ±i·Cl₂(π/3). U(±1) and V(±1) are series with integer coefficients in p. They grow with the real exponent of (p; p²)∞ and with the tetrahedron at once (Observation M24 of v119), so the two terms of F₁ = Ω₁U + Ω₀V cancel to leading order, and the split is not a way to step (R2) of v116 §4 (corrected 4 Dec 2026).
- **The poles (interpretation).** For p → −1 the poles T = −p^{−r} approach T = +1 for odd r and T = −1 for even r, from outside the unit circle. So the two points at which G′(±1) are taken are limits of poles, G′(1) of those of F_e and G′(−1) of those of F_o. For fixed n the Taylor coefficients (−1)ⁿpⁿ(p; q)_n·a_n grow like 2ⁿ as p → −1, which is the divergent series of v116 §2; the function itself is analytic for |T| < 1/|p|.
- **The resemblance to 𝔉(z, y; q).** 𝔉(z) = 1 + zq·𝔉(zq) − yzq·𝔉(zq²) (v18): order two in z, one inhomogeneous term. (F) has order four and two inhomogeneous terms; the homogeneous equation (E − 1)(E − p)L, E the shift T → pT, has order six. So if F₁ is the third order analogue, its frame has six entries where that of 𝔉 has three. The weights p^{N(N+1)}/(q; q)_N in o_N, which one note compares with the weights of the dual series 𝒲, are the coefficients of the product (−qT; q)∞ that was multiplied in; any series would show them. What is shared with 𝒲 is the factor (p; q)_n and the kind of equation, no more.
- **What the notes do not contain** and would be the test of the hypothesis of a family: a transformation of F(T, Y) under x → −1/x, that is, a state integral whose residues are the terms of (G) or (H).

---

### [v117 §3] One correction to the notes

The Taylor coefficient h₂ is p³/((1 − p)(1 − p²))·ω₀(Y) − p²·ω₀(pY) + p²(1 − p)(1 − p³)·ω₀(p²Y). The note has −p²(1 − p)·ω₀(pY) for the middle term. The general formula for h_N in the same note is correct. Nothing else was found.

*From `docs/addendum-v118.md`, notation; text unchanged.*

Notation. Im x > 0, ε = arg x, τ = tan ε; t = −2πix, so 1/t = i·e^{−iε}/|t|; b = √x, b² = it/(2π), b⁻² = −2πi/t; Q = e(x) = e^{−t}, Q̃ = e(−1/x) = e^{−4π²/t}. This t is the t of v16, v19 and the T of v116 (there p = −e^{−t} with another t; here p = −p₀, p₀ = e^{−t/2}). ω(Y; q) = Σ_{s≥0} q^{s²/4}Y^s/(q; q)_s with even and odd parts E, O; ω₀(Y) = Σ_s p^{s(s+1)/2}Y^s/(p²; p²)_s; W(Y) = ω(YQ^{1/4}; Q), which is ω₀ at the nome p₀. For real c: A_c = W(i·Q^c), B_c = W(−i·Q^c); Ỹ_c = −i·e^{2πic}·Q̃^{1/4}; Ẽ, Õ are E, O at the nome Q̃; M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c). For integers n: A_n, B_n, m_n are A_c, B_c, M_c at c = (n + 1)/2, so A_n = W(i·p₀^{n+1}), B_n = W(−i·p₀^{n+1}). κ = 2^{1/2}·3^{−1/4}; Cl₂ = Cl₂(π/3). Φ_b, the integrand F(y) = Φ_b(y)e^{−πiy²/2+2πiuy} and the contours as in v110; w = 2πby; Λ = log Φ_b as in v16.

*From `docs/addendum-v118.md`, §1–§4; text unchanged.*

### [v118 §1] Lemma P99

**Lemma P99 (proved; (ii) given Theorem 120 of v110).**

- (i) For |p| < 1 and every Y: ω₀(Y)·ω₀(−pY) + ω₀(−Y)·ω₀(pY) = 2. In particular A_n·B_{n+1} + A_{n+1}·B_n = 2 for every integer n.
- (ii) For Im x > 0, real c and u = ct/(2πb), with the contours of Theorem 120: ∫ F(y) dy = e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c.
- (iii) With Ẽ₀ = Ẽ(i·Q̃^{1/4}) and Õ₀ = Õ(i·Q̃^{1/4}): m_n = A_n·Ẽ₀ + (−1)ⁿ·B_n·Õ₀, and m_n·B_{n+1} + m_{n+1}·B_n = 2·Ẽ₀.

Proof. (i) Let C(Y) be the left side. By ω₀(Y) = ω₀(p²Y) + pY·ω₀(pY) and the same at −Y: C(Y) = [ω₀(p²Y) + pY·ω₀(pY)]·ω₀(−pY) + [ω₀(−p²Y) − pY·ω₀(−pY)]·ω₀(pY) = ω₀(p²Y)·ω₀(−pY) + ω₀(−p²Y)·ω₀(pY) = C(pY). So C(Y) = C(pⁿY) → C(0) = 2. At the nome p₀ and Y = i·p₀^{n+1} this is the second statement.

(ii) Theorem 120: the integral is −ib·e^{−πic_b²/2+2πiuc_b}·((Q)∞/(Q̃)∞)·[E·Ẽ + E·Õ + O·Ẽ − O·Õ], with E, O at Y = i·Q^{1/4}e^{−2πub} and Ẽ, Õ at Ỹ = −i·Q̃^{1/4}e^{−2πu/b}. Here 2πub = ct, so Y = i·Q^{c+1/4}, and 2πu/b = ct·b⁻² = −2πic, so Ỹ = Ỹ_c. The bracket is E·(Ẽ + Õ) + O·(Ẽ − Õ) = ω(Y)·Ẽ + ω(−Y)·Õ = M_c, since E ± O = ω(±Y). The prefactor: c_b = i(b + 1/b)/2 gives −πic_b²/2 = πi(b² + 2 + b⁻²)/8 = −t/16 + iπ/4 + π²/(4t), and 2πiuc_b = −(ct/2)(1 + b⁻²) = −ct/2 + iπc. By the transformation of Dedekind's eta function (classical), (Q)∞/(Q̃)∞ = (2π/t)^{1/2}·e^{−π²/(6t)+t/24}, and (2π/t)^{1/2} = e^{iπ/4}/b. So −ib·e^{iπ/4}·e^{iπ/4}/b = 1 and the exponents add up to π²/(12t) + iπc − t(1/48 + c/2).

(iii) At c = (n + 1)/2, Ỹ_c = (−1)ⁿ·i·Q̃^{1/4}; Ẽ is even and Õ is odd. Then m_n·B_{n+1} + m_{n+1}·B_n = Ẽ₀·(A_n·B_{n+1} + A_{n+1}·B_n) + Õ₀·((−1)ⁿ + (−1)^{n+1})·B_n·B_{n+1} = 2·Ẽ₀ by (i). ∎

Remark. (i) is the Wronskian of the two solutions ω₀(Ypⁿ) and (−1)ⁿω₀(−Ypⁿ) of the recurrence of v111, Lemma P92 (i), for every Y; Lemma P92 (ii) is the case of the lattice points.

---

### [v118 §2] Theorem 122

**Theorem 122 (proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16 and Lemma L of v19).** Let c be real. For x → 0 with 0 < arg x ≤ arctan ½, uniformly in arg x,

  M_c = W(i·Q^c)·Ẽ(Ỹ_c) + W(−i·Q^c)·Õ(Ỹ_c) = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)).

By complex conjugation the same holds for π − arctan ½ ≤ arg x < π with i replaced by −i throughout.

Proof. By Lemma P99 (ii) it suffices to show ∫ F dy = κ·e^{2πic/3}·exp((π²/12 + i·Cl₂)/t)·(1 + O(|t|)).

*Step 1: the variable w.* With w = 2πby: e^{−πiy²/2} = e^{−w²/(4t)} and e^{2πiuy} = e^{cw}, so F dy = (2πb)⁻¹·E(w) dw with E(w) = Φ_b·e^{−w²/(4t)}·e^{cw}. Φ_b = N/D of v110 is the function of Lemma Φ of v16: it satisfies the same two functional equations, has no zero or pole in the strip of that Lemma, and tends to 1 for Re w → −∞ there. Its poles are at w = iπ(2n + 1) − t(m + ½), m, n ≥ 0; since −t = |t|·e^{i(π/2+ε)}, they all lie in {Re w < 0, Im w > π}. Put V(w) = −w²/4 − Li₂(−e^{w}), principal in the strip |Im w| < π. For Re w > 0 it continues as V(w) = w²/4 + π²/6 + Li₂(−e^{−w}), by the inversion formula of the dilogarithm, and this is analytic in the whole half-plane. V′ = −w/2 + log(1 + e^{w}), V″ = −½ + e^{w}/(1 + e^{w}). As in v19, |e^{V/t}| = exp(cos ε·H_τ(w)/|t|) with H_τ = −Im V + τ·Re V.

*Step 2: the saddle point.* At w\* = 2πi/3: 1 + e^{w\*} = e^{iπ/3} = e^{w\*/2}, so V′(w\*) = 0. V(w\*) = π²/9 − Li₂(e^{−iπ/3}) = π²/12 + i·Cl₂, and V″(w\*) = i√3/2.

*Step 3: the contour.* Let R₁ = 1/τ ≥ 2, Γ_h the line w = r + 2πi/3 for −∞ < r ≤ R₁, and Γ_v the half-line w = R₁ + iη, η ≥ 2π/3, upwards; Γ = Γ_h ∪ Γ_v. Take for the contour of Theorem 120 the left half of Γ_h followed by a ray from w\* at an angle θ ∈ (β, π/2), β = ε/2: in the plane of y this is C(y₀; π − β, θ − β), which is admissible because β < π/4, and all poles lie above it. Between that ray and the rest of Γ lies a region in Re w ≥ 0, which contains no pole, and on the arcs at infinity between the directions θ and π/2 the integrand tends to 0 by Lemma P90 (ii) of v110 (the arcs end on Γ_v, so they lie in Re w ≥ R₁ ≥ 2, while the poles have Re w < 0: in the plane of y they stay at distance at least 1/(π|b|) ≥ 1 from the poles). So ∫ F dy = (2πb)⁻¹·∫_Γ E dw.

*Step 4: the bounds for Φ_b.* (a) On Γ_h, by Lemma S of v16 with ε₁ = π/3 and K = 2: Φ_b = exp(−Li₂(−e^{w})/t)·(1 + O(|t|)) uniformly, for every Re w (the term of order t has the factor e^{w}/(1 + e^{w}), which is bounded on the line). So E = e^{cw}·e^{V/t}·(1 + O(|t|)) on all of Γ_h. (b) For Re w ≥ 2, Im w ≥ 0 and |x| ≤ ¼: |Φ_b(w)| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|. Indeed, let N ≥ 0 be the integer with Im(−w) + 2πN ∈ [−π, π) and w₀ = −w + 2πiN. The functional equation in the direction i/b (Lemma Φ), Φ_b(w + 2πi) = Φ_b(w)/(1 + ϖ⁻¹e^{w/x}) with ϖ = e^{−πi/x} = Q̃^{1/2}, applied N times gives Φ_b(−w) = Φ_b(w₀)·Π_{j=0}^{N−1} (1 + ϖ^{2N−2j−1}·e^{w₀/x}). Here |ϖ| ≤ 1 and |e^{w₀/x}| = exp((Re w₀·cos ε + Im w₀·sin ε)/|x|) ≤ exp(−cos ε·(2 − πτ)/|x|) ≤ e^{−1.5}, so the product has modulus at least (0.77)^N ≥ e^{−1−Im w}. By Lemma F at w₀ (Re w₀ ≤ 0, |Im w₀| ≤ π): |Φ_b(w₀)| ≥ e^{−C₁}·|exp(−Li₂(−e^{w₀})/t)|, and e^{w₀} = e^{−w}. The inversion relation Λ(w) + Λ(−w) = −t/24 + π²/(6t) + w²/(2t) gives (b). Hence |E| ≤ C·e^{C|w|}·|e^{V/t}| on Γ_v, with the continued V.

*Step 5: descent.* On Γ_h, d/dr of V(r + 2πi/3) is V′, and Im V′ = −π/3 + arg(1 + e^{r}e^{2πi/3}) = arctan(√3·tanh(r/2)) =: g(r), Re V′ = −r/2 + ½·ln(1 − e^{r} + e^{2r}) = ½·ln(2cosh r − 1) ≥ 0. So H_τ(r + 2πi/3) − H_τ(w\*) = −∫₀^r g + τ·∫₀^r ½ln(2cosh s − 1) ds. g is odd, increasing and concave on [0, ∞), with g(1) = 0.67499… > 0.6749; hence ∫₀^{|r|} g ≥ 0.3374·min(r², |r|) (for |r| ≤ 1 because g(s) ≥ g(1)·s there, for |r| ≥ 1 because ∫₀^{|r|} g ≥ g(1)/2 + g(1)(|r| − 1)). For r ≤ 0 the second integral is ≤ 0. For r ≥ 0 it is at most τr²/4, since 2cosh s − 1 ≤ e^{s}. For 0 ≤ r ≤ 1 and τ ≤ ½ this gives H_τ − H_τ(w\*) ≤ −0.2124·r². For 1 ≤ r ≤ R₁, where τr ≤ 1: ∫₀^r g ≥ 0.6749r − 0.3375, so H_τ − H_τ(w\*) ≤ −0.6749r + 0.3375 + r/4 ≤ −0.0874·r. On Γ_v: d/dη of H_τ(R₁ + iη) is −Re V′ − τ·Im V′, with Re V′ = R₁/2 + ln|1 + e^{−w}| ≥ 1 + ln(1 − e^{−2}) > 0.85 and Im V′ = η/2 + arg(1 + e^{−w}) ≥ π/3 − arcsin(e^{−2}) > 0. So H_τ decreases along Γ_v at a rate of at least 0.85, from a value ≤ H_τ(w\*) − 0.0874·R₁. Together, for 0 < τ ≤ ½: H_τ(w) − H_τ(w\*) ≤ −0.0874·min(ℓ², ℓ) on Γ, ℓ the length of Γ between w\* and w. This is (L1) of Lemma L, with constants that do not depend on τ.

*Step 6: Laplace's method.* Lemma L of v19 on Γ, with the straight piece Γ_h through w\*, direction d = 1; its hypothesis (L2) is Step 4. The integrand has the amplitude e^{cw}, which does not depend on t: in the proof of Lemma L, e^{c(w−w\*)} = 1 + c(w − w\*) + O(|w − w\*|²), the linear term is odd and its product with the cubic term of V is of the order of s⁴/|t|, so the result is multiplied by e^{cw\*}, with the same error. The estimate of the tail in that proof uses only (L1) and (L2) in the form above, so it is uniform in τ although Γ depends on τ. Hence ∫_Γ E dw = e^{cw\*}·(2πt/(−V″(w\*)))^{1/2}·e^{V(w\*)/t}·(1 + O(|t|)), the root with positive real part. 2πt/(−V″(w\*)) = (4π/√3)·it = (8π²/√3)·x, whose root is 2πκ·b. So ∫ F dy = κ·e^{2πic/3}·exp((π²/12 + i·Cl₂)/t)·(1 + O(|t|)). ∎

Remarks.

- **The other saddle point.** w = −2πi/3 is also stationary, with V = π²/12 − i·Cl₂ and the greater height +Cl₂ + τπ²/12. The contour of Theorem 120 does not pass through it for 0 < arg x < π/2: the integral with this parameter is the decaying one. As in v19 §4, the decaying integral is the one for which a horizontal line works.
- **The growing block.** B_c is the leading block of the integral with u = (ct − iπk)/(2πb) for odd k; then E has the factor e^{−iπkw/t}, the stationary points of V − iπkw are at w ≡ ±4πi/3 modulo 4πi, outside the strip, and for small ε the point 4πi/3 lies next to the first row of poles, which runs upwards from iπ. With the continuation of V to the right of the poles there is no stationary point at all. This is the resonant case and is not done here. Done in v120 (open item 1).
- **Uniformity in c** was not examined; c is fixed.

---

### [v118 §3] Corollary 12

**Corollary 12 (proved, given Theorem 122 and the Lemma of v28).** Let n be an integer.

- (i) For x → 0 with 0 < arg x ≤ arctan ½: max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)).
- (ii) At p = −p₀: |B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2. So the sum of the moduli of ω₀(±p^{n+1}), ω₀(±p^{n+2}) at p = −e^{−t/2} is at least (2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)).
- (iii) The four functions p ↦ ω₀(p^{n+1}), ω₀(−p^{n+1}), ω₀(p^{n+2}), ω₀(−p^{n+2}) on the unit disc do not all have modular growth at the cusp p = −1 (in the sense of v28 §1, in the variable X with p = e(X), at X = ½). So they are not all weakly holomorphic modular forms, mock modular forms in the sense of the Lemma of v28, false or partial theta functions, or finite sums of products of these.

Proof. (i) By Lemma P99 (iii), 2|Ẽ₀| ≤ |m_n|·|B_{n+1}| + |m_{n+1}|·|B_n| ≤ 2·max(|m_n|, |m_{n+1}|)·max(|B_n|, |B_{n+1}|). By Theorem 122, |m_n| = κ·exp(−Cl₂·cos ε/|t|)·(1 + O(|t|)), since Re(i/t) = −cos ε/|t|; and Ẽ₀ = 1 + O(|Q̃|^{3/2}).

(ii) At p = −p₀, as in Lemma P97: ω₀(Y) = ½·[(1 + i)·W(iY) + (1 − i)·W(−iY)] for every Y. With s = (−1)^{n+1} and Y = ±p^{n+1} = ±s·p₀^{n+1} this gives two equations for A_n, B_n, and B_n = [(1 + si)·ω₀(−p^{n+1}) − (1 − si)·ω₀(p^{n+1})]/(2si). The coefficients have modulus 1/√2.

(iii) The point is p = −e^{−t/2} = e(½ + x/2), so X − ½ = x/2. Modular growth at X = ½ means |f| ≤ C·|x|^{−B}·exp(2D·sin ε/|x|) = C·|x|^{−B}·exp(4πD·sin ε/|t|) in every cone, with one D. The proof of the Lemma of v28 applies at every rational cusp: for modular and mock modular forms with an element of SL₂(ℤ) that maps ∞ to the cusp in place of x → −1/x, and the bound for partial theta functions depends on Im X only. So the members of the classes named have modular growth at X = ½, and so have finite sums of products. If all four functions had it, then by (ii) so would B_n and B_{n+1}, with one D for all rays; on the ray arg x = ε with tan ε < Cl₂/(4πD) this contradicts (i). ∎

Remarks.

- **What this does not give.** Corollary 11 of v115 concerns G′(±1) and S_±. By Lemma P98, G′(ε) = −ε(1 − p)·[Ω₁·U(ε) + Ω₀·V(ε)] with Ω₀ = ω₀(1), Ω₁ = ω₀(p). Corollary 12 with n = −1 says that Ω₀, Ω₁, ω₀(−1), ω₀(−p) are not all of modular growth; it says nothing about the combination with U, V.
- **The constant.** Numerically max(|B_n|, |B_{n+1}|)·κ·exp(−Cl₂·cos ε/|t|) is 1.15, that is κ², in agreement with |B_n| ≈ κ·exp(Cl₂·cos ε/|t|) (Observation M23 of v116); the bound proves the lower half of this up to the factor κ².

---

### [v118 §4] A correction to v116

Observation M23 (a) of v116 says W(σi·Q^c) = κ·e^{−σiπc/3}·exp(σi·Cl₂/T)·(1 + O(t)) for both signs. In the notation here (T = t, and 0 < ε < π/2, which is α > 0 there): the sign σ = +1 is the decaying block A_c. By Theorem 122, A_c·Ẽ = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) − B_c·Õ(Ỹ_c), and |Õ(Ỹ_c)| is |Q̃|^{1/2} = exp(−2π²·sin ε/|t|) to leading order. With |B_c| of the size exp(Cl₂·cos ε/|t|), the second term is smaller than the first exactly when tan ε > Cl₂/π² = 0.1028, ε > 5.87° (α < 1.468 in v116). For smaller ε the decaying block is −B_c·Õ to leading order. Verified: at ε = 3° and |t| = 0.02 the quotient of A_c by the formula of M23 (a) is of the order of 10²¹, while M_c agrees with it to 0.14 per cent (c = 0) and 0.22 per cent (c = ½); at ε = 10°, 20°, 26° the two agree and |B_c·Õ|/|A_c·Ẽ| is below 2·10⁻⁸. For the growing block (σ = −1) the corresponding correction is A_c·Õ of the integral with odd k, which is exponentially small at every angle. The numbers recorded in v116 (ε ≥ 9.8°) stand.

*From `docs/addendum-v119.md`, notation; text unchanged.*

Notation of v117: q = p²; ω₀; a_n = ω₀(p^{n+1}) = X_n·a₀ + Y_n·a_{−1}; F(T, Y) = Σ_n (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ); F₁(T) = F(T, p) = Ω₁·U(T) + Ω₀·V(T) with Ω₀ = ω₀(1), Ω₁ = ω₀(p); L the operator of order four with L·U = 1, L·V = (p² − p)T; σ the shift T → pT. [N, m] is the Gaussian binomial coefficient in base q.

*From `docs/addendum-v119.md`, §1–§2; text unchanged.*

### [v119 §1] Lemma P100

**Lemma P100 (proved).** After a note by another model.

- (i) F(−T, −p) = Σ_n (−T)ⁿpⁿ(p; q)_n·ã_n with ã_n = (−1)ⁿω₀(−p^{n+1}), the second solution of the recurrence of the a_n. Hence F(T, p) = ω₀(p)·U + ω₀(1)·V and F(−T, −p) = ω₀(−p)·U − ω₀(−1)·V, and

    U(T) = ½·[ω₀(−1)·F(T, p) + ω₀(1)·F(−T, −p)],  V(T) = ½·[ω₀(−p)·F(T, p) − ω₀(p)·F(−T, −p)].

- (ii) For n ≥ 0: X_n = (−1)ⁿ·Σ_{m=0}^{⌊n/2⌋} p^{(n−2m)(n−2m+1)/2}·[n−m, m]. For n ≥ 1: Y_n = (−1)^{n−1}·Σ_{m=0}^{⌊(n−1)/2⌋} p^{(n−2m)(n−2m+1)/2−1}·[n−1−m, m]. Hence

    U(T) = Σ_{r,m≥0} T^{r+2m}·p^{r(r+3)/2+2m}·(p; q)_{r+2m}·[r+m, m],  V(T) = −Σ_{r,m≥0} T^{r+2m+1}·p^{r(r+5)/2+2m+1}·(p; q)_{r+2m+1}·[r+m, m].

- (iii) The generating functions X(z) = Σ_{n≥0} X_n zⁿ, Y(z) = Σ_{n≥0} Y_n zⁿ satisfy (1 − z²)·X(z) + pz·X(pz) = 1 and (1 − z²)·Y(z) + pz·Y(pz) = z, and U(T), V(T) are the constant terms in z of X(z)·f(−pT/z), Y(z)·f(−pT/z), for |pT| < |z| < 1.
- (iv) Write L = Σ_{k=0}^{4} a_k(T)·σ^k with a₀ = 1 − p²T², a₁ = −p²T, a₂ = p³(1 + p²)T², a₃ = p³T, a₄ = −p⁶T². The orders of vanishing at T = 0 are 0, 1, 2, 1, 2, so the lower Newton polygon has an edge of slope 1/3 from k = 0 to k = 3 and an edge of slope 1 from k = 3 to k = 4. With σh/h ∼ λ·T^{−1/3} the terms k = 0, 3 give 1 + p²λ³ = 0; with σh/h ∼ μ/T the terms k = 3, 4 give μ³ − μ⁴ = 0.

Proof. (i) ω₀(−Y) = ω₀(−p²Y) − pY·ω₀(−pY) at Y = p^{n+1}, times (−1)ⁿ, is the recurrence for ã_n. In F(−T, −p) the n-th term is Tⁿpⁿ(p; q)_n·ω₀(−p^{n+1}) = (−T)ⁿpⁿ(p; q)_n·ã_n. Both a and ã are combinations of the fundamental solutions: a_n = X_n·a₀ + Y_n·a_{−1}, ã_n = X_n·ã₀ + Y_n·ã_{−1}, with ã₀ = ω₀(−p), ã_{−1} = −ω₀(−1). Summing against (−T)ⁿpⁿ(p; q)_n gives the two equations. Their determinant is −ω₀(p)ω₀(−1) − ω₀(1)ω₀(−p) = −2 by Lemma P99 (i) at Y = 1.

(ii) Put x_n = (−1)ⁿX_n, so x_{n+2} = x_n + p^{n+2}·x_{n+1}, x₀ = 1, x₁ = p. Let T(k) = k(k + 1)/2 and x′_n = Σ_m p^{T(n−2m)}[n−m, m]. Shifting m by one in x′_n, x′_{n+2} − x′_n = Σ_m p^{T(n+2−2m)}·([n+2−m, m] − [n+1−m, m−1]) = Σ_m p^{T(n+2−2m)}·q^m·[n+1−m, m], by [N, m] = [N−1, m−1] + q^m[N−1, m]. Since T(n + 2 − 2m) + 2m = T(n + 1 − 2m) + n + 2, this is p^{n+2}·x′_{n+1}; and x′₀ = 1, x′₁ = p. For Y_n the same computation with [n−1−m, m], and the initial values 1, p² of (−1)^{n−1}Y_n at n = 1, 2. Inserting into U = Σ (−T)ⁿpⁿ(p; q)_n X_n with n = r + 2m, and into V with n = r + 2m + 1, gives the double sums.

(iii) The recurrence X_{n+2} = X_n − p^{n+2}X_{n+1}, summed against z^{n+2} over n ≥ 0, with X₀ = 1, X₁ = −p: X(z) − 1 + pz = z²X(z) − pz(X(pz) − 1). For Y the same with Y₀ = 0, Y₁ = 1. The constant term: f(−pT/z) = Σ_n (p; q)_n(−pT)ⁿz^{−n}.

(iv) Read off; in the first case σ³h/h ∼ λ³p^{−1}T^{−1}, in the second σ^k h/h ∼ μ^k p^{−k(k−1)/2}T^{−k}. ∎

---

### [v119 §2] Assessment

- **The identity ω₀(p^m)ω₀(−p^{m+1}) + ω₀(−p^m)ω₀(p^{m+1}) = 2 of the note** is Lemma P99 (i) of v118 at Y = p^m, by the same argument; the two were found independently on the same morning.
- **The proposed bridge to the tetrahedron is not supported.** The note observes that at p = −e^{−t} the roots of 1 + p²λ³ = 0 tend to the cube roots of −1, among them e^{±iπ/3}, whose dilogarithms differ by 2i·Cl₂(π/3). But λ³ = −p^{−2} has these limits for p → +1 as well, and at p → 1 the sums have no tetrahedron (v115: the exponent there is real). The slopes at T = 0 describe the formal solutions of L near T = 0 other than U and V; nothing connects them to the growth of U(±1), V(±1) in p.
- **What does see the saddle point (derivation).** The recurrence a_n = a_{n+2} + p^{n+2}a_{n+1}. At p = −p₀ its solutions are the blocks A_n = W(i·p₀^{n+1}) and (−1)ⁿB_n, which satisfy A_n = A_{n+2} + i·p₀^{n+2}·A_{n+1}; for p₀ → 1 the characteristic equation is λ² + iλ − 1 = 0 with the roots e^{−iπ/6}, e^{−5iπ/6}. Their squares are e^{∓iπ/3}, the saddle points of v116 and of Theorem 122, in agreement with A_c ∝ e^{−iπc/3} and B_c ∝ e^{iπc/3}. At p → +1 the equation is λ² + λ − 1 = 0, the golden ratio, and λ² = (3 − √5)/2 is the real saddle point of ω₀ there.
- **U and V are not the right objects for step (R2) (Observation M24).** I wrote in v117 §2 that U(±1), V(±1) "must carry the real exponents". They carry more: by Observation M24 they grow like the product of (p; p²)∞ and a growing block. So in F₁ = Ω₁U + Ω₀V both terms are of the size exp((π²/6·cos α + 2·2Cl₂·sin|α|)/(4|t|)), while F₁ is of the size exp(max(…)) of v115: the leading parts cancel. Formula (i) suggests how: in U the products of two growing blocks presumably cancel between ω₀(−1)·F(T, p) and ω₀(1)·F(−T, −p), as they do in Lemma P99 (iii); this was not worked out. A bound for the bulk of the sum has to be organised differently.
- **The constant-term formula of (iii)** has the poles z = ±p^{−j} of X, Y on one side and z = −Tp^{2j+1} of f on the other. Whether exchanging them leads to a transformation was not examined.

**Observation M24 (verified by direct summation; not proved).** At p = −e^{−t}, t = r·e^{−iα}, the slope (6/π²)·4·d log|·|/d(1/r) between r = 0.005 and 0.0075 is, for each of U(1), U(−1), V(1), V(−1): 1.5217, 1.5880, 1.5124, 1.3860 at α = 0.6, 0.9, 1.2, 1.4, against cos α + (6/π²)·2Cl₂·sin α = 1.5221, 1.5883, 1.5125, 1.3860. At α = 0 it is 0.945, 1.016, 1.000, 0.996.

*From `docs/addendum-v120.md`, notation; text unchanged.*

Notation of v118: Im x > 0, ε = arg x, τ = tan ε, t = −2πix, 1/t = i·e^{−iε}/|t|, b = √x, Q = e^{−t}, Q̃ = e^{−4π²/t}; A_c = W(i·Q^c), B_c = W(−i·Q^c); Ẽ, Õ the even and odd parts of ω(·; Q̃); Ỹ_c = −i·e^{2πic}·Q̃^{1/4}; M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c); κ = 2^{1/2}3^{−1/4}; Cl₂ = Cl₂(π/3); Φ_b, Λ = log Φ_b; V(v) = −v²/4 − Li₂(−e^{v}); H_τ = −Im V + τ·Re V; E₀(v) = Φ_b(v)·e^{−v²/(4t)}·e^{cv}, the integrand of Theorem 122 in the variable there called w. New: N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c); ξ(v)² = e^{−2πi(v+iπ)/t}; χ = 1/(1 + ξ²); v_± = ±2πi/3.

*From `docs/addendum-v120.md`, §1–§3; text unchanged.*

### [v120 §1] Theorem 123

**Theorem 123 (proved, given Theorem 120 of v110, Lemmas Φ, S, F of v16 and Lemmas B, L of v19).** Let c be real. For x → 0 with 0 < arg x ≤ arctan ½, uniformly in arg x,

  N_c = W(−i·Q^c)·Ẽ(Q̃^{1/2}Ỹ_c) + W(i·Q^c)·Õ(Q̃^{1/2}Ỹ_c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)).

Proof.

*Step 1: Theorem 120 with u = (ct + iπ)/(2πb).* Then 2πub = ct + iπ, so Y = −i·Q^{c+1/4}, and 2πu/b = −2πic + 2π²/t, so Ỹ = Q̃^{1/2}Ỹ_c; the bracket of Theorem 120 is ω(Y)·Ẽ + ω(−Y)·Õ = N_c. The prefactor is that of Lemma P99 (ii) times e^{−iπ/2−π²/t}, since 2πiuc_b = −(ct + iπ)(1 + b⁻²)/2. So ∫ F dy = −i·e^{iπc − 11π²/(12t) − t(1/48+c/2)}·N_c. In the variable w = 2πby the integrand is (2πb)⁻¹·Φ_b(w)·e^{−w²/(4t)}·e^{iπw/t}·e^{cw} dw.

*Step 2: the shift.* Put w = v + 2πi. By the functional equation of Lemma Φ, Φ_b(v + 2πi) = Φ_b(v)/(1 + ϖ⁻¹e^{v/x}), and ϖ⁻¹e^{v/x} = e^{2π²/t}·e^{−2πiv/t} = ξ(v)². The exponents add up to −v²/(4t) − π²/t + cv + 2πic. So

  ∫ F dy = (2πb)⁻¹·e^{2πic − π²/t}·∫ E₀(v)·χ(v) dv.

The singularities of E₀χ are the poles of Φ_b, in {Re v < 0, Im v > π}, and the poles of χ at v = −iπ − t(m + ½), m ≥ 0, which lie above the line Im v = −π (for m < 0 the zeros of Φ_b cancel those of 1 + ξ²). |ξ|² = exp(2π(Re v·cos ε + (Im v + π)·sin ε)/|t|), which is small to the left and large to the right.

*Step 3: the contour.* Let R₁ = 1/τ ≥ 2 and Λ the line Im v = −π from −∞ to R₁ − iπ, followed by the half-line Re v = R₁ upwards. In the variable w this is the line Im w = π and a vertical half-line; all poles are above it, and it is equivalent to a contour of Theorem 120 as in Step 3 of Theorem 122 (vertex at w = iπ). Split Λ at v = −iπ into Λ_L and Λ_R. On Λ_L write χ = 1 − ξ²/(1 + ξ²). Then ∫_Λ E₀χ = T₁ + T₂ + T₃ with

  T₁ = ∫_{Λ_L} E₀ dv,  T₂ = −∫_{Λ_L} E₀·ξ²/(1 + ξ²) dv,  T₃ = ∫_{Λ_R} E₀/(1 + ξ²) dv.

E₀ has no singularity in the closed strip |Im v| ≤ π and decays for Re v → −∞ there (|e^{−v²/(4t)}| does, since τ > 0). So by Cauchy's theorem T₁ = ∫_{L″} E₀ dv, where L″ is the line Im v = 2π/3 from −∞ to v₊, followed by the imaginary axis from v₊ down to −iπ.

*Step 4: bounds for Φ_b.* (a) Lemma S with ε₁ = π/6: Φ_b = exp(−Li₂(−e^{v})/t)·(1 + O(|t|)) for |Im v| ≤ 5π/6, every Re v. (b) On the closed strip |Im v| ≤ π, every Re v: |Φ_b(v)| ≤ C·|exp(−Li₂(−e^{v})/t)|. This is Lemma B (i) of v19 at −v, the inversion relation of Φ_b and Li₂(−e^{v}) + Li₂(−e^{−v}) = −π²/6 − v²/2. (c) For Re v ≥ 2, Im v ≥ 0: Step 4 (b) of Theorem 122. So |E₀| ≤ C·e^{C|v|}·|e^{V/t}| on L″, Λ_L and Λ_R, and E₀ = e^{cv}·e^{V/t}·(1 + O(|t|)) on L″ outside the last piece −π ≤ Im v ≤ −5π/6 of the axis.

*Step 5: T₁ by Laplace's method.* V′(v₋) = 0, V(v₋) = π²/9 − Li₂(e^{iπ/3}) = π²/12 − i·Cl₂, V″(v₋) = −i√3/2, H_τ(v₋) = Cl₂ + τπ²/12. On the imaginary axis, for −π ≤ η ≤ π: Li₂(−e^{iη}) = Li₂(e^{i(η+π)}) = −π²/12 + η²/4 + i·Cl₂(η + π), so V(iη) = π²/12 − i·Cl₂(π + η) and H_τ(iη) − H_τ(v₋) = Cl₂(π + η) − Cl₂(π/3). The derivative of Cl₂(θ) is −f(θ), f(θ) = ln(2 sin(θ/2)), concave on (0, 2π) with f(π/3) = f(5π/3) = 0, f(π) = ln 2, f′(π/3) = √3/2. Above its chords, f ≥ (3 ln 2/2π)(θ − π/3) on [π/3, π] and f ≥ 0 on [π, 5π/3]; below its tangent, f ≤ (√3/2)(θ − π/3) on (0, π/3]. Hence Cl₂(θ) − Cl₂(π/3) ≤ −0.0413·(θ − π/3)² on [0, 5π/3] (the chord on [π/3, π] gives ∫ f ≥ (3 ln 2/4π)(θ − π/3)² there, hence ∫_{π/3}^{θ} f ≥ (π/3)·ln 2 on [π, 5π/3], which is (3 ln 2/16π)(θ − π/3)² at the right end, and 3 ln 2/(16π) = 0.04137; the tangent gives the constant √3/4 on [0, π/3]). On the line Im v = 2π/3, r ≤ 0: H_τ ≤ H_τ(v₊) − 0.3374·min(r², |r|) by Step 5 of Theorem 122, and H_τ(v₊) = H_τ(v₋) − 2Cl₂. Together H_τ − H_τ(v₋) ≤ −0.04·min(ℓ², ℓ) on L″, ℓ the length of L″ between v₋ and v. Lemma L on L″, with the straight piece on the axis, direction d = −i, and the amplitude e^{cv} as in Step 6 of Theorem 122: T₁ = e^{cv₋}·(2πt/(−V″(v₋)))^{1/2}·e^{V(v₋)/t}·(1 + O(|t|)), the root whose quotient by −i has positive real part. 2πt/(−V″(v₋)) = −(8π²/√3)·x, so the root is −2πiκ·b:

  T₁ = −2πiκ·b·e^{−2πic/3}·exp((π²/12 − i·Cl₂)/t)·(1 + O(|t|)).

*Step 6: T₂ and T₃ are exponentially smaller.* On Λ_L, v = −iπ − s with s ≥ 0: Li₂(−e^{v}) = Li₂(e^{−s}) is real, V = π²/4 − s²/4 − Li₂(e^{−s}) − iπs/2, so H_τ = πs/2 + τ·(π²/4 − s²/4 − Li₂(e^{−s})) ≤ πs/2 + 1.81·τ (the bracket has its maximum, 1.81, where e^{−s/2} is the golden ratio minus 1). ξ² = exp(−2πs·e^{−iε}/|t|) has modulus e^{−2πs·cos ε/|t|}, and |1 + ξ²| ≥ 1 − e^{−π} wherever Re ξ² < 0, because then s ≥ |t|/(4 sin ε) and the modulus is at most e^{−(π/2)cot ε} ≤ e^{−π}. So the integrand of T₂ is at most C·e^{C s}·exp(cos ε·(1.81τ − (3π/2)s)/|t|), and 1.81τ ≤ H_τ(v₋) − 0.52 for τ ≤ ½. On the first piece of Λ_R, v = −iπ + s, 0 ≤ s ≤ R₁: by the continuation of V, V = (s² − π²)/4 − iπs/2 + π²/6 + Li₂(e^{−s}), H_τ = πs/2 + τ·(s²/4 − π²/12 + Li₂(e^{−s})) ≤ πs/2 + s/4 + τπ²/12, since τs ≤ 1; and |χ| ≤ 1.05·e^{−2πs·cos ε/|t|}: here ξ² = exp(2πs·e^{−iε}/|t|) is large, of modulus e^{2πs·cos ε/|t|}; where Re ξ² ≥ 0, |1 + ξ²| ≥ |ξ²|, and where Re ξ² < 0, s ≥ |t|/(4 sin ε), so |ξ²| ≥ e^{(π/2)cot ε} ≥ e^{π} and |1 + ξ²| ≥ (1 − e^{−π})·|ξ²|. So the exponent is at most cos ε·(τπ²/12 − 4.46·s)/|t|. On the vertical piece, v = R₁ + iη, η ≥ −π: |χ| ≤ 2·exp(−2π(R₁·cos ε + (η + π)·sin ε)/|t|), and the derivative of cos ε·H_τ − 2π(η + π)·sin ε in η is cos ε·(−Re V′ − τ·(Im V′ + 2π)) ≤ −0.85·cos ε, because Re V′ ≥ 0.85 and Im V′ ≥ −π/2 − arcsin(e^{−2}) (Step 5 of Theorem 122). So T₂, T₃ = O(exp(cos ε·(H_τ(v₋) − 0.52)/|t|)), which is O(e^{−0.46/|t|}) times |T₁|.

*Step 7.* N_c = i·e^{−iπc + 11π²/(12t) + t(1/48+c/2)}·(2πb)⁻¹·e^{2πic − π²/t}·(T₁ + T₂ + T₃) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|)). ∎

Remarks.

- **The kernel (interpretation).** χ = 1/(1 + e^{−2πi(v+iπ)/t}) is the kernel of the integrals J of v11, v12, of the type of the tanh kernel of Garoufalidis, Gu, Mariño and Wheeler quoted there. It equals 1 to the left of the line through −iπ in the direction of t and vanishes to the right of it, up to exponentially small terms. The integral with odd parameter is the integral of v118 cut off along that line, and what remains passes through the higher of the two saddle points. So the two blocks are the two saddle points of one function V, both on the imaginary axis, where Im V is a Clausen function with its maximum and minimum at v_∓ (the remark at the end of v19 §5 for the function V of ψ₁\*).
- **A contour between the rows** was the idea of v118 §6. In the variable v it is the right-hand part of a loop around the poles of χ; the loop itself is the series of B_c. The decomposition χ = 1 − ξ²/(1 + ξ²) on the left replaces it.

---

### [v120 §2] Corollary 13

**Corollary 13 (proved, given Theorems 122, 123; (iii) also given the Lemma of v28).** Let 0 < ε ≤ arctan ½ be fixed, x → 0 on the ray arg x = ε, c real and n an integer. Then (i), (ii), (iii) of §0 hold. The errors are uniform for ε₁ ≤ ε ≤ arctan ½, for every ε₁ > 0.

Proof. With Ỹ = Ỹ_c: M_c = A_c·Ẽ(Ỹ) + B_c·Õ(Ỹ) and N_c = B_c·Ẽ(Q̃^{1/2}Ỹ) + A_c·Õ(Q̃^{1/2}Ỹ). On the ray |Q̃| = exp(−4π²·sin ε/|t|) → 0, and Ẽ(Ỹ) = 1 + O(|Q̃|^{3/2}), Õ(Ỹ) = −i·e^{2πic}·Q̃^{1/2}·(1 + O(|Q̃|)), Ẽ(Q̃^{1/2}Ỹ) = 1 + O(|Q̃|^{5/2}), Õ(Q̃^{1/2}Ỹ) = O(|Q̃|). The determinant of the system is 1 + O(|Q̃|^{3/2}) (in fact exactly 1, by Lemma P102 (iv) of v121). Solving: B_c = N_c·(1 + O(|Q̃|^{3/2})) + M_c·O(|Q̃|), and |M_c| is exponentially smaller than |N_c| by Theorems 122, 123; this is (i). A_c = M_c·(1 + O(|Q̃|^{3/2})) − N_c·Õ(Ỹ)·(1 + O(|Q̃|^{3/2})), which is (ii). (iii): by the formula in the proof of Corollary 12 (ii), ω₀(±p^{n+1}) = ½·[(1 ± si)·A_n + (1 ∓ si)·B_n] with A_n, B_n at c = (n + 1)/2; by (i), (ii), |A_n/B_n| ≤ exp(−2Cl₂·cos ε/|t|)·(1 + o(1)) + 2|Q̃|^{1/2}, which is exponentially small. So |ω₀(±p^{n+1})| = 2^{−1/2}·κ·exp(Cl₂·cos ε/|t|)·(1 + O(|t|)) on every such ray, and modular growth at p = −1 would bound it by C·|x|^{−B}·exp(4πD·sin ε/|t|) with one D (proof of Corollary 12 (iii)); for tan ε < Cl₂/(4πD) this is a contradiction. ∎

Remarks.

- **The decaying block has two terms** of different origin: the saddle point v₊ and the growing block times the first odd term of the dual series. They are equal in size at tan ε = Cl₂/π² (ε = 5.87°), as found in v118 §4.
- **Uniformity up to the real axis fails for the single blocks,** as it must: for ε → 0 at fixed |t|, |Q̃| → 1. The combinations M_c, N_c are uniform.
- **In the notation of v116** (p = −e^{−t′}, T = 2t′ = t, α = π/2 − ε): this is Observation M23 (a) for 1.107 ≤ |α| < π/2, with the correction of v118 for the decaying block.

---

### [v120 §3] What remains

Corollary 11 of v115, for G′(±1) and S_±. The sums are G(ε) = Σ_r ε^r·c_r·a_{−r−1} and G′(ε) = (1 − p)·Σ_n (−ε)^{n+1}pⁿ(p; p²)_n·a_n, and a_n = ω₀(p^{n+1}) is now known for each fixed n. Missing is step (R2) of v116: control of the terms with |n| of the order of 1/|t|. Two things would do it: Theorem 123 uniformly in c up to that order (then the saddle point moves with c·t), or a bound for the sum of the remaining terms. By Observation M24 of v119 the split of Lemma P98 into U, V is not the way. For G the first terms form a convergent geometric series, which makes S_± the easier case. Carried out in v121 on the ray arg x = arctan ½ (Theorem 124), and that ray is enough for Corollary 11 of v115 (Lemma P101, Corollary 14 there).

*From `docs/addendum-v121.md`, notation; text unchanged.*

Notation of v118, v120: Im x > 0, ε = arg x, τ = tan ε, t = −2πix, 1/t = i·e^{−iε}/|t|, Q = e^{−t}, p₀ = e^{−t/2}, p = −p₀ = Q^{1/2}, Q̃ = e^{−4π²/t}; W = ω₀ at the nome p₀, A_c = W(i·Q^c), B_c = W(−i·Q^c), M_c, N_c the combinations of Theorems 122, 123; κ = 2^{1/2}3^{−1/4}; Cl₂ = Cl₂(π/3) = 1.01494. From v113–v116: c_r = p^{r²+r}/(p³; p²)_r, w_s = p^{s(s+1)/2}/(p²; p²)_s, a_n = ω₀(p^{n+1}), G(ε) = Σ_{r≥0} ε^r c_r a_{−r−1} (S₊ = G(1), S₋ = −G(−1)), G′(ε) = −ε(1 − p)·Σ_{n≥0} (−εp)ⁿ(p; p²)_n a_n, ℋ = ℱ − ℱ̃, α_ε, β_ε (Lemma P94); in these, ε = ±1 is the sign, not the angle. New: t̂ = t/|t| = sin ε − i·cos ε;

  g₁(b) = −∫₀^b log|1 − e^{−u t̂}| du,  g₂(a) = −∫₀^a log|1 + e^{−u t̂}| du,  Λ(a, b) = −(sin ε/2)·(a² − ab + b²/2) + g₂(a) + g₁(b);

𝔄_± = (κ/2)·[1/(1 ∓ ½e^{−iπ/6}) − i/(1 ± ½e^{−iπ/6})], the amplitude 𝔄_±^σ of v116 for σ = −1: 𝔄₊ = 0.85685 − 0.71368i, 𝔄₋ = 0.01404 − 0.72989i. The ray: ε₁ = arctan ½ = 26.565°, sin ε₁ = 5^{−1/2}, cos ε₁ = 2·5^{−1/2}, Cl₂·cos ε₁ = 0.90779.

*From `docs/addendum-v121.md`, §1–§6; text unchanged.*

### [v121 §1] The note

The note has four statements and a plan. In its notation p₀ = e^{−t}, t = ρ·e^{−iα} (that of v116); here p₀ = e^{−t/2} and α = π/2 − ε.

- **The ratio (correct).** c_{r+1}/c_r = p^{2r+2}/(1 − p^{2r+3}) by the definition, which is p₀^{2r+2}/(1 + p₀^{2r+3}) at p = −p₀.
- **The resonance (correct).** arg p₀^{2r+3} = (2r + 3)·|t|·cos ε/2. It reaches π at r\* ≈ π/(|t|·cos ε), where |1 + p₀^{2r+3}| = 1 − e^{−πτ}·(1 + O(|t|)), which tends to 0 with τ.
- **The bound (correct; used in §4).** |1 + z·e^{iθ}|² = (1 − z)² + 4z·cos²(θ/2) ≥ 4z·cos²(θ/2) for z > 0. With z = |p₀|^{2r+3} and |θ| ≤ π/2: |1 + p₀^{2r+3}| ≥ (2z)^{1/2}, so |c_{r+1}/c_r| ≤ |p₀|^{r+1/2}·2^{−1/2} ≤ 2^{−1/2}.
- **The warning (correct).** Theorem 123 is not uniform in c. §3 (ii) supplies upper bounds that are; asymptotics uniform in c are not needed.
- **The plan.** Three regions: fixed r, r up to a multiple of 1/|t| before the resonance, and the bulk. §4 follows it, with the split at r = 0.4/|t|. The note asks for a uniform bound of the bulk near the tangent as the first goal. By §6 there is none by absolute values near the tangent, and by Lemma P101 the tangent is not needed.
- **The sum over r under the integral (derivation; not pursued).** In the integrals of Theorems 122, 123 the parameter c = −r/2 enters through e^{cw}, so the sum over r would put ℱ(±ε·i·p₀^{1/2}e^{−w/2}) under the integral. On a horizontal line the r-th integral of the absolute value is of the size exp(r²|t|/(4·sin ε)), and |c_r| is of the size exp(−r²|t|·sin ε/2). So the interchange is not justified on the contours of those theorems for sin²ε < ½, which is the whole range here.

---

### [v121 §2] Lemma P101

Modular growth at the cusp p = −1 (v28 §1, as in Corollary 12 of v118): there is a D such that in every cone δ ≤ arg x ≤ π − δ, |f| ≤ C·|x|^{−B}·exp(4πD·sin ε/|t|) for small |x|, with C and B depending on δ.

**Lemma P101 (proved, given the theorem of Phragmén and Lindelöf).** Let f be holomorphic for Im x > 0, |x| < r₀, with modular growth, and let |f(x)| ≤ C·|x|^{−B}·exp(K/|t|) on the ray arg x = π/2. Then for every ε₁ ∈ (0, π/2):

  limsup_{x→0, arg x = ε₁} |t|·log|f(x)| ≤ K·sin ε₁.

Proof. Put ζ = 1/t, so ζ = |ζ|·e^{iφ} with φ = π/2 − ε, and fix ε₀ ∈ (0, ε₁), φ₀ = π/2 − ε₀. In the sector S = {|ζ| ≥ R₀, 0 ≤ φ ≤ φ₀}, of opening less than π/2, f is holomorphic and |f| ≤ C·|ζ|^{B}·e^{4π|D||ζ|}. On φ = 0: |f| ≤ C·|ζ|^{B}·e^{K|ζ|}. On φ = φ₀: |f| ≤ C·|ζ|^{B}·exp(4πD·sin ε₀·|ζ|). Let μ = (4πD − K)·tan ε₀ and g(ζ) = f·ζ^{−B}·exp(−(K − iμ)ζ). Then |exp(−(K − iμ)ζ)| = exp(−|ζ|·(K·cos φ + μ·sin φ)), which is e^{−K|ζ|} on φ = 0 and exp(−4πD·sin ε₀·|ζ|) on φ = φ₀, because cos φ₀ = sin ε₀ and sin φ₀ = cos ε₀. So g is bounded on the two rays and on the arc |ζ| = R₀, and |g| ≤ C·e^{C′|ζ|} in S. By the theorem of Phragmén and Lindelöf for a sector of opening less than π (**classical**; a function of order 1 that is bounded on the boundary is bounded inside), g is bounded in S. At φ = π/2 − ε₁ this gives |f| ≤ C·|ζ|^{B}·exp(|ζ|·(K·sin ε₁ + μ·cos ε₁)), so the limsup is at most K·sin ε₁ + (4πD − K)·tan ε₀·cos ε₁. Let ε₀ → 0. ∎

Remarks.

- **In words.** For a function of modular growth, the rate on a ray divided by sin ε cannot decrease towards the real axis. For Q̃^{−D} the rate is 4π²D·sin ε on every ray. A rate Cl₂·cos ε, divided by sin ε, grows towards the real axis.
- **What it replaces.** Theorem 19 of v28 and Corollaries 12, 13 use rays arbitrarily close to the real axis, because the constant D of a hypothetical modular form is not known. With a bound on the radius, which absolute values give, one ray at a moderate angle is enough.

---

### [v121 §3] Lemma P102

**Lemma P102 (proved; (ii) given the estimates in the proofs of Theorem 122 of v118 and Theorem 123 of v120).**

- (i) *Products.* On a fixed ray 0 < ε < π/2 there are C and ρ₀ such that for 0 < |t| ≤ ρ₀, every m with 0 ≤ m ≤ ∞ and σ ∈ {½, 1, 3/2}: the logarithm of |Π_{j=0}^{m−1} (1 − Q^{j+σ})| differs from −g₁(m|t|)/|t|, and that of |Π_{j=0}^{m−1} (1 + Q^{j+σ})| from −g₂(m|t|)/|t|, by at most C·log(1/|t|). Further g₁(∞) = (π²/6)·sin ε, g₂(∞) = −(π²/12)·sin ε, and g₁, g₂ ≤ π²/(6·sin ε).
- (ii) *The blocks at real c.* Let 0 < arg x ≤ arctan ½ and c real with −0.2/|t| ≤ c ≤ 0. Then |N_c| ≤ C·exp(Cl₂·cos ε/|t|) and |M_c| ≤ C·|t|^{−1/2}·exp((−Cl₂ + 0.0371)·cos ε/|t|), with C independent of c and x. On a fixed ray in this range, |A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|) for these c, and |a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|) for 0 ≤ r ≤ 0.4/|t|.
- (iii) *The radius.* For arg x = π/2 (p = −p₀ with 0 < p₀ < 1) and ε = ±1: |G(ε)| ≤ C·|t|^{−1}·e^{π²/(6|t|)} and |G′(ε)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}.
- (iv) *The system.* Ẽ(Y)·Ẽ(Q̃^{1/2}Y) − Õ(Y)·Õ(Q̃^{1/2}Y) = 1 for every Y. So A_c = Ẽ(Q̃^{1/2}Ỹ_c)·M_c − Õ(Ỹ_c)·N_c and B_c = Ẽ(Ỹ_c)·N_c − Õ(Q̃^{1/2}Ỹ_c)·M_c exactly.

Proof. (i) Q^{j+σ} = e^{−(j+σ)|t|·t̂}, so the logarithm of the first product is Σ_j f₁((j + σ)|t|) with f₁(u) = log|1 − e^{−u t̂}|. For a function f of bounded variation on an interval of length m·h, |h·Σ_{j<m} f(y + jh) − ∫_y^{y+mh} f| ≤ h·Var(f). Here |f₁′(u)| ≤ 1/|e^{u t̂} − 1|, which is at most 2/u for u ≤ 1 and at most e^{−u·sin ε}/(1 − e^{−sin ε}) for u ≥ 1; so the variation of f₁ on [|t|/2, ∞) is at most 2·log(2/|t|) + C. The integrals of |f₁| over [0, σ|t|] and over an interval of length σ|t| are O(|t|·log(1/|t|)). The same for f₂(u) = log|1 + e^{−u t̂}|, which is bounded with bounded variation on [0, ∞), because 1 + e^{−u t̂} does not vanish for u ≥ 0 and tends to 1. The integrands are real parts of derivatives: g₁(b) = −Re[(Li₂(e^{−b t̂}) − π²/6)/t̂] and g₂(a) = −Re[(Li₂(−e^{−a t̂}) + π²/12)/t̂]. With Re(1/t̂) = sin ε this gives g₁(∞) = (π²/6)·sin ε and g₂(∞) = −(π²/12)·sin ε. Finally −log|1 ∓ e^{−u t̂}| ≤ −log(1 − e^{−u·sin ε}), whose integral over [0, ∞) is π²/(6·sin ε).

(ii) Write c = −|c|. In Theorem 122, M_c = e^{−π²/(12t) − iπc + t(1/48+c/2)}·(2πb)⁻¹·∫_Γ E dw with E = Φ_b·e^{−w²/(4t)}·e^{cw}, and |e^{cw}| = e^{−|c|·Re w}. For Re w ≥ 0 this is at most 1, and Steps 4, 5 there give ∫ |E| ≤ C·exp(cos ε·H_τ(w\*)/|t|) over that part of Γ. On the left half of Γ_h, w = r + 2πi/3 with r ≤ 0: |E| ≤ 2·exp(cos ε·(H_τ(w\*) − 0.3374·min(r², |r|))/|t| + |c||r|), and |c| ≤ (cos ε/|t|)·0.2237 because cos ε ≥ 2·5^{−1/2}. Now 0.2237·|r| − 0.3374·r² ≤ 0.0371 and, for |r| ≥ 1, 0.2237·|r| − 0.3374·|r| = −0.1137·|r|. So ∫_Γ |E| ≤ C·exp(cos ε·(H_τ(w\*) + 0.0371)/|t|) with H_τ(w\*) = −Cl₂ + τπ²/12. The prefactor has modulus e^{−(π²/12)·sin ε/|t|}·e^{−|c|·Re t/2}·O(|t|^{−1/2}), and (π²/12)·sin ε = cos ε·τπ²/12. This is the bound for M_c.

In Theorem 123, N_c = i·e^{iπc − π²/(12t) + t(1/48+c/2)}·(2πb)⁻¹·(T₁ + T₂ + T₃), each T_j with the factor e^{cv} in the integrand. On the imaginary axis |e^{cv}| = 1, and Steps 4 (b) and 5 there give ∫ |E₀| ≤ C·|t|^{1/2}·exp(cos ε·H_τ(v₋)/|t|) over that part of L″, from H_τ − H_τ(v₋) ≤ −0.0413·ℓ². On the line Im v = 2π/3 of L″ the estimate of the last paragraph gives C·exp(cos ε·(H_τ(v₊) + 0.0371)/|t|), and H_τ(v₊) = H_τ(v₋) − 2Cl₂. The move of the contour from Λ_L to L″ is not affected, since the Gaussian factor dominates e^{|c||Re v|}. In T₂, v = −iπ − s and |e^{cv}| = e^{|c|s}: the exponent of Step 6 becomes cos ε·(1.81τ − (3π/2 − 0.2237)·s)/|t|. In T₃, Re v ≥ 0 and |e^{cv}| ≤ 1. So |T₁ + T₂ + T₃| ≤ C·|t|^{1/2}·exp(cos ε·(Cl₂ + τπ²/12)/|t|), and the prefactor is as before.

By (iv), and since Ẽ, Õ at arguments of modulus |Q̃|^{1/4}, |Q̃|^{3/4} are bounded on a ray: |A_c| + |B_c| ≤ C·(|M_c| + |N_c|). By Lemma P97 (i), a_{−r−1} = ½·[(1 + i(−1)^r)·A_c + (1 − i(−1)^r)·B_c] with c = −r/2, so |a_{−r−1}| ≤ (|A_c| + |B_c|)/√2.

(iii) At p = −p₀: |c_r| = p₀^{r²+r}/(−p₀³; Q)_r ≤ p₀^{r²+r} and |w_s| ≤ p₀^{s(s+1)/2}/(Q; Q)∞, so |G(ε)| ≤ (Q; Q)∞⁻¹·Σ_{r,s} p₀^{(r−s/2)²+s²/4} ≤ C·|t|⁻¹·(Q; Q)∞⁻¹, and −log (Q; Q)∞ = Σ_k k⁻¹·Q^k/(1 − Q^k) ≤ Σ_k 1/(k²|t|) = π²/(6|t|). For G′, by Lemma P96 of v115: |G′(ε)| ≤ 2·Σ_{n,s} p₀^{n+sn+s(s+3)/2}·(−p₀; Q)_n/(Q; Q)_s ≤ 2·(−p₀; Q)∞·Σ_s p₀^{s(s+3)/2}/((Q; Q)_s·(1 − p₀^{s+1})). Since log(1 + e^{−u}) decreases, log (−p₀; Q)∞ ≤ log 2 + |t|⁻¹·∫₀^∞ log(1 + e^{−u}) du = log 2 + π²/(12|t|). Since log(1 − e^{−u}) increases, −log (Q; Q)_s ≤ −|t|⁻¹·∫₀^{s|t|} log(1 − e^{−u}) du = (π²/6 − Li₂(e^{−b}))/|t| with b = s|t|, and p₀^{s²/2} = e^{−b²/(4|t|)}. The function h(b) = −b²/4 + π²/6 − Li₂(e^{−b}) is concave, with its maximum where e^{−b/2} = 1 − e^{−b}, that is e^{−b/2} = (√5 − 1)/2; there Li₂(e^{−b}) = π²/15 − b²/4 (**classical**: the value of the dilogarithm at (3 − √5)/2), so h ≤ π²/10. The remaining sum Σ_s p₀^{3s/2}/(1 − p₀^{s+1}) is O(|t|⁻²). π²/12 + π²/10 = 11π²/60.

(iv) Lemma P99 (i) of v118 in the variable Z = Y·q^{1/4}: ω(Z)·ω(−q^{1/2}Z) + ω(−Z)·ω(q^{1/2}Z) = 2 for every nome q. With ω = E + O in even and odd parts the left side is 2·[E(Z)·E(q^{1/2}Z) − O(Z)·O(q^{1/2}Z)]. At the nome Q̃ this is the determinant of the system M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c), N_c = B_c·Ẽ(Q̃^{1/2}Ỹ_c) + A_c·Õ(Q̃^{1/2}Ỹ_c). ∎

Remark. (iv) sharpens a step of Corollary 13 of v120, where the determinant was only estimated.

---

### [v121 §4] Theorem 124

Two inequalities at tan ε = ½, verified numerically (§7) and certified in v122 (see below):

- **(I)** Λ(a, b) ≤ 0.82 for all a ≥ 0.4, b ≥ 0. (On a grid of step 0.002 with a bound for the derivative on every cell: at most 0.8167; the largest value found is 0.8114 at (a, b) = (0.400, 1.128).)
- **(I′)** For all a ≥ 0: −(sin ε/2)·a² − g₁(a) + g₁(2a) ≤ 0.27 and −(sin ε/2)·a² − g₂(a) + g₁(2a) ≤ 1.6. (On a grid of step 0.001: 0.2585 and 1.4953.)

Both inequalities are certified in v122 (Lemma P103: interval enclosures at grid nodes and analytic bounds on the cells; a script by another model, checked): Λ ≤ 0.8168, and the two functions of (I′) are at most 0.2650 and 1.5116. So wherever (I), (I′) are called "verified on grids" in the labels of Theorem 124 and Corollary 14, this can be read as "Lemma P103 of v122" (added 4 Dec 2026).

**Theorem 124 (proved, given Corollary 13 of v120, Lemma P102, Lemma P95 of v114 and the inequalities (I), (I′), which are Lemma P103 of v122).** Let x → 0 on the ray arg x = arctan ½, and ε = ±1. Then

  G(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1))  and  G′(ε) = 𝔄_ε·exp(−i·Cl₂/t)·(1 + o(1)).

Both have the modulus |𝔄_ε|·exp(Cl₂·cos ε₁/|t|)·(1 + o(1)), with |𝔄₊| = 1.1151 and |𝔄₋| = 0.7300.

Proof. Write ρ = |t| and Z = exp(Cl₂·cos ε₁/ρ) = |exp(−i·Cl₂/t)|. Fix R ≥ 1 and split G(ε) = Σ_{r<R} + Σ_{R≤r≤0.4/ρ} + Σ_{r>0.4/ρ}.

*Step 1: the head.* For fixed r, c_r = p₀^{r²+r}/(−p₀³; Q)_r → 2^{−r}, and by Corollary 13 (iii) with n = −r − 1: a_{−r−1} = ω₀(p^{−r}) = ½·(1 − (−1)^r·i)·κ·e^{−iπr/6}·exp(−i·Cl₂/t)·(1 + O(ρ)). So Σ_{r<R} ε^r c_r a_{−r−1} = exp(−i·Cl₂/t)·(𝔄_{ε,R} + o(1)) with 𝔄_{ε,R} = (κ/2)·Σ_{r<R} (ε/2)^r·(1 − (−1)^r·i)·e^{−iπr/6}, and 𝔄_{ε,R} → 𝔄_ε for R → ∞, with |𝔄_ε − 𝔄_{ε,R}| ≤ 2κ·2^{−R}.

*Step 2: the middle.* For r ≤ 0.4/ρ and small ρ: (2r + 3)·ρ·cos ε₁/2 ≤ 0.4 + 1.5ρ < π/2, so by the bound of §1 (from the note) |c_r| ≤ 2^{−r/2}. By Lemma P102 (ii), |a_{−r−1}| ≤ C·Z. So |Σ_{R≤r≤0.4/ρ}| ≤ C·Z·2^{−R/2}/(1 − 2^{−1/2}), with C independent of R and ρ.

*Step 3: the bulk.* |c_r| = |p₀|^{r²+r}/|(−p₀³; Q)_r| and |a_{−r−1}| ≤ Σ_s |p₀|^{s(s+1)/2−rs}/|(Q; Q)_s|. By Lemma P102 (i) with a = rρ, b = sρ, and |p₀| = e^{−ρ·sin ε/2}: |c_r|·|w_s|·|p₀|^{−rs} ≤ ρ^{−C}·exp(Λ(a, b)/ρ). By (i) again g₁, g₂ ≤ π²/(6·sin ε), and the form a² − ab + b²/2 has the smaller eigenvalue λ₀ = (3 − √5)/4 = 0.19098…, so Λ(a, b) ≤ π²/(3·sin ε) − γ·(a² + b²) with γ = λ₀·sin ε/2. The pairs (r, s) with r > 0.4/ρ fall into two sets.

- *a ≤ 12.51 and b ≤ 12.51.* There are at most C/ρ² such pairs, and Λ ≤ 0.82 by (I). Their sum is at most ρ^{−C}·e^{0.82/ρ}.
- *a > 12.51 or b > 12.51.* Then n := r² + s² > 12.5²/ρ². For an integer n the number of pairs of non-negative integers with r² + s² = n is at most √n + 1 (one s for each r ≤ √n). So the sum of exp(Λ/ρ) over this set is at most e^{π²/(3·sin ε·ρ)}·Σ_{n>12.5²/ρ²} (√n + 1)·e^{−γρn} ≤ C·ρ⁻²·exp((π²/(3·sin ε) − γ·12.5²)/ρ). On the ray the exponent is π²/(3·sin ε₁) − γ·12.5² = 0.68370 < 0.684 (Lemma P103 (d) of v122 has the same number). So the sum over this set is at most ρ^{−C}·e^{0.684/ρ}. It is not bounded, and it need not be.

Together |Σ_{r>0.4/ρ}| ≤ ρ^{−C}·e^{0.82/ρ}, which is o(Z) because 0.82 < 0.9077 < Cl₂·cos ε₁.

*Step 4.* For every R: limsup_{ρ→0} |G(ε)·exp(i·Cl₂/t) − 𝔄_ε| ≤ 2κ·2^{−R} + C·2^{−R/2}. Hence the limit is 0.

*Step 5: G′.* By Lemma P95 (iv) of v114, G(ε) − G′(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p), an identity of power series in p whose terms are holomorphic in the unit disc. By Lemma P95 (iii): ℋ(1) = 2(1 − p)·(−q; q)∞²(q; q)∞/((p; q)∞(−p; q)∞), ℋ(1/p) = (1 − p)·(−p; q)∞²(q; q)∞/((p; q)∞(−q; q)∞), ℋ(−1) = 0, ℋ(−1/p) = (1 − p)·(p; q)∞, with q = p². At p = −p₀, by Lemma P102 (i) with m = ∞: |ℋ(1)| and |ℋ(−1/p)| are at most ρ^{−C}·exp((π²/12)·sin ε/ρ), and |ℋ(1/p)| ≤ ρ^{−C}·exp(−(2π²/3)·sin ε/ρ). The terms of α₊ and of β₋ have the moduli |p₀|^{l²+2l}·|(p₀; Q)_l|/|(Q; Q)_{2l}| and |p₀|^{l²+3l+1}·|(Q; Q)_l|/|(Q; Q)_{2l+1}|, at most ρ^{−C}·exp((−(sin ε/2)·a² − g₁(a) + g₁(2a))/ρ) with a = lρ; those of β₊ have |(−Q; Q)_l| in place of |(Q; Q)_l|, with g₂(a) in place of g₁(a). By (I′) the at most C/ρ terms with a ≤ 6 are at most ρ^{−C}·e^{0.27/ρ}, resp. ρ^{−C}·e^{1.6/ρ}. For a ≥ 6 the two exponents are at most −(sin ε/2)·a² + C₀ with a constant C₀, because g₁, g₂ are bounded; and Σ_{l≥L} e^{−cl²} ≤ e^{−cL²}/(1 − e^{−2cL}), with c = ρ·sin ε/2 and L = ⌈6/ρ⌉, shows that these terms, each of which carries the factor ρ^{−C} of Lemma P102 (i), add up to at most ρ^{−C}·exp((C₀ − 18·sin ε)/ρ), where C₀ − 18·sin ε₁ < −6.61 (Lemma P103 (e) of v122; −6.79 with the sharper bound given there). So α₊, β₋ are at most ρ^{−C}·e^{0.27/ρ} and β₊ is at most ρ^{−C}·e^{1.6/ρ}. With (π²/12)·sin ε₁ < 0.3679 and (2π²/3)·sin ε₁ > 2.942: |G(ε) − G′(ε)| ≤ ρ^{−C}·e^{0.64/ρ} = o(Z). ∎

Remarks.

- **Why the middle is easy.** On the imaginary axis, where the saddle point v₋ of Theorem 123 lies, e^{cv} has modulus 1 for real c. So the contour of Theorem 123 gives an upper bound with the exponent of the fixed saddle point for every real c, however large; only the line Im v = 2π/3, which is lower by 2Cl₂, limits c.
- **Why the bulk needs the ray.** The bound of Step 3 forgets all phases. At a = 0 the supremum of Λ over b is 1.0086 at this angle, above Cl₂·cos ε₁ = 0.90779…, because the integers s do not pass through the saddle point of the block; it falls below that value only from a ≈ 0.21 on. Steps 1, 2 cover that range with the phases kept.
- **The error.** Numerically the error is O(|t|) (§7). The proof gives o(1), since Corollary 13 is used for fixed r only.

---

### [v121 §5] Corollary 14

**Corollary 14 (proved, given Theorem 124, Lemma P101 and the Lemma of v28).** The functions p ↦ S₊ = G(1), S₋ = −G(−1), G′(1), G′(−1) on the unit disc do not have modular growth at the cusp p = −1. So none of them is a weakly holomorphic modular form, a mock modular form in the sense of the Lemma of v28, a false or partial theta function, or a finite sum of products of these, of any weight and level.

Proof. The series converge absolutely for |p| < 1 (Lemma P94 of v113, Lemma P96 of v115), so the four functions are holomorphic in x. On the radius, |G(ε)| ≤ C·|t|⁻¹·e^{K/|t|} with K = π²/6 and |G′(ε)| ≤ C·|t|⁻²·e^{K′/|t|} with K′ = 11π²/60 (Lemma P102 (iii)). If one of them had modular growth, then by Lemma P101 on the ray arg x = ε₁ = arctan ½ its rate limsup |t|·log|f| would be at most K·sin ε₁ < 0.7357, resp. K′·sin ε₁ < 0.8093. By Theorem 124 the rate is Cl₂·cos ε₁ > 0.9077, because 𝔄_± ≠ 0. The classes named have modular growth at every rational cusp (the Lemma of v28, as in Corollary 12 (iii) of v118). ∎

Remark (scope; added 4 Dec 2026 after the audit recorded in v126). "Mock modular form" here is what the Lemma of v28 covers: the holomorphic part of a harmonic weak Maass form whose shadow has coefficients of polynomial growth. Mock modular forms of higher depth, and other objects for which modular growth at the cusps has not been shown, are not excluded by this corollary.

Remarks.

- **The earlier derivation.** Corollary 11 of v115 stated this as a derivation from the measured law of Observation M22. Its conclusion is now proved from the single cusp p = −1 and a single ray, given the results named in Theorem 124 and the two inequalities. Observation M22 itself (the law at all cusps and in all directions) is not proved.
- **For the corrections of Theorem 121:** by Lemma P93 of v111, 𝒞₂ at the special points is S₊·X₁(Q̃) + i·Q̃^{−1/4}·S₋·χ(Q̃) up to a factor. The corollary says that the two series in Q in it are outside the classes named. It says nothing about the relation (†).

---

### [v121 §6] Observation M25

**Observation M25 (verified on grids of step 0.01; no proof of the table; on the ray arg x = arctan ½ the upper bound Λ ≤ 0.82 is certified in v122, Lemma P103 (I)).** The supremum of Λ(a, b) over a ≥ 0.4, b ≥ 0, against Cl₂·cos ε:

| arg x | sup over a ≥ 0.4 | at (a, b) | Cl₂·cos ε | (π²/6)·sin ε |
|---|---|---|---|---|
| 2° | 1.6228 | (4.12, 1.13) | 1.0143 | 0.0574 |
| 5° | 1.0696 | (4.00, 1.27) | 1.0111 | 0.1434 |
| 10° | 0.7692 | (0.40, 1.08) | 0.9995 | 0.2856 |
| 15° | 0.7829 | (0.40, 1.10) | 0.9804 | 0.4257 |
| 20° | 0.7958 | (0.40, 1.11) | 0.9537 | 0.5626 |
| 26.565° | 0.8114 | (0.40, 1.13) | 0.9078 | 0.7356 |
| 35° | 0.8290 | (0.40, 1.14) | 0.8314 | 0.9435 |

So the argument of §4, §5 works as it stands for 10° ≤ arg x ≤ arctan ½ (the bulk below the main term, and the main term above (π²/6)·sin ε), and the choice of the ray is not delicate. At 5° and 2° the largest terms of the double sum sit near a = 4π/3·(1/cos ε), b = π/3·(1/cos ε), where the product (−p₀³; Q)_r is smallest and the weight of ω largest: in the limit ε → 0 the supremum is 2Cl₂. There the sum is exponentially smaller than its largest terms, and a bound needs the phases.

Remark (the other order; `spiral.py`, verified at one point, and a derivation). With the sum over s outside, G(ε) = Σ_s w_s·ℱ(εp^{−s}) and G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}) (Lemmas P94, P95), the terms are smaller. At 5°, |t| = 0.03 and ε = 1 the terms of G′ have a single peak at s|t|·cos ε = π/3 for both parities of s, where ℱ̃(y) is (1 + p₀)/(1 + p₀ − y), the fixed point of its recurrence, to 2.4 per cent. For odd s the function ℱ̃(εp^{−s}) leaves the fixed point from s|t|·cos ε ≈ 1.2 on and is then about half of ℋ(εp^{−s}) in modulus, with terms below the peak. In the limit ε → 0 the profile of the terms w_s·ℋ(p^{−s}), s odd, has the supremum of Cl₂(θ) + Cl₂(π − θ/2), which is 1.4412 at θ = 1.5011, minus (2π²/3)·sin ε from ℋ(1/p). This is below Cl₂ only for sin ε > 0.0648, that is above 3.7°. So this order reaches closer to the tangent than the other, and not to it.

*From `docs/addendum-v122.md`, notation; text unchanged.*

Notation of v121 on the ray tan ε = ½: s = sin ε = 5^{−1/2}, z = t̂ = (1 − 2i)/√5, |z| = 1; g₁(b) = −∫₀^b log|1 − e^{−uz}| du, g₂(a) = −∫₀^a log|1 + e^{−uz}| du; Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b). New: J₁(a) = −(s/2)a² − g₁(a) + g₁(2a), J₂(a) = −(s/2)a² − g₂(a) + g₁(2a); D(u) = −log(1 − e^{−su}), D̄(u) = −log(su) + su/2, G(x) = ∫₀^x D̄ = x(1 − log(sx)) + sx²/4.

*From `docs/addendum-v122.md`, §1; text unchanged.*

### [v122 §1] Lemma P103

**Lemma P103 (proved, given the interval arithmetic of mpmath and IEEE extended precision; computer-assisted; after a script by another model).** On the ray tan ε = ½:

- (I) Λ(a, b) ≤ 0.82 for all a ≥ 0.4, b ≥ 0;
- (I′) J₁(a) ≤ 0.27 and J₂(a) ≤ 1.6 for all a ≥ 0.

Proof. The analytic part consists of (a) to (e); the computer evaluates finitely many expressions with rounding controlled (f).

*(a) Series for the nodes.* 1 − e^{−uz} = uz·e^{−uz/2}·sinh(uz/2)/(uz/2) and log(sinh w/w) = Σ_{n≥1} 2^{2n}B_{2n}w^{2n}/(2n·(2n)!) for |w| < π. With |z| = 1 and Re z = s, for 0 < b < 2π:

  g₁(b) = b(1 − log b) + sb²/4 − Re Σ_{n≥1} b·B_{2n}(zb)^{2n}/(2n·(2n)!·(2n+1)).

Likewise 1 + e^{−uz} = 2e^{−uz/2}cosh(uz/2), log cosh w = Σ 2^{2n}(2^{2n} − 1)B_{2n}w^{2n}/(2n·(2n)!) for |w| < π/2, and for 0 ≤ a < π:

  g₂(a) = −a·log 2 + sa²/4 − Re Σ_{n≥1} a·(4ⁿ − 1)·B_{2n}(za)^{2n}/(2n·(2n)!·(2n+1)).

Since |B_{2n}|/(2n)! = 2ζ(2n)/(2π)^{2n} ≤ (π²/3)/(2π)^{2n}, the terms after the N-th sum to at most (π²/6)·x·r^{2N+2}/((N+1)(2N+3)(1 − r²)), with r = b/(2π), resp. r = a/π. For all b, a > 0 also (v121, proof of Lemma P102 (i)) g₁(b) = (π²/6)s − Re[Li₂(e^{−bz})/z] and g₂(a) = −(π²/12)s − Re[Li₂(−e^{−az})/z], with the power series of Li₂; the terms after the N-th sum to at most r^{N+1}/((N+1)²(1 − r)), r = e^{−sx}. The script uses the first form for b ≤ 1 (14 terms) and a ≤ 3/2 (30 terms), the second beyond (85 and 70 terms).

*(b) Bounds for the derivatives.* For u > 0: |log|1 ∓ e^{−uz}|| ≤ D(u), because 1 − e^{−su} ≤ |1 ∓ e^{−uz}| ≤ 1 + e^{−su} ≤ 1/(1 − e^{−su}). D is decreasing. D ≤ D̄, because 1 − e^{−y} ≥ y·e^{−y/2} (that is, 2·sinh(y/2) ≥ y). So on an interval [u₀, u₀ + h] with u₀ > 0, −g₁′, g₁′, −g₂′, g₂′ are all at most D(u₀) ≤ D̄(u₀). Also g₁(x) ≤ G(x), G is increasing where D̄ > 0, −g₁(a) ≤ a·log 2, −g₂(a) ≤ a·log 2, and g₁, g₂ ≤ ∫₀^∞ D = π²/(6s).

*(c) The cells of (I).* On a cell [a₀, a₀ + h] × [b₀, b₀ + h] with a₀ ≥ 0.4, b₀ > 0: ∂_aΛ = −(s/2)(2a − b) + g₂′(a) ≤ −(s/2)(2a₀ − b₀ − h) + D̄(a₀) =: u_a and ∂_bΛ = −(s/2)(b − a) + g₁′(b) ≤ −(s/2)(b₀ − a₀ − h) + D̄(b₀) =: u_b, so Λ ≤ Λ(a₀, b₀) + h·max(u_a, 0) + h·max(u_b, 0) on the cell. For b₀ = 0: Λ(a, b) = Λ(a, 0) + (s/2)ab − (s/4)b² + g₁(b) ≤ Λ(a₀, 0) + h·max(u_a, 0) + (s/2)(a₀ + h)h + G(h).

*(d) Outside the square of (I).* The form a² − ab + b²/2 has the smaller eigenvalue (3 − √5)/4. If a > 12.51 or b > 12.51 then a² + b² > 12.5², and Λ ≤ π²/(3s) − (s/2)·((3 − √5)/4)·12.5² = 0.6837.

*(e) (I′).* J_i′(a) ≤ −sa + D(a) + 2D(2a) ≤ −s·a₀ + 3D̄(a₀) on [a₀, a₀ + h], a₀ > 0, for i = 1, 2, by (b). On the first cell [0, h]: J_i(a) ≤ a·log 2 + G(2a) ≤ h·log 2 + G(2h) ≤ 3G(h), the last because 3G(h) − G(2h) − h·log 2 = h(1 − log(sh) + log 2) − sh²/4 > 0. For a ≥ 6: |g_i(a) − g_i(∞)| ≤ Li₂(e^{−sa}) ≤ T := e^{−6s}/(s(1 − e^{−6s})) = 0.16402 (the bound of the script), so J₁(a) ≤ −(s/2)a² + 2T ≤ −18s + 2T = −7.7218 < −7.72 and J₂(a) ≤ −(s/2)a² + (π²/4)s + 2T ≤ −18s + (π²/4)s + 2T = −6.6183 < −6.61. Since Li₂(x) ≤ x/(1 − x) for 0 < x < 1, the smaller T\* := e^{−6s}/(1 − e^{−6s}) = 0.07336 serves as well and gives −7.9031 < −7.90 and −6.7996 < −6.79.

*(f) The computation.* The script encloses g₁, g₂ at the nodes by (a) in interval arithmetic with 40 digits (`mpmath.iv`), rounds the endpoints outwards to double precision by one further unit in the last place, and evaluates the cell bounds of (c), (e) in extended precision (64-bit mantissa), adding 10⁻⁸ to each. For (I): step 0.01 on [0.4, 12.51] × [0, 12.51]; 117 cells have a bound above 0.82, all inside [0.40, 0.44] × [0.92, 1.34]; on [0.4, 0.442] × [0.9, 1.352] with step 0.002 the largest bound is 0.81671763, at the cell of (0.4, 1.128). For (I′): step 0.005 on [0, 6.005]; for J₁, 45 cells have a bound above 0.27, all inside [0.15, 0.375]; with step 0.001 there the largest bound is 0.26495286; for J₂ the largest bound on the first grid is 1.51159922. Every cell of the first grids either has a bound below the threshold or lies in a refined region, and the script asserts both. ∎

Remark. What "proved" means here: the argument is complete given that `mpmath.iv` returns intervals that contain the true values of +, −, ·, /, exp, log, sqrt and π, and that the extended precision arithmetic of the machine is accurate to far better than the guard 10⁻⁸ (the quantities are below 300 in size and the unit roundoff is 10⁻¹⁹). The margins are 0.003, 0.005 and 0.09.

---

## Part 8. k = 3 and k = 4: the collapse, the matrix and the homogeneous parts (Theorems 125 to 152, Lemmas P107 to P154, Corollaries 15 to 31, Observations M26 to M38)

Theorem 125 and the equivalence with (★₃) are proved, and so is det 𝐙 = −1 (Theorem 126, from a proof by another model; it is part (a) of Observation M26). The theta formulas of Observation M26 (b) for Z_ℓ are Theorem 127 (v132, joint work with another model) with the Bailey pair of Theorem 128 (v133); those for ζ_ℓ are Theorem 129 (v134, joint work with another model). Part (c), the pairings, is Theorem 130 (v135, joint work with another model; given Lemma P82 and the q-Gauss sum). Part (d) of Observation M26 is Corollary 23 of v146 for every k. For k = 4 it was first proved term by term (Observation M27 of v136 with Theorems 131 to 136 of v137 to v141, joint work with another model through v140): the rule is a combination of four single sums over the lattice values with explicit weights, and the sixteen coefficient series are the characters of the minimal model M(5,9), with determinant Q⁻¹ (Observation M28 of v141, proved in v142: the coefficients are finitized characters of M(4,5), Theorem 137; the series follow by the Durfee rectangle identity, Theorem 138; the determinant by the Macdonald identity of type C₄, Theorem 139). For every k the terms of the rules for F₁ and F₃ are bilinear forms in finitized characters of M(k, k+1) at Q and at 1/Q (Observation M29 of v143, proved in v146: Theorem 143, by a bijection between paths in strips of k and k − 1 heights, which is the path transform of Foda and Welsh, arXiv:math/9811156, found again from the rule; before that Theorem 140 for k = 2 and for F₁ with k = 4), so that the coefficient matrix is that of the characters of M(k+1, 2k+1) for both, and the collapse is a theorem for every k and every component (Corollary 23). For all components of the vector and 2 ≤ k ≤ 8 one formula gives the negative coefficients, as power series to Q¹⁵⁰: that matrix times single sums over the lattice values weighted by the row r of the finitized characters at 1/Q (Observation M30 of v144). The terms of all these rules are summable for every k (Theorem 141 of v145); for k = 3 the collapse of Theorem 125 is this formula, with the characters of M(4,7) as coefficients (Theorem 142), and for k = 2 Rogers' series are the characters of M(3,5) (Corollary 22). The homogeneous parts for k = 3, 4, 5 are not theta series over (Q)∞ (Observation M31). The lattice values of k = 1 themselves: their dual sequence is (Q)∞ times a sum with an indefinite form, up to a turn of the exponents (Observation M32 of v147), and their generating function against the q-Hermite polynomials is a product times the even part of a series of Lambert type (Observation M34 of v148, found numerically; its part (a) is Theorem 144 of v149), which writes every lattice value as a double sum over a, b ≥ 0 (Corollary 24). With it the conjecture is proved for k = 2 (Theorem 145 of v150): the six single sums become double sums over a, b ≥ 0, the determinant of the collapse reduces their theta coefficients to signed powers of Q, and folding the quadrant along a = b gives the negative cone sums; this last step holds for every k (Lemma P134). For every k the conjecture is proved for F₁, A₃, F₃ (Theorem 146 and Corollary 27 of v151): the finitized characters paired with Θ give the numerator of the Weyl–Kac character of level k − 1 (Lemma P135), and the sum over the characters of M(k+1, 2k+1) is the product of two theta series (Lemma P136); no determinant is needed. The series B_α with their Laurent polynomials follow for every k (Theorem 147 of v152): at q = 1/Q multiplication by the weight ψ_r is multiplication by the character U_{r−1} up to the three-term relation, whose constants give the polynomial. The series A_α follow in the same way with the index of the q-Hermite polynomials raised, which is the adjoint of a divided difference (Theorem 148 of v153); so Observation M15 holds for every k (Corollary 28). [v125 §4] says what this means for k = 2.

*From `docs/addendum-v125.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.1: u_j the lattice values of k = 1; R_{k,ℓ} and R^{(3)}_{k,ℓ} the multiple sums that the rule of v101 gives for F₁(k, ℓ) and F₃(k, ℓ); 𝒩⁻_{(α,β)} the negative cone sums; a_κ, b_κ, c_κ the polynomials with u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; (x)ₙ = (x; Q)ₙ. New here: k = 3, 1 ≤ ℓ ≤ 3, χ₁ = 1 if ℓ > 1 and χ₂ = 1 if ℓ > 2 (else 0), χ = χ₁ + χ₂, δ = χ₂ − χ₁; r = Q^{1/2}; for X ∈ ℚ((r)), ⟨X⟩ is the sum of its terms with an even power of r (the part in integer powers of Q). The coefficient series, in ℤ[[r]] and ℤ[[Q]]:

  Z₁(r) = Σ_{t≥0} r^{2t²}(−r; Q)_t/(Q)_{2t},  Z₂(r) = r·Σ_{t≥1} r^{2t²−2t}(−r; Q)_t/(Q)_{2t−1},  Z₃(r) = r·Σ_{t≥0} r^{2t²+2t}(−r; Q)_t/(Q)_{2t};
  ζ₁ = Σ_{a≥0} Q^{a²+a}(−Q; Q)_a/(Q)_{2a+1},  ζ₂ = Σ_{a≥0} Q^{a²}(−Q; Q)_a/(Q)_{2a},  ζ₃ = Q·Σ_{a≥0} Q^{a²+2a}(−Q; Q)_a/(Q)_{2a+1}.

The lattice sums, in ℚ((r)) and ℚ((Q)):

  𝔘(r) = Σ_{i≥0} r^{i²−2i}(−r; Q)_i·u_{−2i}/(Q)_{2i},  𝔘° = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i·u_{−2i−1}/(Q)_{2i+1}   (α = 7);
  𝔙(r) = Σ_{i≥0} r^{i²−4i}(−r; Q)_i·u_{−2i−1}/(Q)_{2i},  𝔙° = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·u_{−2i}/(Q)_{2i−1}   (α = 1).

*From `docs/addendum-v125.md`, §1–§4; text unchanged.*

### [v125 §1] The collapse

**Theorem 125 (proved).** For ℓ = 1, 2, 3 the two formulas of §0 item 1 hold in ℚ[[Q]]. More precisely, R_{3,ℓ} = Σ_{κ≥0} h_κ·u_{−κ} and R^{(3)}_{3,ℓ} = Σ_{κ≥1} h′_κ·u_{−κ} with

  h_{2i} = (−1)^χ·⟨Z_ℓ(r)·r^{i²−2i}(−r; Q)_i⟩/(Q)_{2i},   h_{2i+1} = −(−1)^χ·ζ_ℓ·Q^{i(i−1)/2}(−Q; Q)_i/(Q)_{2i+1},
  h′_{2i+1} = (−1)^{χ+1}·⟨Z_ℓ(r)·r^{i²−4i−3}(−r; Q)_i⟩/(Q)_{2i},   h′_{2i} = (−1)^χ·ζ_ℓ·Q^{(i²−5i)/2}(−Q; Q)_{i−1}/(Q)_{2i−1}.

*Proof.* *Step 1: the coefficient of u_{−κ} for F₁.* By v101 §1 with k = 3, indices n₁ ≤ m, c₁ = 2n₁ + χ₁ and c = 2n₁ + 2m + χ:

  R_{3,ℓ} = Σ_{0≤n₁≤m} Q^{e₀}·[m − n₁ + c₁; c₁]·(1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},  e₀ = −(n₁² + n₁) − (m² + m) − (m − n₁)c₁ + mc.

Multiplying out, e₀ = n₁² + m² − n₁ − m + χ₁n₁ + χ₂m. Put κ = c − j, s = j, so [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), and M = n₁ + m, d = m − n₁. Then s + κ = 2M + χ, the binomial is [M + χ₁; d], and the conditions are: s, κ ≥ 0, s ≡ κ − χ mod 2, 0 ≤ d ≤ M, d ≡ M mod 2. With M² − Ms = ((κ − χ)² − s²)/4 the exponent is

  e₀ + s(s+1)/2 − ms = f(κ) + 3s²/8 + χs/4 + d(d−1)/2 + d·(1 − s + δ)/2,   f(κ) = κ²/8 − κ/2 + χ/2 − χ²/8.

So h_κ = ((−1)^{κ−χ}Q^{f(κ)}/(Q)_κ)·Σ_s (Q^{3s²/8+χs/4}/(Q)_s)·D(s, κ), where the sum is over s ≥ 0 with s ≡ κ − χ mod 2 and

  D(s, κ) = Σ_{d ≡ M (2)} Q^{d(d−1)/2}·z^d·[N; d],   z = Q^{(1−s+δ)/2},  N = M + χ₁.

(The condition d ≤ M is implied: for χ₁ = 1 the value d = M + 1 has the wrong parity.)

*Step 2: the sum over d.* By the q-binomial theorem, Σ_d Q^{d(d−1)/2}z^d[N; d] = (−z; Q)_N. Taking the part of one parity, D = ½[(−z; Q)_N + (−1)^M·(z; Q)_N].

*Step 3: the products split.* The exponents of Q in the factors of (∓z; Q)_N are (1 − s + δ)/2 + i, 0 ≤ i < N.

- If s − δ is even, put t = (s − δ)/2 ≥ 0. Then κ is even, κ = 2i, and N − t = i. The exponents are −t + ½, …, −½ and ½, …, i − ½, and with 1 ± Q^{−a} = ±Q^{−a}(1 ± Q^a):

    (∓z; Q)_N = (±1)^t·Q^{−t²/2}·(∓r; Q)_t·(∓r; Q)_i.

  Also M + t = s + i − χ₂, and (−1)^s = (−1)^χ here. So D = ½Q^{−t²/2}[(−r; Q)_t(−r; Q)_i + (−1)^{χ₁+i}(r; Q)_t(r; Q)_i].
- If s − δ is odd, put a = (s − δ − 1)/2 ≥ 0. Then κ is odd, κ = 2i + 1, and N − 1 − a = i. The exponents are −a, …, −1, then 0, then 1, …, i. So (z; Q)_N = 0, and (−z; Q)_N = 2Q^{−a(a+1)/2}(−Q; Q)_a(−Q; Q)_i. So D = Q^{−a(a+1)/2}(−Q; Q)_a(−Q; Q)_i.

In both cases the factor with index i depends on κ only and the other factor on s only.

*Step 4: the sums over s.* For even κ = 2i: f(2i) = (i² − 2i)/2 + c with c = χ/2 − χ²/8 = 0, 3/8, 1/2 for ℓ = 1, 2, 3, and

  Σ_{s≡χ (2)} Q^{3s²/8+χs/4−t²/2}(−r; Q)_t/(Q)_s = Q^{−c}·Z_ℓ(r):

for ℓ = 1 (s = 2t) the exponent is t²; for ℓ = 2 (s = 2t − 1, t ≥ 1) it is t² − t + 1/8; for ℓ = 3 (s = 2t) it is t² + t. So the first half of h_{2i}·(Q)_{2i}·(−1)^χ is ½Φ(r) with Φ(r) = Z_ℓ(r)·r^{i²−2i}(−r; Q)_i. The second half is the same expression with (r; Q) in place of (−r; Q) and the sign (−1)^{χ₁+i}. Now Φ(−r) = Z_ℓ(−r)·(−1)^i·r^{i²−2i}(r; Q)_i, and Z_ℓ(−r) is the series of Z_ℓ with (r; Q)_t in place of (−r; Q)_t, times (−1)^{χ₁} (the factor r in Z₂, Z₃). So the second half is ½Φ(−r), and h_{2i} = (−1)^χ·½[Φ(r) + Φ(−r)]/(Q)_{2i} = (−1)^χ⟨Φ⟩/(Q)_{2i}.

For odd κ = 2i + 1: (−1)^{κ−χ} = −(−1)^χ, f(2i+1) = i(i−1)/2 − 3/8 + c, and Σ_s Q^{3s²/8+χs/4−a(a+1)/2}(−Q; Q)_a/(Q)_s over s ≡ χ + 1 has the exponents a² + a + 3/8 (ℓ = 1, s = 2a + 1), a² (ℓ = 2, s = 2a), a² + 2a + 7/8 (ℓ = 3, s = 2a + 1). The constants add up to 0, 0, 1, and the sums are ζ_ℓ. This gives h_{2i+1}.

*Step 5: F₃.* By v101 §1 with b = 1: c₁ = 2n₁ + χ₁ − 1, c = 2n₁ + 2m + χ − 2, and R^{(3)}_{3,ℓ} = −Σ Q^{e₀′}[m − n₁ + c₁; c₁](1/(Q)_c)Σ_j (−1)ʲ[c; j]Q^{j(j−1)/2+(2−m)j−c−1}u_{j−c−1} with e₀′ = −n₁² − m² − (m − n₁)c₁ + mc = n₁² + m² + (χ₁ − 1)n₁ + (χ₂ − 1)m. Put κ = c + 1 − j ≥ 1, s = j; then s + κ = 2M + χ − 1, the binomial is [M + χ₁ − 1; d], and the exponent is f′(κ) + 3s²/8 + χs/4 + d(d−1)/2 + d(1 − s + δ)/2 with f′(κ) = κ²/8 − 5κ/4 + (1 − χ)(χ − 3)/8: the part in s and d is the same as for F₁. Steps 2 and 3 apply with N = M + χ₁ − 1; now N − t = (κ − 1)/2 in the first case (κ odd) and N − 1 − a = κ/2 − 1 in the second (κ even, κ ≥ 2), and M + t = s + i + 1 − χ₂. The sums over s are the same as in Step 4. The constants: f′(2i+1) = (i² − 4i)/2 − 9/8 + c″ with c″ = −3/8, 0, 1/8, and −9/8 + c″ − c = −3/2 for all three ℓ, which is the factor r⁻³; f′(2i) = (i² − 5i)/2 + c″, and c″ plus the constant of the odd sum is 0, 0, 1. The sign of the second half is (−1)^{χ₁+i+1}, which is that of Φ′(−r) for Φ′(r) = Z_ℓ(r)·r^{i²−4i−3}(−r; Q)_i. This gives h′_{2i+1} and h′_{2i}.

*Step 6: the order of summation.* In Step 1, d² − ds ≥ −s²/4 and |d| ≤ M, so the exponent is at least f(κ) + s²/4 − (s + κ)/2, which tends to infinity with κ + s; the binomials and 1/((Q)_s(Q)_κ) are power series and the u_{−κ} are power series. So every power of Q receives finitely many terms and the sum may be taken over κ first. The same holds for F₃. Summing h_κu_{−κ} and h′_κu_{−κ} over κ gives the two formulas of §0 item 1. ∎

*Remarks.*

1. **Comparison with k = 2.** There the coefficient of u_{−κ} was Q^{(κ−χ)(κ+χ−2)/4}/(Q)_κ times a sum over s that depends on the parity of κ only: one kernel for each parity, and the sums over s are Rogers' series. For k = 3 the kernel is Q^{κ²/8−κ/2}/(Q)_κ times (∓r; Q)_{κ/2} or (−Q; Q)_{(κ−1)/2}: two kernels for even κ, which are exchanged by r ↦ −r, and one for odd κ.
2. **The half-integral powers** cancel in every R: ⟨·⟩ is half the sum over the two signs of r.
3. **Other forms of the weights.** Since (Q)_{2i} = (r; Q)_i(−r; Q)_i(Q²; Q²)_i and (Q)_{2i+1} = (Q; Q²)_{i+1}(Q)_i(−Q; Q)_i: the weights of 𝔘 are r^{i²−2i}/((r; Q)_i(Q²; Q²)_i) and those of 𝔘° are Q^{i(i−1)/2}/((Q)_i(Q; Q²)_{i+1}).

---

### [v125 §2] Three sums and one matrix

**The matrix (proved).** Let Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} with Z_{ℓ,e}, Z_{ℓ,o} ∈ ℤ[[Q]], and 𝔘 = 𝔘_e + r·𝔘_o, 𝔙 = 𝔙_e + r·𝔙_o with Laurent series in Q. Then ⟨Z_ℓ𝔘⟩ = Z_{ℓ,e}𝔘_e + Q·Z_{ℓ,o}𝔘_o and ⟨r⁻³Z_ℓ𝔙⟩ = Q⁻¹(Z_{ℓ,e}𝔙_o + Z_{ℓ,o}𝔙_e), and Theorem 125 reads

  (R_{3,1}, −R_{3,2}, R_{3,3})ᵀ = 𝐙·(𝔘_e, Q·𝔘_o, −𝔘°)ᵀ,   (−R^{(3)}_{3,1}, R^{(3)}_{3,2}, −R^{(3)}_{3,3})ᵀ = 𝐙·(Q⁻¹𝔙_o, Q⁻¹𝔙_e, −𝔙°)ᵀ,   𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}.

The constant terms of 𝐙 are (1, 0, 1), (0, 1, 1), (0, 1, 0), with determinant −1. So det 𝐙 is a unit of ℤ[[Q]] and 𝐙 is invertible over ℤ[[Q]].

**The conjecture for k = 3 in single sums (proved equivalence).** Observation M11 for F₁(3, ℓ), ℓ = 1, 2, 3, says R_{3,ℓ} = −𝒩⁻_{(7,7−2ℓ)}. By the above, the three statements together are equivalent to

  (★₃)  (𝔘_e, Q·𝔘_o, −𝔘°)ᵀ = 𝐙⁻¹·(−𝒩⁻_{(7,5)}, +𝒩⁻_{(7,3)}, −𝒩⁻_{(7,1)})ᵀ:

three single sums over the lattice values of k = 1 on the left, the three negative cone sums of k = 3 with α = 7 on the right. For F₃ the same holds with the second vector above and the cone sums with α = 1 (R^{(3)}_{3,ℓ} = +𝒩⁻_{(1,7−2ℓ)}). With Observation M26 (a), 𝐙⁻¹ is minus the adjugate of 𝐙: its entries are, up to sign, the 2 × 2 minors of 𝐙.

**The middle components (by definition; verified to Q¹⁰⁰).** B₅ and B₃ are the series of F₁ with the factors ψ₂(qⁿ) = 1 + q⁻ⁿ and ψ₃(qⁿ) = q⁻²ⁿ + (1 + q⁻¹)q⁻ⁿ in the summand. At q = 1/Q a factor Q^{an} shifts the index of the lattice value by a. So

  rule(B₅(3, ℓ)) = Σ_κ h_κ·(u_{−κ} + u_{1−κ}),   rule(B₃(3, ℓ)) = Σ_κ h_κ·(u_{2−κ} + (1 + Q)·u_{1−κ}),

with the h_κ of Theorem 125 (u₁, u₂ by the three-term relation). These agree with Observation M15 to Q¹⁰⁰ for ℓ = 1, 2, 3 (`collapse3.py`, part 6). So all twelve components of k = 3 are governed by the same nine coefficient series. I did not bring these six into the form of single sums with weights of their own.

---

### [v125 §3] Observation M26

**Observation M26 (verified here; proved in v131 to v146: (a) is Theorem 126 of v131; (b) is Theorem 127 of v132 with Theorem 128 of v133 (first two columns) and Theorem 129 of v134 (third column); (c) is Theorem 130 of v135; (d) is Theorem 136 of v141 for k = 4 and Corollary 23 of v146 for every k).**

- (a) det 𝐙 = −1.
- (b) (Q)∞·Z₁(r) = Σ_{n∈ℤ} (−1)^{⌊n/2⌋}r^{n(7n−1)/2}, (Q)∞·Z₂(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n−5)/2}, (Q)∞·Z₃(r) = r·Σ_n (−1)^{⌊n/2⌋}r^{n(7n+3)/2}; (Q)∞·ζ₁ = Σ_n (−1)ⁿQ^{7n²+3n}, (Q)∞·ζ₂ = Σ_n (−1)ⁿQ^{7n²+n}, (Q)∞·ζ₃ = Q·Σ_n (−1)ⁿQ^{7n²+5n}.
- (c) Let N(ρ, σ) = Σ_{n∈ℤ} (r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ}), so that N(ρ, σ)/(r; r)∞ is, up to a power of r, the character χ_{ρ,σ} of M(5,9) at the nome r. With x_κ = a_κ or b_κ in place of u_{−κ}:

  | sum | κ | prefactor | with a_κ | with b_κ |
  |---|---|---|---|---|
  | 𝔘 | even | (−r; Q)∞/(Q)∞ | N(1,1) | r·N(3,1) |
  | 𝔘° | odd | (−Q; Q)∞/(Q)∞ | Q³·N(4,1) | N(2,1) |
  | 𝔙 | odd | (−r; Q)∞/(Q)∞ | r³·N(4,4) | N(2,4) |
  | 𝔙° | even | (−Q; Q)∞/(Q)∞ | N(1,4) | Q⁻¹·N(3,4) |

- (d) For k = 4, 5 (and k = 2, 3, where it is Theorems 111, 125): at Q = 1/7 and Q = −3/11 the matrix (h_κ(ℓ)), 1 ≤ ℓ ≤ k, of the coefficients of u_{−κ} in R_{k,ℓ} has rank ⌈k/2⌉ on the even κ ≤ 22 and rank ⌊k/2⌋ on the odd κ ≤ 21: the next singular value is below 10⁻⁴⁰ while the last nonzero one is above 0.8. On all κ the rank is k.

*Remarks.*

1. **(b) and the literature (from memory).** The three products for ζ_ℓ are Rogers' identities of modulus 14 (Slater's list, numbers 59 to 61), since (−Q; Q)_a/(Q)_{2a+1} = 1/((Q)_a(Q; Q²)_{a+1}). Z₁ and Z₃ are of the form Σ r^{2t²+…}/((r; r²)_t(r⁴; r⁴)_t), because (−r; Q)_t/(Q)_{2t} = 1/((r; r²)_t(r⁴; r⁴)_t). As infinite products in r all three have period 28: Z_ℓ(r) = r^{[ℓ>1]}·Π_{m≥1} (1 − r^m)^{−a_m} with a_m = −1 for m ≡ 14 mod 28, a_m = 1 for m mod 28 in {2, 3, 7, 8, 11, 12, 16, 17, 20, 21, 25, 26} (ℓ = 1), {1, 4, 7, 10, 12, 13, 15, 16, 18, 21, 24, 27} (ℓ = 2), {4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24} (ℓ = 3), and a_m = 0 otherwise (verified to Q¹⁰⁰, part 4 of the script). I expect them in Slater's list among the identities of modulus 28; not looked up.
2. **(c) against k = 2.** There the pairings were N(1,1), Q·N(3,1) (even κ) and Q⁴·N(4,1), N(2,1) (odd κ) for α = 5, numerators of characters of M(5,7) at the nome Q over (Q)∞ (Theorems 112, 115). For k = 3 and α = 7 the first indices are the same four, the second index is again (p − α)/2 with p = 2k + 3, and the model is M(5, p). The nome is r, and the prefactor is no longer 1/(Q)∞. Since (−r; Q)∞/(Q)∞ = (Q; Q²)∞/(r; r)∞, the even sums are (Q; Q²)∞ times characters of M(5,9) at the nome r.
3. **The homogeneous part of k = 3.** By Theorem 125 and (b), (c), for F₁(3, ℓ):

     (Q)∞²·𝒜\* = (−1)^χ·(⟨Θ_ℓ(r)·(−r; Q)∞·N(1,1)⟩ − θ_ℓ·(−Q; Q)∞·Q³·N(4,1)),  Θ_ℓ = (Q)∞Z_ℓ, θ_ℓ = (Q)∞ζ_ℓ,

   and the same for ℬ\* with r·N(3,1) and N(2,1). This is what v103 §0 item 5 saw: (Q)∞²𝒜\* has small coefficients and looks like a theta series in two variables. It is a difference of products of two theta series, times a product. So 𝒜\*, ℬ\* are modular functions for k = 3 as well (given (b), (c)).
4. **Proofs of (a), (b), (c) (added 5 Dec 2026).** (a) is Theorem 126 of v131: a Casoratian of three q-difference equations, without any theta identity. (b) is Theorems 127 and 128 of v132, v133 for Z_ℓ and Theorem 129 of v134 for ζ_ℓ (Bailey pairs and Lemma P107). (c) is Theorem 130 of v135, by the method of Theorems 112, 115 (the finite identities of Lemma P82) with six sums of q-Gauss type. (d) is numerical; for k = 4 it is sharpened by Observation M27 of v136.
5. **On (d).** A rank below k on a parity class is a statement: with k rows the rank on all κ is k. It says that each parity class has ⌈k/2⌉ or ⌊k/2⌋ kernels, which is what a difference equation of order k in the lattice variable with the exponents 0, 1, …, k − 1 at the origin would give. It does not give weights in closed form; any ⌈k/2⌉ independent rows can serve as kernels.

---

### [v125 §4] What this says

1. **About the question.** k = 3 does not depend on k = 2, and it is not simpler: it has three sums where k = 2 has two, a 3 × 3 matrix, and the nome Q^{1/2}. But nothing new had to be found. The step that collapses k = 2 collapses k = 3 after one application of the q-binomial theorem.
2. **About k = 2.** Until now the collapse, the determinant 1, the characters of a minimal model in the homogeneous part and the missing relation for the remainder were known in one case. They are now known in two, with the same shape: the model M(5, 2k+3) with the second index (2k + 3 − α)/2, a matrix of determinant ±1 whose entries are theta quotients, and single sums over the lattice values of k = 1 on one side of the conjecture. So these are features of the family and not of k = 2. For the proof of (†) this is a negative answer to "is there a way around": the relation that is missing for k = 2 is the first member of a family of relations of one kind, (★) and (★₃).
3. **What might help.** A proof that works for all k at once would have to explain (★), (★₃) uniformly. Two things in this addendum point at how the levels are tied together.
   - *The inner sums are finitized characters (interpretation; the fermionic forms from memory: Melzer, Berkovich).* For general k put c_i = Σ_{r≤i} (2n_r + χ_r), c₀ = 0. Then (proved, a computation; also checked on 2000 random tuples with k ≤ 7, part 7 of the script) e₀ = Σ_i (n_i² + (χ_i − 1)n_i) and the binomials of the rule are [(c_{i−1} + c_{i+1} + χ_i − χ_{i+1})/2; c_i], 1 ≤ i ≤ k − 2, with c_{k−1} = s + κ. A sum Σ Q^{quadratic form of type A}·Π_i [(c_{i−1} + c_{i+1})/2; c_i] over a chain of k − 2 variables with one end fixed is the fermionic form of a finitized character of the unitary minimal model M(k, k+1) of length s + κ. For k = 2 the chain is empty; for k = 3 it is the Ising model M(3,4), whose finitized characters are the two halves of a finite free-fermion product, and that is Step 2 of the proof. For k = 4 it is the tricritical Ising model, for which no product is available; Observation M26 (d) says that the collapse happens all the same.
   - *The lattice values of k = 1 enter linearly at every level,* through one functional Λ[x^κ] = u_{−κ} applied to kernels. (★) and (★₃) say that Λ of the kernels of level k is a combination of the negative cone sums of level k. A statement of this kind for a generating function of the kernels over all k is the form in which I would now look for a proof.
4. **Not examined.** The remainders 𝒞\* of k = 3; the transformation of the homogeneous part (the analogue of Theorem 119); the positive side.

*From `docs/addendum-v131.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125): |Q| < 1, r = Q^{1/2}; Z₁, Z₂, Z₃ and ζ₁, ζ₂, ζ₃; Z_ℓ = Z_{ℓ,e} + r·Z_{ℓ,o} with Z_{ℓ,e}, Z_{ℓ,o} power series in Q; 𝐙 = (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ)_{ℓ=1,2,3}. New:

  A_±(x) = Σ_{n≥0} Q^{n²}(∓r; Q)_n·xⁿ/(Q)_{2n},  E(x) = ½[A₊(x) + A₋(x)],  O(x) = [A₊(x) − A₋(x)]/(2r),
  C(x) = Σ_{n≥0} Q^{n²}(−Q; Q)_n·xⁿ/(Q)_{2n+1},  f_j = f(Qʲx) for f = E, O, C and j ∈ ℤ.

The coefficients of xⁿ in E, O, C are power series in Q divisible by Q^{n²−n}, so the three functions are entire in x, and so are the f_j.

*From `docs/addendum-v131.md`, §1–§3; text unchanged.*

### [v131 §1] The statement

**Theorem 126 (proved; after a proof by another model).** Let |Q| < 1.

- (i) For all x:

    (e1)  E(x) − O(Qx) − (1 + Qx)·E(Q²x) + O(Q³x) = 0,
    (e2)  Q·O(x) − E(Qx) − Q(1 + Qx)·O(Q²x) + E(Q³x) = 0,
    (e3)  C(x) − C(Qx) − Q(1 + x)·C(Q²x) + Q·C(Q³x) = 0.

- (ii) D(x) = −1 for all x ∈ ℂ.
- (iii) det 𝐙 = −1. Hence 𝐙⁻¹ = −adj 𝐙: the entries of the inverse are, up to sign, the 2 × 2 minors of 𝐙.

The statements hold as identities of formal power series in Q and x as well.

### [v131 §2] Proof

*Step 1: the equations.* Let a_n = Q^{n²}(−r; Q)_n/(Q)_{2n}, the coefficient of xⁿ in A₊. Then a_{n+1}/a_n = Q^{2n+1}(1 + rQⁿ)/((1 − Q^{2n+1})(1 − Q^{2n+2})), and 1 − Q^{2n+1} = (1 − rQⁿ)(1 + rQⁿ) because r² = Q. So

  (1 − rQ^{m−1})(1 − Q^{2m})·a_m = Q^{2m−1}·a_{m−1}  for m ≥ 0, with a₋₁ = 0

(for m = 0 the left side vanishes). Multiply by x^m and sum over m ≥ 0. Since Σ Q^{jm}a_m x^m = A₊(Qʲx) and r/Q = 1/r:

  A₊(x) − r⁻¹A₊(Qx) − A₊(Q²x) + r⁻¹A₊(Q³x) = Qx·A₊(Q²x).

A₋ satisfies the same with −r for r. Half the sum of the two equations is (e1); half their difference is r·O(x) − r⁻¹E(Qx) − (1 + Qx)·r·O(Q²x) + r⁻¹E(Q³x) = 0, and r times this is (e2). For C let c_n = Q^{n²}(−Q; Q)_n/(Q)_{2n+1}. Then c_{n+1}/c_n = Q^{2n+1}(1 + Q^{n+1})/((1 − Q^{2n+2})(1 − Q^{2n+3})) = Q^{2n+1}/((1 − Q^{n+1})(1 − Q^{2n+3})), so (1 − Q^m)(1 − Q^{2m+1})·c_m = Q^{2m−1}c_{m−1} for m ≥ 0 with c₋₁ = 0, and summing gives C(x) − C(Qx) − Q·C(Q²x) + Q·C(Q³x) = Qx·C(Q²x), which is (e3).

*Step 2: the matrix.* From the definitions of v125,

  Z₁ = A₊(1),  Z₂ = r·[A₊(1/Q) − A₊(Q)],  Z₃ = r·A₊(Q),

the second because 1/(Q)_{2t−1} = (1 − Q^{2t})/(Q)_{2t} (the term t = 0 drops out). With A₊ = E + r·O and r² = Q, the even and odd parts in r are

  Z₁: E(1), O(1);  Z₂: Q·[O(1/Q) − O(Q)], E(1/Q) − E(Q);  Z₃: Q·O(Q), E(Q).

For the third column, ζ₁ = C(Q) and ζ₃ = Q·C(Q²) by definition, and C(x) − Q·C(Q²x) = Σ Q^{n²}(−Q; Q)_n·xⁿ(1 − Q^{2n+1})/(Q)_{2n+1} = Σ Q^{n²}(−Q; Q)_n·xⁿ/(Q)_{2n}, so ζ₂ = C(1) − Q·C(Q²). Adding the third row of 𝐙 to the second gives the rows (E(1), O(1), C(Q)), (Q·O(1/Q), E(1/Q), C(1)), (Q·O(Q), E(Q), Q·C(Q²)). This is the matrix of D at x = 1. So det 𝐙 = D(1).

*Step 3: D(Qx) = D(x).* Multiply the second column of the matrix of D(x) by Q and take the factor Q out of its third row; the determinant is unchanged, and

  D(x) = det [ a ; b ; c ],  a = (E₀, Q·O₀, C₁),  b = (Q·O₋₁, Q·E₋₁, C₀),  c = (O₁, E₁, C₂).

D(Qx) is the determinant with the rows ρ₁ = (E₁, O₁, C₂), ρ₂ = (Q·O₀, E₀, C₁), ρ₃ = (Q·O₂, E₂, Q·C₃). Now (e1), (e2), (e3) at x/Q and (e3) at x give

  O₂ = −E₋₁ + O₀ + (1 + x)E₁,  E₂ = −Q·O₋₁ + E₀ + Q(1 + x)·O₁,  Q·C₃ = −C₀ + C₁ + Q(1 + x)·C₂,

that is, ρ₃ = Q(1 + x)·ρ₁ + ρ₂ − (Q·E₋₁, Q·O₋₁, C₀). The first two terms do not contribute to the determinant, so D(Qx) = −det [ ρ₁ ; ρ₂ ; (Q·E₋₁, Q·O₋₁, C₀) ]. Exchanging the first two columns changes the sign and turns the three rows into c, a, b. So D(Qx) = det [ c ; a ; b ] = det [ a ; b ; c ] = D(x), a cyclic permutation of three rows being even.

*Step 4: the value.* D is entire in x, so D(x) = D(Qⁿx) → D(0) as n → ∞. At x = 0: E = 1, O = 0, C = 1/(1 − Q), and D(0) = det [ 1, 0, C(0) ; 0, 1, C(0) ; 0, 1, Q·C(0) ] = (Q − 1)·C(0) = −1. This is (ii); (iii) is (ii) at x = 1 with Step 2, and adj 𝐙 = det 𝐙 · 𝐙⁻¹. For formal power series the same steps hold coefficient by coefficient: D(x) = D(Qx) says that the coefficient of xⁿ in D is Qⁿ times itself, so it vanishes for n ≥ 1. ∎

### [v131 §3] Remarks

1. **What changes in v125.** §2 there showed that det 𝐙 is a unit of ℤ[[Q]] from its constant term, which is what the equivalence (★₃) needs; the value −1 and the formula 𝐙⁻¹ = −adj 𝐙 were stated with Observation M26 (a). Both are now proved. (★₃) itself, the conjecture for k = 3 in single sums, is as open as before.
2. **The third column (Rogers' identities of modulus 14; proved in v134).** With (Q)_{2n} = (Q; Q²)_n·(Q)_n·(−Q; Q)_n the three series are ζ₂ = Σ Q^{n²}/((Q; Q²)_n(Q)_n), ζ₁ = Σ Q^{n²+n}/((Q; Q²)_{n+1}(Q)_n), ζ₃ = Q·Σ Q^{n²+2n}/((Q; Q²)_{n+1}(Q)_n). These are the sums in Rogers' identities of modulus 14 (numbers 61, 60, 59 of Slater's list, as I remember the numbering), whose products are (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞/(Q)∞, (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞/(Q)∞, (Q², Q¹², Q¹⁴; Q¹⁴)∞/(Q)∞: the three formulas of Observation M26 (b) for (Q)∞ζ_ℓ. The rewriting of the series is exact; the attribution was not looked up. The three identities are proved in v134 (Theorem 129), and the six formulas of the first two columns in v132, v133 (Theorems 127, 128); I do not know a source for the latter.
3. **The determinant as a theta identity (a consequence of Theorems 127 to 129 of v132 to v134, which are Observation M26 (b)).** This was ChatGPT's first reduction. Let J_d = j(−r^d; r¹¹²) = Σ_k r^{56k² + (d−56)k}, and for c = −1, −5, 3 let E_c = J_{56+2c} − r^{3(21+c)/2}·J_{140+2c} and O_c = r^{(5+c)/2}·J_{84+2c} − r^{13+c}·J_{112+2c}, the even part and the odd part divided by r of Σ_n (−1)^{⌊n/2⌋}r^{n(7n+c)/2} (split n modulo 4). By the theta formulas of part (b), Theorem 126 is the identity

     det [ E₋₁, O₋₁, j(Q¹⁰; Q¹⁴) ; Q·O₋₅, E₋₅, j(Q⁸; Q¹⁴) ; Q·O₃, E₃, Q·j(Q¹²; Q¹⁴) ] = −(Q)∞³

   between theta series of level 28 in r. It holds exactly to Q¹⁰⁰ by the checks of v125. Read the other way, the identity is now a consequence of part (b) and needs no proof of its own.
4. **Other k.** For k = 2 the matrix is 2 × 2 and comes from one function ω with an equation of order two (Lemma P83). For k = 3 it is 3 × 3 and comes from the pair (E, O), coupled by two equations of order three, and the single function C with one. So the three rows of 𝐙 are three consecutive shifts of one vector of solutions, which is what a Casoratian is. Whether the kernels of k = 4, 5 (v125 §3 (d): ranks ⌈k/2⌉ and ⌊k/2⌋ numerically) come from a system of order k in the same way was not examined; their closed forms are not known.
5. **D is constant in x, the entries are not.** The theorem holds at every x, and 𝐙 is the value at x = 1. The other values have no use here so far.

*From `docs/addendum-v132.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125) and of `addendum-v131.md`: |Q| < 1, r = Q^{1/2}; Z₁, Z₂, Z₃. New:

  s_m = (−1)^{⌊m/2⌋} (period 4: s_{m+2} = −s_m, s_{−m} = −s_{m−1});  β_n = (−r; Q)_n/(Q)_{2n} = 1/((r; Q)_n(Q²; Q²)_n);
  S_c = Σ_{n≥0} Q^{n²+cn}β_n = A₊(Q^c) (v131), so Z₁ = S₀, Z₃ = r·S₁;
  B_n(α) = Σ_{j=0}^{n} α_j·[2n; n−j]_Q for a sequence α₀, α₁, … ;
  A = Σ_{n∈ℤ} s_n r^{n(7n−1)/2},  B = r·Σ_{n∈ℤ} s_n r^{n(7n−5)/2},  C = r·Σ_{n∈ℤ} s_n r^{n(7n+3)/2}.

(α, β) is a Bailey pair relative to 1 with base Q if β_n = Σ_{j=0}^{n} α_j/((Q)_{n−j}(Q)_{n+j}), that is, B_n(α) = (Q)_{2n}β_n. For β_n above, (Q)_{2n}β_n = (−r; Q)_n.

*From `docs/addendum-v132.md`, §1–§4; text unchanged.*

### [v132 §1] The lemma

**Lemma P107 (proved).** Let α₀, α₁, … be a sequence in a commutative ring that contains ℤ[Q, Q⁻¹], and let T_n = Σ_{k=0}^{n} Q^{−k²}α_k, α′₀ = α₀, α′_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} for n ≥ 1. Then B_n(α′) = Qⁿ·B_n(α) for every n ≥ 0.

*Proof.* Fix n and let c_j = [2n; n−j] = (Q)_{2n}/((Q)_{n−j}(Q)_{n+j}) for 0 ≤ j ≤ n, c_{n+1} = 0. Then (1 − Q^{n+j+1})·c_{j+1} = (1 − Q^{n−j})·c_j for 0 ≤ j ≤ n, that is,

  c_{j+1} − c_j = Qⁿ·(Q^{j+1}c_{j+1} − Q^{−j}c_j).  (1)

Let b₋₁ = 0 and b_j = −Q^{j²+j}T_j for j ≥ 0. Then for j ≥ 0

  Q^j·b_{j−1} − Q^{−j}·b_j = Q^{j²}(T_j − T_{j−1}) = α_j  and  b_{j−1} − b_j = α′_j

(with T₋₁ = 0; for j = 0 both are −b₀ = α₀). Summation by parts, with b₋₁ = 0 and c_{n+1} = 0:

  B_n(α) = Σ_{j=0}^{n} (Q^j b_{j−1} − Q^{−j}b_j)·c_j = Σ_{j=0}^{n} b_j·(Q^{j+1}c_{j+1} − Q^{−j}c_j),  B_n(α′) = Σ_{j=0}^{n} (b_{j−1} − b_j)·c_j = Σ_{j=0}^{n} b_j·(c_{j+1} − c_j).

By (1) the second is Qⁿ times the first. ∎

I expect the lemma to be in the literature on Bailey pairs (changing β_n to qⁿβ_n at a = 1); I have not looked for it.

### [v132 §2] The statement

**Theorem 127 (proved, given Theorem 128 of v133, which is the Bailey pair I(3); with another model).** Let

  α₀ = 1,  α_{2j} = (−1)ʲ(r^{6j²+j} + r^{6j²−j}) (j ≥ 1),  α_{2j+1} = (−1)^{j+1}(r^{6j²+7j+2} − r^{6j²+5j+1}) (j ≥ 0),

so that B_n(α) = (−r; Q)_n for all n ≥ 0 by Theorem 128 of v133 (the pair I(3)). Then:

- (i) *Three pairs.* With

    α′_n = s_n r^{3n(n+1)/2} − s_{n−1} r^{3n(n−1)/2} (n ≥ 1),  α″_n = u_{n−2} − u_{n−1} (n ≥ 1),  α′₀ = α″₀ = 1,
    u_m = s_m·(r^{a(m)} − r^{c(m)}) − s_{m+1}·r^{b(m)},  a(m) = (3m² + 7m + 4)/2, b(m) = (3m² + 9m + 8)/2, c(m) = (3m² + 11m + 10)/2,

  one has B_n(α′) = Qⁿ(−r; Q)_n and B_n(α″) = Q^{2n}(−r; Q)_n for all n. (α′ is the pair I(4) of the list.)
- (ii) *Three sums.* (Q)∞S₀ = A, (Q)∞S₁ = C/r, (Q)∞S₂ = A − B + C.
- (iii) *The formulas of Observation M26 (b).* (Q)∞Z₁ = A, (Q)∞Z₂ = B, (Q)∞Z₃ = C.
- (iv) *As sums of two products.* With (x, y; q)∞ = (x; q)∞(y; q)∞:

    Z₁ = (r²⁸; r²⁸)∞/(Q)∞ · [(r¹³, r¹⁵; r²⁸)∞ + r³(r, r²⁷; r²⁸)∞],
    Z₂ = r·(r²⁸; r²⁸)∞/(Q)∞ · [(r⁹, r¹⁹; r²⁸)∞ + r·(r⁵, r²³; r²⁸)∞],
    Z₃ = r·(r²⁸; r²⁸)∞/(Q)∞ · [(r¹¹, r¹⁷; r²⁸)∞ − r²(r³, r²⁵; r²⁸)∞].

### [v132 §3] Proof

*Step 1: from I(3) to α′.* Q^{−k²}α_k is (−1)ʲ(r^{−2j²+j} + r^{−2j²−j}) for k = 2j and (−1)^{j+1}(r^{−2j²−j} − r^{−2j²−3j−1}) for k = 2j + 1. Claim: T_n = s_n r^{−n(n+1)/2}. It holds for n = 0. If T_{2j−1} = s_{2j−1}r^{−j(2j−1)} = −(−1)ʲr^{−2j²+j}, adding the term k = 2j leaves (−1)ʲr^{−2j²−j} = s_{2j}r^{−j(2j+1)}; adding the term k = 2j + 1 to that leaves (−1)ʲr^{−2j²−3j−1} = s_{2j+1}r^{−(2j+1)(j+1)}. So by Lemma P107 the sequence Q^{n²+n}T_n − Q^{n²−n}T_{n−1} = s_n r^{2n²+2n−n(n+1)/2} − s_{n−1}r^{2n²−2n−n(n−1)/2} = α′_n satisfies B_n(α′) = Qⁿ(−r; Q)_n.

*Step 2: from α′ to α″ (the induction is ChatGPT's).* Q^{−k²}α′_k = s_k r^{−k(k−3)/2} − s_{k−1}r^{−k(k+3)/2} for k ≥ 1. In T′_n = 1 + Σ_{k=1}^{n} (…) put k = j + 3 in the first terms; since s_{j+3} = s_{j−1} they are s_{j−1}r^{−j(j+3)/2} for −2 ≤ j ≤ n − 3, and those with j ≥ 1 cancel against the second terms. The terms j = −2, −1, 0 are s₋₃r + s₋₂r + s₋₁ = r − r − 1 = −1, which cancels the leading 1. Hence

  T′_n = −Σ_{k=n−2}^{n} s_{k−1}·r^{−k(k+3)/2}  (n ≥ 1; for n = 1, 2 with the same formula, the terms k ≤ 0 being those that did not cancel).

Then Q^{n²+n}T′_n has the three exponents 2n² + 2n − k(k+3)/2 = a(n−1), b(n−1), c(n−1) for k = n, n − 1, n − 2, with the coefficients −s_{n−1}, −s_{n−2} = s_n, −s_{n−3} = s_{n−1}: it is −u_{n−1}. In the same way Q^{n²−n}T′_{n−1} = −u_{n−2} (replace n by n − 1 and note n² − n = (n−1)² + (n−1)). By Lemma P107, α″_n = u_{n−2} − u_{n−1} satisfies B_n(α″) = Q^{2n}(−r; Q)_n. This is (i).

*Step 3: the limiting transformation (classical).* If B_n(α) = (Q)_{2n}·b_n for all n, then Σ_n Q^{n²}b_n = Σ_j α_j Σ_{n≥j} Q^{n²}/((Q)_{n−j}(Q)_{n+j}) = (1/(Q)∞)·Σ_j Q^{j²}α_j, by Σ_{m≥0} Q^{m(m+2j)}/((Q)_m(Q)_{m+2j}) = 1/(Q)∞ (the Durfee rectangle identity). The rearrangement is of absolutely convergent double series for the three sequences here, whose terms are O(|r|^{3j²/2}) before the factor Q^{j²}. With b_n = Q^{cn}β_n: (Q)∞S_c = Σ_j Q^{j²}α^{(c)}_j for α^{(0)} = α, α^{(1)} = α′, α^{(2)} = α″.

*Step 4: the three theta sums.* Use s_{−n} = −s_{n−1} and s_{n−2} = −s_n.

- c = 0 (ChatGPT). Q^{4j²}α_{2j} = (−1)ʲ(r^{14j²+j} + r^{14j²−j}), and with k = j + 1, Q^{(2j+1)²}α_{2j+1} = (−1)ᵏ(r^{14k²−13k+3} − r^{14k²−15k+4}), where 14k² − 15k + 4 is 14n² − 13n + 3 at n = 1 − k. So Σ_j Q^{j²}α_j = Σ_{n∈ℤ} (−1)ⁿr^{14n²+n} + Σ_{n∈ℤ} (−1)ⁿr^{14n²−13n+3}, which is A split into even and odd n (n = 2m: s_n = (−1)^m, exponent 14m² − m; n = 2m + 1: exponent 14m² + 13m + 3).
- c = 1. Q^{n²}α′_n = s_n r^{n(7n+3)/2} − s_{n−1}r^{n(7n−3)/2} for n ≥ 1, and −s_{n−1} = s_{−n}. So Σ_n Q^{n²}α′_n = Σ_{n∈ℤ} s_n r^{n(7n+3)/2} = C/r.
- c = 2 (the evaluation is ChatGPT's; the form below is mine). Σ_n Q^{n²}α″_n = 1 + Σ_{n≥1} (Q^{2n²+n}T′_n − Q^{2n²−n}T′_{n−1}), and by Step 2

    Q^{2n²+n}T′_n = −s_{n−1}r^{(7n²+n)/2} − s_{n−2}r^{(7n²+3n+2)/2} − s_{n−3}r^{(7n²+5n+2)/2},
    −Q^{2n²−n}T′_{n−1} = s_{n−2}r^{(7n²−5n+2)/2} + s_{n−3}r^{(7n²−3n+2)/2} + s_n r^{(7n²−n)/2}.

  On the other side, the terms of A − B + C with n ≥ 1 are s_n r^{(7n²−n)/2} − s_n r^{(7n²−5n+2)/2} + s_n r^{(7n²+3n+2)/2}, those with index −n ≤ −1 are −s_{n−1}r^{(7n²+n)/2} + s_{n−1}r^{(7n²+5n+2)/2} − s_{n−1}r^{(7n²−3n+2)/2}, and the terms n = 0 are 1 − r + r = 1. With s_{n−2} = −s_n and s_{n−3} = −s_{n−1} the six terms agree one by one. So Σ_n Q^{n²}α″_n = A − B + C.

This is (ii).

*Step 5: Z₂.* Z₁ = S₀ and Z₃ = r·S₁ by definition, so (Q)∞Z₁ = A and (Q)∞Z₃ = C. The equation for A₊ of v131 §2 Step 1, A₊(x) − r⁻¹A₊(Qx) − (1 + Qx)A₊(Q²x) + r⁻¹A₊(Q³x) = 0, at x = 1/Q is S₋₁ − r⁻¹S₀ − 2S₁ + r⁻¹S₂ = 0, and Z₂ = r·(S₋₁ − S₁) by v131 §2 Step 2. Hence Z₂ = S₀ + r·S₁ − S₂ = Z₁ + Z₃ − S₂ and (Q)∞Z₂ = A + C − (A − B + C) = B. This is (iii).

*Step 6: products.* Split each of A, B, C into even and odd n and apply Jacobi's triple product Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ = (q; q)∞(z; q)∞(q/z; q)∞ with q = r²⁸. A: z = r¹⁵ and z = r (factor r³). B/r: n = 2m gives (−1)^m r^{14m²−5m}, z = r⁹; n = 2m + 1 gives (−1)^m r^{14m²+9m+1}, z = r²³ (factor r). C/r: n = 2m gives (−1)^m r^{14m²+3m}, z = r¹⁷; n = 2m + 1 gives (−1)^m r^{14m²+17m+5}, z = r³¹, and (r³¹; r²⁸)∞(r⁻³; r²⁸)∞ = −r⁻³(r³; r²⁸)∞(r²⁵; r²⁸)∞ (factor −r²). This is (iv). ∎

### [v132 §4] Remarks

1. **What is proved and on what.** Parts (i) to (iv) rest on one statement that is not proved in this addendum: the pair I(3), a polynomial identity for every n. It is Theorem 128 of v133. ChatGPT cites it as entry I(3) of the tables of Bailey pairs in the online database of Rogers–Ramanujan–Slater identities (after Slater's list); I have not read the source and cannot confirm the label. Everything else is written out above. The pair I(4) is not an input: it is Step 1.
2. **Observation M26 (b) as a whole.** It has six formulas for Z_ℓ (even and odd parts) and three for ζ_ℓ. The first six are Theorem 127 (iii): the even and odd parts of A, B, C in r. The last three are Rogers' identities of modulus 14, proved in v134 (Theorem 129). So (b) holds. Then the determinant of theta series of v131 §3 Remark 3 equals −(Q)∞³ by Theorem 126.
3. **Single products.** v125 notes that the series (Q)∞Z_ℓ are products of period 28 in r. Theorem 127 (iv) gives each as a sum of two products. The reduction to one product (by the quintuple product identity, I expect) is not written out, and is not needed for anything here.
4. **Why Z₂ needed a third pair.** The sums S_c satisfy a recurrence of order three in c (v131). Two values, S₀ and S₁, do not determine a third; the lemma supplies S₂, and it supplies every S_c with c ≥ 0 the same way. The route through a Bailey pair relative to Q for Z₂ directly (ChatGPT's first form of the problem) and the route through the inversion formula as a terminating bibasic sum were not pursued.
5. **Part (c) of the observation**, the pairings with a_κ, b_κ as numerators of characters of M(5,9), is untouched. Its proof would need the analogue of this addendum for the sums 𝔘, 𝔘°, 𝔙, 𝔙° with the weights a_κ, b_κ in place of u_j.

*From `docs/addendum-v133.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 G and of `addendum-v132.md`: r = Q^{1/2}; s_m = (−1)^{⌊m/2⌋}, so s_{m+2} = −s_m; B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q; for a sequence γ, Lγ is the sequence γ′ of Lemma P107, (Lγ)₀ = γ₀, (Lγ)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} with T_n = Σ_{k≤n} Q^{−k²}γ_k, so that B_n(Lγ) = Qⁿ·B_n(γ). L is linear over ℤ[r, r⁻¹]. The sequences α, α′, α″ and u_m are those of Theorem 127.

*From `docs/addendum-v133.md`, §1–§3; text unchanged.*

### [v133 §1] The statement

**Theorem 128 (proved).** Let α₀ = 1 and α_n = s_n r^{n(3n−1)/2} − s_{n−1} r^{n(3n+1)/2} for n ≥ 1. Then B_n(α) = (−r; Q)_n for every n ≥ 0.

For n = 2j this α_n is (−1)ʲ(r^{6j²−j} + r^{6j²+j}), and for n = 2j + 1 it is (−1)ʲ(r^{6j²+5j+1} − r^{6j²+7j+2}): the sequence of Theorem 127 (s_{2j} = (−1)ʲ = −s_{2j−1}, s_{2j+1} = s_{2j} = (−1)ʲ).

### [v133 §2] Proof

*Step 1: what to show.* (−r; Q)₀ = 1 = B₀(α), and (−r; Q)_n = (1 + rQ^{n−1})·(−r; Q)_{n−1}. Since (1 − rQ^{n−1})(1 + rQ^{n−1}) = 1 − Q^{2n−1}, it is enough to show for n ≥ 1

  (1 − rQ^{n−1})(1 − Q^{2n})·B_n(α) = (1 − Q^{2n−1})(1 − Q^{2n})·B_{n−1}(α);  (1)

the factor (1 − rQ^{n−1})(1 − Q^{2n}) is not zero, and induction on n gives the theorem.

*Step 2: the left side.* rQ^{n−1} = r⁻¹Qⁿ, so the factor is 1 − r⁻¹Qⁿ − Q^{2n} + r⁻¹Q^{3n}. By Lemma P107, applied once, twice and three times, the left side of (1) is B_n(X) with

  X = α − r⁻¹·Lα − L²α + r⁻¹·L³α.

*Step 3: the right side.* For 0 ≤ j ≤ n − 1, [2n; n−j] = [2n−2; n−1−j]·(1 − Q^{2n−1})(1 − Q^{2n})/((1 − Q^{n−j})(1 − Q^{n+j})). So for any sequence γ

  (1 − Q^{2n−1})(1 − Q^{2n})·B_{n−1}(γ) = Σ_{j=0}^{n} γ_j·(1 − Q^{n−j})(1 − Q^{n+j})·[2n; n−j]  (2)

(the term j = n vanishes), and (1 − Q^{n−j})(1 − Q^{n+j}) = 1 − Qⁿ(Qʲ + Q⁻ʲ) + Q^{2n}. With (κγ)_j = (Qʲ + Q⁻ʲ)·γ_j and Lemma P107, the right side of (1) is B_n(Y) with

  Y = α − L(κα) + L²α.

*Step 4: the sequences.* Y − X = L(−κα + 2·Lα + r⁻¹α − r⁻¹·L²α) because L is linear. By v132 §3 Steps 1 and 2, Lα = α′ and L²α = α″; those steps compute the sums T_n and T′_n for the explicit sequences and do not use the statement proved here. So X = Y, and with it (1), follows from

  (Qⁿ + Q⁻ⁿ − r⁻¹)·α_n = 2α′_n − r⁻¹·α″_n  for all n ≥ 0.  (E_n)

*Step 5: (E_n).* For n = 0 both sides are 2 − r⁻¹. Let n ≥ 1. The left side is (r^{2n} + r^{−2n} − r⁻¹)(s_n r^{(3n²−n)/2} − s_{n−1}r^{(3n²+n)/2}), that is,

  s_n·[r^{(3n²+3n)/2} + r^{(3n²−5n)/2} − r^{(3n²−n−2)/2}] − s_{n−1}·[r^{(3n²+5n)/2} + r^{(3n²−3n)/2} − r^{(3n²+n−2)/2}].  (3)

On the right, α′_n = s_n r^{(3n²+3n)/2} − s_{n−1}r^{(3n²−3n)/2} and α″_n = u_{n−2} − u_{n−1} with

  u_{n−1} = s_{n−1}(r^{(3n²+n)/2} − r^{(3n²+5n+2)/2}) − s_n r^{(3n²+3n+2)/2},  u_{n−2} = −s_n(r^{(3n²−5n+2)/2} − r^{(3n²−n)/2}) − s_{n−1}r^{(3n²−3n+2)/2}

(the exponents a, b, c of Theorem 127 at m = n − 1 and m = n − 2, and s_{n−2} = −s_n; for n = 1 the second line is u₋₁ = −1). Hence

  r⁻¹α″_n = s_n·[−r^{(3n²−5n)/2} + r^{(3n²−n−2)/2} + r^{(3n²+3n)/2}] + s_{n−1}·[−r^{(3n²−3n)/2} − r^{(3n²+n−2)/2} + r^{(3n²+5n)/2}],

and 2α′_n − r⁻¹α″_n is (3), term by term. ∎

### [v133 §3] Remarks

1. **No circle.** The proof of Theorem 127 used the pair I(3) in one place only: the statement B_n(α) = (−r; Q)_n, from which Lemma P107 gave B_n(α′) and B_n(α″). The formulas Lα = α′ and L²α = α″ themselves are identities between explicit sequences. The present proof uses these and the lemma, which holds for every sequence.
2. **What the argument is.** β_n = (−r; Q)_n/(Q)_{2n} satisfies a recurrence of order one in n with coefficients that are polynomials in Qⁿ. Lemma P107 turns multiplication by Qⁿ into the map L on the α side, and (2) turns the shift n → n − 1 into α → α − L(κα) + L²α. So a Bailey pair relative to 1 whose β has such a recurrence can be proved by checking one identity for its α. I expect this to be known; I have not looked for it.
3. **The other pairs.** The pair for Qⁿβ_n (I(4) of the list) and the six-term pair for Q^{2n}β_n of Theorem 127 (i) now hold for all n without any source.
4. **Sources.** ChatGPT reports that the online tables of Bailey pairs give I(3) with exactly this α and β and derive it from Bailey's ₆ψ₆ summation (a = Q, d = Q^{3/2}, e → ∞). I have not read them. They are no longer an input.
5. **The third column** of the matrix of k = 3 rests on Rogers' identities of modulus 14. The same method proves them: `addendum-v134.md` (Theorem 129).

*From `docs/addendum-v134.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 G and of `addendum-v131.md` to `addendum-v133.md`: |Q| < 1; ζ₁, ζ₂, ζ₃; C(x) = Σ_n Q^{n²}(−Q; Q)_n xⁿ/(Q)_{2n+1}; B_n(γ) = Σ_{j=0}^{n} γ_j·[2n; n−j]_Q; L the map of Lemma P107, B_n(Lγ) = Qⁿ·B_n(γ). New, all in integer powers of Q:

  β_n = (−Q; Q)_n/(Q)_{2n} = 1/((Q)_n(Q; Q²)_n),  G_c = Σ_{n≥0} Q^{n²+cn}β_n,  Θ_a = Σ_{j∈ℤ} (−1)ʲQ^{7j²+aj} (Θ_{−a} = Θ_a);
  η₀ = 1,  η_{2j} = (−1)ʲQ^{j(3j−1)}(1 + Q^{2j}) (j ≥ 1),  η_{2j+1} = 0.

(The letter α stays with the sequence of v132, v133.)

*From `docs/addendum-v134.md`, §1–§3; text unchanged.*

### [v134 §1] The statement

**Theorem 129 (proved; with another model).** Let η′ = Lη and η″ = L²η. Then:

- (i) *Closed forms.* η′₀ = η″₀ = 1 and for j ≥ 0 (j ≥ 1 in the even cases)

    η′_{2j} = η_{2j},  η′_{2j+1} = (−1)ʲ(Q^{3j²+5j+2} − Q^{3j²+j}),
    η″_{2j} = (1 + 2Q − Q^{2j+1} − Q^{1−2j})·η_{2j},  η″_{2j+1} = (1 + Q)·η′_{2j+1}.

- (ii) *Three pairs.* B_n(η) = (−Q; Q)_n, B_n(η′) = Qⁿ(−Q; Q)_n, B_n(η″) = Q^{2n}(−Q; Q)_n for all n ≥ 0.
- (iii) *Three sums.* (Q)∞G₀ = Θ₁, (Q)∞G₁ = Θ₁ − QΘ₅, (Q)∞G₂ = (1 + Q)(Θ₁ − QΘ₅) − QΘ₃.
- (iv) *The identities of Rogers of modulus 14.* (Q)∞ζ₂ = Θ₁ = (Q⁶, Q⁸, Q¹⁴; Q¹⁴)∞, (Q)∞ζ₃ = QΘ₅ = Q·(Q², Q¹², Q¹⁴; Q¹⁴)∞, (Q)∞ζ₁ = Θ₃ = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞.

### [v134 §2] Proof

*Step 1: η′.* Q^{−k²}η_k is (−1)ʲ(Q^{−j(j+1)} + Q^{−j(j−1)}) for k = 2j ≥ 2 and 0 for odd k. The sum T_n = Σ_{k≤n} Q^{−k²}η_k telescopes: T_{2j} = T_{2j+1} = (−1)ʲQ^{−j(j+1)} (induction: adding the term k = 2j to (−1)^{j−1}Q^{−(j−1)j} leaves (−1)ʲQ^{−j(j+1)}). Then (Lη)_n = Q^{n²+n}T_n − Q^{n²−n}T_{n−1} is, for n = 2j, (−1)ʲ(Q^{3j²+j} + Q^{3j²−j}) = η_{2j}, and for n = 2j + 1, (−1)ʲQ^{−j(j+1)}(Q^{4j²+6j+2} − Q^{4j²+2j}).

*Step 2: η″ (the closed forms are ChatGPT's).* Let T′_n = Σ_{k≤n} Q^{−k²}η′_k. Claim, for j ≥ 0:

  T′_{2j} = (−1)ʲ(Q^{−j(j+1)} + Q^{1−j(j+1)} − Q^{1−j(j−1)}),  T′_{2j+1} = (−1)^{j+1}(Q^{−j²−3j−1} − Q^{−j(j+1)} − Q^{1−j(j+1)}).

T′₀ = 1. The term k = 2j + 1 is (−1)ʲ(Q^{−j²+j+1} − Q^{−j²−3j−1}); added to T′_{2j} it cancels −Q^{1−j(j−1)} and gives T′_{2j+1}. The term k = 2j is (−1)ʲ(Q^{−j²+j} + Q^{−j²−j}); added to T′_{2j−1} = (−1)ʲ(Q^{−j²−j+1} − Q^{−j²+j} − Q^{1−j²+j}) it gives T′_{2j}. Then

  η″_{2j+1} = Q^{4j²+6j+2}T′_{2j+1} − Q^{4j²+2j}T′_{2j} = (−1)ʲ(Q^{3j²+5j+2} + Q^{3j²+5j+3} − Q^{3j²+j} − Q^{3j²+j+1}) = (1 + Q)·η′_{2j+1},
  η″_{2j} = Q^{4j²+2j}T′_{2j} − Q^{4j²−2j}T′_{2j−1} = (−1)ʲ(−Q^{3j²−3j+1} + Q^{3j²−j} + Q^{3j²−j+1} + Q^{3j²+j} + Q^{3j²+j+1} − Q^{3j²+3j+1}),

and the last is (1 + 2Q − Q^{2j+1} − Q^{1−2j})·(−1)ʲ(Q^{3j²−j} + Q^{3j²+j}). This is (i).

*Step 3: the pair.* (−Q; Q)₀ = 1 = B₀(η), so it is enough to show (1 − Qⁿ)(1 − Q^{2n−1})·B_n(η) = (1 − Q^{2n})(1 − Q^{2n−1})·B_{n−1}(η) for n ≥ 1. The left factor is 1 − Qⁿ − Q⁻¹Q^{2n} + Q⁻¹Q^{3n}, so by Lemma P107 the left side is B_n(η − Lη − Q⁻¹L²η + Q⁻¹L³η). By relation (2) of v133 §2 the right side is B_n(η − L(κη) + L²η) with (κη)_j = (Qʲ + Q⁻ʲ)η_j. The difference of the two sequences is L applied to −κη + η + (1 + Q⁻¹)·η′ − Q⁻¹·η″. So it suffices that

  (Qⁿ + Q⁻ⁿ − 1)·η_n = (1 + Q⁻¹)·η′_n − Q⁻¹·η″_n  for all n ≥ 0.  (E_n)

For n = 0 it reads 1 = 1. For n = 2j ≥ 2, η′_n = η_n and the right side is [1 + Q⁻¹ − Q⁻¹(1 + 2Q − Q^{2j+1} − Q^{1−2j})]·η_n = (Q^{2j} + Q^{−2j} − 1)·η_n. For odd n, η_n = 0 and the right side is (1 + Q⁻¹ − Q⁻¹(1 + Q))·η′_n = 0. Hence B_n(η) = (−Q; Q)_n, and Lemma P107 gives the other two statements of (ii).

*Step 4: the theta sums.* By the limiting transformation of v132 §3 Step 3, (Q)∞G_c = Σ_n Q^{n²}·(L^cη)_n, because (Q)_{2n}·Q^{cn}β_n = Q^{cn}(−Q; Q)_n.

- c = 0. Q^{4j²}η_{2j} = (−1)ʲ(Q^{7j²−j} + Q^{7j²+j}), so the sum is Σ_{j∈ℤ} (−1)ʲQ^{7j²+j} = Θ₁.
- c = 1. The even terms are those of c = 0: Θ₁. The odd terms are Q^{(2j+1)²}η′_{2j+1} = (−1)ʲ(Q^{7j²+9j+3} − Q^{7j²+5j+1}), j ≥ 0. With i = −j − 1, 7i² + 5i + 1 = 7j² + 9j + 3 and (−1)ⁱ = −(−1)ʲ, so Σ_{j≥0} (−1)ʲQ^{7j²+9j+3} = −Σ_{i≤−1} (−1)ⁱQ^{7i²+5i+1}, and the odd terms sum to −Σ_{j∈ℤ} (−1)ʲQ^{7j²+5j+1} = −QΘ₅.
- c = 2 (ChatGPT). The odd terms are (1 + Q) times those of c = 1: −(1 + Q)·QΘ₅. The even terms are 1 + Σ_{j≥1} Q^{4j²}η″_{2j} = 1 + Σ_{j≥1} (−1)ʲ[(1 + Q)(Q^{7j²−j} + Q^{7j²+j}) − Q·(Q^{7j²−3j} + Q^{7j²+3j})] = 1 + (1 + Q)(Θ₁ − 1) − Q(Θ₃ − 1) = (1 + Q)Θ₁ − QΘ₃.

This is (iii).

*Step 5: the three series.* (Q)_{2n} = (Q; Q²)_n·(Q)_n·(−Q; Q)_n, so (−Q; Q)_n/(Q)_{2n} = β_n and ζ₂ = G₀. In ζ₃ = Q·Σ_{m≥0} Q^{m²+2m}(−Q; Q)_m/(Q)_{2m+1} = Σ_{m≥0} Q^{(m+1)²}/((Q)_m(Q; Q²)_{m+1}) put n = m + 1 and use 1/(Q)_{n−1} = (1 − Qⁿ)/(Q)_n: ζ₃ = Σ_{n≥0} Q^{n²}(1 − Qⁿ)β_n = G₀ − G₁. For ζ₁ = C(Q): by v131 §2 Step 2, C(x) − Q·C(Q²x) = Σ_n Q^{n²}β_n xⁿ, so C(Q^c) − Q·C(Q^{c+2}) = G_c; equation (e3) of Theorem 126 at x = Q^c is [C(Q^c) − Q·C(Q^{c+2})] − [C(Q^{c+1}) − Q·C(Q^{c+3})] = Q^{c+1}·C(Q^{c+2}), that is, G_c − G_{c+1} = Q^{c+1}·C(Q^{c+2}). With c = 1: C(Q³) = Q⁻²(G₁ − G₂), and ζ₁ = C(Q) = G₁ + Q·C(Q³) = (1 + Q⁻¹)·G₁ − Q⁻¹·G₂. With (iii):

  (Q)∞ζ₂ = Θ₁,  (Q)∞ζ₃ = Θ₁ − (Θ₁ − QΘ₅) = QΘ₅,  (Q)∞ζ₁ = (1 + Q⁻¹)(Θ₁ − QΘ₅) − Q⁻¹[(1 + Q)(Θ₁ − QΘ₅) − QΘ₃] = Θ₃.

*Step 6: products.* Jacobi's triple product Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ = (q; q)∞(z; q)∞(q/z; q)∞ with q = Q¹⁴ and z = Q⁸, Q¹⁰, Q¹² gives Θ₁, Θ₃, Θ₅ as the products with (Q⁶, Q⁸), (Q⁴, Q¹⁰), (Q², Q¹²). This is (iv). ∎

### [v134 §3] Remarks

1. **Observation M26 after v131 to v134.** (a) det 𝐙 = −1: Theorem 126. (b) the nine theta formulas: Theorems 127, 128 (first two columns), Theorem 129 (third column). (c) the pairings with a_κ, b_κ as numerators of characters of M(5,9): Theorem 130 of v135. (d) the ranks for k = 4, 5: numerical.
2. **Sources.** The three identities are Rogers' (numbers 59 to 61 of Slater's list as I remember it; ChatGPT found them listed as the standard identities of modulus 14). ChatGPT also reports that the pair appears in the online tables as C(1), and that the formula displayed there fails at n = 2 as rendered; I have not read the table. Nothing here depends on it.
3. **The method, three times.** v133 (the pair for (−r; Q)_n), this addendum (the pair for (−Q; Q)_n), and Lemma P83 with Theorem 126 on the side of the determinants all use only the recurrences of the summands. The same steps apply to any Bailey pair relative to 1 whose β_n(Q)_{2n} is a product with a first-order recurrence in n.
4. **One pair, not three.** The series with (Q)_{2n+1} in the denominator (ζ₁, ζ₃) did not need pairs of their own: C(Q^c) − Q·C(Q^{c+2}) = G_c and the difference equation of C express them by G₀, G₁, G₂.

*From `docs/addendum-v135.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 G (v125): |Q| < 1, r = Q^{1/2}; a_κ, b_κ (v103; a_κ = Q^κe_κ, b_κ = Q^{κ−1}D_κ with Schur's polynomials); for a sequence x

  𝔘[x] = Σ_{i≥0} r^{i²−2i}(−r; Q)_i·x_{2i}/(Q)_{2i},  𝔘°[x] = Σ_{i≥0} Q^{i(i−1)/2}(−Q; Q)_i·x_{2i+1}/(Q)_{2i+1},
  𝔙[x] = Σ_{i≥0} r^{i²−4i}(−r; Q)_i·x_{2i+1}/(Q)_{2i},  𝔙°[x] = Σ_{i≥1} Q^{(i²−5i)/2}(−Q; Q)_{i−1}·x_{2i}/(Q)_{2i−1}

(the sums 𝔘, 𝔘°, 𝔙, 𝔙° of Theorem 125 with x_κ in place of u_{−κ}); N(ρ, σ) = Σ_{n∈ℤ} (r^{45n²+(9ρ−5σ)n} − r^{45n²+(9ρ+5σ)n+ρσ}); Π_r = (−r; Q)∞/(Q)∞, Π_Q = (−Q; Q)∞/(Q)∞; 1/(Q)_m = 0 for m < 0, so every sum over i below runs over the i for which both factorials are defined.

*From `docs/addendum-v135.md`, §1–§3; text unchanged.*

### [v135 §1] The six sums

**The q-Gauss sum in the limit (classical, from memory).** Σ_{n≥0} (b; Q)_n·(−1)ⁿQ^{n(n−1)/2}(c/b)ⁿ/((Q)_n(c; Q)_n) = (c/b; Q)∞/(c; Q)∞. (Heine's sum ₂φ₁(A, b; c; Q, c/(Ab)) = (c/A, c/b; Q)∞/(c, c/(Ab); Q)∞ as A → ∞.)

**Lemma P108 (proved, given the q-Gauss sum).** For every integer a:

- (D) Σ_i r^{i²}(−r; Q)_i/((Q)_{i−a}(Q)_{i+a}) = r^{a²}·Π_r;
- (V) Σ_i r^{i²}(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1}) = (r^{a²} + r^{(a+1)²})·Π_r;
- (H) H_a := Σ_i r^{i²−2i}(1 − Q^{2i+1})(−r; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = r⁻¹·(r^{(a−1)²} + r^{a²} + r^{(a+1)²} + r^{(a+2)²})·Π_r;
- (S) S_a := Σ_i Q^{i(i+1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = Q^{a(a+1)/2}·Π_Q;
- (E) Σ_i Q^{i(i−1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = (Q^{a(a−1)/2} + Q^{a(a+1)/2})·Π_Q;
- (K) K_a := Σ_i Q^{i(i−3)/2}(1 − Qⁱ)(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = Q⁻¹·(Q^{(a−1)(a−2)/2} + Q^{a(a−1)/2} + Q^{a(a+1)/2} + Q^{(a+1)(a+2)/2})·Π_Q.

Hence H_a − H_{a+1} = r⁻¹(r^{(a−1)²} − r^{(a+3)²})·Π_r and K_a − K_{a+1} = Q⁻¹(Q^{(a−1)(a−2)/2} − Q^{(a+2)(a+3)/2})·Π_Q.

*Proof.* Both sides of (D), (E), (K) are unchanged under a → −a, and both sides of (V), (H), (S) under a → −a − 1. So let a ≥ 0; the sums run over i ≥ a. Put i = n + a.

(D), (V), (S), (E) (D and S are ChatGPT's). In each case the summand is a factor free of n times (b; Q)_n(−1)ⁿQ^{n(n−1)/2}(c/b)ⁿ/((Q)_n(c; Q)_n):

| | factor free of n | b | c | c/b | value of the sum over n |
|---|---|---|---|---|---|
| (D) | r^{a²}(−r; Q)_a/(Q)_{2a} | −rQ^a | Q^{2a+1} | −r^{2a+1} | (−rQ^a; Q)∞/(Q^{2a+1}; Q)∞ |
| (V) | r^{a²}(−r; Q)_{a+1}/(Q)_{2a+1} | −rQ^{a+1} | Q^{2a+2} | −r^{2a+1} | (−rQ^a; Q)∞/(Q^{2a+2}; Q)∞ |
| (S) | Q^{a(a+1)/2}(−Q; Q)_a/(Q)_{2a+1} | −Q^{a+1} | Q^{2a+2} | −Q^{a+1} | (−Q^{a+1}; Q)∞/(Q^{2a+2}; Q)∞ |
| (E) | Q^{a(a−1)/2}(−Q; Q)_a/(Q)_{2a} | −Q^{a+1} | Q^{2a+1} | −Q^a | (−Q^a; Q)∞/(Q^{2a+1}; Q)∞ |

(for (D): r^{(n+a)²} = r^{a²}·r^{n²+2an} and (−1)ⁿQ^{n(n−1)/2}(−r^{2a+1})ⁿ = r^{n²+2an}; the others in the same way). The products combine to Π_r or Π_Q times 1 for (D), (S), times 1 + rQ^a = 1 + r^{2a+1} for (V), and times 1 + Q^a for (E).

(H). Let F(y) = Σ_i r^{i²}yⁱ(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1}), so F(1) is the sum (V). Multiply the summand by (1 − Q^{i−a})(1 − Q^{i+a+1}) = 1 − Qⁱ(Q^{−a} + Q^{a+1}) + Q·Q^{2i}. On one hand this gives F(y) − (Q^{−a} + Q^{a+1})·F(Qy) + Q·F(Q²y). On the other it replaces the factorials by (Q)_{i−1−a}(Q)_{i+a}; with i = m + 1, r^{(m+1)²} = r·r^{m²}Q^m and (−r; Q)_{m+2} = (1 + rQ·Q^m)(−r; Q)_{m+1}, it is r·y·[F(Qy) + rQ·F(Q²y)]. So

  F(y) − (Q^{−a} + Q^{a+1} + r·y)·F(Qy) + Q·(1 − Q·y)·F(Q²y) = 0.

At y = Q⁻¹ the last coefficient vanishes: F(Q⁻¹) = (Q^{−a} + Q^{a+1} + r⁻¹)·F(1). Since (1 − Q^{2i+1})(−r; Q)_i = (1 − rQⁱ)(−r; Q)_{i+1}, H_a = F(Q⁻¹) − r·F(1) = (r^{−2a} + r^{2a+2} + r⁻¹ − r)(r^{a²} + r^{(a+1)²})·Π_r, and the product of the two brackets is r^{(a−1)²−1} + r^{a²−1} + r^{(a+1)²−1} + r^{(a+2)²−1} (the terms ±r^{a²+1} and ±r^{a²+2a+2} cancel).

(K). Let G(y) = Σ_i Q^{i²/2}yⁱ(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}), so G(Q^{−1/2}) is the sum (E). Multiplying the summand by (1 − Q^{i−a})(1 − Q^{i+a}) gives in the same way

  G(y) − (Q^a + Q^{−a} + Q^{1/2}y)·G(Qy) + (1 − Q^{3/2}y)·G(Q²y) = 0,

and at y = Q^{−3/2}: G(Q^{−3/2}) = (Q^a + Q^{−a} + Q⁻¹)·G(Q^{−1/2}). K_a = G(Q^{−3/2}) − G(Q^{−1/2}) = (Q^a + Q^{−a} + Q⁻¹ − 1)(Q^{a(a−1)/2} + Q^{a(a+1)/2})·Π_Q, and the product is Q^{a(a−3)/2} + Q^{a(a−1)/2−1} + Q^{a(a+1)/2−1} + Q^{a(a+3)/2}. ∎

### [v135 §2] The pairings

**Theorem 130 (proved, given Lemma P82 of v104 and the q-Gauss sum; with another model).**

| sum | κ | prefactor | with a_κ | with b_κ |
|---|---|---|---|---|
| 𝔘 | even | Π_r | N(1,1) | r·N(3,1) |
| 𝔘° | odd | Π_Q | Q³·N(4,1) | N(2,1) |
| 𝔙 | odd | Π_r | r³·N(4,4) | N(2,4) |
| 𝔙° | even | Π_Q | N(1,4) | Q⁻¹·N(3,4) |

*Proof.* Lemma P82 gives, with sums over j ∈ ℤ: (E1) a_{2i} = Qⁱ·Σ Q^{10j²+2j}([2i; i−5j] − [2i; i−5j−1]); (E2) b_{2i} = Qⁱ·Σ Q^{10j²+6j}([2i; i−5j−1] − [2i; i−5j−2]); (O1) a_{2i+1} = Q^{i+2}·Σ Q^{10j²+8j}([2i+1; i−5j−1] − [2i+1; i−5j−2]); (O2) b_{2i+1} = Qⁱ·Σ Q^{10j²+4j}([2i+1; i−5j] − [2i+1; i−5j−1]). The double series converge absolutely, so the sum over i can be taken first. Write D_a for the sum (D).

*𝔘 (ChatGPT).* [2i; i−m]/(Q)_{2i} = 1/((Q)_{i−m}(Q)_{i+m}) and r^{i²−2i}Qⁱ = r^{i²}. So 𝔘[a] = Σ_j Q^{10j²+2j}(D_{5j} − D_{5j+1}) = Π_r·Σ_j (r^{45j²+4j} − r^{45j²+14j+1}) = Π_r·N(1,1), and 𝔘[b] = Σ_j Q^{10j²+6j}(D_{5j+1} − D_{5j+2}) = Π_r·Σ_j (r^{45j²+22j+1} − r^{45j²+32j+4}) = Π_r·r·N(3,1).

*𝔘° (ChatGPT).* [2i+1; i−m]/(Q)_{2i+1} = 1/((Q)_{i−m}(Q)_{i+m+1}) and Q^{i(i−1)/2}Qⁱ = Q^{i(i+1)/2}. So 𝔘°[a] = Q²·Σ_j Q^{10j²+8j}(S_{5j+1} − S_{5j+2}) = Π_Q·Σ_j (r^{45j²+31j+6} − r^{45j²+41j+10}) = Π_Q·Q³·N(4,1), and 𝔘°[b] = Σ_j Q^{10j²+4j}(S_{5j} − S_{5j+1}) = Π_Q·Σ_j (r^{45j²+13j} − r^{45j²+23j+2}) = Π_Q·N(2,1).

*𝔙.* [2i+1; i−m]/(Q)_{2i} = (1 − Q^{2i+1})/((Q)_{i−m}(Q)_{i+m+1}) and r^{i²−4i}Qⁱ = r^{i²−2i}. So with (H): 𝔙[b] = Σ_j Q^{10j²+4j}(H_{5j} − H_{5j+1}) = Π_r·Σ_j r^{20j²+8j−1}(r^{(5j−1)²} − r^{(5j+3)²}) = Π_r·Σ_j (r^{45j²−2j} − r^{45j²+38j+8}) = Π_r·N(2,4), and 𝔙[a] = Q²·Σ_j Q^{10j²+8j}(H_{5j+1} − H_{5j+2}) = Π_r·Σ_j r^{20j²+16j+3}(r^{25j²} − r^{(5j+4)²}) = Π_r·r³·Σ_j (r^{45j²+16j} − r^{45j²+56j+16}) = Π_r·r³·N(4,4).

*𝔙°.* [2i; i−m]/(Q)_{2i−1} = (1 − Q^{2i})/((Q)_{i−m}(Q)_{i+m}), (1 − Q^{2i})(−Q; Q)_{i−1} = (1 − Qⁱ)(−Q; Q)_i, and Q^{(i²−5i)/2}Qⁱ = Q^{i(i−3)/2}; the term i = 0, which 𝔙° does not have, vanishes in K_a. So with (K): 𝔙°[a] = Σ_j Q^{10j²+2j}(K_{5j} − K_{5j+1}) = Π_Q·Σ_j Q^{10j²+2j−1}(Q^{(5j−1)(5j−2)/2} − Q^{(5j+2)(5j+3)/2}) = Π_Q·Σ_j (r^{45j²−11j} − r^{45j²+29j+4}) = Π_Q·N(1,4), and 𝔙°[b] = Σ_j Q^{10j²+6j}(K_{5j+1} − K_{5j+2}) = Π_Q·Q⁻¹·Σ_j (r^{45j²+7j} − r^{45j²+47j+12}) = Π_Q·Q⁻¹·N(3,4).

In each line the last step compares with N(ρ, σ): N(1,1), N(3,1), N(4,1), N(2,1) have the exponents 45n² + 4n and 45n² + 14n + 1; 45n² + 22n and 45n² + 32n + 3; 45n² + 31n and 45n² + 41n + 4; 45n² + 13n and 45n² + 23n + 2; N(2,4), N(4,4), N(1,4), N(3,4) have 45n² − 2n and 45n² + 38n + 8; 45n² + 16n and 45n² + 56n + 16; 45n² − 11n and 45n² + 29n + 4; 45n² + 7n and 45n² + 47n + 12. ∎

### [v135 §3] Remarks

1. **Inputs.** Lemma P82 is proved in v104 from Schur's two polynomial identities, and these are proved in v107 (Lemma P88). The q-Gauss sum is quoted from memory here; the four sums that use it are verified for −7 ≤ a ≤ 7. Its source was not read.
2. **The mechanism for (H) and (K).** The weights of 𝔙, 𝔙° are one step of Q below those that the q-Gauss sum evaluates. The relation between three neighbouring weights, obtained by multiplying with the two factors that shorten the factorials, has a coefficient that vanishes exactly at this step. The same device, in the variable n, is relation (2) of v133.
3. **What the pairings are for.** As for k = 2 (Theorem 112), they say what the single sums become when the lattice values u_{−κ} are replaced by a_κ or b_κ, the homogeneous parts of v103: numerators of characters of M(5,9) at the nome r. The conjecture (★₃) concerns the remainders 𝒞\*, which this addendum does not touch.
4. **General k.** For k = 2 the model is M(5,7) at the nome Q, for k = 3 it is M(5,9) at the nome Q^{1/2}. The kernels for k ≥ 4 are not known in closed form (v125 §3 (d)).

*From `docs/addendum-v136.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 (v101, v125): |Q| < 1; u_j the lattice values of k = 1; for k = 4 and 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i] (i = 1, 2, 3), χ = χ₁ + χ₂ + χ₃; R_{4,ℓ} = rule(F₁(4, ℓ)), the sum over 0 ≤ n₁ ≤ n₂ ≤ m and 0 ≤ j ≤ c of

  Q^{e₀}·[n₂−n₁+c₁; c₁]·[m−n₂+c₂; c₂]/(Q)_c · (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},

c₁ = 2n₁ + χ₁, c₂ = 2(n₁+n₂) + χ₁ + χ₂, c = 2(n₁+n₂+m) + χ, e₀ = −Σ(n_i² + n_i) − (n₂−n₁)c₁ − (m−n₂)c₂ + mc (n₃ = m). New: T_ℓ[s, κ] is the sum of all terms with j = s and c − j = κ; it is a finite sum, over n₁ + n₂ + m = M with M = (s + κ − χ)/2, and it is zero unless s ≡ κ + χ (mod 2) and M ≥ 0. So R_{4,ℓ} = Σ_κ h_κ(ℓ)·u_{−κ} with h_κ(ℓ) = Σ_s T_ℓ[s, κ]. x = 1/Q.

*From `docs/addendum-v136.md`, §1–§3; text unchanged.*

### [v136 §1] The statement

**Observation M27 (verified here; proved in v137 to v141: (a) is Theorem 135 of v140, (b) and (c) are Corollary 17 of v139, (d) is Theorem 136 of v141; with another model).** Let k = 4.

- (a) *The terms (proved in v140, Theorem 135; first a derivation by ChatGPT, verified exactly for ℓ = 1, …, 4, s ≤ 8, κ ≤ 12 at Q = 1/7).* T_ℓ[s, κ] = (−1)ˢ·Q^{F}·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s) with M = (s + κ − χ)/2,

    F = M² + M(χ₁ + χ₂ + 2χ₃ − κ) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ − κχ + κ(κ−1)/2,
    P^{(ℓ)}_{M,κ} = Σ_{0≤n₁≤n₂, n₁+2n₂≤M} Q^{H}·[n₁+n₂+χ₁; n₂−n₁]·[M+n₁+χ₁+χ₂; M−n₁−2n₂],
    H = 2n₁² + 2n₁n₂ + 2n₂² + (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂.

  Write P_{M,κ} for ℓ = 1 (all χ_i = 0).
- (b) *Rank two.* For even κ and for odd κ separately, the vectors (T_ℓ[s, κ])_κ, for ℓ = 1, …, 4 and all s, span a space of dimension 2.
- (c) *Basis.* For even κ = 2i the rows T₁[0, ·] and T₁[2, ·], that is w_i and w′_i of §0, span it; for odd κ = 2i + 1 the rows T₁[1, ·] and T₁[3, ·], that is v_i and v′_i. So there are rational functions A, B of Q with

    T_ℓ[s, 2i] = A_{ℓ,s}·w_i + B_{ℓ,s}·w′_i,  T_ℓ[s, 2i+1] = A°_{ℓ,s}·v_i + B°_{ℓ,s}·v′_i  for all i.

- (d) *Consequence (proved in v141, Theorem 136, in ℚ((Q)); first stated given (b), (c) for all s and κ and the convergence of the sums over s).* R_{4,ℓ} = λ_ℓ·Σ_i w_i u_{−2i} + λ′_ℓ·Σ_i w′_i u_{−2i} + μ_ℓ·Σ_i v_i u_{−2i−1} + μ′_ℓ·Σ_i v′_i u_{−2i−1} with λ_ℓ = Σ_s A_{ℓ,s}, λ′_ℓ = Σ_s B_{ℓ,s}, μ_ℓ = Σ_s A°_{ℓ,s}, μ′_ℓ = Σ_s B°_{ℓ,s}.

**Remark (proved).** The part n₁ = 0 of P_{i,2i} is Σ_{n₂} Q^{2n₂²−2in₂}[i; 2n₂], the sum over even d of [i; d]·Q^{d(d−1)/2}(Q^{1/2−i})^d; by the q-binomial theorem it is the part with integer powers of x in (−Q^{1/2−i}; Q)_i = Π_{m=1}^{i}(1 + x^{m−1/2}) = (−x^{1/2}; x)_i. This product, divided into its parts with integer and half-integer powers, is what gives the two weights of 𝔘 for k = 3. The terms with n₁ ≥ 1 are new for k = 4 (the first is x⁶ in p₃).

**Why no single summation closes P (a derivation).** With N = n₁ + n₂ and d = n₂ − n₁ the quadratic part of H is (3/2)N² + d²/2, and the first q-binomial is [N + χ₁; d]: at fixed N the sum over d would be the q-binomial theorem, as for k = 3, if the second q-binomial did not depend on d. It does, through m − n₂ = M − (3N + d)/2. If instead N and m − n₂ are fixed, the second q-binomial is constant but s = 2M + χ − κ varies with d, the factor 1/(Q)_s enters, and the exponent of the whole term is (3/4)d² plus linear terms, which is not the form that the q-Gauss sum evaluates.

### [v136 §2] Numerics

`psi_star/v136/rank4.py`, log `run_log.txt` (twenty seconds). T is computed from the rule as written in the notation line, not from (a).

| check | range | result |
|---|---|---|
| (a): T from the rule against the formula with F, P, H | ℓ = 1…4, s ≤ 8, κ ≤ 12, exact at Q = 1/7 | equal |
| (b), (c): rank of the 42 rows (ℓ, s), s ≤ 20, on the 13 columns κ ≤ 25 of one parity; the two basis rows span all rows | exact at Q = 1/7 and at Q = −3/11, both parities | rank 2; true |
| Σ_{s≤60} T_ℓ[s, κ] against h_κ(ℓ) summed as in `psi_star/v125/rank.py` | κ ≤ 12, Q = 1/7 | difference 2·10⁻³⁸ |
| (c) symbolic in Q: A, B from κ of two values of i, tested on the next three | the eight cases below | true |

ChatGPT found the same ranks at Q = 1/7 and Q = 1/5, and checked its symbolic decompositions for κ ≤ 13.

**The polynomials** p_i = P_{i,2i}, p′_i = P_{i+1,2i} in x = 1/Q:

| i | p_i | p′_i |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 1 | 2 |
| 2 | 1 + x² | 2 + x + 2x² |
| 3 | 1 + x² + x³ + x⁴ + x⁶ | 2 + x + 3x² + 2x³ + 3x⁴ + x⁵ + x⁶ |
| 4 | 1 + x² + x³ + 2x⁴ + x⁵ + 2x⁶ + x⁷ + 2x⁸ + x⁹ + x¹⁰ | 2 + x + 3x² + 3x³ + 5x⁴ + 4x⁵ + 5x⁶ + 3x⁷ + 4x⁸ + 2x⁹ + 2x¹⁰ |

(i = 5, 6 are in the log; the coefficients are non-negative.) ChatGPT factored p_i for i ≤ 10 over ℚ: p₄, p₅, p₆ are irreducible, p₇, p₈ have a few cyclotomic factors and one factor of degree 24 and 22.

**The Casoratian** C_i = w_i·w′_{i+1} − w_{i+1}·w′_i: C₀ = Q/((1−Q)⁴(1+Q)²), C₁ = Q²/((1−Q)⁸(1+Q)⁴(1+Q²)(1+Q+Q²)), and C₂ has the numerator Q·(Q⁶ + Q⁴ − 1); ChatGPT reports a factor of degree 13 with nine terms in the numerator of C₃. If w and w′ spanned the solutions of a recurrence of order two with coefficients rational in Q and Qⁱ, the quotients C_{i+1}/C_i would be values of one rational function; the numerators do not look like that. So the two weights should be kept as finite sums.

**Some coefficients** (symbolic in Q):

| ℓ, s, parity of κ | A | B |
|---|---|---|
| 1, 4, even | −Q⁵/(Q)₄ | Q³/((1−Q)(1−Q⁴)) |
| 2, 3, even | Q²/(Q)₃ | −Q/(1−Q) |
| 3, 4, even | −Q⁴(1+Q)/(Q)₄ | Q³(1−Q⁵)/((1−Q)(1−Q³)(1−Q⁴)) |
| 4, 5, even | Q⁹(1+Q)/(Q)₅ | −Q⁸/((1−Q)(1−Q³)(1−Q⁴)) |
| 2, 2, odd | 1 | −(1−Q³)/Q² |
| 3, 3, odd | Q(Q⁴−Q−1)/((1−Q²)(1−Q³)) | (1+Q²)/Q |
| 4, 4, odd | −Q⁵(Q⁴−Q−1)(1−Q)/(Q)₄ | −Q³/(1−Q²) |
| 1, 5, odd | Q⁷(Q³−Q−1)(1−Q)/(Q)₅ | Q⁴(1−Q³)/((1−Q)(1−Q⁴)(1−Q⁵)) |

(The script prints these in factored form; the table rewrites the denominators with the factors 1 − Qⁿ.)

### [v136 §3] Remarks

1. **What a proof needs.** Statement (c) for ℓ = 1 says: for every m ≥ 2 the sequence i ↦ Q^{F}·P_{i+m,2i} is a combination of i ↦ Q^{i²−i}P_{i,2i} and i ↦ Q^{i²−i+1}P_{i+1,2i} with coefficients free of i. This is a relation between three finite double sums, and it should follow from the Pascal relations of the two q-binomials in P, perhaps after finding the right recurrence in M at fixed κ. For the other ℓ the same with the χ_i in P.
2. **The side of s.** For k = 3 the factors in s are terms of the series Z_ℓ, ζ_ℓ, as simple as the weights in κ. Here the coefficients A, B have the denominators (Q)_s and numerators with factors such as Q⁴ − Q − 1 and Q³ − Q − 1 in the basis chosen; another basis of the two-dimensional space may make both sides simpler. This was not examined.
3. **The ranks of v125 §3 (d).** For k = 4 they follow from (b), given the convergence of the sums over s. For k = 5 the same test was not run.
4. **Set aside.** The sum over the innermost index before the coefficient of u_{−κ} is taken is a non-terminating series in the contour variable t of ₄φ₄ type with a relation between its parameters; no transformation was found for it, and the proof of Theorem 125 does not suggest that one is needed. A search for a recurrence of order two in i for h_{2i}(ℓ), with polynomial coefficients of total degree at most 7 in Q and Qⁱ, found none; the Casoratians explain why.

*From `docs/addendum-v137.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136: |Q| < 1 or Q an indeterminate; [n; k] is the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; P_{M,κ} is the finite double sum of Observation M27 (a) for ℓ = 1. With a = n₁ and d = n₁ + n₂ it reads P_{M,κ} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−κd}·[d; 2a]·[M+a; 2d]. For integers i, m with m ≥ 0 put

    K(i, m) = P_{i+m,2i} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−2id}·[d; 2a]·[i+m+a; 2d],
    L(i, m) = Σ_{a,d≥0} Q^{2(a²−ad+d²)−2id}·[d+1; 2a]·[i+m+a; 2d],
    J(i, m) = K(i, m) − L(i, m) = −Σ_{a,d} Q^{2(a²−ad+d²)−2id+d+1−2a}·[d; 2a−1]·[i+m+a; 2d]

(all three vanish for i < −m; the last form is Pascal's rule). C_m = K(0, m), D_m = K(1, m), u_i = K(i, 0), v_i = K(i, 1) − K(i, 0). z is an indeterminate, w = 1/z, and series are elements of ℚ(Q)((z)); 1/(Qw; Q)_{2d} means z^{2d}Q^{−d(2d+1)}/Π_{j=1}^{2d}(1 − zQ^{−j}), expanded in powers of z. For n ≥ 0

    R_n = Σ_{a≥0} Q^{2a²}·wᵃ·[n; 2a],   S_n = −Σ_{a≥1} Q^{2a²−2a+1}·wᵃ·[n; 2a−1],
    F_m = wᵐ·Σ_{d≥0} Q^{(2m+1)d}·R_d/(Qw; Q)_{2d},   H_m = wᵐ·Σ_{d≥0} Q^{(2m+2)d}·S_d/(Qw; Q)_{2d}.

The term with index d of F_m or H_m has order at least 3d/2 − m − 1 in z, so the sums converge in ℚ(Q)((z)).

*From `docs/addendum-v137.md`, §1–§4; text unchanged.*

### [v137 §1] The statements

**Lemma P109 (proved).** Let m ≥ 0.

- (a) *Generating functions.* Σ_{i≥−m} zⁱ·K(i, m) = F_m/(1 − z) and Σ_{i≥−m} zⁱ·J(i, m) = H_m/(1 − z).
- (b) *The polynomials.* R₀ = 1, S₀ = 0, and for d ≥ 1: R_d = R_{d−1} − Q^{d−1}·S_{d−1}, S_d = S_{d−1} − Q^d·w·R_{d−1}. Hence Q^d·S_d = R_d − R_{d+1} and

    (R)  R_{d+1} = (1 + Q)·R_d − Q·(1 − Q^{2d−1}w)·R_{d−1}  (d ≥ 1).

- (c) *The system in m.*

    (a)  F_{m+2} = (1 + Q)·F_{m+1} − Q(1 − Q^{2m+1})·F_m − Q^{2m+2}·H_m + Q·wᵐ(1 − w)(1 − w/Q),
    (b)  H_{m+2} = (1 + Q)·H_{m+1} − Q(1 − Q^{2m+2})·H_m − Q^{2m+4}·F_{m+1}.

- (d) *The two initial relations.*

    (A)  F₁ = F₀ − H₀ − (1 − w),
    (B)  H₁ = (1 + Q)·H₀ − Q²·F₀.

**Theorem 131 (proved, given Lemma P109; with another model).**

- (a) *The system.* For all m ≥ 0 and all i ≥ 0:

    (A)  K(i, 1) = K(i, 0) − J(i, 0),  that is K(i, 1) = L(i, 0),
    (B)  J(i, 1) = (1 + Q)·J(i, 0) − Q²·K(i, 0),
    (a)  K(i, m+2) = (1 + Q)·K(i, m+1) − Q(1 − Q^{2m+1})·K(i, m) − Q^{2m+2}·J(i, m),
    (b)  J(i, m+2) = (1 + Q)·J(i, m+1) − Q(1 − Q^{2m+2})·J(i, m) − Q^{2m+4}·K(i, m+1).

  (B) and (b) hold for all integers i, (a) for i ≥ −m, (A) for i ≠ −1.
- (b) *Two dimensions.* Define a_m, b_m, c_m, e_m ∈ ℤ[Q] by (a₀, b₀, c₀, e₀) = (1, 0, 0, 1), (a₁, b₁, c₁, e₁) = (1, −1, −Q², 1 + Q) and

    a_{m+2} = (1 + Q)a_{m+1} − Q(1 − Q^{2m+1})a_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+2})c_m − Q^{2m+4}a_{m+1},

  and the same two recurrences for (b, e) in place of (a, c). Then for all i, m ≥ 0

    K(i, m) = a_m·K(i, 0) + b_m·J(i, 0),   J(i, m) = c_m·K(i, 0) + e_m·J(i, 0).

- (c) *Rank two.* a_m = C_m and b_m = C_m − D_m, and J(i, 0) = −v_i. So

    K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0))  for all i, m ≥ 0,

  and the array (K(i, m))_{i,m≥0} has rank exactly 2 (its minor at i, m ∈ {0, 1} is 1).
- (d) *Reflection.* K(i, m)(Q) = K(m, i)(1/Q) for all i, m ≥ 0. With (c): K(i, m) = u_i(Q)·u_m(1/Q) + v_i(Q)·v_m(1/Q).
- (e) *The first case.* K(i, 2) = (1 + Q + Q²)·K(i, 1) − Q·K(i, 0).

**Corollary 15 (proved, given Theorem 131 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** For k = 4, ℓ = 1 and all i, m ≥ 0, with w_i, w′_i the weights of v136 §0 item 2 (not the variable w of this addendum):

    T₁[2m, 2i] = A_m·w_i + B_m·w′_i,   A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m},   B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}.

*Proof.* By M27 (a) with χ = 0, T₁[2m, 2i] = Q^{m²+i²−i}·K(i, m)/((Q)_{2i}(Q)_{2m}), and w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}, w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂). Insert Theorem 131 (c). ∎

### [v137 §2] Proof of Lemma P109

Two classical facts are used: Pascal's rule in its two forms [n; k] = [n−1; k] + Q^{n−k}[n−1; k−1] = Q^k[n−1; k] + [n−1; k−1] (n ≥ 1), and Σ_{N≥k} [N; k]·y^N = y^k/(y; Q)_{k+1}.

**(b).** By Pascal's rule, R_d − R_{d−1} = Σ_a Q^{2a²}wᵃ·Q^{d−2a}[d−1; 2a−1] = −Q^{d−1}S_{d−1}, and S_d − S_{d−1} = −Σ_a Q^{2a²−2a+1}wᵃ·Q^{d−2a+1}[d−1; 2a−2]; with a → a + 1 the exponent is 2a² + d and the sum is −Q^d·w·R_{d−1}. Then R_{d+1} = R_d − Q^dS_d = R_d − Q·Q^{d−1}S_{d−1} + Q^{2d}w·R_{d−1} = R_d − Q(R_{d−1} − R_d) + Q^{2d}w·R_{d−1}, which is (R).

**(a).** Let top ∈ {0, 1}. In Σ_{i≥−m} zⁱ Σ_{a,d} Q^{2(a²−ad+d²)−2id}[d+top; 2a][i+m+a; 2d] put n = i + m and y = zQ^{−2d}. Every term has a ≤ 2d (if d ≥ 1 then 2a ≤ d + 1 ≤ 4d; if d = 0 then a = 0), so the sum over n is Σ_{n≥0} yⁿ[n+a; 2d] = y^{2d−a}/(y; Q)_{2d+1}. Here (y; Q)_{2d+1} = (1 − z)·Π_{j=1}^{2d}(1 − zQ^{−j}) = (1 − z)·z^{2d}Q^{−d(2d+1)}(Qw; Q)_{2d}. Collecting the powers, the exponent of Q is 2(a²−ad+d²) + 2md − 2d(2d−a) + d(2d+1) = 2a² + (2m+1)d and the power of z is −m − a. The sum over a is then Σ_a Q^{2a²}wᵃ[d+top; 2a] = R_{d+top}. For top = 0 this is the first formula; the difference of the two is the second, by R_d − R_{d+1} = Q^dS_d.

**(c).** Put ρ_d = R_d/(Qw; Q)_{2d}, σ_d = S_d/(Qw; Q)_{2d} and π_d = (1 − Q^{2d−1}w)(1 − Q^{2d}w) = 1 − (1 + Q^{−1})w·Q^{2d} + Q^{−1}w²·Q^{4d}. By (b), for d ≥ 1: π_dρ_d = ρ_{d−1} − Q^{d−1}σ_{d−1} and π_dσ_d = σ_{d−1} − Q^dw·ρ_{d−1}. Multiply the first by wᵐX^d with X = Q^{2m+1} and sum over d ≥ 0 (all sums converge): the left side is F_m − (1 + Q^{−1})F_{m+1} + Q^{−1}F_{m+2}, the right side is wᵐπ₀ + X·F_m − X·H_m with π₀ = (1 − w/Q)(1 − w). This is (a). Multiply the second by wᵐX^d with X = Q^{2m+2}: the left side is H_m − (1 + Q^{−1})H_{m+1} + Q^{−1}H_{m+2}, the right side X·H_m − Q·X·F_{m+1} (σ₀ = 0). This is (b).

**(d).** *(A).* By Q^dS_d = R_d − R_{d+1}, F₀ − F₁ − H₀ = Σ_{d≥0} Q^d(R_{d+1} − Q^{2d}w·R_d)/(Qw; Q)_{2d}. The term d = 0 is 1 − w. For d ≥ 1 the term is G_{d+1} − G_d with

    G_d = z·Q^{1−d}·(R_d − R_{d−1})/(Qw; Q)_{2d−2}.

Indeed, with x = Q^d and (R), the term times (Qw; Q)_{2d} is x(1 + Q − x²w)R_d − x(Q − x²w)R_{d−1}; G_{d+1}(Qw; Q)_{2d} = (z/x)(Q·R_d − (Q − x²w)R_{d−1}) and G_d(Qw; Q)_{2d} = (zQ/x)(R_d − R_{d−1})(1 − x²w/Q)(1 − x²w). The coefficients of R_d agree: (zQ/x)(1 − (1 − x²w/Q)(1 − x²w)) = x(1 + Q) − x³w. Those of R_{d−1} agree: (z/x)(Q − x²w)(−1 + 1 − x²w) = −x(Q − x²w). Now G₁ = 0 since R₁ = R₀, and G_d has order at least 3d/2 − 2 in z, so Σ_{d≥1} = 0.

*(B).* H₁ − (1 + Q)H₀ + Q²F₀ = Σ_{d≥0} Q^d[(Q^{2d}w − 1 − Q)(R_d − R_{d+1}) + Q²R_d]/(Qw; Q)_{2d}. The term d = 0 is Q². For d ≥ 1 the term is G_{d+1} − G_d with

    G_d = [Q^{2−d}·z·(R_d − R_{d−1}) + Q^{d+1}·R_{d−1}]/(Qw; Q)_{2d−2}.

With x = Q^d and (R), the term times (Qw; Q)_{2d} is Qx(1 + 2Q − x²w)R_d − x(1 + Q − x²w)(Q − x²w)R_{d−1}; G_{d+1}(Qw; Q)_{2d} = (Qz/x)(Q·R_d − (Q − x²w)R_{d−1}) + Q²x·R_d and G_d(Qw; Q)_{2d} = [(Q²z/x)(R_d − R_{d−1}) + Qx·R_{d−1}](1 − x²w/Q)(1 − x²w). Coefficients of R_d: Q²z/x + Q²x − (Q²z/x)(1 − x²w/Q)(1 − x²w) = Qx(1 + 2Q − x²w). Coefficients of R_{d−1}: (Q − x²w)[−Qz/x + (Qz/x − x)(1 − x²w)] = −x(1 + Q − x²w)(Q − x²w). Here the lower end does not vanish: G₁ = Q². At the upper end G_d → 0 in ℚ(Q)((z)) (order at least 3d/2 − 2 in z). So Σ_{d≥1} = −Q², and with the term d = 0 the whole sum is 0. ∎

### [v137 §3] Proof of Theorem 131

**(a).** Divide the four relations of Lemma P109 (c), (d) by 1 − z and compare the coefficients of zⁱ, using Lemma P109 (a). The inhomogeneous terms are Q·wᵐ(1 − w)(1 − w/Q)/(1 − z) = w^{m+2} − Q·w^{m+1} and −(1 − w)/(1 − z) = w; they touch only the coefficients of z^{−m−2}, z^{−m−1} and of z^{−1}.

**(b).** Induction on m with (a): m = 0 is trivial, m = 1 is (A), (B), and the step is (a), (b), whose coefficients do not depend on i.

**(c).** K(0, 0) = K(0, 1) = K(1, 0) = 1 and K(1, 1) = 2 from the definition (for K(1, 1) the terms (a, d) = (0, 0), (0, 1)). By (A), J(i, 0) = K(i, 0) − K(i, 1) = −v_i, so J(0, 0) = 0 and J(1, 0) = −1. Put i = 0 and i = 1 in (b): C_m = a_m and D_m = a_m − b_m.

**(d).** [n; k] at 1/Q is Q^{−k(n−k)}[n; k]. In the summand of K(m, i) at 1/Q the exponent becomes −2(a²−ad+d²) + 2md − 2a(d − 2a) − 2d(i + m + a − 2d) = 2(a²−ad+d²) − 2id, the exponent of K(i, m), with the same two binomials.

**(e).** (a) at m = 0 with J(i, 0) = K(i, 0) − K(i, 1). ∎

### [v137 §4] Contiguous relations of the family

For integers δ, κ, M and ε ∈ {0, 1} put

    P^{(ε,δ)}_{M,κ} = Σ_{a≥0, d≥2a} Q^{E}·[d+ε; 2a+ε]·[M+a+ε+δ; 2d+ε+δ],   E = E_{ε,δ}(a, d; κ) = 2(a²−ad+d²) + (ε−δ)a + (ε+2δ−κ)d.

For ε, δ ∈ {0, 1} with δ ≤ ε these are the sums P^{(ℓ)}_{M,κ} of v136 (χ₁ = ε, χ₂ = δ); K(i, m) = P^{(0,0)}_{i+m,2i}. The sum is empty for M < 0.

**Lemma P110 (proved).**

- (C1) P^{(ε,δ)}_{M+1,κ} = P^{(ε,δ)}_{M,κ} + Q^{M+1}·P^{(ε,δ−1)}_{M+1,κ} for M ≥ −ε − δ.
- (C2) P^{(1,δ)}_{M,κ} = P^{(0,δ+1)}_{M,κ} + Q^{3+2δ−κ}·P^{(1,δ+2)}_{M−2,κ}.
- (C3) P^{(0,δ)}_{M,κ} = Q^{6+3δ−2κ}·P^{(1,δ+3)}_{M−3,κ} + Q^{2+2δ−κ}·P^{(0,δ+2)}_{M−2,κ} + [M+δ; δ].
- (C4) For i ≥ 0: v_i = Q^{i+1}·P^{(0,−1)}_{i+1,2i} = Q^{2−2i}·P^{(1,1)}_{i−1,2i}; the second equality is proved, given Theorem 131 (a), relation (A).

*Proof.* (C1): Pascal's rule [n+1; k] = [n; k] + Q^{n+1−k}[n; k−1] on the second binomial, n = M + a + ε + δ, k = 2d + ε + δ, and E_{ε,δ} + a − 2d = E_{ε,δ−1}. The rule fails only for n + 1 = k = 0, which needs M + 1 + a = 2d = −ε − δ and is excluded by M ≥ −ε − δ. (C2), (C3): Pascal's rule [n; k] = Q^{n−k}[n−1; k−1] + [n−1; k] on the first binomial, n = d + ε, k = 2a + ε. In the first part E_{ε,δ} + d − 2a = E_{ε−1,δ+1} with the same second binomial. In the second part put d → d + 1: E_{ε,δ}(a, d+1; κ) = E_{ε,δ+2}(a, d; κ) + 2 + ε + 2δ − κ and the binomials are those of P^{(ε,δ+2)}_{M−2,κ} (the new term d = 2a − 1 vanishes). For ε = 1 always n ≥ 1; this is (C2). For ε = 0 the term a = d = 0 is not covered by the rule and gives [M+δ; δ]; the first part is the sum with ε = −1 over a ≥ 1, and (a, d) → (a + 1, d + 2) turns it into Q^{6+3δ−2κ}·P^{(1,δ+3)}_{M−3,κ} (the exponents: E_{−1,δ+1}(a+1, d+2; κ) = E_{1,δ+3}(a, d; κ) + 6 + 3δ − 2κ). This is (C3). (C4): the first equality is (C1) at (ε, δ, M, κ) = (0, 0, i, 2i). For the second, d → d + 1 gives P^{(0,−2)}_{i+2,2i} = Q^{−2i−2}·L(i, 0), and (C3) at δ = −2, M = i + 2, κ = 2i gives L(i, 0) = Q^{2−2i}·P^{(1,1)}_{i−1,2i} + K(i, 0); by (A), L(i, 0) − K(i, 0) = v_i. ∎

P^{(1,1)}_{M,κ} is the sum of ℓ = 3 (and of ℓ = 4) in v136. So the second weight of ℓ = 1 is, up to a power of Q, the first term (s = 0) of ℓ = 3.

*From `docs/addendum-v138.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2, of v136 and of v137: [n; k] the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; P_{M,κ} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−κd}·[d; 2a]·[M+a; 2d] (ℓ = 1); w = 1/z; series in ℚ(Q)((z)); R_n, S_n and the recurrence (R) as in v137 (Lemma P109 (b)), so Q^d·S_d = R_d − R_{d+1} = −Q·R_d + (Q − Q^{2d}w)·R_{d−1}. For integers i, m with m ≥ 0 put

    K°(i, m) = P_{i+m+1,2i+1} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−(2i+1)d}·[d; 2a]·[i+m+1+a; 2d],
    L°(i, m) = the same with [d+1; 2a] in place of [d; 2a],   J°(i, m) = K°(i, m) − L°(i, m)

(all vanish for i < −m − 1), U_i = K°(i, 0) = P_{i+1,2i+1}, V_i = K°(i, 1) = P_{i+2,2i+1}, and

    ℱ_m = w^{m+1}·Σ_{d≥0} Q^{(2m+2)d}·R_d/(Qw; Q)_{2d},   ℋ_m = w^{m+1}·Σ_{d≥0} Q^{(2m+3)d}·S_d/(Qw; Q)_{2d}.

*From `docs/addendum-v138.md`, §1–§3; text unchanged.*

### [v138 §1] The statements

**Lemma P111 (proved, given Lemma P109 of v137).** Let m ≥ 0.

- (a) *Generating functions.* Σ_{i≥−m−1} zⁱ·K°(i, m) = ℱ_m/(1 − z) and Σ_{i≥−m−1} zⁱ·J°(i, m) = ℋ_m/(1 − z).
- (b) *The system in m.*

    ℱ_{m+2} = (1 + Q)·ℱ_{m+1} − Q(1 − Q^{2m+2})·ℱ_m − Q^{2m+3}·ℋ_m + Q·w^{m+1}(1 − w)(1 − w/Q),
    ℋ_{m+2} = (1 + Q)·ℋ_{m+1} − Q(1 − Q^{2m+3})·ℋ_m − Q^{2m+5}·ℱ_{m+1}.

- (c) *The certificate.* For any c₃, c₄ put c₁ = c₄(Q³ − 1 − Q⁻¹) + c₃(Q − 1 − Q⁻¹) and c₂ = c₄(Q + Q⁻¹) + c₃Q⁻¹. For d ≥ 1 let T_d = [c₁Q^{2d}R_d + c₂wQ^{4d}R_d + c₃Q^{3d}S_d + c₄wQ^{5d}S_d]/(Qw; Q)_{2d}, the term with index d of (c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w. Then T_d = G_{d+1} − G_d with

    G_d = [−(c₃ + c₄)·z·R_d + (c₄·Q^{2d+1} + (c₃ + c₄)·Q·z)·R_{d−1}]/(Qw; Q)_{2d−2}.

- (d) *The two initial relations.*

    (A°)  Q·ℋ₀ = (1 + Q − Q²)·ℱ₀ − ℱ₁ + (w − 1)(w + Q² − Q),
    (B°)  Q·ℋ₁ = (1 + Q − Q⁴)·ℱ₀ − (1 + Q²)·ℱ₁ + (w − 1)((1 + Q²)w + Q² − Q).

**Theorem 132 (proved, given Lemma P111; with another model).**

- (a) *The system.* For all m ≥ 0 and all i ≥ 0:

    (A°)  Q·J°(i, 0) = (1 + Q − Q²)·K°(i, 0) − K°(i, 1),
    (B°)  Q·J°(i, 1) = (1 + Q − Q⁴)·K°(i, 0) − (1 + Q²)·K°(i, 1),
    (a°)  K°(i, m+2) = (1 + Q)·K°(i, m+1) − Q(1 − Q^{2m+2})·K°(i, m) − Q^{2m+3}·J°(i, m),
    (b°)  J°(i, m+2) = (1 + Q)·J°(i, m+1) − Q(1 − Q^{2m+3})·J°(i, m) − Q^{2m+5}·K°(i, m+1).

  (b°) holds for all integers i, (a°) for i ≥ −m − 1, (A°) and (B°) for i ≠ −1, −2.
- (b) *Two dimensions.* Define A_m, B_m, c_m, e_m ∈ ℤ[Q] by (A₀, B₀) = (1, 0), (A₁, B₁) = (0, 1), (c₀, e₀) = (1 + Q − Q², −1), (c₁, e₁) = (1 + Q − Q⁴, −1 − Q²) and

    A_{m+2} = (1 + Q)A_{m+1} − Q(1 − Q^{2m+2})A_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+3})c_m − Q^{2m+6}A_{m+1},

  and the same for (B, e) in place of (A, c). Then for all i, m ≥ 0

    K°(i, m) = A_m·U_i + B_m·V_i,   Q·J°(i, m) = c_m·U_i + e_m·V_i.

- (c) *Rank two.* U₀ = 1, V₀ = 1 + Q, U₁ = 1 + Q⁻¹, V₁ = Q + 3 + Q⁻¹, with determinant 1; so the array (K°(i, m))_{i,m≥0} has rank exactly 2, and A_m = V₁·K°(0, m) − V₀·K°(1, m), B_m = K°(1, m) − U₁·K°(0, m).
- (d) *Reflection.* K°(i, m)(Q) = K°(m, i)(1/Q) for all i, m ≥ 0.

**Corollary 16 (proved, given Theorem 132 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** For k = 4, ℓ = 1 and all i, m ≥ 0, with v_i, v′_i the weights of v136 §0 item 2:

    T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i,   A°_m = Q^{m²+m}(Q)₁·A_m/(Q)_{2m+1},   B°_m = Q^{m²+m−2}(Q)₃·B_m/(Q)_{2m+1}.

*Proof.* By M27 (a) with χ = 0, s = 2m + 1, κ = 2i + 1 and M = i + m + 1 the exponent is F = m² + m + i², so T₁[2m+1, 2i+1] = −Q^{m²+m+i²}·K°(i, m)/((Q)_{2i+1}(Q)_{2m+1}); and v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁), v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃). Insert Theorem 132 (b). ∎

With Corollary 15 of v137 this gives parts (b), (c) of Observation M27 for ℓ = 1 (given its part (a)).

### [v138 §2] Proof of Lemma P111

**(a).** As Lemma P109 (a) of v137, with n = i + m + 1 in place of i + m: the sum over n is the same, the factor Q^{−(2i+1)d} = Q^{−d}·Q^{−2(n−m−1)d} gives the exponent 2a² + (2m+3)d − d = 2a² + (2m+2)d of Q and the power z^{−m−1−a}. For L° the sum over a gives R_{d+1}, and R_d − R_{d+1} = Q^dS_d.

**(b).** With ρ_d, σ_d, π_d as in the proof of Lemma P109 (c): π_dρ_d = ρ_{d−1} − Q^{d−1}σ_{d−1} and π_dσ_d = σ_{d−1} − Q^dw·ρ_{d−1} for d ≥ 1. Multiply the first by w^{m+1}X^d with X = Q^{2m+2} and sum: ℱ_m − (1 + Q⁻¹)ℱ_{m+1} + Q⁻¹ℱ_{m+2} = w^{m+1}π₀ + X·ℱ_m − X·ℋ_m. Multiply the second by w^{m+1}X^d with X = Q^{2m+3}: ℋ_m − (1 + Q⁻¹)ℋ_{m+1} + Q⁻¹ℋ_{m+2} = X·ℋ_m − Q·X·ℱ_{m+1}.

**(c)** (the proof in this form is ChatGPT's). Write x = Q^d, y = x²w, C = c₃ + c₄, and use (Qw; Q)_{2d} as the common denominator; (Qw; Q)_{2d}/(Qw; Q)_{2d−2} = (1 − y/Q)(1 − y). By Q^dS_d = −Q·R_d + (Q − y)R_{d−1}, the numerator of T_d is n₁R_d + n₂R_{d−1} with

    n₁ = x²(c₁ − Qc₃) + x²y(c₂ − Qc₄) = (x²/Q)·[c₃(y − Q − 1) + c₄(Q⁴ − Q − 1 + y)],   n₂ = x²(c₃ + c₄y)(Q − y).

The numerator of G_{d+1} − G_d is N_{d+1} − N_d(1 − y/Q)(1 − y) with N_{d+1} = −C·z·R_{d+1} + (c₄Q³x² + CQz)R_d and N_d = −C·z·R_d + (c₄Qx² + CQz)R_{d−1}. Insert (R) in the form R_{d+1} = (1 + Q)R_d − (Q − y)R_{d−1}. The coefficient of R_{d−1} is (Q − y)·[Cz − (c₄x² + Cz)(1 − y)] = (Q − y)·x²(c₃ + c₄y) = n₂ (zy = x²). The coefficient of R_d is −Cz(1 + Q) + c₄Q³x² + CQz + Cz(1 − y/Q)(1 − y) = c₄Q³x² − Cx²(1 + 1/Q) + Cx²y/Q = n₁.

**(d).** The term d = 0 of (c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w is c₁ + c₂w (S₀ = 0). G₁ = c₄Q³ − C(1 − Q)z, and G_d has order at least 3d/2 − 2 in z, so G_d → 0 and Σ_{d≥1} T_d = −G₁. Hence

    Q·(c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁) = Qw(c₁ + c₂w − G₁) = (w − 1)·[c₃(w + Q² − Q) + c₄((1 + Q²)w + Q² − Q)].

(c₃, c₄) = (1, 0) is (A°), (0, 1) is (B°). ∎

*How the certificate was found (derivation).* For a general combination of the four series and G_d = [α(x)R_d + β(x)R_{d−1}]/(Qw; Q)_{2d−2}, comparing the coefficients of R_{d−1} gives α in terms of β, and those of R_d a q-difference equation for β whose solutions of the needed shape are b₀x² + b₋₁z. Matching the four powers of y gives b₀ = Qc₄, b₋₁ = Q(c₃ + c₄) and the two conditions on c₁, c₂; c₃, c₄ stay free. So, within this ansatz for β, the telescoping relations between ℱ₀, ℱ₁, ℋ₀, ℋ₁ form a two-parameter family, which is what cuts the four dimensions of (b) down to two. This is a derivation: other shapes of β were not excluded here. The proof of Theorem 132 uses only the certificate, not this count. Round 13d of the stress test (`docs/psi-star-stress-test-v13d.md`) computed the solution space for α, β in a box of monomials x⁰…x⁶, z⁻³…z³ and found dimension exactly 2.

### [v138 §3] Proof of Theorem 132

**(a).** Divide the relations of Lemma P111 (b), (d) by 1 − z and compare the coefficients of zⁱ with Lemma P111 (a). The inhomogeneous terms are Q·w^{m+1}(1 − w)(1 − w/Q)/(1 − z) = w^{m+3} − Q·w^{m+2}, (w − 1)(w + Q² − Q)/(1 − z) = w² + (Q² − Q)w and (w − 1)((1 + Q²)w + Q² − Q)/(1 − z) = (1 + Q²)w² + (Q² − Q)w; they touch only negative powers of z.

**(b).** Induction on m: m = 0, 1 are the definitions of U, V and (A°), (B°); the step is (a°), (b°) (multiply (b°) by Q).

**(c).** The four values from the definition (for V₁ = P_{3,3} the terms (a, d) = (0, 0), (0, 1), (1, 2)); then (b) at i = 0, 1 and Cramer's rule with determinant 1.

**(d).** As Theorem 131 (d): in the summand of K°(m, i) at 1/Q the exponent becomes −2(a²−ad+d²) + (2m+1)d − 2a(d − 2a) − 2d(i + m + 1 + a − 2d) = 2(a²−ad+d²) − (2i+1)d. ∎

*From `docs/addendum-v139.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2, of v136, v137 and v138: [n; k] the Gaussian binomial in Q; P^{(ε,δ)}_{M,κ} the family of v137 §4, so that the sums of Observation M27 (a) are P^{(0,0)} for ℓ = 1, P^{(1,0)} for ℓ = 2 and P^{(1,1)} for ℓ = 3, 4; K, J, a_m, b_m, c_m, e_m as in Theorem 131; K°, J°, U_i, V_i, A_m, B_m as in Theorem 132, and c°_m, e°_m for the sequences c_m, e_m there; E = 2(a²−ad+d²). J°(i, −1) is defined by the same sum as J°(i, m), with m = −1. Coefficients:

    g_m = Q^{−m−2}(c_m − c_{m+1}),  h_m = Q^{−m−2}(e_m − e_{m+1})  (m ≥ 0),
    g°₀ = 1, h°₀ = 0,  g°_m = Q^{−m−2}(c°_{m−1} − c°_m),  h°_m = Q^{−m−2}(e°_{m−1} − e°_m)  (m ≥ 1).

*From `docs/addendum-v139.md`, §1–§3; text unchanged.*

### [v139 §1] The statements

**Lemma P112 (proved, given Lemma P111 of v138).** Put ℋ₋₁ = Σ_{d≥0} Q^d·S_d/(Qw; Q)_{2d}. Then Σ_{i≥0} zⁱ·J°(i, −1) = ℋ₋₁/(1 − z), and ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w). Hence J°(i, −1) = J°(i, 0) + Q·U_i for all i ≥ 0.

**Theorem 133 (proved, given Theorems 131, 132 and Lemma P112; with another model).**

- (a) *Termwise.* For all integers i and all m ≥ 0:

    (E)  P^{(1,0)}_{i+m,2i} = Q^{i−m−2}·(J(i, m) − J(i, m+1)),
    (O)  P^{(1,0)}_{i+m,2i+1} = Q^{i−m−1}·(J°(i, m−1) − J°(i, m)).

- (b) *In the spaces of ℓ = 1.* For all i, m ≥ 0:

    P^{(1,0)}_{i+m,2i} = Qⁱ·(g_m·K(i, 0) + h_m·J(i, 0)),   P^{(1,0)}_{i+m,2i+1} = Qⁱ·(g°_m·U_i + h°_m·V_i).

  In particular (O₀): P^{(1,0)}_{i,2i+1} = Qⁱ·U_i.
- (c) *Rank.* Both arrays (over i, m ≥ 0) have rank exactly 2; the minors at i, m ∈ {0, 1} are Q² (even κ) and 1 (odd κ).

**Theorem 134 (proved, given Theorem 133 and Lemma P110 of v137).**

- (a) For all κ and all M ≥ 0:

    (★)  P^{(1,1)}_{M−2,κ} = Q^{κ−1}·[Q^{−M}·(P^{(1,0)}_{M,κ} − P^{(1,0)}_{M−1,κ}) − P^{(0,0)}_{M,κ}].

- (b) For all i ≥ 0 and n ≥ −1:

    P^{(1,1)}_{i+n,2i} = Q^{2i}·(G_n·K(i, 0) + H_n·J(i, 0)),   G_n = Q^{−n−3}(g_{n+2} − g_{n+1}) − Q^{−1}a_{n+2},  H_n = Q^{−n−3}(h_{n+2} − h_{n+1}) − Q^{−1}b_{n+2},
    P^{(1,1)}_{i+n,2i+1} = Q^{2i}·(G°_n·U_i + H°_n·V_i),   G°_n = Q^{−n−2}(g°_{n+2} − g°_{n+1}) − A_{n+1},  H°_n = Q^{−n−2}(h°_{n+2} − h°_{n+1}) − B_{n+1}.

- (c) Both arrays have rank exactly 2; the minors at i, n ∈ {0, 1} are Q⁴ − Q² − Q (even κ) and −Q (odd κ).

**Corollary 17 (proved, given Theorems 131, 132, 133, 134 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** Let k = 4. For every ℓ and s there are rational functions of Q, free of i, with

    T_ℓ[s, 2i] = A_{ℓ,s}·w_i + B_{ℓ,s}·w′_i,   T_ℓ[s, 2i+1] = A°_{ℓ,s}·v_i + B°_{ℓ,s}·v′_i   for all i ≥ 0,

with w, w′, v, v′ the four weights of v136. These are parts (b) and (c) of Observation M27 (the dimension is 2 by Theorems 131 (c), 132 (c)).

### [v139 §2] Proof of Lemma P112 and Theorem 133

**Lemma P112** (the argument is ChatGPT's). The proof of Lemma P111 (a) uses only n = i + m + 1 ≥ 0 and a ≤ 2d, so it holds for m = −1 with the sum over i ≥ 0; the term with index d of ℋ₋₁ has order at least 3d/2 − 1/2 in z. The second relation of Lemma P111 (b) is derived term by term in d and holds for m = −1 as well: ℋ₁ = (1 + Q)ℋ₀ − Q(1 − Q)ℋ₋₁ − Q³ℱ₀. From (A°), (B°): Q·ℋ₁ − (1 + Q²)·Q·ℋ₀ = −Q³ℱ₀ + Q³(1 − Q)(w − 1), that is ℋ₁ − (1 + Q²)ℋ₀ + Q²ℱ₀ = Q²(1 − Q)(w − 1). The difference of the two relations, divided by Q(1 − Q), is ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w). Divide by 1 − z: Q(1 − w)/(1 − z) = −Q·w touches only z^{−1}. ∎

**Theorem 133 (a).** With a → a + 1 in the last form of J (notation of v137): J(i, m) = −Σ_{a,d≥0} Q^{E+2a+1−d−2id}·[d; 2a+1]·[i+m+a+1; 2d]. By Pascal's rule [n+1; k] − [n; k] = Q^{n+1−k}[n; k−1],

    J(i, m) − J(i, m+1) = Σ Q^{E+2a+1−d−2id}·Q^{i+m+a+2−2d}·[d; 2a+1]·[i+m+a+1; 2d−1].

Put d → d + 1 (E becomes E − 2a + 4d + 2): the exponent is E + a + (1 − 2i)d + (m + 2 − i) and the binomials are [d+1; 2a+1]·[i+m+a+1; 2d+1], the summand of P^{(1,0)}_{i+m,2i} times Q^{m+2−i}. This is (E). In the same way J°(i, m) = −Σ Q^{E+2a+1−2d−2id}·[d; 2a+1]·[i+m+a+2; 2d], the difference J°(i, m−1) − J°(i, m) has the factor Q^{i+m+a+2−2d}·[i+m+a+1; 2d−1], and d → d + 1 gives the exponent E + a − 2id + (m + 1 − i) with the binomials of P^{(1,0)}_{i+m,2i+1}. This is (O).

**(b).** Insert Theorem 131 (b) in (E), and Theorem 132 (b) in (O) for m ≥ 1. For m = 0, (O) and Lemma P112 give P^{(1,0)}_{i,2i+1} = Q^{i−1}·Q·U_i.

**(c).** Rank at most 2 by (b). The four values at i, m ≤ 1 from the definition: 1, 1 + Q, 1 + Q, 1 + 2Q + 2Q² (even κ), with determinant Q²; for odd κ, by (b), the columns m = 0, 1 are QⁱU_i and Q^{i−1}((Q² − 1)U_i + V_i), with determinant U₀V₁ − U₁V₀ = 1. ∎

### [v139 §3] Proof of Theorem 134 and Corollary 17

**Theorem 134 (a).** (C1) of Lemma P110 at (ε, δ) = (1, 0), with M − 1 in place of M (allowed for M − 1 ≥ −1): P^{(1,0)}_{M,κ} = P^{(1,0)}_{M−1,κ} + Q^M·P^{(1,−1)}_{M,κ}. (C2) at δ = −1: P^{(1,−1)}_{M,κ} = P^{(0,0)}_{M,κ} + Q^{1−κ}·P^{(1,1)}_{M−2,κ}. Eliminate P^{(1,−1)}.

**(b).** Even κ = 2i, M = i + n + 2: P^{(0,0)}_{M,2i} = K(i, n+2) = a_{n+2}K(i, 0) + b_{n+2}J(i, 0), and P^{(1,0)}_{i+m,2i} for m = n + 2, n + 1 ≥ 0 by Theorem 133 (b); the powers are Q^{2i−1}·Q^{−i−n−2}·Qⁱ = Q^{2i−n−3}. Odd κ = 2i + 1: P^{(0,0)}_{M,2i+1} = K°(i, n+1) = A_{n+1}U_i + B_{n+1}V_i, and the powers are Q^{2i}·Q^{−i−n−2}·Qⁱ.

**(c).** Rank at most 2 by (b); the minors by the script (group 3). ∎

**Corollary 17.** By M27 (a), T_ℓ[s, κ] = (−1)ˢQ^F·P^{(χ₁,χ₂)}_{M,κ}/((Q)_κ(Q)_s) with M = (s + κ − χ)/2. In F, M² − Mκ = ((s − χ)² − κ²)/4 has no product of s and κ, and the other terms are linear in s and in κ; so F = f_ℓ(κ) + g_ℓ(s) with f_ℓ(κ) = κ²/4 − κ(1 + χ₁ + χ₂)/2. By Theorems 131 to 134, as a function of i the sum P^{(χ₁,χ₂)}_{M,κ} is Q^{(χ₁+χ₂)i} times a combination, with coefficients free of i, of K(i, 0), K(i, 1) for κ = 2i and of U_i, V_i for κ = 2i + 1. For κ = 2i: f_ℓ(2i) + (χ₁ + χ₂)i = i² − i, the exponent in w_i, w′_i. For κ = 2i + 1: f_ℓ(2i+1) + (χ₁ + χ₂)i = i² plus a constant, the exponent in v_i, v′_i. The ranges fit: for ℓ = 2 the sums are P^{(1,0)}_{i+m,κ} with m ≥ 0; for ℓ = 3, 4 they are P^{(1,1)}_{i+n,κ} with n ≥ −1 (n = −1 occurs for s = 0 with ℓ = 3 and even κ, for s = 1 with ℓ = 4 and even κ, and for s = 0 with ℓ = 4 and odd κ). ∎

*From `docs/addendum-v140.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136: for k = 4 and 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i], χ = χ₁ + χ₂ + χ₃; the rule R_{4,ℓ} is the sum over 0 ≤ n₁ ≤ n₂ ≤ m and 0 ≤ j ≤ c of

    Q^{e₀}·[n₂−n₁+c₁; c₁]·[m−n₂+c₂; c₂]/(Q)_c · (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},

c₁ = 2n₁ + χ₁, c₂ = 2(n₁+n₂) + χ₁ + χ₂, c = 2(n₁+n₂+m) + χ, e₀ = −Σ(n_i² + n_i) − (n₂−n₁)c₁ − (m−n₂)c₂ + mc (n₃ = m); T_ℓ[s, κ] is the sum of all terms with j = s and c − j = κ. F, H and P^{(ℓ)}_{M,κ} as in Observation M27 (a).

*From `docs/addendum-v140.md`, §1–§2; text unchanged.*

### [v140 §1] The statement

**Theorem 135 (proved; the proof is by another model).** Let k = 4, 1 ≤ ℓ ≤ 4, s, κ ≥ 0. If s + κ − χ is odd or negative, T_ℓ[s, κ] = 0. Otherwise, with M = (s + κ − χ)/2,

    T_ℓ[s, κ] = (−1)ˢ·Q^{F}·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s),

    F = M² + M(χ₁ + χ₂ + 2χ₃ − κ) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ − κχ + κ(κ−1)/2,
    P^{(ℓ)}_{M,κ} = Σ_{0≤n₁≤n₂, n₁+2n₂≤M} Q^{H}·[n₁+n₂+χ₁; n₂−n₁]·[M+n₁+χ₁+χ₂; M−n₁−2n₂],
    H = 2n₁² + 2n₁n₂ + 2n₂² + (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂.

### [v140 §2] Proof

**The terms.** j = s and c − j = κ give c = s + κ, so 2(n₁ + n₂ + m) = s + κ − χ: there are no terms unless this is even and non-negative, and then n₁ + n₂ + m = M. Eliminate m = M − n₁ − n₂; the condition n₂ ≤ m becomes n₁ + 2n₂ ≤ M, so the terms are indexed by 0 ≤ n₁ ≤ n₂ with n₁ + 2n₂ ≤ M. The condition j ≤ c is κ ≥ 0.

**The binomials.** By the symmetry [n; k] = [n; n−k]: [n₂−n₁+c₁; c₁] = [n₁+n₂+χ₁; n₂−n₁], and m − n₂ + c₂ = M + n₁ + χ₁ + χ₂ with m − n₂ = M − n₁ − 2n₂, so [m−n₂+c₂; c₂] = [M+n₁+χ₁+χ₂; M−n₁−2n₂]. Further [c; s]/(Q)_c = 1/((Q)_s(Q)_κ), the sign is (−1)ˢ, and u_{j−c} = u_{−κ}.

**The exponent.** It is e₀ + s(s−1)/2 + (1−m)s, and the claim is

    e₀ + s(s−1)/2 + (1 − m)s = F + H + ½·Σ_r χ_r(χ_r − 1)   (m = M − n₁ − n₂, s = 2M + χ − κ),

an identity of polynomials in n₁, n₂, M, κ, χ₁, χ₂, χ₃; the last sum vanishes for χ_r ∈ {0, 1}. Write a = n₁, b = n₂.

- −(b − a)c₁ − (m − b)c₂ = 2a² + 2b² + χ₁a + χ₂b − 2m(a + b) − m(χ₁ + χ₂) (the terms ∓2ab and ∓χ₁b cancel). With −Σ(n_i² + n_i) and mc = m(2M + χ), and 2M − 2(a + b) = 2m: e₀ = a² + b² − a − b + χ₁a + χ₂b + m² + m(χ₃ − 1).
- Add s(s−1)/2 + (1 − m)s: the exponent is a² + b² − a − b + χ₁a + χ₂b + m² − m(1 − χ₃ + s) + s(s+1)/2.
- Insert m = M − a − b: the quadratic part in a, b is 2a² + 2ab + 2b²; the coefficient of a is χ₁ − χ₃ − 2M + s = 2χ₁ + χ₂ − κ, that of b is χ₂ − χ₃ − 2M + s = χ₁ + 2χ₂ − κ. This is H.
- What remains is M² − M(1 − χ₃ + s) + s(s+1)/2. With s = 2M + t, t = χ − κ: it is M² + M(χ₃ + χ − κ) + (t² + t)/2, and (t² + t)/2 = (χ² + χ)/2 − κχ + κ(κ−1)/2. Since χ² = Σχ_r² + 2(χ₁χ₂ + χ₁χ₃ + χ₂χ₃), (χ² + χ)/2 = χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ + ½Σχ_r(χ_r − 1). This is F plus the last sum. ∎

*From `docs/addendum-v141.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136 to v140: k = 4, 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i]; u_j ∈ ℚ[[Q]] the lattice values of k = 1; the rule R_{4,ℓ} and its terms as in v140; T_ℓ[s, κ], F, M as in Theorem 135; K, J, a_m, b_m, c_m, e_m (Theorem 131), K°, U_i, V_i, A_m, B_m, c°_m, e°_m (Theorem 132), g_m, h_m, g°_m, h°_m, G_n, H_n, G°_n, H°_n (Theorems 133, 134). ord is the order in Q of a Laurent series. New here: the four lattice sums

    𝔏₁ = Σ_{i≥0} Q^{i²−i}·K(i, 0)·u_{−2i}/(Q)_{2i},   𝔏₂ = Σ_{i≥0} Q^{i²−i}·J(i, 0)·u_{−2i}/(Q)_{2i},
    𝔏₃ = Σ_{i≥0} Q^{i²}·U_i·u_{−2i−1}/(Q)_{2i+1},   𝔏₄ = Σ_{i≥0} Q^{i²}·(V_i − (1 + Q)U_i)·u_{−2i−1}/(Q)_{2i+1},

and, for the minimal model M(5,9), N(ρ, σ) = Σ_{n∈ℤ} [Q^{n(45n+9ρ−5σ)} − Q^{(5n+ρ)(9n+σ)}], the numerator of its character χ_{ρ,σ} (1 ≤ ρ ≤ 4, 1 ≤ σ ≤ 8; N(ρ, σ) = N(5−ρ, 9−σ)): χ_{ρ,σ} is N(ρ, σ)/(Q)∞ times a power of Q.

In terms of the weights of v136: Q^{i²−i}K(i, 0)/(Q)_{2i} = w_i, Q^{i²−i}J(i, 0)/(Q)_{2i} = w_i − Q⁻¹(Q)₂·w′_i, Q^{i²}U_i/(Q)_{2i+1} = −(Q)₁·v_i, Q^{i²}V_i/(Q)_{2i+1} = −Q⁻²(Q)₃·v′_i.

*From `docs/addendum-v141.md`, §1–§2; text unchanged.*

### [v141 §1] The statements

**Lemma P113 (proved, given Theorems 131 and 132).**

- (a) With (g, α, β) as in the table of Theorem 136 (b): ord(Q^g·α) and ord(Q^g·β) are at least s²/4 − s − 5.
- (b) The degrees in Q of K(0, m) and K(1, m) are at most 2m²/3, those of K°(0, m) and K°(1, m) at most (2/3)(m + ½)². Hence ord(Q^{i²−i}K(i, 0)), ord(Q^{i²−i}K(i, 1)) ≥ i²/3 − i and ord(Q^{i²}U_i), ord(Q^{i²}V_i) ≥ i²/3 − 2i/3 − 1/6.

**Theorem 136 (proved, given Theorems 131, 132, 133, 134, 135 and Lemma P113).** Let k = 4 and 1 ≤ ℓ ≤ 4.

- (a) *Summability.* The term of the rule with indices n₁, n₂, m, j is Q^E times an element of ℚ[[Q]], with

    E = (n₁² − n₁) + (n₂² − n₂) + (m²/2 − m) + (j − m)²/2 + j/2 + χ₁n₁ + χ₂n₂ + χ₃m ≥ 0.

  Only finitely many terms have E below a given bound. So the terms are a summable family in ℚ[[Q]], R_{4,ℓ} ∈ ℚ[[Q]], and R_{4,ℓ} = Σ_{s,κ} T_ℓ[s, κ]·u_{−κ} in any order of summation.
- (b) *The coefficients as functions of s.* For all s, i ≥ 0:

    T_ℓ[s, 2i] = (−1)ˢ·(Q^g/(Q)_s)·Q^{i²−i}·(α·K(i, 0) + β·J(i, 0))/(Q)_{2i}   (s ≡ χ mod 2),
    T_ℓ[s, 2i+1] = (−1)ˢ·(Q^g/(Q)_s)·Q^{i²}·(α·U_i + β·V_i)/(Q)_{2i+1}   (s ≡ χ + 1 mod 2),

  with

  | ℓ | s (even κ) | g | (α, β) | s (odd κ) | g | (α, β) |
  | --- | --- | --- | --- | --- | --- | --- |
  | 1 | 2m | m² | (a_m, b_m) | 2m + 1 | m² + m | (A_m, B_m) |
  | 2 | 2m + 1 | m² + m + 1 | (g_m, h_m) | 2m | m² | (g°_m, h°_m) |
  | 3 | 2n + 2 | n² + 2n + 3 | (G_n, H_n) | 2n + 1 | n² + n + 1 | (G°_n, H°_n) |
  | 4 | 2n + 3 | n² + 4n + 6 | (G_n, H_n) | 2n + 2 | n² + 3n + 3 | (G°_n, H°_n) |

  (m ≥ 0; n ≥ −1, and n ≥ 0 in the case ℓ = 3 with odd κ). g is the value of F at κ = 0, resp. at κ = 1.
- (c) *The collapse.* The four sums 𝔏_j converge in ℚ((Q)), and so do

    Λ_{ℓ,1} = Σ_s (−1)ˢQ^g·α/(Q)_s,  Λ_{ℓ,2} = Σ_s (−1)ˢQ^g·β/(Q)_s   (s over the column "even κ"),
    Λ_{ℓ,3} = Σ_s (−1)ˢQ^g·(α + (1 + Q)β)/(Q)_s,  Λ_{ℓ,4} = Σ_s (−1)ˢQ^g·β/(Q)_s   (s over the column "odd κ"),

  and R_{4,ℓ} = Λ_{ℓ,1}𝔏₁ + Λ_{ℓ,2}𝔏₂ + Λ_{ℓ,3}𝔏₃ + Λ_{ℓ,4}𝔏₄. Equivalently R_{4,ℓ} = Σ_κ h_κ(ℓ)u_{−κ} with h_{2i}(ℓ) = Q^{i²−i}(Λ_{ℓ,1}K(i, 0) + Λ_{ℓ,2}J(i, 0))/(Q)_{2i} and h_{2i+1}(ℓ) = Q^{i²}(Λ_{ℓ,3}U_i + Λ_{ℓ,4}(V_i − (1 + Q)U_i))/(Q)_{2i+1}.
- (d) *Dimension.* Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q) and Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q). So for each parity of κ the vectors (h_κ(ℓ))_κ, ℓ = 1, …, 4, span a space of dimension exactly 2 (with part (c) of Theorems 131, 132).

**Observation M28 (verified here; proved in v142: (a) is Theorem 138 of v142; (b) is Theorem 139 of v142, proved, given the Macdonald identity of type C₄ from the literature).**

- (a) *Characters.* (Q)∞·Λ_{ℓ,j} = ε·Q^c·N(ρ, 2ℓ) with

  | ℓ | j = 1 (ρ = 1) | j = 2 (ρ = 3) | j = 3 (ρ = 2) | j = 4 (ρ = 4) |
  | --- | --- | --- | --- | --- |
  | 1 | N(1, 2) | −Q·N(3, 2) | −N(2, 2) | −Q²·N(4, 2) |
  | 2 | −Q·N(1, 4) | N(3, 4) | N(2, 4) | N(4, 4) |
  | 3 | Q³·N(1, 6) | −N(3, 6) | −Q·N(2, 6) | −Q⁻¹·N(4, 6) |
  | 4 | −Q⁶·N(1, 8) | Q·N(3, 8) | Q³·N(2, 8) | Q⁻¹·N(4, 8) |

  The pairs (ρ, 2ℓ) with 1 ≤ ρ, ℓ ≤ 4 represent each of the sixteen characters of M(5,9) once. Verified as power series below Q²⁸⁸.
- (b) *Determinant.* det (Λ_{ℓ,j})_{ℓ,j=1..4} = Q⁻¹. Verified below Q²¹⁶. Equivalently, the determinant of the 4 × 4 matrix of the numerators in the table is Q⁻¹·(Q)∞⁴.

### [v141 §2] Proofs

**Lemma P113 (a).** a_m, b_m, c_m, e_m and A_m, B_m, c°_m, e°_m are in ℤ[Q] (Theorems 131 (b), 132 (b)). So g_m, h_m, g°_m, h°_m ∈ Q^{−m−2}ℤ[Q], G_n, H_n ∈ Q^{−2n−7}ℤ[Q] and G°_n, H°_n ∈ Q^{−2n−6}ℤ[Q]. With the exponents g of the table the orders are at least m² and m² + m (ℓ = 1), m² − 1 and m² − m − 2 (ℓ = 2), n² − 4 and n² − n − 5 (ℓ = 3), n² + 2n − 1 and n² + n − 3 (ℓ = 4); written in s each is at least s²/4 − s − 5.

**(b).** The term (a, d) of K(0, m) = Σ Q^{2(a²−ad+d²)}[d; 2a][m+a; 2d] has degree 2(a²−ad+d²) + 2a(d − 2a) + 2d(m + a − 2d) = 2dm − 2(a² − ad + d²) ≤ 2dm − 3d²/2 ≤ 2m²/3 (a² − ad ≥ −d²/4). For K(1, m) the factor Q^{−2d} and the second binomial [m+a+1; 2d] give the same degree. For K°(0, m) and K°(1, m) the degree is 2dm + d − 2(a² − ad + d²) ≤ 2d(m + ½) − 3d²/2 ≤ (2/3)(m + ½)². By the reflections (Theorems 131 (d), 132 (d)) the lowest exponents of K(i, 0), K(i, 1), U_i, V_i are minus these degrees at m = i. ∎

**Theorem 136 (a).** By v140 §2, e₀ = n₁² + n₂² − n₁ − n₂ + χ₁n₁ + χ₂n₂ + m² + m(χ₃ − 1), and m² − m + j(j−1)/2 + (1 − m)j = m²/2 − m + (j − m)²/2 + j/2. The other factors of a term, [·; ·]·[·; ·]·[c; j]/(Q)_c·u_{j−c}, are in ℚ[[Q]]. E is an integer and m²/2 − m ≥ −½, so E ≥ 0; E → ∞ when max(n₁, n₂, m, j) → ∞. A summable family may be summed in any grouping; T_ℓ[s, κ]·u_{−κ} is the finite group with j = s, c − j = κ.

**(b).** By Theorem 135 and Theorems 131 (b), 132 (b), 133 (b), 134 (b), with K(i, m) = P^{(0,0)}_{i+m,2i}, K°(i, m) = P^{(0,0)}_{i+m+1,2i+1}; the powers of Q are collected as in the proof of Corollary 17: F − (i² − i) − (χ₁ + χ₂)i for κ = 2i, and F − i² − (χ₁ + χ₂)i for κ = 2i + 1, do not depend on i, and at i = 0 they are the values g of the table (M = (s − χ)/2: M² + M(χ₁ + χ₂ + 2χ₃) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃; M = (s + 1 − χ)/2: the same with −M − χ added). The script checks all rows of the table against the sums (group 1).

**(c).** By Lemma P113 (b) and u_j ∈ ℚ[[Q]] the 𝔏_j converge; by Lemma P113 (a) and 1/(Q)_s ∈ ℤ[[Q]] the Λ_{ℓ,j} converge. By (a), R_{4,ℓ} = Σ_{s,i} T_ℓ[s, 2i]u_{−2i} + Σ_{s,i} T_ℓ[s, 2i+1]u_{−2i−1}. By (b) each T is a sum of two products (a factor in s)·(a factor in i); the orders of the factors tend to infinity, so each family of products is summable and its sum is the product of the two sums. For odd κ write αU_i + βV_i = (α + (1 + Q)β)U_i + β(V_i − (1 + Q)U_i).

**(d).** The two minors are computed exactly mod Q (group 3 of the script; only finitely many s contribute to a given power of Q, by Lemma P113 (a)). ∎

*From `docs/addendum-v142.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v137 to v141: k = 4, 1 ≤ ℓ ≤ 4; [n; k] the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; the sequences a_m, b_m, c_m, e_m (Theorem 131 (b)), A_m, B_m, c°_m, e°_m (Theorem 132 (b)), g_m, h_m, g°_m, h°_m, G_n, H_n, G°_n, H°_n (Theorems 133, 134); the sums K, J, K°, J°; the table of Theorem 136 (b) with its exponents g and coefficients (α, β); the series Λ_{ℓ,j} and the lattice sums 𝔏_j of Theorem 136 (c). New here:

- N(ρ, σ) = Σ_{n∈ℤ} [Q^{n(45n+9ρ−5σ)} − Q^{(5n+ρ)(9n+σ)}] for all integers ρ, σ (v141 had 1 ≤ ρ ≤ 4, 1 ≤ σ ≤ 8).
- ρ₁, ρ₂, ρ₃, ρ₄ = 1, 3, 2, 4, and the monomials η_{ℓ,j} of the table of Observation M28 (a):

  | ℓ | η_{ℓ,1} | η_{ℓ,2} | η_{ℓ,3} | η_{ℓ,4} |
  | --- | --- | --- | --- | --- |
  | 1 | 1 | −Q | −1 | −Q² |
  | 2 | −Q | 1 | 1 | 1 |
  | 3 | Q³ | −1 | −Q | −Q⁻¹ |
  | 4 | −Q⁶ | Q | Q³ | Q⁻¹ |

- coef_{ℓ,j}(s): the four coefficient sequences of row ℓ of the table of Theorem 136 (b), as they enter Λ_{ℓ,j}: coef_{ℓ,1} = α and coef_{ℓ,2} = β in the column "even κ", coef_{ℓ,3} = α + (1 + Q)β and coef_{ℓ,4} = β in the column "odd κ". So Λ_{ℓ,j} = Σ_s (−1)ˢ·Q^g·coef_{ℓ,j}(s)/(Q)_s.
- Y_L(u, v) and X_L(r, s), defined in §1.

*From `docs/addendum-v142.md`, §1–§6; text unchanged.*

### [v142 §1] The finitized characters

For integers L ≥ 0, u, v put

    Y_L(u, v) = Σ_{k∈ℤ} Q^{20k²+uk}·[L; v − 5k],

a finite sum, and for integers r, s with L ≡ r − s mod 2

    X_L(r, s) = Y_L(5r − 4s, (L − r + s)/2) − Q^{rs}·Y_L(5r + 4s, (L − r − s)/2).

Written out, this is the sum of item 1 of §0, because 20k² + (5r + 4s)k + rs = (4k + r)(5k + s).

**Lemma P114 (proved).**

- (a) Y_L(u, v) = Y_L(−u, L − v). Y_L(u, v) = Q^{20+u}·Y_L(u + 40, v − 5). For L ≥ 1: Y_L(u, v) = Y_{L−1}(u, v − 1) + Q^v·Y_{L−1}(u − 5, v).
- (b) X_L(−r, −s) = X_L(r, s). X_L(r, −s) = −Q^{−rs}·X_L(r, s). X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, 5) = 0.
- (c) For L ≥ 1 and all integers r, s with L ≡ r − s mod 2:

      (R1)   X_L(r, s) = X_{L−1}(4 − r, 5 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s).

- (d) Y₀(u, v) = Q^{20k²+uk} if v = 5k, and 0 if 5 does not divide v. Hence X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ 4.
- (e) For L ≥ 1:

      (i)   X_L(1, s) = X_{L−1}(3, 5 − s),
      (ii)  X_L(2, s) = X_{L−1}(2, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s),
      (iii) X_L(3, s) = X_{L−1}(1, 5 − s) + Q^{(L−3+s)/2}·X_{L−1}(2, s),
      (iv)  X_L(4, s) = Q^{(L−4+s)/2}·X_{L−1}(3, s) = Q^{(L−4+s)/2}·X_L(1, 5 − s).

- (f) For L ≥ 2, with x₁(L) = X_L(1, s), x₂(L) = X_L(2, 5 − s), x₃(L) = X_L(3, s) (so L ≡ s + 1 mod 2):

      (S)   x₁(L) = x₁(L−2) + Q^{(L+1−s)/2}·x₂(L−2),
            x₂(L) = x₂(L−2) + Q^{(L−3+s)/2}·x₁(L−2) + Q^{(L+3−s)/2}·x₃(L−2),
            x₃(L) = x₃(L−2) + Q^{(L−3+s)/2}·x₂(L−2) + Q^{L−3+s}·x₁(L−2),

  and, for L ≡ s mod 2,

      (D)   X_L(2, s) − X_{L−2}(2, s) = Q^{(L+2−s)/2}·X_{L−2}(1, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s).

**Proof.** (a) The first: replace k by −k and use [L; x] = [L; L − x]. The second: replace k by k + 1; 20(k+1)² + u(k+1) = 20k² + (u + 40)k + 20 + u. The third: [L; x] = [L−1; x−1] + Q^x·[L−1; x] holds for L ≥ 1 and every integer x (for x < 0 and x > L both sides vanish; x = 0 and x = L are 1 = 1). With x = v − 5k the factor Q^x turns Q^{20k²+uk} into Q^v·Q^{20k²+(u−5)k}.

(b) Write v₁ = (L − r + s)/2 and v₂ = (L − r − s)/2 = v₁ − s. The first relation is the first of (a) applied to both terms: L − (L + r − s)/2 = v₁ and L − (L + r + s)/2 = v₂. The second is the definition with the two terms exchanged. X_L(r, 0) = 0 is clear. X_L(0, s) = Y_L(−4s, (L+s)/2) − Y_L(4s, (L−s)/2) = 0 by the first of (a). X_L(r, 5) = Y_L(5r − 20, v) − Q^{5r}·Y_L(5r + 20, v − 5) with v = (L − r + 5)/2, which is 0 by the second of (a).

(c) Apply the third of (a) to both terms of X_L(r, s):

    X_L(r, s) = [Y_{L−1}(5r − 4s, v₁ − 1) − Q^{rs}·Y_{L−1}(5r + 4s, v₂ − 1)] + [Q^{v₁}·Y_{L−1}(5(r−1) − 4s, v₁) − Q^{rs+v₂}·Y_{L−1}(5(r−1) + 4s, v₂)].

The second bracket is Q^{v₁}·X_{L−1}(r − 1, s): the second arguments are ((L−1) − (r−1) ± s)/2 = v₁, v₂, and rs + v₂ − v₁ = (r − 1)s. The first bracket is X_{L−1}(4 − r, 5 − s). By definition

    X_{L−1}(4 − r, 5 − s) = Y_{L−1}(4s − 5r, (L + r − s)/2) − Q^{(4−r)(5−s)}·Y_{L−1}(40 − 5r − 4s, (L + r + s)/2 − 5).

By the first of (a), Y_{L−1}(4s − 5r, (L + r − s)/2) = Y_{L−1}(5r − 4s, (L − 1) − (L + r − s)/2) = Y_{L−1}(5r − 4s, v₁ − 1). By the second and then the first of (a), Y_{L−1}(40 − 5r − 4s, (L + r + s)/2 − 5) = Q^{5r+4s−20}·Y_{L−1}(−5r − 4s, (L + r + s)/2) = Q^{5r+4s−20}·Y_{L−1}(5r + 4s, v₂ − 1), and (4 − r)(5 − s) + 5r + 4s − 20 = rs.

(d) [0; x] is 1 for x = 0 and 0 otherwise. In X₀(r, s) the first term is not zero only if s − r = 10k and the second only if r + s = −10k; for 1 ≤ r, s ≤ 4 this leaves the first term with k = 0, r = s.

(e) (R1) with r = 1, 2, 3, 4 and X_{L−1}(0, ·) = 0. The second form of (iv) is (i) with 5 − s in place of s.

(f) x₁(L) = X_{L−1}(3, 5 − s) by (i), and (iii) at L − 1 with 5 − s gives X_{L−2}(1, s) + Q^{(L+1−s)/2}·X_{L−2}(2, 5 − s). x₂(L) = X_{L−1}(2, s) + Q^{(L+3−s)/2}·X_{L−1}(1, 5 − s) by (ii) with 5 − s; here X_{L−1}(2, s) = X_{L−2}(2, 5 − s) + Q^{(L−3+s)/2}·X_{L−2}(1, s) by (ii) and X_{L−1}(1, 5 − s) = X_{L−2}(3, s) by (i). x₃(L) = X_{L−1}(1, 5 − s) + Q^{(L−3+s)/2}·X_{L−1}(2, s) by (iii), with the same two values. (D): by (ii), X_L(2, s) = X_{L−1}(2, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s), and by (ii) at L − 1 with 5 − s, X_{L−1}(2, 5 − s) = X_{L−2}(2, s) + Q^{(L+2−s)/2}·X_{L−2}(1, 5 − s). ∎

### [v142 §2] The coefficients of the collapse

**Theorem 137 (proved).** Let k = 4.

- (a) *The sequences of Theorems 131 and 132.* For all m ≥ 0:

      a_m = X_{2m}(1, 1),   b_m = −X_{2m}(1, 3),   c_m = −Q²·X_{2m}(3, 1),   e_m = X_{2m}(3, 3),
      A_m + (1 + Q)B_m = X_{2m+1}(1, 2),   B_m = X_{2m+1}(1, 4),
      c°_m + (1 + Q)e°_m = −Q²·X_{2m+1}(3, 2),   e°_m = −X_{2m+1}(3, 4).

- (b) *The sequences of Theorems 133 and 134.* For all m ≥ 0 and n ≥ −1:

      g_m = X_{2m+1}(2, 1),   h_m = −Q⁻¹·X_{2m+1}(2, 3),
      g°_m + (1 + Q)h°_m = X_{2m}(2, 2),   h°_m = Q⁻¹·X_{2m}(2, 4),
      G_n = X_{2n+3}(1, 4) = X_{2n+2}(3, 1) = Q^{−n}·X_{2n+3}(4, 1),
      H_n = −Q⁻²·X_{2n+3}(1, 2) = −Q⁻²·X_{2n+2}(3, 3) = −Q^{−n−3}·X_{2n+3}(4, 3),
      G°_n + (1 + Q)H°_n = X_{2n+2}(1, 3) = Q^{−n}·X_{2n+2}(4, 2),   and = X_{2n+1}(3, 2) for n ≥ 0,
      H°_n = Q⁻²·X_{2n+2}(1, 1) = Q^{−n−3}·X_{2n+2}(4, 4),   and = Q⁻²·X_{2n+1}(3, 4) for n ≥ 0.

- (c) *In one formula.* For ℓ, j = 1, …, 4 and every s in the column of j in the table of Theorem 136 (b):

      (−1)ˢ·Q^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j).

- (d) *First-order relations.* For all m ≥ 0:

      c_{m+1} − c_m = −Q·a_{m+1} + Q(1 − Q^{2m+1})·a_m,   e_{m+1} − e_m = −Q·b_{m+1} + Q(1 − Q^{2m+1})·b_m,
      c°_{m+1} − c°_m = −Q²·A_{m+1} + Q²(1 − Q^{2m+2})·A_m,   e°_{m+1} − e°_m = −Q²·B_{m+1} + Q²(1 − Q^{2m+2})·B_m.

The theorem uses only the definitions of the sequences: the recurrences and initial values of Theorems 131 (b) and 132 (b), and the formulas of Theorems 133 (b) and 134 (b) (recalled in the proof).

**Proof.** *Step 1: the system (S) in the index m.* Fix s ∈ {1, 2, 3, 4} and let σ ∈ {0, 1} be the parity of s + 1. Write x_i[m] = x_i(2m + σ) for the three sequences of Lemma P114 (f), and δ = (σ + 1 − s)/2, ε = (σ − 1 + s)/2, so that δ + ε = σ. Then (S) at L = 2m + 2 + σ reads

    x₁[m+1] = x₁[m] + Q^{m+1+δ}·x₂[m],
    x₂[m+1] = x₂[m] + Q^{m+ε}·x₁[m] + Q^{m+2+δ}·x₃[m],
    x₃[m+1] = x₃[m] + Q^{m+ε}·x₂[m] + Q^{2m+2ε}·x₁[m].

The values are (δ, ε) = (0, 0), (0, 1), (−1, 1), (−1, 2) for s = 1, 2, 3, 4.

*Step 2: elimination of x₂.* From the first equation x₂[m] = Q^{−m−1−δ}(x₁[m+1] − x₁[m]). Put this into the second equation and multiply by Q^{m+2+δ}:

    (E1)   x₁[m+2] = (1 + Q)·x₁[m+1] − Q(1 − Q^{2m+1+σ})·x₁[m] + Q^{2m+4+2δ}·x₃[m].

Put it into the third equation:

    (E2)   x₃[m+1] − x₃[m] = Q^{ε−δ−1}·(x₁[m+1] − (1 − Q^{2m+1+σ})·x₁[m]).

Apply (E2) at m + 1 and replace x₁[m+2] by (E1): x₃[m+2] − x₃[m+1] = Q^{ε−δ−1}·(Q·x₁[m+1] + Q^{2m+3+σ}·x₁[m+1] − Q(1 − Q^{2m+1+σ})·x₁[m] + Q^{2m+4+2δ}·x₃[m]) = Q(x₃[m+1] − x₃[m]) + Q^{2m+2+2ε}·x₁[m+1] + Q^{2m+3+σ}·x₃[m], that is

    (E3)   x₃[m+2] = (1 + Q)·x₃[m+1] − Q(1 − Q^{2m+2+σ})·x₃[m] + Q^{2m+2+2ε}·x₁[m+1].

*Step 3: comparison with Theorems 131 (b) and 132 (b).* Those sequences are defined by

    a_{m+2} = (1 + Q)a_{m+1} − Q(1 − Q^{2m+1})a_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+2})c_m − Q^{2m+4}a_{m+1},
    A_{m+2} = (1 + Q)A_{m+1} − Q(1 − Q^{2m+2})A_m − Q^{2m+2}c°_m,   c°_{m+2} = (1 + Q)c°_{m+1} − Q(1 − Q^{2m+3})c°_m − Q^{2m+6}A_{m+1},

the same for (b, e) and for (B, e°), and the initial values (a₀, c₀) = (1, 0), (a₁, c₁) = (1, −Q²), (b₀, e₀) = (0, 1), (b₁, e₁) = (−1, 1 + Q), (A₀, c°₀) = (1, 1 + Q − Q²), (A₁, c°₁) = (0, 1 + Q − Q⁴), (B₀, e°₀) = (0, −1), (B₁, e°₁) = (1, −1 − Q²). The pair (A + (1 + Q)B, c° + (1 + Q)e°) satisfies the odd system too, with the initial values (1, −Q²), (1 + Q, −Q² − Q³ − Q⁴).

- s = 1 (σ = 0, δ = ε = 0): (E1), (E3) are the system of (a, c) for the pair (x₁, −Q²x₃).
- s = 3 (σ = 0, δ = −1, ε = 1): (E1), (E3) are the system of (b, e) for the pair (−x₁, x₃).
- s = 2 (σ = 1, δ = 0, ε = 1): (E1), (E3) are the system of (A, c°) for the pair (x₁, −Q²x₃).
- s = 4 (σ = 1, δ = −1, ε = 2): (E1), (E3) are the system of (B, e°) for the pair (x₁, −x₃).

The initial values. By Lemma P114 (d), X₀(r, s) = δ_{rs}; by (e), X₁(1, 2) = X₀(3, 3) = 1, X₁(3, 2) = X₀(1, 3) + X₀(2, 2) = 1, X₁(2, 3) = X₀(2, 2) + Q·X₀(1, 3) = 1, X₁(1, 4) = X₀(3, 1) = 0, X₁(3, 4) = X₀(1, 1) + Q·X₀(2, 4) = 1, X₁(2, 1) = X₀(2, 4) + X₀(1, 1) = 1. So (x₁[0], x₂[0], x₃[0]) = (1, 0, 0), (1, 1, 1), (0, 1, 1), (0, 1, 1) for s = 1, 2, 3, 4, and by Step 1 (x₁[1], x₃[1]) = (1, 1), (1 + Q, 1 + Q + Q²), (1, 1 + Q), (1, 1 + Q²). In each case the pair of Step 3 has the initial values listed above. A system of this kind determines both sequences from their values at m = 0, 1. This proves (a).

*Step 4: (d).* (E2) in the four cases, with the pairs of Step 3: Q^{ε−δ−1} = Q⁻¹, 1, Q, Q² for s = 1, 2, 3, 4. For s = 2 this gives the relation for the pair (A + (1 + Q)B, c° + (1 + Q)e°), for s = 4 the relation for (B, e°); subtracting (1 + Q) times the second from the first gives the relation for (A, c°).

*Step 5: (b).* Theorems 133 (b) and 134 (b) define g_m = Q^{−m−2}(c_m − c_{m+1}) and h_m = Q^{−m−2}(e_m − e_{m+1}); g°₀ = 1, h°₀ = 0 and g°_m = Q^{−m−2}(c°_{m−1} − c°_m), h°_m = Q^{−m−2}(e°_{m−1} − e°_m) for m ≥ 1; G_n = Q^{−n−3}(g_{n+2} − g_{n+1}) − Q⁻¹a_{n+2}, H_n = Q^{−n−3}(h_{n+2} − h_{n+1}) − Q⁻¹b_{n+2}; G°_n = Q^{−n−2}(g°_{n+2} − g°_{n+1}) − A_{n+1}, H°_n = Q^{−n−2}(h°_{n+2} − h°_{n+1}) − B_{n+1}.

By the third equation of Step 1 and (a), with (ii) of Lemma P114 (e) for the last step of each line:

    g_m = Q^{−m}(x₃[m+1] − x₃[m]) = X_{2m}(2, 4) + Q^m·X_{2m}(1, 1) = X_{2m+1}(2, 1)   (s = 1),
    h_m = −Q^{−m−2}(x₃[m+1] − x₃[m]) = −Q⁻¹(X_{2m}(2, 2) + Q^{m+1}·X_{2m}(1, 3)) = −Q⁻¹·X_{2m+1}(2, 3)   (s = 3),
    g°_m + (1 + Q)h°_m = Q^{−m}(x₃[m] − x₃[m−1]) = X_{2m−1}(2, 3) + Q^m·X_{2m−1}(1, 2) = X_{2m}(2, 2)   (s = 2, m ≥ 1),
    h°_m = Q^{−m−2}(x₃[m] − x₃[m−1]) = Q⁻¹(X_{2m−1}(2, 1) + Q^{m+1}·X_{2m−1}(1, 4)) = Q⁻¹·X_{2m}(2, 4)   (s = 4, m ≥ 1),

and for m = 0: g°₀ + (1 + Q)h°₀ = 1 = X₀(2, 2), h°₀ = 0 = X₀(2, 4).

By (D) of Lemma P114 (f) with L = 2n + 5 and s = 1, 3, and with L = 2n + 4 and s = 2, 4:

    g_{n+2} − g_{n+1} = Q^{n+3}·X_{2n+3}(1, 4) + Q^{n+2}·X_{2n+4}(1, 1),   so G_n = X_{2n+3}(1, 4),
    h_{n+2} − h_{n+1} = −Q^{n+1}·X_{2n+3}(1, 2) − Q^{n+2}·X_{2n+4}(1, 3),   so H_n = −Q⁻²·X_{2n+3}(1, 2),
    (g° + (1 + Q)h°)_{n+2} − (g° + (1 + Q)h°)_{n+1} = Q^{n+2}·X_{2n+2}(1, 3) + Q^{n+2}·X_{2n+3}(1, 2),   so G°_n + (1 + Q)H°_n = X_{2n+2}(1, 3),
    h°_{n+2} − h°_{n+1} = Q^{n}·X_{2n+2}(1, 1) + Q^{n+2}·X_{2n+3}(1, 4),   so H°_n = Q⁻²·X_{2n+2}(1, 1);

in each line the subtracted term of the definition cancels the second term, by (a). The other forms follow from (i) and (iv) of Lemma P114 (e): X_L(1, s) = X_{L−1}(3, 5 − s) and X_L(4, s) = Q^{(L−4+s)/2}·X_L(1, 5 − s) for L ≥ 1. For L = 0 (n = −1 in the last two lines) the forms with r = 4 hold by Lemma P114 (d): X₀(1, 3) = 0 = X₀(4, 2) and X₀(1, 1) = 1 = X₀(4, 4).

*Step 6: (c).* Row by row from the table of Theorem 136 (b) and (a), (b). Row 1: s = 2m, g = m² = s²/4, coefficients X_s(1, 1) and −X_s(1, 3), so η = 1 and −Q; s = 2m + 1, g = m² + m = (s² − 1)/4, coefficients X_s(1, 2) and X_s(1, 4), so with (−1)ˢ = −1: η = −1 and −Q². Row 2: s = 2m + 1, g = (s² + 3)/4, coefficients X_s(2, 1) and −Q⁻¹X_s(2, 3): η = −Q and 1; s = 2m, g = s²/4, coefficients X_s(2, 2) and Q⁻¹X_s(2, 4): η = 1 and 1. Row 3: s = 2n + 2, g = s²/4 + 2, coefficients X_s(3, 1) and −Q⁻²X_s(3, 3): η = Q³ and −1; s = 2n + 1, g = (s² + 3)/4, coefficients X_s(3, 2) and Q⁻²X_s(3, 4): η = −Q and −Q⁻¹. Row 4: s = 2n + 3, g = (s² + 2s + 9)/4, coefficients Q^{−(s−3)/2}X_s(4, 1) and −Q^{−(s+3)/2}X_s(4, 3): η = −Q⁶ and Q; s = 2n + 2, g = s²/4 + s/2 + 1, coefficients Q^{−s/2+1}X_s(4, 2) and Q^{−s/2−2}X_s(4, 4): η = Q³ and Q⁻¹. In each case the exponent is (s² − (ℓ − ρ)²)/4 plus that of η. ∎

### [v142 §3] The sixteen series

**Lemma P115 (proved, given the Durfee rectangle identity, classical).** For all integers r, s, in ℚ((Q^{1/4})):

    Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N(s, 2r)/(Q)∞.

**Proof.** The classical input: Σ_{n₁,n₂≥0, n₂−n₁=d} Q^{n₁n₂}/((Q)_{n₁}(Q)_{n₂}) = 1/(Q)∞ for every integer d. Fix k. In the first term of X_L(r, s) the binomial is [L; n₁] with n₁ = (L − r + s)/2 − 5k; put n₂ = L − n₁, so n₂ − n₁ = d with d = r − s + 10k. As L runs over the admissible values, (n₁, n₂) runs over all pairs of integers with n₂ − n₁ = d and n₁ + n₂ ≥ 0, and [L; n₁]/(Q)_L is 1/((Q)_{n₁}(Q)_{n₂}) for n₁, n₂ ≥ 0 and 0 otherwise. Also L²/4 = n₁n₂ + d²/4. So Σ_L Q^{L²/4}·[L; n₁]/(Q)_L = Q^{d²/4}/(Q)∞, and the first terms sum to

    (1/(Q)∞)·Σ_k Q^{20k²+(5r−4s)k+(r−s+10k)²/4} = (Q^{(r−s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r−9s)k}.

In the same way, with d = r + s + 10k, the second terms sum to (Q^{rs+(r+s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r+9s)k} = (Q^{(r−s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r+9s)k+2rs}. The two sums over k are the two sums of N(s, 2r) (in the first replace k by −k). The order of the term (k, L) is at least 20k² − |u|·|k| + L²/4 − |rs| with u = 5r ∓ 4s, and a term with index k vanishes unless L ≥ 10|k| − |r| − |s|; so only finitely many terms lie below a given order and the interchange of the sums is legitimate. ∎

**Theorem 138 (proved, given the Durfee rectangle identity, classical).** For ℓ, j = 1, …, 4: (Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ). This is Observation M28 (a) of v141.

**Proof.** By Theorem 137 (c), Λ_{ℓ,j} = η_{ℓ,j}·Q^{−(ℓ−ρ_j)²/4}·Σ_s Q^{s²/4}·X_s(ℓ, ρ_j)/(Q)_s, the sum over all s ≥ 0 with s ≡ ℓ − ρ_j mod 2; this is the range of s of the column (in the table n ≥ −1, and n ≥ 0 for ℓ = 3 with odd κ, give all s ≥ 0 of the parity). Lemma P115 with r = ℓ, s = ρ_j. ∎

### [v142 §4] The determinant

**The input (literature (read): H. Rosengren and M. Schlosser, Elliptic determinant evaluations and the Macdonald identities for affine root systems, Compositio Math. 142 (2006), arXiv:math/0505213, Proposition 6.1, type C_n).** With θ(x; p) = (x; p)∞(p/x; p)∞:

    det_{1≤i,j≤n} ( x_i^{j−n−1}·θ(−p^j x_i^{2n+2}; p^{2n+2}) − x_i^{n+1−j}·θ(−p^j x_i^{−2n−2}; p^{2n+2}) )
        = ((p; p)∞ⁿ/(p^{2n+2}; p^{2n+2})∞ⁿ)·Π_i x_i⁻¹θ(x_i²; p)·Π_{i<j} x_i⁻¹θ(x_i x_j; p)θ(x_i/x_j; p).

The statement was read through a retrieval of the paper; its proof was not read. The script checks it numerically for n = 1, …, 4 at p = 0.11 and complex x_i (relative difference below 10⁻³²).

**Theorem 139 (proved, given the Macdonald identity of type C₄, literature (read)).** det (Λ_{ℓ,j})_{ℓ,j=1..4} = Q⁻¹. Equivalently det (η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q⁻¹·(Q)∞⁴. This is Observation M28 (b) of v141.

**Proof.** *Step 1: the theta functions.* Put n(ρ, 2ℓ) = Q^{(9ρ−10ℓ)²/180}·N(ρ, 2ℓ). Since (9ρ + 10ℓ)² − (9ρ − 10ℓ)² = 360ρℓ, and with u = 10m + ρ,

    n(ρ, 2ℓ) = Σ_m [Q^{(90m+9ρ−10ℓ)²/180} − Q^{(90m+9ρ+10ℓ)²/180}] = Q^{5ℓ²/9}·Σ_{u≡ρ mod 10} Q^{9u²/20}·(Q^{−uℓ} − Q^{uℓ}).

*Step 2: the entries of the Macdonald determinant.* By the triple product, θ(y; P) = (1/(P; P)∞)·Σ_m (−1)^m P^{m(m−1)/2} y^m. With n = 4, P = p¹⁰ and y = −p^j x^{±10} the first entry term is x^{j−5}θ(−p^j x¹⁰; p¹⁰) = (1/(p¹⁰; p¹⁰)∞)·Σ_m p^{5m²+(j−5)m}·x^{10m+j−5}, and 5m² + (j − 5)m = (u² − (j − 5)²)/20 with u = 10m + j − 5. So the entry is

    (p^{−(j−5)²/20}/(p¹⁰; p¹⁰)∞)·Σ_{u≡j−5 mod 10} p^{u²/20}·(x^u − x^{−u}).

Now put p = Q⁹ and x_i = Q^i (i = ℓ = 1, …, 4), and replace u by −u: with ρ = 5 − j the entry (ℓ, j) is

    (Q^{−9ρ²/20}/(Q⁹⁰; Q⁹⁰)∞)·Σ_{u≡ρ mod 10} Q^{9u²/20}·(Q^{−uℓ} − Q^{uℓ}) = Q^{−9ρ²/20−5ℓ²/9}·n(ρ, 2ℓ)/(Q⁹⁰; Q⁹⁰)∞.

The columns j = 1, 2, 3, 4 are ρ = 4, 3, 2, 1; reversing four columns does not change the sign. With Σρ² = Σℓ² = 30 the left side is Q^{−27/2−50/3}·det (n(ρ, 2ℓ))_{ℓ,ρ=1..4}/(Q⁹⁰; Q⁹⁰)∞⁴.

*Step 3: the product.* θ(1/y; p) = −y⁻¹θ(y; p) and θ(y; p) = θ(p/y; p). With x_i = Q^i: Π_i x_i⁻¹ = Q⁻¹⁰, Π_{i<j} x_i⁻¹ = Q⁻¹⁰, and the six factors θ(Q^{i−j}; Q⁹) (i < j) are −Q^{−d}θ(Q^d; Q⁹) with d = j − i = 1, 1, 1, 2, 2, 3: sign +, power Q⁻¹⁰. The theta factors are θ(Q^a; Q⁹) with a = 2, 4, 6, 8 (from x_i²), a = 3, 4, 5, 5, 6, 7 (from x_i x_j) and a = 1, 1, 1, 2, 2, 3 (from x_j/x_i). Up to a ↔ 9 − a each of a = 1, 2, 3, 4 occurs four times, so the product of the sixteen factors is (Π_{a=1}^{8} (Q^a; Q⁹)∞)⁴ = ((Q)∞/(Q⁹; Q⁹)∞)⁴. The right side is therefore ((Q⁹; Q⁹)∞⁴/(Q⁹⁰; Q⁹⁰)∞⁴)·Q⁻³⁰·(Q)∞⁴/(Q⁹; Q⁹)∞⁴, and

    det (n(ρ, 2ℓ))_{ℓ,ρ=1..4} = Q^{27/2+50/3−30}·(Q)∞⁴ = Q^{1/6}·(Q)∞⁴.

*Step 4: the monomials.* Write η_{ℓ,j} = ε·Q^c. From the table: c + ρ_jℓ = ℓ(ℓ + 1)/2 + f(ρ_j) with f(1), f(2), f(3), f(4) = 0, 1, 3, 5, and ε = (−1)^{ℓ+1}·ε′(ρ_j) with ε′(1) = 1, ε′(2) = ε′(3) = ε′(4) = −1. Also N(ρ, 2ℓ) = Q^{−9ρ²/20+ρℓ−5ℓ²/9}·n(ρ, 2ℓ). So η_{ℓ,j}·N(ρ_j, 2ℓ) = (−1)^{ℓ+1}Q^{ℓ(ℓ+1)/2−5ℓ²/9}·ε′(ρ_j)Q^{f(ρ_j)−9ρ_j²/20}·n(ρ_j, 2ℓ): a factor of the row times a factor of the column. The row signs multiply to +1, the column signs to −1, and the order ρ = 1, 3, 2, 4 of the columns gives another −1. The exponents add up to 20 + 9 − 27/2 − 50/3 = −7/6. Hence det (η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q^{−7/6}·Q^{1/6}·(Q)∞⁴ = Q⁻¹·(Q)∞⁴, and det Λ = Q⁻¹ by Theorem 138. ∎

**For every k (a derivation, given the same identity for C_k; verified for k ≤ 5).** Let N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1, the numerators of the characters of M(k+1, 2k+1). The same steps with n = k, p = Q^{2k+1}, x_i = Q^i give

    det (Q^{−ρℓ}·N^{(k)}(ρ, 2ℓ))_{ρ,ℓ=1..k} = Q^{−k(k+1)(2k+1)/6}·(Q)∞^k.

The count of Step 3 is general: among 2ℓ, ℓ_i + ℓ_j and ℓ_j − ℓ_i (1 ≤ ℓ ≤ k, 1 ≤ ℓ_i < ℓ_j ≤ k) every class {a, 2k + 1 − a}, a = 1, …, k, occurs exactly k times. Reason: ±1, …, ±k are the non-zero residues mod 2k + 1. A non-zero residue c is a sum a + b of two non-zero residues in 2k − 1 ordered ways, one of them with a = b. So c and −c together have 2 representations with a = b, which belong to one factor θ(x_i²), and 4k − 4 with a ≠ b; a factor θ(x_i x_j) or θ(x_i/x_j) of the class accounts for four of these, (a, b), (b, a), (−a, −b), (−b, −a). That makes 1 + (k − 1) factors. The exponent and the sign were not followed through the steps for general k; they are those of the script for k ≤ 5 (the term of the identity permutation is Q^{−Σℓ²}). For k = 4 the formula is Step 3 above.

### [v142 §5] Two corollaries

**Corollary 18 (proved, given Theorem 131 of v137 and Theorem 132 of v138).** For all i, m ≥ 0:

    J(i, m+1) − J(i, m) = −Q·K(i, m+1) + Q(1 − Q^{2m+1})·K(i, m),
    J°(i, m+1) − J°(i, m) = −Q·K°(i, m+1) + Q(1 − Q^{2m+2})·K°(i, m).

**Proof.** K(i, m) = a_mK(i, 0) + b_mJ(i, 0) and J(i, m) = c_mK(i, 0) + e_mJ(i, 0) (Theorem 131 (b)); K°(i, m) = A_mU_i + B_mV_i and Q·J°(i, m) = c°_mU_i + e°_mV_i (Theorem 132 (b)). Theorem 137 (d). ∎

With (A) and (B) of Theorem 131 the first relation at m = 0 is an identity; for m ≥ 1 it is new. It replaces the equation (b) of the system of Theorem 131, which has order two, by one of order one: in m the pair (K(i, ·), J(i, ·)) satisfies a system of order three, (a) for K and this relation for J. The script checks both relations directly from the double sums (i, m ≤ 6).

**Corollary 19 (proved, given Theorem 136 of v141, the Durfee rectangle identity and the Macdonald identity of type C₄).** For ℓ = 1, …, 4:

    R_{4,ℓ} = (1/(Q)∞)·[η_{ℓ,1}N(1, 2ℓ)·𝔏₁ + η_{ℓ,2}N(3, 2ℓ)·𝔏₂ + η_{ℓ,3}N(2, 2ℓ)·𝔏₃ + η_{ℓ,4}N(4, 2ℓ)·𝔏₄],

and the 4 × 4 matrix of the coefficients has determinant Q⁻¹. So (𝔏₁, …, 𝔏₄) = Λ⁻¹·(R_{4,1}, …, R_{4,4}) with Λ⁻¹ = Q·adj Λ, whose entries are Q/(Q)∞³ times cubic polynomials in the numerators N(ρ, 2ℓ).

**Proof.** Theorem 136 (c), Theorems 138, 139. ∎

In particular the coefficient of u₀ in the rule is a character: h₀(ℓ) = Λ_{ℓ,1} = η_{ℓ,1}·N(1, 2ℓ)/(Q)∞ (K(0, 0) = 1, J(0, 0) = 0).

### [v142 §6] The weighted generating functions

This is the step of the other model (ChatGPT), with two factors corrected. It is not used in the proofs above.

Put ω_m = Q^{m²}/(Q)_{2m}, ω°_m = Q^{m²+m}/(Q)_{2m+1}, 𝖳f(x) = f(Q²x), and 𝒜(x) = Σ_m ω_m a_m xᵐ, ℬ, 𝒞, ℰ likewise with b, c, e; 𝒜°(x) = Σ_m ω°_m A_m xᵐ, ℬ°, 𝒞°, ℰ° likewise with B, c°, e°. Then Λ_{1,1} = 𝒜(1), Λ_{1,2} = ℬ(1), Λ_{1,3} = −𝒜°(1) − (1 + Q)ℬ°(1), Λ_{1,4} = −ℬ°(1). With

    p(𝖳) = Q𝖳⁻¹ − (1 + Q) + 𝖳 = (𝖳 − 1)(𝖳 − Q)/𝖳,   p°(𝖳) = 𝖳⁻¹ − (1 + Q) + Q𝖳 = (1 − 𝖳)(1 − Q𝖳)/𝖳,
    r(𝖳) = p(𝖳)·p(𝖳/Q²),   r°(𝖳) = p°(𝖳)·p°(𝖳/Q²),

one has p(Q^{2m}) = ω_{m−1}/ω_m and p°(Q^{2m}) = ω°_{m−1}/ω°_m for m ≥ 1, and p(1) = p°(1) = 0. Summing the recurrences of Theorems 131 (b), 132 (b) against the weights gives (**proved**, an equivalent form of the recurrences):

    r(𝖳)𝒜 = (1 + Q)x·p(𝖳)𝒜 − Qx²𝒜 + Q²x²𝖳(𝒜 − 𝒞),
    r(𝖳)𝒞 = (1 + Q)x·p(𝖳)𝒞 − Qx²𝒞 + Q³x²𝖳𝒞 − Q²x·𝖳p(𝖳)𝒜,
    r°(𝖳)𝒜° = (1 + Q)x·p°(𝖳)𝒜° − Qx²𝒜° + Q³x²𝖳𝒜° − Q²x²𝖳𝒞°,
    r°(𝖳)𝒞° = (1 + Q)x·p°(𝖳)𝒞° − Qx²𝒞° + Q⁴x²𝖳𝒞° − Q⁴x·𝖳p°(𝖳)𝒜°,

and the same for (ℬ, ℰ), (ℬ°, ℰ°). The systems are homogeneous: because p(1) = p°(1) = 0 the sums Σ_m ω_m f_{m+1}x^{m+1} = p(𝖳)F and Σ_m ω_m f_{m+2}x^{m+2} = r(𝖳)F have no boundary terms. (The other model's version had other factors p, p° and, as a consequence, inhomogeneous constants; its r, r° and the values at x = 1 were right.) By Theorem 137 (d) there is also a relation of first order: (p(𝖳) − x)𝒞 = −Q(p(𝖳) − x)𝒜 − Q²x·𝖳𝒜.

Theorem 138 gives the values at x = 1. The functions of x themselves were not examined.

*From `docs/addendum-v143.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v140 to v142: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i] for 1 ≤ i ≤ k − 1; [n; k] the Gaussian binomial in Q; u_j ∈ ℚ[[Q]] the lattice values of k = 1; the rules R_{k,ℓ} for F₁(k, ℓ) and R^{(3)}_{k,ℓ} for F₃(k, ℓ) of v101 §1. New here, for every k:

- T_ℓ[s, κ]: the sum of all terms of R_{k,ℓ} with j = s and c − j = κ, as a coefficient of u_{−κ} (for k = 4 this is the T_ℓ[s, κ] of v140). With [c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j}):

      (−1)ˢ·(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ Q^{e₀+s(s−1)/2+(1−m)s}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i],

  the sum over 0 ≤ n₁ ≤ … ≤ n_{k−1} = m with c_{k−1} = s + κ, where c_i = Σ_{r≤i} (2n_r + χ_r) and e₀ = −Σ_{i≤k−1} (n_i² + n_i) − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c_{k−1}.
- T³_ℓ[s, κ]: the sum of all terms of R^{(3)}_{k,ℓ} with j = s and c − j + 1 = κ, as a coefficient of u_{−κ} (κ ≥ 1):

      (−1)^{s+1}·(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ Q^{e₀′+s(s−1)/2+(1−m)s+s−c−1}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i],

  the sum over the same tuples with all c_i ≥ 0 and c = c_{k−1} = s + κ − 1, where now c_i = Σ_{r≤i} (2n_r + χ_r) − i and e₀′ = −Σ n_i² − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c.
- X^{(k)}_L(r, s) = Σ_{j∈ℤ} {Q^{j(k(k+1)j+(k+1)r−ks)}·[L; (L−r+s)/2 − (k+1)j] − Q^{(kj+r)((k+1)j+s)}·[L; (L−r−s)/2 − (k+1)j]} for integers r, s, L ≥ 0 with L ≡ r − s mod 2; for k = 4 it is the X_L(r, s) of v142. For 1 ≤ r ≤ k − 1, 1 ≤ s ≤ k it is the finitized character of the unitary minimal model M(k, k+1). The index k is dropped where it is clear. X̃_L(r, s) is X_L(r, s) with Q replaced by 1/Q.
- N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1: the numerators of the characters of M(k+1, 2k+1) (v142 §4).

*From `docs/addendum-v143.md`, §1–§4; text unchanged.*

### [v143 §1] The finitized characters for every k

**Lemma P116 (proved).** Let k ≥ 1 and X = X^{(k)}. For all integers r, s and L ≥ 0 with L ≡ r − s mod 2:

- (a) X_L(−r, −s) = X_L(r, s); X_L(r, −s) = −Q^{−rs}·X_L(r, s); X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, k + 1) = 0.
- (b) For L ≥ 1: X_L(r, s) = X_{L−1}(k − r, k + 1 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s).
- (c) X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ k.
- (d) For L ≥ 1: X_L(1, s) = X_{L−1}(k − 1, k + 1 − s) and X_L(k, s) = Q^{(L−k+s)/2}·X_{L−1}(k − 1, s) = Q^{(L−k+s)/2}·X_L(1, k + 1 − s).
- (e) For k = 2: X_L(1, s) = 1 and X_L(2, s) = Q^{(L−2+s)/2} for s = 1, 2 and every L of the right parity.

**Proof.** (a) to (c) as in Lemma P114 of v142, with Y_L(u, v) = Σ_j Q^{k(k+1)j²+uj}·[L; v − (k+1)j] and X_L(r, s) = Y_L((k+1)r − ks, (L−r+s)/2) − Q^{rs}·Y_L((k+1)r + ks, (L−r−s)/2). The three properties of Y become Y_L(u, v) = Y_L(−u, L − v), Y_L(u, v) = Q^{k(k+1)+u}·Y_L(u + 2k(k+1), v − (k+1)) and Y_L(u, v) = Y_{L−1}(u, v − 1) + Q^v·Y_{L−1}(u − (k+1), v). In the proof of (b) the second bracket is Q^{v₁}·X_{L−1}(r − 1, s) as before. The first bracket is X_{L−1}(k − r, k + 1 − s): its first term is Y_{L−1}(ks − (k+1)r, (L + r − s)/2), which is Y_{L−1}((k+1)r − ks, v₁ − 1) by the reflection; its second term is Q^{(k−r)(k+1−s)}·Y_{L−1}(2k(k+1) − (k+1)r − ks, (L + r + s)/2 − (k+1)), which by the shift and the reflection is Q^{(k−r)(k+1−s)−k(k+1)+(k+1)r+ks}·Y_{L−1}((k+1)r + ks, v₂ − 1), and the exponent is rs. (Here (L − 1 − (k − r) ± (k + 1 − s))/2 = (L + r − s)/2 and (L + r + s)/2 − (k + 1): this uses p′ − p = 1.) (c): in X₀(r, s) the first term is not zero only if s − r is a multiple of 2(k+1) and the second only if r + s is; for 1 ≤ r, s ≤ k this leaves r = s. (d) is (b) with r = 1 and r = k and X_{L−1}(0, ·) = 0. (e): for k = 2, (d) gives X_L(1, s) = X_{L−1}(1, 3 − s), so X_L(1, s) = X₀(1, 1) = 1 or X₁(1, 2) = X₀(1, 1) = 1; and X_L(2, s) = Q^{(L−2+s)/2}·X_L(1, 3 − s) for L ≥ 1, X₀(2, 2) = 1. ∎

**Lemma P117 (proved, given the Durfee rectangle identity, classical).** For every k ≥ 1 and all integers r, s:

    Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X^{(k)}_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N^{(k)}(s, 2r)/(Q)∞.

**Proof.** As for Lemma P115 of v142. The first terms give (1/(Q)∞)·Σ_j Q^{k(k+1)j²+((k+1)r−ks)j+(r−s+2(k+1)j)²/4} = (Q^{(r−s)²/4}/(Q)∞)·Σ_j Q^{(k+1)(2k+1)j²+(2(k+1)r−(2k+1)s)j}, the second terms (Q^{(r−s)²/4}/(Q)∞)·Σ_j Q^{(k+1)(2k+1)j²+(2(k+1)r+(2k+1)s)j+2rs}, and these are the two sums of N^{(k)}(s, 2r). ∎

### [v143 §2] The observation

**Observation M29 (verified here for 2 ≤ k ≤ 7; proved, given Theorem 143 of v146, which is this statement for every k).** Let k ≥ 2, 1 ≤ ℓ ≤ k, s ≥ 0.

- (a) *F₁.* For κ ≥ 0:

      (−1)ˢ·(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k, ρ≡κ+1 mod 2} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ),   E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

- (b) *F₃.* For κ ≥ 1:

      (−1)^{s+1}·(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_{1≤ρ≤k, ρ≡κ+k−1 mod 2} Q^{E₃}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),   E₃ = (s² + κ² − 6κ + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k² + 1)/4.

Both sides vanish unless s ≡ κ + ℓ − 1 mod 2 in (a) and s ≡ κ + ℓ + k − 1 mod 2 in (b); in the other case X_s(ℓ, ρ) is defined for the ρ of the sum and the exponents are integers. For ℓ = k the row is outside the table of M(k, k+1) and X_s(k, ρ) = Q^{(s−k+ρ)/2}·X_s(1, k + 1 − ρ) by Lemma P116 (d).

Verified exactly (both sides Laurent polynomials in Q, the left side from the tuples of the rule):

| k | range | cases (a) | not zero | cases (b) | not zero |
| --- | --- | --- | --- | --- | --- |
| 2 | s, κ ≤ 30 | 1922 | 961 | 1860 | 930 |
| 3 | s, κ ≤ 24 | 1875 | 937 | 1800 | 899 |
| 4 | s, κ ≤ 20 | 1764 | 879 | 1680 | 837 |
| 5 | s ≤ 18, κ ≤ 16 | 1615 | 801 | 1520 | 753 |
| 6 | s ≤ 16, κ ≤ 14 | 1530 | 752 | 1428 | 701 |
| 7 | s ≤ 14, κ ≤ 12 | 1365 | 661 | 1260 | 608 |

At κ = 0 the sum in (a) has the one term ρ = 1 (X̃₀(1, ρ) = δ_{1ρ}): the column of u₀ is (−1)ˢ(Q)_s·T_ℓ[s, 0] = Q^{(s²+ℓ²−1)/4}·X_s(ℓ, 1).

### [v143 §3] The cases that are proved

**Theorem 140 (part (a) proved; part (b) proved, given Theorem 131 of v137, Theorem 132 of v138, Theorem 136 of v141 and Theorem 137 of v142).**

- (a) For k = 2, Observation M29 (a) and (b) hold for all ℓ, s, κ.
- (b) For k = 4, Observation M29 (a) holds for all ℓ, s, κ. For all i ≥ 0:

      K(i, 0) = X̃_{2i}(1, 1),   J(i, 0) = −X̃_{2i}(1, 3),   U_i = X̃_{2i+1}(1, 2),   V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4),

  and the monomials of Observation M28 are η_{ℓ,1} = (−1)^{ℓ−1}Q^{ℓ(ℓ−1)/2}, η_{ℓ,2} = (−1)^ℓQ^{(ℓ−2)(ℓ−3)/2}, η_{ℓ,3} = (−1)^ℓQ^{(ℓ−1)(ℓ−2)/2}, η_{ℓ,4} = (−1)^ℓQ^{(ℓ−2)(ℓ−5)/2}.

**Proof of (a).** For k = 2 there is one index m, no binomial, and each side is one monomial. By Lemma P116 (e), X_s(1, ρ) = 1, X_s(2, ρ) = Q^{(s−2+ρ)/2} and X̃_κ(1, ρ) = 1, for the one ρ of the right parity.

F₁, ℓ = 1: c = 2m = s + κ, e₀ = m² − m, and e₀ + s(s−1)/2 + (1 − m)s = m² − m − ms + s(s+1)/2 = (s² + κ²)/4 − κ/2 = E₁. F₁, ℓ = 2: c = 2m + 1, m = (s + κ − 1)/2, e₀ = m², and m² − ms + s(s+1)/2 = (s² + κ² − 2κ + 2s + 1)/4, which is E₁ + (s − 2 + ρ)/2 with E₁ = (s² + κ² − 2κ + 5 − 2ρ)/4.

F₃, ℓ = 1: c = 2m − 1 = s + κ − 1, e₀′ = m² − m, and e₀′ + s(s−1)/2 + (1 − m)s + s − c − 1 = m² − 3m − ms + s²/2 + 3s/2 = (s² + κ² − 6κ)/4 = E₃ (the tuple m = 0 has c = −1 and is excluded; it would need s + κ = 0). F₃, ℓ = 2: c = 2m = s + κ − 1, e₀′ = m², and m² − 2m − ms + s²/2 + 3s/2 − 1 = (s² + κ² − 6κ + 2s + 1)/4, which is E₃ + (s − 2 + ρ)/2 with E₃ = (s² + κ² − 6κ + 5 − 2ρ)/4. ∎

**Proof of (b).** *The weights.* By the reflections K(i, m)(Q) = K(m, i)(1/Q) and K°(i, m)(Q) = K°(m, i)(1/Q) (Theorems 131, 132) and Theorem 137 (a): K(i, 0) is K(0, i) = a_i = X_{2i}(1, 1) at 1/Q. J(i, 0) = K(i, 0) − K(i, 1) by (A) of Theorem 131, which is K(0, i) − K(1, i) = b_i = −X_{2i}(1, 3) at 1/Q. U_i = K°(i, 0) is K°(0, i) = A_i + (1 + Q)B_i = X_{2i+1}(1, 2) at 1/Q (U₀ = 1, V₀ = 1 + Q). V_i − (1 + Q)U_i is K°(1, i) − (1 + Q⁻¹)K°(0, i) at 1/Q, and with U₁ = 1 + Q⁻¹, V₁ = Q + 3 + Q⁻¹ this is A_i(1 + Q⁻¹) + B_i(Q + 3 + Q⁻¹) − (1 + Q⁻¹)(A_i + (1 + Q)B_i) = B_i = X_{2i+1}(1, 4).

*The monomials.* The four closed forms reproduce the table of M28 row by row.

*The formula.* By Theorem 136 (b) and Theorem 137 (c), for κ = 2i (s ≡ ℓ − 1):

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = (−1)ˢQ^{i²−i}·[η_{ℓ,1}Q^{(s²−(ℓ−1)²)/4}X_s(ℓ, 1)·K(i, 0) + η_{ℓ,2}Q^{(s²−(ℓ−3)²)/4}X_s(ℓ, 3)·J(i, 0)],

and for κ = 2i + 1 (s ≡ ℓ), with αU_i + βV_i = (α + (1 + Q)β)U_i + β(V_i − (1 + Q)U_i):

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = (−1)ˢQ^{i²}·[η_{ℓ,3}Q^{(s²−(ℓ−2)²)/4}X_s(ℓ, 2)·U_i + η_{ℓ,4}Q^{(s²−(ℓ−4)²)/4}X_s(ℓ, 4)·(V_i − (1 + Q)U_i)].

Here i² − i = (κ² − 2κ)/4 and i² = (κ² − 2κ + 1)/4. With the weights and the monomials above, the coefficient of X_s(ℓ, ρ)·X̃_κ(1, ρ) is +Q^{(s²+κ²−2κ)/4} times Q to the power

    ρ = 1: ℓ(ℓ−1)/2 − (ℓ−1)²/4 = (ℓ−1)(ℓ+1)/4,   ρ = 3: (ℓ−2)(ℓ−3)/2 − (ℓ−3)²/4 = (ℓ−1)(ℓ−3)/4,
    ρ = 2: (ℓ−1)(ℓ−2)/2 − (ℓ−2)²/4 + ¼ = (ℓ−1)²/4,   ρ = 4: (ℓ−2)(ℓ−5)/2 − (ℓ−4)²/4 + ¼ = (ℓ−1)(ℓ−5)/4,

which is (ℓ − 1)(ℓ + 3 − 2ρ)/4 in each case. The signs: (−1)ˢ = (−1)^{ℓ−ρ}, times the sign of η, times −1 for ρ = 3 from J(i, 0), is +1 in each case. ∎

### [v143 §4] The collapse for every k

**Corollary 20 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable).** Put, in ℚ((Q^{1/2})),

    C_{ℓ,ρ} = (−1)^{ℓ−ρ}·Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞   (1 ≤ ℓ, ρ ≤ k),
    𝔐_ρ = Σ_{κ≥0, κ≡ρ+1 mod 2} Q^{(κ²−2κ−(ρ−1)²)/4}·X̃_κ(1, ρ)·u_{−κ}/(Q)_κ,
    𝔐³_ρ = Σ_{κ≥1, κ≡ρ+k−1 mod 2} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, k + 1 − ρ)·u_{−κ}/(Q)_{κ−1}.

Then

    R_{k,ℓ} = Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔐_ρ,   R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔐³_ρ,

and det C = Q^{k(k−1)/4} (given the Macdonald identity of type C_k as in v142 §4).

**Proof.** Sum (a) of M29 over s with the factor (−1)ˢ/(Q)_s: by Lemma P117 with r = ℓ, Σ_s (−1)ˢQ^{s²/4}X_s(ℓ, ρ)/(Q)_s = (−1)^{ℓ−ρ}Q^{(ℓ−ρ)²/4}N^{(k)}(ρ, 2ℓ)/(Q)∞, and (ℓ − 1)(ℓ + 3 − 2ρ) + (ℓ − ρ)² = 2(ℓ − ρ)² + 2(ℓ − 1) − (ρ − 1)². For (b): ℓ² + 2ℓ − 2ℓρ + (ℓ − ρ)² = 2(ℓ − ρ)² + 2ℓ − ρ², and 2(k − 1)ρ − k² + 1 − ρ² = −(ρ − k + 1)² − 2k + 2. The determinant: C_{ℓ,ρ} is (−1)^{ℓ−ρ}Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)/(Q)∞ times Q^{(ℓ²+ℓ−1)/2}·Q^{ρ²/2}, and by v142 §4 det (Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²}(Q)∞^k; the exponents add up to Σ_ℓ (ℓ − 1)/2. That the terms are a summable family and that the sums 𝔐_ρ, 𝔐³_ρ converge, so that the sum over s and κ may be taken in this order, is Theorem 141 of v145 for every k (for k = 4 and F₁ also Theorem 136 (a)). ∎

For k = 4 and F₁ the statement is Corollary 19 of v142, proved, in another normalization: C_{ℓ,ρ_j}·𝔐_{ρ_j} = Λ_{ℓ,j}·𝔏_j.

**What it says.**

- The rule for F₁(k, ℓ) and the rule for F₃(k, ℓ) have the same coefficient matrix, the k × k matrix of the characters χ_{ρ,2ℓ} of M(k+1, 2k+1) up to signs and powers of Q, and it is invertible. They differ in the lattice sums only.
- The number of single sums is k: ⌈k/2⌉ with even κ (ρ odd) and ⌊k/2⌋ with odd κ (ρ even) for F₁. For k = 5 the rank is 3 + 2. This answers the question of v140 and v141 about the rank for k = 5 (the rank is exactly this for every k: Corollary 23 (b) of v146).
- The conjecture for the negative coefficients of the k components F₁(k, 1), …, F₁(k, k) (Observations M11, M15) is equivalent to k identities for the sums 𝔐_ρ, and the same for F₃ with 𝔐³_ρ.
- The weights of the lattice values are finitized characters too, at 1/Q, in the row r = 1.

*From `docs/addendum-v144.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v105, v128, v143: k ≥ 1; the components (α, β) of the vector, α odd with 1 ≤ α ≤ 2k + 1, β = 2k + 1 − 2ℓ with 1 ≤ ℓ ≤ k; 𝒩⁻ = 𝒩⁻_{(α,β)}(Q) the series of negative coefficients of the component (v105, with integer exponents); the series A_α, B_α of v105 with the weights φ_α, ψ_m (closed forms: Lemma P104 of v128), and rule(A_α), rule(B_α) as in v105; u_j the lattice values of k = 1; X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q, N^{(k)}(ρ, σ), the matrix C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞ and the sums 𝔐_ρ, 𝔐³_ρ of v143. New here:

- r = (2k + 3 − α)/2, so 1 ≤ r ≤ k + 1 and α = 2k + 3 − 2r (this is the m of v105; F₁ has r = 1, F₃ has r = k + 1).
- For 1 ≤ r ≤ k + 1 and 1 ≤ ρ ≤ k, in ℚ((Q^{1/2})):

      𝔑_{r,ρ} = Σ_{κ≥0, κ≡ρ+r mod 2} Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ.

  𝔑_{1,ρ} is the 𝔐_ρ of v143.
- For a Laurent polynomial w(x) = Σ_i w_i(q)xⁱ the sums 𝔐_ρ[w] and 𝔐³_ρ[w]: 𝔐_ρ with u_{−κ} replaced by Σ_i w_i(1/Q)·u_{−κ−i}, and 𝔐³_ρ with u_{−κ} replaced by Σ_i w_i(1/Q)·Q^{1−i}·u_{1−κ−i}. So 𝔐_ρ[1] = 𝔐_ρ and 𝔐³_ρ[x] = 𝔐³_ρ.

*From `docs/addendum-v144.md`, §1–§2; text unchanged.*

### [v144 §1] The observation

**Observation M30 (verified here for 2 ≤ k ≤ 8; proved, given Theorem 146 of v151, which is (a) for every k and every row, and Theorems 147 of v152 and 148 of v153, which are (b) for every k and every component; (c) is a numerical statement).**

- (a) *One formula.* For 1 ≤ ℓ ≤ k and 1 ≤ r ≤ k + 1:

      Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(α,β)},   α = 2k + 3 − 2r,  β = 2k + 1 − 2ℓ.

  Written out: 𝒩⁻_{(α,β)} = −(Q^{−(r−1)/2}/(Q)∞)·Σ_ρ (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)·Σ_κ Q^{(κ²−2κ−(ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ. The half-integer powers cancel: the exponents are integers for odd r and integers plus ½ for even r.
- (b) *The collapsed rules.* With d = (α − β)/2 and e = (β − α)/2:

      −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] = +𝒩⁻ − Σ_{i=1}^{d−1} Q^{i(d−i)},   Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] = −𝒩⁻ + Σ_{i=0}^{e} Q^{i(e−i)}.

- (c) *k = 5, the rule itself.* Σ_{s≤26, κ≤30} T_ℓ[s, κ]·u_{−κ} = −𝒩⁻_{(11,β)} + O(Q⁷⁶) and Σ_{s≤26, 1≤κ≤30} T³_ℓ[s, κ]·u_{−κ} = +𝒩⁻_{(1,β)} + O(Q⁵⁶), with the terms summed from the tuples of v101. With the cut s ≤ 18, κ ≤ 16 the agreement ends at Q²⁷ and Q¹⁶, so the first differences come from the cut.

| k | components | (a): identities | (b): identities | order |
| --- | --- | --- | --- | --- |
| 2 | 6 | 6 | 12 | Q³⁰⁰ |
| 3 | 12 | 12 | 24 | Q³⁰⁰ |
| 4 | 20 | 20 | 40 | Q³⁰⁰ |
| 5 | 30 | 30 | 60 | Q¹⁵⁰ |
| 6 | 42 | 42 | 84 | Q¹⁵⁰ |
| 7 | 56 | 56 | 112 | Q¹⁵⁰ |
| 8 | 72 | 72 | 144 | Q¹⁵⁰ |

What each part tests. (b) for k ≤ 4 compares two things that were both known: Observation M15 was verified from the rule itself in v105 (k = 2, 3 to Q³⁰⁰, k = 4 to Q¹⁰⁰), so here (b) is a test of the collapse, that is of Observation M29 and Corollary 21 together, through the sums over all s. For 5 ≤ k ≤ 8, (b) is Observation M15 in its collapsed form; the rule itself was summed only for k = 5, F₁ and F₃, in (c). (a) is new for 2 ≤ r ≤ k − 1; for r = 1, k, k + 1 it is (b) for B_{2k+1}, A₃, A₁ by Corollary 21.

### [v144 §2] What is derived

**Lemma P118 (proved).** For every k ≥ 1, integers L ≥ 1 and 1 ≤ s ≤ k with L ≡ k + 1 − s mod 2:

    X_L(k + 1, s) = −Q^{s−k−1}·(1 − Q^L)·X_{L−1}(1, k + 1 − s),   so   X̃_κ(k + 1, ρ)/(Q)_κ = Q^{k+1−ρ−κ}·X̃_{κ−1}(1, k + 1 − ρ)/(Q)_{κ−1}.

Consequently, for 1 ≤ ρ ≤ k:

    𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ,   𝔑_{k,ρ} = Q^{k/2}·𝔐³_ρ[1],

and for k = 1: X^{(1)}_L(1, 1) = δ_{L,0}, 𝔑_{1,1} = u₀ and 𝔑_{2,1} = Q^{−1/2}u₋₁, so that M30 (a) for k = 1 reads u₀ = −𝒩⁻_{(3,1)} and u₋₁ = −Q·𝒩⁻_{(1,1)}, the two values that define the lattice values (v96, v101).

**Proof.** By Lemma P116 (b) of v143 with r = k + 1: X_L(k + 1, s) = X_{L−1}(−1, k + 1 − s) + Q^{(L−k−1+s)/2}·X_{L−1}(k, s). By Lemma P116 (a), X_{L−1}(−1, t) = X_{L−1}(1, −t) = −Q^{−t}·X_{L−1}(1, t) with t = k + 1 − s. By Lemma P116 (d), X_{L−1}(k, s) = Q^{(L−1−k+s)/2}·X_{L−1}(1, k + 1 − s) (for L − 1 = 0 both sides are δ_{s,k}). The two exponents add up to L − k − 1 + s, so X_L(k + 1, s) = (Q^{L−k−1+s} − Q^{s−k−1})·X_{L−1}(1, k + 1 − s). Replacing Q by 1/Q: X̃_κ(k + 1, ρ) = −Q^{k+1−ρ}(1 − Q^{−κ})·X̃_{κ−1}(1, k + 1 − ρ) = Q^{k+1−ρ−κ}(1 − Q^κ)·X̃_{κ−1}(1, k + 1 − ρ).

𝔑_{k+1,ρ}: the term κ = 0 vanishes (X₀(k + 1, ρ) = 0), and for κ ≥ 1 the exponent is (κ² − 2κ − (ρ − k − 1)²)/4 + k + 1 − ρ − κ = (κ² − 6κ − (ρ − k + 1)² + 4)/4, which is the exponent (κ² − 6κ − (ρ − k + 1)² − 2k + 2)/4 of 𝔐³_ρ plus (k + 1)/2; the parities κ ≡ ρ + k + 1 and κ ≡ ρ + k − 1 agree.

𝔑_{k,ρ}: φ₃ = 1 gives 𝔐³_ρ[1] = Σ_{κ≥1} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4+1}·X̃_{κ−1}(1, k + 1 − ρ)·u_{1−κ}/(Q)_{κ−1}. With κ′ = κ − 1 and X̃_{κ′}(1, k + 1 − ρ) = Q^{(κ′−k+ρ)/2}·X̃_{κ′}(k, ρ) (Lemma P116 (d) at 1/Q) the exponent becomes (κ′² − 2κ′ − (ρ − k)² − 2k)/4, the exponent of 𝔑_{k,ρ} minus k/2.

k = 1: by Lemma P116 (d), X_L(1, 1) = X_{L−1}(0, 1) = 0 for L ≥ 1, and X₀(1, 1) = 1; C_{1,1} = N^{(1)}(1, 2)/(Q)∞ = 1 (Euler's pentagonal number theorem; M(2,3)). 𝔑_{1,1} = u₀. By the first statement X₁(2, 1) = −Q⁻¹(1 − Q), so X̃₁(2, 1) = 1 − Q and 𝔑_{2,1} = Q^{−1/2}u₋₁. u₀ = −P₁ and u₋₁ = −Q·P₃ with P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)}. ∎

**Corollary 21 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable).**

- (a) For every component (α, β) and r = (2k + 3 − α)/2:

      rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r],   rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α].

- (b) rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}·𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}·𝔑_{k+1,ρ}.

**Proof.** (a) By its definition in v105 the rule is linear in the weight: for the term w_i(q)xⁱ of the weight the coefficient is taken at 1/Q, and in the rule for F₁ the value u_{j−c} is replaced by u_{j−c−i}, in the rule for F₃ the product Q^{j−c−1}u_{j−c−1} by Q^{j−c−i}u_{j−c−i}. So a term T_ℓ[s, κ]·u_{−κ} becomes Σ_i w_i(1/Q)·T_ℓ[s, κ]·u_{−κ−i}, and a term T³_ℓ[s, κ]·u_{−κ} becomes Σ_i w_i(1/Q)·Q^{1−i}·T³_ℓ[s, κ]·u_{1−κ−i}. The index s and the factor in s are not touched, so Corollary 20 of v143 applies with the lattice values replaced as stated. (b) ψ₁ = 1 and 𝔑_{1,ρ} = 𝔐_ρ; φ₃ = 1 and φ₁ = x with Lemma P118. ∎

With M15 for these three series (rule(B_{2k+1}) = −𝒩⁻, rule(A₃) = +𝒩⁻ because d = ℓ − k + 1 ≤ 1, rule(A₁) = +𝒩⁻) part (b) gives M30 (a) for r = 1, k, k + 1. For the other r, M30 (a) and (b) together say that

    Σ_ρ C_{ℓ,ρ}·(𝔐_ρ[ψ_r] − Q^{−(r−1)/2}·𝔑_{r,ρ}) = Σ_{i=0}^{r−ℓ−1} Q^{i(r−ℓ−1−i)},

a statement about sums over the lattice values alone. It should come from the relation u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}, whose constant term would produce the polynomial; this was not derived here. It is proved in v152 (Theorem 147), in exactly this way.

*From `docs/addendum-v145.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v104, v125, v143, v144: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i]; the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} of v101 with indices 0 ≤ n₁ ≤ … ≤ n_{k−1} = m and j, c_i, c, e₀, e₀′ as there; rule(A_α), rule(B_α) of v105; u_j the lattice values of k = 1, with u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}, u₀ = −P₁, u₋₁ = −Q·P₃; a_κ, b_κ the solutions of x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} with (a₀, a₁) = (1, 0), (b₀, b₁) = (0, 1) (v103); X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q, N^{(k)}(ρ, σ), C_{ℓ,ρ}, 𝔐_ρ, 𝔐³_ρ, 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔐³_ρ[w] of v143, v144; for k = 3: r = Q^{1/2} (only in §2; elsewhere r is the row), ⟨·⟩, Z_ℓ(r), ζ_ℓ, 𝔘, 𝔘°, 𝔙, 𝔙° of v125; for k = 2: Rogers' series z₀₀, z₀₁, z₁₀, z₁₁ of v104. ord is the order in Q.

*From `docs/addendum-v145.md`, §1–§4; text unchanged.*

### [v145 §1] Summability for every k

**Lemma P119 (proved).**

- (a) ord u_{−κ} ≥ κ for every κ ≥ 0, and u_j ∈ ℚ[[Q]] for every j.
- (b) For 1 ≤ r ≤ k and 1 ≤ s ≤ k: X_L(r, s) ∈ ℤ[Q]. For every integer r and 1 ≤ s ≤ k: deg X_L(r, s) ≤ (L² − (r − s)²)/4.

**Proof.** (a) P₁ and P₃ are power series (the negative cone sums of k = 1 with integer exponents, v96, v105), so ord u₀ ≥ 0 and ord u₋₁ ≥ 1. The relation with j = 2 − κ reads u_{−κ} = Q^κ(u_{2−κ} − 1) + Q·u_{1−κ}; by induction ord u_{1−κ} ≥ κ − 1 and u_{2−κ} is a power series, so ord u_{−κ} ≥ κ. For j ≥ 1 the relation gives u_j from u_{j−1}, u_{j−2} with non-negative powers of Q (u₁ = 1 − u₀ + Q⁻¹u₋₁ = 1 − u₀ − P₃).

(b) The exponents of the monomials in the definition are j(k(k+1)j + (k+1)r − ks) and (kj + r)((k+1)j + s). For 1 ≤ r, s ≤ k the first is positive for j ≥ 1 and at least k|j| for j ≤ −1; in the second both factors are positive for j ≥ 0 and both are non-positive for j ≤ −1. The degree: [L; a] has degree a(L − a) = L²/4 − x² with x = L/2 − a. For the first terms x = (r − s)/2 + (k+1)j and the total degree is (L² − (r − s)²)/4 − (k+1)j² + sj; for the second terms x = (r + s)/2 + (k+1)j and the total is (L² − (r − s)²)/4 − (k+1)j² − sj. For 1 ≤ s ≤ k, −(k+1)j² ± sj ≤ 0. ∎

**Theorem 141 (proved).** Let k ≥ 2 and 1 ≤ ℓ ≤ k.

- (a) e₀ = e₀′ = Σ_{i≤k−2} (n_i² − n_i + χ_in_i) + m² + m(χ_{k−1} − 1). The term of R_{k,ℓ} with indices n₁, …, n_{k−1} = m and j is Q^E times an element of ℚ[[Q]], and the term of R^{(3)}_{k,ℓ} likewise, with

      E = Σ_{i≤k−2} (n_i² − n_i) + (m²/2 − m) + (j − m)²/2 + j/2 + Σ_{i≤k−1} χ_in_i ≥ 0.

  Only finitely many terms have E below a given bound. So both rules are summable families in ℚ[[Q]], and so are rule(A_α) and rule(B_α) in ℚ((Q)), for every component.
- (b) The κ-th term of 𝔑_{r,ρ} has order at least κ/2, for 1 ≤ r ≤ k + 1 and 1 ≤ ρ ≤ k. So 𝔑_{r,ρ}, 𝔐_ρ, 𝔐³_ρ and the sums 𝔐_ρ[w], 𝔐³_ρ[w] with a Laurent polynomial w converge in ℚ((Q^{1/2})).
- (c) If Observation M29 (a) holds for a given k and all ℓ, s, κ, then R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ and rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r]; if M29 (b) holds, then R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ and rule(A_α) = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α].

**Proof.** (a) With c_i − c_{i−1} = 2n_i + χ_i − b (b = 0 for F₁, b = 1 for F₃; c₀ = 0), summation by parts gives Σ_{i≤k−2} (n_{i+1} − n_i)c_i = m·c_{k−2} − Σ_{i≤k−2} n_i(2n_i + χ_i − b). So e₀ = −Σ_{i≤k−1} (n_i² + n_i) − m·c_{k−2} + Σ_{i≤k−2} n_i(2n_i + χ_i) + m·c, and m(c − c_{k−2}) = m(2m + χ_{k−1}); e₀′ = −Σ n_i² − m·c_{k−2} + Σ_{i≤k−2} n_i(2n_i + χ_i − 1) + m·c with m(c − c_{k−2}) = m(2m + χ_{k−1} − 1). Both give the stated value. The exponent of a term of R_{k,ℓ} is e₀ + j(j−1)/2 + (1 − m)j, and m² − m + j(j−1)/2 + (1 − m)j = m²/2 − m + (j − m)²/2 + j/2; this is E. Each n_i² − n_i is ≥ 0, m²/2 − m ≥ −½, the rest is ≥ 0, and E is an integer, so E ≥ 0; E tends to infinity with max(m, j), and n_i ≤ m. The other factors are Gaussian binomials, [c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j}), and u_{j−c} with j − c ≤ 0, all in ℚ[[Q]]. For F₃ the term is Q^E times the same kind of factors times Q^{j−c−1}u_{j−c−1}, and with κ = c − j + 1 ≥ 1 this is Q^{−κ}u_{−κ} ∈ ℚ[[Q]] by Lemma P119 (a). For A_α and B_α the lattice value is replaced by a finite combination, with fixed Laurent polynomials as coefficients, of u_n (family of F₁) or Qⁿu_n (family of F₃) with n = j − c − i for the finitely many exponents i of the weight (the definition of the rules in v105, as in the derivation of Corollary 21 of v144); these are power series, by Lemma P119 (a) for n ≤ 0 and trivially for n > 0.

(b) By Lemma P119 (b), ord X̃_κ(r, ρ) ≥ −(κ² − (r − ρ)²)/4, and by (a) of the lemma ord u_{−κ} ≥ κ. So the κ-th term has order at least (κ² − 2κ − (ρ − r)²)/4 − (κ² − (r − ρ)²)/4 + κ = κ/2. 𝔐_ρ = 𝔑_{1,ρ} and 𝔐³_ρ = Q^{−(k+1)/2}𝔑_{k+1,ρ} (Lemma P118 of v144). In 𝔐_ρ[w] and 𝔐³_ρ[w] the index of u is shifted by a bounded amount, which changes the order of the κ-th term by a bounded amount.

(c) By (a) the rule is the sum of the summable family T_ℓ[s, κ]·u_{−κ}. Given M29 (a), each member is Σ_ρ α_ρ(s)·β_ρ(κ) with α_ρ(s) = (−1)ˢQ^{(s²+(ℓ−1)(ℓ+3−2ρ)+(ρ−1)²)/4}X_s(ℓ, ρ)/(Q)_s and β_ρ(κ) the κ-th term of 𝔐_ρ. ord α_ρ(s) ≥ s²/4 − const because X_s(ℓ, ρ) ∈ ℤ[Q] (Lemma P119 (b)), and ord β_ρ(κ) ≥ κ/2. So for each ρ the products form a summable family whose sum is (Σ_s α_ρ(s))·(Σ_κ β_ρ(κ)), and Σ_s α_ρ(s) = C_{ℓ,ρ} by Lemma P117 of v143. The same for F₃ with the terms of 𝔐³_ρ, and for the series A_α, B_α with the shifted lattice values. ∎

### [v145 §2] k = 3

In this section r = Q^{1/2}, k = 3, X = X^{(3)} and N = N^{(3)}, N(ρ, σ) = Σ_n [Q^{n(28n+7ρ−4σ)} − Q^{(4n+ρ)(7n+σ)}].

**Theorem 142 (proved, given Theorem 125 of v125 and the Durfee rectangle identity, classical).**

- (a) For all i ≥ 0:

      X_{2i}(1, 1) + r·X_{2i}(1, 3) = (−r; Q)_i,   X_{2i+1}(1, 2) = X_{2i}(2, 2) = (−Q; Q)_i,
      X_{2i+1}(2, 3) + r·X_{2i+1}(2, 1) = (−r; Q)_{i+1},   Q^{−i}X_{2i}(3, 3) + r·Q^{1−i}X_{2i}(3, 1) = (−r; Q)_i,   X_{2i+1}(3, 2) = Qⁱ(−Q; Q)_i.

- (b) (Q)∞·Z₁(r) = N(1, 2) + r·Q·N(3, 2), (Q)∞·Z₂(r) = r·N(3, 4) + Q·N(1, 4), (Q)∞·Z₃(r) = r·N(3, 6) + Q³·N(1, 6); (Q)∞·ζ₁ = N(2, 2), (Q)∞·ζ₂ = N(2, 4), (Q)∞·ζ₃ = Q·N(2, 6).
- (c) 𝔘 = 𝔐₁ + r·𝔐₃, 𝔘° = r·𝔐₂, 𝔙 = r⁴·𝔐³₁ + r⁵·𝔐³₃, 𝔙° = Q·𝔐³₂, and for ℓ = 1, 2, 3:

      R_{3,ℓ} = Σ_{ρ=1}^{3} C_{ℓ,ρ}·𝔐_ρ,   R^{(3)}_{3,ℓ} = −Q^{1/2}·Σ_{ρ=1}^{3} C_{ℓ,ρ}·𝔐³_ρ.

  For every component of k = 3 the formulas of Corollary 21 (a) of v144 hold.

**Proof.** (a) By Lemma P116 (b), (d) of v143 with k = 3: X_L(1, s) = X_{L−1}(2, 4 − s) and X_{L−1}(2, 4 − s) = X_{L−2}(1, s) + Q^{(L+1−s)/2}X_{L−2}(1, 4 − s). So X_{2i+2}(1, 1) = X_{2i}(1, 1) + Q^{i+1}X_{2i}(1, 3) and X_{2i+2}(1, 3) = X_{2i}(1, 3) + QⁱX_{2i}(1, 1), which is (−r; Q)_{i+1} = (1 + rQⁱ)(−r; Q)_i split into integer and half-integer powers; X₀(1, 1) = 1, X₀(1, 3) = 0. X_{2i+1}(1, 2) = (1 + Qⁱ)X_{2i−1}(1, 2) and X₁(1, 2) = X₀(2, 2) = 1. X_{2i}(2, 2) = X_{2i−1}(1, 2) + QⁱX_{2i−1}(1, 2). The second line: X_{2i+1}(2, 4 − s) = X_{2i+2}(1, s) and X_L(3, s) = Q^{(L−3+s)/2}X_L(1, 4 − s) (Lemma P116 (d)).

(b) Z₁ = Σ_t Q^{t²}(−r; Q)_t/(Q)_{2t} = Σ_{L even} Q^{L²/4}[X_L(1, 1) + r·X_L(1, 3)]/(Q)_L, and Lemma P117 gives N(1, 2)/(Q)∞ + r·Q·N(3, 2)/(Q)∞ (the factor Q^{(r−s)²/4} is Q for the pair (1, 3)). Z₂ = r·Σ_{t≥1} Q^{t²−t}(−r; Q)_t/(Q)_{2t−1} = r·Q^{−1/4}Σ_{L odd} Q^{L²/4}[X_L(2, 3) + r·X_L(2, 1)]/(Q)_L = r·N(3, 4)/(Q)∞ + Q·N(1, 4)/(Q)∞. Z₃ = r·Σ_t Q^{t²+t}(−r; Q)_t/(Q)_{2t} = r·Σ_L Q^{L²/4}X_L(3, 3)/(Q)_L + Q²·Σ_L Q^{L²/4}X_L(3, 1)/(Q)_L = r·N(3, 6)/(Q)∞ + Q³·N(1, 6)/(Q)∞. ζ₁ = Q^{−1/4}Σ_{L odd} Q^{L²/4}X_L(1, 2)/(Q)_L = N(2, 2)/(Q)∞; ζ₂ = Σ_{L even} Q^{L²/4}X_L(2, 2)/(Q)_L = N(2, 4)/(Q)∞; ζ₃ = Q·Q^{−1/4}Σ_{L odd} Q^{L²/4}X_L(3, 2)/(Q)_L = Q·N(2, 6)/(Q)∞.

(c) Replacing Q by 1/Q in (a): (−r; Q)_i = r^{i²}·[X̃_{2i}(1, 1) + r⁻¹X̃_{2i}(1, 3)] and (−Q; Q)_i = Q^{i(i+1)/2}·X̃_{2i+1}(1, 2). So the weight r^{i²−2i}(−r; Q)_i of 𝔘 is Q^{i²−i}X̃_{2i}(1, 1) + r·Q^{i²−i−1}X̃_{2i}(1, 3), the weights of 𝔐₁ and r·𝔐₃ at κ = 2i; the weight of 𝔘° is Q^{i²}X̃_{2i+1}(1, 2), that of r·𝔐₂ at κ = 2i + 1. The weight r^{i²−4i}(−r; Q)_i of 𝔙 is Q^{i²−2i}[X̃_{2i}(1, 1) + r⁻¹X̃_{2i}(1, 3)]; the weights of 𝔐³₃ and 𝔐³₁ at κ = 2i + 1 are Q^{i²−2i−5/2}X̃_{2i}(1, 1) and Q^{i²−2i−5/2}X̃_{2i}(1, 3). The weight of 𝔙° is Q^{i²−3i}X̃_{2i−1}(1, 2), and that of 𝔐³₂ at κ = 2i is Q^{i²−3i−1}X̃_{2i−1}(1, 2).

Now Theorem 125: R_{3,ℓ} = (−1)^χ(⟨Z_ℓ·𝔘⟩ − ζ_ℓ·𝔘°), where ⟨·⟩ keeps the integer powers of Q; 𝔐₁, 𝔐₃ have integer exponents and 𝔐₂ half-integer ones. With (b):

    ℓ = 1:  R = [N(1, 2)𝔐₁ + Q²N(3, 2)𝔐₃ − Q^{1/2}N(2, 2)𝔐₂]/(Q)∞,
    ℓ = 2:  R = −[Q·N(1, 4)𝔐₁ + Q·N(3, 4)𝔐₃ − Q^{1/2}N(2, 4)𝔐₂]/(Q)∞,
    ℓ = 3:  R = [Q³N(1, 6)𝔐₁ + Q·N(3, 6)𝔐₃ − Q^{3/2}N(2, 6)𝔐₂]/(Q)∞,

and the coefficients are C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N(ρ, 2ℓ)/(Q)∞ in each case. For F₃, R^{(3)}_{3,ℓ} = (−1)^{χ+1}(⟨r⁻³Z_ℓ·𝔙⟩ − ζ_ℓ·𝔙°); here 𝔐³₁, 𝔐³₃ have half-integer exponents and 𝔐³₂ integer ones, and

    ℓ = 1:  R^{(3)} = −[Q^{1/2}N(1, 2)𝔐³₁ + Q^{5/2}N(3, 2)𝔐³₃ − Q·N(2, 2)𝔐³₂]/(Q)∞,
    ℓ = 2:  R^{(3)} = [Q^{3/2}N(1, 4)𝔐³₁ + Q^{3/2}N(3, 4)𝔐³₃ − Q·N(2, 4)𝔐³₂]/(Q)∞,
    ℓ = 3:  R^{(3)} = −[Q^{7/2}N(1, 6)𝔐³₁ + Q^{3/2}N(3, 6)𝔐³₃ − Q²N(2, 6)𝔐³₂]/(Q)∞,

which is −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ. Theorem 125 gives the coefficient of every u_{−κ} separately (its h_κ, h′_κ), so the same computation applies with the lattice values shifted, which is Corollary 21 (a) for k = 3. ∎

*Remarks.* 1. Part (b) uses Lemma P117 only (the recurrence of the finitized characters and the Durfee rectangle identity). The formulas are those of Observation M26 (b) term by term: in (Q)∞Z₁ = Σ_n (−1)^{⌊n/2⌋}r^{n(7n−1)/2} the terms with n = 4m and n = 4m − 1 are Q^{m(28m−1)} and −Q^{(4m−1)(7m−2)}, the two sums of N(1, 2), and the terms with n ≡ 1, 2 mod 4 give r·Q·N(3, 2); likewise for Z₂, Z₃; and N(2, 2) = Σ_n (−1)ⁿQ^{7n²+3n} = (Q⁴, Q¹⁰, Q¹⁴; Q¹⁴)∞ by the triple product, likewise N(2, 4), N(2, 6). Theorems 127 and 129 proved them through the Bailey pair I(3) of Theorem 128 and a second pair for ζ_ℓ; here they come from the recurrence of M(3,4) alone. 2. The matrix 𝐙 of v125 is the matrix C of k = 3 in another basis: (Z_{ℓ,e}, Z_{ℓ,o}, ζ_ℓ) = (N(1, 2ℓ), N(3, 2ℓ), N(2, 2ℓ))/(Q)∞ times powers of Q. So "the entries for k = 3 are the characters of M(4,7)" (the pattern of v141) is proved. 3. Observation M29 for k = 3, term by term, is contained in the proof of Theorem 125 (its Steps 1 to 3 give T_ℓ[s, κ] as a product of two of the finite products of (a)); it is also the case k = 3 of Theorem 143 of v146.

### [v145 §3] k = 2

**Corollary 22 (proved, given the Durfee rectangle identity, classical).** Let k = 2, N = N^{(2)}, N(ρ, σ) = Σ_n [Q^{n(15n+5ρ−3σ)} − Q^{(3n+ρ)(5n+σ)}].

- (a) (Q)∞·z₀₀ = N(1, 2), (Q)∞·z₀₁ = N(2, 2), (Q)∞·z₁₀ = N(2, 4), (Q)∞·z₁₁ = N(1, 4).
- (b) 𝔐₁ = 𝔲₊ and 𝔐₂ = Q^{−1/2}𝔲₋ (the sums of v104), and Theorem 111 of v104 for F₁ is R_{2,ℓ} = Σ_ρ C_{ℓ,ρ}𝔐_ρ.
- (c) For k = 2, Observation M30 (a) of v144 for the rows r = 1, 2, 3 is equivalent to Observation M15 of v105 for the series B₅ (that is F₁), A₃ and A₁ (that is F₃). (Both hold: Theorem 145 of v150.)

**Proof.** (a) By Lemma P116 (e), X^{(2)}_L(1, s) = 1 and X^{(2)}_L(2, s) = Q^{(L−2+s)/2}. Lemma P117 for (r, s) = (1, 1), (1, 2), (2, 2), (2, 1): Σ_{L even} Q^{L²/4}/(Q)_L = z₀₀; Σ_{L odd} Q^{L²/4}/(Q)_L = Q^{1/4}z₀₁; Σ_{L even} Q^{L²/4+L/2}/(Q)_L = z₁₀; Σ_{L odd} Q^{L²/4+(L−1)/2}/(Q)_L = Q^{1/4}z₁₁. (b) X̃^{(2)}_κ(1, ρ) = 1; the exponents of 𝔐₁, 𝔐₂ are i² − i at κ = 2i and i² − ½ at κ = 2i + 1. C_{1,1} = z₀₀, C_{1,2}𝔐₂ = −z₀₁𝔲₋, C_{2,1}𝔐₁ = −Q·z₁₁𝔲₊, C_{2,2}𝔐₂ = z₁₀𝔲₋. (c) Observation M29 holds for k = 2 (Theorem 140 (a) of v143), so by Theorem 141 (c) and Lemma P118 of v144 the three rules are −Q^{(1−k)/2}, −Q^{−k/2} or 1 times the three row sums (the statement of Corollary 21 (b) of v144, now without a condition); for k = 2 the rows 1, k, k + 1 are all rows. ∎

*Remark.* The relation (†) of v108, v112 is a statement of another kind: it says how the remainders (the parts with c_κ) transform under z ↦ −1/z, and by Corollary 10 of v112 it is equivalent to Observation M15 for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ), the same six that (c) is about. So for k = 2, (†), Observation M15 for these six series and Observation M30 (a) are three forms of one open statement; M30 does not make (†) easier.

### [v145 §4] The homogeneous parts

For a sequence x_κ write 𝔑_{r,ρ}[x] for 𝔑_{r,ρ} with x_κ in place of u_{−κ}. Since u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ (v103), 𝔑_{r,ρ}[a] and 𝔑_{r,ρ}[b] are the coefficients of u₀ and u₋₁ in 𝔑_{r,ρ}.

**Observation M31 (verified below Q¹¹⁰ to Q¹⁵⁰; proved in part: by Theorem 151 of v157 the sums 𝔑_{r,ρ}[a], 𝔑_{r,ρ}[b] are the kernel coefficients ξ_{d₀} of v156 times single theta series, for every k; the size of the coefficients in (b), (c) has no proof).**

- (a) k = 2: for r = 1, 2, 3 and ρ = 1, 2 the twelve series (Q)∞·𝔑_{r,ρ}[a], (Q)∞·𝔑_{r,ρ}[b] are ±Q^e times numerators of characters of M(5,7). (Known: up to powers of Q these are the sums of Theorem 112 of v104 and Theorem 115 of v105, proved there, given Lemma P88 of v107.)
- (b) k = 3, 4, 5: for all r, ρ, the series (Q)∞·𝔑_{r,ρ}[a] and (Q)∞·𝔑_{r,ρ}[b] have coefficients that grow (below Q¹¹⁰ the largest is at least 1670 for k = 3, 2·10⁵ for k = 4, 2·10⁶ for k = 5 in every one of them), while (Q)∞²·𝔑_{r,ρ}[a] and (Q)∞²·𝔑_{r,ρ}[b] have coefficients of absolute value at most 4, about half of them zero.
- (c) The totals Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a] and Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[b], which are the coefficients of u₀ and u₋₁ in the collapsed rules: for k = 2 all twelve have coefficients 0, ±1 after multiplication by (Q)∞ (proved: Theorems 116, 117 of v106, single theta series of modulus 35). For k = 3, 4 all of them have growing coefficients after one factor (Q)∞ (at least 728 and 11674 below Q¹¹⁰) and coefficients of absolute value at most 3 after (Q)∞². (For k = 3 and the rows 1, 4, that is F₁ and F₃, this was seen in v103 §0 item 5, and Theorems 127 to 130 give these totals in closed form. The rows 2, 3 of k = 3 and all of k = 4 are new.) So one factor (Q)∞ cancels in the sum over ρ for every k tested: term by term the denominators are (Q)∞² for k = 2 and (Q)∞³ for k = 3, 4.

So for k ≥ 3 the homogeneous parts look like theta series in two variables over (Q)∞². A character of M(5, 2k+3) over (Q)∞, the form of k = 2, is excluded for k = 3, 4, 5 in the basis ρ.

k = 3, rows 1 and 4 (proved, given Theorem 130 of v135): by Theorem 142 (c), 𝔐₁[x] + r·𝔐₃[x] = 𝔘[x], r·𝔐₂[x] = 𝔘°[x], r⁴·𝔐³₁[x] + r⁵·𝔐³₃[x] = 𝔙[x], Q·𝔐³₂[x] = 𝔙°[x] for every sequence x, and by Theorem 130 these are, for x = a, b, the product (−r; Q)∞/(Q)∞ or (−Q; Q)∞/(Q)∞ times a power of r times a numerator of M(5,9) at the nome r = Q^{1/2}; 𝔐₁, 𝔐₃ are the parts with integer and half-integer exponents. The products are the reason for the growth over (Q)∞. The rows 2 and 3 of k = 3 are not covered by Theorem 130.

k = 4, 5: not identified. The route of k = 2, 3 inserts the finite identities for a_κ, b_κ (Lemma P82 of v104) and the definition of X̃ and sums over κ first; for k = 2 the inner sum is the Durfee rectangle identity and for k = 3 the q-Gauss sum (Lemma P108 of v135), because the finitized characters are monomials or finite products. For k ≥ 4 the inner sum has four factorials in the denominator and (Q)_κ in the numerator, and no closed form was found: a first attempt, the sums Ψ(α) = Σ_κ Q^{−κ/2}a_κ/((Q)_{κ/2−α}(Q)_{κ/2+α}), gave series for which (Q)∞²Ψ(α) is not sparse (scratch computation, not in the script). Whether a product times a character, the form of k = 3, occurs for k = 4, 5 in some basis was not tested.

*Remark (interpretation).* v141 noted that M(5,9) occurs for k = 3 in the homogeneous parts and for k = 4 in the coefficient series, and asked whether this is a coincidence. The coefficient series belong to the family M(k+1, 2k+1) for every k (v142 to v144; proved for k = 2, 3, 4), which gives M(5,9) at k = 4. The homogeneous parts are characters of M(5, 2k+3) for k = 2 and, at the nome Q^{1/2} and with a product in front, for k = 3 (rows 1 and 4), where the finitized characters are monomials or finite products; for k = 4, 5 they are not characters over (Q)∞ and are not identified. The two families meet at (5, 9); nothing found here connects them.

*From `docs/addendum-v146.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v143, v144, v145: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i]; the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} of v101 with 0 ≤ n₁ ≤ … ≤ n_{k−1} = m and c_i = Σ_{r≤i} (2n_r + χ_r − b), where b = 0 for F₁ and b = 1 for F₃ (tuples with some c_i < 0 do not occur), c = c_{k−1}; T_ℓ[s, κ] and T³_ℓ[s, κ] the terms with j = s and coefficient u_{−κ} (κ = c − s for F₁, κ = c − s + 1 for F₃); X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q; C_{ℓ,ρ}, 𝔐_ρ, 𝔐³_ρ, 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔐³_ρ[w] of v143, v144. [A; B] is the Gaussian binomial coefficient in Q, zero unless 0 ≤ B ≤ A.

Words and paths. A word is a finite sequence g = g₁g₂…g_C of steps D (down, −1) and U (up, +1); C = |g| is its length. Its walk from a has the heights h₀ = a and h_v = a + g₁ + … + g_v; the vertices are v = 0, …, C. The word is a path in the strip [1, w] from a to b if all h_v are in [1, w] and h_C = b. For 0 ≤ v ≤ C − 1 the vertex v is a turning vertex if v = 0 and g₁ = U, or v ≥ 1 and g_v ≠ g_{v+1}; otherwise it is straight. (The vertex 0 is judged as if a down-step came before the word; the last vertex is not judged.) ε_v(g) = 1 or 0 accordingly, E(g) = Σ_v ε_v(g) is the number of turning vertices, W(g) = Σ_v v·ε_v(g) the sum of their positions, n(g) the number of maximal runs of up-steps. Every word has a unique canonical form g = D^{ρ₁}U^{ρ₂}D^{ρ₃}⋯ with R factors, ρ₁ ≥ 0 and ρ_j ≥ 1 for j ≥ 2; then the turning vertices are ρ₁ + … + ρ_j for j = 1, …, R − 1, so E(g) = R − 1, and n(g) = ⌊R/2⌋. (The empty word has R = 1, ρ₁ = 0.)

*From `docs/addendum-v146.md`, §1–§4; text unchanged.*

### [v146 §1] Paths with a tail

**Lemma P120 (proved; classical: the finitized formula of Andrews, Baxter and Forrester for regime III).** Let k ≥ 1, 1 ≤ r ≤ k, 1 ≤ ρ ≤ k and L ≥ 0 with L ≡ r − ρ mod 2. For a word g of length L put g_{L+1} = U (the tail) and let S(g) be the sum of the u in [1, L] with g_u = g_{u+1}. Then

    Y_L(r, ρ) := Σ_g Q^{S(g)/2} = Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ),

the sum over the paths g of L steps in [1, k] from ρ to r.

**Proof.** Put Y_L(0, ρ) = 0. Y₀(r, ρ) = δ_{rρ}. Let L ≥ 1 and g a path from ρ to r. If g_L = U, the vertex L is straight, with weight L/2, the path g₁…g_{L−1} goes from ρ to r − 1, and its last vertex is judged with the next step g_L = U, which is its tail: these g contribute Q^{L/2}·Y_{L−1}(r − 1, ρ) (nothing if r = 1). If g_L = D, the vertex L is not straight, and g₁…g_{L−1} goes from ρ to r + 1 with a down-step as tail. Exchanging U and D in a word maps the paths from ρ to r + 1 to the paths from k + 1 − ρ to k − r, keeps the strip, and keeps which vertices are straight; the tail becomes an up-step. So these g contribute Y_{L−1}(k − r, k + 1 − ρ) (nothing if r = k). Hence

    Y_L(r, ρ) = Y_{L−1}(k − r, k + 1 − ρ) + Q^{L/2}·Y_{L−1}(r − 1, ρ)   (1 ≤ r ≤ k).

By Lemma P116 (a), (b), (c) of v143, X_L(r, ρ) = X_{L−1}(k − r, k + 1 − ρ) + Q^{(L−r+ρ)/2}·X_{L−1}(r − 1, ρ), X_L(0, ρ) = 0 and X₀(r, ρ) = δ_{rρ}. With e(r, ρ) = (r − ρ)(r − ρ + 1)/4: e(k − r, k + 1 − ρ) = (ρ − r − 1)(ρ − r)/4 = e(r, ρ), and e(r, ρ) − e(r − 1, ρ) = (r − ρ)/2, so L/2 + e(r − 1, ρ) = e(r, ρ) + (L − r + ρ)/2. So Q^{e(r,ρ)}X_L(r, ρ) satisfies the recurrence and the initial values of Y_L(r, ρ), for 0 ≤ r ≤ k. ∎

Three forms in which the lemma is used. Let g be a path of L steps in [1, k].

- (F) From ℓ to ρ, weight Σ over the straight vertices v in [0, L − 1] of (L − v)/2: the sum is Y_L(ℓ, ρ). (Reverse the word, in order and in direction: it becomes a path from ρ to ℓ, the vertex v becomes L − v, the inner vertices keep their kind, and the vertex 0, straight if g₁ = D, becomes the vertex L, straight for the tail U.)
- (B) From ρ to 1, weight −Σ over the straight vertices u in [1, L − 1] of u/2: the sum is Y_L(1, ρ) at 1/Q, that is Q^{−(ρ−1)(ρ−2)/4}·X̃_L(1, ρ). (The path arrives at 1 by a down-step, so the vertex L is not straight for the tail U.)
- (B′) From ρ to k, the same weight: exchanging U and D gives the paths from k + 1 − ρ to 1, so the sum is Q^{−(ρ−k)(ρ−k+1)/4}·X̃_L(1, k + 1 − ρ).

### [v146 §2] Cuttings and the contraction

A *cutting* of a word h of length C into R blocks is an r in ℕ^R with h = D^{r₁}U^{r₂}D^{r₃}⋯ (R alternating factors, the first a power of D, any of them possibly empty). Its cuts are t_j = r₁ + … + r_j, j = 1, …, R − 1.

**Lemma P121 (proved; in the literature: Foda and Welsh 1998, Lemma 3.6; the classical input is the generating function of the partitions in a box).** Let h be a word of length C ≥ 1 and R ≥ 1 with R − 1 ≡ E(h) mod 2. For a cutting r of h into R blocks let m_v be the number of cuts equal to v (0 ≤ v ≤ C). Then m_v = ε_v(h) + 2d_v for v < C and m_C = 2d_C with d in ℕ^{C+1}; r ↦ d is a bijection from the cuttings onto the d with d₀ + … + d_C = (R − 1 − E(h))/2; and Σ_j t_j = W(h) + 2·Σ_v v·d_v. Hence

    Σ_r Q^{(t₁+…+t_{R−1})/2} = Q^{W(h)/2}·[C + 𝔡; C],   𝔡 = (R − 1 − E(h))/2

(zero if 𝔡 < 0). The empty word has exactly one cutting into R blocks, for every R, and all its cuts are 0.

**Proof.** A cutting is determined by its cuts 0 ≤ t₁ ≤ … ≤ t_{R−1} ≤ C, that is by the numbers m_v ≥ 0 with Σ_v m_v = R − 1. Put M_v = m₀ + … + m_v. The step i (1 ≤ i ≤ C) lies in the block with the number 1 + M_{i−1}, and a sequence of cuts is a cutting of h exactly if every step lies in a block of its own letter: h_i = U ⟺ M_{i−1} is odd. For i = 1 this is m₀ ≡ ε₀(h) mod 2; given it for i − 1, it holds for i exactly if m_{i−1} ≡ [h_i ≠ h_{i−1}] = ε_{i−1}(h). So the cuttings are the m with m_v ≡ ε_v(h) for v < C, and then m_C = R − 1 − Σ_{v<C} m_v ≡ R − 1 − E(h) ≡ 0. Σ_j t_j = Σ_v v·m_v. Finally Σ Q^{Σ_v v·d_v} over the d in ℕ^{C+1} with Σ d_v = 𝔡 is the generating function of the partitions with at most 𝔡 parts, each at most C. ∎

**Lemma P122 (the contraction; proved; in the literature: the ℬ-transform of Foda and Welsh 1998, read backwards).** Let w ≥ 1, σ ∈ {0, 1}, 1 ≤ a ≤ w, and a = w if σ = 1. Let R ≥ 1 be odd and (β, β′) = (1, 1), or R even and (β, β′) = (w + 1, w). Let 𝒢 be the set of the paths g in [1, w+1] from a + σ to β whose canonical form D^{ρ₁}U^{ρ₂}⋯ has exactly R factors. For g in 𝒢 put r(g) = (ρ₁ − σ, ρ₂ − 1, …, ρ_R − 1) and h(g) = D^{r₁}U^{r₂}D^{r₃}⋯. Then:

- (i) r(g) is in ℕ^R, and h(g) is a path in [1, w] from a to β′ of length |g| − σ − (R − 1);
- (ii) g ↦ (h(g), r(g)) is a bijection from 𝒢 onto the pairs (h, r) of a path h in [1, w] from a to β′ and a cutting r of h into R blocks;
- (iii) W(g) = t₁ + … + t_{R−1} + (R − 1)σ + (R − 1)(R − 2)/2, with the cuts t_j of r(g).

**Proof.** If σ = 1, g starts at the top w + 1 of its strip and is not empty (it ends at 1, or R ≥ 2), so g₁ = D and ρ₁ ≥ 1. So r(g) ∈ ℕ^R. Let P_j be the height of g after its first j factors and P′_j the height of the walk of h(g) from a after the first j blocks of r(g). P₀ = P′₀ + σ, P₁ = a + σ − ρ₁ = P′₁, and for j ≥ 2 the j-th factor changes the height by (−1)ʲρ_j = (−1)ʲ(r_j + 1), so

    P_j = P′_j + [j even]   (1 ≤ j ≤ R).

Inside a factor the heights are monotone, down in the odd factors and up in the even ones. So g stays in [1, w+1] exactly if P₀ ≤ w + 1, P_j ≥ 1 for the odd j and P_j ≤ w + 1 for the even j; and h(g) stays in [1, w] exactly if a ≤ w, P′_j ≥ 1 for the odd j and P′_j ≤ w for the even j. Given 1 ≤ a ≤ w these are the same conditions. The ends: P_R = P′_R for odd R and P_R = P′_R + 1 for even R. The lengths: Σρ_j = Σr_j + σ + R − 1. This is (i). Conversely, for a pair (h, r) the word D^{r₁+σ}U^{r₂+1}D^{r₃+1}⋯ is in canonical form with exactly R factors, and by the same comparison it is a path in [1, w+1] from a + σ to β; the two maps are inverse to each other. This is (ii). The turning vertices of g are ρ₁ + … + ρ_j = t_j + σ + (j − 1) for j = 1, …, R − 1, which gives (iii). ∎

*The picture.* In a strip of w + 1 heights every run of a path has at least one step. Taking one step from every run (and none from the first run if σ = 0) lowers every peak by one and keeps every valley: the result fits in a strip of w heights, and runs of one step disappear. The cutting records where they were; by Lemma P121 they come in pairs, d_v pairs at the vertex v.

### [v146 §3] The theorem

By Theorem 141 (a) of v145, e₀ = e₀′ = Σ_{i≤k−1} (n_i² − n_i + χ_in_i). For b ∈ {0, 1}, 0 ≤ i ≤ k − 1 and integers n, C put

    Φ_i(n, C) = Σ Q^{Σ_{r≤i} (n_r² − n_r + χ_rn_r)}·Π_{r≤i−1} [n_{r+1} − n_r + c_r; c_r],

the sum over 0 ≤ n₁ ≤ … ≤ n_i = n with c_i = C and c_r ≥ 0 for all r ≤ i (the dependence on b, through the c_r, is not written); Φ₀(n, C) = δ_{n,0}δ_{C,0}. Then Φ(m, N) and Φ³(m, N) of §0 are Φ_{k−1}(m, N) for b = 0 and b = 1, and from the definition, since c_{i+1} = c_i + 2n_{i+1} + χ_{i+1} − b,

    (R)   Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′}·Σ_{n≤n′} [n′ − n + C; C]·Φ_i(n, C),   C = C′ − 2n′ − χ_{i+1} + b

(no terms if C < 0). From the rule, with [c; s]/(Q)_c = 1/((Q)_s(Q)_{c−s}):

    (T)   (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2}·Σ_m Q^{−ms}·Φ(m, s + κ),
          (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Q^{s(s+1)/2−κ}·Σ_m Q^{−ms}·Φ³(m, s + κ − 1).

**Theorem 143 (proved; part (a) is in the literature in other coordinates, Foda and Welsh 1998; part (b) was not found there).** Let k ≥ 2 and 1 ≤ ℓ ≤ k.

- (a) For all m ≥ 0 and N ≥ 0:

      Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2}   over the paths g of N steps in [1, k] from ℓ to 1 with n(g) = m,
      Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2}   over the paths g of N steps in [1, k] from ℓ to k with n(g) = m.

- (b) For all s ≥ 0, κ ≥ 0:

      (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ),

  and for all s ≥ 0, κ ≥ 1:

      (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−6κ+ℓ²+2ℓ−2ℓρ+2(k−1)ρ−k²+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),

  the sums over the ρ in [1, k] of the right parity (ρ ≡ κ + 1, and ρ ≡ κ + k − 1). This is Observation M29 (a), (b) of v143.

**Proof of (a).** Put a_i = min(i + 1, ℓ), μ_i = χ₁ + … + χ_i = a_i − 1 and ν_i = i − μ_i. Claim, for 0 ≤ i ≤ k − 1:

    (P_i)   b = 0:  Φ_i(n, C) = Q^{−(C−μ_i)/4}·Σ_h Q^{W(h)/2}   over the paths h of C steps in [1, i+1] from a_i to 1 with n(h) = n;
            b = 1:  Φ_i(n, C) = Q^{(C−ν_i)/4}·Σ_h Q^{W(h)/2}    over the paths h of C steps in [1, i+1] from a_i to i + 1 with n(h) = n.

For i = k − 1 this is (a), since a_{k−1} = ℓ, μ_{k−1} = ℓ − 1 and ν_{k−1} = k − ℓ. For i = 0 the strip is [1, 1], a₀ = 1, and the only path is the empty one, with n = 0 and W = 0: both sides are δ_{n,0}δ_{C,0}.

Step from i to i + 1. Apply Lemma P122 with w = i + 1, σ = χ_{i+1} and a = a_i; then a_i ≤ w, and if σ = 1 then ℓ > i + 1, so a_i = i + 1 = w; and a_i + σ = a_{i+1}.

*b = 0.* Let n′ ≥ 0 and C′ ≥ 0. A path g in [1, i+2] from a_{i+1} to 1 is empty or ends with D, so its canonical form has an odd number R = 2n(g) + 1 of factors. By Lemma P122 with R = 2n′ + 1, the paths g of C′ steps with n(g) = n′ correspond to the pairs (h, r): h a path in [1, i+1] from a_i to 1 of C = C′ − χ_{i+1} − 2n′ steps (so there is no such g if C < 0), r a cutting of h into 2n′ + 1 blocks; and W(g) = Σ_j t_j + 2n′χ_{i+1} + n′(2n′ − 1). Such an h is empty or ends with D, so E(h) = 2n(h), and by Lemma P121 (for C = 0 directly)

    Σ_g Q^{W(g)/2} = Q^{n′χ_{i+1}+n′²−n′/2}·Σ_h Q^{W(h)/2}·[C + n′ − n(h); C].

By (P_i) and (R), Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′−(C−μ_i)/4}·Σ_h Q^{W(h)/2}[n′ − n(h) + C; C] = Q^{−n′/2−(C−μ_i)/4}·Σ_g Q^{W(g)/2}, and C′ − μ_{i+1} = C − μ_i + 2n′. This is (P_{i+1}).

*b = 1.* A non-empty path in [1, i+2] from a_{i+1} to i + 2 ends with U, so its canonical form has R = 2n(g) factors and n(g) ≥ 1. First n′ = 0: the only path with n(g) = 0 is the empty one, which exists exactly if C′ = 0 and a_{i+1} = i + 2, that is χ_{i+1} = 1; then ν_{i+1} = 0. In (R) only n = 0 occurs, and by (P_i) Φ_i(0, C) is 1 if C = 0 and a_i = i + 1 and is 0 otherwise; C = C′ − χ_{i+1} + 1 = 0 means C′ = 0 and χ_{i+1} = 1, and then a_i = i + 1 and ν_i = 0. So both sides of (P_{i+1}) are 1 in this case and 0 otherwise. Now n′ ≥ 1. By Lemma P122 with R = 2n′ the paths g of C′ steps with n(g) = n′ correspond to the pairs (h, r): h a path in [1, i+1] from a_i to i + 1 of C = C′ − χ_{i+1} − (2n′ − 1) steps, which is the C of (R) for b = 1, and r a cutting of h into 2n′ blocks; W(g) = Σ_j t_j + (2n′ − 1)χ_{i+1} + (2n′ − 1)(n′ − 1). If C ≥ 1, h ends with U and E(h) = 2n(h) − 1, so 𝔡 = n′ − n(h) in Lemma P121; if C = 0 there is one cutting and n(h) = 0. In both cases

    Σ_g Q^{W(g)/2} = Q^{(2n′−1)χ_{i+1}/2+(2n′−1)(n′−1)/2}·Σ_h Q^{W(h)/2}·[C + n′ − n(h); C].

With (P_i) and (R): Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′+(C−ν_i)/4}·Σ_h Q^{W(h)/2}[n′ − n(h) + C; C], and (2n′ − 1)χ_{i+1}/2 + (2n′ − 1)(n′ − 1)/2 = n′² − n′ + χ_{i+1}n′ − n′/2 + (1 − χ_{i+1})/2, while C′ − ν_{i+1} = C − ν_i + 2n′ − 2(1 − χ_{i+1}). So Φ_{i+1}(n′, C′) = Q^{(C′−ν_{i+1})/4}·Σ_g Q^{W(g)/2}. ∎

**Proof of (b).** *F₁.* Let N = s + κ. By (T) and (a),

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2−s·n(g)},

over all paths g of N steps in [1, k] from ℓ to 1. Such a g has E(g) = 2n(g) turning vertices among 0, …, N − 1, so

    W(g)/2 − s·n(g) = ½·Σ_{v turning} (v − s) = ½·Σ_{v=0}^{N−1} (v − s) + ½·Σ_{v straight} (s − v) = N(N − 1)/4 − Ns/2 + ½·Σ_{v straight} (s − v).

With N = s + κ: s(s + 1)/2 + N(N − 1)/4 − Ns/2 − (N − ℓ + 1)/4 = (s² + κ² − 2κ + ℓ − 1)/4. Cut g at the vertex s: g = g′g″ with g′ a path of s steps from ℓ to ρ and g″ a path of κ steps from ρ to 1, ρ the height at the vertex s; every such pair occurs once. The straight vertices v < s are those of g′ (the vertex 0 judged as in the definition); the vertex s has weight 0; the straight vertices v with s < v < N are the straight vertices u = v − s in [1, κ − 1] of g″. So by the forms (F) and (B) of Lemma P120

    Σ_g Q^{½·Σ_{v straight} (s−v)} = Σ_ρ Y_s(ℓ, ρ)·Q^{−(ρ−1)(ρ−2)/4}X̃_κ(1, ρ) = Σ_ρ Q^{(ℓ−ρ)(ℓ−ρ+1)/4−(ρ−1)(ρ−2)/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ),

and (ℓ − ρ)(ℓ − ρ + 1) − (ρ − 1)(ρ − 2) = (ℓ − 1)(ℓ + 2 − 2ρ). Together with the factor in front the exponent is (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

*F₃.* Let κ ≥ 1 and N = s + κ − 1. By (T) and (a), (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Q^{s(s+1)/2−κ+(N−k+ℓ)/4}·Σ_g Q^{W(g)/2−s·n(g)} over the paths g of N steps from ℓ to k. A non-empty g has E(g) = 2n(g) − 1, so W(g)/2 − s·n(g) = ½Σ_{v turning} (v − s) − s/2 = N(N − 1)/4 − Ns/2 − s/2 + ½Σ_{v straight} (s − v); for the empty g (N = 0, s = 0) both sides are 0. With N = s + κ − 1 the constant is s(s + 1)/2 − κ + N/4 + N(N − 1)/4 − Ns/2 − s/2 − (k − ℓ)/4 = (s² + κ² − 6κ + 1 − k + ℓ)/4. Cutting at the vertex s as before, with the forms (F) and (B′) for g″ of κ − 1 steps from ρ to k:

    Σ_g Q^{½·Σ_{v straight} (s−v)} = Σ_ρ Q^{(ℓ−ρ)(ℓ−ρ+1)/4−(ρ−k)(ρ−k+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),

and (ℓ − ρ)(ℓ − ρ + 1) − (ρ − k)(ρ − k + 1) = ℓ² − 2ℓρ + ℓ + 2(k − 1)ρ − k² + k. The total exponent is (s² + κ² − 6κ + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k² + 1)/4. ∎

### [v146 §4] The collapse for every k

**Corollary 23 (proved, given the Durfee rectangle identity, classical, which is behind Lemma P117 of v143).** Let k ≥ 2.

- (a) For 1 ≤ ℓ ≤ k: R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ. For every component (α, β), with r = (2k + 3 − α)/2 and β = 2k + 1 − 2ℓ: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]; and rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}.
- (b) det C = Q^{k(k−1)/4}·(1 + O(Q^{1/2})) ≠ 0. For even κ and for odd κ separately, the k sequences κ ↦ (coefficient of u_{−κ} in R_{k,ℓ}), ℓ = 1, …, k, span over ℚ((Q^{1/2})) a space of dimension exactly ⌈k/2⌉ and ⌊k/2⌋. The same holds for R^{(3)}_{k,ℓ}, with ⌈k/2⌉ if κ + k is even and ⌊k/2⌋ if it is odd.
- (c) For every k, Observation M15 of v105 for a series A_α or B_α is the identity between Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] or Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] and the cone sum with its Laurent polynomial (Observation M30 (b) of v144); for F₁, A₃, F₃ it is Observation M30 (a) for the rows r = 1, k, k + 1. With (b): Observation M11 for F₁(k, ℓ), 1 ≤ ℓ ≤ k, is equivalent to the k identities 𝔐_ρ = −Σ_ℓ (C⁻¹)_{ρ,ℓ}·𝒩⁻_{(2k+1, 2k+1−2ℓ)}, and likewise for F₃.

**Proof.** (a) is Theorem 141 (c) of v145 with Theorem 143 (b), and Lemma P118 of v144 for the three rows. (b) N^{(k)}(ρ, 2ℓ) = 1 + O(Q) for 1 ≤ ρ, ℓ ≤ k: in Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1, σ = 2ℓ the first exponent is positive for n ≠ 0 because |p′ρ − pσ| < pp′, and the second is positive for all n because 0 < ρ < p and 0 < σ < p′. So C_{ℓ,ρ} = ±Q^{((ℓ−ρ)²+ℓ−1)/2}(1 + O(Q)), and in the expansion of det C the permutation π contributes a term of order Σ_ℓ ((ℓ − π(ℓ))² + ℓ − 1)/2, which is smallest, and equal to k(k − 1)/4, for the identity alone. The coefficient of u_{−κ} in R_{k,ℓ} is Σ_ρ C_{ℓ,ρ}·w_ρ(κ) with w_ρ(κ) = Q^{(κ²−2κ−(ρ−1)²)/4}X̃_κ(1, ρ)/(Q)_κ for ρ ≡ κ + 1 and 0 otherwise. By the form (B) of Lemma P120, X̃_κ(1, ρ) is a monomial times a sum over the paths of κ steps from ρ to 1; there is none for κ < ρ − 1 and exactly one for κ = ρ − 1. So the sequences w_ρ with ρ of one parity are linearly independent, and the span of the k sequences has the rank of the columns of C with these ρ, which is their number since det C ≠ 0: ⌈k/2⌉ odd ρ (even κ) and ⌊k/2⌋ even ρ. For F₃ the same with X̃_{κ−1}(1, k + 1 − ρ) and ρ ≡ κ + k − 1, which is zero for κ − 1 < k − ρ and not zero for κ − 1 = k − ρ. (c) By (a) the rules are the collapsed sums; the rest is Corollary 21 (b) of v144 and the invertibility of C. ∎

*Remark.* By the Macdonald identity of type C_k, det C = Q^{k(k−1)/4} exactly (v142 §4, v143 §4); (b) does not need it.

*From `docs/addendum-v147.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v103, v105: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃, u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); c_κ the remainder (u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; c₀ = c₁ = 0, c_{κ+2} = Q^{κ+2}c_κ + Q·c_{κ+1} − Q^{κ+2}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}. CT is the constant term in z.

*From `docs/addendum-v147.md`, §1–§3; text unchanged.*

### [v147 §1] The dual sequences

For a sequence (x_κ)_{κ≥0} of power series with ord x_κ ≥ ⌊κ/2⌋ its *dual sequence* (x̂_r)_{r≥0} is defined by

    Q^{−⌊κ/2⌋}·x_κ = Σ_{0≤r≤κ, r≡κ mod 2} x̂_r·[κ; (κ − r)/2]   (κ ≥ 0).

Dividing by (Q)_κ: for even κ = 2n this is Q^{−n}x_{2n}/(Q)_{2n} = Σ_ρ x̂_{2ρ}/((Q)_{n−ρ}(Q)_{n+ρ}), a Bailey pair relative to 1, and for odd κ one relative to Q. ĉ_{2ρ} is the γ_ρ of v105 §6 item 1. Put

    b_r(j) = jr − (5j² + 7j)/2,   A_r(J) = 2·Q^{⌈r/2⌉−1}·(Q)∞·Σ_{j=0}^{J} (−1)ʲ·Q^{b_r(j)}·(1 − Q^{2j+1}).

b_r(j) increases with j as long as j < (2r − 6)/5, and b_r(j) = b_r(j′) if j + j′ = (2r − 7)/5; r²/4 + b_r(j) = (r/2 + j)² − 7j(j + 1)/2.

**Observation M32 (verified).**

- (a) For 12 ≤ r ≤ 121 and every J with 0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1: ĉ_r ≡ A_r(J) modulo Q^{⌈r/2⌉−1+b_r(J+1)} (1331 cases).
- (b) The same for û_r, 12 ≤ r ≤ 40 (116 cases).
- (c) ĉ_r is a polynomial; for r ≡ 0 mod 6, r ≤ 120, its degree is r/2 + n(3n + 1)/2 with n = r/3 − 1 and its leading coefficient is 2(−1)^{n+1}: this is the term j = 0, with the factor −Q, at the index −n of the pentagonal series (Q)∞ = Σ (−1)ⁿQ^{n(3n−1)/2} in A_r(0).

*Remarks.* 1. Equivalently, ĉ_r/(Q^{⌈r/2⌉−1}(Q)_{r−1}), expanded in powers of t = Q^r with coefficients that are Laurent series in Q, begins like (t; Q)∞·2Σ_j (−1)ʲtʲQ^{−(5j²+7j)/2}(1 − Q^{2j+1}): its first three coefficients are 2(1 − Q), −2(Q⁻⁶ − Q⁻³ + 1) and 2(Q⁻¹⁷ − Q⁻¹² + Q⁻⁶ + Q⁻⁵ + Q⁻⁴ + Q/(1 − Q²)), the last one with a pole, which is how the factor (t; Q)∞, and with it (Q)_{r−1}(Q^r; Q)∞ = (Q)∞, was found. The full series in j does not converge (the exponents turn back at j ≈ r/5); what is verified is the part before the turn. 2. ĉ_r has about 0.3·r²/4 monomials, with coefficients of absolute value at most 6 (r ≤ 36); (c) says that the pentagonal series is cut off at an index near r/3. So ĉ_r looks like a sum of ±2Q^{b_r(j)+n(3n−1)/2} over a region of the plane of (j, n), plus a few terms with coefficient ±1 near the top; the region was not determined. 3. For û_r the terms after the turn are series, not multiples of (Q)∞; their beginnings depend on r mod 5 and look like ±Q^e·P₃ plus sparse terms (seen for 20 ≤ r ≤ 30; not in the script). This is what û_r = ĉ_r + u₀·â_r + u₋₁·b̂_r predicts, since â_r and b̂_r are monomials (v104). 4. In Σ_ρ Q^{ρ²}ĉ_{2ρ} = (Q)∞·Σ_i Q^{i²−i}c_{2i}/(Q)_{2i} the part before the turn alone does not give the sum: each ρ contributes its error at an order of about 1.4ρ². A comparison of the sum with the cone sum 2Σ_{ρ,j} (−1)ʲQ^{ρ²+ρ−1+2jρ−(5j²+7j)/2}(1 − Q^{2j+1}) over 5j ≤ 2ρ − const fails from the first terms on (tried).

### [v147 §2] The lattice values as moments

If g(z) = Σ_r g_r z^r is symmetric in z and y_κ = CT[g(z)H_κ(z)], then y_κ = Σ_r g_r[κ; (κ − r)/2], so for x_κ = Q^{κ/2}y_κ the dual sequence is x̂₀ = g₀, x̂_r = 2g_r (r even), x̂_r = 2s·g_r (r odd). The q-Hermite polynomials are orthogonal, CT[½Θ(z)H_κ(z)H_λ(z)] = δ_{κλ}(Q)_κ (classical), and Σ_κ H_κ(z)t^κ/(Q)_κ = 1/((tz; Q)∞(t/z; Q)∞) (classical). So the dual sequence of a sequence x is read off from ½Θ(z)·Φ_x(z) with Φ_x(z) = Σ_κ H_κ(z)·Q^{−κ/2}x_κ/(Q)_κ. (For the lattice values this sum does not converge coefficientwise in s; Φ_u is then the symmetric series with CT[½Θ·Φ_u·H_κ] = Q^{−κ/2}u_{−κ} for every κ, see v148 §1.)

*Where S comes from (derivation, formal).* The recurrence of the lattice values is solved by the divergent series u(x) = Σ_n (Q)_nQ^{−n(n+1)}xⁿ at x = Q^j. Inserting x = Q^{−κ} term by term, Φ_u would be Σ_n (Q)_nQ^{−n(n+1)}/((Q^{−n}s⁻¹z)∞(Q^{−n}s⁻¹/z)∞), and (Q^{−n}s⁻¹z; Q)_{n+1}(Q^{−n}s⁻¹/z; Q)_{n+1} = Q^{−(n+1)²}(sz; Q)_{n+1}(s/z; Q)_{n+1}, so the divergent powers cancel and the n-th term becomes (Q)_nQ^{n+1}/((sz)_{n+1}(s/z)_{n+1}(sz)∞(s/z)∞). The step is not justified (the generating function of the H_κ was used outside |t| < 1), and the result is not Φ_u: it is off by a factor 2 and a polynomial.

**Observation M33 (verified here for κ ≤ 12 below Q³⁶; proved, given Theorem 149 of v154, which is this statement for every κ).** Put E(z) = 1/((sz; Q)∞(s/z; Q)∞), S(z) = Σ_{n≥0} (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}) and u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)]. Then u′_{−κ} is a power series in Q with integer coefficients and

    u′_{−κ} = 2·u_{−κ} + π_κ,   π₀ = 0, π₁ = Q, π_{κ+2} = Q^{κ+2}π_κ + Q·π_{κ+1} + Q^{κ+2}(1 + Σ_m [κ; m]Qᵐ).

π₂ = 3Q², π₃ = 5Q³ + 2Q⁴, π₄ = 7Q⁴ + 3Q⁵ + 5Q⁶; π_κ(1) = 2^κ − 1. In particular CT[½ΘES] = 2u₀ = −2P₁ and s·CT[½ΘES·(z + z⁻¹)] = 2u₋₁ + Q = −2Q·P₃ + Q.

*Remarks.* 1. Σ_m [κ; m]Qᵐ = Q^{κ/2}H_κ(s⁻¹), so the source of the recurrence of the π_κ has a product as generating function (the Mehler formula for the Rogers–Szegő polynomials, classical; v148 §4). The generating function Π(z) = Σ_κ H_κ(z)Q^{−κ/2}π_κ/(Q)_κ of the π_κ themselves is not a product; it was computed in v148 (Observation M34 (b); Corollary 29 of v154): Π(z) = E(z)·(S(z) + L(sz) + L(s/z)) with L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}. 2. u′_{−κ} satisfies the recurrence of the lattice values with Q^{κ+2}(Σ_m [κ; m]Qᵐ − 1) in place of −Q^{κ+2}. 3. The coefficients of P₁, P₃ are half-integers and those of 2u_{−κ} are integers; the factor 2 is the natural normalisation here.

### [v147 §3] What this suggests

1. **For the idea of Claude Opus (interpretation).** A Bailey pair with the remainder alone as β has a polynomial α that is a cut-off piece of an indefinite theta series (M32 (a), (c)); the pair with the lattice values as β has an α that is such a series (M32 (b)). The second is the better target. Its α has the shape that Lovejoy's recipe produces (a sum over j with an indefinite form), with one more factor (Q)∞. Whether a variation of the recipe gives it was not tested; Lovejoy's lemmas were not coded.
2. **A function of z (derivation, given Observation M33, which is Theorem 149 of v154).** Φ_u(z) = ½·(E(z)S(z) − Π(z)), Π the generating function of the π_κ; by v148 (Observation M34; Theorem 144 of v149) this is −½·E(z)·(L(sz) + L(s/z)). For every k and every row r, 𝔑_{r,ρ} = Σ_κ Q^{(κ²−2κ−(ρ−r)²)/4}X̃_κ(r, ρ)u_{−κ}/(Q)_κ, and Q^{κ²/4}X̃_κ(r, ρ) is a combination, with coefficients that do not depend on κ, of the Q^{d²/4}[κ; (κ − d)/2] = Q^{d²/4}CT[z^{−d}H_κ(z)]. So 𝔑_{r,ρ} = CT[ϑ_{r,ρ}(z)·Φ_u(z)] with a difference ϑ_{r,ρ} of two theta series in z, and the conjecture (Observation M30) becomes a statement about constant terms of theta functions against E(z)·(L(sz) + L(s/z)) (v148). Identities of this kind are usually proved by partial fractions. Not done.

*From `docs/addendum-v148.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v103, v147: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1; u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); c_κ the remainder; [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m} the q-Hermite polynomials; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; E(z) = 1/((sz; Q)∞(s/z; Q)∞); S(z) = Σ_{n≥0} (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}); π_κ the polynomials of Observation M33. CT is the constant term in z. All series are taken in ℚ[z, z⁻¹][[s]]: power series in s whose coefficients are Laurent polynomials in z. New here:

    L(x) = Σ_{a,b≥0} Q^{ab}·x^{a+b+1} = Σ_{a≥0} x^{a+1}/(1 − x·Qᵃ) = Σ_{n≥1} γ_n·xⁿ,   γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)}.

*From `docs/addendum-v148.md`, §1–§4; text unchanged.*

### [v148 §1] The closed form

**Observation M34 (verified here; proved, given Theorem 144 of v149, which is (a) for every κ, and Corollary 29 of v154, which is (b); (b) is Observation M33 in another form).**

(a) For 0 ≤ κ ≤ 60, below Q²⁹⁸ (for κ ≤ 40 below Q¹⁹⁸ in the default run),

    u_{−κ} = −½·Q^{κ/2}·CT[ Θ(z)·E(z)·H_κ(z)·L(sz) ] = ¼·Q^{κ/2}·CT[ Θ(z)·E(z)·H_κ(z)·g(z) ],   g(z) = −(L(sz) + L(s/z)).

The lattice values on the left are computed from the cone sums P₁, P₃ of v103 and the three-term relation. The two forms are equal because Θ, E, H_κ are symmetric under z → 1/z.

(b) For |r| ≤ 12, below s⁸⁸, the coefficient of z^r in S(z) − Π(z)/E(z) is that of g(z), where Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ:

    Π(z) = E(z)·(S(z) + L(sz) + L(s/z)).

The coefficient of z^r and of z^{−r} in g is g_r = −s^r·γ_r = −Σ_{j=0}^{r−1} s^{r + 2j(r−1−j)} for r ≥ 1, and g₀ = 0:

    g₁ = −s,  g₂ = −2s²,  g₃ = −2s³ − s⁵,  g₄ = −2s⁴ − 2s⁸,  g₅ = −2s⁵ − 2s¹¹ − s¹³.

*How (a) and (b) are related (proved).* CT[½Θ(z)H_κ(z)H_λ(z)] = δ_{κλ}(Q)_κ (classical), and a symmetric f with CT[½Θ·f·H_κ] = 0 for every κ is zero (the H_κ span the symmetric Laurent polynomials, so every coefficient of the symmetric series Θf vanishes, and Θ is not a zero divisor). So (a) for every κ says that the function with the moments 2Q^{−κ/2}u_{−κ} is E·g, and Observation M33 for every κ says that the function with the moments Q^{−κ/2}(2u_{−κ} + π_κ) is E·S. Given (a), (b) is Observation M33 in another form; and (b) is a statement about the polynomials π_κ alone,

    π_κ = Q^{κ/2}·CT[ ½·Θ(z)·E(z)·(S(z) + L(sz) + L(s/z))·H_κ(z) ],

with no cone sum in it.

*What Φ_u is.* The sum Σ_κ H_κ(z)·Q^{−κ/2}u_{−κ}/(Q)_κ does not converge coefficientwise in s (u_{−κ} has order about κ/2 in Q). Φ_u is the symmetric series with CT[½Θ·Φ_u·H_κ] = Q^{−κ/2}u_{−κ} for every κ; by the uniqueness just shown there is at most one, and (a) says that it is −½E(z)(L(sz) + L(s/z)). For Π the sum converges, since π_κ = O(Q^κ).

*How it was found.* Π(z) was computed from the π_κ. It is not a product, but in a scratch computation (Q)∞·Π(z)/E(z) had small coefficients. Then S(z) − Π(z)/E(z), which by Observation M33 should be 2Φ_u(z)/E(z), was computed: its coefficients are the polynomials g_r above, and the exponents r + 2j(r − 1 − j) were read off for r ≤ 13.

---

### [v148 §2] The weight and the series L

**Lemma P123 (proved).** (i) Θ(z)·E(z) = (1 − z⁻²)·[Σ_m (−1)^m Q^{m²−m} z^{2m}]·[Σ_l s^{l²} z^l] / (Q²; Q²)∞.

(ii) For every integer N, θ_N := CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2), where τ(N) = (−1)^{⌊N/3⌋}·Q^{N(N+2)/6} if N ≢ 2 mod 3 and τ(N) = 0 if N ≡ 2 mod 3. θ_{−N} = θ_N.

θ₀ = 2, θ₁ = s, θ₂ = −1, θ₃ = −s − s⁵, θ₄ = −Q⁴, θ₅ = s⁵.

*Proof.* (i) (z²; Q)∞ = (z²; Q²)∞(Qz²; Q²)∞ and (Qz²; Q²)∞ = (sz; Q)∞(−sz; Q)∞, so (z²; Q)∞/(sz; Q)∞ = (z²; Q²)∞(−sz; Q)∞, and the same with 1/z. Hence ΘE = (z²; Q²)∞(z⁻²; Q²)∞ · (Q)∞(−sz; Q)∞(−s/z; Q)∞. By the Jacobi triple product (classical) the second factor is Σ_l s^{l²}z^l, and (z²; Q²)∞(z⁻²; Q²)∞ = (1 − z⁻²)·(z²; Q²)∞(Q²z⁻²; Q²)∞ = (1 − z⁻²)·Σ_m (−1)^m Q^{m²−m} z^{2m}/(Q²; Q²)∞.

(ii) The constant term of z^N times the product of the two theta series is Σ_m (−1)^m Q^{m²−m}s^{(N+2m)²} = Σ_m (−1)^m Q^{3m² + (2N−1)m + N²/2}. Write 2N − 1 = 6j + ε with ε ∈ {1, −1, 3}, that is N = 3j + 1, 3j, 3j + 2. Then 3m² + (6j + ε)m = 3(m + j)² + ε(m + j) − 3j² − εj, and Σ_m (−1)^m Q^{3m² + εm} is (Q²; Q²)∞ for ε = ±1 (Euler's pentagonal number theorem, classical) and 0 for ε = 3 (m → −m − 1 changes the sign). So the sum is (Q²; Q²)∞·(−1)ʲQ^{N²/2 − 3j² − εj}, and N²/2 − 3j² − εj = N(N + 2)/6 in both cases. This gives τ(N); the factor 1 − z⁻² gives τ(N) − τ(N − 2). The symmetry holds because Θ and E are symmetric. ∎

**Lemma P124 ((i) proved; (ii) classical, from memory, verified numerically).** (i) γ₁ = 1, γ₂ = 2 and γ_n = Q^{n−2}γ_{n−2} + 2 for n ≥ 3; equivalently

    L(x) = x²·L(Qx) + x(1 + x)/(1 − x).

(ii) For Q < |x| < 1, L(x) − L(Q/x) = x·(Q)∞²(x²; Q)∞(Q/x²; Q)∞ / ((x; Q)∞(Q/x; Q)∞)². For x = sz:

    L(sz) − L(s/z) = s·(Q)∞·Θ(z)·E(z)² / (z⁻¹ − z).

*Proof.* (i) In γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)} the terms j = 0 and j = n − 1 are 1, and for 1 ≤ j ≤ n − 2, with j = j′ + 1, j(n − 1 − j) = j′(n − 3 − j′) + n − 2. (ii) Kronecker's identity (classical, from memory): Σ_{a,b≥0} Q^{ab}xᵃyᵇ − Σ_{a,b≥1} Q^{ab}x^{−a}y^{−b} = (Q)∞²(xy)∞(Q/(xy))∞/((x)∞(Q/x)∞(y)∞(Q/y)∞) for Q < |x|, |y| < 1. Put y = x and multiply by x: the first sum becomes L(x), and x·Σ_{a,b≥1} Q^{ab}x^{−a−b} = Σ_{a,b≥0} Q^{ab}(Q/x)^{a+b+1} = L(Q/x). For x = sz, (Qz²)∞ = (z²)∞/(1 − z²). ∎

So only the even part of L(sz) carries information that is not a product; Observation M34 uses exactly this part.

---

### [v148 §3] What a proof needs, and the double sums

**Lemma P125 (proved).** (i) For every w in ℚ[z, z⁻¹][[s]] and y_κ = CT[w·H_κ],

    y_{κ+2} − s·y_{κ+1} − Q^{κ+1}·y_κ = CT[ w·((z + z⁻¹ − s)·H_{κ+1} − H_κ) ].

(ii) Observation M34 (a) holds for every κ if and only if

    (α)  P₁ = ½·CT[Θ·E·L(sz)],
    (β)  Q·P₃ = ½·s·CT[Θ·E·(z + z⁻¹)·L(sz)],
    (γ)  CT[ Θ·E·L(sz)·((z + z⁻¹ − s)·H_{κ+1} − H_κ) ] = 2Q·s^κ  for every κ ≥ 0.

*Proof.* (i) H_{κ+2} = (z + z⁻¹)H_{κ+1} − (1 − Q^{κ+1})H_κ (classical), so H_{κ+2} − sH_{κ+1} − Q^{κ+1}H_κ = (z + z⁻¹ − s)H_{κ+1} − H_κ. (ii) Put v_κ = −½s^κy_κ with w = ΘE·L(sz). The lattice values are determined by u₀, u₋₁ and u_{−κ−2} − Q·u_{−κ−1} − Q^{κ+2}u_{−κ} = −Q^{κ+2}. For v this relation reads s^{κ+2}(y_{κ+2} − s·y_{κ+1} − Q^{κ+1}y_κ) = 2Q^{κ+2}, that is (γ) by (i); (α), (β) are v₀ = u₀, v₁ = u₋₁ (H₁ = z + z⁻¹). ∎

*Remark (proved).* For the weight alone, CT[½ΘE·H_κ] = s^κ (orthogonality and E = Σ_λ H_λ s^λ/(Q)_λ, classical), so CT[½ΘE·((z + z⁻¹ − s)H_{κ+1} − H_κ)] = −Q^{κ+1}s^κ. In generating functions (i) reads: with K_t(z) = 1/((tz)∞(t/z)∞) = Σ_κ H_κ t^κ/(Q)_κ, Σ_κ ((z + z⁻¹ − s)H_{κ+1} − H_κ)t^κ/(Q)_κ = K_t(z)·((z + z⁻¹ − t)(z + z⁻¹ − s) − 1), so (γ) is CT[Θ·K_s·K_t·L(sz)·((z + z⁻¹ − t)(z + z⁻¹ − s) − 1)] = 2Q/(st; Q)∞.

**Corollary 24 (proved, given Theorem 144 of v149, which is Observation M34 (a) for every κ).** With θ_N of Lemma P123 and n = a + b + 1:

(i) u_{−κ} = −½·Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{a,b≥0} Q^{ab + n/2}·θ_{n+κ−2m}. In particular

    P₁ = ½·Σ_{a,b≥0} Q^{ab + n/2}·θ_n,     Q·P₃ = ½·Σ_{a,b≥0} Q^{ab + (n+1)/2}·(θ_{n+1} + θ_{n−1}).

(ii) The dual sequence of the lattice values (v147 §1) is û₀ = −½·Σ_{a,b≥0} Q^{ab+n/2}θ_n and, for r ≥ 1, û_r = −½·Q^{[r odd]/2}·Σ_{a,b≥0} Q^{ab+n/2}(θ_{n+r} + θ_{n−r}).

*Proof.* L(sz) = Σ_{a,b≥0} Q^{ab}sⁿzⁿ, so CT[ΘE·z^k·L(sz)] = Σ_{a,b≥0} Q^{ab}sⁿθ_{n+k}; expand H_κ. For (ii) collect the terms m and κ − m (v147 §2). ∎

The two formulas for P₁ and Q·P₃ are (α), (β); they were checked directly against the cone sums below Q¹⁰⁰⁰ (§5), and they are proved in v149 (Lemma P130).

*Remark (proved in v149, Lemma P130).* In the terms with τ(n) the exponent is ab + n/2 + n(n + 2)/6 = (5Y² − 3X² + 22)/120 with Y = 2a + 8b + 7, X = 10b + 7, and n ≢ 2 mod 3 is Y ≡ ±1 mod 6. The cone sum P₁ has the exponent Y²/24 − X²/40 + 22/120 on X ≡ 3 mod 10, Y ≡ 1 mod 6, |X| ≤ |Y|. So, up to the signs of X and Y, both sides of (α) are sums of the same kind of term over points of the same lattice. The summand is symmetric in a and b, and |Y| − |X| = 2(a − b): the terms with a ≥ b are exactly the points of the cone, with a = b on its edge. This, with the terms τ(n − 2) in the coordinates Y = 2a + 8b + 3, X = 10b + 3 and a comparison of the signs, is the proof of (α) and (β) in v149. No automorphism of the form a² + 8ab + b² is needed.

---

### [v148 §4] The correction polynomials

Let π̃₀ = 0, π̃₁ = Q, π̃_{κ+2} = Q^{κ+2}π̃_κ + Q·π̃_{κ+1} + Q^{κ+2}h_κ with h_κ = Σ_m [κ; m]Q^m = Q^{κ/2}H_κ(s⁻¹).

**Proved.** π_κ = −c_κ + π̃_κ (the three recurrences are linear with the sources 1 + h_κ, −1, h_κ and the same start apart from π₁ = π̃₁ = Q, c₁ = 0). π̃_κ(1) = 2^κ − F_{κ+1} with the Fibonacci numbers F₁ = F₂ = 1 (at Q = 1 the recurrence is p_{κ+2} = p_κ + p_{κ+1} + 2^κ; induction). So π_κ(1) = 2^κ − 1 and c_κ(1) = 1 − F_{κ+1}.

**Verified (κ ≤ 82).** π̃_κ = κ·Q^κ + higher terms.

**Classical (from memory; checked for i, j ≤ 12 as polynomial identities).** The source of π̃ has a product as generating function: Σ_{i,j≥0} h_{i+j}αⁱβʲ/((Q)_i(Q)_j) = (Qαβ)∞/((α)∞(Qα)∞(β)∞(Qβ)∞) (the Mehler formula for the Rogers–Szegő polynomials at the argument Q). The solution π̃ of the recurrence does not.

**Observation M35 (verified).** (a) Let π̃̂_r be the dual sequence of π̃ (v147 §1) and b_r(j) = jr − (5j² + 7j)/2. For 12 ≤ r ≤ 82 and 0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1 (582 cases),

    π̃̂_r ≡ −2·Q^{⌈r/2⌉−1}·Σ_{j=0}^{J} (−1)ʲ·Q^{b_r(j)}·(1 − Q^{2j+1})·Σ_{|n|≤j} (−1)ⁿ·Q^{n(3n−1)/2}   mod Q^{⌈r/2⌉−1+b_r(J+1)}.

With Observation M32 (a): below the turn, the dual sequence of π = π̃ − c is −2Q^{⌈r/2⌉−1}Σ_j (−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})·((Q)∞ + Σ_{|n|≤j} (−1)ⁿQ^{n(3n−1)/2}).

(b) For k = 2, put 𝔲₊[x] = Σ_i Q^{i²−i}x_{2i}/(Q)_{2i} and 𝔲₋[x] = Σ_i Q^{i²}x_{2i+1}/(Q)_{2i+1} (the two single sums of v104 with a sequence x in place of the lattice values). For x = c, π, π̃ the six series have coefficients up to 4.7·10⁹ below Q¹²⁰; times (Q)∞ their coefficients are at most 6, 11, 7 in absolute value, and 81 to 105 of the 120 are not zero.

*From `docs/addendum-v149.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v148: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃, u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; E(z) = 1/((sz; Q)∞(s/z; Q)∞); L(x) = Σ_{n≥1} γ_n xⁿ with γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)} and γ₀ = 0, so that γ_{n+2} = Q^n γ_n + 2 for every n ≥ 0 (Lemma P124 (i)); τ(N) and θ_N = τ(N) − τ(N − 2) as in Lemma P123. CT is the constant term in z; all series are in ℚ[z, z⁻¹][[s]]. New here:

    e_{m,j} = (Q^j; Q)_m + Q^j·(Q^{j+1}; Q)_m,        φ_m(1) = Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·[m + j; j],
    x_m = Q^{m/2}·CT[Θ(z)·H_m(z)·L(sz)],              ỹ_κ = Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)].

*From `docs/addendum-v149.md`, §1–§4; text unchanged.*

### [v149 §1] The statement and the plan

**Theorem 144 (proved).** Let u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1, and u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}. Then for every κ ≥ 0

    u_{−κ} = −½·ỹ_κ = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)].

The proof is in §4. By Lemma P125 of v148 it has three parts: (α) ỹ₀ = 2P₁, (β) ỹ₁ = 2Q·P₃, (γ) ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}. (α), (β) are Lemma P130. For (γ): §2 computes the moments against Θ alone, §3 passes from Θ to Θ·E.

---

### [v149 §2] The moments against Θ alone

**Lemma P126 (proved).** (i) Θ(z) = Σ_{k∈ℤ} (−1)ᵏ·Q^{k(k−1)/2}·(1 + Qᵏ)·z^{2k}.

(ii) For m ≥ 0 and every integer j, CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲ·Q^{j(j−1)/2}·e_{m,j}, and CT[Θ·H_m·z^N] = 0 for N ≢ m mod 2.

(iii) e_{m,j} = (1 − Q^{m+2j})·(Q)_{m+j−1}/(Q)_j for j ≥ 1; e_{m,0} = (Q)_m for m ≥ 1 and e_{0,0} = 2; e_{m,j} = 0 for −m < j < 0.

*Proof.* (i) Θ(z) = (1 − z²)·(Q)∞(Qz²; Q)∞(z⁻²; Q)∞, and by the Jacobi triple product (classical) (Q)∞(z⁻²)∞(Qz²)∞ = Σ_k (−1)ᵏQ^{k(k−1)/2}z^{−2k}. The coefficient of z^{2m} in the product is (−1)^m Q^{m(m+1)/2} + (−1)^m Q^{m(m−1)/2}. (ii) CT[Θ·z^{2k}] is the coefficient of z^{2k} (Θ is symmetric), and the formula of (i) is symmetric under k → −k. With i′ = m − i, CT[Θ·H_m·z^{m+2j}] = Σ_{i′} [m; i′]·(−1)^{j+i′}Q^{(j+i′)(j+i′−1)/2}(1 + Q^{j+i′}). Since (j + i′)(j + i′ − 1)/2 = j(j − 1)/2 + i′(i′ − 1)/2 + j·i′, this is (−1)ʲQ^{j(j−1)/2}·Σ_{i′} [m; i′](−1)^{i′}Q^{i′(i′−1)/2}(Q^{j·i′} + Qʲ·Q^{(j+1)i′}), and Σ_i [m; i](−1)ⁱQ^{i(i−1)/2}yⁱ = (y; Q)_m (the q-binomial theorem, classical). (iii) For j ≥ 1, (Q^j)_m = (Q)_{m+j−1}/(Q)_{j−1} and (Q^{j+1})_m = (Q)_{m+j}/(Q)_j, and (1 − Qʲ) + Qʲ(1 − Q^{m+j}) = 1 − Q^{m+2j}. For −m < j < 0 both products contain the factor 1 − Q⁰. ∎

**Lemma P127 (proved).** (i) x_m = Q^m·Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·e_{m,j}·γ_{m+2j}, a power series in Q with integer coefficients.

(ii) x_{m+2} = Q^{m+2}·x_m + 2·Q^{m+2}·(Q)_m·φ_m(1) for every m ≥ 0.

(iii) Σ_{m≥i} [m; i]·Q^m·φ_m(1) = Qⁱ for every i ≥ 0.

*Proof.* (i) L(sz) = Σ_{n≥1} γ_n sⁿzⁿ. By Lemma P126, CT[Θ·H_m·zⁿ] is not zero only for n = m + 2j with j ≥ 0, so x_m = s^m·Σ_j γ_{m+2j}·s^{m+2j}·(−1)ʲQ^{j(j−1)/2}e_{m,j}.

(ii) The identity used is, for j ≥ 1 and m ≥ 0,

    (C)   e_{m+2,j−1} + Q^{m+j}·e_{m,j} = (Q)_m·([m + j − 1; j − 1] + Q^{m+3j}·[m + j; j]).

By Lemma P126 (iii) the left side is (1 − Q^{m+2j})·((Q)_{m+j−1}/(Q)_j)·((1 − Q^{m+j})(1 − Qʲ) + Q^{m+j}) (for j = 1 the first term is e_{m+2,0} = (Q)_{m+2}, which the formula gives too), and the right side is ((Q)_{m+j−1}/(Q)_j)·((1 − Qʲ) + Q^{m+3j}(1 − Q^{m+j})). Both brackets, with the factor 1 − Q^{m+2j} on the left, are 1 − Qʲ + Q^{m+3j} − Q^{2m+4j}. For j = 0 and m ≥ 1, (C) holds with e_{m+2,−1} read as 0: Q^m e_{m,0} = Q^m(Q)_m.

Now by (i), with the index j − 1 in x_{m+2},

    x_{m+2} − Q^{m+2}x_m = Q^{m+2}·Σ_{j≥0} (−1)^{j−1}Q^{j(j−1)/2}·γ_{m+2j}·(e_{m+2,j−1} + Q^{m+j}e_{m,j})

(the term j = 0, m = 0 has the factor γ₀ = 0). With φ_{m,j} = (−1)ʲQ^{j(j+1)/2}[m + j; j], (C) turns the summand into (Q)_m·γ_{m+2j}·(φ_{m,j−1} − Q^{m+2j}φ_{m,j}), so

    x_{m+2} − Q^{m+2}x_m = Q^{m+2}(Q)_m·Σ_{j≥0} φ_{m,j}·(γ_{m+2j+2} − Q^{m+2j}γ_{m+2j}) = 2·Q^{m+2}(Q)_m·Σ_j φ_{m,j}.

(iii) [m; i][m + l; l] = (Q)_{m+l}/((Q)_i(Q)_{m−i}(Q)_l). With m = i + r and N = r + l the left side is Qⁱ·Σ_N [i + N; N]·Q^N·Σ_l [N; l](−1)^l Q^{l(l−1)/2}, and the inner sum is (1; Q)_N, which is 0 for N ≥ 1. All rearrangements are of series whose terms have growing orders in Q. ∎

*Remark.* (ii) is the relation γ_{n+2} = Q^nγ_n + 2 of the coefficients of L, that is L(x) = x²L(Qx) + x(1 + x)/(1 − x), seen through the q-Hermite polynomials. It has two steps in m and no third term; this is what was missing in v148 §6 Remark 1 (vi) to (viii).

---

### [v149 §3] From Θ to Θ·E

**Lemma P128 ((i) classical, with a proof; (ii) proved).** (i) Let h_κ(t, u) = Σ_i [κ; i]tⁱu^{κ−i}. As power series in t, u,

    Σ_κ H_κ(z)·h_κ(t, u)/(Q)_κ = (tu; Q)∞ / ((tz)∞(t/z)∞(uz)∞(u/z)∞)      (the q-Mehler formula).

(ii) Let G_i = Σ_{κ=0}^{i} [i; κ]·(−1)^{i−κ}·Q^{(i−κ)(i−κ+1)/2}·ỹ_κ. Then G_i = Σ_{l≥0} x_{i+l}/(Q)_l.

*Proof.* (i) Let R(y) = 1/((ty)∞(uy)∞) = Σ_κ h_κ(t, u)y^κ/(Q)_κ (the q-binomial series twice). From R(Qy) = (1 − ty)(1 − uy)R(y): h_{κ+1} = (t + u)h_κ − tu(1 − Q^κ)h_{κ−1}; with t = z, u = 1/z this is H_{κ+1} = (z + z⁻¹)H_κ − (1 − Q^κ)H_{κ−1}. Let D_u f(u) = (f(u) − f(Qu))/u, so that D_u h_κ(t, u) = (1 − Q^κ)h_{κ−1}(t, u), and let F(u) be the left side. Then D_uF = Σ_κ H_{κ+1}h_κ/(Q)_κ = (z + z⁻¹)F − Σ_κ H_κ h_{κ+1}/(Q)_κ, and Σ_κ H_κ h_{κ+1}/(Q)_κ = (t + u)F − tu·Σ_κ H_{κ+1}h_κ/(Q)_κ = (t + u)F − tu·D_uF. So (1 − tu)·D_uF = (z + z⁻¹ − t − u)·F, that is F(Qu) = F(u)·(1 − uz)(1 − u/z)/(1 − tu). With F(0) = Σ_κ H_κ t^κ/(Q)_κ = 1/((tz)∞(t/z)∞), iteration gives the right side.

(ii) Put t = s, u = sw in (i): h_κ(s, sw) = s^κ h_κ(w) with h_κ(w) = Σ_i [κ; i]wⁱ, and tu = Qw. So (Qw)∞·E(z)·K_{sw}(z) = Σ_n sⁿh_n(w)H_n(z)/(Q)_n with K_{sw}(z) = 1/((swz)∞(sw/z)∞) = Σ_κ H_κ(z)(sw)^κ/(Q)_κ, an identity in ℚ[w][z, z⁻¹][[s]]. Multiply by Θ(z)L(sz) and take the constant term:

    (Qw)∞·Σ_κ ỹ_κ w^κ/(Q)_κ = Σ_n h_n(w)·x_n/(Q)_n.

The coefficient of wⁱ, times (Q)_i, is the claim: (Qw)∞ = Σ_l (−1)^l Q^{l(l+1)/2}w^l/(Q)_l on the left, [n; i](Q)_i/(Q)_n = 1/(Q)_{n−i} on the right. ∎

**Lemma P129 (proved).** Let v₀, v₁, … and c be power series in Q and B_i = Σ_{κ=0}^{i} [i; κ]·(−1)^{i−κ}·Q^{(i−κ)(i−κ+1)/2}·v_κ. Then v_κ = Σ_i [κ; i]Q^{κ−i}B_i, and

    v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1} for every κ ≥ 0    if and only if    B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i for every i ≥ 0.

*Proof.* Let U(w) = Σ_κ v_κ w^κ/(Q)_κ, e(w) = 1/(Qw; Q)∞ and V = U/e = Σ_i B_i wⁱ/(Q)_i; U = e·V gives the inverse formula. Let T f(w) = f(Qw) and D = (1 − T)/w, so D(w^κ/(Q)_κ) = w^{κ−1}/(Q)_{κ−1} and TD = Q⁻¹DT. The relation for v is (D² − Q·D − Q²T)U = −c·Q²·e. Since Te = (1 − Qw)e, D(eV) = e·(D + QT)V, and the relation becomes 𝔇V = −c·Q² with

    𝔇 = (D + QT)² − Q(D + QT) − Q²(1 − Qw)T = D² + (1 + Q)DT − Q·D + Q²T² − 2Q²T + Q³wT.

The coefficient of w^{i−2}, times (Q)_{i−2}, is

    (R4)   B_i + (Q^{i−1} + Qⁱ − Q)·B_{i−1} + (Q^{2i−2} − 2Qⁱ)·B_{i−2} + Qⁱ(1 − Q^{i−2})·B_{i−3} = −c·Q²·δ_{i,2}     (i ≥ 2).

Let Δ_i = B_i + QⁱB_{i−1} − QⁱB_{i−2} + c·Qⁱ(Q)_{i−2} for i ≥ 2. Then the left side of (R4) minus its right side is Δ₂ for i = 2 and Δ_i + (Q^{i−1} − Q)·Δ_{i−1} for i ≥ 3 (the terms with c cancel: Qⁱ(Q)_{i−2} + (Q^{i−1} − Q)Q^{i−1}(Q)_{i−3} = 0). So (R4) for every i ≥ 2 is Δ_i = 0 for every i ≥ 2. ∎

---

### [v149 §4] The two starting values, and the proof of Theorem 144

**Lemma P130 (proved).** With n = a + b + 1,

    (α)   2P₁ = Σ_{a,b≥0} Q^{ab+n/2}·θ_n = ỹ₀,        (β)   2Q·P₃ = Σ_{a,b≥0} Q^{ab+(n+1)/2}·(θ_{n+1} + θ_{n−1}) = ỹ₁.

*Proof.* The second equalities are Lemma P123 (H₁ = z + z⁻¹). The cone sums are (`docs/blr-components-theorems-v1.md` §0.2 with p = 5, p′ = 3; (α₀, β₀) = (3, 1) for P₁ and (1, 1) for P₃)

    𝒩⁻ = Σ w·(−1)^{ν+n′}·Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120},   X = 10n′ + α₀, Y = 6ν + β₀, (ν, n′) ∈ ℤ², |X| ≤ |Y|,

with w = 1 for |X| < |Y| and w = ½ for |X| = |Y|. Since θ_n = τ(n) − τ(n − 2) and θ_{n+1} + θ_{n−1} = τ(n + 1) − τ(n − 3), the two double sums have four families of terms. Each summand depends on a, b through ab and a + b only, so Σ_{a,b≥0} = Σ_{a≥b≥0} with the weight 2 for a > b and 1 for a = b. For a ≥ b ≥ 0 put

| sum | term | not zero for | sign | X | \|Y\| | \|Y\| mod 6 |
| --- | --- | --- | --- | --- | --- | --- |
| (α) | τ(n) | n ≢ 2 mod 3 | (−1)^{⌊n/3⌋} | −(10b + 7) | 2a + 8b + 7 | 2n − 1 |
| (α) | −τ(n − 2) | n ≢ 1 mod 3 | −(−1)^{⌊(n−2)/3⌋} | 10b + 3 | 2a + 8b + 3 | 2n + 1 |
| (β) | τ(n + 1) | n ≢ 1 mod 3 | (−1)^{⌊(n+1)/3⌋} | −(10b + 9) | 2a + 8b + 9 | 2n + 1 |
| (β) | −τ(n − 3) | n ≢ 2 mod 3 | −(−1)^{⌊(n−3)/3⌋} | 10b + 1 | 2a + 8b + 1 | 2n − 1 |

and let Y = ±|Y| with the sign for which Y ≡ 1 mod 6.

*Exponents.* 120·(ab + n/2 + n(n + 2)/6) = 20a² + 20b² + 160ab + 140a + 140b + 120 = 5(2a + 8b + 7)² − 3(10b + 7)² + 22, and in the same way 120·(ab + n/2 + n(n − 2)/6) = 5(2a + 8b + 3)² − 3(10b + 3)² + 22, 120·(ab + (n + 1)/2 + (n + 1)(n + 3)/6) = 5(2a + 8b + 9)² − 3(10b + 9)² + 118, 120·(ab + (n + 1)/2 + (n − 1)(n − 3)/6) = 5(2a + 8b + 1)² − 3(10b + 1)² + 118. These are the exponents of the cone sums (22 = 3·9 − 5; 118 = 120 + 3 − 5, the factor Q of (β)).

*The cone.* In every row |Y| − |X| = 2(a − b). So a ≥ b is |X| ≤ |Y|, and a = b is the edge |X| = |Y|: the weights 2 and 1 are twice the weights 1 and ½.

*One to one.* In every row X ≡ α₀ mod 10, and |Y| ≡ ±1 mod 6 exactly for the residues of n for which the term is not zero (the excluded residue gives |Y| ≡ 3). Conversely let (X, Y) be a point of the cone. If X > 0 take the second (fourth) row with b = (X − α₀)/10, if X < 0 the first (third) row with b = (−X − 10 + α₀)/10; in both cases b ≥ 0, and a = (|Y| − |X|)/2 + b is an integer (X and Y are odd) with a ≥ b. Then |Y| ≡ ±1 mod 6 forces the residue of n to be one for which the term is not zero.

*Signs.* With 2a + 8b = 2n + 6b − 2 one finds ν, and n′ = b for X > 0, n′ = −b − 1 for X < 0:

| row | n | ν | (−1)^{ν+n′} | sign of the term |
| --- | --- | --- | --- | --- |
| 1 | 3k + 1 | k + b + 1 | (−1)ᵏ | (−1)ᵏ |
| 1 | 3k | −(k + b + 1) | (−1)ᵏ | (−1)ᵏ |
| 2 | 3k | k + b | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |
| 2 | 3k + 2 | −(k + b + 1) | (−1)^{k+1} | −(−1)ᵏ = (−1)^{k+1} |
| 3 | 3k | k + b + 1 | (−1)ᵏ | (−1)ᵏ |
| 3 | 3k + 2 | −(k + b + 2) | (−1)^{k+1} | (−1)^{k+1} |
| 4 | 3k + 1 | k + b | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |
| 4 | 3k | −(k + b) | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |

(for example row 1, n = 3k + 1: |Y| = 2n + 6b + 5 = 6(k + b + 1) + 1, so Y = |Y| and ν = k + b + 1). So the two sums agree term by term with twice the cone sums. ∎

**Proof of Theorem 144.** By Lemma P128 (ii) and Lemma P127 (ii),

    G_{i+2} = Σ_l x_{i+2+l}/(Q)_l = Q^{i+2}·Σ_l Q^l·x_{i+l}/(Q)_l + 2Q^{i+2}(Q)_i·Σ_l Q^l·[i + l; l]·φ_{i+l}(1).

In the first sum Q^l = 1 − (1 − Q^l), so it is G_i − G_{i+1}. The second sum is Q^{−i}·Σ_{m≥i} [m; i]Q^mφ_m(1) = 1 by Lemma P127 (iii). Hence G_{i+2} + Q^{i+2}G_{i+1} − Q^{i+2}G_i = 2Q^{i+2}(Q)_i for every i ≥ 0. By Lemma P129 with v = ỹ and c = −2, ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}, so −½ỹ_κ satisfies the three-term relation of the lattice values. By Lemma P130, −½ỹ₀ = −P₁ = u₀ and −½ỹ₁ = −Q·P₃ = u₋₁. ∎

*What the proof uses.* The Jacobi triple product and Euler's pentagonal number theorem (through Lemmas P123, P126), the q-binomial theorem, the q-Mehler formula (proved above), and the definition of the cone sums. It does not use Theorem 103 of v96 (u₀ = −P₁ for the lattice values defined through Ĝ), Lemma P80 of v102, or any Bailey pair.

**Corollary 25 (proved, given Lemma P80 of v102).** For every κ ≥ 0,

    Q^κ·(Q)∞·Σ_{n≥1} γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ = −Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{n≥1} γ_n·Q^{n/2}·θ_{n+κ−2m}

(1/(Q)_N = 0 for N < 0). For κ = 0: (Q)∞·Σ_{n≥1} γ_n Qⁿ/(Q)_n = −Σ_{n≥1} γ_n Q^{n/2}θ_n = −2P₁.

*Proof.* Lemma P80 of v102 says 2Qᵏu_k/(Q)∞ = [Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1} for the lattice values u_k = Ĝ(−Qᵏ), which satisfy u₀ = −P₁, u₋₁ = −Q·P₃ (Theorem 103 of v96) and the three-term relation. On the diagonals a + B − 1 = ±n the sums of Q^{aB} are Qⁿγ_n and γ_n (v102 §2 Remark 3). The right side is Theorem 144 with Lemma P123. ∎

*From `docs/addendum-v150.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v148, v149: u_j the lattice values of k = 1; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z), E(z), L(x) = Σ_n γ_n xⁿ, τ(N), θ_N = τ(N) − τ(N − 2) as in v148; 𝒩⁻_{(α,β)} the negative cone sums (§0.2, with p = 2k + 3, p′ = 2k + 1); 𝔲_±, 𝔴_±, 𝔳_± the six single sums of k = 2 and z₀₀, z₀₁, z₁₀, z₁₁ Rogers' series (§0.2 C); T₁, …, T₄ the theta series of Theorem 118, (Q)∞·(z₁₀, z₀₀, z₀₁, z₁₁) = (T₁, T₂, T₃, T₄):

    T₁ = Σ_i (Q^{15i²+2i} − Q^{15i²+8i+1}),  T₂ = Σ_i (Q^{15i²−i} − Q^{15i²+11i+2}),  T₃ = Σ_i (Q^{15i²−4i} − Q^{15i²+14i+3}),  T₄ = Σ_i (Q^{15i²−7i} − Q^{15i²+17i+4}).

CT is the constant term in z; n = a + b + 1 in every double sum. New here, for ε ∈ {0, 1}, integers m, j ≥ 0, an odd P ≥ 3 and an odd β with 1 ≤ β ≤ P − 2:

    Ξ_ε(z) = Σ_{d ≡ ε mod 2} Q^{d²/4}·z^d,      Ξ = Ξ₀ + Ξ₁,      U_j(z) = z^j + z^{j−2} + … + z^{−j},
    T_ε(m) = Σ_{N ≡ m+ε mod 2} Q^{(N−m)²/4}·τ(N),      Γ_{j,ε} = Σ_{n≥1} γ_n·sⁿ·(T_ε(n + j) − T_ε(n − j − 2)),
    b_β(m) = (−1)^{⌊m/P⌋}·Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)}  if m + 1 ≡ ±(P − β)/2 mod P,   b_β(m) = 0 otherwise.

For P = 3: b₁(m) = τ(m). For P = 5: b₃(m) = ±Q^{m(m+2)/10} for m ≡ 0, 3 mod 5 and b₁(m) = ±Q^{(m²+2m+2)/10} for m ≡ 1, 2 mod 5.

*From `docs/addendum-v150.md`, §1–§5; text unchanged.*

### [v150 §1] The statement and the plan

**Theorem 145 (proved, given Theorem 111 of v104, Theorem 114 of v105, Theorem 118 of v107, Lemma P83 of v104 and Theorem 144 of v149).** For ℓ = 1, 2 and β = 5 − 2ℓ,

    rule(F₁(2, ℓ)) = −𝒩⁻_{(5,β)},     rule(A₃(2, ℓ)) = +𝒩⁻_{(3,β)},     rule(F₃(2, ℓ)) = +𝒩⁻_{(1,β)}

as power series in Q.

The proof is in §5. The inputs from earlier addenda are: the collapse (Theorems 111, 114: the six rules are combinations of 𝔲_±, 𝔴_±, 𝔳_± with Rogers' series as coefficients), Rogers' identities in the form (Q)∞z = T (Theorem 118), the determinant z₀₀z₁₀ − Q·z₀₁z₁₁ = 1 (Lemma P83), and the formula for the lattice values (Theorem 144).

---

### [v150 §2] The six single sums as double sums

**Lemma P131 ((i) proved, given the Durfee rectangle identity; (ii) proved; (iii) proved, given Theorem 144).**

(i) For every j ≥ 0: Σ_{κ≥0} Q^{κ²/4 − jκ/2}·H_κ(z)/(Q)_κ = Q^{−j²/4}·H_j(z)·Ξ(z)/(Q)∞.

(ii) For every integer N: CT[Θ·E·z^N·Ξ_ε] = T_ε(N) − T_ε(N − 2), and CT[Θ·E·z^N·U_j·Ξ_ε] = T_ε(N + j) − T_ε(N − j − 2).

(iii) (Q)∞·(𝔲₊, 𝔲₋, 𝔴₊, 𝔴₋, 𝔳₊, 𝔳₋) = −½·(Γ_{0,0}, Q^{1/4}Γ_{0,1}, Q^{−1/4}Γ_{1,1}, Q^{1/2}Γ_{1,0}, Q·Γ_{2,0}, Q^{5/4}Γ_{2,1}).

*Proof.* (i) Let W_t(z) = Σ_κ Q^{κ²/4}t^κH_κ(z)/(Q)_κ. For t = 1 the coefficient of z^d is Σ_{a−b=d} Q^{(a+b)²/4}/((Q)_a(Q)_b) = Q^{d²/4}·Σ_{b≥0} Q^{b(b+|d|)}/((Q)_b(Q)_{b+|d|}) = Q^{d²/4}/(Q)∞ (the Durfee rectangle identity, classical), so W₁ = Ξ/(Q)∞. From (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}, shifting the index in both sums,

    (z + z⁻¹)·W_t = Q^{1/4}t⁻¹·(W_{t/s} − W_{ts}) + Q^{1/4}t·W_{ts},    that is    W_{t/s} = Q^{−1/4}t·(z + z⁻¹)·W_t + (1 − t²)·W_{ts}.

At t = s^{−j}, with the claim for j and j − 1 (for j = 0 the last term has the factor 1 − Q⁰): W_{s^{−j−1}} = Q^{−(j+1)²/4}·((z + z⁻¹)H_j − (1 − Q^j)H_{j−1})·Ξ/(Q)∞ = Q^{−(j+1)²/4}H_{j+1}Ξ/(Q)∞.

(ii) By Lemma P123, CT[ΘE·z^N·Ξ_ε] = Σ_{d≡ε} Q^{d²/4}θ_{N+d} = Σ_{d≡ε} Q^{d²/4}τ(N + d) − Σ_{d≡ε} Q^{d²/4}τ(N − 2 + d). With M = N + d the first sum is T_ε(N), and in the same way the second is T_ε(N − 2). For U_j the sum over the powers z^{j−2i} telescopes.

(iii) Let A_{j,ε} = Σ_{κ≡ε mod 2} Q^{κ²/4 − (j+1)κ/2}·u_{−κ}/(Q)_κ. By Theorem 144 and (i), A_{j,ε} = −½·CT[ΘE·L(sz)·(the part of W_{s^{−j}} of parity ε in z)] = −(Q^{−j²/4}/(2(Q)∞))·CT[ΘE·L(sz)·H_j·Ξ_{ε+j}] (the index of Ξ mod 2), and CT[ΘE·L(sz)·F] = Σ_n γ_n sⁿ CT[ΘE·zⁿF]. Comparing exponents (κ = 2i or 2i + 1):

    𝔲₊ = A_{0,0},  𝔲₋ = Q^{1/4}A_{0,1},  𝔴₊ = A_{1,0},  𝔴₋ = Q^{3/4}A_{1,1},  𝔳₊ = Q²(A_{2,0} − A_{0,0}),  𝔳₋ = Q^{9/4}(A_{2,1} − A_{0,1}),

the last two because 1/(Q)_{κ−1} = (1 − Q^κ)/(Q)_κ. Now H₀ = U₀, H₁ = U₁ and Q⁻¹H₂ − 1 = Q⁻¹U₂, so by (ii): A_{0,ε} = −Γ_{0,ε}/(2(Q)∞), A_{1,ε} = −Q^{−1/4}Γ_{1,ε+1}/(2(Q)∞), A_{2,ε} − A_{0,ε} = −Q⁻¹Γ_{2,ε}/(2(Q)∞). ∎

*Remark.* The three pairs of sums carry U₀, U₁, U₂: the weights of v104 ("one kernel", §0.2 C) are exactly those for which the q-Hermite polynomial H_j is replaced by the polynomial U_j without Q, and (1 − z⁻²)·U_j(z) = z^j − z^{−j−2} is what makes the sums telescope.

---

### [v150 §3] The theta coefficients

**Lemma P132 (proved).** For every integer m,

    (T₀(m), Q^{1/4}·T₁(m)) = (−1)^{⌊m/5⌋}·Q^{m(m+2)/10} × { (T₁, Q·T₄) if m ≡ 0, 3 mod 5;   Q^{1/5}·(T₃, T₂) if m ≡ 1, 2 mod 5;   (0, 0) if m ≡ 4 mod 5 }.

*Proof.* In T_ε(m) write N = 6i + r with r ∈ {0, 1, 3, 4} (τ(N) = 0 for N ≡ 2 mod 3); the sign of τ(N) is + for r = 0, 1 and − for r = 3, 4, and r ≡ m + ε mod 2. The exponent is

    (N − m)²/4 + N(N + 2)/6 = (5N − 3m + 2)²/60 + m(m + 2)/10 − 1/15 = (30i + c)²/60 + m(m + 2)/10 − 1/15,   c = 5r − 3m + 2.

With ϑ_c = Σ_i Q^{(30i+c)²/60} = ϑ_{−c} = ϑ_{c+30}:

    T_ε(m) = Q^{m(m+2)/10 − 1/15}·(ϑ_{2−3m} − ϑ_{22−3m}) for m + ε even,     T_ε(m) = Q^{m(m+2)/10 − 1/15}·(ϑ_{7−3m} − ϑ_{17−3m}) for m + ε odd.

Completing the squares in the definitions, T₁ = Q^{−1/15}(ϑ₂ − ϑ₈), T₂ = Q^{−1/60}(ϑ₁ − ϑ₁₁), T₃ = Q^{−4/15}(ϑ₄ − ϑ₁₄), T₄ = Q^{−49/60}(ϑ₇ − ϑ₁₇). Both pairs of indices depend on m mod 10 only:

| m mod 10 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T₀(m): indices | 2, 22 | 4, 14 | 26, 16 | 28, 8 | 20, 10 | 22, 2 | 14, 4 | 16, 26 | 8, 28 | 10, 20 |
| T₀(m): value | ϑ₂ − ϑ₈ | ϑ₄ − ϑ₁₄ | ϑ₄ − ϑ₁₄ | ϑ₂ − ϑ₈ | 0 | −(ϑ₂ − ϑ₈) | −(ϑ₄ − ϑ₁₄) | −(ϑ₄ − ϑ₁₄) | −(ϑ₂ − ϑ₈) | 0 |
| T₁(m): indices | 7, 17 | 29, 19 | 1, 11 | 23, 13 | 25, 5 | 17, 7 | 19, 29 | 11, 1 | 13, 23 | 5, 25 |
| T₁(m): value | ϑ₇ − ϑ₁₇ | ϑ₁ − ϑ₁₁ | ϑ₁ − ϑ₁₁ | ϑ₇ − ϑ₁₇ | 0 | −(ϑ₇ − ϑ₁₇) | −(ϑ₁ − ϑ₁₁) | −(ϑ₁ − ϑ₁₁) | −(ϑ₇ − ϑ₁₇) | 0 |

(the indices are reduced mod 30, and ϑ_c = ϑ_{30−c}). The sign is (−1)^{⌊m/5⌋}, and the powers of Q are Q^{−1/15}·Q^{1/15} = 1 for T₁, Q^{−1/15+4/15} = Q^{1/5} for T₃, Q^{1/4−1/15+49/60} = Q for Q^{1/4}T₄ and Q^{1/4−1/15+1/60} = Q^{1/5} for Q^{1/4}T₂. ∎

**Lemma P133 (proved, given Theorem 118 of v107 and Lemma P83 of v104).** With P = 5, for every integer m,

    T₂·T₀(m) − Q^{1/4}·T₃·T₁(m) = (Q)∞²·b₃(m),        Q^{1/4}·T₁·T₁(m) − Q·T₄·T₀(m) = (Q)∞²·b₁(m).

*Proof.* By Theorem 118 and Lemma P83 at x = 1, T₁T₂ − Q·T₃T₄ = (Q)∞²·(z₀₀z₁₀ − Q·z₀₁z₁₁) = (Q)∞². By Lemma P132, for m ≡ 0, 3 mod 5 the two left sides are (−1)^{⌊m/5⌋}Q^{m(m+2)/10} times T₂T₁ − Q·T₃T₄ and Q·T₁T₄ − Q·T₄T₁ = 0; for m ≡ 1, 2 mod 5 they are (−1)^{⌊m/5⌋}Q^{m(m+2)/10+1/5} times T₂T₃ − T₃T₂ = 0 and T₁T₂ − Q·T₄T₃; for m ≡ 4 mod 5 both are 0. These are (Q)∞² times b₃(m) and b₁(m): m ≡ 0, 3 mod 5 is m + 1 ≡ ±1, m ≡ 1, 2 is m + 1 ≡ ±2, and ((P − 2)² − β²)/(8P) is 0 for β = 3 and 1/5 for β = 1. ∎

So the only relation between theta series that enters is the determinant of the collapse.

---

### [v150 §4] The folding, for every k

**Lemma P134 (proved).** Let P ≥ 3 be odd, p = P + 2, 0 ≤ j ≤ (P − 1)/2, α = P − 2j, and β odd with 1 ≤ β ≤ P − 2. Let

    𝒩⁻_{(α,β)} = Σ w·(−1)^{ν+n′}·Q^{(pY² − PX² + Pα² − pβ²)/(8pP)},   X = 2pn′ + α, Y = 2Pν + β, (ν, n′) ∈ ℤ², |X| ≤ |Y|,

with w = 1 for |X| < |Y| and w = ½ for |X| = |Y| (the negative cone sum of §0.2 for p′ = P). Then

    2·Q^{j/2}·𝒩⁻_{(α,β)} = Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + j) − b_β(n − j − 2)).

*Proof.* The summand depends on a, b through ab and a + b, so the sum is Σ_{a≥b≥0} with the weight 2 for a > b and 1 for a = b. For a ≥ b ≥ 0 put

| term | m | X | \|Y\| |
| --- | --- | --- | --- |
| b_β(n + j) | n + j | −(2pb + p + 2j + 2) | 2a + 2(P + 1)b + p + 2j + 2 |
| −b_β(n − j − 2) | n − j − 2 | 2pb + α | 2a + 2(P + 1)b + α |

and Y = ±|Y| with the sign for which Y ≡ β mod 2P (see below).

*Exponents.* For both rows 8pP·(ab + (n − j)/2 + m(m + 2)/(2P) + ((P − 2)² − β²)/(8P)) = pY² − PX² + Pα² − pβ². Indeed 8pP·ab + 4p·n² = 4pa² + 4pb² + 8p(P + 1)ab + 8p(a + b) + 4p, and p·(2a + 2(P + 1)b)² − P·(2pb)² has the same quadratic part, since 4p(P + 1)² − 4p²P = 4p. The linear parts are 4p(P ± (2j + 2))·n and fix the constants y₀ = x₀ = p + 2j + 2 in the first row and y₀ = x₀ = α in the second. The constant terms agree: for the second row, at a = b = 0, 4p((1 − j)P + j² − 1) + p((P − 2)² − β²) − 2α² = Pα² − pβ², and for the first row 4p((1 − j)P + (j + 1)(j + 3)) + p((P − 2)² − β²) − 2(p + 2j + 2)² = Pα² − pβ²; both are polynomial identities in P and j with p = P + 2, α = P − 2j.

*The cone.* In both rows |Y| − |X| = 2(a − b): a ≥ b is |X| ≤ |Y|, and a = b is the edge, with the weights 2 and 1.

*One to one.* In both rows X ≡ α mod 2p (−(p + 2j + 2) ≡ p − 2j − 2 = α), and |Y| = 2(m + 1) + P + 2Pb. So |Y| ≡ ±β mod 2P if and only if m + 1 ≡ ±(P − β)/2 mod P, that is, if and only if b_β(m) ≠ 0. Conversely a point (X, Y) of the cone with X > 0 is the second row with b = (X − α)/(2p), a point with X < 0 the first row with b = (−X − p − 2j − 2)/(2p) ≥ 0 (X ≤ α − 2p), and a = (|Y| − |X|)/2 + b ≥ b is an integer.

*Signs.* Write m + 1 = Pt + r with 0 < r < P, so ⌊m/P⌋ = t (also for negative m). If r = (P − β)/2 then |Y| = 2P(t + 1 + b) − β, Y = −|Y| and ν = −(t + b + 1); if r = (P + β)/2 then |Y| = 2P(t + 1 + b) + β, Y = |Y| and ν = t + b + 1. In the second row n′ = b and (−1)^{ν+n′} = (−1)^{t+1}, the sign of −b_β(m); in the first row n′ = −b − 1 and (−1)^{ν+n′} = (−1)^t, the sign of b_β(m). ∎

*Remarks.* 1. The terms with n − j − 2 < 0 are included: for negative m the definition of b_β(m) is used as it stands. 2. For P = 3 (j = 0, 1; β = 1) this is Lemma P130. 3. The quadratic form is ab + (a + b)²/(2P) = (a² + (2P + 2)ab + b²)/(2P), of discriminant 4pP.

---

### [v150 §5] The proof of Theorem 145, and what follows

**Proof of Theorem 145.** For j = 0, 1, 2 let

    Γ^{(3)}_j = (T₂·Γ_{j,0} − Q^{1/4}·T₃·Γ_{j,1})/(Q)∞²,       Γ^{(1)}_j = (Q^{1/4}·T₁·Γ_{j,1} − Q·T₄·Γ_{j,0})/(Q)∞².

By Lemma P133, Γ^{(β)}_j = Σ_n γ_n sⁿ·(b_β(n + j) − b_β(n − j − 2)) = Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)), and by Lemma P134 with P = 5 this is 2Q^{j/2}·𝒩⁻_{(5−2j,β)}. By Theorems 111, 114, 118 and Lemma P131 (iii):

    rule(F₁(2, 1)) = z₀₀𝔲₊ − z₀₁𝔲₋ = (T₂·(Q)∞𝔲₊ − T₃·(Q)∞𝔲₋)/(Q)∞² = −½·Γ^{(3)}₀ = −𝒩⁻_{(5,3)},
    rule(F₁(2, 2)) = z₁₀𝔲₋ − Q·z₁₁𝔲₊ = −½·Γ^{(1)}₀ = −𝒩⁻_{(5,1)},
    rule(A₃(2, 1)) = z₀₁𝔴₊ − Q⁻¹z₀₀𝔴₋ = ½·Q^{−1/2}·Γ^{(3)}₁ = 𝒩⁻_{(3,3)},
    rule(A₃(2, 2)) = −z₁₀𝔴₊ + z₁₁𝔴₋ = ½·Q^{−1/2}·Γ^{(1)}₁ = 𝒩⁻_{(3,1)},
    rule(F₃(2, 1)) = −Q⁻²(z₀₀𝔳₊ − z₀₁𝔳₋) = ½·Q⁻¹·Γ^{(3)}₂ = 𝒩⁻_{(1,3)},
    rule(F₃(2, 2)) = Q⁻²(Q·z₁₁𝔳₊ − z₁₀𝔳₋) = ½·Q⁻¹·Γ^{(1)}₂ = 𝒩⁻_{(1,1)}.

(For example the third line: T₃·(−½Q^{−1/4}Γ_{1,1}) − Q⁻¹T₂·(−½Q^{1/2}Γ_{1,0}) = ½Q^{−1/2}(T₂Γ_{1,0} − Q^{1/4}T₃Γ_{1,1}).) ∎

**Corollary 26 (proved, given Theorem 145).** (a) Observation M11 of v101 holds for k = 2: rule(F₁(2, ℓ)) = T_{2,ℓ} and rule(F₃(2, ℓ)) = T^{(3)}_{2,ℓ}. (b) (★) of v104 holds, 𝔲₊ = −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)} and 𝔲₋ = −Q·z₁₁𝒩⁻_{(5,3)} − z₀₀𝒩⁻_{(5,1)}, and so do its analogues for 𝔴_± ((★₃) of v105) and for 𝔳_±. (c) Observation M30 (a) of v144 holds for k = 2 (given Corollary 22 of v145). (d) The relation (†) of v108 holds for all z in the upper half plane (given Corollary 10 of v112, that is, given Theorem 119 of v108, Theorem 108 (c) of v99 and Theorem 103 of v96).

*Proof.* (a) is the first and third pair of Theorem 145 with T_{2,ℓ} = −𝒩⁻_{(5,β)}, T^{(3)}_{2,ℓ} = +𝒩⁻_{(1,β)} (§0.8). (b) The three 2 × 2 matrices of Theorems 111 and 114 are invertible: their determinants are 1, −Q⁻¹ and Q⁻⁴ by Lemma P83. (c), (d) are the equivalences proved in the corollaries named. ∎

*What the proof of Theorem 145 uses.* From before v148: the collapse for k = 2 (Theorems 111, 114), Rogers' identities (Theorem 118), the determinant (Lemma P83). It does not use Observation M14 or Theorems 112, 115 to 117, 119 (the homogeneous parts and their transformation), the valence formula, or the period functions. Corollary 26 (d) turns the direction of v108 to v112 around: there (†) was the missing relation that would have given the six identities.

*From `docs/addendum-v151.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v143 to v150: k ≥ 1; s = Q^{1/2}; [L; m] the Gaussian binomial in Q, which is 0 unless m is an integer with 0 ≤ m ≤ L; u_j the lattice values of k = 1; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z), E(z) = 1/((sz)∞(s/z)∞), L(x) = Σ_n γ_n xⁿ as in v148; 𝒩⁻_{(α,β)} the negative cone sums (with p = 2k + 3, p′ = 2k + 1); X_L(r, s) = X^{(k)}_L(r, s) the finitized characters of M(k, k+1), X̃ the same at 1/Q; N^{(k)}(ρ, σ) the numerators of the characters of M(k+1, 2k+1); the matrix C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞ and the sums 𝔑_{r,ρ} of v144; P = 2k + 1, β = P − 2ℓ and b_β(m) as in v150. CT is the constant term in z; n = a + b + 1 in every double sum. In full:

    X_L(r, s) = Σ_j ( Q^{j(k(k+1)j + (k+1)r − ks)}·[L; (L − r + s)/2 − (k+1)j] − Q^{(kj + r)((k+1)j + s)}·[L; (L − r − s)/2 − (k+1)j] ),
    N^{(k)}(ρ, σ) = Σ_n ( Q^{n((k+1)(2k+1)n + (2k+1)ρ − (k+1)σ)} − Q^{((k+1)n + ρ)((2k+1)n + σ)} ),
    𝔑_{r,ρ} = Σ_{κ≥0} Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ,
    b_β(m) = (−1)^{⌊m/P⌋}·Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)}  if m + 1 ≡ ±ℓ mod P,   b_β(m) = 0 otherwise.

New here, for an integer r, 1 ≤ ρ ≤ k, κ ≥ 0 and integers N, n:

    Y_κ(r, ρ) = Σ_j ( Q^{(k+1)j² − ρj}·[κ; (κ − r + ρ)/2 − (k+1)j] − Q^{(k+1)j² + ρj}·[κ; (κ − r − ρ)/2 − (k+1)j] ),
    μ_{N,κ} = CT[Θ·z^N·H_κ],
    ϑ_ρ(z) = Σ_j Q^{(k+1)j² − ρj}·z^{ρ − 2(k+1)j},     G_{r,ρ}(z) = (z^{−r} − z^r)·(ϑ_ρ(z) − ϑ_{−ρ}(z)),
    J(z) = Σ_n (−1)ⁿ·Q^{n²/2}·zⁿ,     B_β(z) = Σ_m b_β(m)·z^{−m},
    𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)·H_κ(z)/(Q)_κ.

All Laurent series in z here have coefficients in ℤ[[s]] whose orders grow at least linearly with the absolute value of the exponent of z; such series can be multiplied, and the product is associative.

*From `docs/addendum-v151.md`, §1–§5; text unchanged.*

### [v151 §1] The statement and the plan

**Theorem 146 (proved, given Theorem 144 of v149, Lemma P134 of v150, Lemma P126 of v149 and Lemma P119 of v145).** Let k ≥ 1, 1 ≤ r ≤ k + 1 and 1 ≤ ℓ ≤ k. Then, in ℚ((Q^{1/2})),

    Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}.

The proof is in §4. Its inputs from earlier addenda are the formula for the lattice values (Theorem 144: u_{−κ} = −½Q^{κ/2}CT[Θ·E·H_κ·L(sz)]), the moments of the q-Hermite polynomials against Θ (Lemma P126), the folding (Lemma P134) and the orders of u_{−κ} (Lemma P119 (a)); from outside the project, the Jacobi triple product.

The plan is the one of v150 for k = 2, in another order. There the theta coefficients were computed first with E and then combined (Lemmas P131 to P133), which needed Rogers' identities and the determinant of Lemma P83. Here the finitized characters are paired with Θ alone, where all sums are finite (§2); the matrix C is applied next (§3); E comes last, as the factor that the Jacobi triple product removes.

---

### [v151 §2] The finitized characters against Θ

**Lemma P135 (proved, given Lemma P126 of v149).** Let k ≥ 1, r an integer, 1 ≤ ρ ≤ k and κ ≥ 0.

(i) Q^{(κ² − (ρ−r)²)/4}·X̃_κ(r, ρ) = Y_κ(r, ρ), a polynomial in Q with integer coefficients.

(ii) μ_{N,κ} = 0 unless N ≡ κ mod 2 and |N| ≥ κ; μ_{±κ,κ} = (Q)_κ for κ ≥ 1 and μ_{0,0} = 2; μ_{−N,κ} = μ_{N,κ}. For all integers N and t,

    Σ_{κ≥0} [κ; (κ + t)/2]·μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}        (a finite sum, κ ≤ |N|).

(iii) For every integer N: Σ_{κ≥0} Y_κ(r, ρ)·μ_{N,κ}/(Q)_κ is the coefficient of z^N in G_{r,ρ}(z), and G_{r,ρ}(1/z) = G_{r,ρ}(z).

(iv) ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2. So 𝒳_{r,ρ}(z) converges coefficient by coefficient, the coefficient of z^d has order at least (|d| − |r| − 5k − 2)/2, and

    Θ(z)·𝒳_{r,ρ}(z) = G_{r,ρ}(z),        𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ} for r ≥ 1,   𝒳_{0,ρ} = 0.

*Proof.* (i) [κ; m] at 1/Q is Q^{−m(κ−m)}[κ; m], and m(κ − m) = (κ² − t²)/4 for m = (κ + t)/2. In the first sum of X̃_κ(r, ρ) the term j has t = ρ − r − 2(k+1)j, so with the factor in front its exponent is

    (t² − (ρ−r)²)/4 − j(k(k+1)j + (k+1)r − kρ) = (k+1)²j² − (k+1)j(ρ − r) − k(k+1)j² − (k+1)jr + kjρ = (k+1)j² − ρj.

In the second sum t = −ρ − r − 2(k+1)j, (t² − (ρ−r)²)/4 = rρ + (k+1)j(ρ + r) + (k+1)²j², and subtracting (kj + r)((k+1)j + ρ) leaves (k+1)j² + ρj. For 1 ≤ ρ ≤ k both exponents are ≥ 0.

(ii) The first three statements are Lemma P126 (ii), (iii) with N = κ + 2j (for −κ < j < 0 the moment is 0; for j = 0 it is (Q)_κ, or 2 for κ = 0), together with the symmetry of Θ and H_κ under z → 1/z. Hence CT[Θ·H_κ·H_λ] = 0 for κ ≠ λ, since the smaller of the two polynomials has only exponents of absolute value below the larger index, and CT[Θ·H_κ²] = CT[Θ·H_κ·(z^κ + z^{−κ})] = 2(Q)_κ for κ ≥ 1, CT[Θ·H₀²] = 2. Let N ≥ 0. The symmetric Laurent polynomial z^N + z^{−N} is a combination Σ_{κ≤N} a_κH_κ(z), because H_κ = z^κ + z^{−κ} + (terms of smaller exponents) for κ ≥ 1 and H₀ = 1. Pairing with Θ·H_λ gives 2μ_{N,λ} = a_λ·CT[Θ·H_λ²], that is a_λ = μ_{N,λ}/(Q)_λ for every λ ≥ 0. So

    z^N + z^{−N} = Σ_κ μ_{N,κ}·H_κ(z)/(Q)_κ,

and the coefficient of z^t on both sides is the claim (for N = 0 both sides are 2δ_{t,0}; for N < 0 use μ_{−N,κ} = μ_{N,κ}).

(iii) For a fixed N only κ ≤ |N| contribute, and each Y_κ is a finite sum over j. By (ii), with t₁ = ρ − r − 2(k+1)j and t₂ = −ρ − r − 2(k+1)j,

    Σ_κ Y_κ(r, ρ)μ_{N,κ}/(Q)_κ = Σ_j ( Q^{(k+1)j²−ρj}(δ_{t₁,N} + δ_{t₁,−N}) − Q^{(k+1)j²+ρj}(δ_{t₂,N} + δ_{t₂,−N}) ),

which is the coefficient of z^N in

    Σ_j ( Q^{(k+1)j²−ρj}(z^{t₁} + z^{−t₁}) − Q^{(k+1)j²+ρj}(z^{t₂} + z^{−t₂}) ) = z^{−r}ϑ_ρ(z) + z^r·ϑ_ρ(1/z) − z^{−r}ϑ_{−ρ}(z) − z^r·ϑ_{−ρ}(1/z).

With j → −j, ϑ_ρ(1/z) = ϑ_{−ρ}(z). So this is (z^{−r} − z^r)(ϑ_ρ(z) − ϑ_{−ρ}(z)), and it is invariant under z → 1/z.

(iv) Y_κ(r, ρ) = 0 unless κ ≡ r + ρ mod 2; let κ ≡ r + ρ. Let a_j = (k+1)j² − ρj and a′_j = (k+1)j² + ρj, with t₁, t₂ as above. Since Σ_j (Q^{a_j} − Q^{a′_j}) = 0,

    (Q)∞·Y_κ = Σ_j Q^{a_j}·((Q)∞[κ; (κ + t₁)/2] − 1) − Σ_j Q^{a′_j}·((Q)∞[κ; (κ + t₂)/2] − 1).

For |t| ≤ κ and m₀ = (κ − |t|)/2: [κ; (κ + t)/2] = (Q)_κ/((Q)_{m₀}(Q)_{κ−m₀}) with κ − m₀ ≥ m₀, so (Q)∞[κ; (κ + t)/2] ≡ 1 mod Q^{m₀+1}. For |t| > κ the bracket is −1. Both a_j and a′_j are at least (k+1)j² − k|j|, and |t₁|, |t₂| ≤ |r| + k + 2(k+1)|j|. If |t| ≤ κ the term has order at least (k+1)j² − k|j| + (κ − |r| − k)/2 − (k+1)|j| ≥ (κ − |r| − k)/2 − k, because (k+1)j² − (2k+1)|j| ≥ −k for integers j. If |t| > κ then (k+1)|j| > (κ − |r| − k)/2, and (k+1)j² − k|j| ≥ (k+1)|j| − (2k+1) (the difference (k+1)j² − (2k+1)|j| + 2k + 1 has negative discriminant), so the order is above (κ − |r| − k)/2 − 2k − 1. This is the bound. The coefficient of z^d in 𝒳_{r,ρ} is Σ_{κ≥|d|} Y_κ[κ; (κ − d)/2]/(Q)_κ, which converges with the order stated. The coefficient of z^{−N} in Θ·𝒳_{r,ρ} is Σ_κ Y_κμ_{N,κ}/(Q)_κ (a summable family: the coefficients of Θ have orders growing quadratically), and (iii) gives Θ·𝒳_{r,ρ} = G_{r,ρ}.

If Θ·f = 0 for a Laurent series f whose coefficients have orders tending to infinity, then f = 0: otherwise let v be the least order and f₀ ≠ 0 the Laurent polynomial of the coefficients of s^v; Θ ≡ −(z − z⁻¹)² mod s, so the coefficient of s^v in Θ·f is −(z − z⁻¹)²f₀ ≠ 0. Since Θ·U_{r−1}·𝒳_{1,ρ} = U_{r−1}·(z⁻¹ − z)(ϑ_ρ − ϑ_{−ρ}) = G_{r,ρ} and G_{0,ρ} = 0, the last two statements follow. ∎

*Remarks.* 1. The sums in (ii), (iii) are finite, and they are polynomial identities. Without Θ the sum over κ cannot be taken term by term in j: Σ_κ [κ; (κ + t)/2]H_κ(z)/(Q)_κ has coefficients Σ 1/((Q)_a(Q)_b) whose terms do not tend to 0. Only the alternating sum over j converges, which is (iv).
2. (ii) is the expansion of z^N + z^{−N} in q-Hermite polynomials (classical); it is written out because the normalisation with Θ = (Q)∞(z²)∞(z⁻²)∞ is the one of Lemma P126.
3. X_L(0, s) = 0 and 𝒳_{−r,ρ} = −𝒳_{r,ρ}: the rows continue to all integers r as an odd function of r.

---

### [v151 §3] The collapse is a product of two theta series

**Lemma P136 (proved, given the Jacobi triple product, classical).** Let k ≥ 1, 1 ≤ ℓ ≤ k, P = 2k + 1 and β = P − 2ℓ. Then

    Σ_{ρ=1}^{k} (−1)^{ℓ−ρ}·Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)·(ϑ_ρ(z) − ϑ_{−ρ}(z)) = −z⁻¹·J(z)·B_β(z),

and J(z) = (Q)∞/E(z). Hence for every integer r

    E(z)·Σ_{ρ=1}^{k} C_{ℓ,ρ}·G_{r,ρ}(z) = (z^{r−1} − z^{−r−1})·B_β(z).

*Proof.* Write p = k + 1 and p′ = 2k + 1 = P, so P + 1 = 2p, and S(c) = Σ_{t∈ℤ} Q^{(2pp′t + c)²/(4pp′)}; S(−c) = S(c) = S(c + 2pp′).

*The series B_β.* With M = m + 1: b_β(m) ≠ 0 exactly for M = Pt + εℓ with t ∈ ℤ, ε = ±1, and then b_β(m) = ε·(−1)ᵗ·Q^{(M² − ℓ²)/(2P) + (ℓ−1)/2}. Indeed m(m + 2) = M² − 1 and (−4 + (P − 2)² − (P − 2ℓ)²)/(8P) = (ℓ − 1)/2 − ℓ²/(2P); for M = Pt + ℓ, ⌊m/P⌋ = t, and for M = Pt − ℓ, m = P(t − 1) + (P − ℓ − 1) and ⌊m/P⌋ = t − 1.

*The right side.* The coefficient of z^d in −z⁻¹J(z)B_β(z) is the sum over n − M = d of −(−1)ⁿQ^{n²/2}·b_β(M − 1). For n = d + M,

    n²/2 + M²/(2P) = d²/(2(P+1)) + (Pd + (P+1)M)²/(2P(P+1)),     (−1)^{n+t} = (−1)^{d + (P+1)t + εℓ} = (−1)^{d+ℓ},

and Pd + (P + 1)M = p′d + 2p(p′t + εℓ). So the coefficient is

    R_d = −(−1)^{d+ℓ}·Q^{(ℓ−1)/2 − ℓ²/(2P) + d²/(4p)}·(S(p′d + 2pℓ) − S(p′d − 2pℓ)).

*The left side.* Completing the squares, N^{(k)}(ρ, 2ℓ) = Q^{−(p′ρ − 2pℓ)²/(4pp′)}·(S(p′ρ − 2pℓ) − S(p′ρ + 2pℓ)). The exponents of z in ϑ_ρ are d = ρ − 2pj and in ϑ_{−ρ} they are d = −ρ − 2pj; for 1 ≤ ρ ≤ k these are all residues mod 2p except 0 and p.

*Comparison.* For d = ρ − 2pj: S(p′d ± 2pℓ) = S(p′ρ ± 2pℓ), so R_d = (−1)^{ρ+ℓ}·Q^e·N^{(k)}(ρ, 2ℓ) with

    e = (ℓ−1)/2 − ℓ²/(2P) + (ρ − 2pj)²/(4p) + (p′ρ − 2pℓ)²/(4pp′) = (ℓ−1)/2 + ρ²/2 − ρℓ + ℓ²/2 + pj² − ρj

(the terms in ρ²: 1/(4p) + p′/(4p) = 1/2; the terms in ℓ²: −1/(2P) + p/P = 1/2). This is ((ℓ−ρ)² + ℓ − 1)/2 + (k+1)j² − ρj, the exponent on the left. For d = −ρ − 2pj: S(p′d + 2pℓ) = S(p′ρ − 2pℓ) and S(p′d − 2pℓ) = S(p′ρ + 2pℓ), so R_d = −(−1)^{ρ+ℓ}Q^{e′}N^{(k)}(ρ, 2ℓ) with e′ = ((ℓ−ρ)² + ℓ − 1)/2 + (k+1)j² + ρj, again the left side. For d ≡ 0 mod 2p: p′d ≡ 0 mod 2pp′ and S(2pℓ) − S(−2pℓ) = 0. For d ≡ p mod 2p: p′d ≡ pp′ mod 2pp′ and S(pp′ + 2pℓ) = S(−pp′ − 2pℓ) = S(pp′ − 2pℓ), so R_d = 0.

*The consequence.* (Q)∞(sz)∞(s/z)∞ = Σ_n (−1)ⁿQ^{n(n−1)/2}(sz)ⁿ = J(z) (the Jacobi triple product), so J = (Q)∞/E. Dividing the identity by (Q)∞ and multiplying by E(z)(z^{−r} − z^r) gives the last formula, since −z⁻¹(z^{−r} − z^r) = z^{r−1} − z^{−r−1}. ∎

*Remark.* In the coordinates (d, c) = (n − M, Pn + M) the form n²/2 + M²/(2P) is d²/(4(k+1)) + c²/(4(k+1)(2k+1)): the first part is the exponent of the theta series ϑ_{±ρ} in z, the second the exponent of the numerators of M(k+1, 2k+1). The characters of M(k+1, 2k+1) enter the proof only through these numerators; no identity between the characters is used.

---

### [v151 §4] The sums over the lattice values, and the proofs

**Lemma P137 ((i) proved, given Theorem 144 of v149 and Lemma P119 (a) of v145; (ii) proved; (iii) proved, given the same).** Let k ≥ 1, r an integer, 1 ≤ ρ ≤ k and 1 ≤ ℓ ≤ k.

(i) 𝔑_{r,ρ} converges in ℚ((Q^{1/2})), and 𝔑_{r,ρ} = −½·Σ_{n≥1} γ_n·sⁿ·CT[zⁿ·E(z)·G_{r,ρ}(z)].

(ii) For every integer n: Σ_ρ C_{ℓ,ρ}·CT[zⁿ·E(z)·G_{r,ρ}(z)] = b_β(n + r − 1) − b_β(n − r − 1).

(iii) Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −½·Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + r − 1) − b_β(n − r − 1)).

*Proof.* (i) By Lemma P135 (i), 𝔑_{r,ρ} = Σ_κ Q^{−κ/2}Y_κ(r, ρ)u_{−κ}/(Q)_κ, and the κ-th term has order at least κ/2 because ord u_{−κ} ≥ κ (Lemma P119 (a)) and Y_κ is a polynomial. By Theorem 144, with L(sz) = Σ_{n≥1} γ_n sⁿzⁿ and E(z) = Σ_i E_i zⁱ,

    Q^{−κ/2}u_{−κ} = −½·CT[Θ·E·H_κ·L(sz)] = −½·Σ_{n≥1} Σ_i γ_n sⁿ·E_i·μ_{n+i,κ}.

E_i = Σ_{a−b=i} s^{a+b}/((Q)_a(Q)_b) has order at least |i|/2 in Q, and μ_{n+i,κ} = 0 unless κ ≤ |n + i| ≤ n + |i| (Lemma P135 (ii)). So the family Y_κ·γ_n sⁿ·E_i·μ_{n+i,κ}/(Q)_κ over (κ, n, i) has orders at least (n + |i|)/2 and only finitely many members below a given order: it is summable. Summing over κ first, by Lemma P135 (iii),

    𝔑_{r,ρ} = −½·Σ_{n≥1} γ_n sⁿ·Σ_i E_i·(coefficient of z^{n+i} in G_{r,ρ}) = −½·Σ_{n≥1} γ_n sⁿ·CT[zⁿ·E·G_{r,ρ}],

using the symmetry of G_{r,ρ}.

(ii) By Lemma P136, Σ_ρ C_{ℓ,ρ}·E·G_{r,ρ} = (z^{r−1} − z^{−r−1})·Σ_m b_β(m)z^{−m}, and the coefficient of z^{−n} is b_β(n + r − 1) − b_β(n − r − 1).

(iii) From (i) and (ii), and Σ_{n≥1} γ_n sⁿf(n) = Σ_{a,b≥0} Q^{ab+n/2}f(n) with n = a + b + 1, since γ_n = Σ_{a+b=n−1} Q^{ab}. ∎

**Proof of Theorem 146.** Lemma P137 (iii) with j = r − 1, and Lemma P134 of v150 with P = 2k + 1, 0 ≤ j ≤ k and α = P − 2j = 2k + 3 − 2r:

    Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −½·Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)) = −½·2Q^{j/2}·𝒩⁻_{(α,β)}. ∎

**Corollary 27 (proved, given Theorem 146 and Corollary 21 of v144, which is proved, given Theorem 143 of v146 and Theorem 141 of v145).** Let k ≥ 2, 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ.

(a) rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}, rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)} and rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}, as power series in Q.

(b) Observation M11 of v101 holds for every k: R_{k,ℓ} = T_{k,ℓ} and R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}. This contains Observation M13 of v102 (k = 4, 5).

(c) Observation M15 of v105 holds for the three series B_{2k+1} = F₁, A₃ and A₁ = F₃ of every k (their Laurent polynomials are 0), and part (b) of Observation M30 of v144 for these three.

*Proof.* By Corollary 21 of v144, rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ} and rule(A₁) = −Q^{−k/2}Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}. Theorem 146 with r = 1, k, k + 1 gives −𝒩⁻_{(2k+1,β)}, −Q^{(1−k)/2}·(−Q^{(k−1)/2})𝒩⁻_{(3,β)} and −Q^{−k/2}·(−Q^{k/2})𝒩⁻_{(1,β)}. (b), (c): T_{k,ℓ} = −𝒩⁻_{(2k+1,β)} and T^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)} (§0.8 of the theorems document), R = rule(F₁), R^{(3)} = rule(F₃). ∎

*What the chain is.* The rule of v101 for F₁(k, ℓ) is a multiple sum over n₁, …, n_{k−1}, j with the lattice values u_{j−c} of k = 1 in place of the divergent sums. Theorem 143 (v146) and Theorem 141 (v145) collapse it to Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} (Corollary 21 of v144). Theorem 144 (v149) writes the lattice values as moments, Lemmas P135 to P137 evaluate the collapse, and Lemma P134 (v150) folds the double sum onto the cone. Of these, v144, v145 and v150 have not been checked by the second instance.

---

### [v151 §5] The kernel

**Observation M36 (verified for k ≤ 8; proved, given Theorem 150 of v156, which is (a) for every k, and Theorem 152 of v158, which is (b)).** Let ξ_d = ξ^{(1,ρ)}_d be the coefficient of z^d in 𝒳_{1,ρ}(z).

(a) ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d for all d: the 𝒳_{1,ρ} are theta functions of degree 2(k − 1) in z.

(b) For k = 3, (Q)∞·ξ^{(1,ρ)}_d is a power of Q times a character of the Ising model M(3, 4), normalised to begin with 1:

| ρ | d mod 4 | (Q)∞·ξ_d |
| --- | --- | --- |
| 1 | 0 | Q^{d²/8}·χ_{1,1} |
| 1 | 2 | Q^{(d²+4)/8}·χ_{1,3} |
| 2 | 1, 3 | Q^{(d²−1)/8}·χ_{1,2} |
| 3 | 0 | Q^{d²/8}·χ_{1,3} |
| 3 | 2 | Q^{(d²−4)/8}·χ_{1,1} |

*Derivation of (a) from Lemma P135 (iv).* With Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}, Θ = (1 − z²)Θ″ and Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ}). Both Θ″(Qz) = Q⁻³z⁻⁴Θ″(z) and ϑ_{±ρ}(Qz) = Q^{−(k+1)}z^{−2(k+1)}ϑ_{±ρ}(z) hold, and ϑ_ρ − ϑ_{−ρ} vanishes at z = ±Q^{m/2} for every integer m, where Θ″ has its zeros. So the quotient is holomorphic for z ≠ 0 and satisfies 𝒳(Qz) = Q^{1−k}z^{2−2k}𝒳(z), which is (a) for its Laurent coefficients. To make this a proof one has to identify the formal series 𝒳_{1,ρ} with the Laurent expansion of that function; this was not written. v156 proves (a) another way, with formal series only (Theorem 150).

**Interpretation (from memory).** (ϑ_ρ − ϑ_{−ρ})/(z·Θ″) is the Weyl–Kac formula for the character of the integrable module of highest weight ρ − 1 and level k − 1 of the affine Lie algebra of sl₂ (numerator of level k + 1, denominator of level 2). So Lemma P135 says: the generating function of the finitized characters of M(k, k+1) at 1/Q, with the q-Hermite polynomials, is that character, and its rows r are the products with the character U_{r−1} of sl₂. For k = 3 the coefficients are the string functions of level 2, which are Ising characters over (Q)∞; this is (b). Statements of this kind (finitized characters of unitary minimal models at 1/Q and parafermions or string functions) are in the literature on the path sums; none was looked up for this addendum. In these terms Lemma P136 multiplies a theta function of level 1 (J) with one of level P (B_β) and decomposes the product in theta functions of level P + 1 = 2(k + 1) in z.

*From `docs/addendum-v152.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v144, v151: k ≥ 2, 1 ≤ ℓ ≤ k, β = 2k + 1 − 2ℓ, P = 2k + 1; for a component (α, β), r = (2k + 3 − α)/2 with 1 ≤ r ≤ k + 1; s = Q^{1/2}; u_j (j ∈ ℤ) the lattice values of k = 1, with u_j + Q^{j−1}u_{j−1} − Q^{j−2}u_{j−2} = 1 for every j; the series B_α = B[ψ_r] and A_α = A[φ_α] of v105 with the weights ψ_r, φ_α (closed forms: Lemma P104 of v128); the matrix C_{ℓ,ρ}, the sums 𝔑_{r,ρ} and 𝔐_ρ[w], 𝔐³_ρ[w] of v144; Y_κ(r, ρ), G_{r,ρ}, B_β(z), E(z), Θ(z), H_κ(z), U_c(z) = z^c + z^{c−2} + … + z^{−c}, L(x) = Σ γ_n xⁿ with γ_n = Σ_{j<n} Q^{j(n−1−j)} as in v151. New here:

- ψ̃_r(x) is ψ_r(x) with q replaced by 1/Q, a Laurent polynomial in x with coefficients in ℤ[Q, Q⁻¹]; ψ̃₀ = 0.
- V is the module of Laurent polynomials in x over ℤ[s, s⁻¹], η the operator (ηF)(x) = F(Qx), and

      𝒟G(x) = G(x) + Q⁻¹x(1 − x/Q)·G(x/Q),        𝐙F(x) = s·((x/Q)·F(x) + x⁻¹(F(x) − F(Qx))).

- Sym is the module of Laurent polynomials in z over ℤ[s, s⁻¹] that are invariant under z → 1/z; the H_κ, κ ≥ 0, are a basis. τ: Sym → V is the linear map with τ(H_κ) = s^{−κ}x^κ. ζ = z + 1/z.
- For a sequence v = (v_j)_{j∈ℤ} in a module over ℤ[s, s⁻¹] with v_j + Q^{j−1}v_{j−1} − Q^{j−2}v_{j−2} = 1 for all j: Λ_v is the linear map on V with Λ_v[x^e] = v_{−e}, and M_v[f] = Λ_v[τf] for f in Sym. For v = u these are Λ and M; by Theorem 144 of v149, M[f] = −½·CT[Θ·E·L(sz)·f].
- 𝒰_r = s^{1−r}U_{r−1}(z) (𝒰₀ = 0), and P_r(z) = Σ_{m=1}^{r−1} γ_m·𝒰_{r−m}(z) = Σ_{m=1}^{r−1} γ_m·s^{1+m−r}·U_{r−m−1}(z).

*From `docs/addendum-v152.md`, §1–§4; text unchanged.*

### [v152 §1] The weights at q = 1/Q

**Lemma P138 (proved, given Lemma P104 of v128; (ii) also uses Lemma P124 of v148).**

(i) ψ̃₁ = 1, and for r ≥ 1: ψ̃_{r+1}(x) = (x⁻¹ + x/Q)·ψ̃_r(x) + (1 − x/Q)·ψ̃_r(x/Q) − Q⁻¹·ψ̃_{r−1}(x).

(ii) ψ̃_r(1) = γ_r = Σ_{i=0}^{r−1} Q^{i(r−1−i)} for every r ≥ 1.

*Proof.* (i) By Lemma P104, ψ_r = Σ_j B_{r,j}·x^{−j}(qx; q)_j with B_{r+1,j} = B_{r,j−1} + (q^{j+1} + q^{−j})B_{r,j} − q·B_{r−1,j} (Step 4 of its proof). At q = 1/Q: ψ̃_r = Σ_j B̃_{r,j}e_j with e_j(x) = Π_{i=1}^{j} (x⁻¹ − Q^{−i}) and B̃_{r+1,j} = B̃_{r,j−1} + (Q^{−j−1} + Q^j)B̃_{r,j} − Q⁻¹B̃_{r−1,j}. Since e_{j+1} = e_j·(x⁻¹ − Q^{−j−1}),

    ψ̃_{r+1} = Σ_j B̃_{r,j}·e_j·(x⁻¹ + Q^j) − Q⁻¹ψ̃_{r−1}.

Now e_j(x/Q) = Q^j·Π_{i=1}^{j} (x⁻¹ − Q^{−i−1}) = Q^j·e_j(x)·(x⁻¹ − Q^{−j−1})/(x⁻¹ − Q⁻¹), so (1 − x/Q)·e_j(x/Q) = Q^j·e_j(x) − (x/Q)·e_j(x), that is Q^j·e_j = (1 − x/Q)·e_j(x/Q) + (x/Q)·e_j. This gives (i).

(ii) Let Ψ(x, w) = Σ_{r≥1} ψ̃_r(x)·w^{r−1}. By (i), (1 − w/x)(1 − wx/Q)·Ψ(x, w) = 1 + w(1 − x/Q)·Ψ(x/Q, w). At x = Q^{−i} the factors are (1 − wQ^i)(1 − wQ^{−i−1}) and 1 − Q^{−i−1}, so, iterating from x = 1,

    T(w) := Ψ(1, w) = Σ_{n≥0} T_n(w),      T_n(w) = wⁿ·(Q⁻¹; Q⁻¹)_n / ((w; Q)_{n+1}·(w/Q; Q⁻¹)_{n+1})

(the n-th term is divisible by wⁿ). Write q = 1/Q, A_n(w) = 1 − qⁿ − qⁿw and t_n = wⁿ(q; q)_{n−1}A_n(w)/((w; Q)_n(wq; q)_n). For n ≥ 1,

    T_n(w) − Q·w²·T_{n−1}(Qw) = t_n − t_{n+1}:

with the common factor wⁿ(q; q)_{n−1}/((w; Q)_{n+1}(wq; q)_{n+1}) taken out, the left side is (1 − qⁿ) − w·q^{−n}(1 − wqⁿ)(1 − wq^{n+1}) and the right side is A_n(w)(1 − wq^{−n})(1 − wq^{n+1}) − w(1 − qⁿ)A_{n+1}(w); both are 1 − qⁿ − q^{−n}w + (1 + q)w² − q^{n+1}w³. The t_n tend to 0 in the w-adic sense, so

    T(w) − Q·w²·T(Qw) = T₀(w) + t₁ = (1 + w(1 − q − qw))/((1 − w)(1 − wq)) = (1 + w)/(1 − w).

The series Σ_{r≥1} γ_r w^{r−1} = L(w)/w satisfies the same equation, by L(x) = x²L(Qx) + x(1 + x)/(1 − x) (Lemma P124 of v148), and the equation determines the coefficients one after the other (the coefficient of wⁿ in Q·w²·T(Qw) is Q^{n−1} times the coefficient of w^{n−2} in T). ∎

*Remarks.* 1. ψ̃_r(Q) = 1 + Q⁻¹ + … + Q^{1−r}, directly from (i). 2. On the side of q the same statements read ψ_{r+1}(x) = (x⁻¹ + qx)ψ_r(x) + (1 − qx)ψ_r(qx) − q·ψ_{r−1}(x) and ψ_r(1) = Σ_{i<r} q^{−i(r−1−i)}: the value of the weight at x = 1 is the Laurent polynomial of Corollary 9 of v105 with e = r − 1, and its generating function is the series L of v148 at 1/q.

---

### [v152 §2] Multiplication by ψ̃_r and the three-term relation

**Lemma P139 (proved, given Lemma P138; (ii) uses Lemma P126 of v149).**

(i) For all Laurent polynomials ψ, F in x: [(x⁻¹ + x/Q)·ψ + (1 − x/Q)·ψ(x/Q)]·F = ψ·s⁻¹𝐙F + 𝒟(x⁻¹·ψ·ηF). For every solution v and every G in V: Λ_v[𝒟G] = G(1).

(ii) τ(ζ·f) = 𝐙·τ(f) for f in Sym, and (τf)(x = Q) = ½·CT[Θ·E·f].

(iii) For every solution v, every r ≥ 0 and every f in Sym:

    Λ_v[ψ̃_r·τf] = M_v[𝒰_r·f] + (τ(P_r·f))(x = Q).

*Proof.* (i) 𝒟(x⁻¹ψ·ηF) = x⁻¹ψ·ηF + Q⁻¹x(1 − x/Q)·(Q/x)·ψ(x/Q)·F = x⁻¹ψ·ηF + (1 − x/Q)ψ(x/Q)F, and ψ·s⁻¹𝐙F = (x/Q)ψF + x⁻¹ψF − x⁻¹ψ·ηF; the sum is the left side. On a monomial, 𝒟x^e = x^e + Q^{−e−1}x^{e+1} − Q^{−e−2}x^{e+2}, and Λ_v of it is v_{−e} + Q^{−e−1}v_{−e−1} − Q^{−e−2}v_{−e−2} = 1, the relation at j = −e.

(ii) ζH_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}, and 𝐙(s^{−κ}x^κ) = s^{−κ−1}x^{κ+1} + s^{1−κ}(1 − Q^κ)x^{κ−1}. For the second statement, (τH_κ)(Q) = s^κ, and CT[Θ·E·H_κ] = 2s^κ because E = Σ_λ s^λH_λ/(Q)_λ and CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ} (Lemma P135 (ii) of v151, from Lemma P126).

(iii) Let W_r(F) = ψ̃_r·F − 𝒰_r(𝐙)F for F in the image of τ, where 𝒰_r(𝐙) is the polynomial 𝒰_r in ζ applied to 𝐙; by (ii), 𝒰_r(𝐙)τf = τ(𝒰_r f). Since U_r = ζU_{r−1} − U_{r−2}, 𝒰_{r+1} = s⁻¹ζ𝒰_r − Q⁻¹𝒰_{r−1}. By Lemma P138 (i) and (i) with ψ = ψ̃_r:

    ψ̃_{r+1}F = ψ̃_r·s⁻¹𝐙F + 𝒟(x⁻¹ψ̃_r·ηF) − Q⁻¹ψ̃_{r−1}F,   so   W_{r+1}(F) = W_r(s⁻¹𝐙F) − Q⁻¹W_{r−1}(F) + 𝒟(x⁻¹ψ̃_r·ηF).

W₀ = W₁ = 0. So by induction W_r(τf) = 𝒟(G_r(f)) with G₀ = G₁ = 0 and G_{r+1}(f) = G_r(s⁻¹ζf) − Q⁻¹G_{r−1}(f) + x⁻¹ψ̃_r·ητf. The value at x = 1 of the last term is ψ̃_r(1)·(τf)(Q) = γ_r·(τf)(Q) (Lemma P138 (ii)). Hence c_r(f) := G_r(f)(1) satisfies c_{r+1}(f) = c_r(s⁻¹ζf) − Q⁻¹c_{r−1}(f) + γ_r(τf)(Q), c₀ = c₁ = 0. The functions d_r(f) = (τ(P_r f))(Q) satisfy the same recurrence, because P₀ = P₁ = 0 and

    P_{r+1} − s⁻¹ζP_r + Q⁻¹P_{r−1} = γ_r𝒰₁ + Σ_{m=1}^{r−1} γ_m(𝒰_{r+1−m} − s⁻¹ζ𝒰_{r−m} + Q⁻¹𝒰_{r−1−m}) = γ_r.

So c_r = d_r, and Λ_v[ψ̃_rτf] = Λ_v[τ(𝒰_r f)] + Λ_v[𝒟G_r(f)] = M_v[𝒰_r f] + c_r(f). ∎

*Remarks.* 1. (iii) uses only the three-term relation: it holds for every solution, and the constant comes from the 1 on its right side. `bfamily.py` part 3 checks it in the free module on 1, v₀, v₋₁. 2. In the notation of Lemma P104 the map that sends ψ_m to its target D_m = x^{1−m}(1 − q^m x^{2m})/(1 − qx²) is, at q = 1/Q and in the variable y = x/s, the passage from multiplication by ψ̃_m to s^{1−m}U_{m−1}(y): the lemma says that on the lattice values this passage is exact up to the constants (τ(P_m f))(Q). 3. The lattice values of positive index enter here for the first time since v105 (the weights have negative powers of x); nothing about them is needed beyond the relation.

---

### [v152 §3] The theorem

**Theorem 147 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemmas P135, P136, P137 and Theorem 146 of v151, and Lemma P104 of v128).** For k ≥ 2, 1 ≤ ℓ ≤ k, odd 1 ≤ α ≤ 2k + 1, r = (2k + 3 − α)/2 and e = (β − α)/2 = r − ℓ − 1:

    rule(B_α(k, ℓ)) = −𝒩⁻_{(α,β)} + Σ_{i=0}^{e} Q^{i(e−i)}.

*Proof.* By Corollary 21 (a) of v144, rule(B_α) = Σ_ρ C_{ℓ,ρ}𝔐_ρ[ψ_r], and by the definitions (v144, Lemma P135 (i) of v151, Q^{−κ/2}x^κ = τ(H_κ))

    𝔐_ρ[ψ_r] = Σ_{κ≥0} Q^{−κ/2}·Y_κ(1, ρ)·Λ[x^κψ̃_r]/(Q)_κ = Σ_κ Y_κ(1, ρ)·Λ[ψ̃_r·τH_κ]/(Q)_κ.

By Lemma P139 (iii) with v = u and f = H_κ, Λ[ψ̃_r·τH_κ] = s^{1−r}M[U_{r−1}H_κ] + ½CT[Θ·E·P_r·H_κ]. Both parts are summable against Y_κ(1, ρ)/(Q)_κ: U_{r−1}H_κ and P_rH_κ are combinations of the H_λ with λ ≥ κ − r + 1, and M[H_λ] = s^{−λ}u_{−λ}, ½CT[Θ·E·H_λ] = s^λ have orders at least λ/2.

*The first part.* As in the proof of Lemma P137 (i) of v151, with M[f] = −½Σ_n γ_n sⁿ Σ_i E_i·CT[Θ·z^{n+i}f] and CT[Θ·z^N·U_{r−1}H_κ] = Σ_{m=0}^{r−1} μ_{N+r−1−2m,κ}, Lemma P135 (iii) gives

    Σ_κ Y_κ(1, ρ)·M[U_{r−1}H_κ]/(Q)_κ = −½Σ_n γ_n sⁿ·CT[zⁿ·E·U_{r−1}·G_{1,ρ}] = −½Σ_n γ_n sⁿ·CT[zⁿ·E·G_{r,ρ}] = 𝔑_{r,ρ},

because U_{r−1}(z)(z⁻¹ − z) = z^{−r} − z^r. By Theorem 146, s^{1−r}Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −𝒩⁻_{(α,β)}.

*The second part.* In the same way Σ_κ Y_κ(1, ρ)·½CT[Θ·E·P_rH_κ]/(Q)_κ = ½CT[P_r·E·G_{1,ρ}], and by Lemma P136 with r = 1, Σ_ρ C_{ℓ,ρ}·E·G_{1,ρ} = (1 − z⁻²)B_β(z). For c ≥ 0 the sum telescopes: CT[U_c(z)(1 − z⁻²)B_β(z)] = Σ_{i=0}^{c} (b_β(c − 2i) − b_β(c − 2i − 2)) = b_β(c) − b_β(−c − 2). So

    ½CT[P_r(1 − z⁻²)B_β] = ½Σ_{m=1}^{r−1} γ_m·s^{1+m−r}·(b_β(r − m − 1) − b_β(m − r − 1)).

Here 1 ≤ r − m ≤ k, and b_β(n) ≠ 0 only for n + 1 ≡ ±ℓ mod P; among the integers of absolute value at most k these are n + 1 = ±ℓ, with b_β(ℓ − 1) = s^{ℓ−1} and b_β(−ℓ − 1) = −s^{ℓ−1} (v151, proof of Lemma P136). So only m = r − ℓ contributes, if r − ℓ ≥ 1, and the value is ½γ_{r−ℓ}·s^{1−ℓ}·2s^{ℓ−1} = γ_{r−ℓ} = Σ_{i=0}^{e} Q^{i(e−i)}. ∎

**What follows.** (a) Observation M15 of v105 holds for B_α for every k and every component. (b) For every component, Σ_ρ C_{ℓ,ρ}(𝔐_ρ[ψ_r] − Q^{−(r−1)/2}𝔑_{r,ρ}) = Σ_{i=0}^{r−ℓ−1} Q^{i(r−ℓ−1−i)}, the relation at the end of v144 §2; it comes from the three-term relation, as guessed there. (c) For k = 2 the series B₃(2, ℓ), B₁(2, ℓ) of v150 §8 item 2 are settled; A₅(2, ℓ) is not.

---

### [v152 §4] The series A_α: what is prepared

By the definitions of v144 and Lemma P135 (i), with x′ = x/Q and ρ′ = k + 1 − ρ,

    𝔐³_ρ[φ_α] = Q^{−ρ/2}·Σ_{κ≥0} Y_κ(1, ρ′)·Λ[φ̃_α(x′)·x′^κ]/(Q)_κ        (derivation; the case φ₁ = x is the definition of 𝔐³_ρ),

where φ̃_α is φ_α at q = 1/Q. Let m_j(x′) = φ̃_{2j+3}(x′)/x′ for j ≥ −1 (m₋₁ = 1, m₀ = 1/x′) and m₋₂ = 1.

**Lemma P140 (proved, given Lemma P104 of v128).** (i) For j ≥ 0: m_j(x′) = (x′⁻¹ + x′)·m_{j−1}(x′) + (1 − x′)·m_{j−1}(x′/Q) − m_{j−2}(x′).

(ii) Let τ″: Sym → V be the linear map with τ″(H_λ) = x′^{λ+1}, M″_v[f] = Λ_v[τ″f] (so M″_v[H_λ] = Q^{−λ−1}v_{−λ−1}), and Σ(f) the sum of the coefficients of f in the basis H_λ. For every solution v, every j ≥ −1 and every f in Sym:

    Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] + Σ_{i=−1}^{j−1} m_i(x′ = 1/Q)·Σ(U_{j−1−i}·f).

*Proof.* (i) By Lemma P104, φ_{2j+3} − x = Σ_i A_{j,i}ν_i with ν_i = x^{−i}(x; q)_{i+1} and A_{j,i} = δ_{i,0} + A_{j−1,i−1} + (q^{i+1} + q^{−i−1})A_{j−1,i} − A_{j−2,i}. Since ν_{i+1} = ν_i(x⁻¹ − q^{i+1}) and q^{−i−1}ν_i(x) = q⁻¹(1 − x)ν_i(qx) + x·ν_i(x), the functions Φ_j = φ_{2j+3} − x satisfy Φ_j = (1 − x) + (x⁻¹ + x)Φ_{j−1} + q⁻¹(1 − x)Φ_{j−1}(qx) − Φ_{j−2}. Dividing by x, adding 1 and putting q = 1/Q gives (i); the terms without m cancel. (ii) As in Lemma P139: in the variable x, with 𝐙″F = (x/Q)F + x⁻¹(Q·F − ηF), the identity [(Q/x + x/Q)ψ + (1 − x/Q)ψ(x/Q)]·F = ψ·𝐙″F + 𝒟(x⁻¹ψ·ηF) holds, 𝐙″τ″f = τ″(ζf), and (τ″f)(x = Q) = Σ(f). The polynomials U_{j+1} − U_j satisfy the recurrence of the m_j with the same two starting values 1, 1, and the constants satisfy c_j(f) = c_{j−1}(ζf) − c_{j−2}(f) + m_{j−1}(1/Q)·Σ(f) with c₋₁ = c₋₂ = 0, whose solution is the sum stated. ∎

**What is missing (derivation; nothing of this paragraph is proved here; it is carried out in v153, where the product of theta series turns out to be that of Lemma P136 at the argument z/s).** To finish as in §3 one needs Σ_κ Y_κ(c, ρ′)·Q^{−κ−1}u_{−κ−1}/(Q)_κ for the rows c, and the sums Σ_κ Y_κ(c, ρ′)/(Q)_κ. With Theorem 144 the first leads to the moments Σ_κ s^{−κ}Y_κ(c, ρ′)μ_{N,κ+1}/(Q)_κ, in which the index is raised and a power of s is inserted. On the q-Hermite polynomials this is the Askey–Wilson divided difference: the map H_κ ↦ s^{1−κ}(1 − Q^κ)H_{κ−1} is f(z) ↦ s·(f(z/s) − f(sz))/(z − z⁻¹) (classical, from memory; not checked here), so these moments should be ½s(s^{−N} − s^N)·CT[U_{N−1}·G_{c,ρ′}], partial sums of the coefficients of G_{c,ρ′}. Since N^{(k)}(ρ, 2ℓ) = N^{(k)}(k + 1 − ρ, β), the sum over ρ is then again a product of two theta series, now with the characteristic β/2 and with the theta series Σ_m (−1)^m Q^{m(m+1)/2}z^m in place of J, and E(z) times that series at sz and at z/s is a monomial. So the same mechanism should give double sums of signed powers of Q; the folding and the polynomial −Σ_{i=1}^{d−1} Q^{i(d−i)} remain to be done.

*From `docs/addendum-v153.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v152: k ≥ 2, 1 ≤ ℓ ≤ k, P = 2k + 1, β = P − 2ℓ; s = Q^{1/2}; u_j the lattice values of k = 1; H_κ, U_c (with U₋₁ = 0 and U_{−n−1} = −U_{n−1}), Θ, E(z) = Σ_i E_i zⁱ, L(x) = Σ γ_n xⁿ; Sym, the basis H_κ, μ_{N,κ} = CT[Θ·z^N·H_κ]; Y_κ(r, ρ), ϑ_ρ(z) = Σ_j Q^{(k+1)j²−ρj}z^{ρ−2(k+1)j}, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), J(z) = Σ_n (−1)ⁿQ^{n²/2}zⁿ, b_β(m), B_β(z) = Σ_m b_β(m)z^{−m}, the matrix C_{ℓ,ρ} (v151); Λ, M[f] = −½CT[Θ·E·L(sz)·f], the solutions v and Λ_v (v152); x′ = x/Q, m_j(x′) = φ̃_{2j+3}(x′)/x′ (m₋₁ = 1), τ″(H_λ) = x′^{λ+1}, M″_v[f] = Λ_v[τ″f], Σ(f) the sum of the coefficients of f in the basis H_λ (Lemma P140 of v152). New here:

- ρ′ = k + 1 − ρ.
- 𝐓 is the linear map on Sym with 𝐓H_λ = s^{−λ−1}H_{λ+1}. So M″_v[f] = M_v[𝐓f], because Q^{−λ−1}v_{−λ−1} = s^{−λ−1}·M_v[H_{λ+1}].
- For integers c ≥ 0 and n:   w_c(n) = s^{−k−1}·Σ_{i=0}^{c} ( s^{c−2i}·b_β(n + k − c + 2i) − s^{2i−c}·b_β(n − k − 2 − c + 2i) ).
- For an integer a:   𝒰(a) = Σ_{n≥1} γ_n·s^{n−a}·b_β(n + a),   𝒲(a) = 𝒰(a) − Q^{−a−1}·𝒰(−a − 2),   and c(m) = s^{−m}b_β(m).

*From `docs/addendum-v153.md`, §1–§4; text unchanged.*

### [v153 §1] Raising the index is the adjoint of a divided difference

**Lemma P141 (proved, given Lemma P126 of v149 and the generating function of the q-Hermite polynomials, classical).**

(i) For κ ≥ 0: H_κ(z/s) − H_κ(sz) = (z − z⁻¹)·s^{−κ}(1 − Q^κ)·H_{κ−1}(z).

(ii) For f in Sym and every integer N: CT[Θ·z^N·𝐓f] = ½·(s^{−N} − s^N)·CT[Θ·U_{N−1}·f].

(iii) Σ(f) = ½·CT[Θ·E·𝐓f] for f in Sym.

*Proof.* (i) Let K_t(z) = Σ_κ t^κH_κ(z)/(Q)_κ = 1/((tz)∞(t/z)∞). Since (tz/s)∞ = (1 − tz/s)(tsz)∞ and (t/(sz))∞ = (1 − t/(sz))(ts/z)∞, K_t(z/s) = (1 − t/(sz))·K_{t/s}(z) and K_t(sz) = (1 − tz/s)·K_{t/s}(z). So K_t(z/s) − K_t(sz) = (t/s)(z − z⁻¹)K_{t/s}(z); the coefficient of t^κ is (i).

(ii) Let N ≥ 0. By Lemma P135 (ii) of v151, z^N + z^{−N} = Σ_κ μ_{N,κ}H_κ/(Q)_κ. Apply g ↦ g(z/s) − g(sz): the left side becomes (s^{−N} − s^N)(z^N − z^{−N}) = (s^{−N} − s^N)(z − z⁻¹)U_{N−1}, the right side (z − z⁻¹)·Σ_λ s^{−λ−1}μ_{N,λ+1}H_λ/(Q)_λ by (i). Dividing by z − z⁻¹ and pairing with Θ·H_λ (CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ}): (s^{−N} − s^N)·CT[Θ·U_{N−1}H_λ] = 2s^{−λ−1}μ_{N,λ+1} = 2·CT[Θ·z^N·𝐓H_λ]. Both sides are even in N.

(iii) ½CT[Θ·E·g] = Σ_λ g_λs^λ for g = Σ g_λH_λ (Lemma P139 (ii) of v152), and for g = 𝐓f this is Σ_λ f_λ s^{−λ−1}s^{λ+1}. ∎

*Remark.* (i) is the action of the Askey–Wilson operator on the continuous q-Hermite polynomials (classical); it is proved here because the normalisation matters.

---

### [v153 §2] The row sums with the raised index

For c ≥ 0 and 1 ≤ ρ ≤ k let

    R_c(ρ′) = Σ_κ Y_κ(1, ρ′)·M″[U_c·H_κ]/(Q)_κ,     S_c(ρ′) = Σ_κ Y_κ(1, ρ′)·Σ(U_c·H_κ)/(Q)_κ,     a_{c,ρ′}(N) = CT[U_{N−1}·G_{c+1,ρ′}].

**Lemma P142 (proved, given Theorem 144 of v149, Lemmas P135 (iii), (iv) and P136 of v151 and Lemma P141).**

(i) R_c(ρ′) = −¼·Σ_{n≥1} γ_n sⁿ·Σ_i E_i·(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i), and S_c(ρ′) = ¼·Σ_i E_i·(s^{−i} − s^i)·a_{c,ρ′}(i); all families are summable.

(ii) s^{−ρ}·(ϑ_{ρ′}(z) − ϑ_{−ρ′}(z)) = −z^{−k−1}·(ϑ_ρ − ϑ_{−ρ})(z/s).

(iii) For every integer n: ½·Σ_ρ C_{ℓ,ρ}·s^{−ρ}·Σ_i E_i·(s^{−(n+i)} − s^{n+i})·a_{c,ρ′}(n + i) = w_c(n).

Hence Σ_ρ C_{ℓ,ρ}s^{−ρ}R_c(ρ′) = −½·Σ_{n≥1} γ_n sⁿ w_c(n) and Σ_ρ C_{ℓ,ρ}s^{−ρ}S_c(ρ′) = ½·w_c(0).

*Proof.* (i) M″[g] = M[𝐓g] = −½Σ_{n≥1} γ_n sⁿ Σ_i E_i·CT[Θ·z^{n+i}·𝐓g]. For g = H_λ the constant term is s^{−λ−1}μ_{n+i,λ+1}, which vanishes for |n + i| ≤ λ and has order at least −(λ+1)/2; U_cH_κ is a combination of the H_λ with λ ≤ κ + c, with coefficients in ℤ[Q]. So the term (κ, n, i) of the family Y_κ(1, ρ′)·γ_n sⁿE_i·CT[Θ·z^{n+i}𝐓(U_cH_κ)]/(Q)_κ has order at least ord Y_κ + (n + |i| − κ − c − 1)/2 ≥ (n + |i| − 5k − c − 4)/2 (Lemma P135 (iv)) and vanishes for κ > |n + i| + c: the family is summable. Summing over κ first, by Lemma P141 (ii) and Lemma P135 (iii),

    Σ_κ Y_κ(1, ρ′)·CT[Θ·z^N·𝐓(U_cH_κ)]/(Q)_κ = ½(s^{−N} − s^N)·CT[U_{N−1}U_c·G_{1,ρ′}] = ½(s^{−N} − s^N)·a_{c,ρ′}(N).

For S_c use Lemma P141 (iii): Σ(U_cH_κ) = ½Σ_i E_i·CT[Θ·zⁱ·𝐓(U_cH_κ)], and the same computation.

(ii) With p = k + 1, the coefficient of z^{p−ρ−2pi} in ϑ_{p−ρ} is Q^{pi²−(p−ρ)i}, and in s^ρz^{−p}ϑ_{−ρ}(z/s) the term j = i − 1 has the same power of z and the coefficient s^ρ·Q^{pj²+ρj}·s^{ρ+2pj} = Q^{pj²+pj+ρj+ρ}, which is the same. In the same way ϑ_{−(p−ρ)}(z) = s^ρz^{−p}ϑ_ρ(z/s) (the term j = i: Q^{pj²−ρj}s^{−ρ+2pj}·s^ρ = Q^{pj²+(p−ρ)j}).

(iii) U_{N−1}(z)(z^{−c−1} − z^{c+1}) = −(z^N − z^{−N})U_c(z), and U_c·(ϑ_{ρ′} − ϑ_{−ρ′}) changes sign under z → 1/z; so a_{c,ρ′}(N) is twice the coefficient of z^N in U_c(ϑ_{ρ′} − ϑ_{−ρ′}). By (ii) and Lemma P136, with J(w)/(Q)∞ = (sw)∞(s/w)∞,

    ℌ_c(z) := Σ_ρ C_{ℓ,ρ}s^{−ρ}·U_c(z)(ϑ_{ρ′} − ϑ_{−ρ′})(z) = s·z^{−k−2}·U_c(z)·(z)∞(Q/z)∞·B_β(z/s).

So the left side of (iii) is Σ_i E_i(s^{−(n+i)} − s^{n+i})·[z^{n+i}]ℌ_c, which is the coefficient of zⁿ in E(z)·(ℌ_c(z/s) − ℌ_c(sz)) (E_{−i} = E_i). Now E(z)·(sz)∞(s/z)∞ = 1 gives E(z)ℌ_c(sz) = s^{−k−1}z^{−k−2}U_c(sz)B_β(z). And (z/s)∞(Qs/z)∞·(1 − s/z) = (1 − z/s)·(sz)∞(s/z)∞, so E(z)·(z/s)∞(Qs/z)∞ = −z/s and E(z)ℌ_c(z/s) = −s^{k+2}z^{−k−1}U_c(z/s)B_β(z/Q). From b_β(m + P) = −Q^{m+P/2+1}b_β(m) (v151: M → M + P), B_β(z/Q) = −Q^{−P/2−1}z^P·B_β(z); hence E(z)ℌ_c(z/s) = s^{−k−1}z^k·U_c(z/s)·B_β(z). The coefficient of zⁿ in z^e·B_β(z) is b_β(e − n), so the left side of (iii) is

    s^{−k−1}·Σ_{i=0}^{c} ( s^{2i−c}·b_β(k + c − 2i − n) − s^{c−2i}·b_β(−k − 2 + c − 2i − n) ),

and with b_β(−m − 2) = −b_β(m) this is w_c(n). ∎

*Remarks.* 1. All products are products of Laurent series whose coefficients have orders growing at least linearly; 1 − s/z is not a zero divisor there. 2. In (i) the single terms (s^{−N} − s^N)·CT[Θ·U_{N−1}U_cH_κ] are of bounded order only because the partial sums of the coefficients of Θ against U_{N−1} are small; a_{c,ρ′}(N) is a partial sum of the coefficients of G_{c+1,ρ′}, and it is small for large N because G_{c+1,ρ′} vanishes at z = ±1.

---

### [v153 §3] The double sums for a and for P − a, and the values of the weights

**Lemma P143 (proved, given Lemma P134 of v150).** (i) b_β(−m − 2) = −b_β(m), b_β(m + P) = −Q^{m+P/2+1}b_β(m), c(P − 2 − m) = c(m), and for 0 ≤ m ≤ P − 2: c(m) = 1 if m = ℓ − 1 or m = P − ℓ − 1, c(m) = 0 otherwise.

(ii) 𝒲(a) = 2·𝒩⁻_{(P−2a,β)} for 0 ≤ a ≤ k.

(iii) For 1 ≤ a ≤ k: 𝒲(P − a) = 𝒲(a) + 2·([ℓ ≥ a + 1] + [ℓ ≥ a]).

(iv) For 0 ≤ c ≤ k: Σ_{n≥1} γ_n sⁿ·w_c(n) = s⁻¹·Σ_{i=0}^{c} 𝒲(k − c + 2i). For 0 ≤ c ≤ k − 1: w_c(0) = 2s⁻¹·[c ≥ k − ℓ].

*Proof.* (i) With M = m + 1: b_β(m) = ε(−1)ᵗQ^{(M²−ℓ²)/(2P)+(ℓ−1)/2} for M = Pt + εℓ and 0 otherwise (v151, proof of Lemma P136). M → −M changes ε, M → M + P changes t by 1 and the exponent by M + P/2. Then c(P − 2 − m) = s^{m+2−P}·(−Q^{P/2−1−m})·b_β(−2 − m) = s^{−m}b_β(m). For 0 ≤ m ≤ P − 2, M is ℓ or P − ℓ, with t = 0, ε = 1 and exponent (ℓ − 1)/2 = m/2, or t = 1, ε = −1 and exponent (P − 2ℓ)/2 + (ℓ − 1)/2 = m/2.

(ii) By (i), 𝒲(a) = s^{−a}Σ_n γ_n sⁿ(b_β(n + a) − b_β(n − a − 2)), which is Lemma P134 with j = a.

(iii) By (i), 𝒲(a) = s^{−a}Σ_n γ_n sⁿ(b_β(n + a) + b_β(a − n)) = Σ_{n≥1} γ_n·(Qⁿc(a + n) + c(a − n)). For P − a: b_β(n + P − a) = Q^{n−a+P/2+1}b_β(a − n − 2) and b_β(P − a − n) = Q^{−a−n+P/2+1}b_β(a + n − 2), so 𝒲(P − a) = Σ_{n≥1} γ_n·(c(a + n − 2) + Qⁿc(a − n − 2)). With γ₁ = 1, γ₂ = 2 and γ_{n+2} = Qⁿγ_n + 2:

    Σ_{n≥1} γ_n c(a + n − 2) − Σ_{n≥1} γ_n Qⁿc(a + n) = c(a − 1) + 2·Σ_{m≥a} c(m),
    Σ_{n≥1} γ_n Qⁿc(a − n − 2) − Σ_{n≥1} γ_n c(a − n) = −c(a − 1) − 2·Σ_{m≤a−2} c(m).

(In the first line shift n by 2; in the second, Σ_{n≥3} γ_{n−2}Q^{n−2}c(a − n) = Σ_{n≥3} (γ_n − 2)c(a − n).) By the symmetry of c, Σ_{m≤a−2} c(m) = Σ_{m≥P−a} c(m). So 𝒲(P − a) − 𝒲(a) = 2·Σ_{m=a}^{P−a−1} c(m), and by (i) the two values 1 lie in this range exactly if ℓ − 1 ≥ a and if P − ℓ − 1 ≤ P − a − 1.

(iv) Σ_n γ_n sⁿ·s^{c−2i}b_β(n + a_i) = s^k𝒰(a_i) for a_i = k − c + 2i, and Σ_n γ_n sⁿ·s^{2i−c}b_β(n − a_{c−i} − 2) = s^kQ^{−a_{c−i}−1}𝒰(−a_{c−i} − 2). For n = 0, with b_β(−k − 2 − c + 2i) = −b_β(k + c − 2i): w_c(0) = 2s^{−k−1}Σ_i s^{c−2i}b_β(k − c + 2i) = 2s⁻¹Σ_{i=0}^{c} c(k − c + 2i). The points k − c + 2i lie in [1, P − 2]; ℓ − 1 is one of them exactly if c − (k − ℓ) is odd and at least 1, and P − ℓ − 1 = 2k − ℓ exactly if c − (k − ℓ) is even and at least 0. ∎

**Lemma P144 (proved, given Lemma P140 (i) of v152 and Lemma P124 of v148).** m_n(x′ = 1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n for n ≥ 0. So Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1} for n ≥ −1.

*Proof.* Let 𝔪(x′, w) = Σ_{j≥−1} m_j(x′)w^{j+1}. By Lemma P140 (i) (with m₋₂ = 1): (1 − w/x′)(1 − wx′)·𝔪(x′, w) = 1 − w + w(1 − x′)·𝔪(x′/Q, w). Iterating from x′ = 1/Q,

    𝔪(1/Q, w) = (1 − w)·Σ_{n≥0} S_n(w),      S_n(w) = wⁿ(Q⁻¹; Q⁻¹)_n / Π_{i=1}^{n+1} (1 − wQⁱ)(1 − wQ^{−i}).

Write q = 1/Q, A_n(w) = 1 − qⁿ − q⁻¹w + q^{n−1}w² and t_n = wⁿ(q; q)_{n−1}A_n(w)/(Π_{i=1}^{n} (1 − wq^{−i})·Π_{i=0}^{n} (1 − wqⁱ)). For n ≥ 1, S_n(w) − Q²w²S_{n−1}(Qw) = t_n − t_{n+1}: over the common denominator this is

    (1 − qⁿ)(1 − w) − w·q^{−n−1}(1 − wq⁻¹)(1 − wqⁿ)(1 − wq^{n+1}) = A_n(w)(1 − wq^{−n−1})(1 − wq^{n+1}) − w(1 − qⁿ)A_{n+1}(w),

both sides being (1 − qⁿ) − (1 − qⁿ + q^{−n−1})w + (1 + q⁻¹ + q^{−n−2})w² − (q⁻² + q⁻¹ + qⁿ)w³ + q^{n−1}w⁴. So S(w) = Σ S_n satisfies

    S(w) − Q²w²S(Qw) = S₀(w) + t₁ = (1 − Qw²)/((1 − w)(1 − Qw)).

R(w) = 1/(1 − w) + L(Qw) satisfies the same equation, by L(x) = x²L(Qx) + x(1 + x)/(1 − x), and the equation determines the coefficients. So 𝔪(1/Q, w) = 1 + (1 − w)L(Qw). ∎

---

### [v153 §4] The theorem

**Theorem 148 (proved, given Corollary 21 of v144, Theorem 144 of v149, Lemma P134 of v150, Lemmas P135, P136 of v151, Lemma P140 of v152 and Lemma P124 of v148).** For k ≥ 2, 1 ≤ ℓ ≤ k, odd 1 ≤ α ≤ 2k + 1 and d = (α − β)/2:

    rule(A_α(k, ℓ)) = 𝒩⁻_{(α,β)} − Σ_{i=1}^{d−1} Q^{i(d−i)}.

*Proof.* Let α = 2j + 3, −1 ≤ j ≤ k − 1; then d = ℓ − k + j + 1. By Corollary 21 (a) of v144, rule(A_α) = −s·Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α].

*The sums.* By the definitions of v143, v144, 𝔐³_ρ[φ_α] = Σ_{κ≥1} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, ρ′)·(Σ_i φ̃_{α,i}Q^{1−i}u_{1−κ−i})/(Q)_{κ−1}, where φ̃_α(x′) = Σ_i φ̃_{α,i}x′ⁱ. With κ = λ + 1 and Y_λ(1, ρ′) = Q^{(λ²−(k−ρ)²)/4}X̃_λ(1, ρ′) (Lemma P135 (i)) the power of Q is Y_λ(1, ρ′) times Q^{−λ−1−ρ/2}, and Q^{−λ−i}u_{−λ−i} = Λ[x′^{λ+i}]. So

    𝔐³_ρ[φ_α] = s^{−ρ}·Σ_{λ≥0} Y_λ(1, ρ′)·Λ[φ̃_α(x′)·x′^λ]/(Q)_λ = s^{−ρ}·Σ_λ Y_λ(1, ρ′)·Λ[m_j·τ″H_λ]/(Q)_λ.

By Lemma P140 (ii) of v152, Λ[m_j·τ″H_λ] = M″[(U_{j+1} − U_j)H_λ] + Σ_{i=−1}^{j−1} m_i(1/Q)·Σ(U_{j−1−i}H_λ). Hence, by Lemma P142,

    Σ_ρ C_{ℓ,ρ}𝔐³_ρ[φ_α] = −½·Σ_{n≥1} γ_n sⁿ·(w_{j+1}(n) − w_j(n)) + ½·Σ_{i=−1}^{j−1} m_i(1/Q)·w_{j−1−i}(0)        (w₋₁ = 0).

*The first part.* By Lemma P143 (iv), Σ_n γ_n sⁿ(w_{j+1}(n) − w_j(n)) = s⁻¹·Σ_{a=k−j−1}^{k+j+1} (−1)^{a−k+j+1}𝒲(a). The term a = k − j − 1 is 2𝒩⁻_{(α,β)} (Lemma P143 (ii); P − 2(k − j − 1) = 2j + 3). The others come in the pairs a = k − t and P − a = k + 1 + t, 0 ≤ t ≤ j, with opposite signs, and by (iii) with θ_t = [ℓ ≥ k − t]:

    Σ_{t=0}^{j} (−1)^{j+t}(𝒲(k + 1 + t) − 𝒲(k − t)) = 2·Σ_{t=0}^{j} (−1)^{j+t}(θ_{t−1} + θ_t) = 2θ_j        (θ₋₁ = 0).

So the first part is −s⁻¹(𝒩⁻_{(α,β)} + θ_j), and θ_j = [d ≥ 1].

*The second part.* By Lemma P143 (iv), w_{j−1−i}(0) = 2s⁻¹[j − 1 − i ≥ k − ℓ], so the second part is s⁻¹·Σ_{i=−1}^{d−2} m_i(1/Q), which is 0 for d ≤ 0 and s⁻¹(1 + Q^{d−1}γ_{d−1}) for d ≥ 1 (Lemma P144).

*Together.* rule(A_α) = 𝒩⁻_{(α,β)} + [d ≥ 1] − [d ≥ 1]·(1 + Q^{d−1}γ_{d−1}) = 𝒩⁻_{(α,β)} − [d ≥ 1]·Q^{d−1}γ_{d−1}, and Q^{d−1}γ_{d−1} = Σ_{j′=0}^{d−2} Q^{(j′+1)(d−1−j′)} = Σ_{i=1}^{d−1} Q^{i(d−i)}. ∎

**Corollary 28 (proved, given Theorem 147 of v152 and Theorem 148).** For every k ≥ 2 Observation M15 of v105 holds for all 2k(k+1) series A_α(k, ℓ), B_α(k, ℓ), and Observation M30 (a), (b) of v144 holds for every component.

*What the whole chain is.* (1) The rule of v101 for a series is a multiple sum with the lattice values of k = 1 in place of the divergent sums; (2) it collapses to the matrix C of characters of M(k+1, 2k+1) times single sums over the lattice values with finitized characters of M(k, k+1) (Theorems 141, 143, Corollary 21); (3) the lattice values are moments against Θ·E·L (Theorem 144); (4) the weights of the series act as characters of sl₂ up to the three-term relation (Lemmas P139, P140); (5) the finitized characters against Θ give theta series (Lemma P135), and the matrix C makes a product of two theta series out of them (Lemmas P136, P142); (6) the double sums that remain fold onto the cones (Lemmas P134, P143). All of them, this addendum included, have been checked by the second instance (the notes at the top of v143 to v153; this one on the day it was written).

*From `docs/addendum-v154.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v147 to v149: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1; u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}, with (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞, CT[½Θ·H_κ·H_λ] = δ_{κλ}(Q)_κ; E(z) = 1/((sz; Q)∞(s/z; Q)∞) = Σ_κ s^κH_κ(z)/(Q)_κ; L(x) = Σ_{n≥1} γ_n xⁿ; S(z) = Σ_{n≥0} (Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}); u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)]; h_κ = Σ_m [κ; m]Qᵐ; the polynomials π_κ (π₀ = 0, π₁ = Q, π_{κ+2} = Q^{κ+2}π_κ + Q·π_{κ+1} + Q^{κ+2}(1 + h_κ)); Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ. New here:

- H_m = H_m(1) = Σ_j [m; j] (H₀ = 1, H₁ = 2, H₂ = 3 + Q), and η_κ = Q^κ·H_κ.
- For n ≥ −1:   𝓔_n(z) = E(z)/((sz; Q)_{n+1}(s/z; Q)_{n+1}), so 𝓔₋₁ = E and E·S = Σ_{n≥0} (Q)_nQ^{n+1}·𝓔_n;   y^{(n)}_κ = Q^{κ/2}·CT[½Θ·𝓔_n·H_κ];   x^{(n)}_κ = Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ.
- ρ_n = (Q)∞/(Q)_n² for n ≥ 0.
- v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}.

*From `docs/addendum-v154.md`, §1–§4; text unchanged.*

### [v154 §1] The terms of S and their moments

*Facts used (classical, or from v148, v149).*

- (F1) 𝓔_n is a power series in s; the coefficient of s^m is a symmetric Laurent polynomial in z with exponents ≡ m mod 2 and of absolute value ≤ m (every factor is 1/(1 − sQⁱz^{±1})).
- (F2) CT[Θ·z^N·H_κ] = 0 if |N| < κ or N ≢ κ mod 2 (Lemma P126 of v149). With (F1): y^{(n)}_κ is a power series in Q, and ord y^{(n)}_κ ≥ κ.
- (F3) y^{(−1)}_κ = Q^κ (E = Σ_κ s^κH_κ/(Q)_κ and the orthogonality).
- (F4) E·S = Σ_{n≥0} (Q)_nQ^{n+1}𝓔_n converges coefficientwise in s, so u′_{−κ} = Σ_{n≥0} (Q)_nQ^{n+1}·y^{(n)}_κ.
- (H1) H_{m+1} = 2H_m − (1 − Q^m)H_{m−1} (the three-term relation of the H_κ(z) at z = 1).
- (H2) H_{m+1} − H_m = h_m, and (H3) h_{m+1} − h_m = Q^{m+1}·H_m (the two forms of the q-Pascal rule, [m+1; j] = [m; j−1] + Qʲ[m; j] = [m; j] + Q^{m+1−j}[m; j−1], summed over j, the second one with the weight Qʲ).
- (H4) h_m ≡ 1/(Q)∞ modulo Q^{m+1}: [m; j] ≡ 1/(Q)_j modulo Q^{m−j+1} and Σ_j Qʲ/(Q)_j = 1/(Q)∞ (Euler).

**Lemma P145 (proved).** Let n ≥ 0 and κ ≥ 0.

(i) y^{(n−1)}_κ = (1 + Q^{2n+1})·y^{(n)}_κ − Q^{n+1}(1 − Q^κ)·y^{(n)}_{κ−1} − Qⁿ·y^{(n)}_{κ+1} (for κ = 0 the middle term is absent).

(ii) x^{(n)}_κ = Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ = −ρ_n·η_κ = −((Q)∞/(Q)_n²)·Q^κ·H_κ(1).

(iii) y^{(n)}_κ = ρ_n·Q^κ·Σ_{l≥0} Q^{(n+1)l}·H_{κ+l}(1).

For n = 0: y^{(0)}_κ = Q⁻¹·(1 − (Q)∞·h_κ).

*Proof of (i).* (1 − sQⁿz)(1 − sQⁿ/z)·𝓔_n = 𝓔_{n−1}, that is 𝓔_{n−1} = (1 + Q^{2n+1})𝓔_n − sQⁿ(z + z⁻¹)𝓔_n. Multiply by ½Θ·H_κ and take the constant term; (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1} gives s^κ·CT[½Θ𝓔_n·sQⁿ(z + z⁻¹)H_κ] = Qⁿ·y^{(n)}_{κ+1} + Q^{n+1}(1 − Q^κ)·y^{(n)}_{κ−1}. ∎

The proof of (ii) is in §2. *Proof of (iii), given (ii).* By (ii), Q^{n(κ+1)}y^{(n)}_{κ+1} − Q^{nκ}y^{(n)}_κ = −ρ_n·Q^{(n+1)κ}H_κ. Sum this from κ to K − 1 and let K → ∞: Q^{nK}y^{(n)}_K has the order ≥ (n + 1)K by (F2), so Q^{nκ}y^{(n)}_κ = ρ_n·Σ_{j≥κ} Q^{(n+1)j}H_j. For n = 0: y^{(0)}_κ = (Q)∞·Σ_{j≥κ} QʲH_j = (Q)∞·Q⁻¹·Σ_{j≥κ} (h_{j+1} − h_j) by (H3), and this is Q⁻¹(1 − (Q)∞h_κ) by (H4). ∎

---

### [v154 §2] The two-term relation

Write y_κ for y^{(n)}_κ and x_κ for x^{(n)}_κ. By (F3), x^{(−1)}_κ = Q⁻¹·Q^{κ+1} − Q^κ = 0.

**Step A: the relation (R2).** For n ≥ 0 and κ ≥ 0:

    (R2)   Q^{n−1}·x^{(n)}_{κ+1} = (1 + Q^{2n})·x^{(n)}_κ − Q^{n+1}(1 − Q^κ)·x^{(n)}_{κ−1} − x^{(n−1)}_κ.

By the definition of x: y_{κ+1} = Q^{−n}(x_κ + y_κ), y_{κ+2} = Q^{−n}x_{κ+1} + Q^{−2n}(x_κ + y_κ), y_{κ−1} = Qⁿy_κ − x_{κ−1}. Put this into (i) at κ + 1 and at κ:

    Q^{n−1}·y^{(n−1)}_{κ+1} = Q^{2n}·x_κ − Q^{n−1}·x_{κ+1} + Q^{2n+κ+1}·y_κ,
    y^{(n−1)}_κ = −x_κ + Q^{n+1}(1 − Q^κ)·x_{κ−1} + Q^{2n+κ+1}·y_κ.

(First line: Q^{n−1}[(1 + Q^{2n+1})Q^{−n}(x_κ + y_κ) − Q^{n+1}(1 − Q^{κ+1})y_κ − Qⁿ(Q^{−n}x_{κ+1} + Q^{−2n}(x_κ + y_κ))]; the terms Q⁻¹(x_κ + y_κ) cancel. Second line: (1 + Q^{2n+1})y_κ − Q^{n+1}(1 − Q^κ)(Qⁿy_κ − x_{κ−1}) − (x_κ + y_κ).) The difference of the two lines is x^{(n−1)}_κ, and y_κ drops out. This is (R2).

**Step B: η solves (R2) with the factor (1 − Qⁿ)².** By (H1), η_{κ+1} = 2Q·η_κ − Q²(1 − Q^κ)·η_{κ−1}. Hence

    (1 + Q^{2n})·η_κ − Q^{n+1}(1 − Q^κ)·η_{κ−1} − Q^{n−1}·η_{κ+1} = (1 + Q^{2n} − 2Qⁿ)·η_κ = (1 − Qⁿ)²·η_κ.

So if x^{(n−1)}_κ = −ρ_{n−1}η_κ for every κ, then −ρ_nη_κ with ρ_n = ρ_{n−1}/(1 − Qⁿ)² satisfies (R2).

**Step C: the solutions of the homogeneous relation.** (R2) determines x^{(n)}_{κ+1} from x^{(n)}_κ, x^{(n)}_{κ−1} and x^{(n−1)}_κ, so two solutions for the same x^{(n−1)} differ by c·δ_κ, where c does not depend on κ and δ is the solution of Q^{n−1}δ_{κ+1} = (1 + Q^{2n})δ_κ − Q^{n+1}(1 − Q^κ)δ_{κ−1} with δ₀ = 1. This is δ_κ = Q^{(1−n)κ}·Σ_j [κ; j]·Q^{2n(κ−j)}: the Rogers–Szegő polynomials D_κ = Σ_j [κ; j]tʲu^{κ−j} satisfy D_{κ+1} = (t + u)D_κ − tu(1 − Q^κ)D_{κ−1} (classical; Lemma P128 of v149), here with t = 1, u = Q^{2n}. For n ≥ 1 the lowest term of δ_κ is Q^{(1−n)κ}, with the coefficient 1 (the term j = κ).

**n ≥ 1, by induction on n.** Suppose x^{(n−1)} = −ρ_{n−1}η (for n = 1 this is the case n = 0 below). By Steps B and C, x^{(n)}_κ = −ρ_nη_κ + c·δ_κ for a Laurent series c in Q. The orders of x^{(n)}_κ and of η_κ are ≥ κ ((F2); η_κ = Q^κH_κ), and the order of c·δ_κ is ord c + (1 − n)κ. So ord c ≥ nκ for every κ, and c = 0.

**n = 0.** Here x^{(−1)} = 0 and (R2) is the homogeneous relation itself, with δ = η (Step B with n = 0). So x^{(0)}_κ = c₀·η_κ, and the order argument gives nothing. The constant comes from (i): for n = 0 and κ ≥ 1, with y_{κ+1} = y_κ + x_κ,

    Q^κ = (1 + Q)y_κ − Q(1 − Q^κ)y_{κ−1} − y_{κ+1} = Q·x_{κ−1} − x_κ + Q^{κ+1}·y_{κ−1} = c₀·(Q·η_{κ−1} − η_κ) + Q^{κ+1}·y_{κ−1},

and Q·η_{κ−1} − η_κ = Q^κ(H_{κ−1} − H_κ) = −Q^κ·h_{κ−1} by (H2). So 1 = −c₀·h_{κ−1} + Q·y^{(0)}_{κ−1} for every κ ≥ 1. For κ → ∞ the last term tends to 0 (F2) and h_{κ−1} tends to 1/(Q)∞ (H4): c₀ = −(Q)∞ = −ρ₀. ∎

---

### [v154 §3] The moments of S, their recurrence and the starting values

**Lemma P146 (proved).** (i) For every κ ≥ 0, u′_{−κ} = v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1).

(ii) v_{κ+2} = Q^{κ+2}·(v_κ + h_κ − 1) + Q·v_{κ+1} for every κ ≥ 0.

*Proof.* (i) By (F4) and Lemma P145 (iii), u′_{−κ} = Q^κ·Σ_l H_{κ+l}·Σ_n (Q)_nQ^{n+1}ρ_nQ^{(n+1)l}, and Σ_n (Q)_nρ_n·Q^{(n+1)(l+1)} = (Q)∞Q^{l+1}·Σ_n Q^{n(l+1)}/(Q)_n = (Q)∞Q^{l+1}/(Q^{l+1}; Q)∞ = Q^{l+1}(Q)_l (Euler). All terms have the order ≥ κ + (n + 1)(l + 1), so the order of summation is free.

(ii) With a_l = (Q)_lQ^{l+1} = (Q)_l − (Q)_{l+1}: v_{κ+2} − Q·v_{κ+1} − Q^{κ+2}·v_κ = Q^{κ+2}·Σ_l a_l·(H_{κ+l+2} − H_{κ+l+1} − Q^κH_{κ+l}). By (H1) and (H2), H_{m+2} − H_{m+1} = H_{m+1} − (1 − Q^{m+1})H_m = h_m + Q^{m+1}H_m, so the bracket is h_{κ+l} − Q^κ(1 − Q^{l+1})·H_{κ+l}. Summation by parts with (H3):

    Σ_{l=0}^{L−1} ((Q)_l − (Q)_{l+1})·h_{κ+l} = h_κ + Σ_{l=1}^{L−1} (Q)_l·Q^{κ+l}·H_{κ+l−1} − (Q)_L·h_{κ+L−1},

and (Q)_L·h_{κ+L−1} → 1 by (H4). The other part is Q^κ·Σ_l (Q)_{l+1}Q^{l+1}H_{κ+l} = Σ_{l≥1} (Q)_lQ^{κ+l}H_{κ+l−1}. The two sums cancel and h_κ − 1 remains. ∎

**Lemma P147 (proved, given Lemma P80 of v102).** v₀ = 2u₀ and v₁ = 2u₋₁ + Q.

*Proof.* Lemma P80 of v102 at k = 0 and k = −1 (v102 §2 Remark 2): 2u₀ = (Q)∞·Σ_{a,B≥1} Q^{aB}/(Q)_{a+B−1} and 2u₋₁ = Q(Q)∞·[Σ_{a,B≥1} Q^{aB}/(Q)_{a+B} − 1]. (The lemma is stated for the lattice values u_k = Ĝ(−Qᵏ) of v102; these have u₀ = −P₁, u₋₁ = −Q·P₃ by Theorem 103 of v96 and satisfy the three-term relation, so they are the u_j of this addendum. Corollary 25 of v149 uses the lemma in the same way.) In v_κ write (Q)_l = (Q)∞·Σ_{m≥0} Q^{(l+1)m}/(Q)_m (Euler) and H_{κ+l} = Σ_{i+j=κ+l} (Q)_{i+j}/((Q)_i(Q)_j):

    v_κ = Q^κ(Q)∞·Σ_{m≥0} (1/(Q)_m)·Σ_{i,j≥0, i+j≥κ} Q^{(i+j−κ+1)(m+1)}·(Q)_{i+j}/((Q)_i(Q)_j).

By the q-binomial theorem (classical), Σ_{i≥0} Q^{i(m+1)}·(Q^{j+1}; Q)_i/(Q)_i = (Q^{j+m+2}; Q)∞/(Q^{m+1}; Q)∞ = (Q)_m/(Q)_{m+j+1}, and (Q)_{i+j}/((Q)_i(Q)_j) = (Q^{j+1}; Q)_i/(Q)_i.

κ = 0: the sum over i gives v₀ = (Q)∞·Σ_{m,j≥0} Q^{(j+1)(m+1)}/(Q)_{m+j+1}; with a = m + 1, B = j + 1 this is 2u₀.

κ = 1: the pair (i, j) = (0, 0) is excluded. For j ≥ 1 the sum over i ≥ 0 gives Q^{j(m+1)}(Q)_m/(Q)_{m+j+1}. For j = 0 the sum over i ≥ 1 is Q^{m+1}/(1 − Q^{m+1}), and Σ_m Q^{m+1}/((Q)_m(1 − Q^{m+1})) = Σ_m Q^{m+1}/(Q)_{m+1} = 1/(Q)∞ − 1. So, with a = m + 1 and B = j,

    v₁ = Q(Q)∞·[Σ_{a,B≥1} Q^{aB}/(Q)_{a+B} + 1/(Q)∞ − 1] = 2u₋₁ + Q.

All sums converge absolutely (the order of a term is at least (j + 1)(m + 1), resp. j(m + 1) + 1). ∎

---

### [v154 §4] The theorem

**Theorem 149 (proved, given Lemma P80 of v102).** For every κ ≥ 0, u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)] = 2u_{−κ} + π_κ.

*Proof.* Let w_κ = 2u_{−κ} + π_κ. From the three-term relation of the lattice values and the recurrence of the π_κ: w_{κ+2} = Q^{κ+2}·w_κ + Q·w_{κ+1} + Q^{κ+2}(−2 + 1 + h_κ), the recurrence of Lemma P146 (ii). The starting values agree: w₀ = 2u₀ = v₀ and w₁ = 2u₋₁ + Q = v₁ by Lemma P147. So w_κ = v_κ for every κ, and v_κ = u′_{−κ} by Lemma P146 (i). ∎

**Corollary 29 (proved, given Theorem 149 and Theorem 144 of v149).** (a) Π(z) = E(z)·(S(z) + L(sz) + L(s/z)).

(b) For every κ ≥ 0, 2u_{−κ} = Q^κ·Σ_{l≥0} (Q)_lQ^{l+1}H_{κ+l}(1) − π_κ. In particular −2P₁ = Σ_{i,j≥0} (Q)_{i+j}²·Q^{i+j+1}/((Q)_i(Q)_j) and 1 − 2P₃ = Σ_{l≥0} (Q)_lQ^{l+1}H_{l+1}(1).

(c) E(z)·S(z) = Σ_κ H_κ(z)·s^κ/(Q)_κ·Σ_{l≥0} (Q)_lQ^{l+1}H_{κ+l}(1).

*Proof.* (a) The right side is a symmetric series in z. Its moments are CT[½Θ·E·(S + L(sz) + L(s/z))·H_κ] = s^{−κ}(u′_{−κ} − 2u_{−κ}) = s^{−κ}π_κ by Theorem 149 and Theorem 144 (the moments of L(sz) and of L(s/z) are equal). Π has the same moments by the orthogonality, and a symmetric series whose moments all vanish is zero (v148 §1). (b) is Theorem 149 with Lemma P146 (i); for κ = 0, 1 use π₀ = 0, π₁ = Q, u₀ = −P₁, u₋₁ = −Q·P₃ and H_l = Σ_{i+j=l} (Q)_l/((Q)_i(Q)_j). (c) is Lemma P146 (i) and the orthogonality. ∎

The two formulas of (b) for P₁ and P₃ are Lemma P80 of v102 at k = 0, −1 in another form (the proof of Lemma P147 read backwards); they are not new information about the cone sums.

*From `docs/addendum-v155.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v154: k ≥ 1, 1 ≤ ℓ ≤ k, P = 2k + 1, β = P − 2ℓ, p = 2k + 3; s = Q^{1/2}; the lattice values u_j of k = 1; H_κ, Θ, E, J(z) = (Q)∞/E(z), L(x) = Σ γ_n xⁿ, S(z), the polynomials π_κ, v_κ = Q^{κ/2}·CT[½Θ·E·S·H_κ] (v154); Y_κ(r, ρ), 𝒳_{r,ρ} = Σ_κ Y_κ(r, ρ)H_κ/(Q)_κ, G_{r,ρ} = Θ·𝒳_{r,ρ}, C_{ℓ,ρ}, B_β(z) = Σ_m b_β(m)z^{−m} (v151); 𝒩⁻_{(α,β)} the negative cone sums. New here:

- b[M] = b_β(M − 1), so b[M] = ε(−1)ᵗQ^{(M²−ℓ²)/(2P)+(ℓ−1)/2} for M = Pt + εℓ and 0 otherwise; b[−M] = −b[M], b[M + P] = −Q^{M+P/2}·b[M].
- θ_r(z) = (z^r − z^{−r})·z⁻¹·B_β(z) = Σ_M b[M]·(z^{r−M} − z^{−r−M}), for an integer r ≥ 1.
- For a symmetric series f(z) = Σ_N f_N z^N:   ⟨f⟩_r = s^{1−r}·CT[f·θ_r] = s^{1−r}·Σ_M b[M]·(f_{M−r} − f_{M+r}) (the *bracket*; a series in Q for the series f used here).
- F(z) = S(z) + L(sz) + L(s/z) = Π(z)/E(z) (Corollary 29 of v154).
- T_i = Σ_{M>Pi} b[M]s^M and B̂(s) = Σ_M b[M]s^M (a theta constant; −s·B̂(s)/2 is a series in Q with constant term 1).

*From `docs/addendum-v155.md`, §1–§2; text unchanged.*

### [v155 §1] The bracket

**Lemma P148 (proved, given Lemmas P135, P136 of v151).** For f and x_κ as in §0 item 1, and every k ≥ 1, 1 ≤ ℓ ≤ k and integer r ≥ 1:

    Σ_{ρ=1}^{k} C_{ℓ,ρ}·Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ = ½·CT[f(z)·θ_r(z)] = ½·s^{r−1}·⟨f⟩_r.

*Proof.* The order of x_κ is ≥ κ (as (F2) of v154 §1) and the order of Y_κ(r, ρ) is ≥ (κ − r − 5k − 2)/2 (Lemma P135), so the sum over κ converges, and by the orthogonality Σ_κ Q^{−κ/2}Y_κx_κ/(Q)_κ = CT[½Θ·E·f·𝒳_{r,ρ}] = ½·CT[E·f·G_{r,ρ}]. Here G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}) (Lemma P135), C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, and Σ_ρ (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹J(z)B_β(z) (Lemma P136). So Σ_ρ C_{ℓ,ρ}G_{r,ρ} = J(z)·θ_r(z)/(Q)∞, and E·J = (Q)∞. ∎

*The three cases.* Write R[x] for the left side.

- f = −½(L(sz) + L(s/z)): x_κ = u_{−κ} (Theorem 144 of v149), so R[u] = Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(2k+3−2r,β)} for 1 ≤ r ≤ k + 1 (Theorem 146 of v151), that is ⟨L(sz) + L(s/z)⟩_r = 4·𝒩⁻_{(2k+3−2r,β)}. (This is Lemma P137 of v151 in the present notation: ⟨L(sz) + L(s/z)⟩_r = 2s^{1−r}·Σ_{n≥1} γ_n sⁿ(b[n + r] − b[n − r]).)
- f = S: x_κ = v_κ (Lemma P146 of v154). With the coefficients of S, [z^N]S = s^{|N|}𝔰_{|N|}, 𝔰_N = Σ_n (Q)_nQ^{n+1}·Σ_j [n + N + j; n][n + j; n]Qʲ = Σ_i w_iQ^{iN} (v154 §6 Remark 4):

      ⟨S⟩_r = 2·s^{1−r}·( 𝔰₀·b[r] + Σ_{n≥1} 𝔰_n·sⁿ·(b[n + r] − b[n − r]) ).

- f = F: x_κ = π_κ (Corollary 29 of v154).

Since v_κ = 2u_{−κ} + π_κ (Theorem 149), R[v] = 2R[u] + R[π], which is −4·𝒩⁻_{(2k+3−2r,β)} = ⟨S⟩_r − ⟨F⟩_r for 1 ≤ r ≤ k + 1.

---

### [v155 §2] Observation M37

*The partner.* For k = 1 the weights of S are w_i = Q^{−i(i+1)}(𝒫_i/(Q)∞ − 1) with the partial sums 𝒫_i of the pentagonal series, and (derivation, verified in part 5 of the script) (Q)∞ = −(s/2)·B̂(s) and (Q)∞ − 𝒫_i = −s·T_i for the theta coefficients b[M] of k = 1: b[M]s^M runs through the pentagonal terms. So

    w_i = −2·Q^{−i(i+1)}·T_i/B̂(s)   (k = 1),

the tail of the theta constant beyond M = Pi, divided by the theta constant. For general k and β define S^{(k)}_β(z) = Σ_i w_i·(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)) with these weights for the b[M] of (k, β), and F^{(k)}_β = S^{(k)}_β + L(sz) + L(s/z). It is the series whose poles at sQⁱz = 1 carry 2Q^{−i(i+1)}·(1 − T_i/B̂(s)), the part of the theta constant up to M = Pi over the whole; the value of θ_r at the pole is a multiple of B̂(s), so the residues of F^{(k)}_β·θ_r contain no quotient. This was the reason to try it.

**Observation M37 (verified).**

(a) *The series S.* For k = 1 and r ≤ 7, ⟨F⟩_r = s^{1−r}·Σ_{j=0}^{r−1} Σ_κ s^{−κ}π_κ·CT[Θ·z^{r−1−2j}·H_κ]/(Q)_κ, a finite sum, and it is the polynomial 0, 2, 6, 8 + 2Q, 8 + 4Q², 8 − 4Q + 2Q² + 4Q³ + 2Q⁴, 8 − 4Q − 6Q² + 4Q³ + 6Q⁴ + 4Q⁶ for r = 1, …, 7. For 2 ≤ k ≤ 5, every ℓ and 1 ≤ r ≤ k + 1 (68 cases), below Q¹²⁰: ⟨F⟩_r has nonzero coefficients beyond Q⁴⁰; all coefficients from Q⁶⁰ to Q¹¹⁹ are positive; the products with (Q)∞ and (Q²; Q²)∞ have between 97 and 112 nonzero coefficients of 120 in the cases printed. First terms for k = 2:

| ℓ, r | ⟨F⟩_r |
| --- | --- |
| 1, 1 | −2Q + 2Q² + 4Q³ + 2Q⁴ + 2Q⁶ + 4Q⁸ + 6Q¹⁰ + 2Q¹¹ + … |
| 1, 2 | 2 − 2Q + 4Q² + 4Q³ + 2Q⁴ + 2Q⁵ + 6Q⁶ + 4Q⁷ + 6Q⁸ + … |
| 1, 3 | 4 + 4Q² + 2Q³ + 2Q⁴ + 4Q⁵ + 10Q⁶ + 10Q⁷ + 12Q⁸ + … |
| 2, 1 | 2Q + 2Q² − 2Q³ + 4Q⁴ + 6Q⁶ + 4Q⁷ + 4Q⁸ + 8Q⁹ + … |
| 2, 2 | 4Q + 2Q² + 2Q³ + 4Q⁴ + 6Q⁵ + 8Q⁶ + 4Q⁷ + 12Q⁸ + … |
| 2, 3 | 2 + 4Q + 4Q² + 4Q³ + 10Q⁴ + 6Q⁵ + 10Q⁶ + 10Q⁷ + 12Q⁸ + … |

For k = 2 the identity of Lemma P148 for f = F was also checked from the left: the row sums with π_κ, summed through the characters, give ½·s^{r−1}⟨F⟩_r (ℓ = 1, 2, r = 1, 2, 3, below Q³⁶).

(b) *The partner.* For k = 1 the weights −2Q^{−i(i+1)}T_i/B̂(s) are the weights of S (10 weights below Q⁶⁵; 15 below Q¹²⁵). For 2 ≤ k ≤ 5, every ℓ and 1 ≤ r ≤ k + 1, ⟨F^{(k)}_β⟩_r is not a polynomial below Q¹²⁰: the coefficients have both signs and grow (k = 2, ℓ = r = 1: −2Q + 4Q³ + 2Q⁴ − 4Q⁶ − 2Q⁷ + 2Q⁸ − …, largest absolute value 130 below Q⁶⁰ and 2738 below Q¹²⁰), and the product with −s·B̂(s)/2 has between 91 and 102 nonzero coefficients of 120 in the cases printed.

*From `docs/addendum-v156.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151: k ≥ 1, 1 ≤ ρ ≤ k; s = Q^{1/2}; H_κ, Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; Y_κ(r, ρ), 𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)H_κ(z)/(Q)_κ, ϑ_ρ(z) = Σ_j Q^{(k+1)j²−ρj}z^{ρ−2(k+1)j}, G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}), Θ·𝒳_{r,ρ} = G_{r,ρ} (Lemma P135 of v151). ord is the order in Q (a half-integer for a series in s). New here:

- 𝒳 = 𝒳_{1,ρ} = Σ_d ξ_d z^d (k and ρ are fixed), Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}, so Θ = (1 − z²)·Θ″, and N(z) = z⁻¹(ϑ_ρ(z) − ϑ_{−ρ}(z)) = Σ_j Q^{(k+1)j²−ρj}·(z^{ρ−1−2(k+1)j} − z^{−ρ−1+2(k+1)j}).
- 𝓛: the Laurent series A = Σ_{d∈ℤ} A_d z^d with A_d ∈ ℤ((s)) that are *locally finite*: for every n only finitely many d have ord A_d ≤ n.
- 𝓛⁺ ⊂ 𝓛: the series with ord A_d − |d|/2 → ∞ for |d| → ∞. 𝒢 ⊂ 𝓛⁺: the *Gaussian* series, ord A_d ≥ a·d² − C for some a > 0 and C.
- For A ∈ 𝓛⁺: σ₊A(y) = A(sy) = Σ_d s^d A_d y^d and σ₋A(y) = A(y/s) = Σ_d s^{−d}A_d y^d. For A ∈ 𝒢 and x = ±s^m, m ∈ ℤ: A(x) = Σ_d A_d x^d ∈ ℤ((s)).

*From `docs/addendum-v156.md`, §1–§3; text unchanged.*

### [v156 §1] The rings, and division by a factor

*Facts about 𝓛, 𝓛⁺, 𝒢 (proved).*

- (L1) 𝓛 is a commutative ring under the Cauchy product (AB)_d = Σ_e A_e B_{d−e}, and it has no zero divisors. *Proof.* For A ∈ 𝓛, A ≠ 0, the minimum n_A of the ord A_d exists and is attained for finitely many d. For fixed d and n, ord A_e + ord B_{d−e} ≤ n forces ord A_e ≤ n − n_B, so only finitely many e contribute below any order: the product is defined. It is locally finite: if ord (AB)_d ≤ n then some e has ord A_e ≤ n − n_B and ord B_{d−e} ≤ n − n_A, which leaves finitely many d. The part of AB of order n_A + n_B is the product of the parts of A and B of lowest order, two nonzero Laurent polynomials in z with integer coefficients (times powers of s); it is not zero. ∎
- (L2) 𝓛⁺ is a subring, and σ₊, σ₋: 𝓛⁺ → 𝓛 are injective ring homomorphisms. *Proof.* With α(e) = ord A_e − |e|/2 and β the same for B: ord (AB)_d − |d|/2 ≥ min_e (α(e) + β(d − e)) because |d| ≤ |e| + |d − e|; α and β are bounded below and tend to ∞, and one of |e|, |d − e| is ≥ |d|/2. The coefficient of y^d in σ_±A has the order ord A_d ± d/2 ≥ α(d), so σ_±A ∈ 𝓛, and σ_±(AB) = σ_±A·σ_±B coefficient by coefficient. ∎
- (L3) 𝒢 is a subring of 𝓛⁺, and for x = ±s^m the evaluation A ↦ A(x) is a ring homomorphism 𝒢 → ℤ((s)) (all sums converge absolutely in the s-adic sense: ord (A_e B_{d−e} x^d) ≥ a·e² + a′(d − e)² − |m||d|/2 − C).

Θ″, ϑ_{±ρ} and N are in 𝒢; 𝒳_{1,ρ} is in 𝓛 by Lemma P135 (iv).

**Lemma P149 (proved).** (i) Let A ∈ 𝒢 and m ∈ ℤ with A(s^{−m}) = A(−s^{−m}) = 0. Then B_d = Σ_{n≥0} Q^{mn}·A_{d−2n} defines a series B ∈ 𝒢 with (1 − Q^m z²)·B = A. Mirrored: if A(s^m) = A(−s^m) = 0, then B_d = Σ_{n≥0} Q^{mn}·A_{d+2n} defines B ∈ 𝒢 with (1 − Q^m z⁻²)·B = A.

(ii) N(s^m) = N(−s^m) = 0 for every integer m.

(iii) There is N₂ ∈ 𝒢 with N = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂.

*Proof.* (i) Let ord A_d ≥ a·d² − C. The sum for B_d converges, since ord (Q^{mn}A_{d−2n}) ≥ mn + a(d − 2n)² − C, and B_d − Q^m B_{d−2} = A_d. For d ≤ 0: (d − 2n)² ≥ d² + 4n², so ord B_d ≥ a·d² − C + min_n (4a·n² − |m|n) ≥ a·d² − C − m²/(16a). For d > 0 the hypothesis is used. A(s^{−m}) ± A(−s^{−m}) = 0 says Σ_{e≡d mod 2} A_e s^{−me} = 0 for both parities of d, and B_d = s^{md}·Σ_{e≤d, e≡d} A_e s^{−me}; hence

    B_d = −s^{md}·Σ_{e>d, e≡d mod 2} A_e·s^{−me} = −Σ_{n≥1} Q^{−mn}·A_{d+2n},

and ord B_d ≥ a·d² − C − m²/(16a) as before, since (d + 2n)² ≥ d² + 4n². So B ∈ 𝒢. The mirrored statement is (i) for A(1/z).

(ii) In N(x) at x = s^m the two terms with the index j have the exponents of Q

    (k+1)j² − ρj + (m/2)(ρ − 1 − 2(k+1)j) = (k+1)(j − m/2)² − ρ(j − m/2) − (k+1)m²/4 − m/2,
    (k+1)j² − ρj + (m/2)(−ρ − 1 + 2(k+1)j) = (k+1)(j + m/2)² − ρ(j + m/2) − (k+1)m²/4 − m/2.

So the first term with the index j and the second term with the index j − m have the same power of Q and opposite signs, and the sum is 0. All exponents of z in N are ≡ ρ − 1 mod 2, so N(−x) = (−1)^{ρ−1}N(x).

(iii) By (ii) with m = 0 and (i), mirrored, with m = 0: N = (1 − z⁻²)·N′ with N′ ∈ 𝒢. By (L3), N′(x)·(1 − x⁻²) = N(x) = 0 at x = ±s^{±1}, and 1 − Q^{∓1} ≠ 0, so N′(±s^{±1}) = 0. By (i) with m = 1: N′ = (1 − Qz²)·A, A ∈ 𝒢; again A(±s)·(1 − Q²) = N′(±s) = 0. By (i), mirrored, with m = 1: A = (1 − Qz⁻²)·N₂. ∎

---

### [v156 §2] The growth of the coefficients

**Lemma P150 (proved, given Lemma P135 of v151).** Θ″·𝒳_{1,ρ} = N in 𝓛, 𝒳_{1,ρ} = Λ₂·N₂ with

    Λ₂ = 1/((Q)∞(Q²z²; Q)∞(Q²z⁻²; Q)∞) = (1/(Q)∞)·Σ_{a,b≥0} Q^{2(a+b)}·z^{2(a−b)}/((Q)_a(Q)_b),

and there is a constant C with ord ξ_d ≥ |d| − C for every d. In particular 𝒳_{1,ρ} ∈ 𝓛⁺.

*Proof.* Θ·𝒳 = G_{1,ρ} in 𝓛 (Lemma P135 (iv)), Θ = (1 − z²)Θ″ and G_{1,ρ} = (z⁻¹ − z)(ϑ_ρ − ϑ_{−ρ}) = (1 − z²)·N; by (L1) the factor 1 − z² can be removed. By the Jacobi triple product (classical), Θ″ = (Q)∞(Qz²; Q)∞(z⁻²; Q)∞ = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·(Q)∞(Q²z²; Q)∞(Q²z⁻²; Q)∞, an identity in 𝓛, and Λ₂ ∈ 𝓛 is the inverse of the last factor (the q-binomial series, classical); the coefficient of z^{2m} in Λ₂ has the order ≥ 2|m|. So Θ″·Λ₂N₂ = (1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂ = N = Θ″·𝒳, and 𝒳 = Λ₂N₂ by (L1). With ord (N₂)_e ≥ a·e² − C₂: ord ξ_d ≥ min_e (|d − e| + a·e² − C₂) ≥ |d| − C₂ − max_e (|e| − a·e²) = |d| − C₂ − 1/(4a). ∎

---

### [v156 §3] The theorem

*The two relations (proved; termwise).* In 𝓛:

    (RΘ)   σ₊Θ″ = Q⁻¹y⁻⁴·σ₋Θ″,        (RN)   σ₊N = Q⁻¹y^{−2(k+1)}·σ₋N.

(RΘ): the coefficient of y^{2c} is (−1)^c Q^{c(c+1)/2+c} on the left and (−1)^{c+2}Q^{(c+2)(c+3)/2−(c+2)−1} on the right, and c(c + 3)/2 = (c + 2)(c + 1)/2 − 1. (RN): replacing j by j − 1 in the first family of terms of N, and j by j + 1 in the second, shows N_{d+2(k+1)} = Q^{d+k+2}·N_d for every d (the exponent (k+1)(j ∓ 1)² − ρ(j ∓ 1) is (k+1)j² − ρj + d + k + 2 with d = ρ − 1 − 2(k+1)j, resp. d = −ρ − 1 + 2(k+1)j); then the coefficient of y^d on the right is Q^{−1−(d+2k+2)/2}·N_{d+2k+2} = Q^{d/2}N_d.

**Theorem 150 (proved, given Lemma P135 of v151).** For every k ≥ 1, 1 ≤ ρ ≤ k and every integer d: ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d; ξ_{−d} = ξ_d; and ξ_d = 0 unless d ≡ ρ − 1 mod 2.

*Proof.* Θ″, N ∈ 𝒢 ⊂ 𝓛⁺ and 𝒳 ∈ 𝓛⁺ (Lemma P150). Apply σ₊ and σ₋ to Θ″·𝒳 = N (L2), and use (RN), (RΘ):

    σ₊Θ″·σ₊𝒳 = σ₊N = Q⁻¹y^{−2(k+1)}·σ₋N = Q⁻¹y^{−2(k+1)}·σ₋Θ″·σ₋𝒳 = y^{−2(k−1)}·σ₊Θ″·σ₋𝒳.

σ₊Θ″ ≠ 0, so by (L1) σ₊𝒳 = y^{−2(k−1)}·σ₋𝒳. The coefficient of y^d: s^d·ξ_d = s^{−d−2(k−1)}·ξ_{d+2(k−1)}. For the symmetry: Θ and G_{1,ρ} are invariant under z → 1/z (Lemma P135 (iii)), so Θ·(𝒳(z) − 𝒳(1/z)) = 0 in 𝓛 and (L1) applies. For the parity: Θ″(−z) = Θ″(z) and N(−z) = (−1)^{ρ−1}N(z), so Θ″·(𝒳(−z) − (−1)^{ρ−1}𝒳(z)) = 0. ∎

**Corollary 30 (proved, given Theorem 150).** Let k ≥ 2. (a) ξ_{d₀+2(k−1)n} = Q^{(k−1)n²+d₀n}·ξ_{d₀} for all integers d₀, n, and 𝒳_{1,ρ}(z) = Σ_{d₀=0}^{2k−3} ξ_{d₀}·Σ_{n∈ℤ} Q^{(k−1)n²+d₀n}z^{d₀+2(k−1)n}.

(b) ξ_{2(k−1)−d₀} = Q^{k−1−d₀}·ξ_{d₀}. So 𝒳_{1,ρ} is determined by the ξ_{d₀} with 0 ≤ d₀ ≤ k − 1 and d₀ ≡ ρ − 1 mod 2.

(c) If ξ_{d₀} ≠ 0, then ord ξ_{d₀+2(k−1)n} = ord ξ_{d₀} + ((d₀ + 2(k−1)n)² − d₀²)/(4(k − 1)).

(d) Let C = max (d₀²/(4(k−1)) − ord ξ_{d₀}) over the d₀ with 0 ≤ d₀ ≤ 2k − 3 and ξ_{d₀} ≠ 0. Then ord ξ_d ≥ d²/(4(k−1)) − C for every d, and for r ≥ 1 and κ ≥ r − 1: ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k − 1)) − C.

For k = 1: ξ_d = Q^d·ξ_d, so 𝒳_{1,1} = ξ₀, and ξ₀ = 1 (N = Θ″ for k = 1, ρ = 1).

*Proof.* (a) by induction on n in both directions: the step from n to n + 1 multiplies by Q^{d₀+2(k−1)n+k−1}, and (k−1)(n+1)² + d₀(n+1) − (k−1)n² − d₀n = 2(k−1)n + k − 1 + d₀. (b) The theorem at d = −d₀ and the symmetry. (c) from (a): (k−1)n² + d₀n = ((d₀ + 2(k−1)n)² − d₀²)/(4(k−1)). (d) The first claim is (c). By the orthogonality, Y_κ(r, ρ) = CT[½Θ·𝒳_{r,ρ}·H_κ] = ½·Σ_N ξ^{(r)}_N·CT[Θ·z^N·H_κ], where ξ^{(r)}_N = Σ_{i=0}^{r−1} ξ_{N−(r−1)+2i} are the coefficients of 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ}; the constant terms are polynomials in Q and vanish for |N| < κ (Lemma P135 (ii)). So ord Y_κ(r, ρ) ≥ min over |d| ≥ κ − r + 1 of ord ξ_d. ∎

By Lemma P135 (iv), 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ}: the other rows are the first row times the Laurent polynomial U_{r−1}; they are not quasi-periodic themselves.

*From `docs/addendum-v157.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v156: k ≥ 1, 1 ≤ ρ ≤ k; s = Q^{1/2}; H_κ; Y_κ(r, ρ), 𝒳_{r,ρ} = Σ_κ Y_κ(r, ρ)H_κ/(Q)_κ = U_{r−1}·𝒳_{1,ρ}; ξ_d the coefficients of 𝒳_{1,ρ}; Θ″, N(z) = Σ_d N_d z^d with N_d = Σ_j Q^{(k+1)j²−ρj}·([d = ρ − 1 − 2(k+1)j] − [d = −ρ − 1 + 2(k+1)j]); the rings 𝓛, 𝒢 of v156; C_{ℓ,ρ}. From v104, v145: a_κ, b_κ are the solutions of x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} with (a₀, a₁) = (1, 0), (b₀, b₁) = (0, 1), so that u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ; and for a sequence x, 𝔑_{r,ρ}[x] = Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ. New here:

- 𝒜(z) = Σ_j Q^{10j²+2j}(z^{−10j} − z^{−10j−2}) + s³·Σ_j Q^{10j²+8j}(z^{−10j−3} − z^{−10j−5}) = Σ_d α(d)z^{−d},
- ℬ(z) = Σ_j Q^{10j²+6j}(z^{−10j−2} − z^{−10j−4}) + s⁻¹·Σ_j Q^{10j²+4j}(z^{−10j−1} − z^{−10j−3}) = Σ_d β(d)z^{−d}.
  So α(10j) = Q^{10j²+2j} = −α(10j + 2), α(10j + 3) = Q^{10j²+8j+3/2} = −α(10j + 5), β(10j + 2) = Q^{10j²+6j} = −β(10j + 4), β(10j + 1) = Q^{10j²+4j−1/2} = −β(10j + 3), and α, β vanish at the other residues modulo 10.
- ξ^{(r)}_d = Σ_{i=0}^{r−1} ξ_{d−(r−1)+2i}, the coefficients of 𝒳_{r,ρ}.
- h(m) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nm} for m ≥ 0, and h(m) = −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+n|m|} for m < 0.

*From `docs/addendum-v157.md`, §1–§4; text unchanged.*

### [v157 §1] The homogeneous solutions as moments

**Lemma P151 (proved, given Lemma P82 of v104).** For every κ ≥ 0: a_κ = s^κ·CT[𝒜(z)·H_κ(z)] and b_κ = s^κ·CT[ℬ(z)·H_κ(z)].

*Proof.* CT[z^{−d}·H_κ] = [κ; (κ − d)/2] (zero if d ≢ κ mod 2). Lemma P82 (E1): a_{2i} = Qⁱ·Σ_j Q^{10j²+2j}([2i; i − 5j] − [2i; i − 5j − 1]), and with κ = 2i the two binomials are CT[z^{−10j}H_κ] and CT[z^{−10j−2}H_κ]. (O1): a_{2i+1} = Q^{i+2}·Σ_j Q^{10j²+8j}([2i+1; i − 5j − 1] − [2i+1; i − 5j − 2]); with κ = 2i + 1 the binomials are CT[z^{−10j−3}H_κ] and CT[z^{−10j−5}H_κ], and Q^{i+2} = s^κ·s³. (E2): b_{2i} = Qⁱ·Σ_j Q^{10j²+6j}([2i; i − 5j − 1] − [2i; i − 5j − 2]), the exponents of z are −10j − 2 and −10j − 4. (O2): b_{2i+1} = Qⁱ·Σ_j Q^{10j²+4j}([2i+1; i − 5j] − [2i+1; i − 5j − 1]), the exponents are −10j − 1 and −10j − 3, and Qⁱ = s^κ·s⁻¹. The terms of 𝒜 and ℬ of the other parity do not contribute. ∎

Since CT[𝒜·H_κ] = CT[𝒜^{sym}·H_κ] with 𝒜^{sym}(z) = ½(𝒜(z) + 𝒜(1/z)), the symmetric series with the moments Q^{−κ/2}a_κ against ½Θ is Φ_a = 2𝒜^{sym}/Θ in the sense ½Θ·Φ_a = 𝒜^{sym} (v147 §2: the dual sequence of a consists of monomials).

---

### [v157 §2] The theorem

**Theorem 151 (proved, given Lemma P151, Lemma P135 of v151 and Theorem 150 of v156).** Let k ≥ 1, r ≥ 1, 1 ≤ ρ ≤ k.

(i) 𝔑_{r,ρ}[a] = CT[𝒜·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·α(d) and 𝔑_{r,ρ}[b] = CT[ℬ·𝒳_{r,ρ}] = Σ_d ξ^{(r)}_d·β(d).

(ii) For k ≥ 2: 𝔑_{r,ρ}[a] = Σ_{d₀=0}^{2k−3} ξ_{d₀}·𝔞_{r,d₀} with 𝔞_{r,d₀} = Σ_n Q^{(k−1)n²+d₀n}·Σ_{i=0}^{r−1} α(d₀ + 2(k−1)n + r − 1 − 2i), and the same for b with β in place of α.

(iii) For the totals: Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a] = CT[𝒜·U_{r−1}·𝒟_ℓ] with 𝒟_ℓ = Σ_ρ C_{ℓ,ρ}·𝒳_{1,ρ}, and 𝒟_ℓ(Qz) = Q^{1−k}z^{−2(k−1)}·𝒟_ℓ(z); the same for b.

*Proof.* (i) 𝔑_{r,ρ}[a] = Σ_κ s^{−κ}Y_κ(r, ρ)a_κ/(Q)_κ = Σ_κ Y_κ(r, ρ)·CT[𝒜·H_κ]/(Q)_κ = CT[𝒜·𝒳_{r,ρ}]: 𝒜 is Gaussian and 𝒳_{r,ρ} ∈ 𝓛 (Lemma P135 (iv)), so the sums may be interchanged. The coefficient of z^d in 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ} is ξ^{(r)}_d, and 𝒜 = Σ_d α(d)z^{−d}. (ii) Write d = d′ + r − 1 − 2i with d′ = d₀ + 2(k−1)n, 0 ≤ d₀ ≤ 2k − 3, and use ξ_{d′} = Q^{(k−1)n²+d₀n}ξ_{d₀} (Corollary 30 (a) of v156); the sums converge absolutely, since α(d) has the order ≥ d²/10 − |d|. (iii) By linearity and (i); the quasi-periodicity of 𝒟_ℓ is that of the 𝒳_{1,ρ} (Theorem 150). ∎

*The exponents.* For n = 5m + n₀ and fixed i the exponent of Q in a term of 𝔞_{r,d₀} is (k−1)n² + d₀n + d²/10 + (a linear function of d) with d = d₀ + 2(k−1)n + r − 1 − 2i on a residue class modulo 10, so its quadratic part is (k − 1)n² + 4(k−1)²n²/10 = (k − 1)(2k + 3)n²/5 = 5(k − 1)(2k + 3)m². For k = 2 this is 35m², the theta series of the characters of M(5, 7).

*k = 2 and k = 3.* For k = 2 there is one residue d₀ = ρ − 1, and ξ_{ρ−1} = 1/(Q)∞ (Theorem 152 of v158; verified below Q¹⁵⁰). Then 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞, a theta series over (Q)∞: Observation M31 (a), which is Theorems 112 and 115. For k = 3, by Theorem 152 of v158 (which is Observation M36 (b) of v151) the ξ_{d₀} are powers of Q times Ising characters over (Q)∞; with it the theorem gives all four rows of k = 3, also the rows 2 and 3 that Theorem 130 of v135 does not cover, as Ising characters times theta series with the quadratic part 90m² over (Q)∞.

---

### [v157 §3] The kernel coefficients in closed form

*The expansion used (classical; as an identity of formal series it is Lemma P153 of v158).* For |Q| < |x| < 1,

    (C)   (Q)∞²/((x; Q)∞(Q/x; Q)∞) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n+1)/2}/(1 − xQⁿ).

With x = z⁻² and each term expanded in the annulus 1 < |z| < |Q|^{−1/2}: (Q)∞³/Θ″(z) = R(z) with

    R(z) = Σ_{m≥0} h(m)·z^{−2m} + Σ_{m≥1} h(−m)·z^{2m}

(for n ≥ 0 the term is Σ_{m≥0} Q^{nm}z^{−2m}, for n ≤ −1 it is −Σ_{m≥1} Q^{|n|m}z^{2m}). As an identity between formal series this is Θ″·R = (Q)∞³, where R = Σ_{m≥0} z^{−2m} + R₁ with R₁ ∈ 𝓛 (the coefficient of z^{∓2m} in R₁ has the order ≥ m).

**Lemma P152 (proved, given Lemma P153 of v158, which is (C) in the form Θ″·R = (Q)∞³).** For every k ≥ 1, 1 ≤ ρ ≤ k and every d ≡ ρ − 1 mod 2:

    (Q)∞³·ξ_d = Σ_e N_e·h((e − d)/2) = Σ_j Q^{(k+1)j²−ρj}·( h((ρ − 1 − 2(k+1)j − d)/2) − h((−ρ − 1 + 2(k+1)j − d)/2) ).

*Proof.* Let X′ = N·R/(Q)∞³, that is X′_d = (Q)∞⁻³·Σ_e N_e·R_{d−e} with R_{−2m} = h(m). The sum converges because N is Gaussian and the coefficients of R have orders ≥ 0. X′ ∈ 𝓛: N·Σ_{m≥0} z^{−2m} is the series N′ of Lemma P149 of v156 (N′_d = Σ_{m≥0} N_{d+2m}), which is Gaussian, and N·R₁ ∈ 𝓛. The products of Θ″, N (Gaussian) and R may be rearranged, so Θ″·X′ = N·(Θ″R)/(Q)∞³ = N = Θ″·𝒳_{1,ρ}, and X′ = 𝒳_{1,ρ} because 𝓛 has no zero divisors ((L1) of v156). ∎

With e = ρ − 1 − 2(k+1)j and m = (e − d)/2 the exponent of a term is (k+1)j² − ρj + n(n+1)/2 + nm: the quadratic form (k+1)j² − (k+1)jn + n²/2 in (j, n), of discriminant (k+1)(k−1) > 0 for k ≥ 2, summed over the two quadrants in which n and m have the same sign (n ≥ 0, m ≥ 0 or n < 0, m < 0, after n → −n in the second sum of h). From memory this is the formula of Kac and Peterson for the string functions of level k − 1.

---

### [v157 §4] Observation M38

**Observation M38 (verified).**

(a) *The kernel coefficients.* For 2 ≤ k ≤ 7, every ρ and 0 ≤ d₀ ≤ k − 1, below Q⁸⁰: the coefficients of (Q)∞³·ξ_{d₀} have absolute value ≤ 4 (for 4 ≤ k ≤ 8, ρ = 1, 2, below Q²²⁰: ≤ 6). For k = 2, (Q)∞·ξ_{ρ−1} = 1 (below Q¹⁵⁰). For k ≤ 5, (Q)∞²·ξ_{d₀} has only the coefficients 0, ±1 (every ρ; below Q⁸⁰, and below Q²²⁰ for k = 4, 5). For k = 6, 7, 8 the coefficients of (Q)∞²·ξ_{d₀} grow: for k = 6 the first of absolute value > 1 is between Q⁹ and Q¹⁷, the first > 4 between Q²⁴ and Q³³, and the largest below Q²²⁰ is 21529 (ρ ≤ 2); for k = 7 it is 1709272, for k = 8 it is 25555299.

(b) *The homogeneous parts.* For 2 ≤ k ≤ 7, 1 ≤ r ≤ k + 1, every ρ and x = a, b: the coefficients of (Q)∞²·𝔑_{r,ρ}[x] below Q⁵⁰ have absolute value ≤ 3 (those of (Q)∞³·𝔑_{r,ρ}[x] reach 10). For k = 5, 6, 7, ρ = 1, 2 and r = 1, 2, k + 1, below Q¹³⁰: absolute value ≤ 3, and between 65 and 87 of the 130 coefficients are zero.

The ranges Q²²⁰ and Q¹⁵⁰ in (a) and Q¹³⁰ in (b) are from scratch runs with the functions of `homog.py` (not kept as logs); the script itself covers k ≤ 7 below Q⁸⁰ for (a) and below Q⁵⁰ for (b).

So Observation M31 (b) of v145 (k = 3, 4, 5) continues to hold for k = 6, 7, but not for the reason that the terms of Theorem 151 (ii) are small one by one.

*From `docs/addendum-v158.md`, notation; text unchanged.*

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v154, v156, v157: s = Q^{1/2}; Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}; N(z) = z⁻¹(ϑ_ρ(z) − ϑ_ρ(1/z)); 𝒳_{1,ρ} = Σ_d ξ_d z^d with Θ″·𝒳_{1,ρ} = N; the rings 𝓛, 𝒢 and (L1) of v156; h(m) of v157; S(z) = Σ_n (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}) and 𝒫_i = Σ_{|m|≤i} (−1)^m Q^{m(3m−1)/2} of v154. New here:

- w = z², and r_m for m ∈ ℤ: r_{−m} = h(m) for m ≥ 0 and r_m = h(−m) for m ≥ 1; R = Σ_m r_m w^m. So r_{−m} = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nm} (m ≥ 0) and r_m = −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+nm} (m ≥ 1).
- σ_i = Σ_{n≥i} t_i(n) with t_i(n) = (Q)_n·Q^{n+1}/((Q)_{n−i}(Q)_{n+i+1}), and w_i = (−1)ⁱQ^{i(i+1)/2}·σ_i.
- ϑ_±(z) = Σ_m (±1)^m Q^{m²/2}z^{2m}; χ₊ = ½((−s; Q)∞ + (s; Q)∞) and χ₋ = ((−s; Q)∞ − (s; Q)∞)/(2s), power series in Q with constant term 1.

*From `docs/addendum-v158.md`, §1–§3; text unchanged.*

### [v158 §1] The reciprocal of the theta function

**Lemma P153 (proved, given Jacobi's identity).** (i) For every integer m: Q^m·r_m + Q·r_{m−1} = Q^m.

(ii) For every integer N the coefficient of w^N in Θ″·R, that is Σ_c (−1)^c Q^{c(c+1)/2}·r_{N−c}, is (Q)∞³ for N = 0 and 0 otherwise.

*Proof.* (i) For m = −μ ≤ 0 the claim is h(μ) + Q^{μ+1}h(μ + 1) = 1, and Q^{μ+1}h(μ+1) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+(n+1)(μ+1)} = −Σ_{n′≥1} (−1)^{n′}Q^{n′(n′+1)/2+n′μ} = 1 − h(μ) (n′ = n + 1). For m = 1: r₁ = −Σ_{n≥1} (−1)ⁿQ^{n(n+1)/2} = 1 − r₀. For m ≥ 2: −Q·r_{m−1} = Q·Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+n(m−1)}; the term n = 1 is −Q^m, and the term n + 1 is −(−1)ⁿQ^{n(n−1)/2+(n+1)m}, the n-th term of Q^m·r_m.

(ii) All sums converge, since the orders of the r_m are ≥ 0 and the coefficients of Θ″ are Gaussian. Write T_c = (−1)^c Q^{c(c+1)/2} and p_N = Σ_c T_c·r_{N−c}. Then T_c·Q^c = −Q⁻¹·T_{c+1}, and by (i)

    Q^N·p_N = Σ_c (T_cQ^c)·(Q^{N−c}r_{N−c}) = −Q⁻¹·Σ_c T_{c+1}·(Q^{N−c} − Q·r_{N−c−1}) = −Q^N·Σ_c T_c·Q^{−c} + p_N.

Σ_c T_cQ^{−c} = Σ_c (−1)^c Q^{c(c−1)/2} = 0 (the terms c and 1 − c cancel). So (Q^N − 1)·p_N = 0, and p_N = 0 for N ≠ 0. For N = 0, with r_{−c} = h(c) for every c:

    p₀ = Σ_{c,n≥0} (−1)^{c+n}Q^{c(c+1)/2+n(n+1)/2+nc} − Σ_{c′,n≥1} (−1)^{c′+n}Q^{c′(c′−1)/2+n(n−1)/2+nc′}.

In the second sum put c′ = c + 1, n → n + 1: its exponent is c(c+1)/2 + n(n+1)/2 + nc + c + n + 1. Since c(c+1)/2 + n(n+1)/2 + nc = M(M+1)/2 with M = c + n, and there are M + 1 pairs with c + n = M,

    p₀ = Σ_{M≥0} (M + 1)(−1)^M Q^{M(M+1)/2}(1 − Q^{M+1}) = Σ_{M≥0} (−1)^M (2M + 1)·Q^{M(M+1)/2} = (Q)∞³

by Jacobi's identity (classical). ∎

With R(z) = Σ_m r_m z^{2m} this is Θ″·R = (Q)∞³, the form of (C) used in the proof of Lemma P152 of v157.

---

### [v158 §2] S as a sum of simple fractions

**Lemma P154 (proved).** (i) For i ≥ 0 and n ≥ i, with G_i(n) = (Q)_n·Q^{i+1}(1 + Q^{i+1})/((Q)_{n−i−1}(Q)_{n+i+1}) (G_i(i) = 0):

    t_i(n) + Q^{3i+3}·t_{i+1}(n) = G_i(n + 1) − G_i(n).

(ii) σ_i + Q^{3i+3}·σ_{i+1} = Q^{i+1}(1 + Q^{i+1})/(Q)∞, and σ₀ = 1/(Q)∞ − 1.

(iii) σ_i = (−1)ⁱQ^{−3i(i+1)/2}·(𝒫_i/(Q)∞ − 1), so w_i = Q^{−i(i+1)}·(𝒫_i/(Q)∞ − 1).

(iv) For every integer N the coefficient of z^N in S(z) is s^{|N|}·Σ_{i≥0} w_i·Q^{i|N|}.

*Proof.* (i) Both sides have the factor (Q)_n/((Q)_{n−i}(Q)_{n+i+2}). With X = Qⁿ the left side is this factor times XQ·((1 − XQ^{i+2}) + Q^{3i+3}(1 − XQ^{−i})) = XQ·(1 + Q^{3i+3} − X(Q^{i+2} + Q^{2i+3})), and the right side is the factor times γ·((1 − XQ) − (1 − XQ^{−i})(1 − XQ^{i+2})) with γ = Q^{i+1}(1 + Q^{i+1}), that is γ·X·(Q^{−i} + Q^{i+2} − Q − XQ²). The coefficients agree: γ·(Q^{−i} + Q^{i+2} − Q) = Q + Q^{3i+4} and γ·Q² = Q·(Q^{i+2} + Q^{2i+3}).

(ii) Sum (i) over n ≥ i (t_{i+1}(i) = 0): the left side is σ_i + Q^{3i+3}σ_{i+1}, the right side is lim_n G_i(n) = Q^{i+1}(1 + Q^{i+1})/(Q)∞. σ₀ = Σ_n Q^{n+1}/(Q)_{n+1} = 1/(Q)∞ − 1 (Euler).

(iii) By induction: 𝒫₀ = 1, and from (ii) σ_{i+1} = Q^{−3i−3}·(Q^{i+1}(1 + Q^{i+1})/(Q)∞ − σ_i) = (−1)^{i+1}Q^{−3(i+1)(i+2)/2}·( 𝒫_i/(Q)∞ − 1 + (−1)^{i+1}Q^{(i+1)(3i+2)/2}(1 + Q^{i+1})/(Q)∞ ), and 𝒫_{i+1} − 𝒫_i = (−1)^{i+1}(Q^{(i+1)(3i+2)/2} + Q^{(i+1)(3i+4)/2}).

(iv) For c_j = sQʲ, 0 ≤ j ≤ n, as rational functions of z:

    1/Π_j (1 − c_jz)(1 − c_j/z) = Σ_{i=0}^{n} A_{n,i}·( 1/(1 − c_iz) + 1/(1 − c_i/z) − 1 ),   A_{n,i} = (−1)ⁱQ^{i(i+1)/2}/((Q)_{n−i}(Q)_{n+i+1}).

(The poles z = 1/c_i and z = c_i are simple, A_{n,i} = 1/(Π_{j≠i} (1 − Q^{j−i})·Π_j (1 − Q^{i+j+1})) is the value of (1 − c_iz) times the left side at z = 1/c_i, the same at z = c_i by the symmetry, and both sides vanish at z = 0 and z = ∞; so the difference has no poles and vanishes at 0 and ∞, hence is 0.) Expanded in powers of s, 1/(1 − cz) + 1/(1 − c/z) − 1 = Σ_N c^{|N|}z^N. So the coefficient of z^N in S is s^{|N|}·Σ_n (Q)_nQ^{n+1}·Σ_{i≤n} A_{n,i}Q^{i|N|} = s^{|N|}·Σ_i (−1)ⁱQ^{i(i+1)/2}σ_i·Q^{i|N|}; the double sum converges absolutely (the order of a term is ≥ n + 1 + i(i+1)/2). ∎

---

### [v158 §3] The kernel for k = 2 and k = 3

**Theorem 152 (proved, given Lemma P135 of v151; for k = 2 also Theorem 150 of v156).** The formulas of §0 item 3.

*Proof.* k = 2. By Corollary 30 of v156 with 2(k − 1) = 2 and the parity, 𝒳_{1,ρ} = ξ_{ρ−1}·Σ_n Q^{n²+(ρ−1)n}z^{ρ−1+2n}. Compare the coefficients of z^{ρ−1} in Θ″·𝒳_{1,ρ} = N. On the right it is 1 (the term j = 0; the second family would need 6j = 2ρ). On the left it is ξ_{ρ−1}·Σ_c (−1)^c Q^{c(c+1)/2}·Q^{c²−(ρ−1)c}, and Σ_c (−1)^c Q^{c(3c+1)/2−(ρ−1)c} = (Q)∞ for ρ = 1 and for ρ = 2 (Euler's pentagonal number theorem, classical). So ξ_{ρ−1} = 1/(Q)∞.

k = 3. Let 𝒳° be the right side of the formula in question. It is a Gaussian series with coefficients in ℤ((s)) (for ρ = 1, 3: ϑ₋ is ϑ₊ with −s in place of s, so the two terms are g(s) ± g(−s) with g = (−s; Q)∞ϑ₊). By (L1) of v156 it is enough to show Θ″·𝒳° = N. The Jacobi triple product (classical) is used in the form Σ_c (−1)^c q^{c(c+1)/2}x^c = (q; q)∞(qx; q)∞(1/x; q)∞, with x = w = z².

ρ = 1, 3. ϑ₋ = (Q)∞(sw; Q)∞(s/w; Q)∞ and Θ″ = (Q)∞(Qw; Q)∞(1/w; Q)∞, so Θ″·ϑ₋ = (Q)∞²·(sw; s)∞(1/w; s)∞ = ((Q)∞²/(s; s)∞)·Σ_c (−1)^c s^{c(c+1)/2}w^c (the triple product with q = s), and (s; s)∞ = (s; Q)∞(Q)∞. Hence (s; Q)∞·Θ″ϑ₋/(Q)∞ = Σ_c (−1)^c s^{c(c+1)/2}w^c, and with −s in place of s: (−s; Q)∞·Θ″ϑ₊/(Q)∞ = Σ_c (−1)^c (−s)^{c(c+1)/2}w^c. So

    Θ″·𝒳°_{1,1} = Σ_{c: c(c+1)/2 even} (−1)^c s^{c(c+1)/2}w^c,        Θ″·𝒳°_{1,3} = −s⁻¹·Σ_{c: c(c+1)/2 odd} (−1)^c s^{c(c+1)/2}w^c.

c(c+1)/2 is even for c = 4j (the term Q^{4j²+j}z^{8j}) and for c = 4j − 1 (the term −Q^{4j²−j}z^{8j−2}); this is N for k = 3, ρ = 1, namely Σ_j Q^{4j²−j}(z^{−8j} − z^{8j−2}). It is odd for c = 4j + 1 (the term Q^{4j²+3j}z^{8j+2}) and for c = 4j + 2 (the term −Q^{4j²+5j+1}z^{8j+4}); this is N for ρ = 3, Σ_j Q^{4j²−3j}(z^{2−8j} − z^{8j−4}), after j → −j in the first sum and j → j + 1 in the second.

ρ = 2. Σ_m Q^{m(m+1)/2}w^m = (Q)∞(−Qw; Q)∞(−1/w; Q)∞, so Θ″ times it is (Q)∞²(Q²w²; Q²)∞(1/w²; Q²)∞ = ((Q)∞²/(Q²; Q²)∞)·Σ_c (−1)^c Q^{c(c+1)}w^{2c}, and (−Q; Q)∞(Q)∞ = (Q²; Q²)∞. Hence Θ″·𝒳°_{1,2} = Σ_c (−1)^c Q^{c²+c}z^{4c+1}, which is N for ρ = 2, Σ_j Q^{4j²−2j}(z^{1−8j} − z^{8j−3}) (c = −2j and c = 2j − 1).

The coefficients: ϑ_± has the coefficient (±1)^m Q^{m²/2} = (±1)^m Q^{d²/8} at z^d, d = 2m, so the coefficient of 𝒳_{1,1} is Q^{d²/8}·χ₊/(Q)∞ for even m and Q^{d²/8}·s·χ₋/(Q)∞ for odd m, and that of 𝒳_{1,3} is Q^{d²/8}·χ₋/(Q)∞ for even m and Q^{d²/8}·s⁻¹χ₊/(Q)∞ for odd m; for ρ = 2, m(m + 1)/2 = (d² − 1)/8 with d = 2m + 1. ∎

*Remarks.* 1. The identities N = Θ″·𝒳° for k = 2 are, read as product identities, forms of the quintuple product identity (from memory, not compared with a source); here they come out of Theorem 150 and the pentagonal number theorem. 2. χ₊ + s·χ₋ = (−s; Q)∞ = Π_{n≥0} (1 + Q^{n+1/2}) is the classical product for the sum of the two Ising characters with integer and half-integer weight, and (−Q; Q)∞ that for the third; in the script χ₊, χ₋, (−Q; Q)∞ are compared with the characters of M(3, 4) in the form of Rocha-Caridi below Q⁸⁰.

**Corollary 31 (proved, given Theorem 151 of v157 and Theorem 152).** (a) k = 2: 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞ and 𝔑_{r,ρ}[b] = 𝔟_{r,ρ−1}/(Q)∞ with the sums of single theta series 𝔞, 𝔟 of Theorem 151 (ii).

(b) k = 3: for every r ≥ 1, 𝔑_{r,ρ}[a] = Σ_{d₀=0}^{3} ξ_{d₀}·𝔞_{r,d₀} with ξ₀ = χ₊/(Q)∞, ξ₂ = Q·χ₋/(Q)∞ for ρ = 1; ξ₁ = (−Q; Q)∞/(Q)∞, ξ₃ = Q·ξ₁ for ρ = 2; ξ₀ = χ₋/(Q)∞, ξ₂ = χ₊/(Q)∞ for ρ = 3 (the other ξ_{d₀} vanish); the same for b. This covers the rows 2 and 3 of k = 3, which Theorem 130 of v135 does not.

*Proof.* Theorem 151 (ii) with the values of Theorem 152 (for ρ = 1: ξ₂ = Q^{4/8}·s·χ₋/(Q)∞). ∎

---

## Lean status of the results of this document

*Generated by `psi_star/theorems/assemble_blr.py` from `lean/lean-status.json`, for the results of the addenda assembled above; run it again after a Lean commit.* "Proved" in the Lean column means that every part of the statement is covered by Lean declarations tagged with it, and that `#print axioms` shows only the standard axioms; "partial" lists the parts so covered. The Lean statement has its own scope (the ring, the hypotheses, what is not formalised), which the docstring of the declaration and `lean/PLAN.md` give: read it before quoting the status. The column is read from `lean/lean-status.json`; it was not checked by a mathematician either.

| result | addendum | Lean | files |
|---|---|---|---|
| Corollary 8 | v104 | [partial](../lean/MockTheta/Theorem111.lean#L517): (products), (table) | `Theorem111.lean` |
| Lemma P82 | v104 | [proved](../lean/MockTheta/SchurForms.lean#L409) | `SchurForms.lean` |
| Lemma P83 | v104 | [proved](../lean/MockTheta/LemmaP83.lean#L251) | `LemmaP83.lean` |
| Theorem 111 | v104 | [proved](../lean/MockTheta/Theorem111.lean#L471) | `Theorem111.lean` |
| Theorem 112 | v104 | [proved](../lean/MockTheta/Characters.lean#L479) | `Characters.lean` |
| Corollary 9 | v105 | [proved](../lean/MockTheta/Corollary9.lean#L613) | `Corollary9.lean` |
| Lemma P84 | v105 | [proved](../lean/MockTheta/SchurForms.lean#L239) | `SchurForms.lean` |
| Theorem 113 | v105 | [proved](../lean/MockTheta/LemmaP104.lean#L405) | `LemmaP104.lean`, `Theorem113.lean` |
| Theorem 114 | v105 | [proved](../lean/MockTheta/Theorem114.lean#L90) | `Theorem114.lean` |
| Theorem 115 | v105 | [proved](../lean/MockTheta/Characters.lean#L345) | `Characters.lean` |
| Lemma P87 | v107 | [proved](../lean/MockTheta/Schur.lean#L623) | `Schur.lean` |
| Lemma P88 | v107 | [proved](../lean/MockTheta/Schur.lean#L335) | `Schur.lean` |
| Theorem 118 | v107 | [proved](../lean/MockTheta/Characters.lean#L732) | `Characters.lean` |
| Lemma P89 | v109 | [proved](../lean/MockTheta/LemmaP89.lean#L269) | `LemmaP89.lean` |
| Lemma P104 | v128 | [partial](../lean/MockTheta/LemmaP104.lean#L352): (φ_α), (ψ_m) | `LemmaP104.lean` |
| Theorem 141 | v145 | [partial](../lean/MockTheta/Theorem141.lean#L434): (a), (b) | `Theorem141.lean` |
| Lemma P123 | v148 | [partial](../lean/MockTheta/LemmaP123.lean#L327): (i), (ii) | `LemmaP123.lean` |
| Lemma P124 | v148 | [partial](../lean/MockTheta/MomentsK1.lean#L177): (i, recurrence) | `MomentsK1.lean` |
| Lemma P126 | v149 | [partial](../lean/MockTheta/MomentsK1.lean#L135): (i), (ii, N ≢ m mod 2), (ii, j ≥ 0), (ii, −m < j < 0), (iii, j ≥ 0) | `MomentsK1.lean`, `ZSeries.lean` |
| Lemma P127 | v149 | [partial](../lean/MockTheta/MomentsK1.lean#L229): (i), (ii), (iii) | `MomentsK1.lean` |
| Lemma P128 | v149 | [partial](../lean/MockTheta/LemmaP129.lean#L338): (ii) | `LemmaP129.lean` |
| Lemma P129 | v149 | [proved](../lean/MockTheta/LemmaP129.lean#L258) | `LemmaP129.lean` |
| Lemma P130 | v149 | [proved](../lean/MockTheta/LemmaP130.lean#L540) | `LemmaP130.lean` |
| Theorem 144 | v149 | [proved](../lean/MockTheta/LemmaP130.lean#L565) | `LemmaP129.lean`, `LemmaP130.lean` |
| Lemma P134 | v150 | [proved](../lean/MockTheta/LemmaP134.lean#L659) | `LemmaP134.lean` |
| Lemma P135 | v151 | [partial](../lean/MockTheta/LemmaP135.lean#L293): (i), (ii), (iii), (iv, the bound) | `LemmaP135.lean`, `LemmaP135iv.lean` |
| Lemma P136 | v151 | [proved](../lean/MockTheta/LemmaP136.lean#L582) | `LemmaP136.lean` |
| Lemma P137 | v151 | [proved](../lean/MockTheta/LemmaP137.lean#L384) | `LemmaP137.lean` |
| Theorem 146 | v151 | [proved](../lean/MockTheta/LemmaP137.lean#L403) | `LemmaP137.lean` |
| Lemma P138 | v152 | [proved](../lean/MockTheta/LemmaP138.lean#L542) | `LemmaP138.lean` |
| Lemma P139 | v152 | [proved](../lean/MockTheta/Theorem147.lean#L331) | `LemmaP139.lean`, `Theorem147.lean` |
| Lemma P140 | v152 | [proved](../lean/MockTheta/LemmaP140.lean#L385) | `LemmaP140.lean` |
| Theorem 147 | v152 | [proved](../lean/MockTheta/Theorem147.lean#L538) | `Theorem147.lean` |
| Lemma P141 | v153 | [proved](../lean/MockTheta/LemmaP141.lean#L400) | `LemmaP141.lean` |
| Lemma P142 | v153 | [proved](../lean/MockTheta/LemmaP142.lean#L943) | `LemmaP142.lean` |
| Lemma P143 | v153 | [proved](../lean/MockTheta/LemmaP143.lean#L642) | `LemmaP143.lean` |
| Lemma P144 | v153 | [proved](../lean/MockTheta/LemmaP144.lean#L434) | `LemmaP144.lean` |
| Theorem 148 | v153 | [proved](../lean/MockTheta/Theorem148.lean#L385) | `Theorem148.lean` |
