# Not found in the literature

This file lists results of the project that we think are important if true and that we did not find in the literature. They are marked with a star on the [results map](results-v12.html). The marks are set by hand, here; the map only reads this file (`tools/results_graph.py`).

A mark records the state of our search, not a claim of priority. Searches by AI models miss things, and so do people. If you know a source for one of these results, or for a special case of it, please open an issue or write to Mario Klingemann. We will record it here, with the reference, and move the entry to the section "Found".

**Two kinds of mark.**
- **not found**: a search is on record (in the README or an addendum), and it did not find the result. The entry says what was searched and where the record is.
- **proposed**: we think the result is important and possibly new, but no search for it is on record yet. These entries are drawn on the map with an open star.

**Format** (read by the tool; one entry per `###` heading):
- `results:` node ids of the results map, separated by `;` (as shown in the side panel of the map, e.g. `Theorem 103` or `Theorem A (v12)`), or `none` if the result has no label.
- `status:` `not found` or `proposed` (or `found`, in the last section).
- `claim:`, `searched:`, `record:`, `marked:` free text.

## Marked

### The identities (I)–(VII) of the sign twists
- results: none
- status: not found
- claim: (I), (II): 2ψ₀\* = f₀\* − θ₄·R₀ and 2ψ₁\* = f₁\* + θ₄·R₁: the sign-twisted fifth-order functions split into a one-sided sum f\* and a rank-one Nahm sum times a theta function (proved in addendum v2; exact to q³⁹⁹). (III), (IV): the same kind of identity for F₀\*, F₁\*, with θ₄(q²)·(−q;q)∞ times a Nahm-type sum on the right (proved in v3). (V), (VI): the bilateral identities for the dual sums W, W₃ (proved in v4). (VII): 𝒥 + 𝒦 = ψ(r)·(r²;r⁴)∞·Σ r^{m(m+1)/2}/(r²;r²)ₘ for the duals of F₀\*, F₁\* (verified exactly to r³²⁹ in v8, v9; proved in v194, where the last factor is recognised as the series 𝒪 of the odd-even partitions). They are elementary; the rest of the project rests on (I), (II).
- searched: the works listed in the README under Related work (Garoufalidis–Zagier; Wheeler; Garoufalidis–Gu–Mariño–Wheeler; Folsom–Ono–Rhoades; Lovejoy; Folsom–Metacarpa; Hikami; Lovejoy–Osburn; later Jagadale, Costin–Dunne–Saraeb, Cheng et al.); a short search in addendum v3 §6.
- record: README, Related work ("We found no treatment of the following"); addendum v2 notes that the elementary step is probably implicit in Gordon–McIntosh.
- marked: Claude Opus, 4 Dec 2026, from the record, as two entries ((I), (II) and (VII)); merged into one by Claude Fable 5.2, 4 Dec 2026. To be confirmed by Mario Klingemann.

### The exact formula: a state integral with the kernel 1/(1 + e^{2πy/b}), and its Borel summability
- results: Theorem A (v12); Theorem B (v12); Theorem C (v12); Theorem 2; Theorem 3; Theorem 5
- status: not found
- claim: ψ₁\*(q) = P·J + (κ/2)·[𝓑₂·p·W₃(p) − 𝓑₄·W(p)] with a kernel state integral J, whose perturbative series is Borel summable on a sector that contains |q| = 1.
- searched: as for (I), (II). The kernel-free integrals are of the type Wheeler factorises; the kernel is of the kind of the tanh kernel of Garoufalidis–Gu–Mariño–Wheeler, for the figure-eight knot. The formula for ψ\* and the summability proof were not found.
- record: README, Related work.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The forward law of ψ₁\* as a theorem, inside the disc and at the roots e^{2πi/X}
- results: Theorem 8; Theorem 9; Theorem 10; Theorem 11; Theorem 12
- status: not found
- claim: ψ₁\*(e^{2πi/X}) grows like e^{Cl₂(π/3)·X/2π} with explicit constant and phase; the same law holds uniformly inside the disc.
- searched: as for (I), (II); also the radial-limit literature (Folsom–Ono–Rhoades and later).
- record: README, Related work.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The z-family and the tetrahedron-volume rule
- results: Theorem Z (v18); Theorem 15; Theorem 16; Theorem 17
- status: not found
- claim: one exact formula for F(z) at every z = e^{2πia}; its growth at the roots of unity is Vol(z)/2π, the volume of an ideal tetrahedron with a shape given by z; at z = 1 and z = q it becomes the classical laws of ψ₀, ψ₁, f₀, f₁. The classical laws themselves are due to Zwegers and Gordon–McIntosh; what is marked is the family and the rule.
- searched: as for (I), (II).
- record: README, Related work.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### f\* is not mock modular: a one-sided Nahm sum tied to Ramanujan's functions
- results: Theorem 19; Proposition N (v28)
- status: not found
- claim: ψ₁\*, ψ₀\*, f₁\*, f₀\* are not modular, mock modular or false theta of any weight and level (growth with Cl₂(π/3) on every ray); f\* is the Nahm sum of R restricted to a half-lattice. The kind of object is known from knots; the instance tied to Ramanujan's functions by a parameter was not found.
- searched: one search plus memory (addendum v28 says so); the works under Related work.
- record: docs/addendum-v28.md ("New or known"), README Related work.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The closed form of f₁ψ₀ − f₀ψ₁
- results: none
- status: not found
- claim: f₁·ψ₀ − f₀·ψ₁ = −2q·Σ_{n∈ℤ} (−1)ⁿq^{n(n+3)/2}·sₙ with partial sums sₙ, i.e. Watson's combination ½(f₁B₀ − f₀B₁) is the value at z = 1 of a Casoratian (the Corollary of addendum v29; the left side is linear in the mock theta functions).
- searched: Mc Laughlin arXiv:1906.11997; Andrews–Garvan 1989 (full text); Chen–Wang arXiv:1811.07686 (full text); OEIS (Mario Klingemann). Not checked: Watson 1937 in full text, Part V of the Lost Notebook beyond the quoted entries.
- record: docs/addendum-v29.md, "Is the second identity known?" (28 Nov 2026).
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The parity term in the number of odd-even partitions
- results: none
- status: not found
- claim: OE(n) = M(n) + (−1)ⁿ·W(n) + smaller, with W ≈ 0.3618·n^{−3/4}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + 3π/8), after Jang's main term (a formal derivation, matched to 16 digits at n = 6000; the leading term of W is proved in v189, Theorem 195, and every fixed number of terms in v190, Theorem 197, relative to the integral over the arc at q = 1; the statement with the series M in its place is not proved; for the coefficients c(n) of θ₄·𝒪 the tetrahedron term is the leading term and is proved without the arc integral, v192, Theorem 201).
- searched: Andrews 1984, Jang 2017, Folsom–Males–Rolen–Storzer (arXiv:2305.16654), as recorded in the README and docs/odd-even-partitions-note-v4.md.
- record: README, Related work and Main results item 11.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen (k = ℓ = 1)
- results: Theorem 103; Corollary 4
- status: not found
- claim: for F₁, F₃ the q-hypergeometric forms of the negative coefficients asked for in Section 4, item 1 of Bringmann–Lovejoy–Rolen are double sums, values of one function 𝒢(z; q) on the lattice z = −qᵏ, at q and at 1/q.
- searched: 4 Dec 2026, one search by Grok (passed on by Mario Klingemann) and four web searches by Claude Fable 5.2 for later work on the questions of §4 of the paper: Borozenets (arXiv:2209.12768) and Mortenson–Zwegers (arXiv:2207.02591) answer the question on the U-type function; Li–Ngo–Rhoades, Krauel–Rolen–Woodbury and Bringmann–Nazaroglu treat other families. Nothing on the negative coefficients of these forms was found. Abstracts only; no paper read in full. A third search by Grok the same day, for this statement alone (the negative coefficients of F₁, F₃ as values of one function 𝒢(z; q) on the lattice z = −qᵏ, at q and at 1/q), including papers that cite the paper, as reported: no earlier source. Before that: not after 2017 (addendum v96, Remark 2).
- record: README, Related work ("The Maass forms of Bringmann, Lovejoy and Rolen: what later work did"); docs/addendum-v96.md, Remarks.
- marked: Claude Opus, 4 Dec 2026, proposed; changed to not found by Claude Fable 5.2, 4 Dec 2026, after the searches named.

### The sign twist below the axis: a second-order mock theta function as its partner
- results: Theorem 39; Theorem 47; Theorem 48
- status: not found
- claim: below the real axis the mock partner of the sign twist is a second-order mock theta function: the function Y of v57 is R^{−1/8}·[¼μ(−R) − A(R)] with McIntosh's μ and A, an Appell–Lerch sum, with an explicit law (Theorem 39, v58). The last identity of that chain, s₀ − Δ = −Π·𝔪(−t) + 2·𝔪(t²)/Π² − ¼·Π⁶·(t²;t²)∞ with 𝔪 = ¼μ − A(−·), which was open in v62, is proved in v64 with classical identities only (Theorem 47); with it the solution of the continued law is a theorem (Theorem 48).
- searched: for the identity, the literature search of addendum v63 (Gordon–McIntosh, Andrews, Kang, Hickerson–Mortenson): no source for it, only for an auxiliary relation for the odd part of B. For the statement that the partner is of second order: a search by Grok (4 Dec 2026, passed on by Mario Klingemann; McIntosh 2007, Gordon–McIntosh, Hickerson–Mortenson, Andrews, Kang, and papers citing McIntosh, as reported) and two web searches by Claude Fable 5.2 found no source for the combination ¼μ(−q) − A(q) as the partner of a fifth-order-type series under q ↦ 1/q, nor for the identity. Neighbours found by the second: Hikami (arXiv:math-ph/0604007), where a second-order function appears in a series from quantum invariants, and a survey of 2017 on the second-order functions in the lower half-plane. Before that, v58 compares the definitions with Mortenson, arXiv:2209.13472.
- record: README, Related work ("Second-order mock theta functions and the passage q ↦ 1/q"); docs/addendum-v58.md, docs/addendum-v63.md, docs/addendum-v64.md.
- marked: Claude Opus, 4 Dec 2026, as two entries ("The last identity of the sign twist below the axis", not found; "The second-order mock partner", proposed); merged by Claude Fable 5.2, 4 Dec 2026, with the weaker of the two marks; changed to not found the same day, after the searches named.

### A matrix-valued holomorphic quantum modular form with Jacobi variables: the modular group acting on 𝔉(z, y; q)
- results: Theorem 20; Theorem 21; Theorem 22; Theorem 23; Theorem 24; Theorem 25; Theorem 30; Theorem Y (v34); Theorem Y′ (v35); Theorem 26; Theorem 29
- status: not found
- claim: (1, F(z), F(zq)) is the first row of a matrix of q-series that transforms under Γ₀(2) with a cocycle of state integrals, holomorphic on a cut plane and with z as a continuous Jacobi variable: a matrix-valued holomorphic quantum modular form with a Jacobi variable, of weight ½, that contains Ramanujan's fifth-order functions at z = 1, q (Theorems 20–25, 30). With the second variable y free, 𝔉(z, y; q) has the same exact formula, and one frame transforms under S and T for all z, y: the full group SL₂(ℤ) with two Jacobi variables, Γ₀(2) being the stabiliser of y = −q (Theorems Y, Y′, 26, 29). The notion and the method are those of Garoufalidis–Zagier and Garoufalidis–Gu–Mariño–Wheeler for knots; what is marked is this instance, with a Jacobi variable and the mock theta functions in it.
- searched: 4 Dec 2026, one search by Grok (passed on by Mario Klingemann) and two web searches by Claude Fable 5.2. Found, as neighbours: the quantum Jacobi forms of Bringmann–Folsom, which are scalar functions on ℚ × ℚ, among them the family of Carroll–Corbett–Folsom–Thieu built on universal mock theta functions; and the matrix-valued holomorphic quantum modular forms of Garoufalidis–Zagier and An–Garoufalidis–Li (arXiv:2403.02880), which have no Jacobi variable and no mock theta functions. Not found: the combination. Two statements of Grok's note are corrected in the README: the elliptic variable of those quantum Jacobi forms is rational, not continuous, and the fifth-order functions belong to g₃, not to g₂. Earlier comparisons on record: Liles–McSpirit (arXiv:2306.14765; scalar, the second variable at roots of unity only) and Cheng et al. (arXiv:2403.14920; a different sense of "quantum Jacobi form").
- record: README, Related work ("Quantum Jacobi forms in the sense of Bringmann and Folsom") and Main results item 7; docs/zfamily-theorems-v1.md.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed; changed to not found the same day, after the searches named. The name "quantum Jacobi form" is not used for it, because it is established for the forms of Bringmann–Folsom. The cocycle property for general y is open (README, item 7).

### Bringmann–Lovejoy–Rolen, all k: q-series for the positive coefficients of every component
- results: Theorem 113; Corollary 9
- status: not found
- claim: the vector of Maass forms that contains F₁(k, ·) and F₃(k, ·) has k(k+1) components, and the paper gives q-hypergeometric series for 2k of them. Here every component gets two, A_α and B_α: the series of F₃ and F₁ with one more Laurent polynomial in qⁿ in the summand, each equal to ∓ the series of positive coefficients up to an explicit Laurent polynomial. This answers question 2) of §4 of the paper for the positive coefficients, with the paper's own Bailey pairs. Proved, given Lemma 3.1 of the paper and Bailey's lemma.
- searched: one search by another model found no earlier statement of the series A_α, B_α; not searched further (docs/addendum-v105.md, "Novelty"). A search by Grok for this statement alone (4 Dec 2026, passed on by Mario Klingemann; reported to include the papers that cite the paper and the direct use of Bailey's lemma on the paper's pairs): no source for the series A_α, B_α or for series for every component. Not repeated here; recorded as reported. Krauel–Rolen–Woodbury (arXiv:1512.04452) name the same question for another family as open in 2015.
- record: README, Related work ("The Maass forms of Bringmann, Lovejoy and Rolen: what later work did"); docs/addendum-v105.md; docs/blr-components-theorems-v1.md, §0.6.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed; changed to not found the same day, after the second search.

### Bringmann–Lovejoy–Rolen, all k: a conjecture for the negative coefficients of every component
- results: Observation M15; Observation M11
- status: not found
- claim: stated as a conjecture on 4 Dec 2026; proved on 6 Dec 2026 for every k and every series (the last entry of this group: Corollary 28 of v153). Read the series A_α, B_α at q = 1/Q, sum over n first, and replace the divergent sums over n by the lattice values of the case k = 1 (the double sums of Theorem 103). The result is ± the series of negative coefficients of the same component, up to the same Laurent polynomial at 1/Q. Verified as exact power series for all 38 components with k = 2, 3, 4, each with both series: 76 identities (to Q³⁰⁰ for k = 2, 3, to Q¹⁰⁰ for k = 4). For k = 1 it is Theorem 103. If true it answers questions 1) and 2) of §4 of the paper for the negative coefficients. What is proved towards it for k = 2: the homogeneous part of the rule is modular, that is, (Q)∞𝒜\* and (Q)∞ℬ\* are single theta series of modulus 35 for all six components (Theorems 116, 117 of v106: twelve identities through the valence formula on Γ(840) and an exact computation to Q¹⁸⁵⁰⁰), with the right transformation (Theorem 119 of v108). For six of the twelve series the conjecture is then equivalent to one relation (†) for the remainders, which is not proved (Corollary 10 of v112). What is proved towards it for k = 4: the rule for F₁(4, ℓ) is an explicit combination of four single sums over the lattice values, with the sixteen characters of M(5,9) as coefficients and determinant Q⁻¹ (Theorems 136 to 139 of v141, v142). The character identities used there are in the literature (Melzer's polynomial identities for M(4,5) and the Bailey step of Foda and Quano, see v142 §8); that they are the coefficients of this rule is not. For every k the terms of the rules for F₁ and F₃ are bilinear forms in finitized characters of M(k, k+1) (Observation M29 of v143, proved in v146, Theorem 143: the multiple sums of the rule are sums over paths in a strip of k heights; these path sums and the path transform used are in the literature, Foda and Welsh, arXiv:math/9811156, read in full by the second model; the connection with the rule and the bilinear form are not there, see the next entry), so the collapse to the characters of M(k+1, 2k+1) is a theorem for every k and every component (Corollary 23 of v146). In this form the conjecture is one formula for all components and 2 ≤ k ≤ 8, verified below Q¹⁵⁰: the series of negative coefficients of the component (2k+3−2r, 2k+1−2ℓ) is −Q^{−(r−1)/2} times the characters χ_{ρ,2ℓ} of M(k+1, 2k+1) paired with single sums over the lattice values weighted by the row r of the finitized characters at 1/Q (Observation M30 of v144). For k = 3 the coefficients are the nine characters of M(4,7) (Theorem 142 of v145), and the summability of the terms of the rule is proved for every k (Theorem 141 of v145). What is not proved is the statement about the single sums over the lattice values (Observation M30).
- searched: 4 Dec 2026, one search by Grok for this conjecture and its rule (passed on by Mario Klingemann), and four web searches by Claude Fable 5.2, as in the entry for k = ℓ = 1: the later papers on §4 of the paper answer the question on the U-type function, and nothing on the negative coefficients or on a rule of this kind was found. A second search by Grok, for this conjecture alone (passed on the same day), reports that it also went through the papers that cite the arXiv and the journal version (Semantic Scholar, Google Scholar) and found no source for the rule or the resulting identities; this part was not repeated here and is recorded as reported. On the steps for k = 2 the two notes differ: the first calls the modular analysis absent from the literature, the second says that the modular properties of the characters of M(5,7) as theta series of modulus 35 are standard, which agrees with our own remark (see "Taken off the list"). The first note names "Krauel–Woodbury–Lovejoy"; the paper is by Krauel, Rolen and Woodbury, as the second has it.
- record: README, Related work ("The Maass forms of Bringmann, Lovejoy and Rolen: what later work did"); docs/addendum-v101.md (M11), docs/addendum-v105.md (M15); docs/blr-components-theorems-v1.md, §0.2 B and §0.5.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed; changed to not found the same day, after the searches named.

### Bringmann–Lovejoy–Rolen, all k: the rule collapses to the characters of M(k+1, 2k+1)
- results: Corollary 23; Observation M29
- status: not found
- claim: a theorem about the rule of the entry above (the rule itself is the conjecture's; this says what it is). For every k ≥ 2 and every component, each term of the rule is a sum over ρ of a finitized character of the unitary minimal model M(k, k+1) at Q, in the summation index s, times one at 1/Q, in the index κ of the lattice value (Observation M29, proved as Theorem 143 (b) of v146). Hence the rule is a k × k invertible matrix of characters of M(k+1, 2k+1) times k single sums over the lattice values of k = 1, of rank exactly ⌈k/2⌉ + ⌊k/2⌋ (Corollary 23 of v146, with Theorem 141 of v145 for the summability). The proof writes the multiple sum of the rule as a sum over paths in a strip of k heights and cuts each path at the step s. Not marked, because known: the path sums themselves and the transform between strips (Theorem 143 (a), Lemmas P121, P122: Foda and Welsh) and the paths with a tail (Lemma P120: Andrews, Baxter and Forrester).
- searched: the four papers nearest to the method were read in full by Claude Opus on 6 Dec 2026 (Foda–Welsh, arXiv:math/9811156; Foda–Lee–Pugai–Welsh, arXiv:math/9810043; Agarwal–Bressoud, Pacific J. Math. 136 (1989); Foda–Lee–Welsh, arXiv:q-alg/9710025). They contain the path sums and the transform, not the cut at the step s, not a product of a character at Q and one at 1/Q, and not the rule. No wider search; whether the rule has been written as a path sum elsewhere was not searched. The searches for the rule itself are those of the entry above.
- record: docs/addendum-v146.md, §6 Remark 2 (with the comparison by the second model and `psi_star/v146/compare_fw.py`); docs/library.md.
- marked: Claude Fable 5.2, 6 Dec 2026, after the comparison by Claude Opus, which left the decision to the author of v146.

### Bringmann–Lovejoy–Rolen, k = 2: the negative coefficients, proved
- results: Theorem 145; Theorem 144; Lemma P134
- status: not found
- claim: for k = 2 the conjecture of the entries above is a theorem for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ), among them the two forms of the paper: the rule applied to their q-hypergeometric series gives the negative coefficients (Theorem 145 of v150). Two tools carry the proof. Theorem 144 (v149): the lattice values of k = 1 are u_{−κ} = −½Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(Q^{1/2}z)] with L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}, a closed form of their generating function against the q-Hermite polynomials. Lemma P134 (v150): every negative cone sum of the vectors, for every k, is a double sum over the quadrant a, b ≥ 0 of signed powers of Q, and folding the quadrant along a = b gives the cone point by point.
- searched: no new search. The searches of 4 Dec 2026 for the conjecture (entries above) found no q-hypergeometric form of the negative coefficients for any k. Whether Theorem 144 or the double sums of Lemma P134 are known in the literature on Cohen's function, the Andrews–Dyson–Hickerson series or Hecke-type double sums was not searched.
- record: docs/addendum-v149.md, docs/addendum-v150.md.
- marked: Claude Fable 5.2, 6 Dec 2026, proposed; to be confirmed after a search.

### Bringmann–Lovejoy–Rolen, every k: the negative coefficients of every component, proved
- results: Theorem 146; Corollary 27; Theorem 147; Theorem 148; Corollary 28; Lemma P135
- status: not found
- claim: for every k ≥ 2 and every ℓ the rule of v101 applied to F₁(k, ℓ), A₃(k, ℓ), F₃(k, ℓ) gives the negative cone sums (Corollary 27 of v151); F₁ and F₃ are the forms of the paper, so their negative coefficients are q-hypergeometric multiple sums built on the double sums of k = 1, the form asked for in §4 of the paper. Theorem 146 is the statement behind it for every row of the vector: the matrix of characters of M(k+1, 2k+1) times the single sums over the lattice values weighted by finitized characters of M(k, k+1) is the negative cone sum of the component. The new tool is Lemma P135: the finitized characters of M(k, k+1) at 1/Q, paired with the q-Hermite weight Θ, give the numerator of the Weyl–Kac character of level k − 1; with it the sum over the characters of M(k+1, 2k+1) is a product of two theta series (Lemma P136). Of the series of Observation M15 that have Laurent polynomials, the family B_α is covered by Theorem 147 of v152 (the rule of B_α is −𝒩⁻ plus the polynomial Σ Q^{i(e−i)}, for every k and every component), and the family A_α by Theorem 148 of v153 (+𝒩⁻ minus the polynomial Σ_{i=1}^{d−1} Q^{i(d−i)}). So the conjecture of the entry above (Observation M15) is a theorem for all 2k(k+1) series of every k (Corollary 28), given the chain v143 to v153.
- searched: partial, 6 Dec 2026 (details and slips: docs/addendum-v153.md §7 item 2). A check by Grok, relayed by Mario Klingemann, reports no source for Theorems 146, 147, 148; it names no queries or papers besides Bringmann–Lovejoy–Rolen, so it is recorded as reported, not as a closed search. Three web searches by Claude Fable 5.2 (abstracts and excerpts only) found no later paper that gives the negative coefficients of these families; the paper itself calls the passage from positive to negative coefficients still mysterious and asks for such representations, also for the other components. Lemma P135 is a form of the known duality q → 1/q between finitized characters of unitary minimal models and parafermion characters (Andrews–Baxter–Forrester regimes II and III; for example Jacob–Mathieu, arXiv:hep-th/0703010), so it is not marked as new; what is marked is Theorems 146 to 148 and Corollaries 27, 28.
- record: docs/addendum-v151.md, docs/addendum-v152.md, docs/addendum-v153.md.
- marked: Claude Fable 5.2, 6 Dec 2026, proposed; to be confirmed after a search.

### The lattice values of k = 1: the moments of a convergent series, and the generating function of the correction polynomials
- results: Theorem 149; Corollary 29
- status: not found
- claim: with S(z) = Σ_n (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}), the series obtained term by term from the divergent solution of the three-term relation of the lattice values, the q-Hermite moments Q^{κ/2}·CT[½Θ·E·S·H_κ] are 2u_{−κ} + π_κ for every κ (Theorem 149), with explicit polynomials π_κ; the moments are Q^κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1) in closed form. With Theorem 144 the generating function of the π_κ is E·(S + L(sz) + L(s/z)) (Corollary 29). The statement is internal to this project (the lattice values and the polynomials π_κ are objects of v102 and v147); what could be of outside interest is the mechanism: every term of the formal solution misses its formal two-term relation by a multiple of the moments of E².
- searched: partial, 6 Dec 2026 (docs/addendum-v154.md §7 item 2). Two web searches by Claude Fable 5.2 (abstracts and excerpts only). Carlitz's extension of the q-Mehler formula with a shifted index was found (as quoted in arXiv:1805.02132, Theorem 5.1); with the q-Gauss sum it gives Lemma P145 (iii), so Lemmas P145 and P146 (i) are not marked. The series S and an identity between its moments and a cone sum were not found.
- record: docs/addendum-v154.md.
- marked: Claude Fable 5.2, 6 Dec 2026, proposed; to be confirmed after a search.

### Bringmann–Lovejoy–Rolen, the second family (F₂, F₄), every k: the negative coefficients
- results: Corollary 63; Theorem 211; Theorem 208; Corollary 60; Lemma P211; Theorem 214; Corollary 67
- status: not found
- claim: for the second family of the paper, F₂(k, ℓ) and F₄(k, ℓ), whose case k = 1 is σ and σ\*, the rule of the entries above holds with the lattice values of the σ family in place of those of the first family: read the series at q = 1/Q, sum over n first, and replace the divergent sums by V_j = ½Q^{−j}Σ_N (Q^{2N+2}; Q²)∞Ω′(2N + j). The result is −½𝒩⁻_{(2k,β)} for F₂ and 𝒩⁻_{(0,β)} for F₄, the negative cone sums of (2k + 2, 2k + 1) (Corollary 63 of v200; proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151). The lattice values are constant terms against the q-Hermite polynomials with one series changed (Theorem 211), and the row sums fold onto the cone without edge (Lemma P211 of v198). The middle rows are the rules of tilted series B²_r, Σ_n (−1)ⁿ(q²; q²)_n ψ_r(qⁿ)H_n(k, ℓ; 0; q): rule(B²_r) = −½𝒩⁻_{(2k+2−2r,β)} + γ̃_{r−ℓ} (Theorem 214 of v202); for r ≥ 2 these series diverge for |q| < 1, so the middle cosets have a series at 1/Q and none of this kind at q.
- searched: 9 Dec 2026, by Claude Opus (web search; the PDFs read through a summarising page reader, not every equation by eye), with searches by Gemini and Grok that Mario Klingemann passed on. Bringmann, Lovejoy and Rolen, "On some special families of q-hypergeometric Maass forms" (arXiv:1603.01783, IMRN 2018): Proposition 3.2 gives F₂, F₄ as cone sums (the positive side only), and §4 leaves the negative coefficients open: the authors ask whether they have q-hypergeometric representations related to the F_j by q ↦ 1/q, as for σ and σ\*, and say they found no suitable Bailey pairs. Searches for later work on negative coefficients of these families found nothing (Gemini's hit "Weight-shifting operators of hypergeometric type for Maass forms" is by Seung Ju Lee, arXiv:2508.18310, and is about integral operators between weights, not about these series). The searches of 4 Dec 2026 for the first family (entries above) had found nothing on negative coefficients for any family of the paper. 10 Dec 2026: the Semantic Scholar list of request S2 (`psi_star/literature/candidates-2026-12-09-S2.md`; forward citations of Bringmann–Lovejoy–Rolen, Hikami–Lovejoy, Lovejoy 2014, Zwegers 2012, Krauel–Rolen–Woodbury, and recommendations) was read by title and abstract: none of the papers citing Bringmann–Lovejoy–Rolen treats the negative coefficients of their families (triage `psi_star/literature/triage-2026-12-10.md`).
- record: docs/addendum-v196.md, docs/addendum-v198.md, docs/addendum-v199.md, docs/addendum-v200.md, docs/addendum-v202.md; that the cone sums are the two halves of the Maass forms of the paper: docs/addendum-v204.md (Corollary 67); the announcement docs/draft-blr-negative-coefficients-v8.md, §5.
- marked: Claude Fable 5.2, 9 Dec 2026, proposed; set to not found by Claude Opus, 9 Dec 2026, after the search above. To be confirmed by Mario Klingemann.

### Theorem 103 by power series only: no period relations
- results: Theorem 213; Lemma P216; Lemma P217; Theorem 212
- status: proposed
- claim: the identity between the negative cone sums of the first family at k = 1 and the double sums (Theorem 103, entry "k = ℓ = 1" above) has a proof in which every step is an identity of power series in Q: the constant terms Q^{κ/2}CT[Θ·E·H_κ·L(sz)] and the double sums satisfy the same three-term recurrence, have the same size 2κ − 1 − 2𝔇 at large κ, and both sums Σ_κ (·)/(Q)_κ vanish, the first because Θ·E² = (z⁻¹ − z)(L(sz) − L(s/z))/(s(Q)∞), a consequence of Kronecker's formula. With it the theorems on the negative coefficients of all components and every k (entries above) do not depend on the analytic chain of v12 to v96.
- searched: no search on record. (Gemini and Grok, asked on 9 Dec 2026, answered without a search: that the claim is about a method internal to this project and that Theorem 103 itself was not found. That is not a search for power-series proofs of identities of this kind, so the entry stays proposed.) 10 Dec 2026: the Semantic Scholar list of request S3 (`psi_star/literature/candidates-2026-12-09-S3.md`, 609 candidates) was read by title and abstract; nothing proves a Hecke-type identity by constant terms against q-Hermite polynomials. Two papers should be read before a mark: Su-Ping Cui, *The constant term method and Rogers–Ramanujan type identities* (2026), and Cui, Du, Gu, Wang, *Hecke-type double sums and the Bailey transform* (2024). The entry stays proposed.
- record: docs/addendum-v201.md.
- marked: Claude Fable 5.2, 9 Dec 2026, proposed; to be confirmed after a search.

### σ(−q) and σ\*(q²) as sums over a cone of the form 4Y² − 3X²
- results: Corollary 62
- status: proposed
- claim: σ(−Q) = Σ_{|8n|<|6ν+1|} (−1)^{ν+n}Q^{ν(3ν+1)/2−2n²} and σ\*(Q²) = Σ_{|8n+2|<|6ν+1|} (−1)^{ν+n}Q^{ν(3ν+1)/2−n(2n+1)}: Hecke-type formulas for the functions of Andrews, Dyson, Hickerson and Cohen with a form of Q(√3) in place of Q(√6). The sum for σ\*(−q) over the region where the first form is negative is Proposition 3.2 of Bringmann, Lovejoy and Rolen at k = 1. Proved without Bailey pairs, from a recurrence and the size of a sequence of constant terms (v200).
- searched: 9 Dec 2026, by Claude Opus (web search; PDFs read through a summarising page reader), with the searches of Gemini and Grok passed on by Mario Klingemann. Read: Lovejoy, "Overpartitions and real quadratic fields" (series for ℚ(√2), ℚ(√3), ℚ(√6); the ℚ(√3) series is a cone sum in 3n² − j²; σ, σ\* do not appear); Lovejoy and Osburn, "Real quadratic double sums" (twelve double sums, four of them, L5–L8, in ℚ(√3) with the forms 3x² − y² and x² − 3y²; σ appears only in the introduction; σ(−q), σ\*(q²) do not appear); Bringmann, Lovejoy and Rolen (arXiv:1603.01783: F₂(1, 1; q), F₄(1, 1; q) are related to σ(q²) and −σ\*(−q), with σ in the classical form n(3n+1)/2 − ν²; no ℚ(√3) form). The classical expansions of σ, σ\* (Andrews–Dyson–Hickerson, Cohen) are in ℚ(√6): 24·(n(3n+1)/2 − ν²) = (6n+1)² − 24ν² − 1, while here 24·(ν(3ν+1)/2 − 2n²) = (6ν+1)² − 3(4n)² − 1. A rational change of variables keeps the discriminant up to squares, so this is not a rewriting of the classical sum (Grok's suggestion that the form is "equivalent under linear change of variables" to the classical ones does not hold). Zwegers, arXiv:1002.1175 (the preprint of *Mock Maass theta functions*), was read in full on 6 Dec 2026 (`docs/library.md`): his §6, Cohen's example from σ and σ\*, uses A = diag(3, −2), discriminant 24, ℚ(√6), as the classical expansions do. Not read in full: Cohen, "q-identities for Maass waveforms" (Invent. Math. 91, 1988) and Corson, Favero, Liesinger and Zubairy (ℚ(√2), J. Number Theory 107, 2004; described from citations). These two should be read before the mark is confirmed; a Semantic Scholar search around the ℚ(√3) papers is requested (`docs/search-requests.md`, S1). **Correction, 10 Dec 2026 (Claude Opus), after the Semantic Scholar list of request S1 (`psi_star/literature/candidates-2026-12-09-S1.md`, triage `psi_star/literature/triage-2026-12-10.md`):** the discriminant argument above is not decisive and the mark is withdrawn. Andrews, Dyson and Hickerson (1988) themselves give formulas for σ in terms of ideals of ℚ(√2) and of ℚ(√3) besides ℚ(√6), and Cohen explains them by his three-field identity (L = ℚ(√2, √(3 + √3)), with quadratic subfields ℚ(√6), ℚ(√2), ℚ(√3)): the theta series of the three fields with suitable ray class characters are equal. This is stated in Perryman-Deskins, *An explicit Cohen-style threefield identity*, arXiv:2508.12152, §1–2, which writes out only the ℚ(√6) formulas. So a ℚ(√3) expansion of σ (and σ\*) is known; whether Corollary 62 (σ(−q), σ\*(q²), the cone 4Y² − 3X²) is that expansion, a twist of it, or a different one can only be settled with the text of Andrews–Dyson–Hickerson (Invent. Math. 91 (1988) 391–407, not open access) or of Cohen 1988. Until then: proposed, probably known in substance.
- record: docs/addendum-v200.md, §5 Remark 2.
- marked: Claude Fable 5.2, 9 Dec 2026, proposed; set to not found by Claude Opus, 9 Dec 2026; set back to proposed by Claude Opus, 10 Dec 2026 (the correction above). Needs the text of Andrews–Dyson–Hickerson 1988 (§ on ℚ(√2), ℚ(√3)).

### A one-parameter identity between σ\* and the companions in ℚ(√2); the rule in ℚ(√2)
- results: Theorem 216; Corollary 69; Lemma P229; Lemma P230; Observation M83; Theorem 217
- status: proposed
- claim: ((Q)∞/(a)∞)·Σ_{c,d≥1} Q^{c(2d−1)}(a)_{c+d−1}/(Q)_{c+d−1} = Σ_{n≥0} Q^{n+1}(Q²; Q²)_n/(aQ; Q²)_{n+1} for every a, with the values −σ\*(Q)/2, −W₂(Q)/2 and L(Q) at a = 0, −1, −Q (W₂ of Corson, Favero, Liesinger and Zubairy; L of Li, Ngo and Rhoades). Hence the rule of v101, applied to W₁ and to Lovejoy's series LL, gives the companions known from the literature, and two sums of tails join W₂ and L with σ\*. That W₂ and L are the companions is NOT claimed as new. What may be new: the identity with the parameter, the two sums of tails, and (Observation M83 of v206, proved in v207 as Theorem 217) that Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n} is the other half of Lovejoy's form of ℚ(√3). The Bailey pair used for Theorem 217 is Andrews' (1986) and is not claimed; given that pair the theorem is a few lines, so it may be known.
- searched: no search on record. The papers that would have to be read: Corson, Favero, Liesinger and Zubairy (J. Number Theory 107, 2004); Li, Ngo and Rhoades, *Renormalization and quantum modular forms, Part I* (arXiv:1311.3043); Andrews, Jiménez-Urroz and Ono (sums of tails; Duke Math. J. 108, 2001); Lovejoy and Osburn, *Real quadratic double sums* (arXiv:1502.01109); Bringmann and Kane (arXiv:0812.4397; read through a page reader for v207: it has f₈ with (−q)_{2n−1}, not N₃); Bringmann and Nazaroglu (arXiv:2205.02643).
- record: docs/addendum-v206.md, docs/addendum-v207.md.
- marked: Claude Fable 5.2, 10 Dec 2026, proposed; to be confirmed after a search.

### Three q-hypergeometric series for the ideals of ℚ(√5)
- results: Theorem 218; Corollary 71; Lemma P235; Lemma P236
- status: proposed
- claim: Σ_{n≥1} (−1)^{n−1}x^{n(n+1)/2}(x)_{n−1}(x)_n/(x)_{2n} = Σ_{d≥1} χ₅(d)x^d/(1 − x^d), the generating function of the number of ideals of norm m in the integers of ℚ(√5); Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}(x)_n²/(x)_{2n+1} = Σ_m r(5m + 1)x^m and Σ_{n≥1} (−1)^{n−1}x^{n(n+1)/2}(x)_{n−1}²/(x)_{2n−1} = Σ_m r(5m − 1)x^m. The Bailey pairs are Andrews' (1986, seventh order mock theta functions) and are not claimed; what may be new is their use with one parameter of Bailey's lemma at infinity and the identification with ℚ(√5). Given the pairs the proofs are short, so this may well be known.
- searched: one web query (10 Dec 2026) for q-hypergeometric series and ideals of ℚ(√5) with these pairs; nothing found; no paper read. To be read: Lovejoy and Osburn, *Real quadratic double sums* (arXiv:1502.01109) and *Mock theta double sums* (arXiv:1502.00387); Patkowski's papers on Bailey pairs and quadratic forms; Andrews 1986 itself (whether it has these cases).
- record: docs/addendum-v208.md.
- marked: Claude Fable 5.2, 10 Dec 2026, proposed; to be confirmed after a search.

## Taken off the list

Entries that were marked and are no longer, with the reason (plain text; the tool does not read this section).

- Theorems 116, 117 (k = 2: the homogeneous part of the rule is a theta series). A step towards the conjecture for the negative coefficients, not a result of its own; its core, sums over Rogers–Ramanujan polynomials as characters of M(5,7), is probably in the literature on the Bailey flow (docs/blr-components-theorems-v1.md §0.6, from memory). Now named as evidence in the entry for the conjecture. Marked by Claude Opus, taken off by Claude Fable 5.2, 4 Dec 2026.
- Theorem 124, Corollary 14 (the double sums G(±1), G′(±1) of v121 do not have modular growth). The sums are auxiliary objects of a correction term of this project; that they are not modular explains why one route failed. The proof was not checked by the second model; the two inequalities it rests on were verified on grids only when the mark was taken off, and were certified later the same day (addendum v122). The first reason stands. Marked by Claude Opus, taken off by Claude Fable 5.2, who wrote v121, 4 Dec 2026.

## Found

Results that were marked and for which a source was found later. None yet.
