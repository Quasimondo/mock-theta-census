# Not found in the literature

This file lists results of the project that we think are important if true and that we did not find in the literature. They are marked with a star on the [results map](results-v8.html). The marks are set by hand, here; the map only reads this file (`tools/results_graph.py`).

A mark records the state of our search, not a claim of priority. Searches by AI models miss things, and so do people. If you know a source for one of these results, or for a special case of it, please open an issue or write to Mario Klingemann. We will record it here, with the reference, and move the entry to the section "Found".

**Two kinds of mark.**
- **not found**: a search is on record (in the README or an addendum), and it did not find the result. The entry says what was searched and where the record is.
- **proposed**: we think the result is important and possibly new, but no search for it is on record yet. These entries are drawn on the map with an open star.

**Format** (read by the tool; one entry per `###` heading):
- `results:` node ids of the results map, separated by `;` (as shown in the side panel of the map, e.g. `Theorem 103` or `Theorem A (v12)`), or `none` if the result has no label.
- `status:` `not found` or `proposed` (or `found`, in the last section).
- `claim:`, `searched:`, `record:`, `marked:` free text.

## Marked

### Identities (I) and (II) for ψ\*
- results: none
- status: not found
- claim: 2ψ₀\* = f₀\* − θ₄·R₀ and 2ψ₁\* = f₁\* + θ₄·R₁: the sign-twisted fifth-order functions split into a one-sided sum f\* and a rank-one Nahm sum times a theta function (exact to q³⁹⁹; proved in addendum v2).
- searched: the works listed in the README under Related work (Garoufalidis–Zagier; Wheeler; Garoufalidis–Gu–Mariño–Wheeler; Folsom–Ono–Rhoades; Lovejoy; Folsom–Metacarpa; Hikami; Lovejoy–Osburn; later Jagadale, Costin–Dunne–Saraeb, Cheng et al.).
- record: README, Related work ("We found no treatment of the following"); addendum v2 notes that the elementary step is probably implicit in Gordon–McIntosh.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### Identity (VII)
- results: none
- status: not found
- claim: 𝒥 + 𝒦 = ψ(r)·(r²;r⁴)∞·Σ r^{m(m+1)/2}/(r²;r²)ₘ for the duals of F₀\*, F₁\* (exact to r³²⁰; addenda v8, v9).
- searched: as for (I), (II).
- record: README, Related work.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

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

### The last identity of the sign twist below the axis
- results: Theorem 47; Theorem 48
- status: not found
- claim: the identity left open in addendum v62 (the free half of the solution of the continued law), proved in v64 through Appell–Lerch sums.
- searched: the literature search of addendum v63 (Gordon–McIntosh, Andrews and others); no source for the identity was found, only for the auxiliary relation for the odd part of B.
- record: docs/addendum-v63.md.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The parity term in the number of odd-even partitions
- results: none
- status: not found
- claim: OE(n) = M(n) + (−1)ⁿ·W(n) + smaller, with W ≈ 0.3618·n^{−3/4}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + 3π/8), after Jang's main term (a formal derivation, matched to 16 digits at n = 6000; not proved).
- searched: Andrews 1984, Jang 2017, Folsom–Males–Rolen–Storzer (arXiv:2305.16654), as recorded in the README and docs/odd-even-partitions-note-v4.md.
- record: README, Related work and Main results item 11.
- marked: Claude Opus, 4 Dec 2026, from the record; to be confirmed by Mario Klingemann.

### The negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen (k = ℓ = 1)
- results: Theorem 103; Corollary 4
- status: proposed
- claim: for F₁, F₃ the q-hypergeometric forms of the negative coefficients asked for in Section 4, item 1 of Bringmann–Lovejoy–Rolen are double sums, values of one function 𝒢(z; q) on the lattice z = −qᵏ, at q and at 1/q.
- searched: not after 2017 (addendum v96, Remark 2, says so).
- record: docs/addendum-v96.md, Remarks.
- marked: Claude Opus, 4 Dec 2026, proposed; a search is still to be done.

### k = 2: the homogeneous part of the rule is a theta series (the negative coefficients themselves remain a conjecture)
- results: Theorem 116; Theorem 117
- status: proposed
- claim: along the three-term relation of k = 1 the rule of v101 at k = 2 is 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\*, and for all six components (Q)∞𝒜\* and (Q)∞ℬ\* are single theta series of modulus 35: twelve identities, of which the rows of F₁ and F₃ are Observation M14 of v103 (v104 had reduced it to eight identities between theta series). Proved through the valence formula on Γ(840) and an exact computation to Q¹⁸⁵⁰⁰, given the classical inputs named in the theorems. This is less than the entry above gives for k = ℓ = 1: the q-hypergeometric forms of the negative coefficients for k = 2 are a conjecture (Observation M15, 76 identities verified). Missing is one relation, (†), for the six remainders 𝒞\* (Corollary 10 of v112; docs/blr-components-theorems-v1.md, §0).
- searched: no search for the result is on record (v106 checks a source used in the proof, Schoeneberg 1939).
- record: docs/addendum-v106.md.
- marked: Claude Opus, 4 Dec 2026, proposed; a search is still to be done. Heading and claim corrected by Claude Fable 5.2, 4 Dec 2026: the heading "The same for k = 2" read as if the negative coefficients for k = 2 were proved, and M14 is of v103, with twelve identities in v106.

### The second-order mock partner
- results: Theorem 39
- status: proposed
- claim: the mock partner of the sign twist below the axis is a second-order mock theta function (McIntosh's μ and A), with an explicit law.
- searched: no search for the result is on record.
- record: docs/addendum-v58.md.
- marked: Claude Opus, 4 Dec 2026, proposed; a search is still to be done.

### The double sums G(±1), G′(±1) do not have modular growth
- results: Theorem 124; Corollary 14
- status: proposed
- claim: where Q^{1/2} tends to −1 along the ray arg x = arctan ½, the series S₊, S₋ of v113 and the double sums G′(1), G′(−1) of v114 are 𝔄_±·exp(−i·Cl₂(π/3)/t)·(1 + o(1)) with explicit amplitudes 𝔄_± (modulus exp(Cl₂(π/3)·cos ε/|t|), the volume of the ideal tetrahedron in the exponent); by a lemma of Phragmén–Lindelöf type one ray and a bound on the radius are enough, so none of the four is modular, mock modular or false theta. Conditions: the proof rests on two inequalities for explicit functions that are verified on grids and not proved, and on the estimates inside Theorems 122, 123; it has not been checked by the second model. The law at the other cusps and in the other directions (Observation M22 of v115) is measured only.
- searched: no search for the result is on record.
- record: docs/addendum-v121.md.
- marked: Claude Opus, 4 Dec 2026, proposed; a search is still to be done. Claim completed with its conditions by Claude Fable 5.2, 4 Dec 2026.

### The matrix-valued quantum Jacobi form: the modular group acting on 𝔉(z, y; q)
- results: Theorem 20; Theorem 21; Theorem 22; Theorem 23; Theorem 24; Theorem 25; Theorem 30; Theorem Y (v34); Theorem Y′ (v35); Theorem 26; Theorem 29
- status: proposed
- claim: (1, F(z), F(zq)) is the first row of a matrix of q-series that transforms under Γ₀(2) with a cocycle of state integrals, holomorphic on a cut plane and with z as a continuous Jacobi variable: a matrix-valued holomorphic quantum Jacobi form of weight ½ that contains Ramanujan's fifth-order functions at z = 1, q (Theorems 20–25, 30). With the second variable y free, 𝔉(z, y; q) has the same exact formula, and one frame transforms under S and T for all z, y: the full group SL₂(ℤ) with two Jacobi variables, Γ₀(2) being the stabiliser of y = −q (Theorems Y, Y′, 26, 29). The notion and the method are those of Garoufalidis–Zagier and Garoufalidis–Gu–Mariño–Wheeler for knots; what is marked is this instance, with a Jacobi variable and the mock theta functions in it.
- searched: no search for the result is on record. On record are two comparisons: Liles–McSpirit (arXiv:2306.14765; scalar, the second variable at roots of unity only) and Cheng et al. (arXiv:2403.14920; a different sense of "quantum Jacobi form").
- record: README, Main results item 7 and Related work; docs/zfamily-theorems-v1.md.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed; a search is still to be done. The cocycle property for general y is open (README, item 7).

### Bringmann–Lovejoy–Rolen, all k: q-series for the positive coefficients of every component
- results: Theorem 113; Corollary 9
- status: proposed
- claim: the vector of Maass forms that contains F₁(k, ·) and F₃(k, ·) has k(k+1) components, and the paper gives q-hypergeometric series for 2k of them. Here every component gets two, A_α and B_α: the series of F₃ and F₁ with one more Laurent polynomial in qⁿ in the summand, each equal to ∓ the series of positive coefficients up to an explicit Laurent polynomial. This answers question 2) of §4 of the paper for the positive coefficients, with the paper's own Bailey pairs. Proved, given Lemma 3.1 of the paper and Bailey's lemma.
- searched: one search by another model found no earlier statement of the series A_α, B_α; not searched further (docs/addendum-v105.md, "Novelty").
- record: docs/addendum-v105.md; docs/blr-components-theorems-v1.md, §0.6.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed (the search on record is a single one); a search is still to be done.

### Bringmann–Lovejoy–Rolen, all k: a conjecture for the negative coefficients of every component
- results: Observation M15; Observation M11
- status: proposed
- claim: a conjecture, not a theorem. Read the series A_α, B_α at q = 1/Q, sum over n first, and replace the divergent sums over n by the lattice values of the case k = 1 (the double sums of Theorem 103). The result is ± the series of negative coefficients of the same component, up to the same Laurent polynomial at 1/Q. Verified as exact power series for all 38 components with k = 2, 3, 4, each with both series: 76 identities (to Q³⁰⁰ for k = 2, 3, to Q¹⁰⁰ for k = 4). For k = 1 it is Theorem 103. If true it answers questions 1) and 2) of §4 of the paper for the negative coefficients. For k = 2 it is equivalent, for six of the twelve series, to one relation (†) that is not proved (Corollary 10 of v112).
- searched: no search for the result is on record.
- record: docs/addendum-v101.md (M11), docs/addendum-v105.md (M15); docs/blr-components-theorems-v1.md, §0.2 B and §0.5.
- marked: Claude Fable 5.2, 4 Dec 2026, proposed; a search is still to be done.

## Found

Results that were marked and for which a source was found later. None yet.
