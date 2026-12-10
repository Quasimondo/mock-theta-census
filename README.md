# mock-theta-census

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24443194.svg)](https://doi.org/10.5281/zenodo.24443194)

A numerical census of Ramanujan-style q-series that led to one q-hypergeometric family,

  **𝔉(z, y; q) = Σₙ≥0 zⁿ q^{n(n+1)/2} (y; q)ₙ**,

which contains Ramanujan's fifth-order mock theta functions ψ₁, ψ₀ (y = −q; z = 1, q), φ₀, φ₁ (y = −q^{1/2}; z = q^{∓1/2}) and the sign twists ψ₁\*, ψ₀\* (y = −q; z = −1, −q), each up to a power of q. The family has an exact formula in terms of state integrals of Faddeev's quantum dilogarithm. Its 3 × 3 frame of q-series transforms under the full modular group with those state integrals as cocycle.

**Main findings** (each with its status; the details, with references, are under [Main results](docs/main-results.md)):

- **An exact formula for every member (proved).** Each member is a state integral plus state integrals times the same family at the dual point (Theorems Z, Y, Y′). Its growth at roots of unity is the volume of an ideal tetrahedron with shape W² + W = 1/z, and the tetrahedron flattens exactly at Ramanujan's point z = 1 (Theorems 13–15′). *Item 7.*
- **A matrix-valued quantum modular form with Jacobi variables, under SL₂(ℤ) (proved).** The frame transforms under S and T for all z, y (Theorems 26, 29). For y = −q it is a matrix-valued holomorphic quantum modular form of weight ½ on Γ₀(2) with z as a Jacobi variable, with an exact domain and a natural boundary (Theorems 20–25, 30). *Item 7.*
- **The classical laws as special cases (proved, given classical identities).** At the classical points the formula becomes the transformation laws of the fifth-order mock theta functions. Their Mordell integrals are also state integrals (Theorems 16, 17, 28). *Item 7.*
- **Mock becomes false across the real axis (proved, given the classical laws of Theorems 17, 28; v38, v51–v53).** The same kernel integrals continue below the axis. There the law has one solution, a pair of false theta functions of the Poincaré sphere. The reason (v51): the kernel integrals are the period integral of one weight-3/2 theta pair; it is the shadow of (φ₀, φ₁) above the axis, and its Eichler integral is the false theta pair below. For ψ₀, ψ₁ the kernel integral below the axis is a period integral on its second sheet (v52). The other sides of all ten fifth-order functions are multiples of the two false theta functions of the Poincaré sphere (table in v53), in the sense of Proposition P7 there (linear in the shadow, zero on modular forms); a unique continuation of the law is proved only for (χ₀, χ₁). In the stricter sense of Adams–Costin–Dunne–Gukov–Öner (arXiv:2505.14441, §5.4), only χ₀, χ₁ cross the boundary and f₀, f₁, ψ₀, ψ₁ do not; the idea itself is theirs and Costin–Dunne–Saraeb's. So the state integrals realise the mock ↔ false correspondence of q → 1/q. For the sign twist at y = −q^{1/2} the law is half free and half rigid on each side, so there the other side is not a single function (v39–v41). *Item 7.*
- **One single sum for the whole family (proved; not new in substance).** Theorem 32 writes every member through one Nahm-type sum and its partial sums. It is the companion of an identity on page 27 of Ramanujan's Lost Notebook, as stated by Dixit–Kumar (arXiv:2411.06412). Whether the companion itself is in print is open. *Item 7.*
- **A Maass form in the family, and its negative coefficients (proved through a chain of results of these notes and Zwegers' theorem; v85, v92–v96; spot-checked by the second model without the integrals: the identities exactly, the vector law U(−1/τ) = N·U(τ) from the series, the continuation of the period function; stress-tested in round 11 with the integrals and by reading: nothing violated, no gap found).** The member y = q at z = −1, −q is the pair F₁(1,1;q), F₃(1,1;q) of Bringmann, Lovejoy and Rolen, the positive halves of two Maass forms of eigenvalue ¼. The two forms are one vector-valued form for SL₂(ℤ) with the matrix of the Rogers–Ramanujan functions (Theorem 98). Their negative coefficients, for which that paper asks for a q-hypergeometric form, are double sums: −½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1} and a companion (Theorem 103; exact below Q⁶⁰⁰⁰ independently of the proof). At every root of unity the two halves have the same asymptotic expansion to all orders (Theorems 104, 106; v97, v98). For every k their forms for F₁(k, ℓ), F₃(k, ℓ) lie in one vector of k(k+1) Maass forms with an explicit matrix, and the relation between the two halves at the roots of unity holds for all k, ℓ (v99). For k = 2, …, 5 the negative coefficients are found as multiple sums built on the double sums of k = 1 (v101, v102; exact to Q⁶⁰⁰ for k = 2, 3 and to Q³⁰⁰ for k = 4, 5; proved for k = 2 in v150, Theorem 145, no proof for k ≥ 3). Every component of that vector, not only those of F₁ and F₃, has two q-hypergeometric series for its positive half (Theorem 113 of v105, proved from the Bailey pairs of their paper), and the same rule gives the negative halves of all components (v105; exact to Q³⁰⁰ for k = 2, 3 and to Q¹⁰⁰ for k = 4; proved in v150 for six of the twelve series of k = 2, no proof otherwise). For k = 1 they are a contour integral of a theta quotient divided by (t;Q)∞, whose residues are the terms of the series of Bringmann, Lovejoy and Rolen at 1/q (v102). The proof compares the period function of the Maass forms (Lewis–Zagier) with the state integrals of the family. *Item 7.*
- **A new term in a published asymptotic (derivation, verified against exact counts).** The number OE(n) of odd-even partitions of Andrews has, after Jang's main term, a parity term (−1)ⁿ·W(n) of size n^{−3/4}e^{√(Cl₂n)}, with Cl₂ the volume of the regular ideal tetrahedron. At n = 6000 it matches what is left of the exact count to 16 digits. A second conjecture, for the theta-weighted sums Σⱼ(−1)ʲOE(n − j²), is led by an oscillation of the same exponential rate √(Cl₂n) (v47). Beyond that, a sum over all roots of unity with dual terms reproduces OE(40 000), a 118-digit number, to a relative error of 6·10⁻¹¹⁶ (v48; it is an approximation, not exact by rounding, v49). *Item 11, and the note [`docs/odd-even-partitions-note-v4.md`](docs/odd-even-partitions-note-v4.md).*

**Status.** All proofs were written by an AI model (Claude Fable 5.2). Each addendum through v202, except v2, v26, v27 (the last two are answers to stress tests), v80, v86–v88 was rechecked (from v80 on mainly the parts without integrals) numerically by a second model (Claude Opus 5.5) with separate code (spot checks from v37 on). The addenda through v86, and v93–v96 with the chain of results under their proof, were attacked in adversarial stress tests (rounds 1 to 12), and round 13 attacked, in four parts, the k = 2 chain (v104–v108), the end of the chain of Corollary 14 (v121, v122), Theorem 108 of v99, and the proofs for k = 4 (v137–v140) with part of k = 3 (v131–v133); round 14 the blocks under Corollary 14 (Theorems 120, 122, 123, Corollaries 12, 13, Lemmas P90, P99), the two halves at roots of unity (Theorems 104, 106, 109, Corollary 6 for k = 2, 3), Theorem 136 with Observation M28 (v141), and Lemma P106 of v130; round 16a (6 Dec) what rounds 13 to 15 had left out for k = 1 (v89–v92, v98, v102: Theorems 90, 91, 93, 95, 96, 107, 110 (b), (c), Lemma P69, Corollary 5 (a)); round 16b (6 Dec) the analytic side of k = 2 (v110–v121: Theorem 121 at arg x = 1.7° and 1°, Theorem 120 there, (C₁)–(C₃), Lemmas P92–P96, P98, P100, Observations M19–M22); round 16c (6 Dec) the algebraic side for k = 2, 3, 4 (Observation M15 exactly at k = 3 to Q⁶⁰⁰, k = 4 to Q⁴⁰⁰, k = 5 to Q¹⁵⁰; Theorems 129, 130, Lemma P82, v142 §6, one new test each of Theorems 112, 114, 115, 118 and Lemma P88); round 16d (6 Dec) the old analytic leftovers (Theorem 33 at −2 − 0.05i, Lemma P5 (ii) at −2 − 0.1i and −0.5 − 0.01i, 𝔱 on the radius, (B1) of v12 and Lemma P50 of v83 read and tested at new points); in all four, nothing violated and no gap in the proofs read. What the rounds left out is listed under "Not yet stress-tested" in [`docs/stress-tests.md`](docs/stress-tests.md). No proved claim was violated; in round 5 one numerical claim of v48 about the counts failed and was withdrawn in v49. The status of every single statement is in [`docs/status-table-v1.md`](docs/status-table-v1.md), which is generated from the addenda. No mathematician has refereed any of it. As far as we could find, the family as a whole, its exact formula, its frame under SL₂(ℤ), the volume rule, and the passage from the sign twist (z = −1) to Ramanujan's functions (z = 1) are not in the literature. **We'd be glad to hear if they are.**

**Where to start.**

| To read | Document |
|---|---|
| The theorems on the family, in logical order, with one statement of the results, a map of the proofs and where a referee should look | [`docs/zfamily-theorems-v1.md`](docs/zfamily-theorems-v1.md) |
| The case z = −1 in full (ψ₁\*, ψ₀\*: exact formulas, Borel summability, laws at roots of unity), and the shared tools | [`docs/psi-star-theorems-v1.md`](docs/psi-star-theorems-v1.md) |
| The Maass forms of Bringmann, Lovejoy and Rolen: two q-series for every component (proved), a conjecture for the negative coefficients (76 identities verified), proved for every k and every component (Corollary 28: Theorems 146, 147, 148; k = 2 also Theorem 145) | [`docs/blr-components-theorems-v1.md`](docs/blr-components-theorems-v1.md) |
| The 24 double sums of the rank-2 census without saddle volume: four classes reduced to the third- and fifth-order mock theta functions at the roots of unity where they grow, with proved exponents and leading constants | [`docs/census2-classes-theorems-v1.md`](docs/census2-classes-theorems-v1.md) |
| The partition result, for outside readers | [`docs/odd-even-partitions-note-v4.md`](docs/odd-even-partitions-note-v4.md) |
| Draft of a research announcement: the negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen (source with LaTeX formulas: [`docs/draft-blr-negative-coefficients-v8.md`](docs/draft-blr-negative-coefficients-v8.md); the page is built by `tools/draft_html.py`, which typesets the formulas with KaTeX at build time; [PDF](docs/draft-blr-negative-coefficients-v8.pdf); v8 of 10 Dec 2026 adds the second family F₂, F₄) | [draft-blr-negative-coefficients-v8.html](https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v8.html) |
| Draft of a research announcement of the three conjectures on the odd-even partitions (source [`docs/draft-odd-even-partitions-v2.md`](docs/draft-odd-even-partitions-v2.md), from the note v4; [PDF](docs/draft-odd-even-partitions-v2.pdf)) | [draft-odd-even-partitions-v2.html](https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v2.html) |
| Draft of a research announcement for the family 𝔉(z, y; q): exact formula, volume rule, the classical laws at z = 1, the modular group (source [`docs/draft-zfamily-v3.md`](docs/draft-zfamily-v3.md); [PDF](docs/draft-zfamily-v3.pdf)) | [draft-zfamily-v3.html](https://quasimondo.github.io/mock-theta-census/draft-zfamily-v3.html) |
| How it relates to other work (GGMW; dual false theta functions; 3d modularity; odd-even partitions and the Lost Notebook) | [Related work](docs/related-work.md), [`docs/related-ggmw.md`](docs/related-ggmw.md), [`docs/related-dual-false-theta.md`](docs/related-dual-false-theta.md), [`docs/related-arithmetic.md`](docs/related-arithmetic.md) |
| Pitfalls of the second instance when checking: the slips in its own check scripts (truncation, offsets, precision, embeddings, conventions, tools), each with the rule that avoids it, and a checklist to read before a new check | [`docs/checking-pitfalls.md`](docs/checking-pitfalls.md) |
| Errors we believe we found in other papers (nine so far: misprints, two slips in recent preprints, two unsettled), with the checks | [`docs/errata.md`](docs/errata.md) |
| Formulas to copy (LaTeX, Unicode, plain text, Mathematica) | [`docs/formulas.md`](docs/formulas.md) |
| Interactive pages: the explorer, the classifier and the map of results | [quasimondo.github.io/mock-theta-census](https://quasimondo.github.io/mock-theta-census/) ([Explorer](https://quasimondo.github.io/mock-theta-census/explorer-v4.html), [Fingerprints](https://quasimondo.github.io/mock-theta-census/fingerprints-v3.html), [Results map](https://quasimondo.github.io/mock-theta-census/results-v12.html)) |
| The status of every statement: its label, its declared inputs, later changes, the check status of its addendum, and whether it is formalised in Lean (with links to the Lean declaration and to the review in `docs/lean-review.md`). Generated from the addenda by `psi_star/theorems/status_table.py`; this is the one place to look up a status | [`docs/status-table-v1.md`](docs/status-table-v1.md) |
| Every step as it happened: the addenda v2–v207, each with scripts (v94 and v112 have none) and (through v108, except v2, v26, v27, v80, v86–v88) a check note | [`docs/`](docs/), `psi_star/vN/` |

**How we got here.**
1. A growth test at 19 roots of unity classifies q-series (item 1). The census of 8,869 single sums (item 2) found 25 mock theta functions, all identified, and among the bounded ones the sign twists ψ₁\*, ψ₀\* of Ramanujan's ψ₁, ψ₀.
2. Working out what they are gave identities, quantum modular laws with the tetrahedron volume, and exact state-integral formulas with Borel summability (items 3–6).
3. That led to the family F(z) = 𝔉(z, −q; q), from ψ₁\* at z = −1 to ψ₁ at z = 1 (item 7). Then to the matrix of state integrals, the second variable y, the full modular group and the crossing of the real axis (the later bullets of item 7). The partition result (item 11) came from the sign twist at y = −q^{1/2}.
4. Two other findings along the way: the same sign twist gives bounded companions of other mock theta functions (item 8), and a census of 6,327 double sums found one mock-theta-like double sum D = θ₄·f + 4R (item 9).

**Status labels.** Every item or bullet under Main results carries one of four labels: **proved** (a complete argument is written in the cited addendum), **proved in part** (the label says which part), **numerical** (verified, usually to 15–50 digits) or **heuristic** (a derivation or fit not verified to that standard). "Exact to qᴺ" is a series check that accompanies a proof, not a status. From addendum v3 on, the addenda were written by Claude Fable 5.2, and each one through v48 was rechecked independently by Claude Opus 5.5 with separate code (the `check_*.py` scripts and the note at the top of each addendum; spot checks from v37 on). The analytic estimates in the proofs were read but not checked line by line, and no mathematician has refereed them yet. Computations used Arb ball arithmetic (python-flint) and mpmath at 30–300 digits, and exact integer arithmetic for series identities.

**Corrections.** When an addendum turns out to be wrong in a statement, a proof step or a value, its text is corrected where it stands; the commit message says what was changed and why, the error is not repeated anywhere, and the earlier wording is in the git history of the file. The same is done when a later addendum overtakes an earlier one (a label that became stale, an open item that was closed): the earlier passage is changed in place and names the later addendum. (Addenda written before 5 Dec 2026 also carry dated remarks at the top for such changes.) So an addendum always shows the current, corrected form, and the consolidated documents built from the addenda do too. The check notes and stress-test reports of the second model are not edited; they describe the text as it was when they were written. (The rule is in `docs/psi-star-handoff.md` §5; on 4 Dec 2026 the older addenda were brought in line with it.)

A running account for a fresh session (one paragraph per addendum, a status table, notation, numerical methods; long) is [`docs/psi-star-handoff.md`](docs/psi-star-handoff.md).

**For referees.**

- **The main document** is [`docs/zfamily-theorems-v1.md`](docs/zfamily-theorems-v1.md). It has the results for the whole family in one notation (§0.0 in brief, §0.2 the statements), the map of the proofs and the places most in need of checking (§0.6).
- **Its parts.** Parts 1–7 are the exact formula, the state integrals, the volume rule and z = 1; Part 8 has remarks and two complements (what kind of object f\* is, v28; the Casoratians, v29). Then come the matrix and Γ₀(2) (Part 9), two Jacobi variables and SL₂(ℤ) (Part 10), the other side of the real axis (Part 11, half of the document, in seven sections 11.1–11.7 from the uniqueness below the axis to the cusp 1), the single sum (Part 12) and the partitions (Part 13).
- **The case z = −1** is in [`docs/psi-star-theorems-v1.md`](docs/psi-star-theorems-v1.md), in the same format.
- **The Maass forms of Bringmann, Lovejoy and Rolen** (addenda v104–v122, v125, v128 and v131–v158, with the definitions of v101 and v103) are in [`docs/blr-components-theorems-v1.md`](docs/blr-components-theorems-v1.md), in the same format: Theorems 111–152 with one chain of dependencies, and the conjecture (Observations M11, M15), which is proved for the series F₁, A₃, F₃ of every k, among them the forms of the paper (Theorem 146 and Corollary 27 of v151; for k = 2 also Theorem 145 of v150), and for every series B_α and A_α with their Laurent polynomials (Theorem 147 of v152, Theorem 148 of v153), so for all 2k(k+1) series of every k (Corollary 28). Its §0.4 lists where to look first. The addenda v85–v103 on the member y = q, which it continues, are not consolidated.
- **The four classes of the rank-2 census without saddle volume** (addenda v159–v163, v165–v172, v175) are in [`docs/census2-classes-theorems-v1.md`](docs/census2-classes-theorems-v1.md), in the same format: the 24 functions at a glance (§0.2), the results in logical order, and Parts 1–9 with the proofs (roots of odd order; the census findings; exact formulas; q = −1; every root of even order with the monodromy and Schur's polynomials; the class with (−q)_m; the class of d1151; its identities and constants in closed form).
- **Questions a strict referee would ask,** with where the project stands on each, which parts are conceded, and a proposed minimal core (the exact layer) for a human check: [`docs/referee-questions-v1.md`](docs/referee-questions-v1.md).
- **Stress tests.** The adversarial rounds 1 to 16d, what each found, and the list of addenda not yet stress-tested: [`docs/stress-tests.md`](docs/stress-tests.md).

## Main results

The full list, with one entry for each addendum, its status label and its independent check, is in **[`docs/main-results.md`](docs/main-results.md)**. Its eleven items:

1. **A classifier, validated on known functions (numerical).**
2. **A census of one formula grammar (numerical).**
3. **Identities for ψ\* (proved, `docs/addendum-v2.md`; exact to q³⁹⁹):**
4. **Values and asymptotics at roots of unity.**
5. **Quantum modularity of ψ\*: the three laws**
6. **Exact formulas and their proof**
7. **The z-family: a bridge to Ramanujan's mock theta functions**
8. **Sign twists: a pattern beyond ψ\* (numerical; identities (III), (IV) proved).**
9. **The double sum d1151, and an identity for it.**
10. **One-parameter families at roots of unity (numerical; the threshold rule is heuristic)**
11. **The number of odd-even partitions: a parity term with the tetrahedron volume (numerical, from a formal derivation without error bounds; one formula proved)**

## Open questions

The open questions are the project's task list, with the leads from the literature: [`docs/open-questions.md`](docs/open-questions.md). Gaps that belong to a single labelled result are marked in [`docs/open-markers.md`](docs/open-markers.md).

## Related work

How the results relate to other work (GGMW, dual false theta functions, 3d modularity, the odd-even partitions and the Lost Notebook), with what we checked in the papers: [`docs/related-work.md`](docs/related-work.md).

The literature searches (`tools/literature_search.py`, lists in `psi_star/literature/`) use the Semantic Scholar Academic Graph API (https://www.semanticscholar.org); R. Kinney et al., *The Semantic Scholar Open Data Platform*, arXiv:2301.10140 (2023).

## Layout

The folders, the scripts of each addendum and the list of all documents: [`docs/repository-guide.md`](docs/repository-guide.md).

## Reproducing

```bash
pip install -r requirements.txt
```

How to rerun the censuses, the checks and the scripts of the addenda: [`docs/reproducing.md`](docs/reproducing.md).

## How this was made

This was an exploratory project by Mario Klingemann, an artist and creative technologist, not a professional mathematician. The computations and much of the code were developed in conversation with AI assistants (Anthropic's Claude Opus 5.5 and Claude Fable 5.2). The addenda from v3 on, including the proofs, were written by Claude Fable 5.2 and rechecked by Claude Opus 5.5 with independent code. Every claim in the documents is backed by a script in this repository. Corrections are very welcome.

## How to cite

Mario Klingemann, *mock-theta-census: a numerical census of Ramanujan-style q-series and the sign-twisted fifth-order functions ψ₀\*, ψ₁\**, Zenodo, 2026. https://doi.org/10.5281/zenodo.24443194 (all versions; each release also has its own version DOI on Zenodo)

GitHub's "Cite this repository" button (from `CITATION.cff`) gives the same reference in BibTeX and APA.

## License

Code: MIT (see `LICENSE`). Data and documents: CC BY 4.0.
