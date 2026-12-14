# Release 2.0.0 (14 December 2026)

The first release since 1.5.0 of 27 November 2026, which ended at addendum v18. This one contains addenda v2 to v229. The project is no longer only a census and the two sign-twisted functions ψ₀\*, ψ₁\*; hence the new major version and the new subtitle.

## What is new since 1.5.0

- **The family 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y; q)ₙ** (mainly addenda v19 to v84). It contains Ramanujan's fifth-order mock theta functions ψ₁, ψ₀, φ₀, φ₁ and their sign twists. Proved: an exact formula for every member in state integrals of Faddeev's quantum dilogarithm; growth at roots of unity given by an ideal tetrahedron with shape W² + W = 1/z, flat at z = 1; a 3 × 3 frame that transforms under SL₂(ℤ) with the state integrals as cocycle; the classical fifth-order laws at z = 1 (given classical identities); the continuation below the real axis to false theta functions of the Poincaré homology sphere. Consolidated in `docs/zfamily-theorems-v1.md` and `docs/psi-star-theorems-v1.md`; draft announcement `docs/draft-zfamily-v3.md`.
- **The Maass forms of Bringmann, Lovejoy and Rolen** (mainly v85 to v158 and v195 to v209). q-hypergeometric formulas for the negative coefficients, a question of their paper, for both families and every k; companions of σ-type series in ℚ(√2), ℚ(√3), ℚ(√5). Consolidated in `docs/blr-components-theorems-v1.md`; draft `docs/draft-blr-negative-coefficients-v8.md`.
- **The rank-2 census** (v159 to v188; the saddle-volume asymptotics of v183 to v188 are numerical). The 24 double sums without saddle volume fall into four classes with proved exponents and leading constants; all 916 sign-twist functions settled at every root of unity. `docs/census2-classes-theorems-v1.md`.
- **The odd-even partitions** (mainly v43 to v49, v189 to v192, v210 to v229). A parity term (−1)ⁿW(n) of size n^{−3/4}e^{√(Cl₂·n)} in OE(n) after Jang's main term: Conjecture 1 of the note with both Bessel series cut and error O(e^{0.994√n}); Conjecture 2 with the series cut; the terms of the fourth and sixth roots of unity; expansions of the generating function at the roots of order 3, 4, 6 and a bound on the whole circle; at q = −1 the dual factor law, to all orders and uniformly up to the imaginary axis. Note `docs/odd-even-partitions-note-v4.md`; draft `docs/draft-odd-even-partitions-v2.md`.
- **Lean 4** (`lean/`): 75 statements of the algebraic layer, 58 of them completely; reviewed against the addenda in `docs/lean-review.md`.
- **Infrastructure:** a generated status table of every labelled statement (`docs/status-table-v1.md`), a results map (`docs/results-v12.html` from `docs/results-graph.json`), 22 rounds of stress tests (`docs/stress-tests.md`), a library of the papers read (`docs/library.md`), searches of the literature through Semantic Scholar (`psi_star/literature/`), a list of what we did not find in the literature (`docs/novelty-markers.md`), and a list of misprints we believe we found in other papers (`docs/errata.md`, ten entries).

## What is and is not verified

- All proofs were written by an AI model (Claude Fable 5.2) in sessions directed by Mario Klingemann.
- A second model rechecked each addendum through v229, except v2, v26 and v27, with separate code (Claude Opus 5.5; Gemini Neon (high) for v208). The note at the top of each addendum says what was read and tested. Addenda v209 to v229 were checked on 14 December 2026; no gap was found.
- Adversarial stress tests (rounds 1 to 22) cover the addenda through v86, selected chains, and all of v143 to v208. **Not stress-tested:** v209 to v229 and the others listed in `docs/stress-tests.md`.
- Several proofs of the odd-even strand are computer-assisted (certified ball arithmetic with python-flint); their scripts and complete run logs are in `psi_star/vN/`.
- **No mathematician has refereed any of this.** The search of the literature is partial and nothing here is a claim of priority.

## Known to be in the literature (found late)

- The leading term of the coefficients of Ramanujan's series P is a theorem of Kalita, Kundu, Storzer and Wang (arXiv:2607.01210, July 2026).
- The exact Laplace form of the infinite product (z; q)_∞ and of its quotient by a product in the dual nome, the tool of addenda v210, v218, v227 to v229, is Faddeev's quantum dilogarithm in the form of Garoufalidis and Kashaev (arXiv:2008.12465) and, for real arguments, of Aljanabi and Mondal (arXiv:2611.36965, November 2026). The lemmas were found here without these papers and are now marked as known (`psi_star/literature/triage-2026-12-14.md`; verified by `psi_star/v228/gk_compare.py`).
- The full list, with what was searched, is in `docs/novelty-markers.md`.

## Open

The sharp exponent in Conjecture 1 and the sum over all roots of unity for OE(n); whether the saddle series at q = −1 are Borel summable to the exact functions (state integrals with half-integer parameters, next to the theorem of Fantini and Wheeler, arXiv:2410.20973); the items of `docs/open-questions.md`.

## How to cite

Mario Klingemann, *mock-theta-census: a numerical census of Ramanujan-style q-series, the family 𝔉(z, y; q) around the fifth-order mock theta functions, and the odd-even partitions*, version 2.0.0, Zenodo, 2026. https://doi.org/10.5281/zenodo.24443194 (all versions; this release has its own version DOI on Zenodo).
