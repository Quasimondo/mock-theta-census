# mock-theta-census

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24443194.svg)](https://doi.org/10.5281/zenodo.24443194)

A numerical census of Ramanujan-style $q$-series (8,869 single sums and 6,327 double sums) that led to a two-variable $q$-hypergeometric family,

$$\mathfrak{F}(z, y; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2} (y; q)_n,$$

containing Ramanujan's fifth-order mock theta functions $\psi_1, \psi_0$ ($y = -q;\, z = 1, q$), $\varphi_0, \varphi_1$ ($y = -q^{1/2};\, z = q^{\mp 1/2}$), and their sign twists $\psi_1^*, \psi_0^*$ ($y = -q;\, z = -1, -q$), each up to a power of $q$. The family has an exact formula in terms of state integrals of Faddeev's quantum dilogarithm, and its $3 \times 3$ frame transforms under $\mathrm{SL}_2(\mathbb{Z})$ with those state integrals as cocycle.

> **Epistemic status.** All proofs (addenda `v3`–`v233`) were written by an AI model (Claude Fable 5.2). A second model rechecked each addendum through `v233` (except `v2`, `v26`, `v27`) with separate code — Claude Opus 5.5, and Gemini Neon (high) for `v208`: spot checks from `v37` on, and from `v80` on mainly the parts without integrals. Adversarial stress tests (rounds 1–22; rounds 17–22 by Gemini Neon (high) covering all of `v143`–`v208`) covered the addenda through `v86`, selected intermediate chains, and the entire `v143`–`v208` block; what remains untested is listed in [docs/stress-tests.md](docs/stress-tests.md). Part of the algebraic layer is formalised in **Lean 4**: 152 labelled results, 121 of them completely, most (110) on the Bringmann–Lovejoy–Rolen side, and since 16–17 Dec the circle-method lemmas and theorems for the odd–even partitions (`v189`, `v190`, `v210`). **No mathematician has refereed any of this yet.** Corrections and prior-art pointers are very welcome.

---

## The results at a glance

| Area | Core result | Status | Lean 4 | Stress tests | Where to read |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. The $z$-family $\mathfrak{F}(z, y; q)$** | Exact state-integral formula; growth at roots of unity given by an ideal tetrahedron ($W^2 + W = 1/z$, flat at $z = 1$); the growth along the radius at every root of unity (at odd order $m$ a threshold: growth exactly when $z^m$ is within $0.10737$ of a turn of 1; at even order a finite limit; `v231`; at $z = 1$ the zeros of the amplitude and the boundedness of $\psi_1$ exactly at $5 \mid m$, $h \equiv \pm 2 \pmod 5$, `v233`); $3\times 3$ $\mathrm{SL}_2(\mathbb{Z})$ cocycle; the same kernel integrals continue below the real axis to false theta functions. | Proved (the classical laws given known identities) | Supporting results only (v28–v42: Propositions N, C1, C2, X, H, Lemmas W, W2, Theorems 31, 32; some lemmas of v60–v78); not the main theorems | Rounds 1–12, 16d | [zfamily-theorems-v1.md](docs/zfamily-theorems-v1.md) · [Draft v5 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-zfamily-v5.html) |
| **2. Sign twists ($z = -1$: $\psi_1^*, \psi_0^*$)** | Exact formulas, Borel summability, quantum modular laws at roots of unity. | Proved | Supporting identities (Proposition N of `v28`, Theorem 31 of `v41`, partial); not the analytic laws | Rounds 1–12 | [psi-star-theorems-v1.md](docs/psi-star-theorems-v1.md) |
| **3. Maass forms of Bringmann–Lovejoy–Rolen ($y = q$)** | $q$-hypergeometric formulas for the negative coefficients (an open question of their paper): proved for all $2k(k+1)$ series of the first family for every $k$ (Corollary 28; for $k = 1$ also by power series alone, `v201`); the second family $F_2, F_4$ as Maass forms (`v204`) and a $6k(k+1)$-component $\mathrm{SL}_2(\mathbb{Z})$ vector (`v209`); companions of $\sigma$-type series in $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{3})$, $\mathbb{Q}(\sqrt{5})$ (`v206`–`v208`). | Proved (first family, every $k$; second family `v196`–`v205`, `v209`) | Theorems 111–115, 118, 141, 143, 144, 146–148, Corollaries 21, 23, 28, Observations M15, M29, M30 and lemmas | Rounds 11, 13–16c, 18–20 (all of `v143`–`v158` and `v195`–`v208` covered; `v209` and a few earlier addenda remain; see the list) | [blr-components-theorems-v1.md](docs/blr-components-theorems-v1.md) · [Draft v8 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v8.html) |
| **4. Rank-2 census (double sums)** | The 24 zero-volume double sums fall into four classes, reduced at the roots of unity where they grow to third- and fifth-order mock theta functions, with proved exponents and leading constants; $d_{1151} = \theta_4 \cdot f + 4R$; all 916 sign-twist functions settled at every root of unity (`v176`–`v181`, Corollary 47). | Proved (`v159`–`v181`); saddle-volume asymptotics numerical (`v183`–`v188`) | — | Rounds 21–22 (all of `v159`–`v188` covered) | [census2-classes-theorems-v1.md](docs/census2-classes-theorems-v1.md) |
| **5. Odd–even partitions $\mathrm{OE}(n)$** | A parity term $(-1)^n W(n) \sim n^{-3/4} e^{\sqrt{\mathrm{Cl}_2 n}}$ after Jang's main term: Conjecture 1 proved with both cut Bessel series and $O(e^{0.994\sqrt{n}})$ error (`v189`–`v190`, `v210`–`v213`, Theorems 221–226), and in its sharp form $\mathrm{OE}(n) = M_J(n) + (-1)^n W_J(n) + F_4(n) + O(n^{-5/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ with an explicit fourth-root term $F_4$ of size $n^{-3/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}}$, so the exponent $\sqrt{\mathrm{Cl}_2}/2$ is attained and optimal (`v230`, `v232`, Theorem 243; checked by the second model); expansions at orders $4, 3, 6$ and whole-circle bound proved (`v215`–`v217`); for $c(n) = \sum_j (-1)^j \mathrm{OE}(n - j^2)$ the tetrahedron series leads (`v192`) and is proved down to the fourth-root term $F_4(n) + O(n^{-1} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ (`v218`, Theorem 231); Conjecture 2 proved with the series cut, error $O(e^{0.4999\sqrt{n}})$ (`v219`–`v220`), and its next term, from the sixth roots of unity (`v221`, `v225`); at $q = -1$ the dual factor law, $\mathcal{O}(-q)$ = a series in the dual nome times one saddle series up to exponentially small terms, to all orders and uniformly up to the imaginary axis (`v226`–`v229`); a dual-sum approximation matches $\mathrm{OE}(40\,000)$ to $6 \cdot 10^{-116}$. | Proved (`v189`–`v190`, `v192`, `v210`–`v232`; in part computer-assisted); sharp exponent in Conjecture 1 proved (`v232`); exact Borel sums at $q = -1$ and the all-roots sum open | Theorems 195–198 and Lemmas P184–P192 (`v189`, `v190`); Theorem 221 and Corollary 73 (a)–(c) of `v210` for $\mathrm{OE}(n)$ without hypotheses (the parity term to every fixed order; error $e^{0.994\sqrt n}$ with the arc integral), the two certified lemmas P240, P241 checked in the kernel in ball arithmetic; Lemma P194 and Lemmas P240–P243 in part; the sharp form (`v232`) and Theorem 2 not formalised | Rounds 4, 4b, 5, 17, 19 (a numerical claim of `v48` withdrawn in `v49`; `v189`–`v194` stress-tested; `v210`–`v232` not yet) | [odd-even-partitions-note-v4.md](docs/odd-even-partitions-note-v4.md) · [Draft v3 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v4.html) |

The status, the inputs, the check and the Lean declaration of every single statement are in the generated table **[docs/status-table-v1.md](docs/status-table-v1.md)**; that is the one place to look up a status.

---

## Where to start

### Research announcements (drafts)
* **Negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen (v8, 10 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v8.html) · [PDF](docs/draft-blr-negative-coefficients-v8.pdf) · [Markdown](docs/draft-blr-negative-coefficients-v8.md) · [LaTeX](docs/draft-blr-negative-coefficients-v8.tex) (both families)
* **The $z$-family $\mathfrak{F}(z, y; q)$ (v5, 17 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-zfamily-v5.html) · [PDF](docs/draft-zfamily-v5.pdf) · [Markdown](docs/draft-zfamily-v5.md) · [LaTeX](docs/draft-zfamily-v5.tex)
* **Odd–even partitions (v4):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v4.html) · [PDF](docs/draft-odd-even-partitions-v4.pdf) · [Markdown](docs/draft-odd-even-partitions-v4.md) · [LaTeX](docs/draft-odd-even-partitions-v4.tex)

### Consolidated theorem documents (for referees)
* **[docs/zfamily-theorems-v1.md](docs/zfamily-theorems-v1.md)** — the whole $z$-family in logical order (Parts 1–13) with a map of the proofs and where a referee should look first (§0.6).
* **[docs/psi-star-theorems-v1.md](docs/psi-star-theorems-v1.md)** — the case $z = -1$ ($\psi_1^*, \psi_0^*$) and the shared tools.
* **[docs/blr-components-theorems-v1.md](docs/blr-components-theorems-v1.md)** — the Maass forms of Bringmann, Lovejoy and Rolen (addenda `v104`–`v122`, `v125`, `v128`, `v131`–`v158`, with the definitions of `v101` and `v103`: Theorems 111–152, Corollary 28); §0.4 says where to look first. Not yet folded in: `v85`–`v103` (the member $y = q$ for $k = 1$) and the addenda from `v195` on.
* **[docs/census2-classes-theorems-v1.md](docs/census2-classes-theorems-v1.md)** — the 24 zero-volume rank-2 double sums (`v159`–`v175`).
* **[docs/referee-questions-v1.md](docs/referee-questions-v1.md)** — questions a strict referee would ask, what is conceded, and a proposed minimal core for a human check.

### Tools and reference
* **Interactive pages:** [Project page](https://quasimondo.github.io/mock-theta-census/) · [Explorer](https://quasimondo.github.io/mock-theta-census/explorer-v4.html) · [Fingerprints](https://quasimondo.github.io/mock-theta-census/fingerprints-v3.html) · [Results map](https://quasimondo.github.io/mock-theta-census/results-v13.html)
* **Verification:** [Status table (with Lean links)](docs/status-table-v1.md) · [Lean review](docs/lean-review.md) · [Stress tests (rounds 1–22)](docs/stress-tests.md) · [Checking pitfalls](docs/checking-pitfalls.md)
* **Literature and open tasks:** [Related work](docs/related-work.md) · [Not found in the literature](docs/novelty-markers.md) · [Literature errata](docs/errata.md) · [Open questions](docs/open-questions.md) · [Open markers](docs/open-markers.md) · [Formulas to copy](docs/formulas.md)
* **The full record:** addenda `v2`–`v233` in [docs/](docs/) with their scripts in `psi_star/vN/`, summarised in [docs/main-results.md](docs/main-results.md) and, for a fresh session, [docs/psi-star-handoff.md](docs/psi-star-handoff.md). What changed in this release: [docs/release-notes-v2.0.0.md](docs/release-notes-v2.0.0.md).

---

## Main findings

* **An exact formula for every member (proved).** Each member is a state integral plus state integrals times the family at the dual point (Theorems Z, Y, Y′). Its growth at roots of unity is the volume of an ideal tetrahedron with shape $W^2 + W = 1/z$, which flattens exactly at Ramanujan's point $z = 1$ (Theorems 13–15′).
* **A matrix-valued quantum modular form with Jacobi variables (proved).** The frame transforms under $S$ and $T$ for all $z, y$ (Theorems 26, 29); for $y = -q$ it is a holomorphic quantum modular form of weight ½ on $\Gamma_0(2)$ with $z$ as a Jacobi variable (Theorems 20–25, 30), and at $z = 1$ it gives the classical fifth-order laws (Theorems 16, 17, 28; given classical identities).
* **Mock becomes false across the real axis (proved, given the classical laws of Theorems 17, 28; `v38`, `v51`–`v53`).** The kernel integrals continue below the axis, where the law is solved by false theta functions of the Poincaré homology sphere; a unique continuation is proved only for $\chi_0, \chi_1$. In the stricter sense of Adams–Costin–Dunne–Gukov–Öner (arXiv:2505.14441, §5.4) only $\chi_0, \chi_1$ cross the boundary, and $f_0, f_1, \psi_0, \psi_1$ do not; the idea itself is theirs and Costin–Dunne–Saraeb's.
* **One single sum for the whole family (proved; not new in substance).** Theorem 32 writes every member through one Nahm-type sum and its partial sums: the companion of an identity on page 27 of the Lost Notebook as stated by Dixit–Kumar (arXiv:2411.06412). Whether the companion itself is in print is open.
* **The Maass forms of Bringmann, Lovejoy and Rolen (proved).** At $y = q$, $z = -1, -q$ the family gives $F_1(1,1;q)$ and $F_3(1,1;q)$. Their negative coefficients, which that paper asks for (arXiv:1603.01783, §4), are explicit double sums (Theorem 103; first through Lewis–Zagier period functions and Zwegers' theorem in `v92`–`v96`, then by formal power series alone in `v201`). For every $k$ the rule gives all $2k(k+1)$ components of the first family (Theorems 145–148, Corollary 28, formalised in Lean), and the second family $F_2, F_4$ (`v196`–`v205`). In $\mathbb{Q}(\sqrt{2})$ the same rule gives the known companions of the series of Corson–Favero–Liesinger–Zubairy and of Lovejoy (`v206`), and for Lovejoy's series of $\mathbb{Q}(\sqrt{3})$ the series at $1/q$ is the other half of its indefinite theta function (`v207`, through a Bailey pair of Andrews).
* **A new term in a published asymptotic (proved; `v43`–`v49`, `v189`–`v190`, `v192`, `v210`–`v230`, `v232`).** After Jang's main term, the number $\mathrm{OE}(n)$ of odd–even partitions has a parity term $(-1)^n W(n)$ of size $n^{-3/4} e^{\sqrt{\mathrm{Cl}_2 n}}$: proved first relative to the short-arc integral at $q = 1$ (`v189`, `v190`), and then with both Bessel series cut ($\lfloor 0.5162\sqrt{n}\rfloor$ and $\lfloor\sqrt{n}/4\rfloor$ terms) and error $O(e^{0.994\sqrt{n}})$, matching the note's coefficients $\alpha_j, \beta_j$ for every $j$ (`v210`–`v213`, Theorems 221–226). With both series cut after $\lfloor\sqrt{n}/2\rfloor$ terms, what is left is an explicit term $F_4(n)$ of the fourth roots of unity, of size $n^{-3/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}}$, plus $O(n^{-5/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$: the exponent $\sqrt{\mathrm{Cl}_2}/2$ of Conjecture 1 is proved and cannot be lowered (`v232`, Theorem 243 and Corollary 97; checked by the second model at 16 further values of $n$ up to 8103). Expansions at orders $4, 3, 6$ and the whole-circle bound are proved in `v215`–`v217`. For the $\theta_4$-weighted sums $c(n) = \sum_j (-1)^j \mathrm{OE}(n - j^2)$, the tetrahedron oscillation leads (`v192`, Theorem 201: $\limsup \log|c(n)|/\sqrt{n} = \sqrt{\mathrm{Cl}_2}$) and is proved down to the fourth-root contribution $F_4(n) + O(n^{-1} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ (`v218`, Theorem 231, computer-assisted). Conjecture 2 is proved with the series cut, $c(n) = C_J(n) + (-1)^n V_1(n) + O(e^{0.4999\sqrt{n}})$ with $V_1$ the coefficients of Andrews' $v_1$ (`v220`), and the next term of the coefficients of $P$, from the sixth roots of unity, in `v221`, `v225`. At $q = -1$ the dual factor law is proved (`v226`–`v229`): $\mathcal{O}(-q)$ is $\tfrac12(1+i)\,\mathcal{O}(-p)$ times one saddle series plus a second series in the dual nome times an exponentially smaller function, to all orders and uniformly up to the imaginary axis; the product formula behind these proofs is Faddeev's quantum dilogarithm as in Garoufalidis–Kashaev (arXiv:2008.12465) and Aljanabi–Mondal (arXiv:2611.36965). The coefficients of the main series satisfy $|\alpha_j| \le K\, j!\, 1.95^{-j}$, so the Bessel series $M(n)$ converges (`v230`, through the Galois-conjugate saddle; checked by the second model). Still open: whether the saddle series at $q = -1$ are Borel summable to the exact functions, and the all-roots sum with dual terms—which reproduces $\mathrm{OE}(40\,000)$ to $6 \cdot 10^{-116}$ as an approximation, not exact by rounding (`v49`).

As far as we could find, the family as a whole, its exact formula, its frame under $\mathrm{SL}_2(\mathbb{Z})$, the volume rule and the passage from the sign twist ($z = -1$) to Ramanujan's functions ($z = 1$) are not in the literature; what we searched, and what we found to be known, is in [docs/novelty-markers.md](docs/novelty-markers.md). **We'd be glad to hear if they are.**

---

## Verification and editorial policy

* **Second-model checks.** Each addendum through `v233`, except `v2`, `v26`, `v27` (answers to stress tests), was rechecked with separate scripts (spot checks from `v37` on; from `v80` on mainly the parts without integrals), by Claude Opus 5.5, and by Gemini Neon (high) for `v208`, in Arb ball arithmetic (python-flint), mpmath at 30–300 digits and exact integer arithmetic. The note at the top of each addendum says what was read and tested.
* **Adversarial stress tests.** Rounds 1–22 attacked the addenda through `v86`, selected intermediate chains, and (rounds 17–22 by Gemini Neon (high)) the entire `v143`–`v208` block; no proved claim was violated, and one numerical claim of `v48` about the counts failed in round 5 and was withdrawn in `v49`. Each round, and the list of addenda not yet stress-tested, is in [docs/stress-tests.md](docs/stress-tests.md).
* **Lean 4.** Part of the algebraic layer (over fields $K((s))$) is formalised in `lean/`, and one analytic chain: the parity term of the odd–even partitions (`v189`, `v190`, `v210`, Corollary 73) from the definition of $\mathrm{OE}(n)$ by its generating function, without hypotheses. The status comes from `lean/lean-status.json`; the second model compares each Lean statement with the addendum in [docs/lean-review.md](docs/lean-review.md), and both feed the Lean column of the status table.
* **Status labels.** Every result in [docs/main-results.md](docs/main-results.md) is **proved**, **proved in part**, **numerical** (usually 15–50 digits) or **heuristic**. "Exact to $q^N$" is a series check that accompanies a proof, not a status. The analytic estimates were read but not checked line by line.
* **Corrections.** An addendum that turns out to be wrong, or is overtaken by a later one, is corrected where it stands; the commit says what changed and why, and the earlier wording is in the git history. The check notes and stress-test reports of the second model are not edited: they describe the text as it was when they were written (the rule is in `docs/psi-star-handoff.md` §5).

---

## How we got here

1. A growth test at 19 roots of unity scanned 8,869 single sums (`census/`); it found 25 mock theta functions, all identified, and among the bounded series the sign twists $\psi_1^*, \psi_0^*$.
2. Working out what they are gave identities, quantum modular laws with the tetrahedron volume, and exact state-integral formulas with Borel summability.
3. Generalising $z = -1$ to $z$ joined the sign twists to Ramanujan's functions at $z = 1$: the family $\mathfrak{F}(z, y; q)$, its $\mathrm{SL}_2(\mathbb{Z})$ cocycle, the passage below the real axis, the Maass forms at $y = q$ and the partition result at $y = -q^{1/2}$.
4. A second census of 6,327 double sums (`census2/`) found 24 rank-2 series without saddle volume, in four classes, among them $d_{1151} = \theta_4 \cdot f + 4R$.

---

## Reproducing and layout

```bash
pip install -r requirements.txt
```

* **Layout and document index:** [docs/repository-guide.md](docs/repository-guide.md)
* **Rerunning the censuses, checks and scripts:** [docs/reproducing.md](docs/reproducing.md)
* **Literature searches:** `tools/literature_search.py` (lists in `psi_star/literature/`) uses the [Semantic Scholar Academic Graph API](https://www.semanticscholar.org/) (R. Kinney et al., *The Semantic Scholar Open Data Platform*, arXiv:2301.10140).

## How this was made

An exploratory project by Mario Klingemann, an artist and creative technologist, not a professional mathematician. The computations and much of the code were developed in conversation with AI assistants: the addenda from `v3` on, including the proofs, were written by Claude Fable 5.2, and independently rechecked and stress-tested with separate code by Claude Opus 5.5 and Gemini Neon (high). Every claim is backed by a script in this repository.

## How to cite

Mario Klingemann, *mock-theta-census: a numerical census of Ramanujan-style q-series, the family $\mathfrak{F}(z, y; q)$ around the fifth-order mock theta functions, and the odd–even partitions*, version 2.0.0, Zenodo, 2026. [https://doi.org/10.5281/zenodo.24443194](https://doi.org/10.5281/zenodo.24443194) (all versions; each release also has its own version DOI). GitHub's "Cite this repository" button (from `CITATION.cff`) gives the same reference in BibTeX and APA.

## License

Code: MIT (`LICENSE`). Data and documents: CC BY 4.0.
