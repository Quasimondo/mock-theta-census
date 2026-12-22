# mock-theta-census

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24443194.svg)](https://doi.org/10.5281/zenodo.24443194)

A numerical census of Ramanujan-style $q$-series (8,869 single sums and 6,327 double sums) that led to a two-variable $q$-hypergeometric family,

$$\mathfrak{F}(z, y; q) = \sum_{n \ge 0} z^n q^{n(n+1)/2} (y; q)_n,$$

containing Ramanujan's fifth-order mock theta functions $\psi_1, \psi_0$ ($y = -q;\, z = 1, q$), $\varphi_0, \varphi_1$ ($y = -q^{1/2};\, z = q^{\mp 1/2}$), and their sign twists $\psi_1^*, \psi_0^*$ ($y = -q;\, z = -1, -q$), each up to a power of $q$. The family has an exact formula in terms of state integrals of Faddeev's quantum dilogarithm, and its $3 \times 3$ frame transforms under $\mathrm{SL}_2(\mathbb{Z})$ with those state integrals as cocycle.

> **Epistemic status.** Proofs in addenda `v3`–`v234`, `v249`, `v253` and `v257`–`v269` were written by an AI model (Claude Fable 5.2), and `v235`–`v248`, `v250`–`v252` by Gemini Neon (Antigravity), and `v254`–`v256` by Claude Opus 5.5. A second model rechecked each addendum through `v269` (except `v2`, `v26`, `v27`) with separate code — Claude Opus 5.5, Claude Fable 5.2 for `v254`–`v256`, and Gemini Neon (high) for `v208`: spot checks from `v37` on, and from `v80` on mainly the parts without integrals. Adversarial stress tests (rounds 1–22; rounds 17–22 by Gemini Neon (high) covering all of `v143`–`v208`) covered the addenda through `v86`, selected intermediate chains, and the entire `v143`–`v208` block; what remains untested is listed in [docs/stress-tests.md](docs/stress-tests.md). Part of the algebraic layer and several analytic chains are formalised in **Lean 4**: 171 labelled results, 131 of them completely and 40 in part, including the Bringmann–Lovejoy–Rolen chains through `v209`, the circle-method theorems and coefficient identifications for the odd–even partitions (`v189`, `v190`, `v210`–`v213`, including Theorem 225 with explicit cuts and $O(e^{0.994\sqrt{n}})$ error, plus lemmas of `v215`, `v216`, `v221`, `v224`), and the even-order radial limit of $F(z; q)$ (`v231` Theorem 242). **No mathematician has refereed any of this yet.** Corrections and prior-art pointers are very welcome.

---

## The results at a glance

| Area | Status | Lean 4 | Stress tests |
| :--- | :--- | :--- | :--- |
| [1. The z-family F(z, y; q)](#1-the-z-family-fz-y-q) | Proved | partial | Rounds 1–12, 16d |
| [2. Sign twists (z = −1)](#2-sign-twists-z--1) | Proved | partial (identities) | Rounds 1–12 |
| [3. Maass forms of Bringmann–Lovejoy–Rolen](#3-maass-forms-of-bringmannlovejoyrolen) | Proved | k = 1 paper complete; much of the rest | Rounds 11, 13–20 |
| [4. Rank-2 census (double sums)](#4-rank-2-census-double-sums) | Proved; asymptotics numerical | — | Rounds 21–22 |
| [5. Odd–even partitions OE(n)](#5-oddeven-partitions-oen) | Proved (partly computer-assisted) | main theorems | Rounds 4, 5, 17, 19 |
| [6. The universal mock theta function g₃ at roots of unity](#6-the-universal-mock-theta-function-g₃-at-roots-of-unity) | Proved | — | not yet |
| [7. Irrationality exponents at q = ±1/b](#7-irrationality-exponents-at-q--1b) | Proved | complete | not yet |
| [8. Congruences mod 4 and mod 8 for fifth- and tenth-order functions](#8-congruences-mod-4-and-mod-8-for-fifth--and-tenth-order-functions) | Proved | — | not yet |

### 1. The z-family F(z, y; q)

Exact state-integral formula; growth at roots of unity given by an ideal tetrahedron ($W^2 + W = 1/z$, flat at $z = 1$); the growth along the radius at every root of unity (at odd order $m$ a threshold: growth exactly when $z^m$ is within $0.10737$ of a turn of 1; at even order a finite limit; `v231`; at $z = 1$ the zeros of the amplitude and the boundedness of $\psi_1$ exactly at $5 \mid m$, $h \equiv \pm 2 \pmod 5$, `v233`; the explicit radial limits on the bounded arcs, the growth at the zeros of the amplitude for every odd multiple of 5, and $\psi_0$ at every root of unity, `v236`, `v237`, `v241`; absence of any further unit-circle zeros of $A(h/m; z)$ proved for all odd prime powers $m = p^a$, all $m = 3p^a, 5p^a$ ($p \ge 7$), all $5 \nmid m$ in M97(b), and certified algebraically for all odd $m \le 501$, `v246`); $3\times 3$ $\mathrm{SL}_2(\mathbb{Z})$ cocycle; the same kernel integrals continue below the real axis to false theta functions.

- **Status:** Proved (the classical laws given known identities)
- **Lean 4:** Theorem 242 (`v231`, even-order radial limit) completely proved; plus supporting results of `v28`–`v42` (Propositions N, C1, C2, X, H, Lemmas W, W2, Theorems 31, 32) and some lemmas of `v60`–`v78`; not the state-integral or odd-order theorems
- **Stress tests:** Rounds 1–12, 16d (`v231`, `v233` not yet)
- **Where to read:** [zfamily-theorems-v1.md](docs/zfamily-theorems-v1.md) · [Draft v10 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-zfamily-v10.html)

### 2. Sign twists (z = −1)

Exact formulas, Borel summability, quantum modular laws at roots of unity (upgraded to all orders $O(X^{-N})$ with explicit second term $-2\pi i \bar{s}_1/X$ and general-$z$ volume-rule corrections in `v248`).

- **Status:** Proved
- **Lean 4:** Supporting identities (Proposition N of `v28`, Theorem 31 of `v41`, partial); not the analytic laws
- **Stress tests:** Rounds 1–12
- **Where to read:** [psi-star-theorems-v1.md](docs/psi-star-theorems-v1.md), [addendum-v248.md](docs/addendum-v248.md)

### 3. Maass forms of Bringmann–Lovejoy–Rolen

$q$-hypergeometric formulas for the negative coefficients (an open question of their paper): proved for all $2k(k+1)$ series of the first family for every $k$ (Corollary 28; for $k = 1$ also by power series alone, `v201`, plus Habiro-ring congruences and direct $q$-series radial limits at every root of unity for $k = 1$, `v249`–`v250`, and extended to the full lattice sequences $u_{-\kappa}$ (factor $2$) and $V_{-\kappa}$ (factor $1$) and all $k \ge 1$ of both families $F_1, F_3$ and $F_2, F_4$ in `v251`); the second family $F_2, F_4$ as Maass forms (`v204`) and a $6k(k+1)$-component $\mathrm{SL}_2(\mathbb{Z})$ vector (`v209`); companions of $\sigma$-type series in $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{3})$, $\mathbb{Q}(\sqrt{5})$ (`v206`–`v208`).

- **Status:** Proved (first family, every $k$; second family `v196`–`v205`, `v209`; Habiro & radial limits `v249`–`v251`)
- **Lean 4:** First family: Theorems 103, 111–115, 118, 141, 143, 144, 146–148, 212–213, Corollaries 21, 23, 28, 64, Observations M15, M29, M30 and lemmas (`v201` power-series proof included). Second family & companions (`v195`–`v208`): Theorems 206 (partial), 208–211, 214–218, Corollaries 56–57, 62–63, 65–66, 68–71, Observations M78, M81. $\mathrm{SL}_2(\mathbb{Z})$ vector (`v209`): Lemma P237 and Theorem 219 (complete); the whole $k = 1$ paper ([hexagon:2612.04997](https://hexagonmath.org/2612.04997v1)): `v149`, `v195`, `v197`, `v249`, `v250` (`lean/MockTheta/Blr*.lean`).
- **Stress tests:** Rounds 11, 13–16c, 18–20 (all of `v143`–`v158` and `v195`–`v208` covered; `v209` and a few earlier addenda remain; see the list)
- **Where to read:** [blr-components-theorems-v1.md](docs/blr-components-theorems-v1.md), [addendum-v249.md](docs/addendum-v249.md), [addendum-v250.md](docs/addendum-v250.md), [addendum-v251.md](docs/addendum-v251.md) · [Draft v8 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v9.html)

### 4. Rank-2 census (double sums)

The 24 zero-volume double sums fall into four classes, reduced at the roots of unity where they grow to third- and fifth-order mock theta functions, with proved exponents and leading constants; $d_{1151} = \theta_4 \cdot f + 4R$; all 916 sign-twist functions settled at every root of unity (`v176`–`v181`, Corollary 47).

- **Status:** Proved (`v159`–`v181`); saddle-volume asymptotics numerical (`v183`–`v188`)
- **Lean 4:** —
- **Stress tests:** Rounds 21–22 (all of `v159`–`v188` covered)
- **Where to read:** [census2-classes-theorems-v1.md](docs/census2-classes-theorems-v1.md)

### 5. Odd–even partitions OE(n)

A parity term $(-1)^n W(n) \sim n^{-3/4} e^{\sqrt{\mathrm{Cl}_2 n}}$ after Jang's main term: Conjecture 1 proved with both cut Bessel series and $O(e^{0.994\sqrt{n}})$ error (`v189`–`v190`, `v210`–`v213`, Theorems 221–226), and in its sharp form $\mathrm{OE}(n) = M_J(n) + (-1)^n W_J(n) + F_4(n) + O(n^{-5/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ with an explicit fourth-root term $F_4$ of size $n^{-3/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}}$, so the exponent $\sqrt{\mathrm{Cl}_2}/2$ is attained and optimal (`v230`, `v232`, Theorem 243; checked by the second model); expansions at orders $4, 3, 6$ and whole-circle bound proved (`v215`–`v217`); for $c(n) = \sum_j (-1)^j \mathrm{OE}(n - j^2)$ the tetrahedron series leads (`v192`) and is proved down to the fourth-root term $F_4(n) + O(n^{-1} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ (`v218`, Theorem 231); Conjecture 2 proved with the series cut, error $O(e^{0.4999\sqrt{n}})$ (`v219`–`v220`), and its next term, from the sixth roots of unity (`v221`, `v225`); at $q = -1$ the dual factor law, $\mathcal{O}(-q)$ = a series in the dual nome times one saddle series up to exponentially small terms, to all orders and uniformly up to the imaginary axis (`v226`–`v229`); a dual-sum approximation matches $\mathrm{OE}(40\,000)$ to $6 \cdot 10^{-116}$.

- **Status:** Proved (`v189`–`v190`, `v192`, `v210`–`v232`; in part computer-assisted); sharp exponent in Conjecture 1 proved (`v232`); exact Borel sums at $q = -1$ and the all-roots sum open
- **Lean 4:** Theorems 195–198, Corollary 50 and Lemmas P184–P192 (`v189`, `v190`); Theorem 221 and Corollary 73 (a)–(c) of `v210` for $\mathrm{OE}(n)$ without hypotheses (the parity term to every fixed order; error $e^{0.994\sqrt n}$ with the arc integral), with Lemmas P240, P241 (b) certified in the kernel in ball arithmetic; Theorems 222, 223 and Lemmas P246 (b), P247 (a)–(b) of `v211` in soft form; Theorem 225 (`v212`, Conjecture 1 with explicit cuts and $O(e^{0.994\sqrt n})$ error, proved) and Theorem 224 (exponent $0.994$); Theorem 226, Corollaries 75 (all parts, including Theorems 224–225) and 76, Lemmas P251, P252 (b), P254 of `v213` (identifying $a_j = \alpha_j, b_j = \beta_j$ and their number fields); Lemma P194 and Lemmas P240–P243 in part; supporting lemmas P256 (`v215`), P261 (`v216`), P280 (`v221`), P284 (`v224`). The sharp form (`v232`) and Theorem 2 are not formalised
- **Stress tests:** Rounds 4, 4b, 5, 17, 19 (a numerical claim of `v48` withdrawn in `v49`; `v189`–`v194` stress-tested; `v210`–`v232` not yet)
- **Where to read:** [odd-even-partitions-note-v4.md](docs/odd-even-partitions-note-v4.md) · [Draft v4 (HTML)](https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v5.html)

### 6. The universal mock theta function g₃ at roots of unity

For a primitive $m$-th root of unity $q$, the finite expressions of Jang–Löbrich and of Schneider for $g_3(x, q)$ are one rational function $G_m(x; q)$; Conjecture 2.8 of Jang and Löbrich (arXiv:1504.05365) is proved after the correction of a misprint in its statement; radial limits $\lim (g_3 - M^{\pm})$ in the interior (`v238`) and $\lim (g_3 - \tfrac12 M^{\pm})$ at the boundary cusps (`v242`), so a limit at every cusp (a question of Rhoades).

- **Status:** Proved (`v238`, `v242`; written by Gemini Neon, rechecked by the second model)
- **Lean 4:** —
- **Stress tests:** Not yet
- **Where to read:** [addendum-v238.md](docs/addendum-v238.md), [addendum-v242.md](docs/addendum-v242.md)

### 7. Irrationality exponents at q = ±1/b

Upper bounds for every integer $\lvert b \rvert \ge 2$: Euler's infinite product $\prod_{n \ge 1}(1 - b^{-n})$: $41\pi^2/(21\pi^2 - 30) = 2.2828\ldots$ (the best earlier bound we found: $7/3$, Bundschuh 1969/70); all seven third-order mock theta functions: $3$ for $f, \phi, \psi, \nu, \omega$ and $168/53$ for $\chi, \rho$ (earlier $7/2$ and $2 + \sqrt2$; $f(1/b) \le 3$ for $b \ge 2$ is Krisman's); Cohen's $\sigma^*$: $2.8420\ldots$; the false theta function $\Psi_3$: $7/3$; the $\mathbb{Q}(\sqrt2)$ series $W_2$, $L$: $6.5038\ldots$.

- **Status:** Proved (`v239`, `v240`, `v243`; written by Gemini Neon, rechecked by the second model; the paper proofread against the addenda)
- **Lean 4:** Every numbered result of the paper (`v239`, `v240`, `v243`): `lean/MockTheta/Irr*.lean`; Corollary 5.4 published in the Palomar registry as [PALOMAR-2026-12-22-000038](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000038&version=1) (accepted 22 Dec 2026) ([Quasimondo-Lean](https://github.com/Quasimondo/Quasimondo-Lean)).
- **Stress tests:** Not yet
- **Where to read:** [The full paper (PDF)](papers/irrationality-exponents/main.pdf)

### 8. Congruences mod 4 and mod 8 for fifth- and tenth-order functions

Unconditional mod-4 classification for fifth-order $\psi_0, \psi_1, f_0, f_1$ across all 16 coprime residue classes mod 60 via Hurwitz class numbers and the BLR $k = 1$ Maass forms $F_3(1,1), F_1(1,1)$ (`v235`, `v244`); and for tenth-order $\phi_{10}, \psi_{10}$, complete closed-form mod-4 classification for all $n$, all ten exact 8-dissection infinite product identities and mod-8 congruences (including $c(\phi_{10}; 24n+8) \equiv c(\psi_{10}; 24n+18) \equiv 0 \pmod 8$), exact $\mathbb{Q}(\sqrt{10})$ Hecke–Rogers identities for $\theta_4\phi_{10,\mathrm{even}}, \theta_4\psi_{10,\mathrm{even}}$, and a mod-8 Hurwitz + Eisenstein + $\mathbb{Q}(\sqrt{5})$-Maass congruence on $\Phi_6, \Psi_0, \Phi_2, \Psi_4$ (`v245`, `v247`).

- **Status:** Proved (`v235`, `v244`, `v245`, `v247`; written by Gemini Neon, rechecked by the second model)
- **Lean 4:** —
- **Stress tests:** Not yet
- **Where to read:** [addendum-v235.md](docs/addendum-v235.md), [addendum-v244.md](docs/addendum-v244.md), [addendum-v245.md](docs/addendum-v245.md), [addendum-v247.md](docs/addendum-v247.md)

The status, the inputs, the check and the Lean declaration of every single statement are in the generated table **[docs/status-table-v1.md](docs/status-table-v1.md)**; that is the one place to look up a status.

---

## Where to start

### Research announcements (drafts)
* **Negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen (v9, 18 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v9.html) · [PDF](docs/draft-blr-negative-coefficients-v9.pdf) · [Markdown](docs/draft-blr-negative-coefficients-v9.md) · [LaTeX](docs/draft-blr-negative-coefficients-v9.tex) (both families)
* **The $z$-family $\mathfrak{F}(z, y; q)$ (v10, 22 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-zfamily-v10.html) · [PDF](docs/draft-zfamily-v10.pdf) · [Markdown](docs/draft-zfamily-v10.md) · [LaTeX](docs/draft-zfamily-v10.tex)
* **Full paper with proofs (20 Dec 2026; proofread by a second instance, including Theorem 1.6, no gap found; published on Hexagon on 20 Dec 2026 as [hexagon:2612.04997](https://hexagonmath.org/2612.04997v1)): the negative coefficients of two q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen ($k = 1$; 17 pages):** [PDF](papers/blr-negative-coefficients-k1/main.pdf) · [TeX](papers/blr-negative-coefficients-k1/main.tex) · [folder](papers/blr-negative-coefficients-k1/)
* **Full paper with proofs (20 Dec 2026; proofread by a second instance, no mathematical error found; published on Hexagon on 21 Dec 2026 as [hexagon:2612.05061](https://hexagonmath.org/2612.05061v1)): radial limits of the universal mock theta function $g_3$ at every root of unity, and the conjecture of Jang and Löbrich (22 pages):** [PDF](papers/g3-radial-limits/main.pdf), folder [`papers/g3-radial-limits/`](papers/g3-radial-limits/). From addenda v238 and v242.
* **Full paper with proofs: irrationality exponents of Euler's infinite product $\prod(1 - b^{-n})$, of the third-order mock theta functions and of related $q$-series (36 pages, 19 Dec 2026; published on Hexagon on 20 Dec 2026 as [hexagon:2612.04450](https://hexagonmath.org/2612.04450v1); every numbered result formalised in Lean):** [PDF](papers/irrationality-exponents/main.pdf) · [TeX](papers/irrationality-exponents/main.tex) · [folder](papers/irrationality-exponents/)
* **The same results as a short announcement (v1, 18 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-irrationality-exponents-v1.html) · [PDF](docs/draft-irrationality-exponents-v1.pdf) · [Markdown](docs/draft-irrationality-exponents-v1.md) · [LaTeX](docs/draft-irrationality-exponents-v1.tex)
* **Odd–even partitions (v5, 18 Dec 2026):** [HTML](https://quasimondo.github.io/mock-theta-census/draft-odd-even-partitions-v5.html) · [PDF](docs/draft-odd-even-partitions-v5.pdf) · [Markdown](docs/draft-odd-even-partitions-v5.md) · [LaTeX](docs/draft-odd-even-partitions-v5.tex)
* **Note: odd–even partitions (v4, 30 Nov 2026; status updated through `v232`):** [Markdown](docs/odd-even-partitions-note-v4.md) (expanded standalone note for outside readers on $\mathrm{OE}(n)$, $c(n)$, and the all-roots sum reproducing $\mathrm{OE}(40\,000)$ to 116 digits)

### Consolidated theorem documents (for referees)
* **[docs/zfamily-theorems-v1.md](docs/zfamily-theorems-v1.md)** — the whole $z$-family in logical order (Parts 1–13) with a map of the proofs and where a referee should look first (§0.6).
* **[docs/psi-star-theorems-v1.md](docs/psi-star-theorems-v1.md)** — the case $z = -1$ ($\psi_1^*, \psi_0^*$) and the shared tools.
* **[docs/blr-components-theorems-v1.md](docs/blr-components-theorems-v1.md)** — the Maass forms of Bringmann, Lovejoy and Rolen (addenda `v104`–`v122`, `v125`, `v128`, `v131`–`v158`, with the definitions of `v101` and `v103`: Theorems 111–152, Corollary 28); §0.4 says where to look first. Not yet folded in: `v85`–`v103` (the member $y = q$ for $k = 1$) and the addenda from `v195` on.
* **[docs/census2-classes-theorems-v1.md](docs/census2-classes-theorems-v1.md)** — the 24 zero-volume rank-2 double sums (`v159`–`v175`).
* **[docs/referee-questions-v1.md](docs/referee-questions-v1.md)** — questions a strict referee would ask, what is conceded, and a proposed minimal core for a human check.

### Tools and reference
* **Interactive pages:** [Project page](https://quasimondo.github.io/mock-theta-census/) · [Explorer](https://quasimondo.github.io/mock-theta-census/explorer-v4.html) · [Fingerprints](https://quasimondo.github.io/mock-theta-census/fingerprints-v3.html) · [Results map](https://quasimondo.github.io/mock-theta-census/results-v14.html) · [Literature errata](https://quasimondo.github.io/mock-theta-census/errata-v1.html) · [Census 3 polar map (local HTML)](census3/map/census3-polar-v3.html)
* **Verification:** [Status table (with Lean links)](docs/status-table-v1.md) · [Lean review](docs/lean-review.md) · [Stress tests (rounds 1–22)](docs/stress-tests.md) · [Checking pitfalls](docs/checking-pitfalls.md)
* **Literature and open tasks:** [Related work](docs/related-work.md) · [Not found in the literature](docs/novelty-markers.md) · [Literature errata (MD)](docs/errata.md) · [Open questions](docs/open-questions.md) · [Open markers](docs/open-markers.md) · [Formulas to copy](docs/formulas.md)
* **The full record:** addenda `v2`–`v252` in [docs/](docs/) with their scripts in `psi_star/vN/`, summarised in [docs/main-results.md](docs/main-results.md) and, for a fresh session, [docs/psi-star-handoff.md](docs/psi-star-handoff.md). What changed in this release: [docs/release-notes-v2.0.0.md](docs/release-notes-v2.0.0.md).

---

## Main findings

* **An exact formula for every member (proved).** Each member is a state integral plus state integrals times the family at the dual point (Theorems Z, Y, Y′). Its growth at roots of unity is the volume of an ideal tetrahedron with shape $W^2 + W = 1/z$, which flattens exactly at Ramanujan's point $z = 1$ (Theorems 13–15′; upgraded in `v252`, Theorems 279–280, to uniform absolute constants $|F/\Pi - 1| \le C/X + T_J + C' T_{\mathrm{dec}}$ as $z \to 1$ and the explicit sector bound $\varepsilon(a) \ge \mathrm{Vol}(a)/1801$ for Theorem 13 (b)).
* **Radial growth at every root of unity (proved; `v231`, `v233`, `v246`).** Along the radius to a root of unity of odd order $m$, $F(z; q) = \mathfrak{F}(z, -q; q)$ grows like $t^{-1/2} e^{R/(m^2 t)}$ precisely when $z^m$ lies within $a_0 = 0.10737$ of a turn of $1$ (away from zeros of an explicit amplitude $A(h/m; z)$) and is bounded otherwise; at even order $m$, $F(z; q)$ tends to the finite sum of the volume rule with rate $O(t)$ (Theorems 241, 242; Theorem 242 formalised in Lean). At $z = 1$, $\psi_1$ and $\psi_0$ at every odd-order root are governed up to $O(1)$ by the Rogers–Ramanujan representation, settling the zeros of $A(h/m; 1)$ and proving $\psi_1$ is bounded exactly when $5 \mid m$, $h \equiv \pm 2 \pmod 5$ and $\psi_0$ when $5 \mid m$, $h \equiv \pm 1 \pmod 5$ (Theorem 244, Corollary 98). On the whole unit circle $|z| = 1$, absence of any further zeros of $A(h/m; z)$ (Observation M97 of `v234`) is proved unconditionally for all odd prime powers $m = p^a$, all $m = 3p^a, 5p^a$ ($p \ge 7$), all odd $5 \nmid m$ in M97(b), and certified algebraically for all odd $3 \le m \le 501$ (`v246`, Theorems 267–268, Corollary 109).
* **A matrix-valued quantum modular form with Jacobi variables (proved).** The frame transforms under $S$ and $T$ for all $z, y$ (Theorems 26, 29); for $y = -q$ it is a holomorphic quantum modular form of weight ½ on $\Gamma_0(2)$ with $z$ as a Jacobi variable (Theorems 20–25, 30), and at $z = 1$ it gives the classical fifth-order laws (Theorems 16, 17, 28; given classical identities).
* **Mock becomes false across the real axis (proved, given the classical laws of Theorems 17, 28; `v38`, `v51`–`v53`).** The kernel integrals continue below the axis, where the law is solved by false theta functions of the Poincaré homology sphere; a unique continuation is proved only for $\chi_0, \chi_1$. In the stricter sense of Adams–Costin–Dunne–Gukov–Öner (arXiv:2505.14441, §5.4) only $\chi_0, \chi_1$ cross the boundary, and $f_0, f_1, \psi_0, \psi_1$ do not; the idea itself is theirs and Costin–Dunne–Saraeb's.
* **One single sum for the whole family (proved; not new in substance).** Theorem 32 writes every member through one Nahm-type sum and its partial sums: the companion of an identity on page 27 of the Lost Notebook as stated by Dixit–Kumar (arXiv:2411.06412). Whether the companion itself is in print is open.
* **The Maass forms of Bringmann, Lovejoy and Rolen (proved).** At $y = q$, $z = -1, -q$ the family gives $F_1(1,1;q)$ and $F_3(1,1;q)$. Their negative coefficients, which that paper asks for (arXiv:1603.01783, §4), are explicit double sums (Theorem 103; first through Lewis–Zagier period functions and Zwegers' theorem in `v92`–`v96`, then by formal power series alone in `v201`). At roots of unity, exact polynomial congruences modulo $(q)_M$ prove $F_1(q^{-1}) = -2 P_1(q)$ and $F_3(q^{-1}) = 2 P_3(q)$ in the Habiro ring $\widehat{\mathbb{Z}[q]}$ for the terminating single sums (`v249`, Theorem 273, Corollary 113), refined to two variables in $\mathbb{Z}[q, q^{-1}, x]$ together with a direct $q$-series strip-interior proof that the radial limits are twice the terminating sums via a discontinuous jump at $x = 1$ (`v250`, Lemmas P338–P339, Theorems 274–275), and extended to the entire lattice sequences $u_{-\kappa}$ (first family, factor $2$) and $V_{-\kappa}$ (second family, factor $1$, via a unified master $q$-binomial congruence recovering Cohen's $\sigma/\sigma^*$ and Kontsevich–Zagier $U(-1; q)$) as well as all $k \ge 1$ of both families $F_1, F_3$ and $F_2, F_4$ (`v251`, Lemmas P340–P341, Theorems 276–278). For every $k$ the rule gives all $2k(k+1)$ components of the first family (Theorems 145–148, Corollary 28, formalised in Lean), the second family $F_2, F_4$ (`v196`–`v205`), and a $6k(k+1)$-component $\mathrm{SL}_2(\mathbb{Z})$ vector of Maass forms (`v209`, Theorem 219, formalised in Lean). In $\mathbb{Q}(\sqrt{2})$ the same rule gives the known companions of the series of Corson–Favero–Liesinger–Zubairy and of Lovejoy (`v206`), for Lovejoy's series of $\mathbb{Q}(\sqrt{3})$ the series at $1/q$ is the other half of its indefinite theta function (`v207`, through a Bailey pair of Andrews), and in $\mathbb{Q}(\sqrt{5})$ it gives the companions $G_0, G_1, G_2$ (`v208`).
* **A new term in a published asymptotic (proved; `v43`–`v49`, `v189`–`v190`, `v192`, `v210`–`v230`, `v232`).** After Jang's main term, the number $\mathrm{OE}(n)$ of odd–even partitions has a parity term $(-1)^n W(n)$ of size $n^{-3/4} e^{\sqrt{\mathrm{Cl}_2 n}}$: proved first relative to the short-arc integral at $q = 1$ (`v189`, `v190`), and then with both Bessel series cut ($\lfloor 0.5162\sqrt{n}\rfloor$ and $\lfloor\sqrt{n}/4\rfloor$ terms) and error $O(e^{0.994\sqrt{n}})$, matching the note's coefficients $\alpha_j, \beta_j$ for every $j$ (`v210`–`v213`, Theorems 221–226). With both series cut after $\lfloor\sqrt{n}/2\rfloor$ terms, what is left is an explicit term $F_4(n)$ of the fourth roots of unity, of size $n^{-3/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}}$, plus $O(n^{-5/4} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$: the exponent $\sqrt{\mathrm{Cl}_2}/2$ of Conjecture 1 is proved and cannot be lowered (`v232`, Theorem 243 and Corollary 97; checked by the second model at 16 further values of $n$ up to 8103). Expansions at orders $4, 3, 6$ and the whole-circle bound are proved in `v215`–`v217`. For the $\theta_4$-weighted sums $c(n) = \sum_j (-1)^j \mathrm{OE}(n - j^2)$, the tetrahedron oscillation leads (`v192`, Theorem 201: $\limsup \log|c(n)|/\sqrt{n} = \sqrt{\mathrm{Cl}_2}$) and is proved down to the fourth-root contribution $F_4(n) + O(n^{-1} e^{(\sqrt{\mathrm{Cl}_2}/2)\sqrt{n}})$ (`v218`, Theorem 231, computer-assisted). Conjecture 2 is proved with the series cut, $c(n) = C_J(n) + (-1)^n V_1(n) + O(e^{0.4999\sqrt{n}})$ with $V_1$ the coefficients of Andrews' $v_1$ (`v220`), and the next term of the coefficients of $P$, from the sixth roots of unity, in `v221`, `v225`. At $q = -1$ the dual factor law is proved (`v226`–`v229`): $\mathcal{O}(-q)$ is $\tfrac12(1+i)\,\mathcal{O}(-p)$ times one saddle series plus a second series in the dual nome times an exponentially smaller function, to all orders and uniformly up to the imaginary axis; the product formula behind these proofs is Faddeev's quantum dilogarithm as in Garoufalidis–Kashaev (arXiv:2008.12465) and Aljanabi–Mondal (arXiv:2611.36965). The coefficients of the main series satisfy $|\alpha_j| \le K\, j!\, 1.95^{-j}$, so the Bessel series $M(n)$ converges (`v230`, through the Galois-conjugate saddle; checked by the second model). Still open: whether the saddle series at $q = -1$ are Borel summable to the exact functions, and the all-roots sum with dual terms—which reproduces $\mathrm{OE}(40\,000)$ to $6 \cdot 10^{-116}$ as an approximation, not exact by rounding (`v49`).
* **The universal mock theta function $g_3$ at every cusp (proved; `v238`, `v242`).** For a primitive $m$-th root of unity $q$, the finite expressions of Jang–Löbrich and of Schneider for $g_3(x, q)$ are one rational function of $x$, the solution of $f(xq) + x^3 f(x) + x^2 + x = 0$. This proves Conjecture 2.8 of Jang and Löbrich (arXiv:1504.05365) once a misprint in its statement is corrected ([docs/errata.md](docs/errata.md)), and it gives the radial limit of $g_3$ minus an explicit theta quotient at every cusp, the boundary cusps included, which their paper leaves open.
* **Irrationality exponents at $q = \pm 1/b$ (proved; `v239`, `v240`, `v243`; [full paper](papers/irrationality-exponents/main.pdf), published on Hexagon as [hexagon:2612.04450](https://hexagonmath.org/2612.04450v1), 20 Dec 2026).** For every integer $\lvert b \rvert \ge 2$, Euler's infinite product $\prod_{n \ge 1}(1 - b^{-n})$ has irrationality exponent at most $41\pi^2/(21\pi^2 - 30) = 2.2828\ldots$; the best earlier bound we found is Bundschuh's $7/3$ of 1969/70. The seven third-order mock theta functions of Ramanujan and Watson have exponent at most $3$ ($f, \phi, \psi, \nu, \omega$) or $168/53$ ($\chi, \rho$), against $7/2$ and $2 + \sqrt2$ before; Cohen's $\sigma^*$ at most $2.8420\ldots$, the false theta function $\Psi_3$ at most $7/3$, and $W_2$, $L$ at most $6.5038\ldots$. The Padé approximants are those of Matala-aho and Väänänen (2000) and the division by common cyclotomic factors is Krisman's (Hexagon 2612.01216, December 2026); what is added are further sources of such factors. These results do not concern the $z$-family; they came from reading Krisman's preprint.
* **Unconditional mod-4 classification for fifth-order $\psi_0, \psi_1, f_0, f_1$ (proved; `v235`, `v244`).** Matching exact indefinite Hecke–Rogers double sums for $\theta_4(0, q)\psi_0(q), \theta_4(0, q)\psi_1(q)$ (via two elementary Bailey pairs, Lemma P329) against the regularized holomorphic projection of $\theta_4(15\tau)\widehat{\mathcal{H}}(\tau) \in M_2(\Gamma_0(240), \chi_{60})$ (Sturm bound $D \le 480$ on $X_0(1200)$, Lemma P330) proves $c(\psi_0; n) \equiv H(60n - 1) + 2A_0(60n - 1)$ and $c(\psi_1; n) \equiv H(60n + 11) + 2B_1(60n + 11) \pmod 4$ (**Theorem 263**, proving Observation M98 of `v235`). Together with `v235` Lemma P313, this gives an unconditional mod-4 classification of all even coefficients across all 16 coprime residue classes mod 60 (**Theorem 246**, **Corollary 100**, **Corollary 106**), answering the fifth-order case of Chen and Garvan's question (*Adv. Math.* 398, 2022, §5).
* **Tenth-order mock theta functions $\phi_{10}, \psi_{10}$ modulo 4 and modulo 8 (proved; `v245`, `v247`).** Applying the same indefinite-Hecke–Rogers + holomorphic-projection machine to Ramanujan's tenth-order $\phi_{10}, \psi_{10}$ (via Choi's $\mathbb{Q}(\sqrt{5})$ double sums / two explicit $a = q$ Bailey pairs, Lemma P332) yields: (i) a complete elementary closed-form mod-4 classification for every $n \ge 0$ (**Theorem 264**, **Corollary 107**), completing all parity-type-$(1, 0)$ mock theta functions of Wang's list (*arXiv:2007.03664*) modulo 4; (ii) exact 8-dissection infinite product identities for all ten zero-shadow components ($\Phi_0, \Phi_1, \Phi_2, \Phi_4, \Phi_5$ and $\Psi_2, \Psi_3, \Psi_4, \Psi_6, \Psi_7$; **Theorem 265**, via Zwegers' Theorem 2.6 and the valence formula on $\Gamma = \Gamma_0(40) \cap \{d \equiv \pm 1 \pmod 5\}$, Sturm bound $B = 54$) and exact mod-8 congruences including $c(\phi_{10}; 24n + 8) \equiv c(\psi_{10}; 24n + 18) \equiv 0 \pmod 8$ (**Corollary 108**); (iii) exact $\mathbb{Q}(\sqrt{10})$ Hecke–Rogers identities for $\theta_4(0, q)\phi_{10,\mathrm{even}}(q)$ and $\theta_4(0, q)\psi_{10,\mathrm{even}}(q)$ (**Theorem 269**, **Corollary 110**, `v247`, via Zwegers completion + pole-clearing on $\Gamma' = \Gamma_0(80) \cap \{d \equiv \pm 1 \pmod 5\}$, valence bound $36$); and (iv) an unconditional mod-8 Hurwitz + Eisenstein + $\mathbb{Q}(\sqrt{5})$-Maass congruence on the genuine mock components $\Phi_6$ ($n = 8k+6$) and $\Psi_0$ ($n = 8k$) (**Lemma P333**, **Theorem 266**, via holomorphic projection of $\theta_4(5\tau)\widehat{\mathcal{H}}(\tau) \in M_2(\Gamma_0(80), \chi_{20})$), extended unconditionally to $n = 8k + 2$ ($\phi_{10}$) and $n = 8k + 4$ ($\psi_{10}$) via Sturm's theorem mod $2$ on $M_4(\Gamma_0(160))$ (**Lemma P336**, **Theorem 270**, **Corollary 111**, `v247`, closing Observation M101).

As far as we could find, the family as a whole, its exact formula, its frame under $\mathrm{SL}_2(\mathbb{Z})$, the volume rule and the passage from the sign twist ($z = -1$) to Ramanujan's functions ($z = 1$) are not in the literature; what we searched, and what we found to be known, is in [docs/novelty-markers.md](docs/novelty-markers.md). **We'd be glad to hear if they are.**

---

## Verification and editorial policy

* **Second-model checks.** Each addendum through `v269`, except `v2`, `v26`, `v27` (answers to stress tests), was rechecked with separate scripts (spot checks from `v37` on; from `v80` on mainly the parts without integrals), by Claude Opus 5.5, by Claude Fable 5.2 for `v254`–`v256`, and by Gemini Neon (high) for `v208`, in Arb ball arithmetic (python-flint), mpmath at 30–300 digits and exact integer arithmetic. The note at the top of each addendum says what was read and tested.
* **Adversarial stress tests.** Rounds 1–22 attacked the addenda through `v86`, selected intermediate chains, and (rounds 17–22 by Gemini Neon (high)) the entire `v143`–`v208` block; no proved claim was violated, and one numerical claim of `v48` about the counts failed in round 5 and was withdrawn in `v49`. Each round, and the list of addenda not yet stress-tested, is in [docs/stress-tests.md](docs/stress-tests.md).
* **Lean 4.** Part of the algebraic layer (over fields $K((s))$) and several analytic chains are formalised in `lean/` (183 statements, 150 completely proved): the Bringmann–Lovejoy–Rolen chains including the power-series proof of Theorem 103 (`v201`), the second family, the real-quadratic companions (`v206`–`v208`) and the $6k(k+1)$-component $\mathrm{SL}_2(\mathbb{Z})$ Maass vector on $\mathbb{H}$ (`v209`, Theorem 219); the parity term of the odd–even partitions (`v189`, `v190`, `v210`–`v213`) from the definition of $\mathrm{OE}(n)$ by its generating function without hypotheses, including Theorem 225 (`v212`, explicit cuts and $O(e^{0.994\sqrt n})$ error), Theorems 222–223 (`v211`, soft form), and the coefficient identification $a_j = \alpha_j, b_j = \beta_j$ (`v213`, Theorem 226, Corollaries 75–76), plus supporting lemmas in `v215`, `v216`, `v221`, `v224`; and the even-order radial limit of $F(z; q)$ (`v231`, Theorem 242). The status comes from `lean/lean-status.json`; the second model compares each Lean statement with the addendum in [docs/lean-review.md](docs/lean-review.md), and both feed the Lean column of the status table.
* **Status labels.** Every result in [docs/main-results.md](docs/main-results.md) is **proved**, **proved in part**, **numerical** (usually 15–50 digits) or **heuristic**. "Exact to $q^N$" is a series check that accompanies a proof, not a status. The analytic estimates were read but not checked line by line.
* **Corrections.** An addendum that turns out to be wrong, or is overtaken by a later one, is corrected where it stands; the commit says what changed and why, and the earlier wording is in the git history. The check notes and stress-test reports of the second model are not edited: they describe the text as it was when they were written (the rule is in `docs/psi-star-handoff.md` §5).

---

## How we got here

1. A growth test at 19 roots of unity scanned 8,869 single sums (`census/`); it found 25 mock theta functions, all identified, and among the bounded series the sign twists $\psi_1^*, \psi_0^*$.
2. Working out what they are gave identities, quantum modular laws with the tetrahedron volume, and exact state-integral formulas with Borel summability.
3. Generalising $z = -1$ to $z$ joined the sign twists to Ramanujan's functions at $z = 1$: the family $\mathfrak{F}(z, y; q)$, its $\mathrm{SL}_2(\mathbb{Z})$ cocycle, the passage below the real axis, the Maass forms at $y = q$ and the partition result at $y = -q^{1/2}$.
4. A second census of 6,327 double sums (`census2/`) found 24 rank-2 series without saddle volume, in four classes, among them $d_{1151} = \theta_4 \cdot f + 4R$.
5. A third census of one-parameter families ([`census3/`](census3/README.md), probing $F(z)$, $g_2(x, q)$, $g_3(x, q)$ across roots of unity and straddling the growth edges; polar map in [census3/map/census3-polar-v3.html](census3/map/census3-polar-v3.html)) uncovered the $a_0 \approx 0.10737$ threshold and the $\psi_1$ boundedness exception at $q \to e^{2\pi i \cdot 2/5}$, leading to the proved radial-growth laws of `v231` and `v233`.
6. Two papers read on 18 December 2026 gave results outside the family: Jang and Löbrich's on the radial limits of $g_3$ (their Conjecture 2.8 and the remaining cusps, `v238`, `v242`), and Krisman's preprint on irrationality exponents (extended to Euler's product, the other third-order mock theta functions and related series, `v239`, `v240`, `v243`).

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
