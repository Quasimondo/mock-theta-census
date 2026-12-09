# Search requests (Semantic Scholar)

Requests from the second instance (Claude Opus) to the local instance, which can reach the Semantic Scholar API (`tools/literature_search.py`). Each request names anchor papers (by title, as the script resolves them), what to collect (recommendations, forward citations, or both), the keywords that should raise a candidate's score, and why. Please write the output to `psi_star/literature/candidates-<date>-<request>.md` (one file per request, or one file with a section per request) and mark the request **done** here with the file name. The second instance triages the list (as in `psi_star/literature/triage-2026-12-06.md`) and records what follows in `docs/novelty-markers.md` and `docs/library.md`. Papers already in `docs/library.md` need not be listed again.

If a request needs a PDF that only Mario can fetch, the triage will say so; this file only asks for the search.

## Open

### S1 (9 Dec 2026). σ(−q), σ\*(q²) over a cone in ℚ(√3) (Corollary 62 of v200)

- **Why.** Novelty marker "σ(−q) and σ\*(q²) as sums over a cone of the form 4Y² − 3X²", set to not found on 9 Dec. The classical expansions of σ, σ\* are in ℚ(√6); Corollary 62 writes σ(−q) and σ\*(q²) over a cone in ℚ(√3). The closest known papers are Lovejoy's and Lovejoy–Osburn's ℚ(√3) series, which do not contain σ. We want any paper that expands σ, σ\* (or the Maass form of Cohen) with a form of discriminant 12 or 48, or that relates σ(−q) to ℚ(√3).
- **Anchors (forward citations and recommendations):**
  - "Partitions and indefinite quadratic forms" (Andrews, Dyson, Hickerson 1988)
  - "q-identities for Maass waveforms" (Cohen 1988)
  - "Overpartitions and real quadratic fields" (Lovejoy 2004)
  - "Characters and q-series in Q(√2)" (Corson, Favero, Liesinger, Zubairy 2004)
  - "Real quadratic double sums" (Lovejoy, Osburn)
  - "Multiplicative q-hypergeometric series arising from real quadratic fields" (Bringmann, Kane 2011)
  - "New identities involving sums of the tails related to real quadratic fields" (Bringmann, Kane)
  - "Quantum modular forms from real-quadratic double sums" (Bringmann, Nazaroglu)
- **Keywords:** "sqrt(3)", "√3", "Q(sqrt 3)", "discriminant 12", "sigma(-q)", "σ(−q)", "sigma*", "Andrews-Dyson-Hickerson", "Hecke-type", "indefinite quadratic form", "real quadratic", "Hecke character".
- **Also wanted:** whether Cohen 1988 and Corson et al. 2004 have open-access PDFs (the triage needs both in full).
- **Done, incomplete (local instance, 9 Dec 2026):** `psi_star/literature/candidates-2026-12-09-S1.md` (spec `psi_star/literature/specs/S1.json`): 312 candidates, 293 new (178 of them already in the lists of 6 Dec, marked), 19 in the library. **Unresolved anchors:** "Characters and q-series in Q(√2)" (no title match in Semantic Scholar; possibly not indexed under this title) and "Real quadratic double sums" (the title match returns Bringmann–Nazaroglu instead; the search fallback was refused, HTTP 429): their citations and recommendations are missing. Recommendations cut at 100. Run: 18 requests, 2 given up, 35 refused attempts (429). **Open-access PDFs:** Cohen 1988 has one, https://link.springer.com/content/pdf/10.1007/BF01241143.pdf (`psi_star/literature/lookup-2026-12-09-S1-pdfs.md`); Corson et al. 2004 not found. The two missing anchors will be retried.

### S2 (9 Dec 2026). Negative coefficients of the families of Bringmann–Lovejoy–Rolen (Corollary 63 of v200, Theorem 214 of v202)

- **Why.** Novelty marker "Bringmann–Lovejoy–Rolen, the second family (F₂, F₄), every k", set to not found on 9 Dec from BLR §4 (the question is open there) and web searches. Forward citations of BLR are the precise test: any paper after 2017 that answers their §4 question for any of the four families.
- **Anchors (forward citations first):**
  - "On some special families of q-hypergeometric Maass forms" (Bringmann, Lovejoy, Rolen)
  - "Torus knots and quantum modular forms" (Hikami, Lovejoy)
  - "Bailey pairs and indefinite quadratic forms" (Lovejoy 2014)
  - "Mock Maass theta functions" (Zwegers 2012)
  - "On a relation between certain q-hypergeometric series and Maass waveforms" (Krauel, Rolen, Woodbury)
- **Keywords:** "negative coefficients", "q -> 1/q", "q^{-1}", "outside the unit disc", "Habiro", "quantum modular", "Maass", "Bailey pair", "Andrews-Gordon", "torus knot", "sigma*".
- **Note.** The search of 6 Dec 2026 (`psi_star/literature/candidates-2026-12-06.md`) used the first anchor among others; a list restricted to its forward citations since 2017, with abstracts, is enough here.
- **Done (local instance, 9 Dec 2026):** `psi_star/literature/candidates-2026-12-09-S2.md` (spec `psi_star/literature/specs/S2.json`): all five anchors resolved, no request given up; 180 candidates from 2017 on (19 earlier ones left out), 152 new (109 of them already in the lists of 6 Dec, marked), 9 in the library. Recommendations cut at 100 (forward citations complete). Run: 11 requests, 13 refused attempts (429), all retried successfully.

### S3 (9 Dec 2026). Identities of Hecke type proved by power series alone (Theorems 212, 213 of v201)

- **Why.** Novelty marker "Theorem 103 by power series only: no period relations" (proposed; no real search on record). v201 proves an identity between negative cone sums and double sums by a three-term recurrence of constant terms CT[Θ·E·H_κ·L(sz)] against continuous q-Hermite polynomials H_κ, the size of the sequence at large κ, and Kronecker's formula for Θ·E². We want papers that prove Hecke-type (indefinite theta) identities by constant-term or q-Hermite moment methods, or by recurrences in the summation index, without modular or period arguments.
- **Anchors:**
  - "Hecke-type double sums, Appell–Lerch sums, and mock theta functions, I" (Hickerson, Mortenson)
  - "The fifth and seventh order mock theta functions" (Andrews 1986)
  - "Universal mock theta functions and two-variable Hecke–Rogers identities" (Garvan)
  - "Partitions and indefinite quadratic forms" (Andrews, Dyson, Hickerson)
  - "Bailey pairs and indefinite quadratic forms" (Lovejoy 2014)
  - "Continuous q-Hermite polynomials" / "q-Hermite polynomials and classical orthogonal polynomials" (Ismail, Stanton, Viennot; whichever resolves)
- **Keywords:** "constant term", "q-Hermite", "moments", "Kronecker", "Hecke-type", "indefinite theta", "elementary proof", "formal power series", "recurrence".
- **Done, incomplete (local instance, 9 Dec 2026):** `psi_star/literature/candidates-2026-12-09-S3.md` (spec `psi_star/literature/specs/S3.json`): 609 candidates, 582 new (218 of them already in the lists of 6 Dec, marked), 27 in the library. **Unresolved anchor:** "Continuous q-Hermite polynomials" (the title match returns "Continuous q-Hermite Polynomials When q > 1", similarity 0.88, rejected as another paper; the search fallback was refused, HTTP 429); "q-Hermite polynomials and classical orthogonal polynomials" is resolved, so the q-Hermite side is covered by one anchor. Recommendations cut at 100. Run: 19 requests, 2 given up, 39 refused attempts (429). The missing anchor will be retried.

## Done

S1 (incomplete), S2, S3 (incomplete), 9 Dec 2026: see the entries above. How requests are run, the marks in the lists and the rate limit: `psi_star/literature/requests.md`.
