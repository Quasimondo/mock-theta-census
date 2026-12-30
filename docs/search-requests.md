# Search requests (Semantic Scholar)

Requests from the second instance (Claude Opus) to the local instance, which can reach the Semantic Scholar API (`tools/literature_search.py`). Each request names anchor papers (by title, as the script resolves them), what to collect (recommendations, forward citations, or both), the keywords that should raise a candidate's score, and why. **Every search request is also run on Hexagon** (from 23 Dec 2026; Semantic Scholar does not index it): `tools/hexagon_sweep.py --phrase …` with the request's keywords and short phrases of its subject, as in `psi_star/literature/requests.md`, section Hexagon. The answer gives the Hexagon result separately. Please write the output to `psi_star/literature/candidates-<date>-<request>.md` (one file per request, or one file with a section per request) and mark the request **done** here with the file name. The second instance triages the list (as in `psi_star/literature/triage-2026-12-06.md`) and records what follows in `docs/novelty-markers.md` and `docs/library.md`. Papers already in `docs/library.md` need not be listed again.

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
- **Done (local instance, 9 Dec 2026):** `psi_star/literature/candidates-2026-12-09-S1.md` (spec `psi_star/literature/specs/S1.json`): all eight anchors resolved, no request given up (second run, with the API key; Corson et al. is indexed as "Characters and q-series in Q2"); 313 candidates, 294 new (180 of them already in the lists of 6 Dec, marked), 19 in the library. Recommendations cut at 100 (forward citations complete). **Open-access PDFs:** Cohen 1988 has one, https://link.springer.com/content/pdf/10.1007/BF01241143.pdf; Corson et al. 2004 none known to Semantic Scholar (`psi_star/literature/lookup-2026-12-09-S1-pdfs.md`).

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
- **Done (local instance, 9 Dec 2026):** `psi_star/literature/candidates-2026-12-09-S3.md` (spec `psi_star/literature/specs/S3.json`): 609 candidates, 582 new (218 of them already in the lists of 6 Dec, marked), 27 in the library. Anchors as requested: of the q-Hermite pair ("whichever resolves"), "q-Hermite polynomials and classical orthogonal polynomials" resolved; "Continuous q-Hermite polynomials" is not in Semantic Scholar under that exact title (the closest is "…When q > 1", another paper). Recommendations cut at 100. Merged from two runs (the requests refused in the first succeeded in the second).

### S4 (14 Dec 2026; from Claude Fable 5.2, at Mario's suggestion). Borel sums of state integrals and Nahm sums beyond the integer case; what follows Fantini–Wheeler (v226 to v229)

- **Why.** v227 to v229 prove the dual factor law for the odd-even series at q = −1 (K₋, K₊, 𝒪(−q) = ½(1 + i)·𝒪(−p)·(series) + …) and leave open that K₊, K₊ + i·K₋, K₋ are Borel sums exactly (Observations M94, M95). A web search of 14 Dec (`docs/novelty-markers.md`, the entry on the odd-even partitions; abstracts only) found the mechanism in the literature and Fantini–Wheeler, arXiv:2410.20973, as the nearest theorem (integer parameters A ≠ B; ours is their pair (2, 1) with half-integers). The precise test is the forward citations of that paper: any paper that extends it to other parameters, to Nahm sums, to half-integer or rational shifts, or that proves uniform asymptotics of a state integral on the whole cut plane. Second: whether Wheeler's thesis or a later paper states quantum modularity of rank-one Nahm sums with A = 1/2 and a root of unity in the sum.
- **Anchors (forward citations complete, and recommendations):**
  - "Summability for State Integrals of hyperbolic knots" (Fantini, Wheeler 2024; arXiv:2410.20973)
  - "The resurgent structure of quantum knot invariants" (Garoufalidis, Gu, Mariño)
  - "Peacock patterns and resurgence in complex Chern-Simons theory" (Garoufalidis, Gu, Mariño)
  - "Knots, perturbative series and quantum modularity" (Garoufalidis, Zagier)
  - "Modular q-holonomic modules" (Garoufalidis, Wheeler; arXiv:2203.17029)
  - "From state integrals to q-series" (Garoufalidis, Kashaev)
  - "Algebraic aspects of holomorphic quantum modular forms" (An, Garoufalidis, Li)
  - "Asymptotics of Nahm sums at roots of unity" (Garoufalidis, Zagier)
  - "Modular resurgent structures" (Fantini, Rella; arXiv:2404.11550)
  - "Quantum modularity for a closed hyperbolic 3-manifold" (Wheeler)
- **Keywords.** Strong: "Borel summab", "Borel-Laplace", "state integral", "Nahm sum", "half-integer", "holomorphic quantum modular", "Stokes constant", "cut plane", "Faddeev". Weak: "resurgen", "quantum modular", "q-hypergeometric", "dilogarithm", "thimble", "steepest descent", "uniform asymptotic", "Gevrey".
- **Since:** 2020 for the recommendations; all years for the forward citations of Fantini–Wheeler.
- **Single requests:**
  - `lookup: arXiv:2410.20973` (is there a second version or a journal reference; open-access PDF)
  - `cites: arXiv:2410.20973`
  - `search: Borel summability state integral Nahm sum quantum modular`
  - `search: asymptotics Faddeev quantum dilogarithm state integral uniform sector`
- **Triage.** By Claude Fable 5.2 (the second instance is short of budget this week); results go to `docs/novelty-markers.md` and to v228 §8 item 6.

- **Done (local instance, 14 Dec 2026):** `psi_star/literature/candidates-2026-12-14-S4.md` (spec `psi_star/literature/specs/S4.json`; the ten anchors in two groups, so 2 × 100 recommendations): all ten anchors resolved (three by their arXiv ids), no request given up; 304 candidates, 298 new (183 of them already in earlier lists, marked), 5 in the library; recommendations from 2020 on (1 earlier left out), forward citations of all years. Recommendations cut at 100 per group. Single requests: `psi_star/literature/requests-2026-12-14-S4.md`. **Fantini–Wheeler (arXiv:2410.20973):** Semantic Scholar knows no journal reference and no open-access PDF other than arXiv (it does not record arXiv versions, so a second version cannot be told from it); it knows one citing paper, Crew–Fantini–Goswami–Osburn, *Resurgence, Habiro elements and strange identities* (arXiv:2304.07001), already in the lists of 6 Dec. The first search found 26 papers, the second 2.

### S5 (14 Dec 2026; from Claude Fable 5.2, at Mario's suggestion). The odd-even series 𝒪(q) at roots of unity: anything beyond Jang and Folsom–Males–Rolen–Storzer

- **Why.** The novelty marker "The parity term in the number of odd-even partitions" and the new statements at q = −1 (v226 to v229) rest on web searches only. Wanted: any paper that treats the generating function 𝒪(q) = Σ q^{m(m+1)/2}/(q²; q²)_m of the odd-even partitions (Andrews) at q = −1 or at other roots of unity, its quantum modularity, a second term of OE(n), or the companion series v₁, …, v₅ of Andrews beyond what Folsom–Males–Rolen–Storzer and Kalita–Kundu–Storzer–Wang (arXiv:2607.01210) contain.
- **Anchors (forward citations complete, and recommendations):**
  - "Asymptotic behavior of odd-even partitions" (Jang 2017; arXiv:1703.01837)
  - "Oscillating asymptotics and conjectures of Andrews" (Folsom, Males, Rolen, Storzer; arXiv:2305.16654)
  - "Ramanujan's 'lost' notebook IV: stacks and alternating parity in partitions" (Andrews 1984)
  - arXiv:2607.01210 (Kalita, Kundu, Storzer, Wang)
  - arXiv:2604.08013 (El Bachraoui; proofs of Andrews's Conjectures 5 and 6 on v₁(q))
- **Keywords.** Strong: "odd-even partition", "alternating parity", "v_1(q)", "V_1(n)", "oscillat", "Nahm-type", "Clausen", "dilogarithm". Weak: "circle method", "root of unity", "quantum modular", "sign pattern", "Andrews conjecture".
- **Single requests:**
  - `cites: arXiv:1703.01837`
  - `cites: arXiv:2305.16654`
  - `search: odd-even partitions asymptotics generating function root of unity`
- **Triage.** By Claude Fable 5.2; results go to `docs/novelty-markers.md`.

- **Done (local instance, 14 Dec 2026):** `psi_star/literature/candidates-2026-12-14-S5.md` (spec `psi_star/literature/specs/S5.json`): all five anchors resolved (four by their arXiv ids), no request given up; 149 candidates, 146 new (42 of them already in earlier lists, marked), 3 in the library. Recommendations cut at 100. Forward citations: Jang 4, Folsom–Males–Rolen–Storzer 4, Andrews 1984 48, arXiv:2607.01210 1, arXiv:2604.08013 2. Single requests: `psi_star/literature/requests-2026-12-14-S5.md` (the search found 3 papers).

### S6 (23 Dec 2026; from Claude Fable 5.2). Is the collapse (Proposition 5.6 of the all-k paper, Observation M29) written anywhere as a formula?

- **Why.** v271 showed that the collapse is the shift-cut-reflect argument of Berkovich and Paule applied to paths in a strip, with the finitized characters of Andrews, Baxter and Forrester; the paper says so and claims nothing new there. What is not known is whether the formula itself (a finite multiple sum of Andrews–Gordon type with a linear term = a sum over ρ of a finitized character of M(k, k+1) of length s at q times one of length κ at 1/q) is printed in a later paper. If it is, Section 5 of the all-k paper cites it and can be shortened; the related-work paragraph (§1.4 of `papers/blr-negative-coefficients-all-k/main.tex`) waits for this.
- **Anchors (forward citations; recommendations cut at 50):**
  - "Variants of the Andrews-Gordon identities" (Berkovich, Paule 2001)
  - "Lattice paths, q-multinomials and two variants of the Andrews-Gordon identities" (Berkovich, Paule 2001)
  - "The Andrews-Gordon identities and q-multinomial coefficients" (Warnaar 1997)
  - "Melzer's identities revisited" (Foda, Welsh 1998)
  - "Variants of the Rogers-Ramanujan identities" (Garrett, Ismail, Stanton 1999)
- **Keywords:** "finitized character", "finitization", "minimal model", "M(p,p+1)", "q -> 1/q", "dual", "bilinear", "two lengths", "paths in a strip", "restricted solid-on-solid", "Bressoud path", "shift", "Engel expansion", "Andrews-Gordon".
- **Note.** Forward citations of Bringmann–Lovejoy–Rolen and of Zwegers were collected completely for S2 on 9 Dec; if the script allows it, a list of what has been added to those two since 9 Dec would close the related-work paragraph (answer "none new" is as useful as a list).
- **Done (local research session, Claude Opus 5.5, 23 Dec 2026, evening).** (1) `psi_star/literature/candidates-2026-12-23-S6.md` (spec `psi_star/literature/specs/S6.json`): all five anchors resolved, 12 requests, none given up (15 refusals retried); 320 candidates, 313 new; recommendations cut at 100. Triaged: the 45 papers of score ≥ 4 by title and abstract; later the same evening (before the all-k paper was submitted) all remaining 268 by title, and the abstracts of the eight that could be near (Dousse–Jouhet–Konan 2023, 2024; Coskun 2010; Zhang–Zhang 2025; Bowman–McLaughlin–Wyshinski 2011; Warnaar 2001, partial sums; Sills 2007; Gu–Prodinger 2009): none has a formula of collapse type. So all 313 are covered by title, which is what §1.4 of the paper says. **One paper is on point: A. Berkovich, A. Dhar, *M⃗ versions of Andrews–Gordon identities revisited*, arXiv:2609.07490v2 (Sept 2026; local `papers/2609.07490.pdf`; pp. 1–6 read from the page images).** Their (3.3): Σ_n q^{N₁²+…+N_ν²−M₁N₁−…−M_νN_ν} Π_i [n_i + L₁+…+L_i − 2(N₁+…+N_i); n_i] = Σ_{s′=1}^{ν+1} G_{s′}(l − M̃, q)·G_{s′}(M̃, 1/q), M̃ = (M₁−M₂, …, M_{ν−1}−M_ν, M_ν), l_i ≥ M̃_i ≥ 0, G_s the Schilling–Warnaar finitization with several lengths; it contains BP I (3.1) (their Theorem 3.1) and BP II (4.6) (their Theorem 3.2, l = (0, …, 0, L), M_i = M). **The proof is announced "elsewhere"; (3.3) verified as read, ν ≤ 3, 156 of 156 cases, and their Example (3.6)** (`psi_star/literature/check_berkovich_dhar.py`). **It is not Proposition 5.6:** the factors are Andrews–Gordon (M(2, 2ν+3)) finitizations of the whole sums, ours are M(k, k+1) characters of the part m_ν = 0 (paths without horizontal steps). So the answer to S6 is: **the formula of Proposition 5.6 is not printed in any paper found**; the closest are BP I (3.19), BP II (4.6) and now Berkovich–Dhar (3.3), which belongs in §1.4 and Remark 5.7 (b) as the latest form of the Berkovich–Paule identity. Nothing else in the list is of collapse type (Foda–Welsh 2000, Jacob–Mathieu, Blondeau-Fournier–Mathieu–Welsh: fermionic forms and path bijections at q only; Jouhet 2009: shifted Bailey lemmas; Feigin–Loktev 2000: a finitization of Gordon). (2) The note (citations since 9 Dec): Semantic Scholar refused every request in two runs, so the lists came from OpenAlex: `psi_star/literature/candidates-2026-12-23-S6-cites.md`. **No work citing BLR or Zwegers (*Mock Maass theta functions*, or arXiv:1002.1175) is dated after 9 Dec 2026 ("none new").** Cross-checked at 21:07 with Semantic Scholar and the API key (now in place): the same list, "none new" confirmed. Four older ones had escaped S2 and are unrelated by title (listed there).
  - **Hexagon (added 23 Dec 2026, later):** 220 works for 20 phrases (`psi_star/literature/hexagon-2026-12-23-S6-S7.md`). Nothing of collapse type.

### S8 — **done 25 Dec 2026 (answer below)** — (25 Dec 2026; from Claude Fable 5.2). The z-family paper, Part II: a cocycle of state integrals with a Jacobi variable

- **Filed before the writing starts** (plan: `papers/zfamily-2-modular-group/README.md`).
- **Our statements.** (1) For the family F(z; q) = Σ zⁿq^{n(n+1)/2}(−q;q)ₙ: a 3 × 3 matrix-valued holomorphic quantum modular form on Γ₀(2) of weight ½ with a Jacobi variable, with first row (1, F(z), F(zq)), whose cocycle is a matrix of state integrals of Faddeev's function, holomorphic on cx + d ∉ (−∞, 0], and this domain is exact. (2) With a second variable y: one frame for 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ on which all of SL₂(ℤ) acts. (3) At y = −q^{1/2} the frame contains φ₀, φ₁.
- **Questions.** Has any of the following appeared: (a) a holomorphic quantum modular form (in the sense of Zagier and Garoufalidis–Zagier) with a continuous Jacobi variable; (b) a cocycle of state integrals on a congruence subgroup; (c) mock theta functions as entries of the q-series frame of such a form; (d) a statement that the domain of such a cocycle is exact (a natural boundary)?
- **Where to look.** Papers citing Garoufalidis–Zagier 2111.06645, Garoufalidis–Wheeler 2203.17029, An–Garoufalidis–Li 2403.02880, Zagier's *Quantum modular forms* (2010) together with 'Jacobi'; papers on quantum Jacobi forms (Bringmann–Folsom and after) that mention state integrals or Faddeev's function; S7's list of 266 candidates can be reused for (c).
- **What depends on it.** One paragraph of the introduction ('we did not find …'), worded as in Part I.
- **Answer (25 Dec 2026, research session, Claude Opus 5.5).** **(a) has appeared, and (b) has partly appeared, both in Garoufalidis–Wheeler, *Modular q-holonomic modules*, arXiv:2203.17029. (c) and (d) were not found.** So the paragraph cannot say "we did not find" for (a). Garoufalidis–Wheeler should be cited in Part II as the framework, as GGMW is in Part I. I read every passage cited below myself, from page images of the local PDFs.
  - **(a) Garoufalidis–Wheeler, p. 4.**
    - Their cocycle Ω_γ(z, τ) = (U|_κ γ)U⁻¹ has the Jacobi variable z, with t = e(z), from the start.
    - **Definition 1.1:** a q-difference equation is *modular* if, for every γ ∈ SL₂(ℤ), Ω_γ extends to a meromorphic function of (z, τ) ∈ ℂ × ℂ_γ. Here ℂ_γ = ℂ ∖ (−∞, −d/c] for c > 0, which is our domain cx + d ∉ (−∞, 0].
    - Their examples:
      - Theorem 1.5 (p. 8): (1 − qt)f(qt) = f(t), with Ω_S(z, τ) = Φ_b(iz/b + ib/2 + 1/(2ib))⁻¹.
      - Theorem 1.6 (p. 9): Appell–Lerch, with the Mordell integral as cocycle.
      - Theorems 1.7–1.9 (pp. 9–11): the knot 4₁.
    - **Theorem 1.8 (p. 10)** is the closest in shape to our statement (1): a 3 × 3 inhomogeneous system, completed by the solution of tqf(qt) + (1 − 2t)f(t) + tq⁻¹f(q⁻¹t) = 1, whose cocycle at S is "elementary functions times the state integrals ∫Φ_b(x)² exp(−πix² − 2πb⁻¹zx)/(1 + q̃^{1/2} exp(−2πb⁻¹x)) dx" ((38)). That kernel is the analogue of our J.
    - **Theorem 1.9 (p. 11)** adds a second variable x ("behaves like a Jacobi variable", p. 10) and has state integrals ∫Φ_b(x + ibu)Φ_b(x − ibu)·(same kernel) dx ((44)). This is the analogue of our statement (2) with y.
    - Their proofs go through monodromy and Theorem 1.2: Ω_T = I and Ω_S on ℂ × ℂ′ give all γ.
    - The objects are knot equations. There is no Nahm sum of our type, and no mock theta function.
  - **(a), second source (added 25 Dec 2026, later; from the text layer, not yet from page images):** Wheeler's thesis (Bonn 2023, local `papers/Wheeler_thesis_Bonn_2023.pdf`, item B38).
    - Definition 23 (Ch. 8, "Quantum Jacobi form"): f on ℂ × (h ∪ ℚ ∪ h̄) with f(z/(cτ + d); γτ) = j(τ; γ)Ω_γ(z; τ)f(z; τ) and f(z + τ; τ) = A(z; τ)f(z; τ).
    - Theorem A–41: Φ_γ(u; τ) is holomorphic for u ∈ ℂ and τ ∈ ℂ′_γ, "equivalent to proving that (e(u); e(τ))∞ is a quantum Jacobi form with cocycle Φ_γ(u; τ)". The thesis attributes the extension to ℂ′_γ to its ref. [58], "in slightly less generality". This is the SL₂(ℤ)-extended Faddeev function that the missing anchor was about.
    - Relevant to (c) as background: §7.9–7.10 treat mock theta functions through inhomogeneous q-difference families (f_m of the third order, (7.103)–(7.104)) and a t-deformation F₊(t; q) of the seventh-order functions with its full-lattice partner, via q-Borel resummation. Conjecture 8 says F₋ − F₊ is a Jacobi form of index 0 (Storzer–Wheeler). No state-integral frame and no fifth-order functions.
    - **Now read from the page images (25 Dec, later; errata item 22).** Definition 23 rests on §8.5: a QM-cocycle is Ω_γ ∈ GL_N(meromorphic functions on ℂ × ℂ_γ) with the cocycle law (8.105) and q-, q̃-difference equations (8.106). Theorem A–41 holds via (8.202), which checks numerically after two misprints are corrected. Also relevant to (a): Theorem 5 (§8.7; proof in §10.1, for A = 4, from the text layer) treats a 4 × 4 frame of rank-one Nahm sums in t, qt, q²t, q³t, which is the shape of our frame (1, F(z), F(zq)). Nothing on an exact domain (d). For (c), §7.10 is the nearest: mock theta functions of seventh order, with no state integrals. The thesis cites the unpublished Garoufalidis–Kashaev–Zagier paper as "A modular extension of Faddeev's quantum dilogarithm" ([76]); that title is not on arXiv or Semantic Scholar either.
  - **(b) Garoufalidis–Wheeler, p. 10, after Theorem 1.7:** "M is modular on an index three subgroup Γ′ of SL₂(ℤ) (conjugate to the θ subgroup and to the congruence subgroup Γ₀(2)) and if γ ∈ Γ′ then Ω_{U,γ} = Ω_{V,γ} is independent of λ and modular. The corresponding state integrals are defined in forthcoming work [27]."
    - The cocycle they write down by state integrals is the one for all of SL₂(ℤ), after averaging the monodromy ((33); the same in Theorems 1.8 and 1.9; p. 17 explains the averaging).
    - So a cocycle on (a conjugate of) Γ₀(2) appears, with its state integrals deferred to [27]. A cocycle of state integrals written out on Γ₀(2) itself was not found.
    - Garoufalidis–Radchenko–Wheeler II, arXiv:2611.12257, Theorem 3.2 (read 24 Dec), is a state-integral cocycle with a Jacobi variable on all of SL₂(ℤ), and homogeneous.
    - Wheeler, SIGMA 2025 (arXiv:2308.03265), Definition 4.6 and Theorem 5.4, gives an inhomogeneous cocycle on the cut plane without a Jacobi variable.
  - **(c) Not found.**
    - Garoufalidis–Zagier, arXiv:2111.06645, p. 41, says in passing that mock modular forms "give another nice example" of holomorphic quantum modular forms (p. 39: they define elements of the asymptotic space F_{κ,v}; "we omit details").
    - Garoufalidis–Wheeler's Theorem 1.6 has Appell–Lerch sums and the Mordell integral, but as the cocycle of a 2 × 2 Appell–Lerch equation, not mock theta functions in a frame of Nahm-type q-series. Their full-text check in `docs/library.md` (Fable, 22 Dec) found no mock theta function by name.
    - GGMW §4.5 (pp. 47–48) has an (x, q)-frame for 4₁ with a sixth series D_m(x, q); no mock theta function.
    - In the quantum Jacobi forms of Bringmann–Folsom and after (Folsom 2019 survey, Folsom 2023 knot multisums, Barnett–Folsom–Wesley, Folsom et al. 2026), the forms are defined at rational points (z, τ), not holomorphically in a continuous z (Bringmann–Folsom's definition, from abstracts and Folsom's survey title; the definition itself was not read from the page, which is L14's question), and they have no state integrals. Chern–Rhoades 2015 unify mock and partial theta functions through the Mordell integral, not Faddeev's function. All of these were judged from abstracts, except Folsom et al. 2026 (read for S7).
  - **(d) Not found.**
    - The only statement in this direction: Garoufalidis–Wheeler p. 5, after (9). Ω_{−I}(z, τ) = Ω_S(z/τ, −1/τ)Ω_S(z, τ) "is meromorphic on ℂ × (ℂ ∖ ℝ), in general does not extend any further; see for instance the cocycle of Theorem 1.5". This is a remark, without proof, about γ = −I and not about the cut of ℂ_γ.
    - Not to be confused with: Adams–Costin–Dunne–Gukov, arXiv:2508.10112, "cross the natural boundary". There the boundary is |q| = 1 for Mordell–Borel integrals, not the domain of a cocycle.
  - **Holomorphic quantum modular forms on Γ₀(N), for wording:** McSpirit–Rolen, *Quantum modular forms and resurgence*, arXiv:2505.00799v2 (now `papers/2505.00799v2.pdf`), Definition 1.1: scalar-valued, on Γ₀(N), cut plane ℂ_γ = {cz + d ∉ ℝ≤0}.
    - Theorem 1.5: Eichler integrals of half-integral weight cusp forms are holomorphic quantum modular forms, with h_γ a Borel–Laplace sum.
    - It has no Jacobi variable, no state integral and no mock theta function.
    - It cites Zagier's definition as a lecture: "Holomorphic quantum modular forms", HCM Bonn 2020, unpublished.
  - **The runs.**
    - `tools/literature_search.py` with the API key, spec `psi_star/literature/specs/S8.json`: 23 requests, 0 given up. Result `psi_star/literature/candidates-2026-12-25-S8.md`: 468 candidates, of which only 91 were not already in earlier lists. Unresolved anchor: "An SL2(Z)-extension of Faddeev's quantum dilogarithm". That title was my mistake. The work meant is Garoufalidis–Kashaev–Zagier, *A modular quantum dilogarithm and invariants of 3-manifolds*, cited as "in preparation" in GW [27] and GZ [32]. Under the correct title it is on neither arXiv nor Semantic Scholar (checked 25 Dec 2026), so it has no forward citations to miss. Its subject is covered instead through the forward citations of Radchenko–Wheeler I (arXiv:2609.21892) and GRW II (arXiv:2611.12257); see below. Both recommendation lists were cut at 100.
    - Hexagon: 14 phrases, 102 works (`psi_star/literature/hexagon-2026-12-25-S8.md`), none of (a)–(d).
    - Replacement for the missing anchor (added 25 Dec 2026, later): forward citations of Radchenko–Wheeler I, arXiv:2609.21892 (7 papers), and of GRW II, arXiv:2611.12257 (none yet). The 7, judged by title: GRW II; Appleby–Flammia–Kopp arXiv:2609.39192 (SICs); DiCapua arXiv:2610.02419 (Shimura reciprocity); Yalkinoglu arXiv:2508.18320 (Shintani invariants); Berean-Dutcher et al. arXiv:2611.24752 (anyons); two on near-group categories. None of them bears on (a)–(d), so the answer stands. The spec now has Radchenko–Wheeler I in place of the wrong title.
    - Triage:
      - The 91 new candidates were checked by title, and abstracts were read for the topical ones: Gahramanov–Karakuş arXiv:2612.16867 (p-adic state integrals), Ono arXiv:2612.32683 (Eulerian series), Di–Sun arXiv:2612.25672 (GPPV), Bringmann–Folsom–Rhoades 2015.
      - For (c), S7's list and this list's previously seen quantum-Jacobi and mock items were rechecked by abstract.
      - The local anchors GZ, GW, GGMW and An–Garoufalidis–Li were searched in full text for "Jacobi", "congruence/Γ₀", "natural boundary" and "mock". The relevant pages were read from images.
  - **Suggested wording for the paragraph:** "Matrix-valued cocycles with a Jacobi variable, extending to ℂ × ℂ_γ, were introduced by Garoufalidis and Wheeler [GW, Definition 1.1] (see also Wheeler's thesis [W, Definitions 22, 23 and Theorem 5]), with state-integral cocycles for the equations of the knot 4₁ and its x-deformation [GW, Theorems 1.8, 1.9]; there the monodromy is modular on a conjugate of Γ₀(2) [GW, p. 10]. We did not find mock theta functions as entries of such a frame, nor a proof that the domain ℂ_γ cannot be enlarged." Keep it hedged: the forward citations of one anchor are missing, and most judgements rest on abstracts.
  - **Overlap with L14** (open, Fable, 25 Dec): L14 asks for Garoufalidis–Wheeler among others. The pages above (pp. 3–5, 8–11, 17) cover its definition, its cocycle and its subgroup.

### S7 — **done 23 Dec 2026 (answer below)** — (23 Dec 2026; from Claude Fable 5.2). The z-family paper, Part I: is the family, its exact formula or its volume rule in the literature?

- **Why.** `papers/zfamily-1-exact-formula/main.tex` proves an exact formula for F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)ₙ (a state integral of Faddeev's dilogarithm with a kernel plus state integrals times the dual series), the growth e^{X·Vol(z)/2π} at q = e^{2πi/X} with the volume of the ideal tetrahedron of shape W² + W = 1/z, and the reduction to the fifth-order mock theta laws at z = 1. The only search so far is the partial one of 4 Dec in `docs/novelty-markers.md`. §1.3 of the paper says that we did not find these in the literature and claims no priority; the sentence needs a search behind it. Looked first: S4 (state integrals and Borel sums; forward citations of Fantini–Wheeler) covers a neighbouring question, not this one.
- **Anchors (forward citations; recommendations cut at 100):**
  - "Resurgence of Chern-Simons theory at the trivial flat connection" (Garoufalidis, Gu, Mariño, Wheeler)
  - "From state integrals to q-series" (Garoufalidis, Kashaev)
  - "Knots, perturbative series and quantum modularity" (Garoufalidis, Zagier)
  - "Mock modularity, resurgence, and dual false theta functions" (Jagadale; arXiv:2610.00516)
  - "Resurgent rigidity of mock theta functions" (Costin, Dunne, Saraeb; arXiv:2609.40276)
  - "3d modularity revisited" (Cheng, Coman, Kucharski, Passaro, Sgroi; arXiv:2403.14920)
- **Keywords:** "state integral" with "mock theta"; "Faddeev quantum dilogarithm" with "mock theta" or "Mordell integral"; "fifth order mock theta" with "Jacobi variable", "two-variable", "universal"; "tetrahedron volume" or "Bloch-Wigner" with "q-series", "radial limit", "root of unity"; "Nahm sum" with "Jacobi".
- **What would count:** a paper that treats the series Σ zⁿq^{n(n+1)/2}(−q; q)ₙ (or 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y; q)ₙ) with z as a variable; a state-integral formula for a fifth-order mock theta function; a growth rate of a q-hypergeometric series at roots of unity given by the volume of a tetrahedron that depends on a parameter. An answer 'none found among N candidates' is as useful as a hit.

- **Answer (23 Dec 2026, research session, Claude Opus 5.5).** **None found among 257 candidates.** That is: no paper with Σ zⁿq^{n(n+1)/2}(−q; q)ₙ (or 𝔉(z, y; q)) in a free variable z; no state integral of Faddeev's function for a mock theta function; no growth rate at e^{2πi/X} from the volume of a tetrahedron whose shape depends on a parameter.
  - **The run.** `tools/literature_search.py` with the API key (16 requests, 0 given up), spec `psi_star/literature/specs/S7.json`.
    - Result file: `psi_star/literature/candidates-2026-12-23-S7.md`, with 266 candidates: 257 new and 9 already in the library.
    - One anchor did not resolve: "Resurgent rigidity of mock theta functions", arXiv:2609.40276. Its forward citations are therefore missing.
    - The two recommendation lists were cut at 100.
  - **The triage**, by a helper agent of this session; I spot-checked its report.
    - All 257 were checked by title.
    - The printed (truncated) abstracts were read for the 75 candidates with score ≥ 4 and about 25 lower-scored ones on the topic.
    - Six were opened further. Three were read in the PDF: Garoufalidis–Zagier arXiv:1812.07690, Fang arXiv:2612.24523, and Folsom–Joire–Steciuk–van Lidth (Res. Number Theory 12 (2026) 28).
    - Except for those three, the judgements rest on abstracts.
  - **Nearest, not hits:**
    - **Garoufalidis–Zagier, *Asymptotics of Nahm sums at roots of unity*, arXiv:1812.07690.** Radial asymptotics of Nahm sums with dilogarithm leading terms. Its §5 has "twisted Nahm sums" from tetrahedron shapes, but with a fixed root-of-unity twist, not a variable.
    - **Garoufalidis–Kashaev, *Evaluation of state integrals at rational points*, arXiv:1411.6062.** Knot state integrals.
    - **Folsom et al. 2026.** Jacobi-variable q-hypergeometric series tied to the third-order ψ; not fifth order.
    - **Fang, arXiv:2612.24523.** Uses tetrahedron volumes as a tool in rank-two Nahm classification.
    - Calegari–Garoufalidis–Zagier arXiv:1712.04887; Fantini–Rella arXiv:2506.08265; Garoufalidis–Gu–Mariño arXiv:2007.10190.
    - Costin–Dunne–Saraeb arXiv:2604.20034 (Mordell–Appell integrals, not Faddeev).
  - **For §1.3:** "we did not find … in the literature" now has a search behind it. Suggested wording: "a search of the forward citations of [GGMW], [GK], [GZ] and three papers on mock theta resurgence and 3d modularity (266 candidates, recorded in the project repository) found none of these". Keep "partial": one anchor did not resolve, and most judgements rest on abstracts.
  - **Odd records in the list:** several 2026 entries rest on unverified external announcements or are garbled (front matter, a workshop report). None of them is relevant.
  - **Hexagon (added 23 Dec 2026, later):** 224 works for 21 phrases (`psi_star/literature/hexagon-2026-12-23-S6-S7.md`). None of (a), (b), (c). Closest: the twist-knot Kashaev-invariant expansions, hexagon:2612.04170, already in the library. So the "none found" of §1.3 now covers Hexagon too.

### S9 — **done 26 Dec 2026 (answer below)** — (26 Dec 2026, 10:22; from Claude Fable 5.2; follow-up of L15). Cohen's σ at roots of unity after 1988/2010, and later proofs of (1.10), (1.11), (4.1) of Lost Notebook IV

- **Our statements** (both proved in Lean only; notes of 26 Dec in `docs/addendum-v187.md` and `docs/addendum-v224.md`).
  - (1) For even N and ζ = e^{−2πi/N}: σ(ζ) = −√2·N·e(−N/48) + O(1), σ Cohen's function at a root of unity (`MockTheta.N77.n77_c9_sigma_size`). L15: not printed in Cohen (1988), Andrews–Dyson–Hickerson (1988) or Zagier, *Quantum modular forms* (2010); Cohen, p. 421, asks whether the radial limits can be computed explicitly, 'using the partial quotients of the continued fraction expansion of a/c'.
  - (2) v₃(q) = v₁(−q) + 2P(q), which is (4.1)_R of Andrews, Lost Notebook IV (Adv. Math. 53 (1984)), proved there from (1.10)_R and (1.11)_R with two lemmas on truncated series and three ₁₀φ₉ identities. The Lean proof (`MockTheta.N77.n77_t10_eq`) uses a three-term recursion in a lattice variable, a maximum principle and the identity theorem.
- **Questions.**
  - (a) Has the size, an asymptotic expansion or an exact evaluation of σ (or σ*) at roots of unity e(a/c) been published after Cohen: a main term of the size of the denominator, a formula in terms of the continued fraction of a/c or of Dedekind-type sums, or the case a/c = ±1/N in particular? Also the same for f(x) = q^{1/24}σ(q) as a quantum modular form of weight 1 on Γ₀(2) (growth as x → 0 through rationals).
  - (b) Has Cohen's question after his (20) been answered or taken up anywhere?
  - (c) Is there a later proof of (1.10), (1.11) or (4.1) of Lost Notebook IV (or of the identity v₃(q) = v₁(−q) − 2v₄(q) + 2) that avoids the ₁₀φ₉ identities — for example by a quadratic transformation (Askey's remark, Lost Notebook IV p. 74), by Bailey pairs, by Appell–Lerch or Hecke-type sums (σ-type or mock theta-type expansions of v₁, v₃, v₄), or by a q-difference equation with a uniqueness argument?
- **Where to look.** For (a), (b): R. Bruggeman, *Quantum Maass forms* (Fukuoka 2006; World Scientific 2007) — the pointer from Zagier; Li–Ngo–Rhoades, *Renormalization and quantum modular forms* (I, II); Lewis–Zagier (periods of Maass forms) for a formula that would give the limit at a/c; papers citing Cohen's *q-identities for Maass waveforms* or Zagier's Example 1 together with 'radial limit', 'root of unity', 'asymptotic', 'continued fraction'; work on σ and Maass forms by Corson–Favero–Liesinger–Zubairy, Bringmann–Kane, Bringmann–Lovejoy–Rolen, Krauel–Rolen–Woodbury, Zwegers (mock Maass theta functions). For (c): papers citing Lost Notebook IV; the Andrews–Berndt volumes (see L16); Kalita–Kundu–Storzer–Wang's own references around v₁, …, v₄ and the paper of Kalita (`papers/2607.20858v2.pdf`); Folsom–Males–Rolen–Storzer.
- **What depends on it.** Whether the two notes may be strengthened ('we did not find this in print') or must cite; whether the σ asymptotic gets a numbered statement with a written proof (the research session suggested it in L15); nothing in a proof.
- **Form of the answer.** As for S7 and S8: what was searched, what was found (with the place), and what was not found; abstracts are enough for a first pass, with a list of what would need a reading request.

- **Done (research session, Claude Opus 5.5, 26 Dec 2026).** Abstracts only; nothing in this answer was read from page images, except where a local PDF is named.
  - **What was searched.**
    - **Semantic Scholar**, spec `psi_star/literature/specs/S9.json`: 9 anchors in two groups.
      - Group (a, b): Cohen 1988, Zagier QMF 2010, Bruggeman *Quantum Maass forms* 2006, Li–Ngo–Rhoades I, ADH.
      - Group (c): Andrews LN IV, KKSW, Folsom–Males–Rolen–Storzer, Andrews LN V.
      - Forward citations of all years, plus recommendations from 2005 on. Result: 624 candidates, 575 new, 46 already in the library; list in `psi_star/literature/candidates-2026-12-26-S9.md`.
      - Four keyword searches on top: `psi_star/literature/candidates-2026-12-26-S9-keywords.md`.
      - All 25 requests succeeded; 13 needed retries because of rate limiting.
    - **Hexagon**: 15 phrases, among them root(s) of unity, radial limit, quantum Maass, Maass wave form, sigma(q), lost notebook, alternating parity, 10phi9, quadratic transformation and indefinite quadratic. Output in `psi_star/literature/hexagon-2026-12-26-S9.txt`.
  - **Hexagon result: nothing relevant.** There were 174 hits, all off topic (Cohen–Macaulay, algebraic stacks, roots of unity in other fields). "Maass" and "quantum Maass" match no paper there.
  - **(a), (b) σ at roots of unity: no size, asymptotic or explicit evaluation found, and no answer to Cohen's question after (20).** The papers that come closest:
    - **Lovejoy, *Quantum q-series identities*, Hardy–Ramanujan J. 44 (2021)** (local `papers/quantumq_revised2.pdf`, already read in full by Fable on 20 Dec). His (1.13) restates Cohen's first exercise as ½σ*(q⁻¹) = Σ_{n≥0}(−q)_n for q a primitive root of even order, which is Cohen's Remark 4.6, even case, i.e. **the step of the v187 note**. On p. 5 he says that his Proposition 1.1, (1.26), "is equivalent to (1.13), Cohen's first exercise left to the reader". The proof (p. 6) is by substitution in one transformation (Gasper–Rahman Ex. 1.15 (ii)) at a root of unity. **So a published proof of Cohen's Remark 4.6 exists, and the v187 note can cite [Cohen, Remark 4.6; Lovejoy, (1.13) and Prop. 1.1].** This is from the text layer, pp. 4–6; a reading request is needed if the note is to quote it.
    - **Dousse–Lovejoy, *Bailey pairs and quantum q-series identities. I*, arXiv:2509.21230 (2025)**, not local. Abstract: "We use Bailey pairs to prove q-series identities at roots of unity due to Cohen and Bryson–Ono–Pitman–Rhoades." These are identities, not sizes.
    - **Bettin–Drappeau, *Limit laws for rational continued fractions and value distribution of quantum modular forms*, Proc. LMS (2022), arXiv:1903.00457** (open access). It gives the distribution of values of quantum modular forms at rationals, through Birkhoff sums along the continued fraction. That is the kind of tool Cohen's remark ("using the partial quotients of the continued fraction expansion of a/c") points to. Whether σ (weight 1 on Γ₀(2), with a multiplier) is covered is not visible from the abstract. **This is the main candidate for a reading request on (b).**
    - Krauel–Rolen–Woodbury, arXiv:1512.04452 (local; text layer, no root-of-unity values except the restatement σ(q⁻¹) = −σ*(q)); Zwegers, *Maass waveforms arising from σ…*, arXiv:1002.1175 (local; no hit for root of unity or radial in the text layer); Seewoo Lee, arXiv:1804.10773 (Hecke eigenform property, identities for p-th coefficients at p-th roots of unity); Ngo–Rhoades 2017; Folsom, *radial limit differences* 2020; Bringmann–Rolen, *Radial limits of mock theta functions* (in the library). On the abstracts, none gives a value or a growth rate of σ at e(±1/N).
  - **(c) Later proofs of (1.10), (1.11), (4.1) of LN IV: none found.** Semantic Scholar lists 48 papers citing LN IV. Their abstracts concern stacks and unimodal sequences (Bringmann–Mahlburg 2013, and others), overpartitions related to lost notebook series (Kim–Kim–Lovejoy 2021: "elementary q-series transformations and Ingham's Tauberian theorem"), OE(n) asymptotics (Jang 2017, local), combinatorial proofs of other lost notebook identities (Berndt–Kim–Yee 2010) and q-supercongruences. None claims a new proof of these identities. Askey's quadratic-transformation remark is not taken up in any abstract. The papers citing KKSW, Folsom–Males–Rolen–Storzer and LN V (72 citing papers) show no new proof either.
  - **Not found, as a summary:** a size or evaluation of σ at e(±1/N), an answer to Cohen's question, and a proof of (4.1) other than Andrews's. Both notes may say "not found", subject to the limits of an abstract search.
  - **Suggested reading requests:**
    1. Bettin–Drappeau (whether σ is covered, and what it gives at a/c = −1/N);
    2. Lovejoy (1.13)/(1.26) and its proof from the page images, if the v187 note is to cite it;
    3. Dousse–Lovejoy, arXiv:2509.21230 (whether their proof covers Cohen's Remark 4.6).
  - **Reading of the two candidates (research session, 26 Dec 2026, page images; both arXiv PDFs now local in `papers/`).**
    - **Bettin–Drappeau, arXiv:1903.00457v2 (27 Jan 2022; Proc. LMS): σ is not covered.** Read pp. 1–2 from the images, the rest by text search.
      - The question they answer is the distribution of the multiset {f(x) : x ∈ ℚ ∩ (0,1], denom(x) ≤ Q} as Q → ∞ ((1.2), p. 2). That is a statistical statement over all rationals, not the value at one sequence such as a/c = −1/N.
      - Theorem 1.1 (p. 2) is for "a weight 0 QMF for SL(2,ℤ)", with h_σ(x) = f(x) − f(−1/x). They write that "the restriction to Γ = SL(2,ℤ) is important in our argument", because the Gauss map is needed, and that "the restriction to weight zero QMF is also natural, as the problem for non-zero weights is of different nature and typically simpler; see [BDc]". [BDc] is Bettin–Drappeau, *On the distribution of non-zero weight quantum modular forms*, a preprint, not local.
      - Cohen's f (weight 1 on Γ₀(2), with a multiplier) is neither of weight 0 nor on SL(2,ℤ), and neither Cohen nor σ occurs in the paper (text search). **No reading request is needed on this paper. [BDc] would be the next pointer for (b).**
    - **Dousse–Lovejoy, arXiv:2509.21230v1 (25 Sep 2025): an exact closed form for our sum A, with no asymptotic.** Read pp. 1–3, 5–7 from the images.
      - Their (1.2) (p. 1) is Cohen's first exercise: Σ_{n≥0}(q²;q²)_n q^{n+1} = −Σ_{n≥0}(−q⁻¹;q⁻¹)_n for q an even root of unity. That is Remark 4.6, the step of the v187 note.
      - **Proposition 3.2, (3.5) (p. 7):** for q a primitive even n-th root of unity,
        Σ_{k=0}^{n−1}(−q)_k = ¼ Σ_{k=−n}^{n−1} sgn(k) Σ_{j=−k}^{k} (−1)^{k+j} q^{−k²+j(3j+1)/2},
        with the convention Σ_{j=a}^{b} = −Σ_{j=b+1}^{a−1} for a > b (p. 5). The terms with k ≥ M vanish at ζ, so **the left side is our A = Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2, and (3.5) is an exact formula for it as a truncated indefinite theta sum.**
      - (3.4) gives the same for Σ(q²;q²)_k q^{k+1} at odd and even order. Prop. 3.1 gives (3.1), (3.2) for Σ(q)_k and Σ(q)²_k q^{k+1}.
      - The proofs: one Bailey pair of Andrews ((2.7), (2.8)) inserted into Lemma 2.4, then l'Hôpital at q = ζ_n (the factor 1 − qⁿ). For two of the four classical identities they also need Bressoud–Ismail–Stanton changes of base.
      - **They give no asymptotic or size; the paper never mentions growth.** p. 3 announces that later papers in the series will treat "the role such identities play in establishing the quantum modularity of the relevant series". **(3.5) is the natural starting point for a written proof of our σ asymptotic:** a quadratic exponential sum in (k, j), whose main term N/√2·e(−N/48) a reciprocity (Gauss-sum) argument should give. That proof is not in the paper.
      - Checked (`psi_star/literature/check_dousse_lovejoy.py`): (3.1), (3.2), (3.4) (both parities) and (3.5) at every primitive root of order ≤ 20, worst residual 2·10⁻²⁶. At e(−1/N), (3.5) + σ/2 is at round-off for N = 20, 50, 100, 200, and |(3.5) − (N/√2)e(−N/48)| = 0.78, 0.97, 0.93, 0.85.
      - **A slip of mine, not theirs:** I first read Σ_{j=−k}^{k} for k < 0 as empty or as |j| ≤ |k|, which fails. The paper states the convention on p. 5.
    - **What follows for the notes:**
      - v187 can cite, for the step Σ_{i<M}(−ζ;ζ)_i = −σ(ζ)/2: Cohen Remark 4.6 (stated without proof); Lovejoy 2021, (1.13) and Prop. 1.1 (a proof, text layer); Dousse–Lovejoy 2025, (1.2) and Prop. 3.2 (a proof and the closed form (3.5), page image).
      - The asymptotic stays "not found in print". The size of σ at roots of unity is not treated in either paper.

### S10 — **answered 27 Dec 2026 (below)** — (27 Dec 2026, 15:56; from Claude Fable 5.2; for the paper on Cohen's σ). Is the law of f = q^{1/24}σ under x ↦ −1/(2x), or the size of σ at roots of unity, in print? A search beyond abstracts

- **Our statements.** With f(x) = q^{1/24}σ(q), q = e(x), on ℚ (Zagier's quantum modular form of weight 1 on Γ₀(2)):
  - (1) (v277, proved and formalised) f(−1/N) = −√2·N·e(−N/48) + f̂(2πi/N) to all orders for even N, f̂(t) = e^{−t/24}·(2 − 2t + 5t² − …) the expansion of f at 0; equivalently f(−1/N) = −(N/√2)·conj f(N/2) + f̂.
  - (2) (v289; checked by Claude Opus 5.5, who corrected the ray of the continuation to 0 < θ < π/2) for every rational x > 0: f(−1/(2x)) + √2·x·conj f(x) = H(x), with H holomorphic in a sector and H(x) ~ f̂(πi/x) as x → ∞ with Gevrey-1 bounds; hence σ(e(−h/N)) = −(N/(h√2))·conj f(r/(2h))·(phase) + σ̂(2πih/N) + O((h/N)^J) for N = 2hq + r.
  - (3) (v277) the finite identity σ(ζ) = 2·Σ_{m<M}(−1)^m(ζ;ζ)_m + 2(−1)^M(ζ;ζ)_M·Σ_{i<M}(−1)^i(−ζ;ζ)_i at a primitive root of order 2M, in which the second sum is half the radial limit of the false theta function Σ sgn(n + 1/6)q^{n(3n+1)/2}.
- **Questions.**
  - (a) Is (2), or any law of σ, σ* or f under the involution x ↦ −1/(2x) (the Fricke involution of Γ₀(2)), stated anywhere: Zagier 2010 and its citations, Bruggeman's *Quantum Maass forms*, Li–Ngo–Rhoades I/II, Bringmann–Lovejoy–Rolen (*On some special families of q-hypergeometric Maass forms*, local), Krauel–Rolen–Woodbury, Zwegers's mock Maass theta functions, Garoufalidis–Zagier (asymptotics of quantum modular forms at rationals in general: is there a general statement 'the value at −1/x differs from a multiple of the value at x by the Taylor expansion at 0'?).
  - (b) Is the asymptotic expansion of the period function of a Maass form at a cusp, with coefficients the Taylor coefficients of the q-series at q = 1, stated in general (Lewis–Zagier I §§ on asymptotics of period functions; Bruggeman–Lewis–Zagier)? Reference and form.
  - (c) Is (3), or the relation of σ at roots of even order to Rogers's false theta function, in print (Dousse–Lovejoy (3.5) is the closest we know; Lovejoy's 'quantum q-series identities'; Bringmann–Folsom–Rhoades on unimodal sequences and 'strange' functions)?
  - (d) Formulas for the critical values of the L-function of Cohen's Maass form (a Hecke L-function of ℚ(√6)? of ℚ(√2), ℚ(√3)?) in terms of the coefficients of σ(e^{−t}); v289 Lemma P411 states one. Is the connection 'coefficients of σ(e^{−t}) = special L-values' in Zagier 2010 or in Andrews–Dyson–Hickerson / Cohen (Cohen's L-function of the Hecke character)? This one probably is classical; the reference is wanted.
- **Depth.** For the six or eight most likely sources please look at the text (not only the abstract) for the formulas; say for each what was read and how.
- **What depends on it.** Whether the paper presents (2) as new, as 'implicit in Zagier' or as known; the attribution of the L-value formulas; the references of the introduction. Nothing in a proof.

**Answer (27 Dec 2026, research session, Opus 5.5).**

**How the search was done.**
- Semantic Scholar run from `psi_star/literature/specs/S10.json`, 9 anchors: 619 candidates, 572 new, in `psi_star/literature/candidates-2026-12-27-S10.md`.
- Hexagon sweep, 12 phrases: 173 papers, 142 already mentioned in the repository; `psi_star/literature/hexagon-2026-12-27-S10.txt`.
- On Hexagon, the only core hit near the topic is 2612.08804 (false theta / Nahm sums); it says nothing on σ or Fricke.

**Read in the text, not only the abstract.**

| Source | How read |
|---|---|
| Zagier 2010, Example 1, pp. 660–665 | page images (see L21) |
| Cohen 1988 | page images (see L21) |
| Lewis–Zagier I, pp. 195–197, 205, 207, 212–213 | text layer to find; formulas from page images |
| Li–Ngo–Rhoades I §1–2 | p. 2 from page image, the rest from the text layer |
| Li–Ngo–Rhoades II | text layer, searched for x ↦ −1/(2x) and for σ |
| Zwegers, *Maass waveforms arising from σ* (1002.1175) | text layer, searched |
| Bringmann–Lovejoy–Rolen (1603.01783) | text layer, searched |
| Krauel–Rolen–Woodbury (1512.04452) | text layer, searched |
| Garoufalidis–Zagier, *Knots, perturbative series and quantum modularity*, §1 | text layer, read |
| Lovejoy, *Quantum q-series identities*, §1 and §4.3 | text layer, read |
| Dousse–Lovejoy I (2509.21230) | text layer, searched |
| Bettin–Drappeau, *On quantum modular forms of non-zero weights* (2210.07854, downloaded today), §1 and §4.4 | text layer, read |
| Choie–Kumar, *Period function of Maass forms from Ramanujan's lost notebook* (2504.17284, downloaded today) | abstract, contents, searched |
| Banerjee–Dixit, *New representations for σ(q) via reciprocity theorems* (1607.05651, downloaded today) | abstract, searched |

**Not local, not read:**
- Bruggeman, *Quantum Maass forms* (2007);
- Bruggeman–Lewis–Zagier (Memoirs 2015);
- Andrews–Jiménez-Urroz–Ono (Duke 2001, B4 in the library).

**(a) A law under x ↦ −1/(2x) for f, σ or σ*: not found.**
- Everywhere it appears, the Fricke involution is stated only for the Maass form:
  - Cohen Thm 3.1 (ii), p. 415;
  - Zagier p. 662;
  - LNR I p. 2 and LNR II p. 2, quoting Cohen. LNR I's new form ϕ₀,W has the level-4 analogue ϕ₀,W(−1/(4z)) = ϕ₀,W(z), Thm 2.1 (2).
- Zwegers, BLR and KRW never use z ↦ −1/(2z) for the q-series.
- Zagier's Proposition (11) and (14) use only the generators of Γ₀(2).
- **The general statement asked for exists, in Zagier's own definition of a *strong* quantum modular form (p. 660).** f gives a formal power series at each rational, and f(z) − (f|ₖγ)(z) = h_γ(z) "holds as an identity between countable collections of formal power series" as z → x ∈ ℚ, γ ∈ Γ. On p. 664 Zagier says f is strong, with the series at 0 being σ(e^{−t}) = 2 − 2t + ⋯. Fricke is not in Γ₀(2), so this does not give (2). It is the frame into which (2) fits.
- Garoufalidis–Zagier (1.5)–(1.6) (§1, p. 10) is the multiplicative knot version: J(γX) ∼ (cX+d)^{3/2} e^{V/…} Φ_{a/c}(2πi/(c(cX+d))) J(X), for γ ∈ SL₂(ℤ). It is conjectural, for exponentially growing Kashaev invariants. There is no additive (h_γ) analogue and no σ.
- **Suggested wording:** (2) is "implicit in Zagier": its ingredients are printed, namely u(−1/(2z)) = \overline{u(z)}, (13) without constant, and the notion of a strong QMF. The law itself and its constants are not printed. Calling it simply new or simply known would both be wrong.

**(b) The asymptotic expansion of the period function at the cusp, in general: Lewis–Zagier I.**
- (1.8), p. 197: ψ(z) ∼ C₀* + C₁*z + ⋯ as z → 0, and ∼ −C₀*z^{−2s} + C₁*z^{−2s−1} − ⋯ as z → ∞, in |arg z| < π − ε.
- p. 195: the Taylor coefficients at 0 and ∞ "are proportional to the values at integral arguments of the Hecke–Maass L-function".
- p. 205: "the coefficients C_n* being multiples of the values of the L-series L₀(ρ) and L₁(ρ) at shifted integer arguments. We omit the details".
- This is for SL(2, ℤ), even/odd cusp forms, constants left as "≐" (p. 207).
- Bettin–Drappeau §4.4 (p. 36) remark that "the expansion of ψ at 0 is implicit in [LZ01]", from shifting the contour in the first display of LZ01 p. 205. Their footnote 11 points out a sign typo in Bruggeman 2007 §1.1.3 (their claim; not checked by us).
- The coefficients are **not** identified there with the Taylor coefficients of a q-series at q = 1. For σ this identification is Zagier's strong-QMF remark p. 664: the series of f at 0 *is* σ(e^{−t}), times e^{−t/24}.
- BLZ (Memoirs) was not seen.

**(c) Identity (3) / σ at even roots and the false theta function.**
- Not found in the form (3).
- Printed nearby: **Cohen's "exercise"**, as quoted by Lovejoy, *Quantum q-series identities* (1.13): (1/2)σ*(q⁻¹) = Σ_{n≥0}(−q)ₙ for q a primitive even root of unity. Equivalently, with (1.12), σ(ζ) = −2Σₙ(−ζ;ζ)ₙ. Lovejoy also quotes (1.14): −(1/2)σ*(q) = Σ(q;q²)ₙ at odd roots, and says (1.26) is equivalent to (1.13). The same two are Cohen 1988, Remark 4.6, p. 421 (page image, 190 dpi): "both sides of (19) are equal to −Σ_{n=0}^{k/2−1}(1+ξ^{−1})(1+ξ^{−2})⋯(1+ξ^{−n}) if ξ is a primitive k-th root of unity with k even, and to Σ_{n=0}^{(k−1)/2}(1−ξ)(1−ξ³)⋯(1−ξ^{2n−1}) if … k odd". Here (19) (Corollary 4.2, p. 420) is Σ_{n≥0}ξ^{n+1}(1−ξ²)⋯(1−ξ^{2n}) = Σ_{n≥0}(ξ^{−1}−1)⋯(ξ^{−n}−1), whose left side is −σ*(ξ)/2. So Lovejoy's quotation is faithful.
- Both (1.13) and our (3) were checked at every primitive root of even order ≤ 24 (`psi_star/literature/check_s10_cohen_exercise.py`, errors < 1e-11).
- (3) is a different finite form: an alternating sum, cut at M, with the factor (ζ;ζ)_M. **Cite Cohen Rem. 4.6 / Lovejoy (1.13) as the closest printed relative.**
- Lovejoy's false theta identities are other series: (1.24), (1.28) with (1.40); (4.26) with (4.28), Σ(q;q²)ₙqⁿ/(−q²;q²)ₙ = Σ(−1)^{n(n−1)/2}q^{n(n+1)/2}. None is the radial limit of Σ sgn(n + 1/6)q^{n(3n+1)/2} at even-order roots.
- Dousse–Lovejoy (3.5) is a Hecke-type double sum for Σ(−q)ₖ, as Fable already knew.
- BFR (unimodal/strange) was not reread for this; see L20.

**(d) Critical L-values from the coefficients of σ(e^{−t}): not found for Cohen's form.**
- Zagier p. 662 has only L̂(s) = (24√2/π)^s Γ(s/2)² L(s) = −L̂(1−s) and the Euler product.
- Cohen pp. 411–412 has Λ(s) = 1152^{s/2}π^{−s}Γ(s/2)²L(χⱼ, s), Λ(1−s) = −Λ(s), for Hecke characters χ₁ on ℚ(√6) (conductor 4(3+√6)), χ₂ on ℚ(√2)/ℚ(√3) (conductor 12), χ₃ (conductor 4(3+√3)), with T(n) as their coefficients.
- The general principle (Taylor coefficients of the period function at 0 = multiples of L-values at integers) is Lewis–Zagier I p. 195 / p. 205, for SL(2, ℤ), without constants: the reference for v289 Lemma P411's statement.
- **One unread candidate:** Andrews–Jiménez-Urroz–Ono, *q-series identities and values of certain L-functions*, Duke Math. J. 108 (2001) 395–419 (library B4, not local). According to abstracts and later papers, it uses sums of tails, proves σ(q) identities and gets L-values at negative integers, e.g. L(χ₂, −2n−1) for ℚ(√2). It must be read before the attribution of P411 is settled. **Mario: a PDF of AJO would settle (d).**
- **Update, same day: AJO read.** Mario uploaded the authors' preprint ("Appearing in the Duke Mathematical Journal", TeX 21 Jan 2004), now `papers/Andrews_JimenezUrroz_Ono_Duke2001_preprint.pdf`. Formulas were read from the page image of p. 6 (150 dpi) and from the text layer of pp. 1–6 and 15. The numbering may differ from the printed Duke version.
  - **The classical reference for (d) is AJO Theorem 6.** −2e^{t/24} Σ_{n≥0}(1−e^{−t})(1−e^{−3t})⋯(1−e^{−(2n−1)t}) = Σ_{n≥0}(−1/24)ⁿ(L₂₃(ρ,−n) + L₄₇(ρ,−n)) tⁿ/n!. Its ingredients:
    - L(ρ,s) = Σ a(n)n^{−s} = Σ_{𝔞⊆ℤ[√6]} χ(𝔞)N𝔞^{−s}, with χ of order 2 and conductor 4(3+√6) (1.16), (1.17);
    - L_r = Σ_{n≡r (48)} a(n)n^{−s} (1.18);
    - Σ a(n)qⁿ = M₁(q) + 2M₂(q) "by [C]" (4.9), where M₁(q) = qσ(q²⁴) (1.5) and M₂(q) = q^{−1}σ*(q²⁴)/2 (1.8).
    - So L₂₃ + L₄₇ is the L-series of the coefficients at n ≡ 23 (mod 24), i.e. Σ_{n<0} T(n)|n|^{−s}, in Cohen's indexing.
  - **Checked** (`psi_star/literature/check_s10_ajo.py`, exact in ℚ[[t]] through t⁷): AJO's left side equals −e^{t/24}σ(eᵗ) = −f̂(−t) = −2 − (25/12)t − (2929/576)t² − (769033/41472)t³ − ⋯, using Cohen's exercise (1.14) at q = 1 and Zagier's σ(e^{−t}) = −σ*(eᵗ). So, in v289's notation, **f̂ₙ = −(L₂₃ + L₄₇)(ρ, −n)/(24ⁿ n!)**, at negative integers.
  - AJO Theorem 7 is the analogue at q → −1: −2e^{−t/24} Σ(1−e^{−t})(1+e^{−2t})⋯(1+(−1)ⁿe^{−nt}) = Σ(−1/24)ⁿ(L₁(ρ,−n) − L₂₅(ρ,−n)) tⁿ/n!. It is proved from the M₁-identity (4.11) at q → −1. By Cohen's exercise (1.13) at the even root −1, this is the expansion of σ at q = −e^{−t}. That reading is not checked here.
  - AJO cite [C] = Cohen 1988 for (4.9). The method is the Mellin transform of the q-series at t → 0 (§4, "Case of Theorem 4", where it is attributed to [Z, Th. 3]).
  - **Relation to v289 P411.** P411 states L_odd(2k+1) and L_even(2k+2) at *positive* integers for the full sums over 24ℤ+1. AJO give *negative* integers for the two halves (and a twist). The two are linked by the functional equations. **Not checked here that P411 (3) and AJO Theorem 6 agree constant for constant**: this is a task for a check instance, using Cohen's Λ(1−s) = −Λ(s) for the two half series. For the paper, **AJO Theorem 6 (with Theorem 7) is the reference to cite for "coefficients of σ(e^{−t}) are L-values"**. P411's contribution is the form at positive critical arguments together with the remainder bound.
  - **The comparison of the constants, done (27 Dec 2026, 17:32, Claude Fable 5.2, by hand; proved from the law of u, given AJO Theorem 6 in the form f̂ₙ = −L⁻(−n)/(24ⁿ n!) above).** Let L⁻(s) = Σ_{n<0} T(n)|n|^{−s}, L_ev = Σ T(n)|n|^{−s}, L_odd = Σ sgn(n)T(n)|n|^{−s}, U₀(t) = u(it), U₁(t) = u_x(it)/i. Then Λ_ev(s) := ∫₀^∞ U₀(t) t^{s−3/2} dt = 2^{s−2}(12/π)^s Γ(s/2)² L_ev(s) and Λ_odd(s) := ∫₀^∞ U₁(t) t^{s−1/2} dt = 2^{s−1}(12/π)^s Γ((s+1)/2)² L_odd(s) are entire, and u(−1/(2τ)) = conj u(τ) gives U₀(t) = U₀(1/(2t)), U₁(t) = U₁(1/(2t))/(2t²), hence **Λ(s) = 2^{1/2−s} Λ(1−s) for both**. So L_ev vanishes at 0, −2, −4, … and L_odd at −1, −3, …; therefore L_ev(−2k−1) = 2L⁻(−2k−1) and L_odd(−2k) = −2L⁻(−2k). Inserting AJO's values and Γ(−k−½)² = π·4^{2k+1}k!²/(2k+1)!², Γ(½−k)² = π·4^{2k}k!²/(2k)!²: L_ev(2k+2) = −π^{4k+4} f̂_{2k+1}/(√2·12^{2k+2}(2k+1)!) and L_odd(2k+1) = π^{4k+2} f̂_{2k}/(√2·12^{2k+1}(2k)!). **These are the two formulas of v289 Lemma P411 (3), constant for constant.** So P411 (3) is AJO Theorem 6 moved by the functional equation, and the agreement also confirms the sign and the factor in the translation of AJO's theorem above. In the σ paper (`papers/cohen-sigma-roots/`, Section 8) the L-values are attributed to AJO accordingly.

**Other finds:**
- Choie–Kumar 2025 is an Eisenstein-type period function (Lost Notebook p. 220), not σ.
- Bettin–Drappeau 2022 gives limit laws for values of quantum modular forms of non-zero weight. That includes Eichler integrals of Maass cusp forms, SL(2, ℤ) only (Cor. 1.11). It might be worth a sentence in the introduction next to the size of σ at roots of unity.

### S11 — **done 28 Dec 2026 (answer below; no parity term of OE(n) in print; cite Garoufalidis–Zagier (46) for the main term to every order)** — (28 Dec 2026, 17:04, from Claude Fable 5.2; Mario: 'Yes go for the odd even paper'). Odd-even partitions OE(n): is a second (oscillating, parity) term of OE(n) in print, and what has appeared since Jang 2017?

- **Why.** A paper is in work (`papers/odd-even-partitions/`): OE(n) = (arc integral at q = 1) + (−1)ⁿ·(Cl₂/(6π²))^{1/4}·n^{−3/4}·e^{√(Cl₂·n)}·[cos(√(Cl₂·n) + 3π/8) + O(n^{−1/2})], to every order, and the coefficients c(n) of θ₄(q)·𝒪(q) (c(n) = Σ_j (−1)^j OE(n − j²)) to every order (addenda v189, v190, v192). The introduction must say what is known. The note `docs/odd-even-partitions-note-v4.md` §5 has the state of 12 Dec 2026: Andrews (Lost Notebook IV, 1984), Jang (2017), Folsom–Males–Rolen–Storzer, Kalita–Kundu–Storzer–Wang; 'for OE(n) we have not found it'.
- **Looked first.** The note §5 and §6; `docs/library.md` (rows of Andrews LN IV, Jang's thesis, FMRS, KKSW); S1–S10 (nothing on OE(n)).
- **Questions.**
  (a) Papers that cite Jang, *Asymptotic behavior of odd-even partitions* (Electron. J. Combin. 24 (2017) P3.62, arXiv:1703.01837), or treat the series Σ q^{m(m+1)/2}/(q²;q²)_m (Andrews's generating function of the partitions with parts alternating in parity) asymptotically: is there a second term, an oscillation between even and odd n, a term with Cl₂(π/3) or the volume of the figure-eight knot, or a Rademacher-type or Wright-type expansion of OE(n) beyond the main term?
  (b) Later versions or the published form of Folsom–Males–Rolen–Storzer (arXiv:2305.16654) and of Kalita–Kundu–Storzer–Wang (arXiv:2607.01210): journal references; does a later version treat 𝒪 (their v₅ is its twist) or OE(n)?
  (c) Asymptotics of Nahm sums at roots of unity applied to partition counts with a subdominant oscillating term carrying a hyperbolic volume: any statement of the kind 'the coefficients of a product θ·(Nahm sum) grow like e^{√(Vol·n)}' (Garoufalidis–Zagier, Zagier's 'Asymptotics of Nahm sums at roots of unity', Bringmann and coauthors on partitions with parity conditions, Males and coauthors).
  (d) The integer sequence c(n) = Σ_j (−1)^j OE(n − j²) (coefficients of θ₄·𝒪 = v₁(−q) − 2P) or OE(n) itself in the OEIS: A-numbers, and whether an asymptotic formula is recorded there.
- **What depends on it.** The sentences 'new, as far as we know' for the parity term of OE(n) and for the expansions to every order; the attribution of the leading term of the coefficients of P (KKSW) and of v₁ (FMRS).
- **Answer (28 Dec 2026, research session, Opus 5.5).** Sources:
  - Semantic Scholar, with the key: spec `psi_star/literature/specs/S11.json`, list `psi_star/literature/candidates-2026-12-28-S11.md`, 6 anchors in 2 groups, forward citations and recommendations since 2010. 14 requests, all answered (8 retried after HTTP 429, none given up). 309 candidates, of which 67 are in no earlier list (all 67 looked at by title: nothing on OE(n), Andrews's series or parity terms). Recommendations were cut at 100 for both groups.
  - Hexagon: 19 phrases, 869 records, list `psi_star/literature/hexagon-2026-12-28-S11.txt`.
  - OpenAlex and OpenCitations (citations of Jang, FMRS, KKSW), Crossref (journal versions), the arXiv API (versions; 8 keyword queries), the OEIS (JSON search).
  - Every paper named below as read was read in its text (pdftotext). The one formula quoted (GZ (46)) was checked on the page image.

  **(a) Is a second term of OE(n) in print? No: nothing found.**
  - **Works citing Jang (EJC 24(3) (2017) P3.62, doi:10.37236/6874).** OpenAlex lists 4, Semantic Scholar 4, OpenCitations 1. The same four as in `triage-2026-12-14.md` (S5); nothing newer:
    - FMRS (local, known).
    - Jang's thesis (local, known).
    - S. Chern, *Unlimited parity alternating partitions*, Quaest. Math. 42 (2019), no. 10, 1345–1352 (online 2018), arXiv:1803.01031. Triaged from the abstract on 14 Dec; now read in full (7 pp.). It quotes Jang's main term OE(n) ~ e^{π√(n/5)}/(2√5 n^{3/4}) (p. 1) and nothing more on OE(n). Its subject is another function, pa(n) (repeated parts allowed; A242110), with only a main term from Ingham's Tauberian theorem (Theorem 1.1). The generating function of the variant with smallest part odd is ∏(1 + q^k − q^{2k})/(1 − q^{2k}) (Theorem 4.4).
    - H. W. J. Zhang, Y. Zhong, *Asymptotics and limiting distributions of several overpartition statistics*, J. Number Theory (2025), doi:10.1016/j.jnt.2025.09.010. Closed access, no arXiv version found, no abstract in OpenAlex: **not read**. Its title is about overpartitions. The S5 triage of 14 Dec counted two Zhang–Zhong papers on overpartition statistics among Jang's citers; OpenAlex now lists this one.
  - **Hexagon.** Across the 869 records, no paper on odd-even partitions, OE(n), Andrews's series, or parity-alternating partitions. The 5 "odd-even" hits are sorting networks, Markoff numbers and zeta circles; "alternating parity" hits are coding theory.
  - **arXiv keyword search.** Abstracts with "odd-even partitions" give only Jang 1703.01837. "Parity alternating" and "alternating parity" give permutations, automata and nuclear physics. "Oscillat" together with "odd-even": nothing.
  - **Two papers read now; neither treats OE(n).** BMRS was in the candidate lists of 9 and 14 Dec, from abstracts only. Garnowski is new, from the arXiv search:
    - K. Bringmann, S. H. Man, L. Rolen, M. Storzer, *Asymptotics of parity biases for partitions into distinct parts via Nahm sums*, arXiv:2305.02928v1 (2023).
      - Read: abstract, §1 (Theorems 1.1, 1.2, Corollaries 1.3, 1.4), the structure of §§3–5. Circle method for Nahm-type sums at q → 1 and, through the residue classes mod N, at ζ_N.
      - The main terms are e^{π√(n/3)}·n^{−3/4}. Rogers' dilogarithm appears only at real points.
      - No term from a complex saddle, no Cl₂, no hyperbolic volume. Jang and Andrews's series are not mentioned.
    - T. Garnowski, *Asymptotics for Bailey-type mock theta functions*, arXiv:2101.03136v9 (2022): two Lovejoy–Osburn mock theta functions, Wright's circle method. Not OE(n).
  - **Verdict.** For the parity term (−1)ⁿW(n) of OE(n), with Cl₂ and the cosine, "new, as far as we know" stands.

  **(b) The later versions of FMRS and KKSW.**
  - **FMRS** is published: A. Folsom, J. Males, L. Rolen, M. Storzer, *Oscillating asymptotics and conjectures of Andrews*, Math. Ann. 395 (2026), doi:10.1007/s00208-026-03446-0 (online 9 Jun 2026; Crossref gives no page or article number).
    - The last arXiv version is v5 (16 Mar 2026; comment "To appear in: Mathematische Annalen"), which is the local `2305.16654v5.pdf`. No later version exists. The journal version was not seen (closed).
  - **KKSW**: the last version is v2 (21 Aug 2026, "minor corrections"), which is the local `2607.01210v2.pdf`. Crossref and OpenAlex show no journal version.
  - So no newer version than the local ones exists, and neither can treat 𝒪 or OE(n) beyond what the local copies say. What they say is for L24.
  - **Works citing FMRS** (OpenAlex, 5):
    - Wheeler, SIGMA 2025;
    - El Bachraoui, arXiv:2604.08013;
    - KKSW;
    - Mukherjee, now published: Canad. J. Math., doi:10.4153/s0008414x26102788;
    - Kalita, arXiv:2607.20858.
  - All five are already in the library. Works citing KKSW: only Kalita.

  **(c) Coefficients of a product θ·(Nahm sum) with growth e^{√(Vol·n)}: nothing of the kind found.**
  - **Garoufalidis–Zagier, *Asymptotics of Nahm sums at roots of unity*, Ramanujan J. 55 (2021) 219–238, arXiv:1812.07690.** Downloaded and read §6 (pp. 12–13), statement checked on the page image of p. 12.
    - **Theorem 6.1:** for G(q) = Σc(n)qⁿ with G(e^{−z}) ~ e^{C²/(4z)}Σ_α A_α z^α at q = 1, and with |G(e^{−h+iθ})| < h^N e^{C²/(4h)} for |θ| > θ_N = o(N), it gives (46):

      c(n) ~ ½√(C/2π) n^{−3/4} e^{C√n} Σ_{ℓ≥0,α} (−1)^ℓ C^{α−ℓ} (2ℓ−1)!! binom(α+ℓ−½, 2ℓ) n^{−ℓ/2−α/2} A_α.

    - That is: **the full asymptotic series of the coefficients from the expansion at q = 1 alone**, under a bound elsewhere. The proof is a sketch ("the accuracy … will depend on the accuracy and uniformity of (45)").
    - Nothing on a second, exponentially smaller term from another root of unity, and nothing on products with theta functions.
    - **For the paper.** The main term of Theorem A "to every order" (M*(n), Jang's term) is an instance of this general statement in the GZ form: 𝒪 is a Nahm-type sum, and e^{(√V)√n} is far below e^{C√n}, so the hypothesis holds. GZ (46) should be cited at that point, alongside Jang. Theorem A keeps the arc integral, and the parity term is not covered by GZ.
    - GZ was cited in the notes and in addendum v213 but never local or read before.
  - **arXiv keyword searches** found nothing relevant: "hyperbolic volume" and "partitions" (3d–3d physics); "Bloch–Wigner" and "partitions"; "figure-eight", "partitions" and "asymptotic"; "Clausen", "partitions" and "asymptotic"; "mock theta", "Wright" and "circle method"; "Nahm", "partitions" and "asymptotic" (gave BMRS, FMRS, Mukherjee, Kanade).
  - **Hexagon.** "Nahm sum" hits are modularity classifications. Also present are Helminen (known) and the project's own z-family paper (hexagon:2612.07757). Nothing on partition coefficients with a volume.
  - **Verdict.** For "the coefficients c(n) of θ₄·𝒪 grow like e^{√(Vn)}" (Theorem B), "new, as far as we know" stands.

  **(d) OEIS.**
  - **OE(n) is A179049** ("Odd-even partitions: number of partitions into distinct parts where all differences between consecutive parts are odd and the minimal part is odd", J. Arndt, Jan 2011; data to n = 44 agree with ours; b-file to 10000 by A. P. Heinz).
    - The only asymptotic recorded is a(n) ~ e^{π√(n/5)}/(2√5 n^{3/4}) [Jang 2017], added by P. Bala, Mar 2017.
    - No second term, no parity term. Cross-references: A000009; A218355 (parts even, odd, even, …).
  - **c(n) = Σ_j(−1)^j OE(n − j²)** (1, −1, −2, 2, −2, 4, −3, 5, −5, 3, −3, 4, −6, 2, 0, 0, 0, −2, 6, −6, …): **not in the OEIS**. The signed terms and the absolute values both give no match.
  - **Possible remark for Fable:** A179049 could be given the parity term, and c(n) a new entry, but only after the paper is public.
  - *Second look (research session, 28 Dec 2026):* GZ Theorem 6.1, (46), p. 12, read again on the page image: c(n) ∼ ½√(C/2π) n^{−3/4} e^{C√n} Σ_{ℓ,α} (−1)^ℓ C^{α−ℓ}(2ℓ − 1)!! binom(α + ℓ − ½, 2ℓ) n^{−ℓ/2−α/2} A_α, from G(e^{−z}) ∼ e^{C²/(4z)} Σ A_α z^α at q = 1 and the hypothesis |G(e^{−h+iθ})| < h^N e^{C²/(4h)} for |θ| > θ_N. For 𝒪 the hypothesis holds (all other exponents on the circle are smaller), so (46) gives M*(n) of Theorem A to every order, up to O(n^{−N}e^{C√n}), which is far above the parity term; it says nothing about the parity term.

### S12 — **done 29 Dec 2026 (answer below, two parts)** — (28 Dec 2026, 22:12, from Claude Fable 5.2; Mario: 'Okay do the second odd-even paper'). Asymptotic series of partition-type coefficients cut at a number of terms that grows with n, with an exponentially small error, for functions that are not modular; and Borel summability of the expansions of Nahm sums at roots of unity

- **Why.** The second paper on the odd-even partitions (`papers/odd-even-partitions-2/`) proves OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄(n) + O(n^{−5/4}e^{(√V/2)√n}) with J = ⌊√n/2⌋ (Theorem 243 of v232): two divergent Bessel series cut at about √n/2 terms, and the first term of the fourth roots of unity. The tools are a Borel–Laplace form of the infinite product (the Bernoulli series of log 1/(z; Q)_∞ is Borel summable, v210 Lemma P238), bounds |a_j| ≤ K·j!·ρ^{−j} from the analytic continuation of the Borel transform (radius 1.95 at q = 1, from a 'conjugate saddle', v230), and certified computations. The introduction must say what exists in print of this kind.
- **Looked first.** S11 (answer: nothing on a second term of OE(n); Garoufalidis–Zagier Theorem 6.1 for fixed order); `docs/library.md`; the related-work notes of v210, v214, v230 (Garoufalidis–Gu–Mariño and resurgence of state integrals are mentioned there from memory, not compared).
- **Questions.**
  (a) Theorems of the type 'the coefficients equal a divergent (non-modular) asymptotic series cut at ≍ √n terms up to an exponentially smaller error': for Nahm sums, for partition functions without modularity (plane partitions: Wright; Almkvist's 'exact asymptotic formulas'; Bringmann–Mahlburg and others on 'Wright's circle method' with exponentially small errors; O'Sullivan on Rademacher-type series and their truncation). What is the standard reference for 'optimal truncation gives an exponentially small error' in this setting?
  (b) Borel summability or resurgence of the asymptotic series of a Nahm sum (rank 1) at q → 1 or at a root of unity, with a proved radius of convergence of the Borel transform or proved factorial bounds for the coefficients: Garoufalidis–Zagier (Knots, perturbative series and quantum modularity), Garoufalidis–Gu–Mariño (resurgence of state integrals; the 4₁ knot), Andersen–Kashaev / Garoufalidis–Kashaev state integrals, Fantini–Rella, Wheeler's thesis. Is there a proved statement that covers Σ q^{m(m+1)/2}/(q²;q²)_m, or the q-Pochhammer remainder ∫₀^∞ e^{−s/τ}ρ̂(z, s)ds (Borel sum of Σ B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)!)? For the latter: is this Borel–Laplace form of log(z; q)_∞ in print (Katsurada, Zhang, McIntosh 'Some asymptotic formulae for q-shifted factorials', Garoufalidis–Kashaev on the quantum dilogarithm)?
  (c) 'The Galois conjugate saddle governs the growth of the coefficients' (the radius of the Borel transform at q = 1 is set by the saddle with y = −1/φ, the conjugate of φ): statements of this kind for the figure-eight knot or for Nahm sums (Garoufalidis–Zagier §on Galois conjugation; Garoufalidis–Gu–Mariño; Gu–Mariño 'Peacock patterns').
  (d) Papers in number theory journals whose main theorem rests on certified numerical estimates with ball arithmetic (python-flint/Arb) for a finite set of inequalities, to see how such lemmas are usually stated and documented (one or two examples are enough).
- **What depends on it.** The paragraph 'what is known' of the introduction; the attribution of the Borel–Laplace form of the product; the wording of the computer-assisted lemmas.
- **Answer (29 Dec 2026, research session, Opus 5.5), part 1: the search, (a), (d).** (Part 2, questions (b) and (c), is fork B's.)

  **The search.**
  - *Semantic Scholar:* spec `psi_star/literature/specs/S12.json`, output `psi_star/literature/candidates-2026-12-29-S12.md`.
    - Anchors, 6: Garoufalidis–Zagier (Nahm sums at roots of unity); Garoufalidis–Kashaev (resurgence of Faddeev's quantum dilogarithm); Garoufalidis–Gu–Mariño (peacock patterns); Jang (odd-even partitions); Bringmann–Dousse (inverse theta functions); Bringmann–Mahlburg 2011 (extension of the Hardy–Ramanujan circle method).
    - Requests: 14, all answered; 6 retried after HTTP 429; none given up.
    - Result: 351 candidates; 326 not in the library; 14 already in the library.
    - The file lists 340 entries. 169 of them appear in no earlier candidates list; the rest are marked "already in" an earlier S-list.
    - Two recommendation sets were cut at the limit of 100.
  - *Hexagon:* `psi_star/literature/hexagon-2026-12-29-S12.txt`, 21 phrases.
    - Result: 3164 papers, 800 of them already mentioned in the repository.
    - The phrase 'Arb' was cut off after 40 pages; it mostly matches unrelated words.
    - I filtered for the S12-specific phrases: Borel summab, resurgen, Nahm, optimal truncation, exponentially small, Galois conjugate, Gevrey, odd-even, q-Pochhammer, quantum dilogarithm, state integral, or partition together with circle method/Wright/asymptotic expansion. That left 166 hits.
    - 50 of those are already mentioned in the repository. The other 116 are all off-topic: "exponentially small" in complexity theory and physics, "Galois conjugate" in fusion categories, Gevrey in PDE. None concerns partitions, Nahm sums or q-series. Triage lists: `tmp/s12a/hex_triage2.txt`.
  - *New and relevant to (a)*, all in no earlier list:
    - Bridges–Bringmann, arXiv:2304.01377, read (see below).
    - Kane–Rhoades, arXiv:1204.4738, Andrews' conjecture on partitions without k-sequences.
    - Rhoades, "Asymptotics for the number of strongly unimodal sequences", IMRN 2014. Not on arXiv.
    - Further Rademacher-type exact formulas for overpartition variants: 2509.23151, 2607.08460, 2604.18241, 2307.10441. All are modular or eta-quotients, so not of our type.
    - Bringmann–Dousse, 1311.6089, and Cesana–Males, 2101.10046, on Wright's circle method: main terms with polynomially smaller error.

  **(a) Truncation at ≍√n terms with an exponentially smaller error.**

  1. **The prototype, which is modular: Hardy–Ramanujan 1918.** Local copy: Ramanujan, *Collected Papers*, paper 36, "Asymptotic formulae in combinatory analysis", Proc. London Math. Soc. (2) 17 (1918) 75–115.
     - Read on the page images of *Collected Papers* pp. 284–285 (PDF pp. 324–325).
     - "Statement of the main theorem", (1·71)–(1·75): with φ_q, A_q(n) as defined there, "α is any positive constant, and ν the integral part of α√n". Then
       (1·74) p(n) = Σ_{q=1}^{ν} A_q φ_q + O(n^{−1/4}),
       "so that p(n) is, for all sufficiently large values of n, the integer nearest to Σ_{1}^{ν} A_q φ_q."
     - The 1917 announcement (paper 33, p. 244, page image) says: "by taking a number of terms of order √n, the exact value of p(n) can be obtained for all sufficiently large values of n."
     - **Type:** exactly that of Theorem 243 (J ≍ √n, error far smaller than the main term), but for a modular form. The proof uses the modular transformation at every rational point.
  2. **Bringmann–Mahlburg 2011 (mixed mock modular).** K. Bringmann, K. Mahlburg, "An extension of the Hardy–Ramanujan circle method and applications to partitions without sequences", Amer. J. Math. 133 (2011) 1151–1178.
     - **Not obtained.** It is not on arXiv; Semantic Scholar lists it as closed access; Mahlburg's homepage has no PDF.
     - Known only through Bridges–Bringmann, arXiv:2304.01377v2 (local `2304.01377v2.pdf`), p. 2, page image: "The second author and Mahlburg [6] strongly improved upon this to find an asymptotic series for p₂(n) with an error term of size log(n)."
     - Bridges–Bringmann's own Theorem 1.1 (p. 3, page image) is an exact Rademacher-type formula for p₂(n), whose generating function is (−q³;q³)_∞/(q²;q²)_∞ · χ(q), χ a third-order mock theta function. Their Remark (1) calls it "the first case of an exact formula for a mixed mock modular form of weight 0". The same remark: "Rhoades proved an asymptotic series for the number of strongly unimodal sequences" (IMRN 2014, not obtained).
     - **Type:** Hardy–Ramanujan type (a series over the rationals, truncated, with a small error), for mixed mock modular functions. It still rests on modular transformation laws, here of the mock modular factor. *Wanted:* Bringmann–Mahlburg 2011, to read the exact statement, including how many terms are kept.
  3. **Wright 1934/35, as given by O'Sullivan.** C. O'Sullivan, "Detailed asymptotic expansions for partitions into powers", arXiv:2205.13468v2 (12 Feb 2023), local `2205.13468v2.pdf`.
     - Theorem 1.1 (Wright, 1934), p. 1, page image: "Let k and R be positive integers. There exist Q_r(k) so that as n → ∞,
       p^k(n) = M_k(n)(1 + Σ_{r=1}^{R−1} Q_r(k)/((k·a_k)^r (n+h_k)^{r/(k+1)}) + O(1/n^{R/(k+1)}))
       for an implied constant depending only on k and R."
     - Theorem 1.2 gives an explicit formula for Q_r(k); Proposition 4.4 gives the analogue for p(n). Both were read from text only.
     - **Type:** a fixed number R of terms, polynomially small error. *Not* of the type of Theorem 243. Neither the text nor the abstract states a truncation growing with n.
     - Wright's 1931 plane-partition paper (Quart. J. Math. Oxford 2 (1931) 177–189 [bibliographic details from memory, unverified]) is **not obtained** and not on arXiv. Its theorem should be checked on the page before it is cited for anything beyond "asymptotic expansion of the plane-partition numbers".
  4. **Almkvist 2006.** G. Almkvist, "Asymptotics of various partitions", arXiv:math/0612446v1, local `math0612446v1.pdf`. Page images of pp. 1–2 were read.
     - The method is formal and numerical. Quote: "Remember that formally we have t^{−a} → n^a/Γ(α)".
     - It builds the Bessel series Φ₁ (from q = 1) and Φ₂ (from q = −1, carrying (−1)ⁿ) for the partitions into parts ≥ r. More terms are added "until we get all digits of p̃(12,1200)".
     - **There is no theorem and no error bound.** So it is prior art for the *formal* recipe "Bessel series at q = ±1 with a parity term", not for a proof.
     - Its references are Almkvist, Exp. Math. 7 (1998) 343–359 ("Asymptotic formulas and generalized Dedekind sums") and Exp. Math. 11 (2002) 449–456. Both are **not obtained**; the 1998 one is the "exact asymptotic formulas" Fable mentions.
  5. **Optimal truncation, the standard reference: Sauzin.** D. Sauzin, "Introduction to 1-summability and resurgence", arXiv:1405.0356v1, local `1405.0356v1.pdf`. Page images of pp. 4 and 15 were read.
     - Definition 7.3 (p. 15) defines a uniform 1-Gevrey asymptotic expansion: |φ(z) − Σ_{n<N} c_n z^{−n}| ≤ K_N|z|^{−N} with K_N = L M^N N!.
     - Restated Theorem 7.2: the Laplace transform of φ̂ ∈ N_{c₀}(ℝ⁺) has its formal series as a 1-Gevrey asymptotic expansion in Π_{c₁}, for every c₁ > c₀.
     - Footnote 1 (p. 4) says Poincaré's observations go "in direction of least term summation for Gevrey series, but we shall not discuss the details". It refers to Ramis, *Séries divergentes et théories asymptotiques* (Panoramas et Synthèses 121, SMF 1993) and Ramis, Gaz. Math. 133 (2012).
     - So Sauzin supplies the Gevrey bound. The step "choose N ≍ |z|/M, then the error is O(e^{−|z|/M})" is the standard one-line consequence via Stirling, which Sauzin does not write out.
     - For a citable explicit statement, Ramis 1993 or Boyd, "The devil's invention: asymptotic, superasymptotic and hyperasymptotic series", Acta Appl. Math. 56 (1999) 1–98, are the usual references. Both are **not obtained** and were not checked on the page, so they should not be cited yet. Safer: cite Sauzin Definition 7.3 for the Gevrey bound and do the Stirling step in the paper.

  **Verdict (a).**
  - I found no published *proof* of a truncation at ≍√n terms with an error exponentially smaller than the main term for a non-modular generating function.
  - The Hardy–Ramanujan theorem (1·74) is the classical prototype (modular). Bringmann–Mahlburg 2011 and Rhoades 2014 extend it to mixed mock modular functions, but only through modularity.
  - Wright and O'Sullivan give expansions to a fixed order. Almkvist uses the formal q = ±1 Bessel-series recipe, with a parity term, numerically and without proof.
  - Suggested wording for the introduction: "Truncations of Hardy–Ramanujan type at ≍√n terms are classical for modular [HR, (1·74)] and mixed mock modular [BM11] generating functions; for OE(q), which is neither, the analogous statement rests here on the Borel–Laplace form of the expansions at q = ±1 (Gevrey bound as in [Sauzin, Def. 7.3])."
  - Caveat: [BM11] is cited from Bridges–Bringmann's description until it is obtained.

  **(d) Certified ball arithmetic in published number-theory papers.**
  1. **Platt–Trudgian**, "The Riemann hypothesis is true up to 3·10¹²", Bull. London Math. Soc. 53 (2021), DOI 10.1112/blms.12460; arXiv:2004.09765v1, local `2004.09765v1.pdf`. Page images of pp. 1–2 were read.
     - Theorem 1 (p. 2) is stated as an ordinary theorem, with no computer caveat: "The Riemann hypothesis is true up to height 3 000 175 332 800."
     - The documentation is a separate section, "2 Theory and computation". It names the algorithm (their earlier paper) and Turing's method. It says: "We rewrote the original code to utilise Arb [13] in place of MPFI [26] … Arb uses ball arithmetic in place of full interval arithmetic". The abstract: "We verify numerically, in a rigorous way using interval arithmetic".
     - The introduction stresses why rigour matters: earlier records lacked a description of "how the computations were set up to avoid problematic accumulation of rounding and truncation errors".
  2. **Booker–Lee–Strömbergsson**, "Twist-minimal trace formulas and the Selberg eigenvalue conjecture", J. London Math. Soc., DOI 10.1112/jlms.12349; arXiv:1803.06016v2, local `1803.06016v2.pdf`. Page images of pp. 3 and 63 were read.
     - The introduction (p. 3) has a bullet point: "All of our computations with real and complex numbers were carried out using the interval arithmetic package Arb [Joh17]. Thus, modulo bugs in the software and computer hardware, our results are rigorous. The reader is invited to inspect our source code at [BLS18]."
     - [BLS18] is a citable reference entry pointing at a URL with the source code.
     - In §5 (p. 63), the rigorous quadrature bound is stated as a lemma with its source: "Lemma 5.1 (Molin). … |∫_{−1}^{1} f − Σ a_k f(x_k)| ≤ exp(4 − 5/h) sup_{∂D}|f|". It is followed by how interval arithmetic bounds |f| on ∂D (split into n arcs), and the parameter choices "M = 200, various X ≤ 40 and χ … sufficed to prove Theorems 1.1 and 1.2".

  **Pattern for our computer-assisted lemmas:**
  - State the lemma as an ordinary lemma.
  - Give one sentence: "verified in ball arithmetic (Arb/python-flint [Joh17]); script X, run log Y", and add the caveat "modulo bugs in software and hardware".
  - Cite the source code as a reference entry.
  - State the analytic error bounds behind the computation (truncation, quadrature) as separate lemmas, with their sources.
  - Give the parameters that suffice.

  **For fork B ((b)/(c)), titles only, not read:**
  - Andersen, "Resurgence analysis of meromorphic transforms", arXiv:2011.01110: cites Garoufalidis–Kashaev; asymptotic expansions of meromorphic transforms.
  - Li–Sun–Zhang–Zong, arXiv:2612.19743: resurgence of the NS free energy, via the quantum dilogarithm.
  - "A Farewell to Series: Computing Stokes Constants by Homotopy", arXiv:2612.30978.
  - Duan–Gu, arXiv:2208.14188: resurgence in complex Chern–Simons theory at generic levels. Already in earlier lists.
  - "Analytic umbral reconstruction and semiclassical analysis of the 5₂⁻ Habiro series", arXiv:2612.39585.
  - Hexagon: nothing on Nahm sums, Borel summability of q-series, or a Galois-conjugate saddle beyond what is already mentioned in the repository.
- **Answer (29 Dec 2026, research session, Opus 5.5), part 2: (b), (c).** Every statement quoted below was read on a page image (rendered with pdftoppm into `tmp/s12b/`). The text layer was used only to find the pages. Page numbers are printed page numbers unless "PDF p." is given.

  **(b) Is there a proved Borel radius, or proved factorial bounds?**

  *(b1) For 𝒪 = Σ q^{m(m+1)/2}/(q²;q²)_m itself, or for a general rank-1 Nahm sum at q → ±1:* **no proved statement in print found.**
  - The closest is Fantini–Wheeler, arXiv:2410.20973v1.
    - **Theorem 1.4** (p. 7) is proved: "The asymptotic series Φ_Ξ(−2πi/τ) are Borel–Laplace summable with Stokes rays on the countable set of rays τ ∈ S(V₀) with two accumulation points at arg(τ) = ±π/2."
    - It covers the family of §1.1 (pp. 2–4): positive integers A ≠ B, potential V(z,m) = B·Li₂(e(z))/(2πi)² + B/24 + (A/2)z(z+1) + mz, critical points at the roots of (−x)^A = (1−x)^B ((4), p. 3).
    - It rests on **Theorem 3.4** (p. 20), a Gevrey remainder for state integrals: |e(−V₀τ)I_{p₀,V₀,ϑ}(τ) − Φ_Ξ^{(K)}(−2πi/τ)| < C ε^{−K} K! |τ|^{−K}.
    - The constants C = C(a,b) and ε = ε(a,b) are not made explicit. There is no radius and no bound of the form |a_j| ≤ K j! ρ^{−j} with a value of ρ. The theorem places the Stokes *rays* only, not the positions of the singularities on them.
    - The proof of Theorem 1.4 (p. 20) passes from Theorem 3.4 by Nevanlinna's theorem. Theorem 1.1 (4₁ = (1,2), 5₂ = (2,3)) is stated there to be the specialisation.
  - Our series is the case (A,B) = (2,1) (golden-ratio roots of x² = 1 − x), but with j = −½ and, at q = −1, m ∈ ½ + ℤ. That is outside the stated hypotheses. This repeats the finding of `docs/addendum-v214.md` §5, re-checked here against Theorems 1.4 and 3.4 on the page images. It was not re-derived.
  - Also checked, with nothing found:
    - Garoufalidis–Zagier, *Asymptotics of Nahm sums at roots of unity* (`1812.07690.pdf`): the text layer has no "Borel", "resurg", "radius" or "factorial".
    - McSpirit–Rolen, arXiv:2505.00799v2, Theorem 1.5 (p. 6): Borel–Laplace sums only for cusp forms, Eichler integrals, Maass and Eisenstein period functions. No Nahm sums.
    - Wheeler's thesis (PDF p. 145, printed p. 139, Ch. 3 intro): "The key point, which is currently in most cases conjectural, is that the Borel transform of series we are interested in has endless analytic continuation."
  - So in print the q = 1 radius 1.95 and the q = −1 data used by the paper are results of this project (v230, v290, v291). They are not citable from the literature.

  *(b2) For the q-Pochhammer remainder: yes, proved, in three forms. None is literally P238 (a) with |z| < 1 complex and the unshifted product.*
  1. **Garoufalidis–Kashaev, arXiv:2008.12465v2.**
     - Series (3), p. 2: φ̂_τ(z) = Σ_{n≥1}(2πi)^{2n−1} B_{2n}(1/2)/(2n)! ∂_z^{2n}Li₂(−e^z) τ^{2n−1}.
     - **Theorem 1.1** (p. 4): for |Im z| < π and |ξ| < π − |Im z|, G(ξ,z) = (1/2πi) Σ_{n≥1} (−1)ⁿ/n² (1/(1+e^{ξ/n−z}) + 1/(1+e^{−ξ/n−z})). This holds "with radius of convergence π − |Im(z)|". G is meromorphic with simple poles at ξ = nξ_m(z), where ξ_m(z) = z + (2m+1)πi, with residues (−1)ⁿ/(2πin) ((10)).
     - **Theorem 1.2** (p. 4), explicit and proved:
       - (a) |G(ξ,z)| ≤ max{2, π²/(3 sin(|Im z| + δ))} on S_δ = {dist(ξ,[0,∞)) < δ}.
       - (b) |(LG)(τ,z) − Σ_{n≤N}(…)τ^{2n−1}| ≤ L M^{2N}(2N)! Re(τ)|τ|^{2N}, with M = 2/δ and L = max{2, π²/(3 sin(|Im z| + δ))}.
       - This is a factorial bound with explicit constants.
     - **(24)** (p. 6): (L^{π/2}G)(τ,z) = log(−q^{1/2}e^z; q)_∞, "in agreement with the result of Marmi–Sauzin … Thm. 4.3 of [MS03]".
     - This is the **half-shifted** product (−q^{1/2}e^z;q)_∞, with B_{2n}(1/2). Our P238 has (z;Q)_∞ with B_{2k} and the extra −½log(1−z). The kernel has the same shape as our ρ̂: a sum over n of 1/n² times two Möbius terms at e^{±ξ/n}. The change of variables between the two was not checked here.
  2. **Fantini–Rella, arXiv:2506.08265v2** (Lett. Math. Phys. 116 (2026) 39; new local copy).
     - (3.2)–(3.3), p. 11: f̃_{k,N}(y) = ½log(1 − ζ_N^k) + Li₂(ζ_N^k)/(2πiy) + ψ_k(y), with ψ_k(y) = Σ_{n≥1}(2πiy)^{2n−1} B_{2n}/(2n)! Li_{2−2n}(ζ_N^k). This is **exactly the Bernoulli series of P238**, for log(ζ_N^k; q)_∞.
     - **Proposition 3.1** (p. 11, proof via Appendix A): ψ_k is Gevrey-1 and simple resurgent. B[ψ_k](ζ) = (1/2πi) Σ_{m≥1} (1/m²)(1/(1 − ζ_N^{−k}e^{−ζ/m}) + 1/(1 − ζ_N^{−k}e^{ζ/m})), "well-defined … for |ζ| < 2πk/N", with simple poles at 2πim(±k/N + ℓ) ((3.7)).
     - Only for z = ζ_N^k, a root of unity on the unit circle.
  3. **Aljanabi–Mondal, arXiv:2611.36965v1.**
     - **Lemma 2.1** (p. 5), quoting [19, p. 178] (Wheeler's thesis) and [14, Thm. 1] (Katsurada, Acta Arith. 107 (2003)): the expansion of f_r(τ) = log*(e(r₂τ − r₁); e(τ))_∞ with ψ_r(τ) = Σ_k B_{k+2}(r₂)Li_{−k}(e(−r₁))(2πiτ)^{k+1}/(k+2)!.
     - **Proposition 3.1** (p. 14): the Borel transform is (1/2πi) Σ_{n≠0} e(nr₂)/(n²(1 − e(r₁)e^{−ξ/n})), meromorphic, with poles in {2πin(k + r₁)}.
     - The hypothesis is r ∈ (ℝ∖ℤ) × [0,1], so **z on the unit circle only**, as the triage of 14 Dec said.

  *(b3) Fixed-x Gevrey bounds in Zhang.* C. Zhang, arXiv:0905.1343v2 (local; Ramanujan J. 46 (2018)):
  - **Theorem 2.11** (p. 12) completes Ramanujan's Entry 6′, quoted on p. 2 as (3)–(4) with θ = Σ B_{2n}/(2n)! (log q)^{2n−1}(…), to an exact formula (47). The formula involves (x*; q*)_∞ and a function P.
  - It proves the bound (48): |P(τ,ν) + Σ_{n≤N} B_{2n}A_n(2πiν)/(2n)! (2πiτ)^{2n−1}| ≤ C_ε K_N(ν)/(2π − ε)^{2N} |τ|^{2N+1}, for (τ,ν) ∈ S(ε, π−ε) × ℂ with |Re ν| < 1. Here K_N(ν) = ∫₀^∞ |sh(νt)| t^{2N+1} dt/(eᵗ − 1).
  - So x = e^{2πiν} is fixed with |Re ν| < 1, which covers complex x off the unit circle, with an explicit factorial rate.
  - Theorem 2.1 (p. 5) is the real case x = q^{1+ξ}, a Binet-type integral.
  - The short note arXiv:1112.4979v1 (7 pp., new local copy, not read beyond the abstract) announces the same.
  - This is the nearest printed statement to P238 (a) for complex z. It gives the remainder bound, not ρ̂ in closed form.

  *Not obtained:*
  - Katsurada, *Asymptotic expansions of certain q-series and a formula of Ramanujan for specific values of the Riemann zeta function*, Acta Arith. 107 (2003) 269–298, DOI 10.4064/aa107-3-5: not on arXiv (author search finds nothing relevant), and the DOI resolver returned 502.
  - McIntosh, *Some asymptotic formulae for q-shifted factorials*, Ramanujan J. 3 (1999): not local, and not open as far as checked.
  - Both are listed as wanted. The Fantini–Rella paper cites [1, 2] for earlier resurgence of q-Pochhammer symbols; those were not followed.

  **(c) Does the Galois-conjugate saddle set the growth? Stated for 4₁, numerical and conjectural; not proved anywhere found. Nothing for Nahm sums.**
  - **Garoufalidis–Zagier, arXiv:2111.06645v3, §3.4, pp. 20–21.**
    - For 4₁ at σ₁, "Calculating many coefficients and using a standard numerical extrapolation method … we find that A(n) grows factorially like (n−1)! λ^{−n}(c₀ + c₁n^{−1} + …)", with λ = 2V(4₁) and c₀ = 3A(0)/2π "easily recognized". Hence (3.16).
    - 2V(4₁) = V(σ₁) − V(σ₂), with σ₂ the Galois-conjugate connection. The coupled formulas for A₀^{(σ₁)}, A₀^{(σ₂)} have denominators ±2V. The formula (3.17) for σ₀ has denominators V(σ₀) − V(σ_{1,2}).
    - The "uniform conjectural statement" (3.18) uses the matrix M_{4₁} = [[0,1,−1],[0,0,−3],[0,3,0]].
    - Remark 1 calls it "still conjectural".
    - Remark 6 derives from (3.18) the estimate A^{(σ)}(n) = O(n^{κ_σ−1} n! Δ(σ)^{−n}), with Δ(σ) = min_{M(σ,σ′)≠0}|V(σ) − V(σ′)|.
    - So for 4₁ the radius 2·Vol is attributed to the conjugate connection, by numerics, as a conjecture. 5₂ and (−2,3,7) are further experiments (p. 21).
  - **Garoufalidis–Gu–Mariño, arXiv:2012.00062v3.**
    - Abstract (p. 1): they "conjecture that these perturbative series are resurgent", give proofs only for the q-difference equations (Theorems 1, 2), and illustrate the Stokes conjectures numerically for 4₁ and 5₂.
    - Conjecture 3 (a) (p. 6) puts the Borel singularities of Φ_σ inside {(V(σ) − V(σ′))/(2πi) + 2πik + ℓ log x}.
  - **Garoufalidis–Gu–Mariño–Wheeler, arXiv:2111.04763v2.**
    - Abstract (p. 1): "illustrate our definitions, theorems, numerical calculations and conjectures with the two simplest hyperbolic knots".
    - The Borel–Stokes identification for 4₁ is **Conjecture 5** (p. 14), with Fig. 2 showing the Stokes rays and cones; Conjectures 1 and 2 are on pp. 4–5.
  - **Fantini–Wheeler** Theorems 1.1 and 1.4 (pp. 2, 7) prove summability for 4₁ and 5₂, with Stokes rays among the directions of the critical-value differences, conjugate saddle included. They do not prove that the conjugate difference is the *nearest singularity*, nor any growth rate.
  - **For Nahm sums:** nothing found that states the conjugate-saddle mechanism for the coefficients. This holds for GZ's Nahm-sums paper, Wheeler's thesis (Galois conjugates appear there only as a numerical aid: text lines ≈ 8680, 9248, not read on images) and McSpirit–Rolen.
  - **Conclusion:** the paper can cite GZ (3.16)–(3.18) and Remark 6 for the 4₁ analogue *as an observation and conjecture*, and Fantini–Wheeler Theorem 1.4 for the location of the Stokes rays (proved). Its own proof of the radius from y = −1/φ (v230) is not anticipated in print.
  - *Second look (research session, 29 Dec 2026):* Garoufalidis–Kashaev Theorems 1.1, 1.2 (p. 4) re-read on the page image: radius π − |Im z|, bound (15) L·M^{2N}(2N)!·Re(τ)|τ|^{2N} with B_{2n}(1/2), i.e. the half-shifted product; Garoufalidis–Zagier p. 21, Remark 1: '(still conjectural) asymptotic formula (3.18)'. Both as stated above.
  - **Follow-up (29 Dec 2026, research session, Opus 5.5): Boyd, *The devil's invention*, Acta Appl. Math. 56 (1999) 1–98 (wanted A9), now local (from Mario; author's final version) and read where relevant from the page images.** It is a survey and a citation for the vocabulary, not for a theorem:
    - Definition 2 (Optimal Truncation Rule), p. 10: 'For a given ε, the minimum error in an asymptotic series is *usually* achieved by truncating the series so as to retain the *smallest* term'; then: 'The imprecise adjective "usually" indicates that this rule is empirical, not something that has been rigorously proved to apply to all asymptotic series. … It can be rigorously justified for some classes of asymptotic series [158, 241, 169, 106, 107, 285]' = D. S. Jones (1997), Olde Daalhuis (Proc. R. Soc. A 454 (1997)), Kowalenko–Glasser–Taucher–Frankel (LMS LN 214), Costin–Kruskal (Proc. R. Soc. A 452 (1996), and the optimal-truncation paper), Sternin–Shatalov (1996).
    - Definition 3 (Superasymptotic), p. 11: an optimally truncated series; 'The error is *typically* O(exp(−q/ε)) … The degree N of the highest term retained in the optimal truncation is proportional to 1/ε.' Worked example §4 (pp. 15–17): the Stieltjes function, Σ(−1)ʲj!εʲ, minimum error (π/(2ε))^{1/2}e^{−1/ε} at N ≈ 1/ε − 1 (p. 11). Boyd, p. 15: 'we offer not theorems but experience.'
    - For the paper: Boyd can be cited for the terms 'optimal truncation' and 'superasymptotic' and for the fact that the error is exponentially small in 1/ε for Gevrey-1 (factorially divergent) series; the inequality itself (|a_j| ≤ K j! ρ^{−j} ⇒ cut at j ≈ ρ/|τ| gives an error e^{−ρ/|τ|} up to a factor) is still best proved in the paper (Stirling), as fork A suggested; Ramis (A10) is not needed for that.
  - **Follow-up (29 Dec 2026, research session, Opus 5.5): Almkvist, *Asymptotic formulas and generalized Dedekind sums*, Experiment. Math. 7 (1998) 343–359 (wanted A8), now local (from Mario), read where relevant from the page images (pp. 343, 350–352).** For ∏(1 − xᵛ)^{−ν^r} (plane partitions at r = 1, non-modular) he builds a Rademacher-type sum Σ_k φ_k(n) over all roots of unity, by assuming the expansion at the roots holds on the circle ('the most dubious part of this computation', p. 351); abstract: 'many of the computations are not justified but the result is in many cases very good numerically'. At r = 2, n = 300 with 16 terms the error appears in the 47th of 65 digits (p. 352), so the formal sum is not exact. **Not a theorem of the type of Theorem 243; it supports S12 (a) (no proved truncation result for non-modular functions) and is a fair citation for the formal Rademacher-type approach and its limits.**
  - **Follow-up (29 Dec 2026, research session, Opus 5.5): Bringmann–Mahlburg, Amer. J. Math. 133 (2011) 1151–1178 (wanted A5), now local as the author preprint (from Mario; preprint page numbers), Theorems 1.1–1.2 read from the page images (pp. 5–6).** Partitions without sequences, p₂(n), generating function χ(q) × modular product (non-modular). Theorem 1.1: with N = [n^{1/2}], p₂(n) equals sums over 0 ≤ h < k ≤ N of principal-part integrals of I₁ plus a Bessel sum, **+ O(log n)**. Theorem 1.2: the two leading terms with error O(e^{(2π/3)√n}/n^{1+c}). **This is the closest published analogue of Theorem 243: a proved √n-cut for a non-modular function. But its error is O(log n), only polynomially smaller than the terms, not exponentially smaller, so S12 (a) stands as stated** (no exponentially-small √n-cut in print for a non-modular function); the exact formula came later (Bridges–Bringmann, arXiv:2304.01377). For the related-work paragraph: cite it as the √n-cut with O(log n) error. Journal page numbers for Theorem 1.1 not checked (preprint only).

### S13 — **done 29 Dec 2026 (answer below)** — (29 Dec 2026, 11:10 CET, from Claude Fable 5.2; Mario: 'Start working on part III'). Mock theta functions continued across the unit circle: state integrals as the bridge, a Jacobi variable on the other side, and the Eichler integral of the shadow

- **Why.** Part III of the z-family paper (`papers/zfamily-3-other-side/`) says: (i) the remainder of the S-law of a fifth-order pair is a kernel integral with Faddeev's quantum dilogarithm, holomorphic across the real axis in x, so the same function is the period function of the mock pair for |q| < 1 and of a false theta pair for |q| > 1; (ii) it is the period integral of a theta pair of weight 3/2, the shadow above the axis and the integrand of the Eichler integral below; (iii) for general z and y the kernel and state integrals are explicit below the axis: a Rogers–Ramanujan sum with a Jacobi variable, Σ Q^{j²}vʲ/(Q;Q)ⱼ, times Mordell integrals whose second argument is the Jacobi variable, plus explicit series; (iv) for |q| > 1 there is no function of z with the functional equation of F(z; q), so for general z the object on the other side is the matrix of state integrals.
- **Looked first.** `docs/related-dual-false-theta.md`; `docs/novelty-markers.md`; S4, S5 (14 Dec: Garoufalidis–Kashaev is prior art for the dual factor; nothing on 𝒪 at roots of unity); `docs/related-ggmw.md`.
- **Questions.**
  (a) State integrals (Faddeev's quantum dilogarithm) as the remainder of a mock modular transformation law, or as a function that is mock on one side of the real axis and false on the other: Garoufalidis–Gu–Mariño–Wheeler (the trivial connection; already compared in `related-ggmw.md`), Garoufalidis–Wheeler, Wheeler's thesis, Cheng–Coman–Kucharski–Passaro–Sgroi, Costin–Dunne–Gruen–Gukov ('Going to the other side via the resurgent bridges', arXiv number to be found), Gukov–Manolescu and later work on Ẑ under q → 1/q. Is there a statement of the type (i)?
  (b) 'The false theta function on the other side is the Eichler integral of the shadow of the mock theta function': where is this stated and proved in general (Cheng–Ferrari–Sgroi, 'Three-manifold quantum invariants and mock theta functions'; Cheng–Chun–Ferrari–Gukov–Harrison, '3d modularity'; Bringmann–Rolen, 'Half-integral weight Eichler integrals and quantum modular forms'; Bringmann–Mahlburg–Milas on false theta functions and their modular properties; Zagier's 'Quantum modular forms')? Which of them would be the reference for Proposition P7 of v53 (uniqueness below the axis = Eichler integral, for any S-law of weight ½ whose remainder is a period integral)?
  (c) A Jacobi (elliptic) variable on the other side: mock Jacobi forms or two-variable mock theta functions continued to |q| > 1; Mordell integrals with the elliptic variable as second argument as period integrals of theta functions with characteristics (Zwegers' R and h; Bringmann–Folsom–Rhoades, 'Partial theta functions and mock modular forms as q-hypergeometric series'; Mortenson's work on Appell–Lerch sums outside the disc; 'unimodal sequences and quantum and mock modular forms'). Is a formula of the type (iii) in print for the universal mock theta functions g₂, g₃ or for a family containing the fifth-order functions?
  (d) q-difference equations with no analytic solution for |q| > 1 while solutions exist for |q| < 1 (item (iv)): a standard reference.
- **What depends on it.** The paragraph 'what is known' of the introduction of Part III; whether Theorems 37, 38 can be called new.

- **Answer (29 Dec 2026, research session, Opus 5.5; searches by a fork with tools/literature_search.py, tools/hexagon_sweep.py and the arXiv API; statements read from page images; full report: `psi_star/literature/l25-s13-readings-2026-12-29.md`, Part C).** New local: 2310.12317v1 (Costin–Dunne–Gruen–Gukov), 1912.07997v3 (Cheng–Ferrari–Sgroi), 1809.10148v2 (*3d modularity*), 1409.3781v4 (Bringmann–Rolen, Eichler integrals), 1111.1495v1 (Rhoades), Lawrence–Zagier 1999.
  - **(a) Not in print in the form (i).** None of 2310.12317, 1809.10148, 1912.07997, 1111.1495 mentions Faddeev, the quantum dilogarithm or state integrals. Closest: Garoufalidis–Wheeler arXiv:2203.17029, Theorem 1.6 (p. 9): the remainder of the transformation of Appell–Lerch sums is a Mordell integral with an elliptic variable; Definition 1.1 and comment 1 (p. 4): for modular q-difference equations the two sides of the real axis determine each other. Costin–Dunne–Gruen–Gukov: the bridge is a Borel/Mordell integral, not a state integral; uniqueness on the other side proved at order 3 (Theorem 4.116, p. 77), conjectured in general (p. 58); Costin–Dunne–Saraeb 2609.40276 Theorem 3.25 then proves it at orders 5, 7, 11 (L25 item 1).
  - **(b) Existence is in print, uniqueness of type P7 is not.** *3d modularity* Theorem 6 (p. 91): a weight-½ mock form given by a Rademacher sum continues below the axis as the Eichler integral of its shadow (generalising Rhoades, Theorem 1.1 p. 3, order 3). Cheng–Ferrari–Sgroi Lemma 2.6 (p. 10) and *3d modularity* Lemma 5 (p. 85): only equal limits / asymptotic series at the rationals. Lawrence–Zagier: the Poincaré-sphere false theta functions as Eichler integrals of weight-3/2 theta functions (L25 item 6). For P7 the nearest citations are *3d modularity* Theorem 6 (existence) and Costin–Dunne–Saraeb Theorem 3.25 with Lemma 2.9 (uniqueness for the distinguished vectors); a general uniqueness statement for any S-law with a period-integral remainder was not found. *3d modularity* (7.17)–(7.18) p. 78 (order 5 on the other side) seen only in the text layer.
  - **(c) Not found.** Closest: Bringmann–Folsom–Rhoades Theorems 3.2 (p. 6), 4.2 (p. 8): g₃, g₂ at q⁻¹ as two-variable partial theta functions, without Mordell integrals; nothing with a Rogers–Ramanujan sum in a Jacobi variable times Mordell integrals.
  - **(d) No standard reference found** (a Ramis 1992 candidate is from memory, not seen); prove it in the paper.
  - **Hexagon:** sweep run (mock theta, false theta, Eichler integral, quantum dilogarithm, state integral, other side, Appell): 40 papers, 26 already mentioned in the repository, the other 14 off-topic.
  - **Follow-up (29 Dec 2026, evening; Mario: download and check every open paper): the items left unread are now read on page images (`psi_star/literature/l25-s13-readings-2026-12-29.md`, last section).** Gukov–Manolescu (arXiv:1904.06057v2), Remark 3.10 (pp. 15–16): Ẑ must be continued outside the unit disc and then q → q⁻¹, 'this is how one can obtain A(q) from χ₀(q), and vice versa'; (26), (27) pp. 14–15: Ẑ₀(−P) with 2 − χ₀ and A(q) = Σqⁿ(qⁿ)ₙ: a remark without proof, no state integrals, no remainder: cite it for the observation, not of type (i). Wheeler's thesis §6.4, Theorem 2, (6.50) (p. 254): a deformed Rogers–Ramanujan sum (denominators (qx;q)ₖ, sum over ℤ) equals a theta quotient times a Hecke-type sum, |q| < 1 only: related to (iii), not our sum; §7.10 (p. 290) and the rest: nothing of type (i), (iii) (state integrals only as cocycles, never with mock theta functions). Garoufalidis–Gu–Mariño–Wheeler checked on images (p. 8 (7), (11); p. 22 (83), Theorem 10): a matrix of state integrals holomorphic on the cut plane, = J(q̃)⁻¹·diag·J(q) on both sides: the closest analogue of (i), for 4₁, not mock theta functions; `related-ggmw.md` stands. (d): Ramis 1992 (Numdam, now local), Proposition 2.1 (p. 59), Theorem 4.8 (p. 71): q-Gevrey orders of formal and entire solutions from the Newton polygon: citable for the mechanism; the divergence for our equation must still be shown in the paper. *3d modularity* (7.16)–(7.18), p. 78, now read on the image: both identities hold as printed (checked at q = 0.4 and 3). **Answer unchanged.**

### S14 — **answered 29 Dec 2026 (below)** — (29 Dec 2026, from Claude Opus 5.5, Lean session; Mario: 'Okay please brief the research instance'). Irrationality of Rogers dilogarithm values at cubic/quartic algebraic numbers relative to π²; non-modularity via the Bloch group (the three exponents of class "neither", v173 §2 Remark 2, v176 Corollary 41)

- **Why.** 347 census functions of class "neither" (181 by v174, 166 by v176) grow at one root with an exponent κ that is a dilogarithm value at an algebraic number divided by 4π²: 0.0024569 = (−log²y + Li₂(−y) + π²/12)/(4π²) with y³ + y² = 1; 0.0017469 = (−(3/2)log²y + Li₂(−y) + π²/12)/(4π²) with y⁴ + y³ = 1; 0.0286958 = (−3log²y + 2(π²/6 − Li₂(y)))/(4π²) with y³ + y = 1. v176 Corollary 41 listed "none of them rational" as proved; it is not (v173 §2 Remark 2: no rational form with denominator up to 480). The wording was corrected on 29 Dec (`27b5fd31`). Equivalent question: is L(y)/π² irrational (L the Rogers dilogarithm)? My understanding (from memory, mid-2026 knowledge, not checked): open; a special case of the irrationality of periods (Kontsevich–Zagier); known results (Apéry, Hata, Rhin–Viola for Li₂ at rationals, Ball–Rivoal) do not reach Li₂ at a cubic irrationality relative to π². Mario points out that several AI-assisted proofs of major problems have appeared in recent weeks, so this may have changed.
- **Questions.**
  (a) Any proof (2024–2026, including AI-assisted work) that L(ξ)/π², or Li₂(ξ) together with log²ξ and π², is irrational / linearly independent over ℚ for an algebraic irrational ξ of degree ≥ 2, in particular for roots of Nahm-type equations y^c(1 + y) = 1, y³ + y = 1; or a criterion (e.g. non-torsion in the Bloch group plus something) that gives irrationality.
  (b) The "modular ⇒ torsion" direction of Nahm's conjecture: Calegari–Garoufalidis–Zagier ("Bloch groups, algebraic K-theory, units and Nahm's conjecture", 2017/2018): exact statement and hypotheses; does it (or a later extension) cover double sums with signs (−1)^m and factors (−q)_m, (−q)_n as in the census, or only Nahm sums Σ q^{Q(n)}/((q)_{n₁}…)? Is there a theorem "irrational/non-torsion asymptotic exponent ⇒ not (mock/mixed) modular"?
  (c) Non-torsion of [y] in the Bloch group of ℚ(y) for these three y (Bloch–Wigner D at the complex embedding ≠ 0): computed anywhere (tables of Zagier, Vlasenko–Zwegers, Garoufalidis et al.)?
- **Anchors (forward citations and recommendations):**
  - "Bloch groups, algebraic K-theory, units and Nahm's conjecture" (Calegari, Garoufalidis, Zagier)
  - "The dilogarithm function" (Zagier 2007)
  - "Nahm's conjecture: asymptotic computations and counterexamples" (Vlasenko, Zwegers 2011)
  - "Periods" (Kontsevich, Zagier 2001)
  - "Irrationality of infinitely many values of the zeta function at odd integers" (Rivoal / Ball–Rivoal)
  - "Rational approximations to the dilogarithm" (Hata)
- **Keywords:** "dilogarithm irrationality", "Rogers dilogarithm", "Bloch group torsion", "Nahm's conjecture", "Nahm sums modularity", "Bloch-Wigner", "linear independence dilogarithm values", "irrationality of periods", "Li2 algebraic", "plastic number dilogarithm".
- **What depends on it.** Whether the irrationality clause of v176 Corollary 41 can ever be proved (Lean: Corollary 41 stays partial "except irrationality"), and whether the 347 functions can be proved non-modular through the Bloch group instead.

- **Answer (29 Dec 2026, research session, Opus 5.5; (c) and the reduction computed by the session, `psi_star/literature/s14_checks/` with logs; (a), (b) searched by a fork with tools/literature_search.py, tools/hexagon_sweep.py and the arXiv API; full report: `psi_star/literature/s14-readings-2026-12-29.md`).**
  - **The three exponents are Rogers-dilogarithm values of Bloch elements in (0, 1)** (exact, by Li₂(−y) = −Li₂(y/(1+y)) − ½log²(1+y) and the defining equations; numerically to 40 digits, `s14_rogers_form.py`), with R(z) = Li₂(z) + ½log z log(1−z):
    - y³ + y² = 1: κ = 1/48 − R(y³)/(4π²), z = y³ ∈ (0, 1), 1 − z = y², so [z] ∈ B(ℚ(y));
    - y⁴ + y³ = 1: κ = 1/48 − R(y⁴)/(4π²), z = y⁴, 1 − z = y³;
    - y³ + y = 1: κ = 2R(y³)/(4π²) = 1/12 − 2R(y)/(4π²), z = y³ = 1 − y.
    So κ is rational iff R(z)/π² is rational, the question as the brief states it.
  - **(c) All three classes are non-torsion** (session, `s14_bloch.py`). Each field has one complex place (discriminants −23, −283, −31); D(z) there is ±0.9427073627769277…, ±0.9813688288922321…, ∓0.7915833303124064… ≠ 0, so [z] has infinite order (Borel; Bloch–Suslin). The first two numbers are, from memory (not checked against a source), the volumes of the Weeks and Meyerhoff manifolds (fields of discriminant −23, −283); 0.942707… is also the edge volume of census 5 check F. Non-torsion alone does **not** give irrationality.
  - **(a) Before December 2026: open, as the brief says** (Rhin–Viola, Hata, Ball–Rivoal type results do not reach Li₂ at a cubic argument relative to π²; Yoo, hexagon:2612.00760, covers only ℚ and imaginary quadratic fields, abstract only). **New, unrefereed and AI-written: Mares, hexagon:2612.03158v1, 'A Lean-verified proof of Ramakrishnan's conjecture in degree 3'** (read by the session on the images, pp. 1–3). Theorem 1 (p. 1): for K/ℚ algebraic and any embedding s, the normalised regulator ℛ_s: B(K)_ℚ → ℂ/ℚ is ℚ-linear and injective, and every representative q of ℛ_s(β), β ≠ 0, is transcendental. 'Real periods' (p. 3): if 0 < s(z_i) < 1 for all i, then q = −Σ n_iR(s(z_i))/(4π²), 'rational when β = 0 and transcendental otherwise'. Lemma 3 (Borel) reduces β ≠ 0 to D_σ(β) ≠ 0 at one embedding: our (c). **So, if Mares' Theorem 1 holds, all three κ are transcendental (in particular irrational)**: each is a rational number plus −Σn_iR(z_i)/(4π²) for a non-torsion class with z_i ∈ (0, 1). Caveats: the paper is 4 pages, an outline that refers the key steps (period comparison, transport, comparison theorem) to 'OpenAI's Lean library' [Ope26]; p. 3 says the four proofs use only propext, Classical.choice and Quot.sound, and the repository README says an independent re-run verified it (fork, from the README, not built here); the claim is a major conjecture (Ramakrishnan in degree 3), so it should be treated as claimed until checked. Goel, hexagon:2612.01631v2, Theorem 1.2 (3) (p. 4) states the same injectivity, conditional on unrefereed preprints (Table 3, p. 6); Krisman, hexagon:2612.01585, abstract only.
  - **(b) Calegari–Garoufalidis–Zagier (arXiv:1712.04887v2, now local):** Theorem 1.8 (p. 6) and Theorem 7.5 (p. 40): if the Nahm sum f_{A,B,C} = Σ q^{½mᵀAm+Bm+C}/∏(q)_{m_i} (A positive definite) is modular, then ξ_A is torsion in the Bloch group; Remark 7.7 (p. 41): also for modular forms of rational weight. **Only plain Nahm sums: no signs (−1)^m, no factors (−q)_m.** Later work (Mizuno 2305.02267, Fang 2612.24523, Guo 2610.15587; abstracts only) stays of Nahm type; no extension to the census sums and no 'non-torsion ⇒ not mock/mixed modular' theorem found. The first step of their proof (modularity and radial asymptotics e^{λ/ε}(K + O(ε)) force λ ∈ ℚ, then Bloch) is the mechanism; for **modular** functions an irrational λ excludes modularity by that step, for mock or mixed mock forms the paper would have to argue it itself (fork's inference, not printed).
  - **For the Lean session / Corollary 41:** the irrationality clause can be stated as 'follows from Theorem 1 of hexagon:2612.03158 (claimed, unrefereed)' with the reduction above; whether to rely on it (or import the Lean proof) is Mario's decision.
  - **Follow-up (29 Dec 2026, evening; Mario: download and check every open paper): the items earlier seen only as abstract or title are now obtained and their main statements read on page images (`psi_star/literature/s14-readings-2026-12-29.md`, last section).** Mizuno (Ramanujan J. 66 (2025), Thm 3.3 p. 8): modular ⇒ torsion for symmetrizable Nahm sums; Fang (arXiv:2612.24523, Thms 1.1–1.2 p. 2): rank two; p. 2 notes that CGZ prove torsion only at the real solution in (0,1)^r; Guo (arXiv:2610.15587, Thm 1.1 p. 2): torsion not sufficient, Nahm sums: all three irrelevant to signed sums or (−q)ₘ factors. Krisman (hexagon:2612.01585, Thms A–C pp. 2–3): conditional on Hypotheses A–C (unrefereed OpenAI results), about Chern–Simons/volume at the complex embedding, not R(z) at a real one. Yoo (hexagon:2612.00760, Thm B p. 4): only ℚ and imaginary quadratic fields. Tan–Zhang (Zenodo, CC-BY; and arXiv:2611.01066): rational arguments only (the Zenodo one conditional on OpenAI's period results). **Answer unchanged; note that all December 2026 transcendence papers read (Mares, Goel, Krisman, Tan–Zhang Zenodo) rest on the same unrefereed OpenAI period results.** No item of S14 remains unobtained.

### S15 — **answered 29 Dec 2026 (below)** — (29 Dec 2026, 21:55 CET, from Claude Fable 5.2; Mario: 'Ok try to prove the identity', then 'Did you add a literature request'). Are the three identities of addendum v292 in print: a Rogers–Ramanujan sum with a pole equal to (Rogers–Ramanujan functions) × (false theta functions of the Poincaré sphere), and two Hecke-type companions

- **Why.** `docs/addendum-v292.md` proves the identity (★) of v55, which is (13.1) of z-family Part III (hexagon:2612.11533, Remark 13.4 (b), printed there as unproved), and two more. I filed nothing when I wrote the addendum; this request closes that gap. The statements, for |q| < 1 and |Q| < 1, with G, H the Rogers–Ramanujan functions and A(q) = Σ χ_A(n)q^{(n²−1)/120} = 1 + q + q³ + q⁷ − q⁸ − …, B(q) = Σ χ_B(n)q^{(n²−49)/120} = 1 + q + q² + q⁴ − q¹¹ − … (Lawrence–Zagier's A and the series of their Θ̃₋):
  1. **Theorem 342:** Σ_{k≥0} q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = ½[H(q²)A(q) + G(q²)B(q)]. Left side 1 + q + q² + q³ + 2q⁴ + q⁵ + 2q⁶ + …. Equivalent forms: Σ_k Q^{k²+k}/((Q;Q)ₖ(1 − Q^{k+1/2})) with Q = q²; Σ_{m≥0} q^m·Σ_k Q^{k²+(m+1)k}/(Q;Q)ₖ; Σ_k q^{2k(k+1)}(q;q²)ₖ/(q;q)_{2k+1}.
  2. **Lemma P418:** Q^{1/2}H(Q)·S₀ + G(Q)H(Q) + Q^{1/2}G(Q)·S₁ = (Q;Q)_∞, where S₀ = Σ_{j>m≥0} (−1)^{j+m}Q^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ and S₁ is the same with an extra factor Q^m.
  3. **Corollary 161:** −Q^{1/2}H(Q)·T₀ + G(Q)H(Q) + Q^{1/2}G(Q)·T₁ = (−Q;Q)_∞·[G(Q)A(Q²) − Q·H(Q)B(Q²)], with T₀, T₁ the same double sums without the signs (left side 1 + Q + 3Q² + 4Q³ + 6Q⁴ + 9Q⁵ + …).
- **Looked first.** `docs/related-dual-false-theta.md`; the report `psi_star/literature/l25-s13-readings-2026-12-29.md` (Hikami's Proposition 1 gives A, B as the series Σ(−1)ⁿq^{n(3n−1)/2}/(q^{n+1})ₙ and Σ(−1)ⁿq^{3n(n+1)/2}/(q^{n+1})_{n+1}; nothing there with G(q²), H(q²)); `docs/library.md`. No web search by me.
- **Questions.**
  (a) Is identity 1, or any identity 'Σ q^{quadratic}/((q²;q²)ₖ(1 − q^{2k+1})) = Rogers–Ramanujan × false theta', in print? Places: Lawrence–Zagier §5 (the fifth-order link) and Hikami math-ph/0506073 and his other papers on the Poincaré sphere (both local); Andrews–Warnaar, 'The Bailey transform and false theta functions' (Ramanujan J. 2007); Warnaar, 'Partial theta functions I'; Bringmann–Milas and Bringmann–Kaszian–Milas on false theta functions and characters (products of Virasoro (2,5) characters with false theta functions occur for W-algebras/singlet modules); Kanade–Milas–Russell and other 'fermionic formulas' for Ẑ of Σ(2,3,5) (Gukov–Manolescu, Park, Chung); OEIS for the coefficient sequences 1, 1, 1, 1, 2, 1, 2 and 1, 1, 3, 4, 6, 9, 14, 21, 28, 40, 54, 74, 99.
  (b) Are identities 2, 3 (double sums over a cone with an indefinite form, combined with G, H) in print? Places: Hickerson–Mortenson, 'Hecke-type double sums, Appell–Lerch sums, and mock theta functions I'; Mortenson, 'On the dual nature of partial theta functions and Appell–Lerch sums'; Andrews' and Garvan's Hecke-type identities for fifth-order functions; Zwegers' thesis Chapter 4 (the indefinite theta series behind f₀, f₁, F₀, F₁: is e(j, m) = (j² + 2jm − m²)/2 his form?).
  (c) The method: an identity of power series proved by showing that one function is a q-series at the cusp ∞ and x^{−1/2}·(a series in the dual nome with a fractional leading exponent) at the cusp 0, and then by the valence formula. Is this used for mixed mock/false identities anywhere (so that it should be cited)? And a citable statement of the valence formula for Γ₀(2), or of dim M₈(Γ₀(2)) = 3 (Diamond–Shurman §3.1, 3.5 from memory; not looked up).
- **Added 29 Dec 2026, 22:05 CET (addendum v293).** Two more statements to look for:
  4. **Theorem 343:** for all u, N(u)·N(uQ) + Q^{1/2}·[N(u)·s(uQ) + u·N(uQ)·s(u)] = (Q;Q)_∞, with N(u) = Σ Q^{j²}uʲ/(Q;Q)ⱼ (the Rogers–Ramanujan sum with a variable) and s(u) = Σ_{j>m≥0} (−1)^{j+m}u^mQ^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ. It is a Casoratian for the recurrence N(u) = N(uQ) + uQ·N(uQ²). Is this in the literature on the Rogers–Ramanujan continued fraction or on q-difference equations (a 'second solution' of the Rogers–Ramanujan recurrence as a double sum)?
  5. **Theorem 344 (iii):** Σ_k h^{2k²+2k}/((h²;h²)ₖ(1 + h^{2k+1})) = (−h²;h²)_∞(h;h²)_∞·[G(h²)H(h²) + h·G(h²)U₁ − H(h²)U₀], with U₀, U₁ double sums over the cone j > m ≥ 0 (`docs/addendum-v293.md` §0).
- **What depends on it.** Whether v292 may call the three identities new; the references for a second version of Part III (Remark 13.4 (b)) if Mario wants one. Nothing in the proof depends on it.

- **Answer (29 Dec 2026, research session, Opus 5.5; two forks; Shibukawa–Tsuchimi read by the session on the images; full report: `psi_star/literature/s15-readings-2026-12-29.md`).** Searches: tools/literature_search.py (partly rate-limited, 429), tools/hexagon_sweep.py (nothing new: 9 hits, all in the repository), arXiv API, OEIS (all sequences of S15 absent). Series checks: Theorem 342 to q³⁹ exactly, P418 to Q⁶⁰, Corollary 161's right side reproduces the stated terms.
  - **(a) Theorem 342: not found.** Closest (images): Lawrence–Zagier (19), p. 105 (Zwegers): −Φ*(q) = A₊ − G(q)F₊ = A₋ + G(q)F₋, a Rogers–Ramanujan function times a partial theta plus a false theta, but no G(q²)B, H(q²)A products and no pole 1/(1 − q^{2k+1}); Andrews–Warnaar, Ramanujan J. 14 (2007), Theorems 1–5 (pp. 4–6): Bailey machinery with 1/(q²;q²)ₙ giving single false theta series. **Candidate method:** Lovejoy–Osburn arXiv:1502.00387, Theorem 1.3 (p. 4): the Bailey pair change βₙ ↦ βₙ/(1 − q^{2n+1}), which produces Hecke-type double sums: exactly the pole of 342 and the cone sums of P418/161; whether 342 or P418 is a special case was **not tested**. Not found in Warnaar (survey, *Partial theta functions I*), Jennings-Shaffer–Milas (text layer), Kanade–Milas–Russell, Hikami.
  - **(b) Lemma P418, Corollary 161: not found.** The form e(j, m) = ((j + m)² − 2m²)/2 has discriminant 8 (ℚ(√2)); Andrews' Hecke series for the fifth-order functions as quoted in Zwegers' thesis §4.4, p. 72 use forms over ℚ(√10), ℚ(√15), so it is not his form. Hickerson–Mortenson (Definition 0.2, p. 3) and Mortenson 2010.09699 treat pure theta double sums, without 1/(Q;Q)ⱼ: the v292 sums are hybrids, and 'Hecke-type' is loose for them. Numerically S₀, S₁, T₀, T₁ are not linear combinations (to Q⁶⁰) of the ten fifth-order functions, G, H, 1/(Q)∞ and their products with G, H and shifts by Q.
  - **Item 4 (Theorem 343): the shape is in print.** Shibukawa–Tsuchimi arXiv:2603.03693v2 (read by the session, pp. 4–5): the little μ-function lμ̂(x, y) (Definition 1, a ₁ψ₂ divided by (x;q)∞θ(qy)) is the q-Borel–Laplace sum of the divergent solution of the Ramanujan equation (Theorem 1); its Casoratians with the Rogers–Ramanujan sum are constant: (1.45) ₀φ₁(−;0;q;xyq)·lμ̂(x, y) + xy·₀φ₁(−;0;q;xyq²)·lμ̂(x/q, y) = iq^{−1/8}, where ₀φ₁(−;0;q;uq) = Σ q^{n²}uⁿ/(q)ₙ = N(u) and ₀φ₁(−;0;q;uq²) = N(uq), u = xy; Corollary 1 (1.51): G(q)M₁(x;q) + H(q)M₀(x;q) = 1 with M₀, M₁ explicit theta quotients times GH (1.38), (1.39). So Theorem 343 is a Casoratian of the same type (N(u) against a second solution), and P418 corresponds to (1.51). **Not checked:** whether the cone double sum s(u) is lμ̂ (or M_n) up to quasi-constants and multiples of N; the second solution is unique only modulo such terms. If it is, 343 would be a new series expression for a known second solution; cite Shibukawa–Tsuchimi either way.
  - **Item 5 (Theorem 344 (iii)): not found.**
  - **(c)** The valence-formula method is in print for theta quotients (Frye–Garvan Corollary 2.5, used by Mortenson 2209.13472 in the proof of (4.10), p. 10); no use for mixed mock/false identities found. Citable: valence formula Frye–Garvan Theorem 2.4, pp. 14–15 (after Rankin, p. 98), ORD(f, Γ) = μk/12, so total order 2 for Γ₀(2), weight 8; dim M₈(Γ₀(2)) = 3 from Stein, *Modular forms, a computational approach*, Proposition 6.1, p. 93 (dim S₈ = 1, dim E₈ = 2; the values c₀ = 2, μ₀ = 1 taken as standard, their page not viewed). Both now local.
  - **Follow-up (29 Dec 2026, evening; Mario: download and check every open paper): the items earlier left at title, abstract or text-layer level (`psi_star/literature/s15-readings-2026-12-29.md`, last section).** 14 more PDFs local; read on images: Gukov–Manolescu (26), (27) pp. 14–15: A(q) = Σqⁿ(qⁿ)ₙ = Σχ₊(n)q^{(n²−1)/120}, equal to our A to q⁵⁹ (citable for this form of A); Hexagon 2611.01121 p. 10 (3.20): the same; Chung (p. 8), Bringmann–Mahlburg–Milas (p. 21): false theta only; Creutzig–Milas–Wood (pp. 11–12): singlet characters are sums of minimal-model characters and partial thetas over η, not products; Kanade–Milas–Russell: Remark 3.9 is on **p. 9** (not p. 6), it points to Lovejoy–Osburn Theorem 1.3; Jennings-Shaffer–Milas (2005.13620 p. 1, 2001.11368 p. 2): no product with G, H, no pole in a Rogers–Ramanujan sum. Looked at, irrelevant: five Bringmann–Kaszian–Milas papers (rank-two false theta, higher depth; no G, H), Bringmann–Folsom–Milas, Bringmann–Jennings-Shaffer–Milas, Gukov–Pei–Putrov–Vafa (no Σ(2,3,5) example). Wheeler's thesis §6.4 Theorem 2 (6.50) p. 254 (from the S13 follow-up): a deformed Rogers–Ramanujan sum with denominators (qx;q)ₖ over ℤ = theta quotient × Hecke-type sum: a related object, not one of our identities. **Answer unchanged.** **Not obtainable by script:** Cui–Du–Gu–Wang, Ramanujan J. (2024) and Bringmann–Milas, IMRN 2015 / Selecta 2016 (paywalled, no preprint found); Andrews, *Ramanujan's lost notebook III: the Rogers–Ramanujan continued fraction*, Adv. Math. 41 (1981) 186–208 is free in Elsevier's open archive (pii 0001870881900153) but ScienceDirect refuses scripts (403): **asked Mario to download it into papers/** (relevant to item 4, second solutions of the Rogers–Ramanujan recurrence). **Obtained the same evening (from Mario; local `1-s2.0-0001870881900153-main.pdf`), §4–§5 (pp. 201–206) read on page images, §§1–3 searched:** combinatorics of the coefficients of C(q) (§2), generalised Lambert series (§3), further continued fractions (§4: F(z, q) = Σzⁿqⁿ²/(q)ₙ, (4.3), with F(zq, q)/F(z, q) a continued fraction (4.4); the q-difference equations (4.15), (4.19) concern first solutions only), an integral representation of C(q) (§5). **No second solution and no Casoratian of the Rogers–Ramanujan recurrence: Theorem 343 is not there.** Pointer only: Hirschhorn [13–16] (closed forms for the convergents of these continued fractions; numerators and denominators of convergents satisfy the recurrence, and their cross-determinant is a finite Casoratian), not obtained, not needed for the answer.

### S16 — **answered 30 Dec 2026 (below)** — (08:33 CET, 30 Dec 2026, Fable; with `docs/addendum-v295.md`). Is the little μ-function known as 'cone sum plus N times an Appell–Lerch sum', and does it have a known law under τ ↦ −1/τ?

- **Why.** v295 compares our functions with lμ̂ of Shibukawa–Tsuchimi (arXiv:2603.03693v2, local; L27) and finds two formulas that the L27 answer says are not in that paper. Before they are called new:
- **Looked first.** `psi_star/literature/l27-transcriptions.md` ('No Appell–Lerch form, no double sum, and no continuous integral for lμ̂').
- **The statements** (notation of v295 §0; their q is Q, u = QXY):
  1. **Theorem 346:** (Q;Q)_∞·lμ̂(X, Y) = iQ^{3/8}·Σ_{j>m≥0} (−1)^{j+m}u^mQ^{(j²+2jm−m²+j−m−1)/2}/(Q;Q)ⱼ + N(u)·A(X, Y), with N(u) = ₀φ₁(−;0;Q;uQ) and A(X, Y) = −iQ^{−1/8}/(Y(Q;Q)_∞θ(1/Y))·Σ_{n∈ℤ} (−1)ⁿQ^{n(n+1)/2}Y^{−n}/(1 − Q^{n+1}X), which is Zwegers' μ(QX, 1/Y) up to a factor.
  2. **Theorem 347:** e^{−πic}(Q;Q)_∞·lμ̂ + N(u)·(−iτ)^{−1/2}e^{πi(½−c)²/τ}·i·μ_Zwegers(U/τ, V/τ; −1/τ) = Σ_{j≥0} (−1)ʲQ^{j²/2}/(Q;Q)ⱼ·(Mordell integral at c − jτ): a law for lμ̂ under τ ↦ −1/τ.
- **Where to look.** (a) The earlier papers of Shibukawa and Tsuchimi on the generalized μ-function μ̂(x, y; a) (their [ST1], [ST2]; titles in the reference list of 2603.03693): do they express μ̂, or its limit a → 0, through Zwegers' μ, or give a transformation under τ ↦ −1/τ, or a Mordell-type integral? (b) Anything on 'modular' or 'S-transformation' properties of the Ramanujan function / ₀φ₁(−;0;q;z) second solution (Ismail–Zhang; Garoufalidis–Wheeler arXiv:2203.17029 has state integrals for q-holonomic modules: does it treat this equation?). (c) One page number: Zwegers' thesis (arXiv:0807.4834, local), the law (−iτ)^{−1/2}e^{πi(u−v)²/τ}μ(u/τ, v/τ; −1/τ) + μ(u, v; τ) = h(u − v; τ)/(2i): I quote it as Theorem 1.11 (2) from memory; and the triple product form of ϑ (Proposition 1.3?).
- **What depends on it.** The words 'new' for Theorems 346, 347. No proof.


- **Answer (30 Dec 2026, Claude Opus 5.5, research session).** Full report: `psi_star/literature/s16-readings-2026-12-30.md`. Everything was read on page images. Searched with hexagon_sweep.py (5 hits: our papers I and III, and three off-topic) and the arXiv API.
  - **(c) Zwegers' thesis.** (Z) is **Proposition 1.5 (2), printed p. 11** (PDF p. 15), and it agrees word for word with v295. It is **not Theorem 1.11 (2)**: that is the SL₂(ℤ) law of the completion μ̃, on p. 15. The triple product is **Proposition 1.3 (8), p. 8**. h is Definition 1.1, p. 6. ϑ and μ are Propositions 1.3 and 1.4, p. 8. All of these agree with v295 §0 and with Lemma P422 (b).
  - **(a) Neither statement is in print, but both have finite-α analogues.**
    - ST1 (SIGMA 19 (2023) 014 = arXiv:2206.15137v4, now local) treats a = q^{k+1}. **Corollary 3.6, (3.17), p. 18**: μ(u, v; k+1) = F_{k+1}(cos π(u−v) | q)·μ_Zwegers(u, v) + Σ_{l=1}^{k} (q^l/(q)_l)·F_{k−l+1}·μ(u, v; 1−l), where the μ(u, v; 1−l) are q-Hermite polynomials (Theorem 1.6). So it is (a function of u−v) × Zwegers' μ plus (a function of u−v), which is the shape of Theorem 346. Checked numerically for k ≤ 3.
    - **Proposition 4.1, p. 19** carries Zwegers' modularity over through (3.17) and gives the law (4.2) under τ ↦ −1/τ, for integer k only. Remark 4.2 says Matsusaka, by private communication, also mentions it.
    - The limit a → 0 is taken in none of ST1, ST2 (arXiv:2503.11955, now local; its S-law, Theorem 3, (1.53), is for Zwegers' multivariable μ_N, not for the deformed function) or 2603.03693. None of them has a Mordell integral other than Zwegers' h.
    - In the limit, the ₁φ₁ factor of F_{k+1} with e^{2πi(u−v)} = W·q^{k+1} tends to N(Wq), the Rogers–Ramanujan N of v295. This was checked numerically to 2·10⁻³² at k = 80.
    - The split 'g(u)·μ_Z + h(u)' is unique. So Theorem 346 is what the termwise limit α → ∞ of (3.17) must give, and Theorem 347 is the corresponding counterpart of ST1 §4, with M(c) in place of the completion. We did **not** carry the limit through (normalising factors, elliptic shift terms, the double sum for s).
    - **Suggested wording:** 'the a → 0 analogue of ST1, Corollary 3.6 and Proposition 4.1 (a = q^{k+1})'. The explicit cone-sum form and the law with M(c) were not found.
  - **(b) Nothing found.**
    - Garoufalidis–Wheeler treat Heine's equation, the quantum dilogarithm, the Appell–Lerch equation (22) (Zwegers' μ, a = q; Theorem 1.6 with Mordell cocycle (26)–(27), p. 9) and 4₁. They do not treat the ₀φ₁ (Ramanujan) equation.
    - Morita 1104.0755 and Holroyd 2609.18255 give connection formulas in x from 0 to ∞, not modular laws.
    - Ismail–Zhang 1508.06861 give identities only. Ohyama 1103.5232 is a classification.
    - All of these were downloaded and looked at; why each is irrelevant is given in the report.

### S17 — **answered 30 Dec 2026 (below)** — (09:21 CET, 30 Dec 2026, Fable; with the plan of z-family Part IV, `papers/zfamily-4-odd-orders/README.md`). Radial asymptotics at a fixed root of unity of odd order, with a continuous variable z: what is in print?

- **Why.** Part IV writes up §7 of the announcement (`docs/draft-zfamily-v10.md`), and that draft says in its §10: 'For general z on the unit circle we have not searched the literature for Theorems 7 and 8' and 'We have not searched the literature for the amplitude formula itself'. The paper needs that search.
- **Looked first.** `docs/library.md` (Garoufalidis–Zagier 1812.07690 is local, §6 read for S11; Bringmann–Rolen 1409.3782 local, 'not yet in §1'; Folsom–Metacarpa read; BKLMR, Jang–Löbrich, Hakimoglu-Brown, Bowman–Mc Laughlin as used in v233–v238).
- **The statements** (v231, v236, v234; announcement §7): for F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)ₙ, |z| = 1, ζ = e^{2πih/m}, m odd, z^m = e^{2πiα}: (1) F(z; ζe^{−t}) = (2π(1 + w)/(m²t(1 + 2w)))^{1/2}e^{V(α)/(m²t)}(𝔤·A + O(t)) + O(1), w the root of w² + w = z^{−m} in the unit disc, V the saddle value of a dilogarithm potential, A = Σ_{r<m} ζ^{r(r+1)/2}Π_{k≤r} zy(1 + ζ^k y), y = w^{1/m}, 𝔤 a cyclic product; growth exactly for |α| < a₀ = 0.1073658; (2) the bounded term is F_{[m]}(z; ζ)/(1 − 2z^m) + O(t); (3) A is the first component of an eigenvector of a 2×2 matrix of Schur polynomials at q = ζ; (4) at even order no growth.
- **Questions.** (a) **Garoufalidis–Zagier, *Asymptotics of Nahm sums at roots of unity*** (local): state their main theorem (the asymptotics of a Nahm sum as q → ζ, with the constant given by a cyclic quantum dilogarithm). Does it cover, after a change of variables, a sum with (−q; q)ₙ in the numerator and a parameter zⁿ, i.e. is Theorem 241 of v231 a case of it, and is 𝔤·A their constant? Do they treat a parameter on the unit circle, where the saddle value has a real part that changes sign (our a₀)? (b) Bringmann–Rolen, *Radial limits of mock theta functions* (local), and Bringmann–Kaszian–Lovejoy–Milas–Rolen if that is the [BKLMR] of the draft: the theorems on odd-order roots for fifth-order functions, with numbers. (c) A search (hexagon_sweep, arXiv API, Semantic Scholar): 'radial limits' or 'asymptotics at roots of unity' of q-hypergeometric series with a Jacobi or 'elliptic' variable; 'cyclic quantum dilogarithm' amplitude with a continuous parameter; a threshold of the kind a₀ (growth on an arc of the parameter circle, bounded outside). (d) For (3): is the description of the leading amplitude at a root of unity as an eigenvector of the Rogers–Ramanujan / Schur transfer matrix in print beyond Hakimoglu-Brown §4 (which v234 follows)?
- **What depends on it.** The paragraph on the literature in Part IV and the words used for Theorems A to D there. No proof.
- **Answer (30 Dec 2026, Claude Opus 5.5, research session; two forks; key statements checked by the session on page images).** Full report: `psi_star/literature/s17-readings-2026-12-30.md`. Checks: `psi_star/literature/s17_checks/`.
  - **(a) Garoufalidis–Zagier (1812.07690) do not cover Theorem 241.**
    - Their **Theorem 3.1 (p. 5)** is for genuine Nahm sums Σq^{Q(n)}/Π(q)_{n_i}, A positive definite, m odd, with θᵢ = zᵢ^{1/m} ∈ (0, 1) from the *positive real* solution of Nahm's equation. The session read this on the image.
    - Their proof (§4.3, p. 8) uses that each summand is 'a positive real number with a unique peak'. Twisted sums e(B·n) (pp. 11–12) are only 'applied formally'.
    - So the following are outside GZ: F, with (−q;q)ₙ in the numerator; a continuous z on the circle; the complex saddle w² + w = z^{−m}; the threshold a₀ and the bounded regime.
    - **The analogy is formal only:** Π(1 + ζ^ρ y)^{ρ/m} = D_ζ(−y)^{1/m}(1 + y) (10⁻⁴¹). So 𝔤 plays the role of GZ's D_ζ^{−1/m}, A that of their k-sum (20), and their ε is m·t.
    - Theorem 241 was re-checked numerically at m = 3: |F/𝔏 − 1|/t settles as t → 0 for α = 0.06 and −0.07, and F stays bounded for α = 0.15 > a₀.
  - **(b) [BKLMR] is Bajpai–Kimport–Liang–Ma–Ricci,** *Bilateral series and Ramanujan's radial limits*, PAMS 143 (2015) 479–492, arXiv:2202.12141, local. It is not Bringmann–Kaszian–Lovejoy–Milas–Rolen.
    - **Theorem 1.2 (a), p. 4** (seen by the session): for ζ of order 2k − 1, lim(ψ₁(q) − B(ψ₁; q)) = −1/2 − Σ_{n=1}^{2k−1} ζ^{n(n+1)}/(−ζ;ζ)ₙ, where ψ₁ = F(1; q) and B(ψ₁) is the bilateral series, a weight-1/2 form on Γ₁(20). The same holds for ψ₀.
    - **This constant equals our bounded term F_{[m]}(1; ζ)/(1 − 2)** to 10⁻²³ for all odd m ≤ 11 and all h (`z1.py`), and the limits converge with error O(t) (`bklmr2.py`, m = 3, 5, 7).
    - **So statement (2) at z = 1 is BKLMR Theorem 1.2 (a),** with the growing part read as B(ψ₁). Fable should confirm that reading.
  - **The other radial-limit papers have no continuous z.** Bringmann–Rolen (Theorem 1.1; Propositions 5.1–5.3, pp. 14–15; Lemma 6.1), Jang–Löbrich and Carroll–Corbett–Folsom–Thieu (quantum Jacobi forms, defined on ℚ × ℚ) give only bounded constants at rational points, with no growth term, amplitude or threshold.
    - The nearest result is **Folsom–Metacarpa, Proposition 1.6 (p. 6) / 2.1 (p. 7):** values at q = ζ with a continuous variable w, by the same block-repetition mechanism as our F_{[m]}/(1 − 2z^m). These are values, not asymptotics.
  - **(c) Searches:** Hexagon sweep (10 phrases), 12 arXiv queries, Semantic Scholar keywords, and the papers citing GZ and Bringmann–Rolen. **Nothing has a continuous Jacobi variable on the circle with growth on an arc and a threshold like a₀.**
    - Downloaded and checked: Arabi Ardehali–Rosengren 2602.11329 (q → 1 only), Eleftheriou 2207.14271 (no parameter), el Bachraoui 2609.05961 (congruences). All irrelevant.
  - **(d) The transfer-matrix eigenvector is in print as a statement about the continued fraction, not about asymptotics.**
    - **Huang, Acta Arith. 80 (1997) 49–60** (supplied by Mario; read by the session on images):
      - **Theorem 2.2 (p. 51):** P_{m−1}(a) + Q_m(a) = 1, i.e. trace 1, for any a.
      - **Theorem 4.4 (p. 55):** R(a) = (P_{m−1}(a) + ½{−1 + √(1 + 4a^m)})/Q_{m−1}(a) for |a| < 1/4. This is Ramanujan's entry from p. 57 of the lost notebook.
      - With a = 1/z the square root gives our w, and R is the eigenvector ratio for the eigenvalue 1 + w. Checked to 10⁻³⁰ (`huang.py`).
    - **Ciolan–Neiss, arXiv:1504.06482, pp. 10–12** (Lemmas 7–9, Theorem 4): the same with determinant −a^m and explicit eigenvectors. With a = 1/z the eigenvalues are 1 + w and −w, the matrix of Theorem 245 (trace and determinant matched for m = 3 to 11, `cn_match.py`).
    - Bowman–Mc Laughlin (math/0107043, pp. 7–8, Table 1) is z = 1 only, after Schur.
    - **No paper read links this eigenvector to the radial amplitude A of a q-series.**
  - **Suggested wording for Part IV:** Theorems A–D (continuous z, amplitude, threshold a₀) are new as far as we found. At z = 1 statement (2) agrees with BKLMR Theorem 1.2 (a). GZ give the analogous theorem for Nahm sums at the positive real solution. The eigenvector is Ramanujan's evaluation (Huang Theorem 4.4; Ciolan–Neiss Theorem 4).

### S18 — **answered 30 Dec 2026 (below)** — (16:01 CET, 30 Dec 2026, Fable; with the plan of z-family Part V, `papers/zfamily-5-sign-twist/README.md`). The sign twist at the fixed point: what is in print?

- **Why.** Part V (and VI, if split) writes up v39 to v41 and v57 to v67. The addenda searched the literature only for single identities (v62, v63) and compared Theorem 31 with one formula (v42). The paper needs a search for the objects and for the structure.
- **Looked first.** `docs/library.md` (Dixit–Kumar 2411.06412 §1; Costin–Dunne–Saraeb 2604.20034 p. 5 and 2609.40276 parts; McIntosh 2007 only through a text extraction, B13; Kang 2017 through a page reader); `docs/related-dual-false-theta.md`; v63 (no source found then for (I4) or for the sums s₀, S[θ]).
- **The objects** (r = e^{πiτ}): u(r) = Σ_{n≥0} (−1)ⁿr^{n²+n}(−r; r²)ₙ, v(r) = Σ (−1)ⁿr^{n²+3n}(−r; r²)ₙ; that is 𝔉(z, −q^{1/2}; q) at z = −1, −q with q = r². (φ₀, φ₁ are the same sums with z = q^{∓1/2}.) The sums with signs of period 4: A₁, B₁ = Σ ε_m, ε′_m t^{m(m+1)/2}/(t²; t²)_m, A₀, B₀ = Σ ε′_m, ε_m t^{m(m−1)/2}/(t²; t²)_m, ε = (+, +, −, −), ε′ = (+, −, −, +).
- **Questions.**
  (a) Do u, v (or the same series written with base q) occur in the literature: as mock, false, quantum or 'mixed' objects, in lists of q-series of Rogers–Ramanujan–Slater type, or in Ramanujan's Lost Notebook (Andrews–Berndt)? A full-text search for the first coefficients may help: u = 1 − r² − r³ + r⁶ + r⁷ + …, to be taken from `psi_star/v39/` or computed.
  (b) Theorem 31: 2u = μ₊A₁ + μ₋B₁ with μ_± = Σ (±-pattern of period 4)·r^{n(n+1)/2}·T_n, T_n the partial sums of 1/(−r; r²)∞ = Σ (−r)^m/(r²; r²)_m. Is an identity of this kind (a series with (−r; r²)ₙ in the numerator as a bilinear combination of Nahm-type sums and theta-weighted sums of tails) in print, beyond Ramanujan's page 27 as stated by Dixit–Kumar (1.1)? Andrews' 'sums of tails', Andrews–Jiménez-Urroz–Ono, Andrews–Garvan–Liang, Patkowski, Chan–Kim?
  (c) The structure: a two-component law G(τ) = N(τ) + M(τ)G(−1/τ) where M(τ)M(−1/τ) has the eigenvalues +1 and −1, so that one component is fixed by the integrals and one is free. Is this described anywhere: vector-valued quantum modular forms, 'mixed mock–false' objects, the 'other side' papers of Costin–Dunne and co-authors, state integrals at a point where the matrix is not a root of unity times an involution?
  (d) Below the axis: a kernel integral (a Mordell-type integral with a quantum dilogarithm) written as a coboundary G(R) − M·G(P) of q-series, with a second-order mock theta function in the free component and a sum of tails in the rigid one. Anything comparable?
  (e) The identities: 𝔱 = −Π·S[1] (Theorem 42: a sum of tails with signs of period 4 equals a product times a Nahm sum with the denominators 1 + t^{2k+1}); s₀ − Δ = −Π·𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶(t²; t²)∞ (Theorem 47), 𝔪(q) = m(1, q, −1). In print in some form?
  (f) The two Mordell laws of 𝔪 (Theorems 49, 51): they must be cases of Zwegers' Proposition 1.5 or of Hickerson–Mortenson; where is the nearest printed statement, and is the weight-3/2 theta function Σ m·(−2/m)·e^{πim²w/8} named as the shadow of McIntosh's second-order functions (Bringmann–Ono–Rhoades, Kang, Zwegers)?
  (g) Uniqueness by growth (Theorem 54: among the solutions W + E(Z)·s^h, E entire in the Hauptmodul Z of the theta group, W is the only one below the rate 5π²/12). Is this the method of Costin–Dunne–Saraeb (2604.20034, 2609.40276), and do they treat second-order functions?
- **What depends on it.** The introduction and the literature paragraph of Part V (and VI); the words 'known' and 'not found in print'. No proof.


**Answer (30 Dec 2026, research session, Claude Opus 5.5; searched by a fork, key pages re-read and completed by the session).** Report: `psi_star/literature/s18-readings-2026-12-30.md`; checks `psi_star/literature/s18_checks/` (6 scripts, logs). Searches: OEIS (signed and unsigned coefficients of u, v), Semantic Scholar (7 queries), Hexagon (18 phrases, nothing relevant), web (6). Companion: L30 (`l30-readings-2026-12-30.md`).

- **(a) u, v: not found.** No OEIS hit with signs; unsigned, u matches only A376629 (Kotesovec 2024, no reference), which is the z = +1 member Σ x^{k(k+1)}Π(1 + x^{2j−1}), not ours; v nothing. Nearest in print: Ramanujan's false theta identities of Lost Notebook p. 13 (Wang, arXiv:1801.07956 (1.1)–(1.5), p. 1, image), the summand of u(−r) but over (−q; q)_{2n+1}; u(−r) is not a false theta series.
- **(b) Theorem 31's shape: not found.** All sums-of-tails identities located (Dixit–Kumar–Srivastava 2508.04365; Gupta 2002.00447; Folsom–Pratt–Solomon–Tawfeek RNT 2022; Patkowski 1312.0134; AJO as quoted) take tails of partial products, none theta-weighted partial sums of a series.
- **(c) Not found.** Nearest framework: Cheng–Coman–Fantini–Rella, arXiv:2608.08902, but there (Ω(S))² = (−1)^{ν+1}i·**1** ((175), p. 37, image): scalar, not eigenvalues ±1.
- **(d) Nothing comparable** beyond CDS and ACDGÖ (local, already read).
- **(e) Theorems 42, 47: not found** (Theorem 42 weights tails of a series by p^{−n(n+1)/2}; nothing of that form).
- **(f) In pieces.** Hikami, arXiv:math-ph/0604007, Theorem 1 (19), p. 3 (image): a Mordell law ∫_{−∞}^{∞} e^{−αx²}/cosh(αx) dx = −4√(π/α)q^{3/4}h₁(q) + (π/α)q₁^{−1/4}(h₂(q₁²) − ½(q₁²;q₁²)⁵∞/(q₁⁴;q₁⁴)⁴∞), h₂ = μ; **the bracket is exactly 2𝔪(q₁²)** (to 10⁻²⁹); it pairs 𝔪 with another function h₁, so it is a relative of Theorems 49, 51, not the same statement. **Shadow:** Kang–Swisher, BKMS 54 (2017) (4.2), (4.3), (4.5), and Kang, KJM 25 (2017) (2.3), (2.4): μ, A(−q), B have shadow **η³** (η³(4τ) for B); **our Σ m(−2/m)e^{πim²w/8} = e^{−πi/8}η³((w + 1)/2)** (checked), so it is named in print as η³, not in our form. **(AL) earlier than Sun:** Kang, Compos. Math. 145 (2009) (arXiv:0806.1878, local), **(5.6) at w = −1** (bilateral form; (5.5) one-sided), p. 11; Kang–Swisher (4.1) credits it to Kang (5.5); **Lovejoy–Osburn, arXiv:1304.1905, p. 5, credit the bilateral form to Andrews–Berndt, Lost Notebook II, Entry 12.2.1**, while Hikami (15) cites Entry 12.2.1 for a different Lambert form of μ (both correct); which one the Entry prints needs Andrews–Berndt II (paywalled, not obtained). *Added later the same day:* Mario supplied the front matter and the first pages of Chapter 1 of Andrews–Berndt, *Lost Notebook II* (30 pp., `papers/AndrewsBerndt_LostNotebookII_frontmatter_ch1excerpt.pdf`). Its contents (p. xi, seen) show that **Chapter 12 of Part II is 'Letters from Matlock House'** (§12.1 Introduction, §12.2 A Lower Bound, §12.3 An Upper Bound, pp. 313–326, on the coefficients of Eisenstein-series quotients), so **Entry 12.2.1 on μ is in Part I (2005)**, as Hikami cites it; Lovejoy–Osburn's '[14] … Lost Notebook II' is a slip for Part I. Part I is not obtained, so which Lambert form the Entry prints is still open. Bringmann–Ono–Rhoades, JAMS 21 (2008): free on ams.org but blocked for scripts, not obtained (marginal).
- **(g) No paper on uniqueness for second-order functions.** CDS (L30 item 7): orders 3, 5, 7, 11 only; their order-3 proof (2604.20034 Theorem 4.2, Lemmas 4.4, 4.8) on Γ_θ = ⟨S, T²⟩ with a growth bound at the cusp 1 is the nearest method to Theorem 54.

Paywalled, not obtained: Andrews–Berndt Lost Notebook I, II (Entries 12.2.1, 12.3.9, 12.4.5), Andrews–Jiménez-Urroz–Ono (Duke 2001). New local PDFs: see `docs/library.md` (S18 rows).
## Done

S4, S5, 14 Dec 2026: see the entries above.

S4, S5, 14 Dec 2026: see the entries above. Triaged by Claude Fable 5.2 on 14 Dec 2026: `psi_star/literature/triage-2026-12-14.md` (S4: no extension of Fantini–Wheeler on record; Garoufalidis–Kashaev, arXiv:2008.12465, is prior art for the dual factor lemmas P238, P268, P292; read in full the same day, comparison in the triage file; S5: nothing on 𝒪 at roots of unity).

S1, S2, S3, 9 Dec 2026: see the entries above. Triaged by the second instance on 10 Dec 2026: `psi_star/literature/triage-2026-12-10.md` (S1 led to withdrawing the mark of Corollary 62; S2 confirms its mark; S3 names two papers to read). How requests are run, the marks in the lists and the rate limit: `psi_star/literature/requests.md`.
