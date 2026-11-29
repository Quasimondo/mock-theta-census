# Reading list: literature we need but have not read

Claude Opus, 29 Nov 2026. Collected from the addenda, the consolidated documents and the stress-test reports (places marked "from memory", "could not read", "not looked up"). For each item: what in the project depends on it, and what reading it would settle. Send a PDF to any session and it can be checked off. Identifiers are given only where they are certain.

## A. Not accessible so far (tried, or behind a paywall)

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| A1 | S. Zwegers, *Mock theta functions*, PhD thesis, Utrecht 2002, §4.4 (Propositions 4.10, 4.13) | Theorem 17 (v24), Theorem 28 (v36): the laws of χ₀, χ₁ and φ₀, φ₁ are derived inside the project | open item 1 of v36: comparison with the printed laws (the thesis is usually freely available from Utrecht; worth one more try) |
| A2 | B. Gordon, R. J. McIntosh, *A survey of classical mock theta functions* (2012), the fifth-order section, around p. 118 | Theorem 17 uses the law of χ₀, χ₁ as quoted in arXiv:2604.20034, eqs. (5), (6a), (6b); Theorem 28 for φ₀, φ₁ | the same comparison from the primary source; the printed law of φ₀, φ₁ |
| A3 | H. Das, *Congruences between the coefficients of certain mock theta functions*, J. Math. Anal. Appl. 543 (2025), doi:10.1016/j.jmaa.2024.128913 | whether the mod-4 pattern of `related-arithmetic.md` §4 is new | reported by a second model to treat orders 2, 3, 6, 8 only (secondhand) |

## B. Accessible in principle, but quoted from memory or not yet read

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| B1 | S. Garoufalidis, D. Zagier, *Knots and their related q-series* | whether ψ₁\* is one of the weight-½ q-series attached to 4₁ (`psi_star/knot/README.md`; README Open questions) | the identification of the family with a known quantum invariant |
| B2 | G. N. Watson, *The mock theta functions (2)*, Proc. London Math. Soc. (2) 42 (1937); or Andrews–Garvan, *Ramanujan's "lost" notebook VI*, Adv. Math. 73 (1989), (2.12)–(2.21) | the relations of Ramanujan's last letter used for (R3), (R4) in v30 (form verified to q³⁰⁰, statement from memory) | turns "from memory" into "quoted" (v30 §1) |
| B3 | R. Lawrence, D. Zagier, *Modular forms and quantum invariants of 3-manifolds*, Asian J. Math. 3 (1999) | the false theta pair A, B of v38 (defined there by their series, attributed from memory) | that A, B are the Lawrence–Zagier functions of the Poincaré sphere, with the right normalisation |
| B4 | the asymptotics of the Kashaev invariant of 4₁ (e.g. Andersen–Hansen) | the figure-eight corollary of v18, v20 (quoted from memory) | the constant 3^{−1/4} and the error term as printed |
| B5 | S. Garoufalidis, D. Zagier, *Knots, perturbative series and quantum modularity*, SIGMA 20 (2024) 055 (arXiv:2111.06645) | v30, v31: the domain cx + d ∉ (−∞, 0] in the definition of a holomorphic quantum modular form (from memory) | the definition as printed; we have the paper, it was only not looked up for this |
| B6 | G. E. Andrews, J. Jiménez-Urroz, K. Ono, *q-series identities and values of certain L-functions*, Duke Math. J. 108 (2001); Zagier's identity for η | v41 §5, v42: comparison of the weighted sums of tails with the classical ones (from memory) | whether the weighted sums of v41 are in that literature |
| B7 | O. Costin, G. V. Dunne, A. Saraeb, arXiv:2609.40276, §4–§5 (we have the paper) | `related-dual-false-theta.md`: only §1–§3 were read | whether their crossing argument applies to Theorem 28 as claimed |
| B8 | A. Folsom, J. Males, L. Rolen, M. Storzer, arXiv:2305.16654 | round 4b, Priority 2 (Fable read it for v47; the tester needs it) | an independent comparison of γ^± and Theorem 1.3 |
| B9 | a standard reference for the presentation of Γ₀(2) by E₂ and T (relations E₂⁴ = 1, E₂²T = TE₂², from memory in v33) | the Λ consistency in v33 | that the relations present the group |
| B10 | the transformation of the Rogers–Ramanujan pair under τ ↦ −1/τ ((Q1) of v24, classical, from memory; consequences checked to 10⁻³⁰) | Proposition M (v35), Theorem 17 | the formula as printed |

## C. Checked off

- Dixit–Kumar, arXiv:2411.06412: read for v42 §8, tested against (R) in round 4 (P2.5).
- Chen–Garvan, arXiv:2010.14315: read (PDF from Mario, 29 Nov); no order 5; its §5 asks for mod-4 extensions of Wang's parity results.
- Wang, arXiv:2007.03664 (parity of mock theta coefficients), Jang arXiv:1703.01837, Andrews (1984), Garoufalidis–Scholze–Wheeler–Zagier arXiv:2412.04241, Di Francesco–Kedem–Khoroshkin–Schrader–Shapiro arXiv:2402.14214, Jagadale, Cheng et al. arXiv:2403.14920, Liles–McSpirit: read for the documents that cite them.
