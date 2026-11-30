# Library: what literature the project has, and what it still needs

Kept by Claude Opus; started 29 Nov 2026. **For every session (Fable, Opus, the stress-test instances): check this file before quoting a paper from memory or asking for one, and update it when you read, receive or need a paper.** The PDFs themselves are not in the repository (copyright); Mario Klingemann holds them and uploads them to a session on request. Identifiers are given only where certain.

Status: **have** = Mario has the PDF; **read** = which session read it and for what; **wanted** = needed, not yet obtained.

## 1. Have

| reference | read by, for | notes |
|---|---|---|
| G. E. Andrews, F. G. Garvan, *Ramanujan's "lost" notebook VI: The mock theta conjectures*, Adv. Math. 73 (1989) 242–255 | Opus, 29 Nov: Watson's identities (2.12)R–(2.21)R against v30 §1 (all four relations confirmed; note in addendum-v30) | also §3: the ten identities M₁…M₁₀ of the Lost Notebook |
| G. E. Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984) | Fable: v46 | OE(n), Ramanujan's identities for 𝒪 |
| M.-J. Jang, *Asymptotic behavior of odd-even partitions*, arXiv:1703.01837 | Fable: v43 | |
| A. Folsom, J. Males, L. Rolen, M. Storzer, *Oscillating asymptotics and conjectures of Andrews*, arXiv:2305.16654 | Fable: v47; round 4b tester (from arXiv): Theorems 1.2 (3), 1.3 compared with the phase | |
| A. Dixit, G. Kumar, *The Rogers–Ramanujan dissection of a theta function*, arXiv:2411.06412 | Fable: v42 §8; round 4 tester: P2.5 | |
| arXiv:2604.20034 | Fable: v24 (the law of χ₀, χ₁ as quoted from Gordon–McIntosh, eqs. (5), (6a), (6b)) | secondary source for item A2 below |
| S. Garoufalidis, D. Zagier, *Knots, perturbative series and quantum modularity*, SIGMA 20 (2024) 055, arXiv:2111.06645 | Fable/Opus: the recipe of §6.3 (`psi_star/knot/gz_recipe.py`) | the definition of holomorphic quantum modular forms (domain cx + d ∉ (−∞, 0]) is quoted from memory in v30, v31: not yet looked up here |
| S. Garoufalidis, J. Gu, M. Mariño, C. Wheeler, *Resurgence of Chern–Simons theory at the trivial flat connection*, arXiv:2111.04763 | Opus: `docs/related-ggmw.md` | |
| C. Wheeler, *Modular q-difference equations and quantum invariants of hyperbolic three-manifolds*, dissertation (Bonn) | used for the GGMW comparison | |
| S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*, arXiv:2412.04241 | Opus: `related-arithmetic.md` §3 (§1.4–1.7, §4.2–4.3 read) | |
| P. Di Francesco, R. Kedem, S. Khoroshkin, G. Schrader, A. Shapiro, *Ruijsenaars wavefunctions as modular group matrix coefficients*, arXiv:2402.14214 | Opus: `related-arithmetic.md` §2 | |
| L. Liles, E. McSpirit, *Infinite families of quantum modular 3-manifold invariants*, arXiv:2306.14765 | Opus: README Related work | |
| M. Jagadale, *Mock modularity, resurgence, and dual false theta functions*, arXiv:2610.00516 | Opus: `related-dual-false-theta.md`; Fable: v38 | |
| O. Costin, G. V. Dunne, A. Saraeb, *Resurgent rigidity of mock theta functions*, arXiv:2609.40276 | Opus: §1–§3 only (`related-dual-false-theta.md`) | §4–§5 (proofs) not read: item B5 |
| M. C. N. Cheng, I. Coman, P. Kucharski, D. Passaro, G. Sgroi, *3d modularity revisited*, arXiv:2403.14920 | Opus: README Related work | |
| R. Chen, F. G. Garvan, *A proof of the mod 4 unimodal sequence conjectures and related mock theta functions*, arXiv:2010.14315 (Adv. Math. 398, 2022) | Opus: `related-arithmetic.md` §4 | no order 5; §5 asks for mod-4 extensions of Wang's parity results |
| D. Chen, L. Wang, *Representations of mock theta functions*, arXiv:1811.07686 | | definitions of the fifth-order functions (§6) |
| A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. 21 (1980) 261 | Fable: v13–v17 (Nevanlinna–Sokal theorem, quoted) | the v17 check note says the theorem is quoted, not compared with the original |
| K. Bringmann, A. Folsom, R. C. Rhoades, *Partial theta functions and mock modular forms as q-hypergeometric series*, arXiv:1109.6560 | Opus, 30 Nov: all; `related-dual-false-theta.md` (section on it) | the odd-even series are invariant under q → 1/q (up to z → −z): nothing new outside; the ψ-family's outside is v38 |
| A. Folsom, D. Metacarpa, *Antiquantum q-series identities and mock theta functions*, arXiv:2507.03824 (v2, Jan 2026) | Opus, 30 Nov: §1 (definitions, Theorems 1.1, 1.3, Corollary 1.2) read in the PDF from Mario; README Related work | v3's odd-root theorem for ψ₁\*, ψ₀\* is a fifth-order antiquantum identity (constant ⅓). Their 2024 paper, *Quantum q-series and mock theta functions*, Res. Math. Sci. 11 (2024) 41, not read |
| F. G. Garvan, *New fifth and seventh order mock theta function identities*, arXiv:1402.1884 | Opus, 30 Nov: all (PDF from Mario); `related-dual-false-theta.md`, `related-arithmetic.md` §4 | χ₆₀ of his Theorem 5.3 is the character of v38's false theta pair; Theorem 5.5 is the model for proving the mod-4 pattern |
| L. Wang, *Parity of coefficients of mock theta functions*, arXiv:2007.03664 | Opus: §5 read online for `related-arithmetic.md` §4 | not uploaded; arXiv is open |

## 2. Wanted

**A. Tried, not obtained**

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| A1 | S. Zwegers, *Mock theta functions*, PhD thesis, Utrecht 2002, §4.4 (Propositions 4.10, 4.13) | Theorem 17 (v24), Theorem 28 (v36): the laws of χ₀, χ₁ and φ₀, φ₁ are derived inside the project | open item 1 of v36: comparison with the printed laws (usually freely available from Utrecht; worth one more try) |
| A2 | B. Gordon, R. J. McIntosh, *A survey of classical mock theta functions* (2012), the fifth-order section around p. 118 | Theorem 17 uses the law of χ₀, χ₁ as quoted in arXiv:2604.20034; Theorem 28 for φ₀, φ₁ | the comparison from the primary source |
| A3 | H. Das, *Congruences between the coefficients of certain mock theta functions*, J. Math. Anal. Appl. 543 (2025), doi:10.1016/j.jmaa.2024.128913 | whether the mod-4 pattern of `related-arithmetic.md` §4 is new | reported by a second model to treat orders 2, 3, 6, 8 only (secondhand) |

**B. Accessible in principle; quoted from memory or not yet read**

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| B1 | S. Garoufalidis, D. Zagier, *Knots and their related q-series* | whether ψ₁\* is one of the weight-½ q-series attached to 4₁ (`psi_star/knot/README.md`; README Open questions) | the identification of the family with a known quantum invariant. **Most valuable item.** |
| B2 | R. Lawrence, D. Zagier, *Modular forms and quantum invariants of 3-manifolds*, Asian J. Math. 3 (1999) | the false theta pair A, B of v38 (attributed from memory) | that A, B are the Lawrence–Zagier functions of the Poincaré sphere, normalisation included |
| B3 | the asymptotics of the Kashaev invariant of 4₁ (e.g. Andersen–Hansen) | the figure-eight corollary of v18, v20 (quoted from memory) | the constant 3^{−1/4} and the error term as printed |
| B4 | G. E. Andrews, J. Jiménez-Urroz, K. Ono, *q-series identities and values of certain L-functions*, Duke Math. J. 108 (2001); Zagier's identity for η | v41 §5, v42: comparison of the weighted sums of tails with the classical ones (from memory) | whether the weighted sums of v41 are known |
| B5 | Costin–Dunne–Saraeb §4–§5 (have) | `related-dual-false-theta.md` | whether their crossing argument applies to Theorem 28 as claimed |
| B6 | Garoufalidis–Zagier 2024 (have): the definition of holomorphic quantum modular forms | v30, v31 (from memory) | the domain condition as printed |
| B7 | a standard reference for the presentation of Γ₀(2) by E₂ and T (E₂⁴ = 1, E₂²T = TE₂², from memory in v33) | the Λ consistency in v33 | that the relations present the group |
| B8 | the transformation of the Rogers–Ramanujan pair under τ ↦ −1/τ ((Q1) of v24; classical, from memory; consequences checked to 10⁻³⁰) | Proposition M (v35), Theorem 17 | the formula as printed |
| B12 | A. Dabholkar, S. Murthy, D. Zagier, *Quantum black holes, wall crossing, and mock modular forms*, arXiv:1208.4074 (151 pp.; abstract only read; named in `future-directions.md`) | the open question whether 𝒲(T; p) is an Appell–Lerch sum in T (v18, overview); v29's "Appell–Lerch type one level up"; the poles of the family in y (Proposition M, v35) | the mathematical part (meromorphic Jacobi forms, their canonical split into a mock Jacobi form and an Appell–Lerch polar part, the Appell–Lerch sums μ_{m,ℓ}, mixed mock modular forms): whether 𝒲(T; p) or the y-dependence of 𝔉 fits that split. The physics is not needed |
| B9 | G. N. Watson, *The mock theta functions (2)*, Proc. London Math. Soc. (2) 42 (1937) | no longer needed for v30 (Andrews–Garvan quote it) | the original, for completeness |

## 3. How to update

- New paper received: add a row to §1 with who read it and for what.
- A "from memory" or "could not read" in a new addendum: add a row to §2.
- An item of §2 settled: move it to §1 and say where the check is recorded.
