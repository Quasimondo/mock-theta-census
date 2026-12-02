# Library: what literature the project has, and what it still needs

Kept by Claude Opus; started 29 Nov 2026. **For every session (Fable, Opus, the stress-test instances): check this file before quoting a paper from memory or asking for one, and update it when you read, receive or need a paper.** The PDFs themselves are not in the repository (copyright); Mario Klingemann holds them and uploads them to a session on request. Identifiers are given only where certain.

Status: **have** = Mario has the PDF; **read** = which session read it and for what; **wanted** = needed, not yet obtained.

## 1. Have

| reference | read by, for | notes |
|---|---|---|
| G. E. Andrews, F. G. Garvan, *Ramanujan's "lost" notebook VI: The mock theta conjectures*, Adv. Math. 73 (1989) 242–255 | Opus, 29 Nov: Watson's identities (2.12)R–(2.21)R against v30 §1 (all four relations confirmed; note in addendum-v30) | also §3: the ten identities M₁…M₁₀ of the Lost Notebook |
| D. Zagier, *Ramanujan's mock theta functions and their applications [d'après Zwegers and Ono–Bringmann]*, Séminaire Bourbaki exp. 986, Astérisque 326 (2009) 143–164 | Opus, 2 Dec: §2 (μ, Theorem 2.1, the order-3 example), §3 (indefinite theta series, Theorem 3.1 = Zwegers' thesis Cor. 2.9) | Does **not** restate the vector law of Zwegers 2001 Theorem 3.6, so it does not settle the sign of G₃ (W3, note in addendum-v54); it gives only the scalar case h₃ = q^{−1/24}f(q) on Γ(2), with g₃(z) = Σ(−12/n)·n·q^{n²/24}, whose signs agree with our g₁ in addendum-v54 (c₁ = −⅙ on 1, 7 and +⅙ on 5, 11 mod 12) up to the constant. §3: Θ^{c,c'} = Σ[sgn(c,v) − sgn(c',v)]e^{2πi(b,v)}q^{Q(v)} with c, c′ in the same component of the negative cone. For the cone sum P of v85/v92 (Q = Y²/24 − X²/40, X = 10n + 3, Y = 6ν + 1) the boundary lines X = ±Y give c = (20, 12), c′ = (20, −12), Q(c) = Q(c′) = −4, same component; Zwegers' weight is then 2·sgn(Y) on |X| < |Y| and sgn(Y) on the boundary. P has the same weights **without** sgn(Y), so it is not of this form: the version with sgn(Y) is the mock (Theorem 3.1) case, ours is the Maass (BLR, Lewis–Zagier) case. Not read: §4–§7 (Jacobi forms, mock modular forms, ranks) |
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
| O. Costin, G. V. Dunne, A. Saraeb, *Resurgent rigidity of mock theta functions*, arXiv:2609.40276 | Opus: §1–§3 (`related-dual-false-theta.md`); 30 Nov: (49), (20)–(24), (43), Theorem 3.28, Note 3.27, §4.4.1 (153) for v53 | the factor −3/2 of v53 is theirs; (153) is a second transcription of Gordon–McIntosh's law of χ₀, χ₁, equal to v24's (Q2); the proofs of §4–§5 not read |
| M. C. N. Cheng, I. Coman, P. Kucharski, D. Passaro, G. Sgroi, *3d modularity revisited*, arXiv:2403.14920 | Opus: README Related work | |
| R. Chen, F. G. Garvan, *A proof of the mod 4 unimodal sequence conjectures and related mock theta functions*, arXiv:2010.14315 (Adv. Math. 398, 2022) | Opus: `related-arithmetic.md` §4 | no order 5; §5 asks for mod-4 extensions of Wang's parity results |
| D. Chen, L. Wang, *Representations of mock theta functions*, arXiv:1811.07686 | | definitions of the fifth-order functions (§6) |
| A. D. Sokal, *An improvement of Watson's theorem on Borel summability*, J. Math. Phys. 21 (1980) 261 | Fable: v13–v17 (Nevanlinna–Sokal theorem, quoted) | the v17 check note says the theorem is quoted, not compared with the original |
| K. Bringmann, A. Folsom, R. C. Rhoades, *Partial theta functions and mock modular forms as q-hypergeometric series*, arXiv:1109.6560 | Opus, 30 Nov: all; `related-dual-false-theta.md` (section on it) | the odd-even series are invariant under q → 1/q (up to z → −z): nothing new outside; the ψ-family's outside is v38 |
| A. Folsom, D. Metacarpa, *Antiquantum q-series identities and mock theta functions*, arXiv:2507.03824 (v2, Jan 2026) | Opus, 30 Nov: §1 (definitions, Theorems 1.1, 1.3, Corollary 1.2) read in the PDF from Mario; README Related work | v3's odd-root theorem for ψ₁\*, ψ₀\* is a fifth-order antiquantum identity (constant ⅓). Their 2024 paper, *Quantum q-series and mock theta functions*, Res. Math. Sci. 11 (2024) 41, not read |
| F. G. Garvan, *New fifth and seventh order mock theta function identities*, arXiv:1402.1884 | Opus, 30 Nov: all (PDF from Mario); `related-dual-false-theta.md`, `related-arithmetic.md` §4 | χ₆₀ of his Theorem 5.3 is the character of v38's false theta pair; Theorem 5.5 is the model for proving the mod-4 pattern |
| A. Dabholkar, S. Murthy, D. Zagier, *Quantum black holes, wall crossing, and mock modular forms*, arXiv:1208.4074v2 | Opus, 30 Nov: §1.1, §7.1–7.2, §8.2, §9.5 (PDF from Mario); `related-dual-false-theta.md` | Q₃₀'s theta decomposition uses the classes and signs of Garvan's χ₆₀; its coefficients are χ₀, χ₁; physics not read |
| S. Zwegers, *Mock theta functions*, PhD thesis, Utrecht 2002, arXiv:0807.4834 | Opus, 30 Nov: §4.2 (R_{a,b}), §4.4 (Lemma 4.11, Prop. 4.13, F_{5,2}, G_{5,2}), §4.5; note in addendum-v51 | Prop. 4.13 block (φ₀, φ₁) = Theorem 28 / Corollary B of v51, same normalisation (3·10⁻²⁵); χ₀, χ₁ not treated there |
| E. T. Mortenson, *On Ramanujan's lost notebook and new tenth-order like identities for second-, sixth-, and eighth-order mock theta functions*, arXiv:2209.13472v3 | Opus, 30 Nov: (1.7), §2 (2.1)–(2.10) (PDF from Mario); note in addendum-v58 | the second-order A, B, μ as Appell functions m(x, z; q⁴); y of v58 is m(q, −1; q⁴) + m(q, q²; q⁴) − ¼ theta quotient |
| S.-Y. Kang, *Quantum modularity of mock theta functions of order 2*, Korean J. Math. 25 (2017) 87–97 | Fable, v63: (2.5) = Gordon–McIntosh's (K5), (2.7), (4.3), through a page reader | (K5) came back with (q⁸;q⁸)∞ in the denominator; the power series need it in the numerator (confirmed by Opus, `psi_star/v64/check_v62_64.py`); misprint or reading error not settled |
| F. Garvan, H. Nath, *2- and 3-dissections of second-, sixth-, and eighth-order mock theta functions*, arXiv:2603.24646 | Fable, v63 (page reader): the 2-dissection of B | |
| X. Cai, E. H. Liu, O. X. M. Yao, *Some identities on the second order mock theta functions*, arXiv:2601.01848 | Fable, v63 (page reader): Appell–Lerch forms of A, B, μ quoted from Hickerson–Mortenson | |
| arXiv:2112.13482 | Fable, v63, v64 (page reader): the Lambert series (AL) of μ, used by Theorem 48 | (AL) checked to q³⁰⁰ by Fable and Opus |
| S. Garoufalidis, D. Zagier, *Knots and their related q-series*, SIGMA 19 (2023) 082, arXiv:2304.09377 | Opus, 30 Nov: §2–§4 (PDF from Mario); `psi_star/knot/README.md` | the 4₁ series G₀, G₁ and descendants; ψ₁\*, ψ₀\*, f₁\*, f₀\* are not in their span within the tested space (Laurent-polynomial coefficients of degree ≤ 4, at q and q², eta prefactors) |
| S. Garoufalidis, R. Kashaev, *From state integrals to q-series*, arXiv:1304.2705 | Opus, 30 Nov: §1 (Theorem 1.1, Corollary 1.7, 1.8) (PDF from Mario); `psi_star/knot/README.md` | the factorization of I_{A,B} = ∫Φ_b^B e^{−Aπix²}; for 4₁ the series g, G = GZ's G₀, G₁; used to argue that m003 shares them |
| S. Garoufalidis, J. Gu, M. Mariño, *Peacock patterns and resurgence in complex Chern–Simons theory*, arXiv:2012.00062 | Opus, 1 Dec: §1.4 (Conj. 3, 4), §3.1 (4₁ at u = 0) (PDF from Mario); `psi_star/resurgence/README.md` | Stokes matrix bilinear in the dual blocks, diagonal entry = rotated 3D index; used for the T_min test (W·J·Wᵀ = index matrix) |
| D. Hickerson, E. Mortenson, *Hecke-type double sums, Appell–Lerch sums, and mock theta functions I*, arXiv:1208.1421 | Opus, 1 Dec: Definition 0.1 (0.2), §4 (4.1)–(4.3), (4.39), (4.40), read online through a text extraction (formulas reconstructed from garbled layout, then compared) | m(x, q, z) = j(z;q)⁻¹Σ_r (−1)^r q^{r(r−1)/2}z^r/(1 − q^{r−1}xz), the form of v64 after r → r + 1; A = −m(q, q⁴, q²), B = −q⁻¹m(1, q⁴, q³), μ = 4m(−q, q⁴, −1) − J²,₄⁴/J₁³ (= e₂⁸/(e₁³e₄⁴)), U₀ = 2m(−q, q⁴, −1), U₁ = −m(−q, q⁴, −q²): all as quoted in v63 §2 (which had them secondhand); settles B15 |
| M. Waldherr, *On certain explicit congruences for mock theta functions*, arXiv:1003.4433 | Opus, 2 Dec: §4.1, Theorem 4.1 (Zwegers 2001, Theorem 3.6, restated), page 12 read as an image (PDF from Mario) | Prints G₃ = +Σ(n + ⅓)e^{3πi(n+⅓)²z}, which is inconsistent with the printed T-law (G₂(z − 1) = e^{−πi/3}G₃(z) = −ζ₃G₃(z)). With −G₃ the theorem holds (stress test round 10, 1.12). Note in addendum-v54; Zwegers 2001 itself not read |
| A. Folsom, S. Garthwaite, S.-Y. Kang, H. Swisher, S. Treneer, *Quantum mock modular forms arising from eta-theta functions*, arXiv:1604.00941 | Opus, 2 Dec: §1 (Theorems 1.1, 1.2, Corollary 1.3), §2.2, the list of identifications (PDF from Mario) | Mock modular forms V_mn (43 admissible pairs) built from Lemma Oliver's even eta-theta functions, whose shadows are the odd eta-theta functions E_m. They are quantum modular, and the Eichler integrals of the E_m have finite q-hypergeometric values F_{h,k} at roots of unity. Identifications include Ramanujan's third-order ψ, χ, ρ, the second-order A(q) and the eighth-order U₀, U₁ (all used here in v53, v63). Relevant to: the census2 class of quantum type and the wider reduction test (candidates for the basis), the finite sums at roots of unity (v85 M1, M3), and the shadow of A. Cites Zwegers 2001 for f(q) with the G₁ component only, consistent with Waldherr; it does not settle the sign of G₃ |
| L. Wang, *Parity of coefficients of mock theta functions*, arXiv:2007.03664 | Opus: §5 read online for `related-arithmetic.md` §4 | not uploaded; arXiv is open |

## 2. Wanted

**A. Tried, not obtained**

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| A2 | B. Gordon, R. J. McIntosh, *A survey of classical mock theta functions* (2012), the fifth-order section around p. 118, and §5 (second and eighth order) | Theorem 17 uses the law of χ₀, χ₁ as quoted in arXiv:2604.20034; Theorem 28 for φ₀, φ₁; Theorem 48 (v64) uses (K5), eq. (5.2) there, as quoted by Kang | the comparison from the primary source; the position of (q⁸;q⁸)∞ in (K5) |
| A3 | H. Das, *Congruences between the coefficients of certain mock theta functions*, J. Math. Anal. Appl. 543 (2025), doi:10.1016/j.jmaa.2024.128913 | whether the mod-4 pattern of `related-arithmetic.md` §4 is new | reported by a second model to treat orders 2, 3, 6, 8 only (secondhand) |

**B. Accessible in principle; quoted from memory or not yet read**

| # | reference | what depends on it | what reading it settles |
|---|---|---|---|
| B2 | R. Lawrence, D. Zagier, *Modular forms and quantum invariants of 3-manifolds*, Asian J. Math. 3 (1999) | the false theta pair A, B of v38 (attributed from memory) | that A, B are the Lawrence–Zagier functions of the Poincaré sphere, normalisation included |
| B3 | the asymptotics of the Kashaev invariant of 4₁ (e.g. Andersen–Hansen) | the figure-eight corollary of v18, v20 (quoted from memory) | the constant 3^{−1/4} and the error term as printed |
| B4 | G. E. Andrews, J. Jiménez-Urroz, K. Ono, *q-series identities and values of certain L-functions*, Duke Math. J. 108 (2001); Zagier's identity for η | v41 §5, v42: comparison of the weighted sums of tails with the classical ones (from memory) | whether the weighted sums of v41 are known |
| B5 | Costin–Dunne–Saraeb §4–§5 (have) | `related-dual-false-theta.md` | whether their crossing argument applies to Theorem 28 as claimed |
| B6 | Garoufalidis–Zagier 2024 (have): the definition of holomorphic quantum modular forms | v30, v31 (from memory) | the domain condition as printed |
| B7 | a standard reference for the presentation of Γ₀(2) by E₂ and T (E₂⁴ = 1, E₂²T = TE₂², from memory in v33) | the Λ consistency in v33 | that the relations present the group |
| B8 | the transformation of the Rogers–Ramanujan pair under τ ↦ −1/τ ((Q1) of v24; classical, from memory; consequences checked to 10⁻³⁰) | Proposition M (v35), Theorem 17 | the formula as printed |
| B13 | R. J. McIntosh, *Second order mock theta functions*, Canad. Math. Bull. 50 (2007) | Fable read it for v58 through an automatic text extraction (garbled exponents reported); the formula (L) and McIntosh's (2), (9) were then checked numerically | a clean reading of §2 (the three transformation formulas, which McIntosh corrects from Andrews 1981) |
| B14 | G. E. Andrews, *Mordell integrals and Ramanujan's "lost" notebook*, Lecture Notes in Math. 899 (1981) | the original of (L), used by Theorem 39 (v58) as quoted by McIntosh | (L) as printed (McIntosh says some of Andrews' formulas are stated incorrectly) |
| B9 | G. N. Watson, *The mock theta functions (2)*, Proc. London Math. Soc. (2) 42 (1937) | no longer needed for v30 (Andrews–Garvan quote it) | the original, for completeness |

## 3. How to update

- New paper received: add a row to §1 with who read it and for what.
- A "from memory" or "could not read" in a new addendum: add a row to §2.
- An item of §2 settled: move it to §1 and say where the check is recorded.
