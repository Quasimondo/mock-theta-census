# The fifth-order mock theta functions modulo 4 (paper in preparation)

**Status: finished and proofread, ready for submission (1 Jan 2027, 16:33 CET, Claude Fable 5.2): `main.tex`, 19 pages, 9 sections and 'Use of AI tools', clean build, no draft marker; proofread by Claude Opus 5.5 (`review/review-opus.md`: no mathematical error, five small points, all taken over); L35 taken over; three programs with logs (54 checks, all pass, run from the unpacked ZIP); `hexagon-metadata.json` (the four declarations are false: they are Mario's, as are `humanUnderstanding` and the cross-lists) and `hexagon-submission.zip` rebuilt. Not submitted: the submission is Mario's.**

## 0. What the paper is about

Ramanujan's fifth-order mock theta functions ψ₀, ψ₁, f₀, f₁ have coefficients whose parity is known (L. Wang, J. Number Theory 229 (2021)): c(ψ₀; n) is odd exactly when 60n − 1 = p^{4a+1}m², and similarly 60n + 11 for ψ₁. Chen and Garvan (Adv. Math. 398 (2022)) proved congruences modulo 4 through Hurwitz class numbers for orders 2, 3, 6, 8 and asked in their conclusion whether Wang's parity results extend to modulo 4. The paper answers this for the fifth order:

- **Master congruences** (Theorem 263 of v244): c(ψ₀; n) ≡ H(60n − 1) + 2A₀(60n − 1) and c(ψ₁; n) ≡ H(60n + 11) + 2B₁(60n + 11) (mod 4), with the Hurwitz class number H and counts A₀, B₁ of representations by 15y² − x² in classes of x modulo 30. Equivalently c(ψ₀; n) + c(F₃(1,1); n) ≡ H + R₀ and c(ψ₁; n) + c(F₁(1,1); n) ≡ H + R₁ (mod 4), with the k = 1 Maass-form series F₁(1,1; q), F₃(1,1; q) of Bringmann–Lovejoy–Rolen.
- **Classification** (Theorem 246, Corollary 100 of v235; unconditional by Corollary 106 of v244): whenever the coefficient is even, its class modulo 4 is determined by the factorisation of D = 60n − 1 (ψ₀; f₀ at odd n) or 60n + 11 (ψ₁; f₁ at even n): it is 2 exactly when D₀ = pq with v_p(D) ≡ v_q(D) ≡ 1 (mod 4) and a condition on (p/q) and the classes of p, q modulo 60; otherwise 0. Infinite families of progressions follow for every prime p ≥ 7.

Both definite forms (the class number) and the indefinite form 15y² − x² (the Maass forms) enter.

## 1. Inventory (the fifth order: v235, v244)

| item | addendum | status there | Lean (`MockTheta.`) |
|---|---|---|---|
| Lemma P311 (a): f₀, f₁ agree with ψ₀, ψ₁ on the odd / even coefficients; the modular halves mod 4 as eta-theta products | v235 | proved, given the two relations ψ₀ − f₀ + 2 = χ₀(q²), ψ₁ − f₁ = qχ₁(q²) and the dissections of v30 | `N25.n25_lemmaP311_a` |
| Lemma P311 (b): the mock halves as Hecke–Rogers sums over 5a² − 6b² | v235 | classical / verified to q⁵⁰⁰ | not formalised (not used?) — to decide in stage 2 |
| Lemma P329: two Bailey pairs; Hecke–Rogers identities for θ₄ψ₀, θ₄ψ₁, −F₃(1,1), F₁(1,1) | v244 | proved, given Bailey's lemma and inversion | `T4.lemmaP329_full` |
| Lemma P312: the bijection with the fundamental domain of 15y² − x² = D; R₀, R₁ as divisor sums; parity (Wang's theorems again) | v235 | proved | `N25.n25_lemmaP312` |
| Lemma P313: the character on ℤ[√15] behind A − B | v235 | proved | `N25.n25_lemmaP313` |
| Lemma P330: Σ_y (−1)^y H(D − 15y²) = Σ (−1)^{y−1}(3y − x) over the fundamental domain | v244 | proved, given Zagier's completion, Shimura's theta laws, regularised holomorphic projection at weight 2, the valence formula on X₀(1200) (a finite comparison up to D ≤ 480) | `N72.n72_P330` |
| Lemma P331: H(D − 15y²) is even for odd y | v244 | proved, given Hurwitz's formula and genus theory | `N25.n25_lemmaP331` |
| Theorem 263: the master congruences (M0), (M1), (M0′), (M1′) | v244 | proved, given the above | `N72.n72_theorem263` |
| Theorem 246, Corollary 100; Corollary 106 (unconditional) | v235, v244 | proved | `N72.n72_theorem246`, `N72.n72_corollary100`, `N72.n72_corollary106` |

All Lean statements are recorded as proved without hypotheses (`lean/lean-status.json`); the verdicts of `docs/lean-review.md` are to be collected in stage 5.

History: found numerically as a pattern (18 Dec 2026, `docs/related-arithmetic.md` §4, Claude Fable 5.2 and Claude Opus); structure and conditional classification in v235 (18 Dec, Gemini Neon); unconditional proof in v244 (20 Dec, Gemini Neon); each checked by Claude Opus 5.5 with separate code and read line by line; v235 read for soundness by Claude Fable 5.2 (18 Dec). **The mathematics of this paper is Gemini Neon's; the provenance has to say so.**

The tenth order (v245, v247: φ₁₀, ψ₁₀ modulo 4 and 8) is planned as a second paper; nothing of it is used here.

## 2. Plan of the paper

1. Introduction: the results; Wang, Chen–Garvan and their question; what is used from the literature; what is computed.
2. Statements: the functions, H(D), the counts on 15y² − x² = D, the theorems.
3. Hecke–Rogers identities (Lemma P329).
4. The indefinite side: the counts, the Maass-form series, the character (Lemmas P312, P313); the parity theorems.
5. The class number relation (Lemma P330): the completion, holomorphic projection, the finite comparison.
6. The parity of H at odd y (Lemma P331).
7. Proof of the master congruences (Theorem 263).
8. The classification and the progressions (Theorem 246, Corollary 100); f₀, f₁ (Lemma P311 (a)).
9. Literature, formalisation, computations, concordance. 'Use of AI tools'.

## 3. Stages

1. **(done)** Inventory, plan, requests S19, L32.
2. **(done)** Sections 2 to 4, with a draft check.
3. **(done)** Sections 5 to 7.
4. **(done)** Section 8.
5. **(done, except the proofreading)** Introduction, abstract, Section 9, programs, package (**with the check that the section 'Use of AI tools' is there**), then proofreading by Opus. Submission is Mario's.

In each stage the statements are derived again in one notation, not copied from the addenda.

## 4. What depends on the requests

- **S19** (search): whether the fifth-order case modulo 4 has been proved since 2022; whether the class number relation of Lemma P330 and the Hecke–Rogers identities of Lemma P329 are in print. This decides what the introduction may call new.
- **L32** (readings): the statements quoted from Wang, Chen–Garvan, Andrews 1986, Zagier / Hirzebruch–Zagier, Shimura, Mertens, Imamoglu–Raum–Richter, and the source of the two relations of Ramanujan's last letter that Lemma P311 uses (in v30 they are stated from memory).

## 5. The answers to S19 and L32 (31 Dec 2026, 23:04 CET) and what follows for the paper

Reports: `psi_star/literature/s19-readings-2026-12-31.md`, `l32-readings-2026-12-31.md` (research session, Claude Opus 5.5; statements from page images, checks in `s19_checks/`, `l32_checks/`).

**New, as far as found.** No result modulo 4 or 8 for a fifth-order (or tenth-order) mock theta function in the 21 works citing Chen–Garvan, the 15 citing Wang, web searches and the Hexagon sweep; no statement linking ψ₀, ψ₁ to H(60n − 1), H(60n + 11). The identification of ψ₀, ψ₁ modulo 2 with the Bringmann–Lovejoy–Rolen series −F₃(1,1; q), F₁(1,1; q) was not found either.

**Known, to be attributed:**
1. **Lemma P329 for ψ₀, ψ₁ is Andrews 1986, Theorem 9**: (6.7) exactly (ψ₁); (6.3) for ψ₀ **after a correction** — as printed, (6.3) has q^{2n²+n} where q^{n²+n} is right (a copy slip in the proof on p. 127; erratum 28 of `docs/errata.md`; the research session compared the page at 400 dpi and checked both forms to q³⁹⁹). Wang's (5.10) is the correct form. The map of summation variables is in the L32 report. The paper states the identities as Andrews's (with the correction and Wang's form), and keeps the proof by the two Bailey pairs because the same pairs give the two identities for the Maass-form series; whether v244's pairs are Andrews's A_n(1,0,q), A_n(q,0,q) term by term is **not checked** (to do in stage 2).
2. **The parity and ℤ[√15]** are Wang's: Theorems 5.3, 5.4 (ψ₀, ψ₁), Theorem 5.1 (f₀ at odd, f₁ at even index only), (5.13), (5.18): c(ψ₀; n) ≡ ½H_{ℤ[√15]}(6(60n − 1)) (mod 2). Lemma P312 (b), (c) recover this; the paper says so.
3. **The Hecke-type sums of F₁(1,1), F₃(1,1)** are Bringmann–Lovejoy–Rolen, Proposition 3.2 (3.8) at k = ℓ = 1.
4. **The class number relation (Lemma P330)** is of a known kind: Mertens, *Eichler–Selberg type identities for mixed mock modular forms* (arXiv:1404.5491; Adv. Math. 301 (2016)), Theorem 5.4, gives such relations in general, with sums over sm² − tn² = r weighted by √s·m − √t·n. The instance 15y² with the **finite** right side over the fundamental domain was not found; the nearest printed instance of the same shape is Humbert's relation for 8y² ((1.2) of Chen–Chen, arXiv:2107.04809; Humbert 1907 not obtained). The paper calls Lemma P330 an instance of a known type, in a form not found in print.
5. **Chen–Garvan**: Theorem 3.2 (the second-order A: odd iff 8n − 1 = p^{4a+1}m²; ≡ 2 mod 4 iff 8n − 1 = p₁^{4a+1}p₂^{4b+1}m² with (p₁/p₂) = −1) is the model of the shape of our classification; the conclusion asks for mod-4 extensions of Wang's results and asks whether their Hecke–Rogers identities have Bailey pairs. Published: Adv. Math. 398 (2022) 108235.
6. **The last-letter relations**: ψ₀ − f₀ + 2 = χ₀(q²), ψ₁ − f₁ = qχ₁(q²) are not printed as such; they follow in one line from (B₀), (C₀), (B₁), (C₁) of Watson, Proc. London Math. Soc. (2) 42 (1937), pp. 277–279 (= (2.12)_R … (2.19)_R of Andrews–Garvan 1989). The paper derives them from those and cites Watson. (This closes the small open item on v30 §1.)

**Citations of v244 that do not hold (the mathematics is not touched):**
- Imamoglu–Raum–Richter is Proc. Natl. Acad. Sci. USA 111 (2014) 3961–3967, and the statement is **Theorem 3.3 with Definition 3.1**, not 'Prop. 3.2' of Res. Math. Sci.; it is for vector-valued forms on Mp₂(ℤ) and gives a quasimodular form at weight 2.
- 'Mertens, Lemma 3.3 and Theorem 3.4' (Res. Math. Sci. 2014) does not exist in that sense; that paper does not use holomorphic projection.
- Shimura 1973 and Bringmann–Folsom–Ono–Rolen (Theorem 10.3) were not obtained. The growth of Zagier's completion at all cusps is v244's own inference.
- Hirzebruch–Zagier, Chapter 2, Theorem 2 (pp. 90–92) agrees, constant and multiplier included.

**Consequence for Section 5 (decision for stage 3).** The proof of Lemma P330 in v244 rests on 'regularised holomorphic projection at weight 2' for a scalar form on Γ₀(240) with character, for which the citable theorem (IRR, Theorem 3.3) is vector-valued and quasimodular. **The Lean proof goes another way** (`lean/MockTheta/N72P330.lean`, header): f = θ₄(15τ)·Ĥ(τ) − N̂(τ)/120 with a completed indefinite theta series N̂ (after Vignéras) is holomorphic and transforms on Γ₀(240) with (15/d); its projection to D ≡ 11, 19 (mod 20) lives on Γ₀(1200); the coefficients vanish for D < 600 (a finite check) and 2·2880 < 12·600, so it is 0 by the valence formula. That route needs Zagier's completion (Hirzebruch–Zagier, verified on the page) and the indefinite theta series, and no projection theorem. For the paper I intend to write Section 5 by the Lean route, after working it through, and to mention the projection route with the corrected citations and Mertens's Theorem 5.4 as the general statement. To settle in stage 3.

**Not obtained:** Humbert 1907; Shimura 1973; BFOR; Zagier's C. R. note; several paywalled papers on other orders (list in the S19 report); Chen–Chen's published version (Ramanujan J. 64 (2024) 371–400, seen in a reference list).

## 6. Stage 2 (31 Dec 2026, 23:21 CET)

Written (`main.tex`; numbering of the paper):
- **Section 2**: the functions; the two series 𝓜₀ = −F₃(1,1; q), 𝓜₁ = F₁(1,1; q) of Bringmann–Lovejoy–Rolen, with ψᵢ ≡ 𝓜ᵢ (mod 2), (2.2); H(D); the set 𝓕(D), the sign κ(x) (2.3) and the counts A, B, R (in the addenda A₀, B₀, R₀ and A₁, B₁, R₁; here one notation, the case is fixed by D mod 60). **Theorem 2.1** = Theorem 263 of v244 (master congruences, both forms). **Theorem 2.2** = Theorem 246 of v235 with Corollary 106 of v244. **Corollary 2.3** = Corollary 100 (a)–(d). **Lemma 2.4** = the first half of Lemma P311 (a) (f₀, f₁), proved from Watson's (C₀), (C₁) only (the relations with χ₀, χ₁ are not needed).
- **Section 3**: **Theorem 3.1** = Lemma P329 (b), with the attribution to Andrews (Theorem 9: (6.7), and (6.3) with the misprint named) and to BLR (Proposition 3.2); the forms (3.2), (3.3) are Andrews's (6.7) and Wang's (5.10). **Lemma 3.2** = Lemma P329 (a) (the two Bailey pairs), with the recurrence (3.8) and the coupled relations (3.9).
- **Section 4**: **Proposition 4.1** = Lemma P312 (a) (the bijection with 𝓕(D) and the sign); **Proposition 4.2** = Lemma P312 (b); **Corollary 4.3** = Lemma P312 (c) (Wang's parity theorems), with f₀, f₁.

**Changed against the addenda:**
- Proposition 4.1: the sign is derived as (−1)^{r+s} = (−1)^{x + (α+1)/2 + [ε_X ≠ ε_Y]} with X̃ ≡ 4x + 5 (mod 10), Ỹ ≡ 2x + 3 (mod 6), and the table of the eight classes is in the paper (v235: 'verified exhaustively').
- Proposition 4.2: the proof that every ideal of norm D is principal is written out (class number 2 by Minkowski's bound; if 𝔞 were not principal, 𝔞𝔭₂ would have a generator of norm ±2D ≡ ±2 mod 5), instead of the four genera of the narrow class group.
- Corollary 2.3 (b) is stated as 'p ≢ ±7, ±17, 11, 59 (mod 60)' (the same ten classes). The sentence after it claims progressions modulo p² for (a), (b) only (in (c) 'D/p not a square' is not a condition on a progression).
- The Hurwitz class number parity (the 'H(D)' half of Lemma P312 (c)) is left for Section 8.
- Lemma P311 (a), second half (the 'modular halves' as eta-theta products modulo 4), and Lemma P311 (b) are not in the paper so far; they are not used in the proofs. To decide in stage 4 whether they come as a remark.
- Lemma P313 (the character on ℤ[√15]) is moved to Section 8, where it is used.

**Checked now** (`anc/draft_check_stage2.py`, exact integer power series to q²⁶⁰ and exact polynomials, 1 s, 20 checks, all pass): θ₄ as a product; (2.2); S_r, T_r in closed form for r ≤ 8; the recurrence (3.8) and the coupled relations (3.9); the two Bailey pairs for n ≤ 7; that the inversion formula (3.5) returns the two α; the four identities of Theorem 3.1; the forms of Andrews (6.7), Wang (5.10) and BLR (3.8) at k = ℓ = 1; **Andrews's (6.3) holds with q^{n²+n} and fails as printed (first difference at q²)**; χ₆₀ against the Jacobi symbol; the bijection of Proposition 4.1 point by point with the sign (554 points); c(𝓜ᵢ; n) = A − B; R(D) = ½Σχ₆₀(d) for n < 260; the parity criterion; Watson's (C₀), (C₁); the coefficient equalities of Lemma 2.4.

**From memory, to be confirmed by L33:** the bibliographic data of [An84] (Andrews, Pacific J. Math. 114 (1984) 267–283) and that the definition of a Bailey pair, Bailey's lemma and the inversion are there; the journal reference of BLR (the paper cites the arXiv number only). The statements (3.5) (inversion) and (3.6) (Bailey's lemma with ρ₂ → ∞) are tested by the check for the pairs used.

**Not checked:** whether the Bailey pairs of Lemma 3.2 are Andrews's (his A_n(1, 0, q) from Lemma 7 (5.10) is a different sequence: its first term is (−1)ⁿq^{−C(n,2)}(1 + qⁿ), not −(−1)ⁿq^{C(n,2)}(1 − q^{2n}) after the factor q^{n²}; so they are at least not the same pair in the same normalisation). The paper says only that Andrews's proof also uses Bailey pairs.

**To do later:** replace the hard-coded 'Sections 3 to 8' and 'Section 9' by \ref; an example with p = 7 after Corollary 2.3 (stage 4, with a check).

## 7. The answer to L33 (1 Jan 2027, 10:30 CET)

Report: `psi_star/literature/l33-readings-2027-01-01.md` (research session; page images; checks in `l33_checks/`).

**Taken into `main.tex` now (Section 3, bibliography):**
- Andrews 1984 is the right reference (Pacific J. Math. 114 (1984), no. 2, 267–283). The pair is (2.3), p. 270 (the name 'Bailey pair' on p. 278); the inversion is **(4.1), p. 278** (= Andrews 1986, (2.7)); v244's '(2.2)' and 'Theorem 1' are wrong places. Bailey's lemma there, (2.4), is the finite form; the form with N = ∞ and ρ₁, ρ₂ is Andrews–Berndt, Lost Notebook Part II, (5.2.2), p. 97; the draft's (3.6) is that with ρ₂ → ∞ (checked by the research session numerically). The paper now cites these places.
- BLR: Int. Math. Res. Not. IMRN 2018, no. 18, 5537–5561.

**For stage 4 (Section 8):**
- H(D₀f²) in terms of h(−D₀): Chen–Garvan, (2.1), p. 6 (from Williams, Res. Math. Sci. 5 (2018)), with the multiplicativity written out in the proof of their Lemma 2.4; local factor σ₁(qᵃ) − (−D₀/q)σ₁(q^{a−1}).
- 2^{t−1} | h(−n): Chen–Garvan, Theorem 2.1 (from Cox, Proposition 3.11, Corollary 3.14, Theorem 3.15; Cox not seen).
- h(−pq) modulo 4: **Pizer, J. Number Theory 8 (1976) 184–192, Proposition 4 (13), (14), p. 189, and Proposition 3 (7), (8) for q = 3** (read from the page; supplied by Mario); also Chen–Garvan, Theorem 2.3 (2). Pizer says the result is contained in a paper of Hasse (1970; two different references are in circulation, neither seen).
- Not obtained: Rédei–Reichardt 1934 (so 'Rédei's theorem (1934)' of v235 is replaced by Pizer), Cox, Cohen.

**For stage 3 (Section 5):**
- Vignéras's LNM paper is not obtained; her own summary (Séminaire Delange–Pisot–Poitou 17 (1975/76), exp. 20) has the theorem: for p in the class with (E − λ)p = (Δ/4π)p, Σ v^{−λ/2}p(X√v)e^{2πiτq(X)} is a (non-holomorphic) modular form of weight λ + n/2. Restatements with characteristics and the explicit law: Alexandrov–Banerjee–Manschot–Pioline, arXiv:1606.05495v3, Theorem 2.1; Westerholt-Raum, arXiv:1608.08874v2, Theorem 1.1.
- **No printed theorem for exactly our case** (signature (1,1), linear factor, weight 2) was found. Two routes in print: (A) Vignéras with λ = 1, n = 2 — the research session's fork checked with exact algebra that the kernel B(w, X)·E(B(c₁, X)/√(−Q(c₁))) + (15/π)·exp(−πB(c₁, X)²/(−Q(c₁))) satisfies her equation and that for c₂ no Gaussian term is needed (this matches the Lean files; not compared term by term with them); (B) Zwegers's ϑ^{c₁,c₂} and a derivative in the elliptic variable. **Plan for Section 5:** route (A): state the kernel, verify Vignéras's equation in the paper, cite her theorem in the form of ABMP Theorem 2.1 for the law with the character (−1)^y, and say that the formalisation proves the law on Γ₀(240) from first principles.

## 8. Stage 3 (1 Jan 2027, 11:06 CET)

Written:
- **Section 5** (the class number relation). **Theorem 5.1** = Lemma P330 of v244. (5.1) Zagier's completion (Hirzebruch–Zagier, Chapter 2, Theorem 2); **Lemma 5.2**: G = θ₄(15τ)·Ĥ has weight 2 and character χ₆₀ on Γ₀(240). (5.2) the kernel P, (5.3) the completed series N̂, (5.4) its holomorphic part N⁺; **Lemma 5.3**: (a) decay and convergence, (b) N̂ = N⁺ + θ₄(15τ)(Ĥ − 𝓗), (c) n⁺(D) = Σ_{𝓕(D)} (−1)^{y−1}(3y − x) for D ≡ 3 (4), 5 ∤ D; **Proposition 5.4**: the law of N̂ on Γ₀(240), by Vignéras's theorem, with the verification of her equation (5.5) for P written out; **Proposition 5.5**: F = G − N̂ = θ₄(15τ)𝓗 − N⁺ is a holomorphic modular form (holomorphy at the cusps from the polynomial bound on the coefficients); **Lemma 5.6**: the projection to D ≡ 3 (4), D ≡ ±1 (5) lies on Γ₀(1200), by two conjugations with translations; proof of the theorem by the valence formula (index 2880, 48 values D ≤ 480); **Remark 5.7**: F outside the class; the weight 3y − x as the sum of a geometric series over the orbit of the unit (the form of v244 and of Mertens's Theorem 5.4).
- **Section 6**: (6.1) the formula for H(d₀f²) (Chen–Garvan (2.1)); **Lemma 6.1** = Lemma P331.
- **Section 7**: the proof of Theorem 2.1 (= the proof of Theorem 263 of v244).

**This is not the proof of v244.** v244 proves Lemma P330 by regularised holomorphic projection, with three citations that do not hold (§5 above), and by twists with Dirichlet characters (cited from Shimura's and Miyake's books, not seen). The paper follows the route of the Lean proof (`lean/MockTheta/N72Vig15.lean`, `N72Law.lean`, `N72P330.lean`), worked through again in its own notation:
- the kernel is P(x, y) = ¼(x − 4y)[E(2x) + E(30y − 8x)] + e^{−4πx²}/(8π) (= −1/120 of the Lean kernel with c₁ = (0,1), c₂ = (1,4), w = (4,15) in the coordinates (y, x)); its Gaussian term is what makes Vignéras's equation hold (without it the defect is e^{−4πx²}/(4π));
- (b): the correction series of c₂ vanishes by the substitution with the unit ε, that of c₁ is exactly θ₄(15τ) times the non-holomorphic part of Ĥ, by β(t) = 2e^{−t} − 2√(πt)(1 − E(√(t/π)));
- the character (−1)^y is handled by two lattices (all y, and y even), of levels 60 and 240, so that Vignéras's theorem is used without characteristics;
- the projection uses F(τ + j/4) and g(τ + k/5) directly (as the Lean proof does with j/20) instead of twists: T^{j/4} normalises Γ₀(240) because a ≡ d (mod 8); for γ ∈ Γ₀(1200), T^{k/5}γT^{−k′/5} ∈ Γ₀(240) with k′ ≡ d²k (mod 5).
- No holomorphic projection, no quasimodular E₂ question, no infinite Pell sums in the proof.

**What the paper takes from the literature in Section 5:** Zagier's theorem (read from the page, L32); the classical theta multiplier; **Vignéras's theorem** — her LNM paper was not obtained; the statement is taken from her own summary (Séminaire Delange–Pisot–Poitou) as read by the research session (L33), with ABMP Theorem 2.1 and Westerholt-Raum Theorem 1.1 as restatements; the valence formula. The paper says that the law of N̂ is also proved from first principles in Lean and was tested numerically.

**Checked now** (`anc/draft_check_stage3.py`, 11 s, 17 checks, all pass):
- exact: a table of H(N), N ≤ 16000, by reduced forms (tested against known values); Lemma 5.3 (c) for D < 1500; **Theorem 5.1 for the 300 values D < 3000**; the 48 values of the proof; the first coefficients of F; the index 2880; Lemma 6.1 (5792 values); the formula (6.1) for 1933 pairs (d₀, f); **Theorem 2.1 in both forms for n < 260**; the three steps of its proof point by point; Remark 5.7 (b) (120 digits).
- analytic: the identity for β (10⁻²⁷); **Vignéras's equation for P, exactly (sympy), and its failure without the Gaussian term**; **the law of N̂ and of θ₄(15τ)Ĥ for three matrices of Γ₀(240) and Γ₀(480), two of them with χ₆₀(d) = −1, at Im τ ≈ 0.002 to 0.005: relative errors 10⁻²² to 10⁻²⁵ for N̂ and 10⁻¹⁵ for θ₄Ĥ** (the latter limited by the truncation of Σ H(n)qⁿ at n = 9000).

**Re-derived by hand when writing:** Lemma 5.2 (the multiplier of θ(Mτ)); every step of Lemma 5.3; the computation of 𝔇(ℓE(b)) in Proposition 5.4; both conjugations of Lemma 5.6; the five cases of Lemma 6.1 (one sentence added: the even y give Σ_k H(D − 60k²), which differs from Σ_k (−1)^k H(D − 60k²) by 4Σ_{k>0 odd}); the comparison of signs in Section 7.

**Open, for the proofreader and for L34:** (1) the exact hypotheses of Vignéras's theorem (level of a lattice, the character) are stated as I understand them from the summary; (2) bibliographic data from memory: Hirzebruch–Zagier (title, Invent. Math. 36 (1976) 57–113), ABMP and Westerholt-Raum (titles), Cox (which propositions give 2^{t−1} | h(−d₀) for all fundamental discriminants, also even ones); (3) 'Section 9' and 'Sections 3 to 8' are still hard-coded.

## 9. Stage 4 (1 Jan 2027, 11:43 CET)

Written — **Section 8** (the classification):
- **Lemma 8.1** = Lemma P313 (a): the function χ₀(x + y√15) = (−1)^y (x/3) ψ₅(x); (b) is new in this form: χ₀ = κ on 𝓕(D) for D ≡ 59 and = i·κ for D ≡ 11 (mod 60). The extension χ to all ideals prime to 30 (χ(𝔭₇)² = χ₀(8 + √15) = −i).
- **Lemma 8.2** = Lemma P313 (b): inert, principal split (p ≡ 1, 11, 49, 59) with χ(𝔭′) = χ(𝔭), non-principal split (p ≡ ±7, ±17) with χ(𝔭′) = −χ(𝔭). (8.1) the local values of ν and S; (8.2) ν(D) = 2R(D), S(D) = 2u(A − B).
- **Lemma 8.3** = Lemma P313 (d) (2A, 2B modulo 4). **Lemma 8.4** = the class number part of the proof of Theorem 246 (H(D) modulo 4).
- Proofs of **Theorem 2.2** and **Corollary 2.3**; the example p = 7 and the count (p − 1)/2 of classes modulo p² are now after Corollary 2.3. **Remark 8.5**: the counts for n ≤ 30000; the two sources of the class 2.

**Changed against v235:**
- Case 3 of Lemma 8.3 is shorter: S(D) = ζ·ν(D)/k with ζ a fourth root of unity and k odd, so A − B = ±R/k has the 2-adic valuation of R; no signs are followed.
- Case 2: that D₀ has an even number of prime factors in the coset ±7, ±17 is said with the subgroup U = {1, 11, 49, 59} of (ℤ/60)^×.
- 'Rédei's theorem (1934)' is replaced by **Pizer, Proposition 4 (13), (14)** (read from the page, L33), and 2^{t−1} | h(−D₀) is cited from Chen–Garvan, Theorem 2.1.
- Corollary 2.3: the proof says explicitly why D/p is not a square in (a), (b).
- Not in the paper: Lemma P311 (a), second half (the 'modular halves' as eta-theta products modulo 4), Lemma P311 (b), and the ternary-form remark. They are not used; the dissections they rest on have no verified printed source in the repository. To be mentioned in Section 9 as left out.

**Checked now** (`anc/draft_check_stage4.py`, exact integers, 12 s, 17 checks, all pass):
- **Theorem 2.2 directly against the coefficients modulo 4 for all n ≤ 30000 (60001 values: 18404 odd, 14337 ≡ 2, 27260 ≡ 0)**; Lemma 2.4 modulo 4 on the same range; Corollary 2.3 (a), (b), (c) and its last sentence (9928, 17901, 5199, 13313 hits); the six progressions for p = 7 and the (p − 1)/2 classes for p = 13, 17, 19, 23, 43, 101;
- χ₀: multiplicative, conjugation, units; χ₀(8 + √15) = −i, χ₀(7) = i; Lemma 8.1 (b) for n < 8000;
- the three cases of Lemma 8.3 separately (𝓕(D) empty; A = B; 2|A − B| = Π(e + 1) over the principal split primes) and the lemma itself, n < 8000;
- Lemma 8.4 for D < 240000 with a table of class numbers by reduced forms; Pizer's congruence for 10339 pairs (p, q); 2^{t−1} | h(−D₀); Theorem 2.1 again for n < 3999.

**For stage 5:** the hard-coded 'Section 9' (several places); whether Remark 8.5 (a) should give the counts per function; the final programs (one exact program for Sections 2 to 4 and 6 to 8 and one for Section 5, from the four draft checks).

## 10. Answer to L34, taken over (1 Jan 2027, 15:11 CET)

Report: `psi_star/literature/l34-readings-2027-01-01.md`. Nothing in the mathematics changed.

- **Bibliography.** Confirmed: Hirzebruch–Zagier; the titles of ABMP, Imamoğlu–Raum–Richter, Westerholt-Raum (v2). Added: ABMP = Selecta Math. (N.S.) 24 (2018), no. 5, 3927–3972; Mertens, pp. 359–382; 'no. 11' and the arXiv number for IRR; the imprint of Vignéras's Séminaire note. Westerholt-Raum has no journal version: cited as a preprint.
- **Cox removed** (not in the library, never seen). The genus theory statement (2-rank t − 1 for every imaginary quadratic field, even discriminants included) is now cited from **V. Y. Wang, arXiv:1508.06552, Section 2** (read on the page, pp. 4–5).
- **Chen–Garvan (2.1)** covers every fundamental discriminant. The paper now says that it is printed there as a sum with the Möbius function and that our product is its Euler product.
- **Vignéras's theorem.** The Séminaire note states the law with 'niveau N' and 'caractère (Δ/·)' and refers for the two definitions to another text that nobody here has seen. The proof of Proposition 5.4 now **defines** N_L (least N with N·A⁻¹ integral with even diagonal) and Δ_L = −det A, says that these are the usual definitions and not quoted, and says that the theorem was read in the summary and not in the Lecture Notes paper. With them: levels 60, 240 and characters (60/·), (240/·), as in the paper. That the form must be integral on L is exactly our situation.
- **L35 filed** (small): the two reports differ in one character of the theta series, p(X√v) against p(X/√v) — the paper has p(X√v), which the numerical test confirms; a printed source for the scalar law on Γ₀(N); a journal version of V. Y. Wang's preprint.

## 11. Stage 5 (1 Jan 2027, 15:28 CET) and the request for proofreading

**Written:** the abstract; the introduction (the question; results; the proof; what is new and what is not; what is assumed; what is not in the paper; plan); **Section 9** (formalisation with the Lean declarations and the differences to the paper; computations; the literature search; concordance with v235 and v244); the section 'Use of AI tools'. All 'Section 9' in the text are now references. New in the bibliography: Chen–Chen, arXiv:2107.04809 (for Humbert's relation).

**Programs** (the three draft checks, with the numbering of the paper in the names of the checks; nothing else changed): `anc/m4_hecke.py` (Sections 2 to 4; 20 checks, 1 s), `anc/m4_classnumber.py` (Sections 5 to 7; 17 checks, 13 s; needs mpmath and sympy), `anc/m4_classification.py` (Section 8, Theorem 2.2 and Corollary 2.3 directly for n ≤ 30000; 17 checks, 15 s). Logs `anc/run_log_*.txt`. All three were run again from the unpacked ZIP: 54 of 54 pass; `main.tex` from the ZIP builds (18 pages); `grep -c 'Use of AI tools' main.tex` is 1 in the folder and in the ZIP.

**Metadata:** subject math.NT, no cross-list set (Mario's), `aiSystems` with Gemini Neon, Claude Fable 5.2, Claude Opus 5.5 and Lean; the provenance says who found what and that the paper is not yet proofread — that sentence is to be replaced after the proofreading.

**Request to the second instance (Opus): please proofread `main.tex`** and write the report to `papers/mod4-fifth-order/review/review-opus.md`. Points where a second look matters most:
1. **Section 5** is not the proof of v244 but the Lean route on paper: the kernel (5.2), Lemma 5.3 (decay, and that N̂ − N⁺ is exactly the non-holomorphic part of θ₄(15τ)Ĥ), Proposition 5.4 (Vignéras's equation for P by hand; the two lattices; levels 60 and 240 with the definitions now written out), Lemma 5.6 (the projection to D ≡ 11, 19 mod 20 on Γ₀(1200)), and the valence step with h².
2. **Section 8, Lemma 8.3, case 3**: the argument by the 2-adic valuation (S(D) = ζ·ν(D)/k) replaces the sign bookkeeping of v235.
3. **Lemma 8.4**: the use of Pizer's Proposition 4 and of (6.1) for D₀ = pq, and the cases t = 1 and t ≥ 3.
4. **The introduction and Section 9**: every attribution (Andrews, Wang, BLR, Mertens, Chen–Garvan, Pizer), the statement of what the formalisation assumes (nothing from the literature) and the list of differences between the formal proofs and the paper, against `lean/lean-status.json` and `docs/lean-review.md`.
5. The example values in the introduction (c(ψ₁; 6) = 2 with D = 371 = 7·53; c(ψ₀; 2) = 0 with D = 119; H(59) − 2H(44) = −5).

**After the proofreading (for me):** take over the remarks, remove 'DRAFT' from the date, replace the last sentence but one of the provenance, rebuild the package with the 'Use of AI tools' check. Submission is Mario's.

## 12. Proofreading and L35 taken over (1 Jan 2027, 16:33 CET)

**Proofreading** (`review/review-opus.md`, Claude Opus 5.5, against `6da0744e`): no mathematical error. Own checks with own programs, among them a test of Proposition 5.5 that does not go through Vignéras's theorem (F built from its exact coefficients, the law on Γ₀(240) to 4·10⁻²⁹ for three matrices). The five points, all taken over:
1. Abstract: 'with two primes p, q ∤ m' (also in the metadata).
2. Remark 5.7 (b): 'for D ≡ 3 (mod 4)' added (for even D the orbit sum is different).
3. Introduction, 'Progressions': the condition is written out (−1 for p ≡ ±7, ±17 (mod 60), +1 otherwise).
4. 'What is assumed': the multiplier of the theta function added.
5. Draft marker removed from the date; the provenance now has the sentence on the proofreading.

**L35** (`psi_star/literature/l35-readings-2027-01-01.md`):
- The Séminaire note prints p(X√v), as in the paper (the L34 transcription was a misreading, corrected there).
- **Level and character now have a printed source for indefinite forms: O. K. Richter, Proc. Amer. Math. Soc. 128 (2000), 701–708** (supplied by Mario, read in full by the research session): the definition of the level on p. 703 is the one in the paper word for word, and Theorem 2 with (13) gives the character ((−1)^{n/2} det Q / d) on Γ₀(N), for the Siegel theta series (majorant kernel). The proof of Proposition 5.4 cites it, and Schoeneberg's (16) for the positive definite case; 'the usual ones and not quoted' is gone. What remains said in the paper: Vignéras's theorem itself was read in her summary only.
- V. Y. Wang's preprint is J. Number Theory 160 (2016), 492–515; the paper cites 'Section 2 of the arXiv version' because the journal version was not seen.

**Package:** rebuilt; `grep -c 'Use of AI tools' main.tex` is 1 in the folder and in the unpacked ZIP; `main.tex` from the ZIP builds (19 pages, no warning); the three programs in the ZIP are byte-identical to those run from the unpacked ZIP in stage 5 (54 of 54), so they were not run again.

**Changes after the proofreading that Opus has not seen:** the two sentences on Richter and Schoeneberg in the proof of Proposition 5.4, the clause in 'What is assumed', three bibliography entries (Richter, Schoeneberg, the journal of V. Y. Wang), and the five points above. No formula was changed.

