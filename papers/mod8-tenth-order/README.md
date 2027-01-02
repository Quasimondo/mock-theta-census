# The tenth-order mock theta functions φ, ψ modulo 4 and modulo 8 (paper in preparation)

**Status: stage 2 of 5 written (2 Jan 2027, Claude Fable 5.2): `main.tex`, Sections 2 to 4, 5 pages, clean build; draft checks 8/8 (stage 1) and 15/15 (stage 2). L36 and S20 answered and taken over (12:15 CET); L37 open (Williams). Not proofread. Nothing is submitted. Next: stage 3 (Sections 5 and 6).**

Sequel to `papers/mod4-fifth-order/` (hexagon:2701.00788). Source: `docs/addendum-v245.md` (and, open, `docs/addendum-v247.md`), both by Gemini Neon with Mario Klingemann, 20 Dec 2026, both checked by Claude Opus 5.5, all results proved in Lean without hypotheses.

## 0. What the paper is about

φ(q) = Σ q^{n(n+1)/2}/(q; q²)_{n+1}, ψ(q) = Σ q^{(n+1)(n+2)/2}/(q; q²)_{n+1} (Ramanujan's lost notebook; tenth order), with M = 5n + 1 for φ and M = 5n − 1 for ψ.

1. **Modulo 4, all n** (Theorem 264, Corollary 107): c(n) is odd iff M is a square (with an explicit sign), ≡ 2 iff the odd part of M is p^{4e+1}k² with a prime p ≡ 3 (mod 4), else ≡ 0. Elementary, from Choi's Hecke-type double sums for θ₄φ, θ₄ψ written over the cone of x² − 5y² = 4M.
2. **Modulo 8, five of the eight classes of n** (Theorem 265, Corollary 108): the generating functions of c(φ; 8k + r), r = 0, 1, 2, 4, 5, and of c(ψ; 8k + r), r = 2, 3, 4, 6, 7, are products; hence congruences modulo 8, for example c(φ; 24n + 8) ≡ 0, c(ψ; 24n + 18) ≡ 0 (mod 8).
3. **Modulo 8 on a sixth class, by class numbers** (Lemma P333, Theorem 266): for n = 8k + 6 (φ) and n = 8k (ψ), c(n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8), D = M; with the class number relation Σ_y (−1)^y H(D − 5y²) + Σ_{20k² − x² = D, k > 0, 0 < x < 4k} (5k − x) = ¼Σ_{d | D} (5/d)d for D ≡ 3 (mod 4), (D/5) = +1.

## 1. Inventory

| Statement | Where | Proof in the addendum | Lean (namespace `MockTheta`) | Route of the Lean proof |
|---|---|---|---|---|
| Lemma P332: θ₄φ, θ₄ψ as Hecke-type sums and as sums over the cone \|5y\| < x of x² − 5y² = 4M | v245 §1 | cited from Choi 1999 (pinpoint **not verified**), alternatively two Bailey pairs at a = q | `N25.n25_a_baileyPairs`, `N25.n25_a_lemmaP332` | the two Bailey pairs, proved |
| Theorem 264, Corollary 107: φ, ψ modulo 4 | v245 §2 | elementary: θ₄² ≡ 1 (mod 4), pairing (x, ±y), ideals of norm M in ℚ(√5) and ℚ(√−5) | `N25.n25_theorem264`, `N25.n25_corollary107` | as in the addendum |
| Theorem 265: ten product formulas for the components modulo 8 | v245 §3 | Zwegers's completion (thesis, Theorem 2.6), the shadow has no exponent in five classes, valence formula on Γ₀(40) ∩ {d ≡ ±1 (5)} at weight 9/2, bound 54 | `N36.n36_theorem265` | the same, with the check k < 55 in the kernel |
| Corollary 108: congruences modulo 8 | v245 §3 | from Theorem 265 | `N76.n76_corollary108` | as in the addendum |
| Lemma P333: the class number relation with the divisor sum | v245 §4 | holomorphic projection of θ₄(5τ)Ĥ(τ), Eisenstein series E₂^{χ₅,1} (Miyake), valence on Γ₀(400) | `N72.n72_P333` | **different**: Vignéras completion N̂/160 of the form 20k² − x² (`N72Vig5`, `N72Law5`), E = (5/2πi)R′/R with the Rogers–Ramanujan ratio R, projection to D ≡ 11, 19 (20), valence on Γ₀(400), check D < 130 |
| Theorem 266: modulo 8 on n = 8k + 6 (φ), 8k (ψ) | v245 §4 | from P332, 264, P333 | `N72.n72_theorem266` | as in the addendum |
| Observation M101 = Theorem 269, Corollary 110: θ₄φ_even, θ₄ψ_even as sums over a cone of x² − 10y² | v247 §1 | Zwegers completions, valence on Γ₀(80) ∩ {d ≡ ±1 (5)}, bound 36 | `N35.n35_theorem269`, `N35.n35_corollary110` | valence for Δ² on Γ(80) at weight 3, check k ≤ 288 |
| Lemma P336, Theorem 270, Corollary 111: Theorem 266 also on n = 8k + 2 (φ), 8k + 4 (ψ) | v247 §2 | holomorphic projection, Eisenstein series of level 40, Sturm modulo 2 | `Z4.lemmaP336`, `N72.n72_theorem270`, `N72.n72_corollary111` | **different**: an exact identity with two quaternary forms, valence on Γ₀(320) |

Checks by the second instance: `psi_star/v245/check_v245.py` (19 checks), `psi_star/v247/check_v247.py` (11 checks).

## 2. Finding of stage 1: Theorem 265 is Ramanujan's identities, read modulo 8

Ramanujan's lost notebook has the identities (in the form of Mortenson, arXiv:1609.04974, (1.6), (1.7), **seen in a search result, not yet read from the page: L36**), with the other two tenth-order functions X(q) = Σ(−1)ⁿq^{n²}/(−q; q)_{2n}, χ(q) = Σ(−1)ⁿq^{(n+1)²}/(−q; q)_{2n+1}:

- φ(q) − q⁻¹ψ(−q⁴) + q⁻²χ(q⁸) = θ₃(q)·j(−q²; −q¹⁰)/j(q²; q⁸),
- ψ(q) + qφ(−q⁴) + X(q⁸) = θ₃(q)·j(−q⁶; −q¹⁰)/j(q²; q⁸),

j(x; q) = (x; q)_∞(q/x; q)_∞(q; q)_∞. They were proved by Choi; other proofs by Zwegers (arXiv:0905.1133) and Mortenson (attributions to be read, L36).

In the first identity q⁻¹ψ(−q⁴) has exponents ≡ 3 (mod 4) only and q⁻²χ(q⁸) exponents ≡ 6 (mod 8) only. **So in the classes n ≡ 0, 1, 2, 4, 5 (mod 8) the coefficients of φ are those of the product on the right — these are exactly the five classes of Theorem 265**; likewise qφ(−q⁴) (1 mod 4) and X(q⁸) (0 mod 8) leave the classes 2, 3, 4, 6, 7 for ψ. The ten product formulas of Theorem 265 are therefore the 8-dissection of the two theta quotients on the right, in those classes. The statement that 'five of eight components have zero shadow' is the same fact in the language of completions.

**Checked now** (`anc/draft_check_stage1.py`, exact integer series, 8 checks, all pass): both identities to q⁴⁸⁰ with the definitions above; the ten formulas of Theorem 265 (59 coefficients each) and that they equal the components of the right sides; the four relations in the other classes, c(φ; 8k + 6) = P₁[8k + 6] − c(χ; k + 1), c(ψ; 8k) = P₂[8k] − c(X; k), c(φ; 4m + 3) = P₁[4m + 3] − (−1)^m c(ψ; m + 1), c(ψ; 4m + 1) = P₂[4m + 1] − (−1)^m c(φ; m) (P₁, P₂ the right sides); Theorems 264 and 266 again.

**Consequences for the paper.**
1. Theorem 265 is not a new theorem. The paper states it as a consequence of Ramanujan's identities, with the dissection of the two products; the proof by completions and the valence formula is not needed (it can be mentioned as the way it was found, and it is the Lean proof).
2. Corollary 108 (the congruences modulo 8 in the five classes) then follows from Ramanujan's identities in a few lines. Whether these congruences are in print is asked in S20.
3. **Theorem 266 is a statement about χ and X**: c(χ; k + 1) and c(X; k) modulo 8 are P₁[8k + 6], P₂[8k] minus the class number expression. This may be the better way to state it (the class numbers H(40k + 31), H(40k − 1) govern the other two tenth-order functions modulo 8), to be decided in stage 4.
4. The classes 3, 7 (φ) and 1, 5 (ψ) modulo 8 are tied to ψ and φ themselves at the index n/4: a recursion modulo 8, not in the addenda.
5. Not affected: Theorem 264 (modulo 4) and Lemma P333.

## 3. Plan (proposal)

Title (working): *The tenth-order mock theta functions φ and ψ modulo 4 and modulo 8*.

1. Introduction.
2. Notation and results.
3. The Hecke-type sums for θ₄φ, θ₄ψ (Choi) and the cone of x² − 5y² = 4M; proof from two Bailey pairs (as in the fifth-order paper), so that the paper does not depend on a pinpoint in Choi.
4. Modulo 4: Theorem 264 and Corollary 107.
5. Ramanujan's identities, the eight classes, and the congruences modulo 8 in five of them (Theorem 265 as a corollary, Corollary 108).
6. The class number relation (Lemma P333), by the Lean route: completed indefinite theta series for 20k² − x² with a linear factor, Zagier's Ĥ, the Eisenstein series from the Rogers–Ramanujan ratio, valence formula. Cohen–Strömberg, Theorem 14.3.11 with 14.2.4, is now the citation for the law (L35, addendum 2).
7. Modulo 8 on the sixth class (Theorem 266), also as a statement about χ and X.
8. Formalisation, computations, literature search, concordance; 'Use of AI tools'.

**Scope, decided (2 Jan 2027, 10:40 CET; Mario left the decision to me, with the condition that the paper is not about things that are already known): v245 only, and Theorem 265 only as an attributed corollary of Ramanujan's identities.** What the paper claims as its own: the classification modulo 4 (Theorem 264), the class number relation (Lemma P333) and the congruence modulo 8 through class numbers (Theorem 266, stated for χ and X as well); the congruences modulo 8 in the five product classes (Corollary 108) only if S20 does not find them. If S20 finds the classification modulo 4 in print, the paper is reduced to the class number part or dropped. A second web search of mine (2 Jan) found Wang's Theorem 9.1 (parity: c(φ; n) odd iff n = 5k² + 2k, c(ψ; n) odd iff n = 5k² + 4k + 1, from Choi's Hecke-type series, which Wang cites as Choi's (2.15) and (2.18)) and nothing modulo 4 or 8. v247 (the ℚ(√10) identities for the even parts; the extension of Theorem 266 to n = 8k + 2, 8k + 4) is left out and named in 'What is not in this paper': its second half concerns classes where the coefficients are already products by Ramanujan's identities, and its Lean proof is a separate exact identity with quaternary forms. Mario decides.

## 4. Stages

1. **(done)** Inventory, finding, plan, requests.
2. **(done)** Sections 2 to 4.
3. Sections 5 and 6.
4. Section 7.
5. Introduction, abstract, Section 8, programs, package (**with the check that the section 'Use of AI tools' is there**), then proofreading by Opus. Submission is Mario's.

## 5. What depends on requests

- **L36**: the definitions and the two identities as printed (Choi; Mortenson; Zwegers), Choi's Hecke-type sums (the pinpoint of v245 is not verified), Wang's parity theorems for the tenth order, the source for the Rogers–Ramanujan ratio and the Eisenstein series, Hirzebruch–Zagier as before.
- **S20**: congruences or dissections for the tenth-order functions in print; the class number relation of Lemma P333.
- Nothing in stage 2 waits for them except the attributions.

## 6. Answer to L36, taken over (2 Jan 2027, 11:01 CET)

Report: `psi_star/literature/l36-readings-2027-01-02.md` (research session; everything read on page images; its own checks in `psi_star/literature/l36_checks/`).

1. **The finding of §2 stands on the printed page.** Mortenson, arXiv:1609.04974v2, (1.6), (1.7), p. 2, are exactly the two identities used, with the definitions of φ, ψ, X, χ used in the draft check. Attribution as printed there: the six identities are in the lost notebook and were first proved by Choi; **(1.6), (1.7) are from Choi's Part III (Proc. Lond. Math. Soc. (3) 94 (2007), 26–52)**; Mortenson proves them again in his §6. Zwegers (arXiv:0905.1133; Bull. Lond. Math. Soc. 42 (2010) 301–311) treats only the first four identities, not these two.
2. **Choi's papers were not obtained** (Parts I to IV are at publishers). What the paper can say without them: the double sums are 'due to Choi' as quoted by Zwegers (his (1.1): Choi I, §2.2, pp. 507–513), Moore ((2.1): p. 508) and Mortenson ((3.3), (3.4)); the pinpoint of v245 ('§2, Theorem 2.1 / (2.1)–(2.2)') is not confirmed and is not used. The paper proves the double sums from the two Bailey pairs anyway.
3. **The ψ sum of v245 is printed nowhere in that form.** Printed (Zwegers, Moore, Mortenson): θ₄(q)ψ(q) = −q²(Σ_{r,s ≥ 0} − Σ_{r,s < 0})(−1)^{r+s}q^{r² + 3rs + s² + 3r + 3s}; v245 has q(Σ − Σ)(−1)^{a+b}q^{a² + 3ab + b² + 2a + 2b}. Equal (checked numerically by the research session). The paper will state the printed form and say that the other is equivalent, or derive its own form and say so.
4. **Wang, §9:** Theorem 9.1 (c(φ; n) odd iff n = 5k² + 2k; c(ψ; n) odd iff n = 5k² + 4k + 1), from Choi's single-sum forms (Wang's (9.1), (9.2) = Choi I (2.15), (2.18)); Theorem 9.2, (9.5), (9.6): X, χ modulo 2 as products over (q; q)³_∞. Nothing modulo 4. Wang's ψ and χ are the same functions with the index shifted.
5. **Chen–Garvan:** the tenth order is not mentioned at all.
6. **The Eisenstein series of Section 6:** Berndt, *Ramanujan's Notebooks*, Part III, Chapter 19, Entry 9 (i), p. 257 ((q; q)⁵/(q⁵; q⁵) as a Lambert series) and Entry 9 (v), p. 258 (the logarithmic derivative of the Rogers–Ramanujan ratio). The form in Andrews–Berndt, *Lost Notebook I*, (14.4.2) has a misprint (erratum 31); cite Berndt.
7. None of these sources has a congruence for the tenth-order coefficients beyond Wang's parity.

**Still open: S20** (forward citations of Choi, Zwegers, Mortenson, Moore; the class number relation).

## 7. Stage 2 (2 Jan 2027, 11:11 CET)

Written, derived again in one notation:
- **Section 2** (so far): the functions, M = 5n + 1 (φ), 5n − 1 (ψ); **Theorem 2.1** = Theorem 264 of v245 (the classification modulo 4; part (1), first sentence, attributed to Wang's Theorem 9.1); **Corollary 2.2** = Corollary 107, with the example p = 13 and a new last statement (the number of n ≤ N with c ≢ 0 (mod 4) is O(N/log N)).
- **Section 3**: the double sums (3.1), (3.2) in the printed form (Zwegers (1.1); due to Choi, whose paper we could not obtain — said in the text); **Lemma 3.1** = the second equalities of Lemma P332 (the cone 𝒦(M): x² − 5y² = 4M, x > 0, 5|y| < x, sign (−1)^⌊x/5⌋), derived from the printed ψ sum (x = 5u + 6), not from the form of v245.
- **Section 4**: r₊(M), r₋(M) (numbers of ideals of norm M in ℤ[(1 + √5)/2] and ℤ[√−5]) with the table of the four types of primes modulo 20; **Lemma 4.1** (𝒦(M) ↔ ideals of norm M; the fundamental domain 5|y| < x of η = (3 + √5)/2 by a two-line computation); **Lemma 4.2** (for (M/5) = +1 every ideal of norm M in ℤ[√−5] is principal: if not, 2N = s² + 5k² gives (N/5) = −1); **Proposition 4.3** (new form: c(f; n) ≡ r₊(M) + r₋(M) − [M = s²](−1)^⌊2s/5⌋ (mod 4)); proofs of Theorem 2.1 and Corollary 2.2.

**Changed against v245:**
- The Bailey pairs are not in the paper: the double sums are known (Choi) and are quoted from the printed page; the Lean proof from Bailey pairs will be named in Section 8.
- Lemma 4.2 replaces the argument by the classes of 𝔭₂ and of the primes ≡ 3, 7 (mod 20) ('the number of non-principal prime factors is even').
- The congruence is stated once in closed form (Proposition 4.3) before the case distinction; the square case becomes r₊ + r₋ ≡ 1 + χ₋₄(s′) (mod 4).

**Checked now** (`anc/draft_check_stage2.py`, exact integers, 4 s, 15 checks, all pass): the two double sums in the printed form and the ψ sum of v245, to q²⁹⁹⁹; Lemma 3.1 for n < 3000; #𝒦(M) = r₊(M) and #{s² + 5k² = M} = 2r₋(M) for the 6000 values M ≡ ±1 (mod 5), M < 15000; the statement on principal ideals for N < 6000; Proposition 4.3 and **Theorem 2.1 directly against the coefficients modulo 4 for n ≤ 30000 (60001 values: 310 odd, 9641 ≡ 2, 50050 ≡ 0)**; Wang's parity statement; Corollary 2.2 (a), (b), (c) (36687, 1701, 40711 cases) and the p − 1 classes modulo p² for p = 13, 17, 29, 37.

**For stage 3:** Section 5 (Ramanujan's identities (1.6), (1.7) of Mortenson; the five classes; the 8-dissection of the two theta quotients; the congruences modulo 8 of Corollary 108) and Section 6 (Lemma P333 by the Lean route: N̂/160 for 20k² − x², the Eisenstein series from Berndt's Entry 9 (i), (v), valence on Γ₀(400)).

## 8. Answer to S20, taken over (2 Jan 2027, 12:15 CET)

Report: `psi_star/literature/s20-readings-2027-01-02.md` (research session; forward citations of Choi I (136 citing works), Zwegers, Mortenson, Moore through Semantic Scholar, 290 titles; arXiv keyword queries; the Hexagon and aiXiv sweeps; every open candidate looked at on page images).

1. **Tenth order, modulo 4 or 8: nothing in print was found.** What exists on the coefficients of φ, ψ: Wang's parity theorem; the interpretation through M₂-ranks of overpartitions (Lovejoy–Osburn, arXiv:0908.0882, p. 5: 2φ(q) and 2ψ(q) as generating functions of M₂-rank differences modulo 5), quoted by Garvan–Sarma; Lovejoy–Osburn, arXiv:1209.2315 (two identities for X(−q²), χ(−q²)). No congruence for the coefficients, no dissection, and **the remark that Ramanujan's two identities give φ, ψ in five classes modulo 8 as coefficients of theta quotients was not found**.
2. **Not obtained**, and named as the places where such a remark could still be: Choi I to IV; Andrews–Berndt, *Ramanujan's Lost Notebook*, Part V (2018), the chapters on the tenth order. Gu–Su (2020, M₂-ranks of overpartitions modulo 4 and 8) is about rank counts, by title and abstract, and has no open version.
3. **(D), the class number relation of Lemma P333: no printed form found**, but there is a **near source: B. Williams, *Hurwitz class numbers with level and the Hirzebruch–Zagier series*, arXiv:1711.10519v2**. He corrects Σ_r H(4n − mr²) to a vector-valued form of weight 2 and shows (Lemma 2) that for m ≤ 25 (m ≡ 1 mod 4), resp. m ≤ 20 (m ≡ 0 mod 4), there are no cusp forms, so the corrected series is an Eisenstein series, in every component; he writes out only the components where the correction term vanishes (for m = 20: Σ_r H(4n − 20r²) = (2/3)σ₁(n, χ₂₀) for n ≡ 3, 7, 13, 17 (mod 20)). For D ≡ 3 (mod 4) our left side is Σ_k H(D − 20k²), his m = 20 sum at n = D/4. **Whether (D) is one of his components is open: L37.**
4. Known sums of the other kind (Σ over t in a class modulo 5 of H(4ℓ − t²): Brown et al., Bringmann–Kane, Bringmann–Kane–Pujahari) are not (D).

**Consequences.**
- The classification modulo 4 (Theorem 2.1) and the congruences modulo 8 stay in the paper as new, with the two 'not obtained' sources named.
- **Section 6 depends on L37.** If (D) is a component of Williams's identity, the paper cites his theorem, writes the component out, and the proof by the Lean route is not needed on paper (it stays as the formal proof); the paper then claims (D) only as 'a case of Williams's theorem that is not written out there'. If it is not, Section 6 follows the Lean route as planned.
- Section 5 (Ramanujan's identities and the congruences modulo 8) does not depend on L37.

## 9. Lost Notebook Part V, Chapter 8, taken over (2 Jan 2027, 13:11 CET)

Mario supplied Chapter 8 of Andrews–Berndt, *Ramanujan's Lost Notebook*, Part V ('Tenth order mock theta functions: Part I, the first four identities', pp. 149–183); the research session read it on page images (addendum to `psi_star/literature/s20-readings-2027-01-02.md`, check `psi_star/literature/lnv_checks/ch8_check.py`, erratum 32 for Entries 8.4.3, 8.4.4, which this paper does not use).
- **The double sums (3.1), (3.2) of the paper are (8.3.9) and (8.3.12) there**, proved in §8.3 (Theorems 8.3.1 to 8.3.4 give the sums for all four functions). Section 3.1 of `main.tex` now quotes them from the book, with Zwegers, Moore, Mortenson as further places; it still says that Choi's paper was not seen.
- The chapter has the cube-root-of-unity identities only, **not the two identities with q⁴ and q⁸** that Section 5 needs (they are in a later chapter, not supplied; the paper cites Mortenson (1.6), (1.7)).
- No congruence, dissection or remark on classes modulo 8 in the chapter.

