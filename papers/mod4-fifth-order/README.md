# The fifth-order mock theta functions modulo 4 (paper in preparation)

**Status: stage 1 of 5 (31 Dec 2026, 22:39 CET, Claude Fable 5.2): inventory, plan, literature requests S19 and L32 filed. No `main.tex` yet. Mario: 'Okay start' (after the question 'what do we still need to do for mod 4?').**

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
2. Sections 2 to 4, with a draft check.
3. Sections 5 to 7.
4. Section 8.
5. Introduction, abstract, Section 9, programs, package (**with the check that the section 'Use of AI tools' is there**), then proofreading by Opus. Submission is Mario's.

In each stage the statements are derived again in one notation, not copied from the addenda.

## 4. What depends on the requests

- **S19** (search): whether the fifth-order case modulo 4 has been proved since 2022; whether the class number relation of Lemma P330 and the Hecke–Rogers identities of Lemma P329 are in print. This decides what the introduction may call new.
- **L32** (readings): the statements quoted from Wang, Chen–Garvan, Andrews 1986, Zagier / Hirzebruch–Zagier, Shimura, Mertens, Imamoglu–Raum–Richter, and the source of the two relations of Ramanujan's last letter that Lemma P311 uses (in v30 they are stated from memory).
