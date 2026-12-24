# Brief: stress test, round 25c: g₃ at roots of unity, the q-Padé approximants and the irrationality exponents (v238–v240, v242, v243)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **25c**; round 25 is described in `docs/psi-star-stress-test-brief-v25a.md` §0. Run it in a fresh session.

## 1. Why these items

v238–v240, v242, v243 were written by Gemini Neon (Antigravity), checked by a second instance and formalised in Lean, but never stress-tested. They make strong claims:

- **v238:** a proof of Jang–Löbrich Conjecture 2.8 with an erratum, a four-way rational unification with Schneider's formula, and radial limits of the universal mock theta function g₃ closing the case 3 | k′.
- **v242:** the boundary case ‖k′(a/b + Ah/k)‖ = 1/6 by a Fermat-curve product identity for Schneider's cyclic sum, closing a question of Rhoades.
- **v239, v240, v243:** q-Padé approximants with explicit cyclotomic content, giving irrationality exponents: μ ≤ 3 for ψ(±1/b), φ(±1/b), ν(±1/b), μ ≤ 7/3 for false theta values, and the bound 6.50379… for W₂(±1/b), L(±1/b), extended to negative base.

Lean has the formal identities (`docs/lean-review.md`). What Lean does not check: that the conjecture and the radial limits are stated as in the literature (Jang–Löbrich, Schneider, Rhoades as quoted), the analytic limits themselves, and the passage from the Padé data to an irrationality exponent (the arithmetic of the denominators and the growth of the remainders, which is where such proofs usually fail).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v238` … `v243` or their check scripts. Literature questions (what Jang–Löbrich's Conjecture 2.8 says exactly, Rhoades' question, the standard irrationality-measure lemma used) go to `docs/literature-requests.md`; do not read papers from uploads.

## 3. Pitfalls

- **Irrationality exponents:** the usual lemma needs (i) integer (or controlled-denominator) approximants p_M/q_M with a nonzero remainder, (ii) the exact growth rates of |q_M| and of |q_M·x − p_M|. Check nonvanishing of the remainder for every M, not only generically; check the cyclotomic factor that is divided out is really a common divisor of all coefficients for every M (compute gcds exactly for M up to 60 or more), and recompute the final exponent from the measured rates.
- **Radial limits of g₃** at a root of unity: the series converges only inside the disc; use the text's finite-sum formula and compare with the radial values at r = 1 − 10⁻ᵏ with Richardson, at many (a/b, h/k).
- **Boundary cases** (‖·‖ = 1/6 in v242) are exactly where approximate methods mislead; test with exact cyclotomic arithmetic.

## 4. What to test, in order of priority

**Priority 1.**
- **v239 Lemmas P320–P322, v240 Lemma P323, v243 Lemma P328:** the Padé identities exactly for M up to 20; the cyclotomic content (the gcd of the coefficients of the approximants) exactly for M up to 60 against the claimed product of cyclotomic polynomials; nonvanishing of the remainders.
- **The exponents:** from your own numerics at b = 2, 3, 5, 7, measure log|q_M|/M², log|q_M x − p_M|/M² (or the right normalisation) and recompute μ; compare with 3, 7/3, 6.50379… and with the optimisation of v243 (Theorems 261, 262).
- **v238 Theorem 250, Corollaries 102, 103; v242 Theorem 260, Corollary 104:** the radial limits of g₃ at all roots of unity of order ≤ 12 and all admissible (a/b), including the boundary case ‖·‖ = 1/6, against the stated finite sums; the four-way identity in ℚ(q)(x) exactly for m ≤ 15.

**Priority 2.** Readings of the proofs of Theorems 252–257 and 261–262 (the step from Padé to the exponent), line by line; say what each step leans on and whether the lemma used is quoted correctly (file a literature request if not sure).

**Priority 3.** v238 Theorem 251 (the erratum: the corrected naive formula for 3 | k′) against direct numerics at ten points.

## 5. Deliverables

- `psi_star/stress25c/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v25c.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v25c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v238.md` … `v240`, `v242`, `v243` (and `v241` for context); `docs/lean-review.md` (the entries for v238–v243); `docs/literature-requests.md`; `docs/checking-pitfalls.md`.
