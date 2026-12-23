# Brief: stress test, round 23c: the odd–even partitions after v213: the other roots of unity, the circle, the cut series and the Borel sums at q = −1 (v214–v230, v232)

Written 23 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 23 has five briefs; see `docs/psi-star-stress-test-brief-v23a.md` §0. This is **23c**. Run it in a fresh session.

## 1. Why these items

Rounds 4, 5 and 17 tested the odd–even partitions up to v192. v210–v213 were never stress-tested, but Lean has their main results (the parity term, Theorems 222–226) and those of v189, v190. The 18 addenda v214–v230, v232 (Claude Fable 5.2, 13–17 Dec) are untested and almost entirely outside Lean. They carry the asymptotics of OE(n) and of the related c(n), p(n), V₁(n) **down to the sharp exponent**.

Notation (v218 §0): 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m, θ₄(q) = Σ_k(−1)^k q^{k²}, c(n) the coefficients of θ₄·𝒪, V = Cl₂(π/3), J(n) = ⌊√n/2⌋. P, p(n), v₁, V₁(n) are as in Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P (v192, (L1)).

- **Large orders:** Observation M86 (v214).
- **q = i, the orders 3 and 6:** Theorems 227 (v215), 228, 229, Corollaries 77–80 (v216), with the vanishing constant d⁺₀ = 0 at order 6 (Corollary 79).
- **The circle:** Theorem 230 and Corollary 81 (v217); Lemma P266.
- **The cut series with J = ⌊√n/2⌋:**
  - Theorem 231 and Corollary 82 (v218): c(n) = C_J(n) + O(n^{−1/2}e^{(√V/2)√n}), with limsup constant 1.1333;
  - Theorem 232 (v219);
  - Theorem 233 (v220): −2p(n) = C_J(n) + O(e^{0.4999√n});
  - Theorem 234 (v221), Theorem 236 (v225);
  - Corollaries 83–91.
- **q = −1:**
  - the factorial bound |β_j| ≤ K·j!·R^{−j}, R = 0.48 (Theorem 235, v222);
  - Corollary 89 (v223);
  - the recessive and dominant combinations (Theorems 237, 238, v227, v228);
  - remainders with factorials up to the imaginary axis (Theorem 239, v229);
  - the conjugate saddle and the convergent Bessel series (Theorem 240, Corollary 95, v230).
- **Conjecture 1 with the sharp exponent:** Theorem 243 (v232): OE(n) = M_J(n) + (−1)ⁿW_J(n) + F₄(n) + O(n^{−5/4}e^{(√V/2)√n}).
- **Computer-assisted lemmas** (|f| bounds, winding numbers, rate inequalities): P269 (v218), P275 (v220), P278 (v221), P281 (v222), P283 (v223), P285 (v225), P290 (v227), P293 (v228), P296 (v229), P299 (v230).
- **Numerical observations:** M87–M95.

The analytic estimates were read by the second instance; the computer-assisted lemmas were rerun, not rebuilt.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v189` … `v232`, including the check scripts. Your own earlier stress-test code for OE(n) (rounds 4, 5, 17) may be reused.

## 3. Pitfalls

- **Exact coefficients first.** OE(n), c(n), p(n) and V₁(n) are integers. Compute them exactly to n = 10⁵ (power series with integer coefficients, or a recurrence). Every asymptotic test is against these exact values, not against another asymptotic formula.
- **The errors are exponentially smaller than the main terms.** At n = 10⁵, e^{(√V/2)√n} is about 10^{69}, while the main term is about 10^{138}. Evaluate the cut series C_J(n) and the Bessel functions at 300 or more digits, and report |error|/e^{c√n} as a function of n.
- **J = ⌊√n/2⌋ is not optional.** The statements are about the series cut at that J (the terms grow factorially). A test with another J tests something else; if you do one, label it so.
- **The limsup statements** (Corollary 82 (a): 1.1333) need n along subsequences where cos(w + π/4) is near ±1. Pick them, do not average.
- **Rebuilding certificates:** the boxes G_i, G′, G″ and the contours ℒ′, 𝔏 are given in the text. Use your own interval code, and check the winding numbers with a method that cannot skip a zero (an argument-principle count on a refined boundary, with an interval bound on |f′|).

## 4. What to test, in order of priority

**Priority 1: the main theorems against exact coefficients.**
- Theorem 243 (v232): OE(n) − M_J(n) − (−1)ⁿW_J(n) − F₄(n) against n^{−5/4}e^{(√V/2)√n}, for n up to 10⁵ on a logarithmic grid. Is the ratio bounded, and is F₄ really the next term (does subtracting it lower the error by the stated power)?
- Theorem 231 and Corollary 82 (a): the error of c(n) − C_J(n), and the limsup constant 1.1333 along the right subsequence.
- Theorem 233: −2p(n) = C_J(n) + O(e^{0.4999√n}); Theorem 232 and Corollary 85 (b) for V₁(n).
- Theorems 234, 236 (the sixth roots; Σ ∈ [20, 70]) at the largest n you can reach.

**Priority 2: the local expansions.**
- Theorem 227 (q = i), Theorems 228, 229 (orders 3, 6) and Corollary 79 (d⁺₀ = 0): compare 𝒪(ζe^{−τ}), computed directly from the series at small t, with the stated expansions to J = 4 terms, on the rays σ = 0, ±1, ±λ.
- Corollary 78: the closed forms of d₀², d₁/d₀, d₂/d₀ at order 3.
- Theorem 230: the bound on the rest of the circle, at 20 angles θ.

**Priority 3: q = −1 (v222–v230).**
- Theorem 235 (a): |β_j|·R^j/j! for j up to 60, with β_j computed by your own method (the recurrence of v213, Theorem 226, or the saddle series).
- Theorems 237, 238, 239: the formulas for G(±i; q) and 𝒪(−q) of Corollaries 92–94 at five τ in 𝒰₀, including near the imaginary axis. Compare with lateral Borel sums computed by Padé (Observations M94, M95).
- Theorem 240 and Corollary 95: the Bessel series M(n) converges, and equals the cut M_J(n) up to the stated error.

**Priority 4: rebuild two certificates.** Choose two of P269, P281, P285 (the boxes and winding numbers) and P290 or P293 (the lines of descent). Report the margins.

## 5. Deliverables

- `psi_star/stress23c/`: scripts, fixed seeds, `README.md`, `run_log.txt`.
- `docs/psi-star-stress-test-v23c.md` in the format of round 22, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v23c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/odd-even-partitions-note-v4.md` (Conjectures 1, 2), `docs/draft-odd-even-partitions-v5.md`;
- `docs/addendum-v189.md` … `v213.md` (the lemmas used as givens), `v214.md` … `v230.md`, `v232.md`, with their check notes;
- the reports of rounds 4, 5 and 17 (`docs/psi-star-stress-test-v4.md`, `-v5.md`, `-v17_neon.md`);
- `docs/checking-pitfalls.md`.
