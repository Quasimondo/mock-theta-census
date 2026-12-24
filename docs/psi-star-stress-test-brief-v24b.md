# Brief: stress test, round 24b: the odd–even partitions — what round 23c did not reach (v214–v221, v224, v232)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **24b**; round 24 is described in `docs/psi-star-stress-test-brief-v24a.md` §0. Run it in a fresh session.

## 1. Why these items

Round 23c (`docs/psi-star-stress-test-v23c.md`) did Priority 1 of its brief completely: the cut series against exact coefficients up to n ≈ 33 000. It also did Theorem 235 (a) and Corollary 95. It did not reach the rest; its section **Not tested** lists it. Since then Lean has proved, overnight on 24 Dec, the expansions at q = ±i, ω and e^{iπ/3}: v215 Theorem 227, Corollary 77 and v216 Theorems 228, 229, Corollary 80.

Lean proves these expansions with coefficients it builds itself, as the Laplace coefficients of the amplitude. **It does not check that the numbers are the ones of the recipes (R) of v215 and (R₃) of v216.** Those recipes are what the text, the later addenda and Corollary 79 (the vanishing d⁺₀ = 0 at order 6) use. Testing the recipe values is therefore now the most useful thing a stress test can do here.

Notation as in v218 §0 and `docs/psi-star-stress-test-brief-v23c.md`:
- 𝒪(q) = Σ_m q^{m(m+1)/2}/(q²; q²)_m, θ₄, c(n), V = Cl₂(π/3), J(n) = ⌊√n/2⌋;
- d^±_j at q = ±i, d_j at q = ω, d^±_j at q = e^{iπ/3}.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2.
- "Own code" means nothing from `psi_star/v189` … `v232`, including the check scripts.
- Your exact series and fitted β_j, α_j from rounds 4b, 5 and 23c may be reused.

## 3. Pitfalls

- **Radial fits need many digits.** The coefficients are read off from 𝒪(ζe^{−t}) as t → 0⁺, against a main term of size e^{c/t}. Compute 𝒪 from its series at 100 or more digits, for t down to 0.005. Fit by Richardson extrapolation in t, and fit both exponentials at once where there are two (q = ±i, e^{iπ/3}).
- **The constants 𝔠 contain principal powers of complex numbers.** State the branch, and check it on d⁺₀ = i(3(2 + √3))^{−1/4} and d⁻₀ = (3(2 − √3))^{−1/4} (v215 Corollary 77) before going further.
- **Corollary 79 says a coefficient vanishes.** A fit that gives 10⁻⁸ is not evidence of 0 unless the fit of the neighbouring coefficients is accurate to well below that. Report the accuracy of the fit next to the value.
- **J = ⌊√n/2⌋ is part of the statements.** To reach n = 10⁵ you need β_j and α_j to j ≈ 160. Get them exactly from recipe (S) of v213, or by a new fit at about 2000 digits, and measure their accuracy as round 23c did.

## 4. What to test, in order of priority

**Priority 1: the recipes against the functions.**
- **q = ±i:** fit d^±_j for j ≤ 6 from 𝒪(±i·e^{−t}), and compare them with the values that recipe (R) of v215 gives (compute the recipe yourself from its description in the text).
- **q = ω:** the same for d_j (v216 Theorem 228, recipe (R₃)).
- **q = e^{iπ/3}:** the same for d^±_j (Theorem 229), **including Corollary 79:** is d⁺₀ = 0? Test the cancellation Σa′_kT_k = 0 (proved in Lean) and also the claim that the three constants 𝔠(ω, −iω^k) differ by the factors T_k only.
- **Off the real axis (σ ≠ 0):** test Theorems 227–229 at σ = ±1, ±3 against these coefficients.

**Priority 2: the circle and the remaining cut series.**
- **v217 Theorem 230 and Corollary 81:** the majorants |𝒪(q)| ≤ exp(π²/(180t) + …) and θ₄·𝒪 off the sectors. Test on a grid of the whole circle, including near q = ±1, ±i and the sixth roots, at t = 0.05 … 0.005. Lemma P267 is not in Lean; read it.
- **v219 Theorem 232 and Corollary 85 (b):** these need d^±_j at q = ±i, which round 23c did not have. With Priority 1 you have them; test against exact c(n), V₁(n).
- **v221 Theorem 234, Corollaries 87, 88, Observations M87, M88** (the sixth roots).
- **v224 Corollary 90 and Observations M90–M92** (𝒪(1/q), the second term, the exceptional pairs).
- **n up to 10⁵:** Theorems 231 (v218), 233 (v220) and 243 (v232). Round 23c reached n ≈ 33 000 (26 000 for OE). Round 23c also saw that the remainder of Theorem 243 has period 3 at moderate n (the third roots of unity). Does it give way to the q = ±i term at larger n, as the text expects?

**Priority 3: certificates and large orders.**
- **Rebuild:** Lemmas P269 (v218), P275 (v220) and P278 (v221). These are not in Lean. Use the method and branch-cut detector of round 23b.
- **v214 Observation M86 and Lemma P255:** the large-order relation of α_j, β_j at orders beyond 60.

## 5. Deliverables

- `psi_star/stress24b/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v24b.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v24b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v214.md` … `v221.md`, `v224.md`, `v232.md`, with the check notes at their tops;
- `docs/addendum-v213.md` (recipe (S), Theorem 226);
- `docs/lean-review.md`, the entries for v215 and v216 (what Lean proves and what it leaves to the recipes);
- `docs/psi-star-stress-test-v23c.md` (the round before, its data and its "Not tested");
- `docs/checking-pitfalls.md`.
