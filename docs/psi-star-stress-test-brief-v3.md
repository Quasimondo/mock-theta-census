# Brief: stress test of the proofs, third round (v3): the matrix chapter, addenda v30–v33

28 Nov 2026. For a fresh session with access to this repository. Written by Claude Opus 5.5 at the request of Mario Klingemann and Claude Fable 5.2, after addendum v33.

## 1. Where things stand

- **Rounds 1 and 2 are done.** Briefs: `docs/psi-star-stress-test-brief-v1.md`, `-v2.md`. Reports: `docs/psi-star-stress-test-v1.md`, `-v2.md`. Scripts: `psi_star/stress/`, `psi_star/stress2/`. Between them they tested addenda v2–v26, and no claim was violated. The findings of round 2 were taken up in v27. Read the round 2 report first, for its format and its *Numerical notes*.
- **New since round 2: addenda v27–v33.** None has been stress-tested.
  - v27: corrections after round 2.
  - v28: f\* and ψ\* are not mock modular (Theorem 19); one-sided Nahm sums (Proposition N).
  - v29: Casoratians of the trivial series; the dual Casoratian.
  - **v30–v33, the matrix chapter, the subject of this round:**
    - **v30.** The six state integrals form a matrix 𝐒(a, x) = 𝐉̃⁻¹·Δ·𝐉 (Theorem 20). 𝐒 continues to x ∈ ℂ \ (−∞, 0] (Proposition E). The q-frame 𝐉 transforms under T and γ = (1 0; 2 1) with a cocycle Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′) (Theorem 21). For |q| > 1, the block is given by series and the trivial row is not (Proposition Q). (R3), (R4) are proved from Ramanujan's last letter.
    - **v31.** The reflected matrix 𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄) and the dual shift 𝐒(a + 1) = 𝐂·𝐒(a). A uniqueness lemma for |q| > 1 (Lemmas U0, U). From these, Theorem 22: Ω_γ continues across (−½, 0). Also Proposition U.
    - **v32.** Theorem 23: Ω_γ = 𝐒(a, x+1)⁻¹·𝐒ᶜ(a′, x′−1), one formula on ℂ \ (−∞, −½], x = 0 included. It came from a gap that the independent check of v31 found: the gluing of v31 missed x = 0.
    - **v33.**
      - Theorem 24: Ω_g for every g ∈ Γ₀(2), by a Euclid word (Lemmas Σ, W), holomorphic on cx + d ∉ (−∞, 0].
      - Theorem 25: the natural boundary, by a monodromy-trace argument (Lemma B).
      - Proposition T: the perturbative series transforms by the Taylor series of Ω_γ at 0.
- **The independent checks so far** are the notes at the top of v30–v33 and the scripts `psi_star/v30/check_v30.py`, `v31/check_v31*.py`, `v32/check_v32.py`, `v33/check_v33*.py`. They test the final statements at a handful of points each. They did not test the intermediate steps on their full domains, and they did not try to break anything. That is this round's job.
- **Fable names the cruxes:** Lemma U (v31), Theorem 23 (v32), Lemma W and Lemma B (v33). Everything else in the chapter either rests on these or was checked to 10⁻²⁰ or better at several points.
- **Consolidated document.** v30–v33 are now Part 9 of `docs/zfamily-theorems-v1.md`, with the text unchanged. Cite by addendum and section, e.g. "[v31 §3]", as in rounds 1 and 2.

## 2. Rules

The same as rounds 1 and 2 (`docs/psi-star-stress-test-brief-v1.md` §2):
- Write your own code. Do not use `common.py`, `fad.py`, `frames.py`, `smat.py`, `cocy.py`, `words.py`, or the `check_*.py` scripts, except to compare at the end.
- Be adversarial: edges and corners first, then the stated domain, then beyond it.
- Give an explicit constant wherever a proof says "uniformly", "bounded" or "for small".
- Reproduce a violation with a second method and at higher precision before reporting it.
- Do not edit the addenda or the consolidated documents.
- Use the same labels: **holds** (with how close), **holds, different constant**, **violated**, **could not test**.
- Work on a branch `stress-test-v3`.

Several of the cruxes are algebraic or exact, so where possible test them symbolically (sympy) or in exact integer or rational arithmetic, not only numerically.

## 3. Numerical pitfalls (from the independent checks of v30–v33)

- **Fractional powers are not principal powers.** q^α = e^{2πixα} and p^α = e^{−πiα/x}. A principal power of q gives wrong signs in P, δ and λ. The first run of the v30 check failed for exactly this reason: the sign of the p^{1/24} exponent.
- **Φ_b for Im x < 0.** The product formula needs |q| < 1. For Im x < 0, use Φ_b = Φ_{1/b}, that is the product at x̂ = 1/x with b̂ = 1/b. Keep the kernel 1/(1 + e^{2πy/b}) with the original b.
- **The line.** e^{−iδ}·ℝ with δ = (90° − |arg b|)/2 is admissible on the whole cut plane (v30, Lemma E). Products of several hundred factors overflow in double precision; sum logarithms instead.
- **Moduli near the real axis.** The Euclid word for g = (17 5; 44 13) at x = 0.3 + 0.25i passes through the modulus −0.6144 + 0.0003i. Double-precision quadrature fails there: the v33 check got 3·10⁻³ instead of 10⁻¹¹. Choose points whose words stay away from the axis, or use multiple precision.
- **Large integrands at the reflected argument.** 𝐒ᶜ(a, x) involves the integrals at −ā. At Re a ≥ 1 and Im x < 0 the entries reach 10⁹ (e.g. a = 1.25 + 0.1i, x = −0.3 − 0.2i). Direct checks of V(a + 1) = 1 (proof of Theorem 22 (i)) then lose about nine digits even at 22-digit precision. Reduce Re a to [0, 1) with the dual shift first, as `c1_continuation.py` does, or work at 40 digits and more.
- **Near x = 0.** Ω⁽¹⁾ = 𝐒(a, x)⁻¹𝐒(a′, x′) and Ω⁽²⁾ = 𝐒ᶜ(a, x)⁻¹𝐒ᶜ(a′, x′) need state integrals at small moduli. Below |x| ≈ 0.07 they lose all accuracy in double precision. Use Ω⁽³⁾ of Theorem 23 there.
- **Mean-value checks.** A circle used for Cauchy's formula must not reach the cut (−∞, −½]. If it is evaluated with Ω⁽¹⁾ or Ω⁽²⁾, it must also stay away from 0.
- **Real x.** On the real axis the product formula does not converge. Use Faddeev's integral, or reach the real point by a mean value over a circle, never by one-sided limits alone. One-sided distances only halve with ε, so they confirm a value to O(ε) at best.

## 4. What to test, in order of priority

**Priority 1: the four cruxes.**

- **U [v31 §3, §4: Lemmas U0, U, Theorem 22 (i)].**
  - The reduction of A(z)·𝐕(zq) = 𝐕(z)·A(z) to the two scalar equations, symbolically, entry by entry. Then the coefficient recursions, the case n = 0, and the conclusion V = g₀·1.
  - The row equation: elimination to L·v₁ = 1 − g₀, and Lemma U0 applied with c = 1 − g₀.
  - Every factor the recursions divide by must be non-zero for all |q| > 1. Find any q with |q| > 1 at which one vanishes.
  - The divergence step: growth like |q|^{m²/2} or |q|^{n²}, including |q| → 1⁺ and q near the negative real axis.
  - The application in Theorem 22 (i). Check each hypothesis of Lemma U for 𝐕(a) = 𝐒ᶜ(a, x)⁻¹·𝐑(a′, x′)·𝐒(a, x):
    - the block form [1, ∗; 0, ∗];
    - entire in a, which needs det 𝐒 ≠ 0 everywhere;
    - period 1;
    - the commutation with 𝐀(z).
  - The supporting identities:
    - 𝐒ᶜ(a + x) = 𝐒ᶜ(a)·𝐀(z) for Im x < 0;
    - the dual shift 𝐒(a + 1) = 𝐂·𝐒(a) on both half-planes;
    - 𝐂ᶜ(a, x) = conj 𝐂(−ā − 1, −x̄)⁻¹;
    - (a + 1)′ = a′ + 1 − 2x′;
    - the claim that 𝐂 and 𝐂ᶜ depend only on p and T, and that p, T are the same at (a, x) and at (a′, x′).
  - The counterexample 𝐕 ≠ 1 for |q| < 1, and Proposition U.
- **T23 [v32 §1, Theorem 23].**
  - The word γ = T·S·T²·S·T, and that each frame relation (Theorem 20 at x + 1, Proposition 1 at x′ − 1) is applied at a point where it holds.
  - 𝐉̃(−a′; x′ − 1) = E·𝐉̃(a; x + 1) numerically.
  - The branch identity √(x′ − 1)/√(x + 1) = i·(1 + 2x)^{−1/2} with principal roots, densely on the upper half-plane: near the negative real axis, near −½ and −1, and for |x| large.
  - The factor i·d = λ, and the domain computation (where x + 1 ∈ (−∞, 0] and x′ − 1 ∈ [0, ∞)).
  - Ω⁽³⁾ against the series above the axis, and against Ω⁽¹⁾ and Ω⁽²⁾ where those are accurate. Do this near the boundary: approaching (−∞, −½] from both sides, near −1, near −½, and |x| large.
  - Holomorphy at 0 in more than one way:
    - mean value;
    - vanishing negative Fourier modes on several circles;
    - the growth of the Taylor coefficients at 0, whose radius of convergence should be ½, the distance to the cut.
- **W [v33 §1, §2: Lemmas Σ, W, Theorem 24].**
  - Lemma W exactly, over all g ∈ Γ₀(2) with c up to a few hundred, several representatives for (a, b) per (c, d), and negative d.
    - The word reproduces g, terminates, and every stated inequality holds.
    - The positivity chain holds at x → (−d/c)⁺, at large x, and at random rationals.
    - At every level of the *iterated* word, the actual moduli satisfy ξ > 0 and ξ′ < 0. Compute them by acting with the matrices, not from the closed formulas. This is what Theorem 24 (ii) needs.
  - Lemma Σ, including the factor E^m and the move 𝐁(x̃ + 2) = E·𝐁(x̃).
  - The reflection (iii) for c < 0.
  - Theorem 24 (i) for words of length three or more, at multiple precision where the word approaches the axis.
  - Not proved in v33 (open item 2): whether Λ_g is multiplicative, Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P). Test it numerically on pairs with c > 0. Λ is elementary, so this is cheap.
- **B [v33 §3: Lemma B, Theorem 25].**
  - tr 𝒜(z) is constant at every x₀ = −h/k with k up to 10 or so: symbolically in z, with q₀ a primitive root. Also the degree bound ≤ k/2 used in the proof.
  - tr 𝒞 is a polynomial of degree h in T with leading coefficient (−1)^h·p^{h(h+1)}, for h up to 8. Check the order of the factors: B(a − h) = C_b(a − h)⁻¹⋯C_b(a − 1)⁻¹·B(a).
  - At x₀ = +h/k both traces agree, the consistency the lemma's remark claims.
  - The deduction of Theorem 25 (i)–(iii):
    - the identity-theorem step;
    - invertibility of the lower block at real x₀ < 0 via det 𝐒;
    - in (ii), the change of variables x₁ → x₁′ > ½;
    - in (iii), the formula Ω₋₁ = 𝐒(a, x)⁻¹·𝐒ᶜ(−a, x) and its relation 𝐉(−a) = Λ·𝐉(a)·Ω₋₁.
  - Numerically, that Ω_γ really jumps across (−∞, −½): the size of the jump as a function of x₁, and whether it tends to 0 anywhere. The theorem is about continuation jointly in a. For fixed a it allows continuation. Report if you find a value of a at which the jump vanishes.

**Priority 2: the rest of the chapter.**

- **v30.**
  - Lemma E and Proposition E: the bounds on the line with explicit constants, as |arg b| → 90° and on compact sets near the negative real axis.
  - Theorem 20 and the det formula at |q| near 1 and arg x near 0° and 180°.
  - Theorem 21 (T) and (γ), and the check E₂² = −1.
  - Proposition Q (i)–(iii): the block as series in q⁻¹, p⁻², and no Laurent solution of L·y = 1.
  - (R3), (R4) from (A0), (A1). (A0) and (A1) were compared with Andrews–Garvan (2.13)–(2.21) in the v30 check note.
- **v31.** Proposition 1 off the sampled points, Proposition 2's domain, Proposition U.
- **v33.**
  - Proposition T at higher order, at several a, and as z → ½, where c_k has its pole.
  - The exact c_k(z) as rational functions.
  - The relations E₂⁴ = 1 and E₂²T = TE₂² as a presentation of Γ₀(2) (marked "from memory").

**Priority 3: v27–v29.**

- v27: check that each correction says what round 2 asked for.
- v28: Theorem 19 (growth at the cusp, not mock modular) and Proposition N (the Nahm double sums), beyond the sampled rays.
- v29: the Casoratian identities, the dual Casoratian K(a) + K(a + 1) = −I(a/b), and the reduction of f₁ψ₀ − f₀ψ₁.

## 5. Deliverables

- `psi_star/stress3/`: one script per block (U, T23, W, B, P2, P3), with fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v3.md`, in the same format as rounds 1 and 2:
  - summary;
  - tables with id / where / domain / samples / worst ratio / verdict;
  - findings ordered by how much depends on them;
  - not tested.
- If a claim of Priority 1 is violated, stop and report before going on to the lower priorities.

## 6. Context

- `docs/psi-star-handoff.md` is the project state for a fresh session. README item "The 3 × 3 matrix" summarises the chapter.
- Part 9 of `docs/zfamily-theorems-v1.md` has the four addenda in reading order. The addenda themselves have the numerical tables (v30 §7, v31 §6, v32 §2, v33 §5) and the independent check notes at the top.
