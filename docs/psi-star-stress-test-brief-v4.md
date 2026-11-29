# Brief: stress test of the proofs, fourth round (v4): two Jacobi variables, the other side of the axis, the single sum, the partitions (addenda v34–v47)

29 Nov 2026. For a fresh session with access to this repository. Written by Claude Opus 5.5 at the request of Mario Klingemann, after addendum v47.

## 1. Where things stand

- **Rounds 1–3 are done.**
  - Briefs: `docs/psi-star-stress-test-brief-v1.md` to `-v3.md`.
  - Reports: `docs/psi-star-stress-test-v1.md` to `-v3.md`.
  - Scripts: `psi_star/stress/`, `stress2/`, `stress3/`.
  - Together they tested v2–v33 (with v27–v29 at low priority), and no claim was violated.

  Read the round 3 report first, for its format and its numerical notes.
- **New since round 3: addenda v34–v47.** In the consolidated document `docs/zfamily-theorems-v1.md` they are Parts 10–13, text unchanged; §0.0 and §0.2 there state the results in one notation.
  - **v34–v37 (Part 10).** The second variable y of 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ.
    - The exact formula for every y (Theorems Y, Y′, with lines off the origin: Lemma L, Proposition M of v35).
    - One frame on which S and T act (Theorem 26).
    - The inverse matrix (Theorem 27).
    - The fixed point y = −q^{1/2} with φ₀, φ₁ and their law (Theorem 28).
    - The cocycle of every g ∈ SL₂(ℤ) with C > 0 (Theorem 29, Lemma W2).
    - On Γ₀(2): Ω_g is a cocycle and Λ_g is multiplicative (Theorem 30, via Lemma C and Lemma U of v31).
  - **v38–v41 (Part 11).** The other side of the real axis.
    - Proposition X: below the axis the law has one solution, proved.
    - That solution is a false theta pair (numerical), and similarly for ψ₀, ψ₁.
    - The level-60 S-matrix.
    - The sign twist at the fixed point: E² = 1 with trace 0 on both sides; Proposition H, Proposition G′, Theorem 31.
  - **v42 (Part 12).** Theorem 32, the single-sum formula for the whole family; the classical points; Ramanujan's identity of page 27.
  - **v43–v45 (Part 13).** Proposition J (the odd-even partition function as one state integral near q = 1), and the formal derivation of OE(n) = M(n) + (−1)ⁿ·W(n) with exact coefficients. These are derivations without error bounds; the target there is the numerics and the algebra, not a proof.
  - **v46, v47 (Part 13).** Readings of Andrews (1984) and Folsom–Males–Rolen–Storzer, with two testable additions: Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P (proved in the literature), and the second conjecture of v47 §3. That conjecture says the theta-weighted sums c(n) = Σ_j (−1)ʲ·OE(n − j²) equal C(n) + (−1)ⁿ·V₁(n) + (smaller), and −2·p(n) = C(n) + (smaller), with C(n) the contribution of q = −1.
- **The independent checks so far** are spot checks (the notes at the top of v34–v47, scripts `psi_star/v34/check_v34_36.py`, `v35/check_v35_coeffs.py`, `v37/check_v37.py`, `v38/check_v38.py`, `v39/check_v39.py`, `v43/check_v40_43.py`, `v44/check_v44.py`, `v45/check_v45.py`, `v47/check_v46_47.py`). From v37 on they test a few central claims at a few points each, by agreement with the author. Large parts of v34–v47 have therefore been read by the checker but never recomputed. This round is the first adversarial test of them.

## 2. Rules

The same as rounds 1–3 (`docs/psi-star-stress-test-brief-v1.md` §2):
- Write your own code. Do not use the addendum scripts or the `check_*.py` scripts, except to compare at the end.
- Be adversarial: edges and corners first, then the stated domain, then beyond it.
- Give an explicit constant wherever a proof says "uniformly", "bounded" or "for small".
- Reproduce a violation with a second method and at higher precision before reporting it.
- Do not edit the addenda or the consolidated documents.
- Use the labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.
- Work on a branch `stress-test-v4`.

Test the algebraic and series statements exactly (sympy, or integer and rational arithmetic) wherever possible.

## 3. Numerical pitfalls (from the checks of v34–v47)

- **Fractional powers are not principal powers.** q^α = e^{2πixα}, p^α = e^{−πiα/x}, r = e^{πiτ}. A principal power gives wrong signs in ν, δ_y, λ and k.
- **Φ_b below the axis.** The product formula needs |q| < 1. For Im x < 0, use Φ_b = Φ_{1/b}, the product at x̂ = 1/x with b̂ = 1/b, and keep the kernel with the original b. v38 itself uses unitarity at the conjugate modulus, a different route; agreement of the two routes is a test in itself.
- **Lines off the origin (v35).** Choose the line by heights h(s) = Im(s·e^{iδ}): it must pass above the kernel pole s_{k−1} and the pole −c_b of 1/Φ_b, and below s_k. Inside the sector Σ(x) no such line exists for k = 0. Test that the sector is exactly where the search fails, not just that the formula holds outside.
- **Moduli near the axis.** Words for g with large C pass through moduli with Im ≈ 10⁻³ or less. At such points double precision fails (round 3: a 3·10⁻³ "failure" was a precision artefact and held to 9·10⁻²⁹ at 30 digits), and the product formula converges slowly at 20 digits. Use multiple precision there, or choose points whose words stay away from the axis.
- **Cancellation in G(±i; q) and 𝒪(−q) near q = 1.** These are O(1), but the terms reach e^{π²/(20ε)}. At ε = 1/120 about 26 digits cancel, so use 130 digits or more.
- **Python complex numbers.** Do not use a Python `1j` raised to a large power inside a multiple-precision sum. `1j**m` in double precision carries errors of 10⁻¹⁶, which that cancellation amplifies to O(1). Use the multiple-precision complex unit.
- **Large reflected integrands.** As in round 3: at Re a ≥ 1, the reflected integrals at −ā reach 10⁹; reduce Re a first.

## 4. What to test, in order of priority

**Priority 1: the cruxes of Parts 10 and 11.**

- **Y′ [v35 §1: Lemma L, Proposition M, Theorem Y′].**
  - Theorem Y′ for k = 0 on a dense set of κ outside the sector Σ(x) = −(x + 1)/2 + cone(i·b, −1, −x), approaching its boundary from outside.
  - The tails k = 1, 2, 3 and k = −1, −2 inside and outside the sector.
  - The claim that inside the sector there is no admissible line for k = 0, for every δ: test the cone condition itself.
  - The meromorphic continuation in (a, κ, x) with poles only at y = q, q², …: approach those points, and check the residues against the series.
- **26/27 [v34 §2, v35 §3: Theorems 26, 27].**
  - The S-law K·𝐉(S·P)·R·𝐒_y = Δ_y·𝐉(P) on all of the (a, κ, x) domain, including κ near the sector and |x| large or small.
  - The group relations S² ↦ (1/z, q/y) and (ST)³, exactly on the variables, and numerically on the frames.
  - Theorem 27, W(Q)⁻¹ = 𝐀_lat(Q)·conj W(Q′):
    - at y = −q (where v34 had the reflected point on the boundary);
    - near the poles y = qᵏ;
    - with Re x < 0;
    - and the exponent identity of its proof symbolically.
- **28 [v36: Theorem 28].**
  - The law of φ₀, φ₁ with both forms of N: kernel integrals and Mordell integrals.
  - The matrix identity D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮, exactly.
  - Near the real axis, where N is large.
- **W2/29 [v37 §1–§2: Lemma W2, Theorem 29].**
  - Lemma W2 exactly, for all g with C up to a few hundred and several (A, B) per (C, D): the word with ceilings reproduces g, n_j ≥ 1 inside, and the positivity of every partial form on the whole ray x > −D/C.
  - Theorem 29 (i) along words of length ≥ 4 at generic κ, at multiple precision where the word nears the axis.
  - The statement for y = −q, Ω_ĝ = Ω_γ·M with the rational matrix M, and the isolated real zeros of det Ω_ĝ.
- **C/30 [v37 §4: Lemma C, Theorem 30].**
  - Lemma C (lattice covariance of Ω_g) on its own.
  - Theorem 30 (i), (ii) on many pairs (g₁, g₂) in Γ₀(2), especially pairs whose product word is not the concatenation, on both sides of the axis.
  - Then the hidden step: the product Y of the proof equals 1, and the hypotheses of Lemma U hold for it.
- **X [v38 §1–§4: Proposition X, the false theta pair, the level].**
  - Proposition X: uniqueness below the axis. Construct a candidate homogeneous solution and confirm that it is forced to vanish, as the 𝒮² = 1 argument says.
  - The identification G = (½R^{1/120}A(−R), −½R^{49/120}B(−R)) at many τ in the lower half-plane: near the real axis, near 0, and |τ| large. Do this with your own A, B from their definitions (v38 §2), and your own continuation of N.
  - The same for ψ₀, ψ₁ (−½A(Q²), −½Q·B(Q²)), and the level-60 S-matrix.
  - If the identification holds everywhere you test, say so. It is the claim most worth proving, so any deviation pattern is valuable.
- **H [v39–v41: E² = 1, Proposition H, Proposition G′, Theorem 31].**
  - trace E = 0 and det E = −1 on both sides, densely, including near the axis.
  - Proposition H's solvability condition below the axis (stated as verified, not proved): test it hard.
  - The homogeneous solutions D₊ above the axis and V below.
  - Theorem 31 and the Casoratian A₁A₃ + A₂B₁ = 2 exactly to high order.
  - The two scalar laws of Proposition G′, with λ₊λ₊′ = +1 and λ₋λ₋′ = −1.
  - Whether the power-series solutions below the axis (v39 §4) really are non-unique: find two distinct ones.

**Priority 2: Part 12, and the rest of Parts 10–11.**

- **Theorem 32 [v42 §1].**
  - Exactly as a series identity in several variables, including |y| > 1.
  - The bilateral theta identity of §2.
  - The classical points of §3, exactly to high order.
  - The identification with Ramanujan's identity of page 27 as stated by Dixit–Kumar: compare with their eq. (1.1) if you can read it, otherwise report "could not test".
- **v35 §2 (the fixed point) and §4 (what changes in v34).**
- **v40:**
  - the series σ to high order;
  - the claim that it is not an eta quotient;
  - any identification you can find. Reporting one would be a finding, not a violation.

**Priority 3: Part 13 (derivations; test the algebra and the numerics, not a proof).**

- **Proposition J [v43 §1]:** proved; test it at u_k = b/2 + k/(2b), k = 0..3, near q = 1, with the exponentially small error explicit.
- **The exact coefficients of v45 §0:**
  - recompute them independently to order 14 or more, by another method than `formal.py`;
  - check the claimed field pattern (ℚ, √5ℚ, resp. i√3ℚ alternating) and the divergence rates.
- **The counts:**
  - OE(n) − M(n) = (−1)ⁿ·W(n) at n up to 10⁴ or more, with as many coefficients as needed;
  - the size and sign of the remainder against log|remainder|/√n (v45);
  - the radial growth at other roots of unity (v44 §0 item 4).

  If you can find the contribution of q = e^{2πi/3}, say so; it is the expected next term.
- **The second conjecture [v47 §3]:**
  - Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P exactly to high order.
  - −2·p(n) = C(n) + (smaller), and c(n) = C(n) + (−1)ⁿ·V₁(n) + (smaller), at n up to 10⁴ or more, with C(n) from your own coefficients β_k.
  - The size of the remainder, and whether it matches the next root of unity.
  - That V₁(n) satisfies the main term of Folsom–Males–Rolen–Storzer, Theorem 1.3, at the level of its error term.
  - The claimed reproduction of their constants γ^± (Theorem 1.2 (3)) by the formal expansion of v47 (`gen.py`), by another method.
  - Since θ₄·𝒪 has no dominant smooth term, this conjecture is the cleaner test of the volume oscillation; give it the same care as OE(n).

## 5. Deliverables

- `psi_star/stress4/`: one script per block (Y′, 26/27, 28, W2/29, C/30, X, H, P2, P3), with fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v4.md`, in the same format as rounds 1–3:
  - summary;
  - tables with id / where / domain / samples / worst ratio / verdict;
  - findings ordered by how much depends on them;
  - not tested.
- If a claim of Priority 1 is violated, stop and report before going on.

## 6. Context

- `docs/zfamily-theorems-v1.md`:
  - §0.0 in brief;
  - §0.2 the statements, including Parts 10–13;
  - §0.6 item 7, the cruxes named by the checker;
  - Parts 10–13, the text.
- `docs/related-dual-false-theta.md`: the literature around Part 11 (Jagadale; Costin–Dunne–Saraeb; Cheng et al.) and its status.
- `docs/odd-even-partitions-note-v2.md`: the standalone account of Part 13.
- `docs/psi-star-handoff.md`: the running project state.
