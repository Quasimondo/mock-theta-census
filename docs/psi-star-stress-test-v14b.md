# Stress test, round 14b: the two halves at roots of unity (v97–v99)

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v14b.md`.

Scripts: `psi_star/stress14b/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v85` … `v99`. Reused, my own earlier code: the lattice sums of round 13c and the Gaussian binomials of round 13d.

**Done:** Priority 1, except Theorem 107.
**Not done:** Theorem 107; Priority 2 (the member y = q, v89–v92); Priority 3.

## Summary

**Nothing is violated, and no gap was found in the proofs read.**

- **(P) of v99 holds exactly to q¹²⁰** for k = 1, 2, 3, every ℓ, F₁ and F₃ (12 identities). It states that the positive cone sums equal q^{Q(a)}F₁(k, ℓ; q) and −q^{Q(a)}F₃(k, ℓ; q). This fixes my F₁ and F₃ (χ_i = [ℓ > i]) and the sign of F₃, which the paper does not give.
- **Corollary 6 holds for k = 2 and k = 3.** All 10 components (F₁ and F₃, every ℓ) were tested at ζ = −1, i, e(1/3), e(1/5) and e(2/7).
  - The radial limit of Q^{Q(a)}N_a^−(Q) agrees with −F₁(k, ℓ; ζ⁻¹), respectively +F₃(k, ℓ; ζ⁻¹), to 2.4·10⁻⁹ (relative).
  - The non-tangential limit (path at angle 0.6) agrees to 9.3·10⁻⁸.
  - The finite sums have modulus 0.4 to 30.
  - Pitfall: with a fixed range of heights the extrapolation fails at roots of order ≥ 5 and for k = 3 (errors up to 10⁻²). The expansion coefficients grow like (N²(2k+1))^m, so the heights must scale like 1/(N²(2k+1)); with that scaling everything converges.
- **Theorem 104 (k = 1) holds from both sides at the six x₀ of the brief:**
  - 10⁻¹² at x₀ = 0;
  - 10⁻⁹ … 3·10⁻⁹ at ½, ⅓;
  - 2·10⁻⁸ … 4·10⁻⁷ at 2/5, −3/7 and 5/8.

  This is not more digits than v97 at the last three points; double precision limits the lattice sum there.
- **Theorems 106, 109 hold to order 4 in s**, in six cases: k = 1 (F₁ at ζ = 1, −1, e(1/3); F₃ at i) and k = 2 (F₁ at −1; F₃ at e(1/3)).
  - Test: the residues r_m(s) = (v(s) − Σ_{d<m} c_d s^d)/s^m converge to the coefficients c_m of the formal series of ∓F_j at ζ⁻¹e^{s}, for m = 0 … 4.
  - The relative error halves with s in every case, as O(s) should.
  - One case loses precision: c₄ at e(1/3), smallest s.
  - The coefficients grow fast; for example, at ζ = −1, k = 1: −3, −15, −188.5, −3450.5, −84125.
- **Lemma P76 holds at ten roots of unity** (j = 0, 1): 2·10⁻¹⁴ at ζ = 1, 10⁻⁵ at e(3/8). Every error is within its extrapolation spread.

## Table

| Item | Test | Label |
|---|---|---|
| (P) of v99 | k = 1, 2, 3, all ℓ, F₁, F₃, exactly to q¹²⁰ | **holds** (exact) |
| Corollary 6, k = 2, 3 | 10 components × 5 roots × 2 paths | **holds** (2·10⁻⁹ radial, 9·10⁻⁸ non-tangential) |
| Theorem 104, k = 1 | 6 x₀, both sides, both paths | **holds** (10⁻¹² … 4·10⁻⁷; not beyond v97 at denominators ≥ 5) |
| Theorems 106, 109 | 6 cases, orders 0–4 | **holds** (O(s) convergence of every residue) |
| Theorem 107 | — | **could not test** (needs the lattice values of v86; not reached) |
| Lemma P76 | 10 roots, j = 0, 1 | **holds** |
| Priority 2 (Theorems 90–96) | — | **could not test** (not reached) |

## Readings

**Theorem 104 (v97 §3). Read line by line. Holds.**
- The induction on the denominator (R(0), translation, and S: x ↦ −1/x maps non-tangential approaches to non-tangential approaches) is correct.
- After translating x₀ into (0, 1), the case x₀ < 0 is never needed.
- (b), (c): the signs match my numerics, including −ζ⁻¹𝒢(−ζ⁻¹; ζ⁻¹) for P₃.
- It leans on Lemma P75 and on Lemma P74 (v), the decay of F; I did not re-read either.

**Theorem 106 (v98). Read the proof of (a) and Lemma P77's proof in outline. Holds.**
- The same induction with expansions in place of limits. The composition with φ(w) = −1/(x₀ + w) + 1/x₀ (analytic, φ′(0) > 0) keeps non-tangential sectors and turns expansions into expansions. Correct.
- Lemma P77: shifting the Mellin line past the poles of Γ(ρ/2) and Γ((ρ+1)/2) needs L*_ε to be entire with polynomial growth on vertical lines. That is Lemma P71 (v94), which I did not re-read.
- The proof of Theorem 106 (c), on the formal series at a root of unity, is the tail bound quoted in v98. I read it and it is consistent; my Cauchy-integral computation of the c_m uses the same truncation n < (M + 1)N.

**Theorem 109, Corollary 6 (v99). Read the proofs. Hold, given Theorem 108 (round 13c) and (P).**
- (P) is taken from the paper (Proposition 3.2). I verified it exactly here, including the sign for F₃.

**Lemmas P75, P77 against Lewis–Zagier.**
- The paper can be reached (arXiv math/0101270). I read only its first 100,000 characters, through a summarising fetch tool, not line by line.
- There (Introduction, Ch. I §1 (1.3), (1.8), Ch. II §4 (2.33)) the period function of a scalar Maass cusp form is bounded near 0 in wedges |arg z| < π − ε. It has an expansion ψ(z) ∼ Σ C*_m z^m, with ψ^{(m)}(0) proportional to m!/(2πi)^m·Γ(m + 2s)·L(m + s + ½), up to a factor depending on s. That is consistent with Lemma P77's k!·L_{k+1}(k + 1) at s = ½.
- The proof of the expansion (Ch. III §3) and the odd case (Ch. IV) lay beyond the part read.
- v97 and v98 prove P75 and P77 themselves for the vector-valued case, from Lemma P71. Lewis–Zagier serves only as the source of the statement, so I could not check the constant and sign conventions against the source.

## Not tested

- Theorem 107.
- Priority 2: Theorems 90–96 and Lemmas P65, P66, P69 (the member y = q).
- Priority 3: Corollary 5 (the L-values).
