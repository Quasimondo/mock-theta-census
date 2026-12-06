# Stress test, round 15d: k = 2, the algebraic side — Observation M15, Theorem 113, Lemma 3.1, Theorem 110

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v15d.md`.

Scripts: `psi_star/stress15d/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v101` … `v108`, `v128`.

**Done:**
- Priority 1, with one shortfall: M15 reaches Q⁶⁰⁰ only for k = 2.
- Priority 2 in part: Theorem 110 (a), Kronecker's identity, Lemma P81 (read).

**Not done:**
- M15 at k = 3 beyond Q³⁰⁰ and at k = 4 beyond Q⁶⁰; my rule code costs too much there (about 9 minutes per component for k = 4 at Q¹⁰⁰).
- Theorem 110 (c); Priority 3 (the proofs of Theorems 112, 114, 115, 118, Lemma P88; the sources of v106).

## Summary

**Nothing is violated, and the readings found no gap.**

- **Observation M15 holds in all 76 identities**, each with my own rule:
  - **k = 2:** all 12 identities to Q⁶⁰⁰ (v105: Q³⁰⁰). This is the brief's target for k = 2.
  - **k = 3:** all 24 to Q³⁰⁰, the same order as v105. The brief asked for Q⁶⁰⁰; not reached.
  - **k = 4:** all 40 to Q⁶⁰ and, in a first run, all 40 at Q³⁰. v105 went to Q¹⁰⁰ and the brief asked for Q²⁰⁰; not reached.
  - The rule is my own implementation of v101 §1 for general k, with the factors φ_α, ψ_m: each monomial c·q^b·x^a contributes c·Q^{−b} and shifts the lattice index by −a.
  - φ_α (α ≤ 9) and ψ_m (m ≤ 5) were solved from their definitions in v105 §1 by linear algebra. φ₅, φ₇, ψ₂, ψ₄ equal the printed values.
  - The lattice values 2u_j come from Theorem 94 (b) (exact in round 15a) and the recurrence u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}.
  - The negative cone sums use Lemma P79's weights, with the normalisation Q^{Q(a)}N_a^−.
  - Control: a component paired with the cone of β − 2 fails.
- **Theorem 113 (i), (ii) and Corollary 9 hold exactly to q³⁰⁰** for k = 2, 3, all ℓ and all α (36 identities). A_α and B_α were computed from their definitions as q-series, and compared against the Hecke double sums and against ∓𝒩⁺ ∓ the Laurent polynomials.
- **Lemma 3.1 of Bringmann–Lovejoy–Rolen holds exactly** (both Bailey pairs, 234 identities, k = 2, 3, 4, all ℓ, n ≤ 12).
  - The form quoted in v105 §1 matches the source. arXiv:1603.01783, Lemma 3.1 (retrieved through a summarising fetch tool) gives α_n with the exponent −½(2k+1)ν² − ½(2k − (2ℓ − 1))ν, so p′ = 2k + 1 and β = 2k − 2ℓ + 1.
  - Its β_n are H_n(k, ℓ; 1; q)·χ_{n≠0} and H_n(k, ℓ; 0; q), with (1.1) using χ_{ℓ>r}, the convention I use.
- **Kronecker's identity** as quoted in v102 holds to 2·10⁻³⁰ at six random (Q, x, y) with |Q| < |x|, |y| < 1.
- **Theorem 110 (a)** holds to 8·10⁻³⁰ against the double sums of Lemma P80, at three Q and j = −3, −1, 0, 2. The residues of Φ_j at t = Q^{n+1} are Q^{jn}Q^{−n(n+1)}(Q)_n to 2·10⁻³¹.

## Table

| Item | Test | Label |
|---|---|---|
| M15, k = 2 | 12 identities to Q⁶⁰⁰ | **holds** |
| M15, k = 3 | 24 identities to Q³⁰⁰ | **holds** (not beyond v105's order) |
| M15, k = 4 | 40 identities to Q⁶⁰ | **holds** (below v105's Q¹⁰⁰) |
| Theorem 113, Corollary 9 | k = 2, 3, all α, to q³⁰⁰ | **holds** (exact) |
| Lemma 3.1 (BLR) | 234 exact identities; the form against the source | **holds** |
| Kronecker's identity | 6 random points | **holds** (2·10⁻³⁰) |
| Theorem 110 (a) | 3 Q × 4 j; residues | **holds** |
| Theorem 110 (c) | — | **could not test** |

## Readings

**Theorem 113 and Corollary 9 (v105 §1, with the added details D1–D4). Read line by line. Hold, given Lemma 3.1 and Bailey's lemma.**
- The limiting form of Bailey's lemma (ρ₂ → ∞) and the specialisation ρ₁ = q^{1+j}: D1's analytic continuation in ρ handles the vanishing factor, which is correct.
- The bases and the bijectivity of 𝒯₁, 𝒯₂ (D2) are right; my independent solution of the linear systems reproduces the printed φ, ψ.
- In (i) and (ii) the exponent bookkeeping (k + 1)n² − n + n(n−1)/2 − jn = pn²/2 − αn/2 checks.
- Corollary 9: the comparison of D with the cone, including the two diagonal families and the Laurent polynomials, is right.
- Lemma 3.1 itself is from the paper (its proof cites earlier work). I checked its statement exactly, not its proof.

**Lemmas P80, P81 and Theorem 110 (a) (v102). Read line by line. Hold, given Kronecker's identity.**
- P80 is Theorem 94 (b) in one line (u_k = ½Q^{−k}(Q)∞·[Σ_{a,B≥1} − Σ_{a,B≤0}]…).
- P81 takes the constant term of K·g on the circle, with K = −t(Q)∞²θ(t²)/θ(t)² from Kronecker at x = y = t. Both Laurent series converge on |t| = r. Correct.
- 110 (a): the residue of θ(t²)/θ(t)² at t = Qⁱ is −2Q^{−i²+i}/(Q)∞², by the quasi-periodicity of θ; confirmed numerically.
- Kronecker's identity is the classical form Σ_{m,n≥0} − Σ_{m,n<0} q^{mn}x^my^n = (q)∞²θ(xy)/(θ(x)θ(y)) with θ(x) = (x)∞(q/x)∞. I did not compare it with a printed source, only numerically, which the brief allows.

## Not tested

- M15: k = 3 to Q⁶⁰⁰ and k = 4 to Q²⁰⁰.
- Theorem 110 (c).
- Priority 3: the proofs of Theorems 112, 114, 115, 118 and Lemma P88; Schoeneberg's theorem and Serre's valence formula against their sources.
