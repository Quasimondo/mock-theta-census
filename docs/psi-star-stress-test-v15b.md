# Stress test, round 15b: k = 2, the analytic side — Theorem 121, Lemmas P91, P92, Corollary 10

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v15b.md`. This session also ran rounds 13, 14 and 15a.

Scripts: `psi_star/stress15b/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v108` … `v127`.

**Done:** most of Priority 1: Theorem 121 and Lemma P91 at two points, Lemma P92 (i) and (ii), and the reading of Corollary 10.
**Not done:**
- In Priority 1: the two points with arg x < 2°, the correction formula (C₂) of v110 §0 item 5, Lemma P92 (iii) and (iv), Lemma P93, and the equivalence of (★) with the integral relation.
- Priorities 2 and 3.
- No constants are used as bounds in what was tested, so there is no `constants.md`.

## Summary

**Nothing is violated, and the readings found no gap.**

- **The three solutions of k = 1 off the lattice.** I built them independently as 𝒰_{μ_k} with μ = −Q^{1/2}, Q^{1/2}, −1 (Theorem 92 of v90, tested in round 15a), from the definitions of K, R_μ, K₁ in v89.
  - They satisfy the equation of Lemma P91 (i) to 10⁻²¹ at 20 digits.
  - They take the lattice values u_j to 10⁻²¹ (Lemma P91 (iii)), for j = −3 … 3 at two x. The u_j come from the double sums of Theorem 94 (b), so two independent constructions agree.
- **Theorem 121 holds at two points**, x = 0.6·e^{i·53°} and 0.5·e^{i·30°}, for all three k:
  - relative residuals 7·10⁻²¹ to 2·10⁻¹⁷ at 20 digits;
  - 24 to 69 residues in 𝒞_k, each by a circle integral;
  - the correction is not small: |𝒞_k|/|ℛ| = 0.06, 1.02, 0.09 at the first point and 0.62, 1.31, 0.70 at the second.

  This confirms v110's conclusion that no choice of solution removes the correction.
- **Lemma P92 (i), (ii)** hold to 10⁻⁴⁰ at three x.
- **Points with arg x < 2° could not be tested.** On Γ(δ₁, δ₂) the decay rate is about (π/2)·tan(arg x / 2) ≈ 0.014 at 1°, so the integral needs R ≈ 1000, the same obstruction as in round 14a. Unlike Theorem 120, Theorem 121 cannot be moved to the V-shaped contours, because the poles of G_k lie on the shifted lattice outside the cone.

## Table

| Item | Test | Label |
|---|---|---|
| Lemma P91 (i), (iii) | 2 x × 3 k; lattice j = −3 … 3 | **holds** (10⁻²¹) |
| Theorem 121 | 2 x × 3 k, Γ(δ₁, δ₂) | **holds** (10⁻¹⁷ or better) |
| Theorem 121 at arg x < 2° | — | **could not test** (decay rate 0.014) |
| (C₂) of v110 §0 item 5 | — | **could not test** (not reached) |
| Lemma P92 (i), (ii) | 15 cases | **holds** (10⁻⁴⁰) |
| Lemma P92 (iii), (iv), Lemma P93 | — | **could not test** (not reached) |
| Corollary 10 | reading | **holds** |

## Readings

**Theorem 121 with Lemma P91 (v110 §2). Read P91 line by line; Theorem 121's proof in outline. Holds.**
- P91: z(y + i/b) = z(y) and z(y + ib) = z(y)/Q turn Theorem 87 (a) into (i). The location of the poles in (ii) follows from v86's pole sets. The growth bound (iv) follows from the recurrences a_{j+2} ≤ 1 + a_j + a_{j+1}, so a_j ≤ (C₀ + 1)·3^{|j|}. Correct.
- Theorem 121 follows the argument of Theorem 120. The additional poles of F·G_k in the cone are c_b + ω_k + Λ₊, because the coordinates of ω_k are 0 or ½. Absolute convergence holds because |u_{−m}| ≤ C·3^m against Gaussian decay.
- It leans on Theorem 87 of v86, which I did not re-read. The equation and lattice values were verified directly.

**Corollary 10 (v112). Read line by line. Holds; the hypotheses hold as v112 says.**
- The injectivity of P: PΔ = 0 gives Δ(−1/z) = zW₂Δ(z) and hence Δ = −W₂²Δ.
- It needs only that z ↦ −1/z maps the upper half-plane to itself and that W₂² = 1 (Theorem 108 (c), tested in round 13c).
- The use of Theorem 119 (W₂m(−1/z) = m(z)W₁) is direct.
- Lemma P70 of v93 (read; three lines, correct) is the case N² = 1 of the same argument, with N = −W₂.
- No growth condition and no expansion is used, so the audit's conclusion stands.

**Lemma P92 (v111). Read (i), (ii).** (i) is the q-difference relation of ω. (ii) is its Wronskian at the two lattice points. Both are confirmed numerically.

## Not tested

- Priority 1: Theorem 121 at arg x < 2°; (C₂); Lemma P92 (iii), (iv); Lemma P93; the equivalence of (★).
- Priority 2: Lemmas P94–P98, P100 as exact series; the functional equations of v117.
- Priority 3: Observations M19–M25; Theorem 120 on Γ(¼, ¼) at arg x = 1°.
