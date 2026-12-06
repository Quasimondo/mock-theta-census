# Stress test, round 15e: Lemma P105 and Proposition Q (iv) (v129); Theorem 69 (b) (v130)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v15e.md`.

Scripts: `psi_star/stress15e/` (README, complete output in `run_log.txt`). Own code: nothing from the folders the brief excludes.

**Done:** Priority 1 in full; Theorem 69 (b) from Priority 2.
**Not done:** the rest of Priority 2 (Theorem 33 and Lemma P5 (ii) near the negative axis, 𝔱 on the radius) and Priority 3.

## Summary

**Nothing is violated, and the readings found no gap.**

- **The product formula of Φ_b holds on both sides of the real axis.** At six random x (three with Im x > 0, three with Im x < 0, where the formula at 1/b is used) it agrees with Faddeev's integral ∫_{ℝ+iδ} e^{−2izw}/(4 sinh(wb) sinh(w/b)) dw/w to 10⁻³⁰ or better.
- **The functional equation** Φ_b(y − ib/2) = (1 + e^{2πby})·Φ_b(y + ib/2), the key step of v129, holds to 4·10⁻³⁰ at the six x below, in 12 cases.
- **Lemma P105 holds at six x**, by a small circle against the formula, for k = −4 … 4:
  - near the axis from above: x = 0.7 + 0.02i and −1.3 + 0.03i (|q| = 0.88, 0.83);
  - near the axis from below: x = 0.6 − 0.02i and −0.9 − 0.04i (|q| = 1.13, 1.29);
  - with |x| > 3: x = 3.5 + 1.2i and −3.2 − 0.8i (|q| = 5·10⁻⁴ and 152).

  At 60 digits the relative differences are 10⁻⁵⁹ or better, except 2·10⁻³³ at x = 3.5 + 1.2i, where the residues are as small as 10⁻⁴⁰. The nearest pole or zero of Φ_b to any y_k is 0.10 to 0.28 away, so the poles are simple, as the lemma says.
  - Pitfall: at x = 3.5 + 1.2i the residues fall to 10⁻⁴⁰. At 30 digits the circle integral loses them; the outer residues were off by up to 10⁵ (relative). At 60 digits they agree to 10⁻³⁰. So the 60-digit run is the second method that removes the apparent discrepancy.
- **Proposition Q (iv):** |(−q; q)_k|/|q|^{k(k+1)/2} converges to |λ| = |Π(1 + q^{−j})|. At x = 0.5 − 0.15i it is 0.672273032, v129's value; at x = −1.1 − 0.05i it is 1.2094. So both families of residues grow like a Gaussian.
- **Theorem 69 (b) holds to five orders.** W(−e^{−ε}) was computed from its definition (s₀ plus (−R; R²)∞𝔪(−R), from v71). The residues r_K(ε) = (T − Σ_{k<K} b_kε^k)/ε^K converge to b_K for K = 1 … 5, and the error halves with ε, as O(ε) should.
  - At ε = 0.0125 the differences are 1.6·10⁻³, 9.3·10⁻⁴, 8.5·10⁻⁴, 1.0·10⁻³, 1.6·10⁻³. Each is about b_{K+1}·ε; for K = 5, b₆ε = 0.0016.
  - b₁ … b₃ are v74's closed forms, b₄ is round 12b's closed form, and b₅ = −0.084343 is from v74.

## Table

| Item | Test | Label |
|---|---|---|
| Φ_b product formula, both sides | 6 random points against Faddeev's integral | **holds** (10⁻³⁰) |
| functional equation (v129 §1) | 12 cases | **holds** (4·10⁻³⁰) |
| Lemma P105 | 6 x × 9 k, circle vs formula | **holds** (10⁻⁵⁹, 2·10⁻³³ at \|x\| > 3; 60 digits) |
| Proposition Q (iv) | growth at two x | **holds** |
| Theorem 69 (b) | r_K → b_K, K = 1 … 5 | **holds** (O(ε)) |
| Theorem 33 near the negative axis; Lemma P5 (ii); 𝔱 | — | **could not test** (not reached) |

## Readings

**Lemma P105 and Proposition Q (iv) (v129). Read line by line. Hold, given the product formula of Φ_b on both sides (verified above).**
- The functional equation follows from the two product formulas by the shift y ↦ y + ib. I checked both cases: the factor (1 + q^{1/2}E) comes out of the numerator above the axis and out of the denominator below it.
- The values at the poles follow by iteration: Φ_b(y_{k−1}) = (1 + q^k)·Φ_b(y_k), and for negative k the product over j of (1 + q^{−j}) gives q^{m(m+1)/2}/(2(−q; q)_m).
- The poles are simple and Φ_b is finite and nonzero there: a coincidence of a kernel pole with a pole or zero of Φ_b would force x(k − m) = n + ½ or x(k + m + 1) = −(n + ½), so x would be real. Correct.
- The residue formula, including e^{−πiy_k²} = e^{πix/4}·q^{k(k+1)/2}, is right.
- Proposition Q (iv): (−q; q)_k = q^{k(k+1)/2}·Π(1 + q^{−j}) for |q| > 1 gives the Gaussian growth exactly. Correct.

**Theorem 69 (b) (v130 §2).** Read line by line in round 14d. Step 2, the Laplace expansion with remainder, is correct. Steps 1, 3 and 4 lean on Theorem 68 of v74, which I did not re-read; the numerics confirm the conclusion to five orders.

## Dropped

- **Theorem 33** at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i, −20 − 0.08i, and **Lemma P5 (ii)** at −2 − 0.1i, −0.5 − 0.01i. These need the period quadrature P_quad of round 6 or Theorem 38 with c₀ = 0, continued by hand near the negative axis. Not started.
- **𝔱 on the radius** (v74 §0 item 5): needs 𝔱 from v72.

## Not tested

- Priority 3: the readings round 12a leaned on ((B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79), and Zwegers 2012, which was not attempted.
