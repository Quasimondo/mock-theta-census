# Stress test, round 14d: old leftovers (v129, v130; rounds 12a, 12b; Zwegers 2012) — Lemma P106 only

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v14d.md`.

Scripts: `psi_star/stress14d/` (README, complete output in `run_log.txt`). Own code: nothing from the folders the brief excludes.

**Done:** Lemma P106 (half of the v130 item of Priority 1), as a test and a reading.
**Not done:** Theorem 69 (b) of v74, Lemma P105 and Proposition Q (iv) (v129), Priorities 2 and 3. This was the fourth brief of the evening, and I stopped here.

## Summary

**Lemma P106 holds, with a large margin, everywhere on the real line.**
- M₂ = 1, M₄ = 0.384898, M₆ = 0.587, as v130 states.
- I scanned 465 values of u (−80 … 80 in steps of 0.35, plus 0, ±10⁻³, ±200) for ε = 0.5, 0.1, 0.02 and N = 2, 4, 6. The largest ratio |r_N|/bound is:
  - 0.020 at ε = 0.5 (N = 6);
  - 6.8·10⁻⁴ at ε = 0.1;
  - 2.7·10⁻⁵ at ε = 0.02.
- The worst points are always near u ≈ ±1, and the bound is never exceeded.
- The ratio falls like ε², because the remainder is O(ε^{N+1}) while the bound is of order ε^{N−1}, as Remark 1 of v130 says.
- The expansion uses β_n = B_n(½)·2^{n−1}/n!. With these signs the remainder is 10⁻¹² or less for N = 6 at ε = 0.02, which confirms the sign conventions of the proof.

## Table

| Item | Test | Label |
|---|---|---|
| Lemma P106 | M_N; \|r_N\| ≤ bound on 465 u × 3 ε × 3 N | **holds** (max ratio 0.02) |
| Theorem 69 (b) (v130) | — | **could not test** (not reached) |
| Lemma P105, Proposition Q (iv) (v129) | — | **could not test** (not reached) |
| Priority 2, 3 | — | **could not test** (not reached) |

## Readings

**Lemma P106 (v130 §1). Read line by line. Holds.**
- It is Euler–Maclaurin with offset ½ and h = 2ε. ∫₀^∞ F = −Li₂(−e^u), and F^{(n−1)}(0) = (−1)ⁿLi_{2−n}(−e^u) by d/du Li_s(−e^u) = Li_{s−1}(−e^u).
- The remainder bound uses |B̃_N| ≤ |B_N| for even N, and ∫₀^∞ |F^{(N)}| = ∫_{−∞}^{u} |(d/dv)^N log(1 + e^v)| dv ≤ M_N.
- M_N is finite because the derivative is σ(1 − σ) times a polynomial in σ.
- It leans only on the classical Euler–Maclaurin formula. My numerics confirm the signs.

**Theorem 69 (b) (v130 §2). Read; not tested.**
- Step 2 (Laplace with remainder) is a standard argument, written correctly: f″ ≤ −1 gives the tail bound, and the Morse substitution v = (u − u₀)(2h)^{1/2} is valid because h ≥ ½.
- Steps 1, 3 and 4 depend on Theorem 68 and the constants of v74, which I did not re-read.

## Dropped

- **Theorem 69 (b)** to five orders: needs W, C₀ and the a_k of v74.
- **v129**: needs the kernel integral of v30 and the product formula of Φ_b below the axis (at 1/b). My Φ_b of round 14a covers Im x > 0 only.
- **Priority 2** (Theorem 33 near the negative axis, Lemma P5 (ii), 𝔱, the readings round 12a leaned on) and **Priority 3** (Zwegers 2012) were not started.
