# Stress test, round 16d: the old analytic leftovers (Theorem 33, Lemma P5 (ii), 𝔱, readings)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v16d.md`. This session also ran rounds 4–16c and wrote the brief.

Scripts: `psi_star/stress16d/` (README, complete output in `run_log.txt`). Own code: nothing from the excluded folders. Reused own code from rounds 6, 6b, 10, 14a, 15e and 16a, as listed in the README.

**Done:**
- Priority 1 in part: Theorem 33 at the control point, and Lemma P5 (ii) at both points.
- Priority 2: 𝔱 on the radius.
- Priority 3: two of the four readings, each with a new test.

**Dropped:** Theorem 33 at the four points near the negative axis.
**Not done:** the readings of Theorem 64 (v73) and Theorem 77 (a) (v79), and Zwegers 2012.

## Summary

**Nothing is violated, and the readings found no gap.**

**Theorem 33 (v51), N = P.**
- **Control point −2 − 0.05i.** I computed N by my route T (Theorem 38) and P by two routes: round 6's period integral P_quad, and Lemma P3 (ii) by theta series.
  - At 35 digits: N against P_quad 1.8·10⁻³³, and P_quad against Lemma P3 1.4·10⁻³⁵.
  - At 45 digits: N against Lemma P3 10⁻⁴².
  - Route T at 35 and 45 digits agree to 1.8·10⁻³³. So route T loses only two digits here, in 7 s.
- **The four hard points: dropped.**
  - The brief's §3 asks for a route whose cost does not grow with 1/|Im τ|. Such a route exists for P (P_quad, and even more simply Lemma P3, both cheap at every point).
  - I found none for N, which is the side that needs it. N comes only from the kernel integrals: by quadrature on lines that become nearly flat, or by Theorem 38, whose pieces cancel.
  - Route T did not finish:
    - at −2 − 0.002i with 150 digits (66 min CPU);
    - at −20 − 0.08i with 60 digits (68 min CPU).

    I stopped both, and did not start −1 − 0.001i or −4 − 0.001i.
  - So Theorem 33 stays tested to |Im τ| ≥ 0.005 (rounds 10, 12b) plus −0.05 − 0.002i (round 12b).

**Lemma P5 (ii) (v52): holds at both points.** M(x) comes from the kernel integrals by Theorem 38 with c₀ = 0, as the brief proposed. This route is cheap and stable: it takes 5–26 s, and two precisions agree to 10⁻²⁴–10⁻²⁶. The test compares it with 2κc₀𝒮[E − Y](−1/x).

| x | E − Y against M | first sheet against M |
|---|---|---|
| −0.3 − 0.05i | 5.7·10⁻¹³ (256 pieces; round 12b: 9·10⁻¹⁴ against the kernel quadrature) | 0.98 (control) |
| −2 − 0.1i | 3.9·10⁻⁷, 3.3·10⁻¹¹ (256, 1024 pieces, straight segment); 1.2·10⁻⁸ (1024 pieces, substituted) | 1.32 |
| −0.5 − 0.01i | 3.5·10⁻³, 7·10⁻⁴ (256, 1024 pieces, straight segment); 1.7·10⁻³, 7.0·10⁻⁴ (1024, 2048 pieces, substituted) | 0.89 |

- At −0.5 − 0.01i the agreement is limited by the quadrature of Y. Y is ∫ g^{AB} on a segment that ends 0.04 from the real axis, where g^{AB} oscillates fast. The error falls steadily with the number of pieces (by a factor 2.4 per doubling in the substituted form), while the first sheet stays off by 0.89.
- I label this **holds (quadrature-limited, converging)**, as round 12b did at −0.3 − 0.05i. The second sheet is the right one, and the cut is there.
- A bug of my own, fixed. Round 6's straight-segment Y divides by zero at the endpoint at 30 digits. I substituted 1 − λ = s².
  - My first guard against z = 0 (dropping |z| < 0.002) was wrong. g^{AB} is not small there, because its slowest theta term decays slowly. It gave a false 3·10⁻³ at −2 − 0.1i.
  - With the guard only at z = 0 exactly, the substituted route agrees with the straight segment.

**𝔱 on the radius (v74 §0 item 5): holds.** 𝔱(−e^{−ε}) is computed from Theorem 42 of v60, and W from its definition (round 15e).

| ε | 𝔱/((√2/(5^{1/4}ϕ))e^{−π²/(20ε)}) | W·𝔱 (2/√5 = 0.894427) |
|---|---|---|
| 0.1 | 1.2572 | 1.0864 |
| 0.05 | 1.1122 | 0.9777 |
| 0.025 | 1.0448 | 0.9264 |
| 0.0125 | 1.0207 | 0.9090 |
| 0.00625 | 1.0100 | 0.9014 |
| 0.003125 | 1.0049 | 0.8978 |

- The first four rows reproduce v74 §3 line f (1.257, 1.112, 1.045, 1.021, and W𝔱 = 0.909).
- **Rate:** the quotient is 1 + c·ε with (quotient − 1)/ε = 1.60, 1.57 at the last two ε, and a Richardson limit of 1.55. W𝔱 − 2/√5 ≈ 1.09·ε.
- So both claims hold with a correction linear in ε. v74 does not state the rate.
- Control: the exponent π²/(24ε) in place of π²/(20ε) is off by a factor 10¹².

## Table

| Item | Test | Label |
|---|---|---|
| Theorem 33, −2 − 0.05i | route T vs P_quad vs Lemma P3, two precisions | **holds** (10⁻⁴²) |
| Theorem 33, −2 − 0.002i, −1 − 0.001i, −4 − 0.001i, −20 − 0.08i | route T did not finish in 66–68 min CPU (two started) | **could not test** (dropped) |
| Lemma P5 (ii), −2 − 0.1i | Theorem 38 with c₀ = 0 vs E − Y | **holds** (3·10⁻¹¹) |
| Lemma P5 (ii), −0.5 − 0.01i | the same | **holds** (7·10⁻⁴, quadrature-limited, converging) |
| 𝔱 on the radius | ε = 0.1 … 0.003125, rate | **holds** |
| (B1) of v12 | two new points, the functional equation | **holds** (10⁻²⁷ or better) |
| Lemma P50 of v83 | two new x | **holds** (10⁻²⁰) |
| Theorem 64 (v73), Theorem 77 (a) (v79), Zwegers 2012 | — | **could not test** (not reached) |

## Readings

**(B1) of v12. Read line by line. Holds.**
- Φ_b(y + i/b) = Φ_b(y)/(1 + p⁻¹w) gives g_u(y + i/b) = p⁻¹e^{2πiu/b}w(1 + p⁻¹w)g_u(y). With w·g_u = g_{u+1/b}, shifting the line gives the first relation; the second follows in the same way.
- New test at x = 0.6 + 0.35i, u = 0.2 − 0.1i and at x = −0.7 + 0.5i, u = −0.15 + 0.3i:
  - the functional equation to 7·10⁻³¹;
  - both relations to 8.5·10⁻²⁸ and 3·10⁻³⁰;
  - control (p for p⁻¹): off by 0.97.
- One trap. q^{1/2} must be e^{πix}, as v12's notation says. The principal square root of q is the other sign at the first point, and with it the second relation fails by order 1. This is not a gap in v12.

**Lemma P50 of v83. Read the statement and the first step of the proof. Holds.**
- The two homogeneous solutions: ρ(y) − ρ(yQ) = yQ·ρ(yQ²) and ϑ(z/Q) = (Q/z)ϑ(z). Correct.
- New test at x = 0.5 − 0.45i and −1.2 − 0.35i: 𝒦[n_P] = κ₀·n_Q with κ₀ = (P;P²)∞/(2x(−Q;Q)∞), to 2·10⁻²¹ and 9·10⁻²¹.
  - κ₀ is the closed form of v91, which v91 shows equal to Lemma P50's constant.
  - Control: (Q;Q)∞ for (−Q;Q)∞ is off by 0.12 and 0.22.
- The constant of the lemma itself, through κ₊ of Theorem 64, I did not compute.

**Not read:** Theorem 64 of v73 and Theorem 77 (a) of v79.

## Dropped

- Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i and −20 − 0.08i. What failed and what would be needed:
  - Route T (Theorem 38) did not finish in an hour per point.
  - Quadrature of the kernel integrals needs lines of length about 600 with about 20 000 oscillations, and products of thousands of factors at each node.
  - What would work is a cheap route to N that avoids the cancellation, for instance Theorem 38's series in flint at a few hundred digits. Porting round 6b's route T to flint is a day's work, not attempted here.

## Not tested

- The readings of Theorem 64 (v73) and Theorem 77 (a) (v79).
- Zwegers 2012 against Bringmann–Lovejoy–Rolen §2.3. I did not try to reach the paper (Q. J. Math., not open access), as the brief allows.
