# Stress test, round 16b: k = 2, the analytic side, what rounds 13–15 skipped (v110–v121)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v16b.md`. This session also ran rounds 13–16a and wrote the brief.

Scripts: `psi_star/stress16b/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v108` … `v127`. Reused own code from rounds 13b, 14a, 14b, 15b, 16a, as listed in the README.

**Done:** Priority 1 and Priority 2 in full. From Priority 3:
- Lemmas P94–P96 and P100 as exact series or numerically;
- the functional equations of v117 (Lemma P98, including the parts the check of v117 left out);
- Observations M19, M20, M21 and M22.

**Not done:** Observations M23–M25, and M22 at further cusps.

## Summary

**Nothing is violated, and the readings found no gap.** The obstruction at small angles that stopped rounds 13b, 14a and 15b is gone.

**Theorem 121 holds at arg x = 1.7° and 1°**, for k = 1, 2, 3, by route (b) of the brief: quadrature on Γ(¼, ¼) itself, at x = 0.6·e^{i·1.7°} and 0.6·e^{i·1°}, with u = 0.3 − 0.1i.
- **Why it works.** The two rays of Γ have the directions ib and i/b exactly. Along the right ray, z(y) is periodic. Along the left ray, z → z/Q once per period.
  - So G_k is needed on one period only. On the left ray the later periods follow from the equation L₋₁G = 1, which contracts in that direction.
  - The pole rows of F and G_k are periodic along both rays too, so one pattern of pieces serves every period.
  - The F part decays much faster than the bound of Lemma P90 suggests: |F| ≈ 10⁻²² at distance 20 and 10⁻⁵² at 40 on the 1° rays. That is the bound's c₂|y| term, not a real growth, and rays of length 35 suffice.
  - Each G evaluation and each F evaluation runs in python-flint (128 bits). Both agree with the mpmath versions to 10⁻²⁹.
- **The near poles.** The rows m = 0 (for the right ray) and n = 0 (for the left ray) run parallel to the contour, at distance (δ + a_k)·|b|·sin 2β.
  - The minimum over all poles is 0.0034 at 1° and 0.0057 at 1.7°.
  - Around every row closer than 0.1 the pieces are graded geometrically.
  - 20 and 30 Gauss–Legendre nodes per piece agree to 3·10⁻²⁸ or better.
- **𝒞_k.** The residue of G_k depends on the row m only (G_k has the period i/b), so I computed one circle per row. There are 480–614 poles in 𝒞_k.
  - The circles must be small, because the lattice is nearly degenerate at small angles. The next pole is 0.07–0.12 away, so the radius is 0.02–0.035.
  - With 40 nodes the circles are good to about 10⁻²¹, and this is what limits the result.
- **Validation.** At 30°, at round 15b's point, the new code reproduces round 15b: residual 2·10⁻³², and |𝒞_k|/|ℛ| = 0.615, 1.306, 0.700.
- **Results:**

  | x | k | \|𝒞_k\|/\|ℛ\| | residual \|∫ − ℛ − 𝒞_k\|/\|∫\| |
  |---|---|---|---|
  | 0.6·e^{i·1.7°} | 1, 2, 3 | 0.088, 0.560, 0.183 | 1.5·10⁻²², 3.8·10⁻²², 3.9·10⁻²² |
  | 0.6·e^{i·1°} | 1, 2, 3 | 0.041, 0.293, 0.225 | 8.1·10⁻²³, 1.8·10⁻²², 2.2·10⁻²² |

- The correction is again not small.

**Theorem 120 on Γ(¼, ¼): holds at 1° and 1.7°**, at |x| = 0.6 and 1.3. The quadrature is the same as above, with G = 1.
- Against the closed form: 4·10⁻³³ (1°) and 2·10⁻³² (1.7°) at |x| = 0.6; 2·10⁻²⁷ (1.7°) and 4·10⁻²⁴ (1°) at |x| = 1.3. The last is at the level of the 20- against 30-node difference (4·10⁻²⁴), with 10 291 pieces.
- At 30° the agreement is 6·10⁻³³.
- Control: the other parity of the first factor (flipY) is off by 0.26 to 2·10⁴.

**The 0.1° control ray of round 13b: done, as a measurement.**
- Method: the double sums of Theorem 124, ported to flint, at two precisions agreeing to 10⁻⁵⁰. They take 50–290 s per |t|, against "did not finish" in round 13b.
- Check on arg x = arctan ½: the code reproduces round 13b and v121 (0.0894 and 0.1388 at |t| = 0.2).
- On the 0.1° ray the asymptotic formula of Theorem 124 does not describe the sums at |t| = 0.5, 0.3, 0.2:
  - G(±1): |f/(𝔄 e^{−iCl₂/t}) − 1| = 1.3, 4.7 at 0.5; 4.7, 5.0 at 0.3; 0.63, 0.74 at 0.2;
  - G′(±1): similar values;
  - |t|·log|G(1)| = 1.39, 1.47, 1.04, against Cl₂ = 1.015.

  This is outside the theorem, which is stated on arg x = arctan ½. It agrees with v116/v118: near the radius, terms with real exponents compete. No conclusion about the theorem follows.

**(C₂) of v110: holds.**
- The residues of G₂ at c_b + i((m + ½)b + n/b), m = −3 … 6, n = 0, 2, by circles against the formula (Q)∞Q^{t(t+1)/4}ω(Q^{3/4−t/2})/(2πb·j(−1; Q^{1/2})), t = m + 1:
  - at the two points of round 15b: 4·10⁻³⁰ and 6·10⁻³⁰;
  - at 1.7°: 2.5·10⁻²¹, limited by the small circles.
  - Control: t = m fails by at least 0.045.
- 𝒞₂(u) by the series (C₂) against the lattice sum with circle residues: 7·10⁻³², 3·10⁻³¹ and 5·10⁻²² (1.7°, 428 residues).
- (C₁) and (C₃) of v111 likewise: to 10⁻³².

**Lemma P92 (iii), (iv) and Lemma P93: hold at three x** (0.6·e^{i·53°}, 0.5·e^{i·30°}, 0.45·e^{i·70°}); P93 also at 1.7°.
- (iii): Y = Q^{−j/2} and Ỹ = (−1)^{j+1}Q̃^{1/2−N} at u_{j,N}, j = −1 … 3: to 2·10⁻³².
- (iv): 𝔈, 𝔒 at Y = Q^{−j/2}, recovered from r₀, r₁ by the formula, j = 1, 2, 3: to 3·10⁻³². The identifications with 𝔲_± (v104) and 𝔴_±, 𝔳_± (v105, v104): to 2·10⁻³².
  - My first run failed by order 1. I had written Q̃^{1/16} for the Q̃^{1/4} of the formula. After the fix it holds.
- Lemma P93: the four values of D_e, D_o (N = 0, 1) against X₁, χ, X − χ, 2 − χ₁ − X₁; the four values of Φ₊ against ψ, ψ^♭, φ, φ^♭; the two of Φ₋. All hold to 10⁻²⁸ or better.

**(★) and its form with the integral: hold at two x, and the equivalence is confirmed numerically.**
- 𝔲_± against −z₁₀𝒩⁻_{(5,3)} − z₀₁𝒩⁻_{(5,1)} and its partner: to 4·10⁻³³. 𝒩⁻ comes from my round 14b cone sums.
- The integral form ℛ(u_{1,N})/pref = −𝒩⁻_{(5,3)}Z(u_{−1,N})/pref − Q^{−1/4}𝒩⁻_{(5,1)}Z(u_{0,N})/pref, for N = 0, 1:
  - with Z from the closed form of Theorem 120: to 7·10⁻³³;
  - with Z by quadrature of the integral itself: to 2·10⁻³².

**Priority 3:**
- **Exact to p³⁰⁰:**
  - Lemma P94 (iii), (iv);
  - Lemma P95 (ii), (iii) at y = 1, and (iv) (with G′);
  - Lemma P96 (iii), (iv), (v) against the definition of G′(±1), and the two values p·f(p²) = 1 − (p; p²)∞ and f(p) = false theta;
  - Observation M21 (the products for α₊, β₊, the false theta β₋ and ℱ(−1), and α₋(p) = α₊(−p));
  - Observation M19 (the four false theta functions). Control: the wrong sign in X₁ fails.
  - All hold. The check of v114 had left Lemma P95 (iv) and the forms of P96 untested.
- **Lemma P98 (v117) at four points (p, T, Y)**, including |p| = 0.6 and |T| > 1:
  - (i) both forms;
  - the functional equations (A), (B) and (F);
  - (iii): (G), the generating function (I), (J), (K), and the Taylor coefficients h_N by a circle;
  - (iv): the parity system.
  - All hold to 10⁻³⁰ (h_N to 2·10⁻²⁸). The check of v117 had left (iii) and (iv) unchecked.
- **Lemma P100:**
  - (ii) the closed forms of X_n, Y_n with Gaussian binomials: exact for n ≤ 24;
  - (i) U and V from F(±T, ±p) against their series: 10⁻³⁰ at two points.
- **Observation M20** at two new x and two new μ, for j = −1 … 2: 𝒰_μ + 𝒰_{Q/μ} = 2u_j to 4·10⁻²⁹. Control: 𝒰_μ alone misses u_j by 0.56 to 210.
- **Observation M22 at four new cusps (measurement)**, with radial heights k²t = 0.08 … 0.02:
  - odd cusps 2/9, 4/11: x = 0.2995, 0.3003, 0.2992, 0.3000;
  - even cusps 1/18, 5/12 at ε = −1: x = 1.003, 1.002, with b = 0.21, 0.16 (v115 reports |b| ≤ 0.06 at its cusps; my range of t is shorter).
  - Control: ε = +1 at 5/12 gives x = 0.7143, b = −0.50, the other law of M22 (iii), to four digits.

## Table

| Item | Test | Label |
|---|---|---|
| Theorem 121, arg x = 1.7°, 1° | k = 1, 2, 3; route (b); validated at 30° | **holds** (4·10⁻²²) |
| Theorem 120, Γ(¼, ¼), 1°, 1.7° | two \|x\| each; control | **holds** (4·10⁻²⁴ or better) |
| 0.1° ray of round 13b | \|t\| = 0.5, 0.3, 0.2 | measured (outside Theorem 124; the asymptotics do not apply there) |
| (C₂), (C₁), (C₃) | residues, full corrections, three x | **holds** (10⁻³⁰; at 1.7° 10⁻²¹) |
| Lemma P92 (iii), (iv) | three x, j = −1 … 3 | **holds** (3·10⁻³²) |
| Lemma P93 | four x | **holds** (10⁻²⁸) |
| (★) and the integral form | two x; Z closed and by quadrature | **holds** (2·10⁻³²) |
| Lemmas P94, P95, P96, Observations M19, M21 | exact to p³⁰⁰ | **holds** |
| Lemma P98 (i)–(iv), v117's equations | four points | **holds** (10⁻³⁰) |
| Lemma P100 (i), (ii) | exact n ≤ 24; two points | **holds** |
| Observation M20 | two new x, two new μ | **holds** (4·10⁻²⁹) |
| Observation M22 | four new cusps | **holds** (measurement) |
| Observations M23–M25 | — | **could not test** (not reached) |

No constant is used as a bound in what was tested, so there is no `constants.md`.

## Readings

**Lemma P92 and the equivalence of (★) (v111 §1). Read line by line. Holds.**
- (iii): −2πub = −πi/2 + 2πiN − (j/2 + ¼)·2πix at u_{j,N}, so Y = Q^{−j/2}. The same computation gives Ỹ. Correct.
- (ii): the determinant reduces to Lemma P83 at x = 1 (tested in rounds 15c and 16c).
- The equivalence:
  - (★) rewritten with E, O of ω and inserted into (iii) gives, by Theorem 120, Z/pref at Y = Q^{1/2}, Ỹ = a (the point u_{−1,N}) and at Y = 1, Ỹ = −a (the point u_{0,N}). I checked the signs of Ỹ: (−1)^{j+1} at j = −1 and j = 0.
  - Conversely, the two equations N = 0, 1 determine 𝔈 and 𝔒 by (ii). Correct.
- Leans on Theorem 120, tested above at 1° to 3·10⁻³³.

**Lemma P93 (v111 §2). Read line by line. Holds.**
- The parity split of (∓i(−1)ʲ)ⁿ and the exponents n(n + 1)/4 + n(¼ − N) are right.
- So is the first-order equation g(W) + g(WQ̃) = 2 + iQ̃^{1/4}W·g(WQ̃^{1/2}) used for N = 1.
- The k = 3 and k = 1 parts are the same kind of computation.

**Theorem 121 (v110 §2).** Read in round 15b. The new point here is the geometry of the cone: the rays have the directions ib and i/b exactly, so a pole c_b + ω_k + i(mb + n/b) lies inside if and only if m + δ₁ + a_k ≥ 0 and n + δ₂ + c_k ≥ 0. No mixed-sign pole of the nearly degenerate lattice falls inside the cone, however small the angle. This is why the sum over Λ₊ stays correct at 1°. It is implicit in v110 and worth one sentence there.

**Lemmas P94–P96, P98, P100.** Read the statements and the proofs of P95 (i) and P96 (ii), (iv). Everything else is tested exactly or numerically, not read.

## Not tested

- Observations M23, M24, M25, and M22 at other cusps (k = 3, 5 tilted, k = 2, 4 for both ε as the brief asked).
- Route (a) of the brief (V-shaped contours plus the residues in between). Route (b) made it unnecessary. Lemma P91 (ii) is used here only for the positions of the poles, which the circle residues confirm row by row.
- Theorem 121 at a second u at small angles, and at angles below 1°.
