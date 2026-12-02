# Stress test, round 10: the long-skipped items (expansion at q = 1, Habiro test, Theorem 40, Lemma P13, Theorem 33, (W3)), then the member y = q (v85, v86)

2 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v10.md`.

Scripts: `psi_star/stress10/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v86` or `psi_star/resurgence/`. New this round:
- `nahm10.py`: an exact saddle-series generator for rank-one Nahm-type sums, derived here (Euler–Maclaurin and Laplace, with every derivative a rational function of the saddle), exact over number fields. It gives the primary series S(w) at q = 1 to w¹²⁰ over ℚ(√5), and the Habiro series to order 50.
- Termwise closed forms for Zwegers' period integrals (erfc).
- Reused: my own code of rounds 4–9, namely 𝒪 by direct summation (round 5), J and I by Theorems 37, 38 and by quadrature (round 6b), N, M of round 4, the period integral of round 6, and N₃ of round 6.

**Done:** Priority 1 completely, and Priority 2 except three remainders, all of them stopped by two restarts of the environment:
- M6 at Q → −1 and Q → i;
- part of M4 (the other a at −1.1 − 0.4i, and x = 0.25 − 0.35i);
- Theorem 33 at |Im τ| < 0.005.

**Not done:** Priority 3 (Theorem 84's control at other z; Lemma P5 (ii) near the cuts).

## Summary

**Nothing is violated.** Every claim tested holds, most of them with far more digits than the addenda had. There are two findings, two corrections of constants, and one printing issue:

- **A rule for the sign and phase of the extra term at odd N (finding).** Let k₀ be the constant of the term beyond all orders at ζ = e(p/N), on arg w > 0. Then k₀ = i·conj(c₀(ζ))·e((N − 3)(N + 1)·p̄/(8N)), where p̄ is the odd inverse of p modulo N; on arg w < 0 the sign is reversed.
  - I found the rule on N = 1, 3, 5, 7, 9 (10 classes, 9–10 digits each).
  - It then predicted N = 11 (5 classes) to 10⁻⁹.
  - At N = 13 two of the six classes needed the parity choice of p̄; with it all six agree to 10⁻⁹.
  - It also predicts N = 15 (composite; 4 classes, 10⁻⁶) and N = 17 (8 classes, to the 10⁻² that my fit reaches there).
  - At N = 1 it gives −1 (v49's −i·c₀), at N = 3 it gives +1 (v49's +i·conj(c₀)). At N ≥ 5 the factor is a proper 2N-th root of unity, not ±1.
- **The complete expansion at q = 1 has no third layer (finding).** With S exact to w¹²⁰ and A, B exact, the residual equals the truncation of S on every ray, down to 4.6·10⁻¹¹⁶ at |w| = 1/100. v49's residual of 7·10⁻³⁰ was the truncation of its S at w³⁰.
  - Determined separately, with κ free: A through P²² and B through P²¹, and κ = ∓i to 2·10⁻³³. v49 had A to P⁷ and B to P⁶.
- **v86 §0 item 9: the growth constant at z = 1 is ≈ 0.013, not 0.02 (correction).** v86's 0.02 is ε·log(max) at one ε. The local slope d log(max)/d(1/ε) is 0.0142, 0.0134, 0.0129 between ε = 0.0025 and 0.0003125, and still falling. The maximum lies at arg q ≈ 40ε (37.1ε, 38.7ε, 39.6ε, 40.0ε).
- **M4 and the law above the axis are exact identities to the precision of the derivative.** v86 had 10⁻⁷ and 5·10⁻⁸, the error of its 5-point difference quotient. With an 8-point quotient at 45 digits, M4 holds to 10⁻⁴⁰. With a 6-point quotient at 34 digits, the law above the axis holds to 10⁻²⁸. The controls fail by 0.03 to 0.4.
- **(W3) against the printed theorem: holds, up to one sign.** I used Zwegers 2001, Theorem 3.6, as printed in arXiv:1003.4433 (Theorem 4.1, with its definitions of G₁, G₂, G₃). I read it through a summarising tool and could not see the PDF myself.
  - With G₃ as quoted, the printed T-law cannot hold: G₂(z − 1) = e^{−πi/3}G₃(z), while the matrix needs ζ₃ = −e^{−πi/3}. Numerically both laws fail by order 1.
  - With the sign of G₃ reversed, the printed S- and T-laws hold from the q-series to 4·10⁻²⁶. v54's N₃ equals G(τ) − (−iτ)^{−1/2}ρ₃G(−1/τ) to 7·10⁻²⁶, and (W3) holds to 3·10⁻²⁶.
  - So v54's h₃ = (g₁, g₀, −g₂) is the consistent form. Whether the reversed sign is a misprint in the source or a slip of the extraction tool should be checked in the PDF.

The rest:

- **Habiro test (v50), to order 50, exact.**
  - Primes in the denominators of f(h)f(−h): R₀ and R₁ only 3; G(i) and G(ir) only 2, 3; the figure-eight knot only 3; the golden saddle of 𝒪 only 2, 5. f itself has every prime up to 47.
  - At the golden saddle, f itself is integral away from {2, 5} to order 120 (from the exact S).
  - **Traces:** N = 2, 3, 4, 6, 5, 8, 12 reproduce v50 to order 16. N = 10 gives {11, 31} = the primes of Norm(1 + 4s) = 341, and N = 7 (degree 12) gives {29, 113} = the primes of 3277. So the rule of v50 holds at both new orders. The controls Tr f and Tr f² have every prime up to 17.
  - **GSWZ (arXiv:2412.04241 §1.6–1.7, read through a summarising tool).**
    - Their Corollary 1.11 (a) is the symmetrisation f(q)f(q⁻¹), that is f(h)f(−h), at the root q = 1 in x = q − 1. This is the u of v50.
    - The ring is 𝒪_K[1/Δ], with Δ divisible by disc K and by 6 (2 and 3 always excluded, Remark 1.8). v50's "only 3" is stronger than what they prove, and consistent with it.
    - Coverage: their Theorems 3–5 are for a symmetric integer matrix A, base q, signs (−1)^{diag(A)·n}, and the t-deformation. R₀ and R₁ are covered. Half-integral A in base q² (𝒪, G(i), G(ir)) and the phases i, s ∈ μ_N of the traces are not; they say rational A "can be strengthened by extending the proofs". So for those cases v50 and this round give evidence, not an instance of their theorem.
- **Theorem 40 (v59)** holds against two independent N of the sign twist (round 4's quadrature, and my Theorems 37, 38):
  - 11 τ: ≤ 8.9·10⁻²⁴;
  - |τ| = 8 … 20 near the real axis (|P| up to 0.996): ≤ 4·10⁻²⁹ at 30 digits.
  - **Lemma P13** holds against μ(½; τ) by quadrature at the same points: ≤ 1.4·10⁻²¹ near the axis, ≤ 6·10⁻²⁵ at τ = −20 − 0.5i.
- **Theorem 33 (v51) below the negative real axis.**
  - N comes from two new routes: my Theorem 38 with weight −1, and quadrature along b(L\* − ¼i). The kernel has a pole on L\* itself; the shifted line was validated against round 4 at −2 − 0.3i, where the other side is off by 2.3.
  - It matches the period integral (round 6) and Lemma P3: 3·10⁻²¹ at −2 − 0.3i and −0.5 − 0.1i, 1.7·10⁻¹⁷ at −2 − 0.05i (20 digits).
  - The losses near the axis are cancellation. With 30–40 digits the agreement is:
    - 1.6·10⁻²⁷ at −2 − 0.05i;
    - 3·10⁻²⁶ at −2 − 0.02i (8.6·10⁻¹¹ at 20 digits);
    - 10⁻³¹ at −0.5 − 0.01i;
    - 6·10⁻³³ at −8 − 0.05i;
    - 9·10⁻³⁶ at −0.3 − 0.03i;
    - 2·10⁻³⁰ at −1.5 − 0.005i.
  - Not reached, so 1.11 covers |Im τ| ≥ 0.005: the quadrature route did not finish at −2 − 0.02i in 40 minutes. Two restarts of the environment stopped the run before −4 − 0.01i, −20 − 0.08i, −0.05 − 0.002i and −1 − 0.001i. The last of these is beyond 20 digits anyway (the loss there is about 200 digits).
- **Priority 2, v85.**
  - **M1** holds at all nine roots of v85 and four more (2/7, 3/7, 1/8, 5/12), to ≤ 10⁻⁸. P is from the cone sum; the limit is a polynomial fit in ε. v85 had 10⁻⁴ to 10⁻⁵ (10⁻¹² at 1/5); the spot check had 3–4 digits.
  - **Theorem 86 and the rule** hold on the lattice z = −Qᵏ, |k| ≤ 6, at two complex Q:
    - (b) to 2·10⁻⁶¹;
    - the Θr relation to 8·10⁻⁶²;
    - the equation of 𝒢 at 1/Q to 1.2·10⁻⁴⁵ at 60 digits (cancellation at k = −6: 4·10⁻¹⁶ at 30 digits).
  - **M3** holds at ζ = 1, −1, e(1/3) for |k| ≤ 6 (39 cells): ≤ 1.7·10⁻⁵, limited by the extrapolation.
- **Priority 2, v86.**
  - **Theorem 87** (a), (b), (c) and the equation of Ĝ_d hold at 10 (Q, d) to ≤ 10⁻²⁹. Next to a pole (z at 10⁻⁹ from it) the error is 4·10⁻²²; at d within 10⁻⁸ of B it is 2·10⁻²⁴; both are conditioning. The three sets agree on the lattice to 2·10⁻³⁰.
  - **M5** holds at 3 x (including Re x = 1.2) × 2 z: ≤ 8·10⁻³¹, the other entries 0.07 … 1.2. S = (2 3) and T = (1 2) generate all of S₃ (order 6), and STS = (1 3), as v86 §4 Remark 2 says.
  - **M6 at Q → 1:** Ĝ^{(2)} → 1 to ≤ 3.4·10⁻⁶ at four z, limited by the extrapolation over ε = 1/40 … 1/112. Ĝ^{(1)} and Ĝ^{(3)} agree with each other and grow (10¹⁶ to 10²⁷ at ε = 1/112). At z = −0.5 + 0.3i all three tend to 1, as v86 says.
  - **M6 at Q → −1 and Q → i:** not done. The runs were stopped by two restarts of the environment.
  - **The law above the axis.** Theorem Y itself holds with my round-4 integrals (c₀ = 0.3, 0.45; ≤ 2.4·10⁻²⁰), and ℬ₀(½) ≤ 1.6·10⁻³⁴. The law holds at 7 points, including Im x = 0.2 and 0.25: 6·10⁻²⁹ … 1.5·10⁻²⁵.
  - **M4** holds at 16 points: x = 0.3 − 0.6i, −0.4 − 0.7i, 1.3 − 0.5i with five a each (three off the lattice, ½ and ½ + x), and −1.1 − 0.4i with one a.
    - The three relations hold to ≤ 2.7·10⁻⁴⁰, and ℬ₀(½) ≤ 2·10⁻⁴⁵.
    - Off the lattice the controls fail by 0.03 … 0.59. On the lattice all six combinations agree.
    - The other a at −1.1 − 0.4i and x = 0.25 − 0.35i were stopped by the restarts.

---

## Table

### Priority 1

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v49 §2, v50 §4] S^σ(w) = S(−w); the constant of J₂ | S exact to w¹²⁰ (parity exact); S^σ fitted from G(−1; q) on the real axis, independently | 60 coefficients | 10⁻¹⁴⁹ (j = 1) … 10⁻¹⁷ (j = 60); constant − c₀: 4·10⁻¹⁵⁵ | holds |
| 1.2 | [v49 §4] 𝒪 = c₀e^{E/w}[S·A(P) ∓ i·e^{−8π²/(5w)}S^σ·B(P)], exact A, B, S | arg w = ±1.45 … ±1.5655, \|w\| = 1/40 … 1/100 (\|P\| up to 0.02) | 40 | residual = truncation of S: 2.2·10⁻⁶⁸ (1/40) … 4.6·10⁻¹¹⁶ (1/100) | holds; no third layer above these levels |
| 1.3 | A and B separately, all coefficients and κ free | design 1: rays 1.45 … 1.5655; design 2: arg w = 1.5655 … 1.568, \|w\| = 1/30 … 1/80; both sides | 60 + 104 per side | A to P²² (error ≤ 0.03), B to P²¹ (≤ 0.04); κ = ∓i to 2·10⁻³³; cond 7.5·10¹⁶ | holds |
| 1.4 | [v49 §5, open item 2] the extra term at odd N, constant and sign | N = 1 … 17 odd, every class (31), arg w = ±1.45, ±1.47 | 124 | ratio to the rule: 10⁻⁹ (N ≤ 13), 10⁻⁶ (N = 15), 10⁻² (N = 17) | new rule: k₀ = i·conj(c₀)·e((N − 3)(N + 1)p̄/(8N)) on arg w > 0 |
| 1.5 | [v50 §2] Habiro: primes of f(h)f(−h), exact | figure-eight, R₀, R₁, G(i), G(ir), 𝒪 (two saddles), control; order 50 | 8 series | {3}, {3}, {3}, {2, 3}, {2, 3}, {2, 5}, {2, 5}, none | holds |
| 1.6 | [v50 §2] the golden saddle: f itself | order 120 (exact S) | 1 | {2, 5} | holds |
| 1.7 | [v50 §3] traces over saddles and phases | N = 2, 3, 4, 6, 5, 8, 12 (reproduced), 10, 7; order 16 | 9 | the primes of Norm(1 + 4s): {11, 31} (N = 10), {29, 113} (N = 7) | holds |
| 1.8 | GSWZ §1.6–1.7 against v50 | reading (through a summarising tool) | – | symmetrisation and variable as in v50; ring 𝒪_K[1/Δ], 6 \| Δ; covers R₀, R₁, not half-integral A in base q² nor phases | v50 tests their statement where it applies |
| 1.9 | [v59 Thm 40] N in closed form | 7 + 4 τ (two N); \|τ\| = 8 … 20 near the axis (one N, 30 digits) | 17 | 8.9·10⁻²⁴; 4·10⁻²⁹ | holds |
| 1.10 | [v59 Lemma P13] μ(½; τ) = H₀(τ) − i·c·H₀(−1/τ) | the same τ | 17 | 1.4·10⁻²¹ (τ = −2 − 0.15i); 6·10⁻²⁵ at \|τ\| = 20 | holds |
| 1.11 | [v51 Thm 33] N = P directly below the negative real axis; N by my Theorem 38 (and, at the validation point, by quadrature and round 4) | τ = −2 − 0.3i, −0.5 − 0.1i, −2 − 0.05i, −2 − 0.02i, −0.5 − 0.01i, −8 − 0.05i, −0.3 − 0.03i, −1.5 − 0.005i | 8 | 4.8·10⁻²¹ (20 digits); ≤ 3·10⁻²⁶ near the axis at 30–40 digits | holds (\|Im τ\| ≥ 0.005) |
| 1.12 | [v54 (W3)] against Zwegers 2001 Thm 3.6 (as printed in arXiv:1003.4433) | 6 τ | 6 × 4 | as quoted: fails by 0.6–1.8 (the quoted G₃ is inconsistent with the quoted T-law); with −G₃: 1.2·10⁻²⁵ | holds (one sign to check in the PDF) |

### Priority 2

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v85 M1] lim P(ζe^{−ε}) = −𝒢(−1; 1/ζ) | 13 roots (v85's 9 and 2/7, 3/7, 1/8, 5/12) | 13 | 1.0·10⁻⁸ | holds |
| 2.2 | [v85 Thm 86 (b), (c); the rule] | z = −Qᵏ, \|k\| ≤ 6, two Q, 60 digits | 26 | 1.2·10⁻⁴⁵ | holds |
| 2.3 | [v85 M3] | ζ = 1, −1, e(1/3); \|k\| ≤ 6 | 39 | 1.7·10⁻⁵ (extrapolation) | holds |
| 2.4 | [v86 Thm 87 (a)–(c)] | 2 Q × 5 d, three z each, including next to poles and d near B | 40 | 10⁻²⁹; 4·10⁻²² next to poles, 2·10⁻²⁴ at d ≈ B | holds |
| 2.5 | [v86 M5] and the group | 3 x × 2 z | 54 entries | 8·10⁻³¹ on the predicted permutation; S, T generate S₃ | holds |
| 2.6 | [v86 M4] Ĝ^{(1)} = L[Ĝ^{(1)}], Ĝ^{(2)} = L[Ĝ^{(3)}], Ĝ^{(3)} = L[Ĝ^{(2)}]; controls | x = 0.3 − 0.6i, −0.4 − 0.7i, 1.3 − 0.5i (5 a each), −1.1 − 0.4i (1 a); 45 digits | 16 × 6 | 2.7·10⁻⁴⁰ (v86: 4·10⁻⁷); controls 0.03 … 0.59 | holds |
| 2.7 | [v86 §2] the law above the axis | 7 points, Im x from 0.2 to 1.1, both signs of Re x | 7 | 1.5·10⁻²⁵ (v86: 5·10⁻⁸) | holds |
| 2.8 | [v86 M6] radial limits at Q → 1 | z = 0.7 − 0.4i, e^{0.6i}, −0.5 + 0.3i, 2 + 0.5i | 4 | Ĝ^{(2)} − 1: 3.4·10⁻⁶ (extrapolation); Ĝ^{(1)}, Ĝ^{(3)} grow (except at −0.5 + 0.3i) | holds at Q → 1; Q → −1, i not done |
| 2.9 | [v86 §5] z = 1: growth e^{c/ε}, location | ε = 0.02 … 0.0003125 | 8 | slope 0.0142, 0.0134, 0.0129 (falling); arg q → 40ε | holds, c ≈ 0.013 (not 0.02) |

---

## Findings, by how much depends on them

1. **The sign rule (1.4).** v49 asked for the constant of the term beyond all orders at odd N and noted that the sign differs between q = 1 and e(1/3). It is i·conj(c₀(ζ)) times a 2N-th root of unity, e((N − 3)(N + 1)p̄/(8N)), with p̄ the odd representative of p⁻¹ mod N, and the opposite sign across the real axis. This is an observation with predictions confirmed at N = 11, 15, 17; I have no derivation. The phase looks like a Gauss-sum or Weil-representation factor of the S-matrix at the root, which would be where to look for a proof.
2. **The expansion at q = 1 is complete (1.2, 1.3).** Two exponentials with exact q-series factors account for 𝒪 to the truncation of S, 10⁻¹¹⁶ at |w| = 1/100, on rays up to 0.005 from the imaginary axis. A and B are recovered separately to P²² and P²¹.
3. **The derivative in c₀ removes the 10⁻⁷ of v86 (2.6, 2.7).** M4 and the law above the axis are identities to 10⁻⁴⁰ and 10⁻²⁸, which makes them much stronger evidence for the three-solution picture of v86. The controls fail by order 0.1.
4. **(W3) and the printed source (1.12).** One sign in the quoted definitions disagrees with the quoted T-law. With it reversed, the printed theorem, v54's N₃ and (W3) agree to 10⁻²⁵. Someone with the PDF should look at G₃ in arXiv:1003.4433 §4.1 or in Zwegers 2001.
5. **The Habiro rule of v50 extends (1.5–1.7):** to order 50 for every series, to order 120 at the golden saddle, and to N = 7 and 10 for the traces. The theorem of GSWZ covers only R₀ and R₁ among them (1.8).
6. **z = 1 (2.9).** The growth constant should be quoted as about 0.013 and decreasing in the range tested, at arg q ≈ 40ε.

## Not tested

- **Priority 3:** Theorem 84's control at z other than −1, −1/R²; Lemma P5 (ii) near the cuts.
- Stopped by the restarts: M6 at Q → −1, i; M4 at x = 0.25 − 0.35i and four a at −1.1 − 0.4i; Theorem 33 at |Im τ| < 0.005.
- Bringmann–Lovejoy–Rolen Theorem 1.1 against their paper (v85): not attempted.
- v86 §3 Remark 1 (single directions, general α): not attempted.
- The rule of 1.4 for even N, and its proof.
