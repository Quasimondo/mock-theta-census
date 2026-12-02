# Stress test, round 12b: the leftovers of rounds 6–11

2 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v12b.md`.

Scripts: `psi_star/stress12b/` (README, complete output in `run_log.txt`, partial results in `logs/`). Own code throughout: nothing from `psi_star/v38`, `v51`, `v52`, `v72`–`v74`, `v85`, `v86`.

Reused, my own code:
- round 6: the theta pairs, period integrals, Π^ρ, E, Y, my Theorem 38;
- round 10: v86's three solutions, the law of M4, Theorem 33's route T;
- round 12a: the graded quadrature on v35's lines.

New this round: my own exact Laplace expansion for v74's b_k.

**Done:** items 1–5 in order, with the drops listed under Dropped.

## Summary

**Nothing is violated.** One constant is corrected and one observation is extended. Three items are dropped, each with its reason.

- **M6 at the roots −1 and i (v86 §0 item 8): the solution with the member's values is Ĝ^{(3)}.** At Q → 1 it was Ĝ^{(2)} (v86, confirmed here to 7·10⁻¹² … 6·10⁻¹⁰).
  - On the radii Q = −e^{−ε} and Q = i·e^{−ε}, Ĝ^{(1)} and Ĝ^{(2)} coincide exactly: the difference is 0 to all digits.
  - Ĝ^{(3)} tends to the member's finite sum: at −1 to 4.6·10⁻¹⁰, 6.1·10⁻⁹ and 1.4·10⁻¹¹; at i to 7.8·10⁻⁸ and 9.1·10⁻⁷. At z = −0.5 + 0.3i all three agree with the member (7·10⁻¹⁰ at i). At z = 2 + 0.5i Ĝ^{(3)} has not converged at these ε, at either root.
  - At −1, Ĝ^{(1)} = Ĝ^{(2)} differs from Ĝ^{(3)} by a term that is exponentially small in 1/ε. It has the same limit, but a polynomial fit cannot extrapolate it. At z = e^{0.6i} the difference is 4·10⁻⁹ … 3·10⁻¹⁴ as ε halves.
  - At i and z = e^{0.6i}, Ĝ^{(1)} = Ĝ^{(2)} grows: 10⁶ to 6·10⁸.
  - So at each of the three cusps tested, exactly one solution glues to the member: (2) at 1, (3) at −1 and at i. The other two coincide on the radius. This is the pattern of v86 Remark 2, with the stabiliser of the cusp fixing the gluing solution.
  - v86's "at e^{0.6i} the difference was 3·10⁻³" and "at 2 + 0.5i there was no convergence" were Ĝ^{(1)}, Ĝ^{(2)}. For Ĝ^{(3)} at 2 + 0.5i the limit is −3.0026 − 1.0007i against −3 − i, still converging (halving test 9.5·10⁻³).
- **The rest of M4 holds to 10⁻³⁹.** x = −1.1 − 0.4i at the four a round 10 did not reach, and x = 0.25 − 0.35i at all five a: 4·10⁻⁴¹ … 1.2·10⁻³⁸ for 1 → 1, 2 → 3, 3 → 2. The wrong assignments (2 → 2, 1 → 2, 3 → 3) fail by 0.02 to 1.0 off the lattice.
  - A bug of my own, found and fixed on the way: a faster theta function of mine stopped too early because the pair of terms n, −n cancels exactly at d² = −B. The symptom was 10⁻¹³ instead of 10⁻⁴⁰ in the 2 → 3 cells. All numbers here are from the fixed version.
- **Theorem 33 at |Im τ| < 0.005: one point holds, three are dropped.**
  - −0.05 − 0.002i holds to 2.5·10⁻⁶⁰ at 60 digits.
  - At −2 − 0.002i (40 digits) and −1 − 0.001i (90 digits) my route T (Theorem 38) is off by 5·10⁶⁸ and 9·10¹²⁶. So it loses more than 108 and more than 216 digits there; round 10 had estimated 200 at −1 − 0.001i.
  - −4 − 0.001i is worse by every estimate.
  - Round 10's two leftover points: −4 − 0.01i holds to 1.1·10⁻³⁹ at 60 digits. −20 − 0.08i did not finish at 60 digits in 20 minutes (dropped). The second pass confirmed −0.05 − 0.002i: 2.4·10⁻⁸⁵ at 85 digits, and the 60- and 85-digit values agree to 2.8·10⁻⁶⁰.
  - The loss is not π|Re τ|/|Im τ| (3142 nepers at both −2 − 0.002i and −1 − 0.001i, but −1.5 − 0.005i lost under 10 digits in round 10). My estimate from the two nomes (π²/(12|log|B||)) is too small near the cusp and too large at −4 − 0.01i (91 estimated, about 20 lost). I have no reliable predictor.
- **Lemma P5 (ii): the continuation lands on the second sheet, and the negative axis is a cut.**
  - Two straight paths from above to x₀ = 1 − 0.05i (vertical, and at 60°, crossing at 1.00 and 1.03) were extrapolated from 15 nodes. Both give the second sheet 2κc₀𝒮Π^ρ(−1/x₀) to 4·10⁻¹² and 3·10⁻¹², within their node-halving errors.
  - The same values agree with M from the kernel integrals to 4·10⁻²¹.
  - The first sheet (principal root) is off by 3.5.
  - A vertical path across the negative axis to −0.5 − 0.05i extrapolates consistently (halving 4.5·10⁻⁵) but misses M below by 1.18: c₀(x) has its cut there.
  - Near the cut of −1/x (Re x < 0), at x = −0.3 − 0.05i: 2κc₀𝒮[E − Y](−1/x) equals M from the kernel integrals to 9·10⁻¹² (Y in 64 pieces) and 9·10⁻¹⁴ (256 pieces). This is still converging: Y on the straight segment is the badly conditioned quadrature round 6 warned about. The first sheet is off by 0.98.
  - At −2 − 0.1i the kernel integrals did not finish in 20 minutes, and −0.5 − 0.01i was not attempted. Near the negative axis the admissible lines are nearly flat (angles below 0.025 and 0.01), and each integrand evaluation needs long products.
- **v74's b_k computed exactly by my own Laplace expansion, to b₆₀.**
  - b₁, b₂, b₃ equal v74's closed forms to 10⁻¹²⁰.
  - b₄ = (19305935321 − 8631978080√5)/61440000 and the rest, through b₁₀, are in ℚ(√5) by integer relations checked to 10⁻¹⁹¹.
  - b₂₀ = 3714556.948, b₄₀ = 5.9965·10²⁴, as v74 says.
- **The Borel singularity is where v74 says; its constant is 1.018, not 1.03.**
  - Position: ratio test with Richardson gives 3.61855; Padé [16/16] and [20/20] of Σb_kζ^k/Γ(k + ½) give poles at −3.618924 and −3.618946. 11π²/30 = 3.618855.
  - Type: r_k = b_k(−A)^k/Γ(k + ½) tends to a constant, i.e. a simple pole of the Γ(k + ½)-Borel transform. In the usual variable that is a (1 + ζ/A)^{−1/2} singularity.
  - The constant: r_k rises to a maximum 1.02684 near k = 38 and then decreases like +0.38/k. Its limit, by least squares on k = 30…60 and 40…60, is C = 1.0171 and 1.0179.
  - v74's "≈ 1.03" (1.0268 at k = 40) is the value of r_k near its maximum, not the limit.
- **v86 §3 Remark 1 holds as stated.** At x = 0.3 − 0.6i, a = 0.37 + 0.1i, two generic α, four candidate pairings (α/x, v86's α/x + ¼ − 1/(4x), and their negatives): single directions fail by 0.5 to 6.2, the means over {d, 1/d} by 1.4 to 17. The set C₁ → C₁ of M4 holds there to 2.6·10⁻⁴⁰. (v89's explanation, a term τ(d)R_μ in each single Ĝ_d, is consistent with this; I did not test M7.)
- **Bringmann–Lovejoy–Rolen.** I read the paper through a summarising tool, not the PDF on screen.
  - Theorem 1.1 is a general existence statement. It gives Maass cusp forms G_{j,k,ℓ} of eigenvalue ¼ on a congruence subgroup with positive half q^α·F_j(k, ℓ; q^d), d = 1 for j = 1, 3. It names no α, matrix or multiplier.
  - The definitions of F₁, F₃ and of Φ_{a,b} in §2.3 agree with v85 §2 and with Lemma P74 of v95: the weights ρ_A, ρ_A^⊥, K₀(±2πQ(r)v), the phase e(Q(r)u + B(r, b)), and the prefactor sgn(t₂ − t₁).
  - The exponents 11/60, 59/60 and the matrix N are v85's and v95's own derivations, not quotations. Round 11 confirmed them exactly (Lemma P74 (iii), (iv) to Q⁴⁰⁰, Theorem 98 to 10⁻⁴⁰).

## Table

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v86 M6] Q → 1 | z = 0.7−0.4i, e^{0.6i}, −0.5+0.3i, 2+0.5i; ε ∈ [0.0126, 0.0251] (9 nodes) | 4 × 3 | Ĝ^{(2)}: 6.9·10⁻¹² … 5.6·10⁻¹⁰; Ĝ^{(1)} = Ĝ^{(3)} exactly, growing to 10²⁰ (equal to Ĝ^{(2)} at −0.5+0.3i) | holds (as v86) |
| 1.2 | [v86 M6, §0 item 8] Q → −1 | the same z; ε ∈ [0.00314, 0.00628] (9 nodes, 60 + 0.54/ε digits) | 4 × 3 | Ĝ^{(3)}: 4.6·10⁻¹⁰, 6.1·10⁻⁹, 1.4·10⁻¹¹, 2.7·10⁻³ (z = 2+0.5i: not converged, halving 9.5·10⁻³); Ĝ^{(1)} = Ĝ^{(2)} exactly; Ĝ^{(1)} − Ĝ^{(3)} = O(e^{−c/ε}) | Ĝ^{(3)} glues |
| 1.3 | [v86 M6, §0 item 8] Q → i | the same z; ε ∈ [0.00079, 0.00157] (5 nodes, up to 750 digits) | 4 × 3 | Ĝ^{(3)}: 7.8·10⁻⁸, 9.1·10⁻⁷, 7.4·10⁻¹⁰ (all three equal there), 2.1 at z = 2+0.5i (not converged, 4 vs 5 nodes 2.8); Ĝ^{(1)} = Ĝ^{(2)} exactly: off by 1.2·10⁻³, growing to 6·10⁸, equal, 7·10² | Ĝ^{(3)} glues |
| 1.4 | [v86 M4, now Thm via v90] the rest | x = −1.1−0.4i (4 a), 0.25−0.35i (5 a); 45 digits | 9 | 1.2·10⁻³⁸ (1→1, 2→3, 3→2); wrong cells 0.019 … 1.0 off the lattice | holds |
| 2.1 | [v51 Thm 33] below the negative axis | −0.05 − 0.002i, 60 digits | 1 | 2.5·10⁻⁶⁰ | holds |
| 2.2 | the same | −2 − 0.002i (40 digits), −1 − 0.001i (90 digits) | 2 | route T off by 5·10⁶⁸, 9·10¹²⁶ (loss > 108, > 216 digits) | dropped |
| 2.3 | the same, round 10's leftovers | −4 − 0.01i (60 digits); −20 − 0.08i | 2 | 1.1·10⁻³⁹; −20 − 0.08i not finished in 20 min | holds; one dropped |
| 3.1 | [v52 Lemma P5 (ii)] continuation across the positive axis | two paths to 1 − 0.05i (90°, 60°), 8 and 15 nodes | 2 | 4.3·10⁻¹², 2.7·10⁻¹² (= halving error of 8 nodes: 3·10⁻⁷ → 15 nodes) against Π^ρ and kernel; first sheet off by 3.5 | holds |
| 3.2 | the same, across the negative axis (control) | vertical to −0.5 − 0.05i | 1 | consistent extrapolation (4.5·10⁻⁵), off M by 1.18 | a cut, as expected |
| 3.3 | [v52 Lemma P5 (ii)] near the cut of −1/x | x = −0.3 − 0.05i; −2 − 0.1i; −0.5 − 0.01i | 1 (+2) | 8.7·10⁻¹⁴ (Y quadrature-limited, converging); first sheet off by 0.98 | holds at −0.3 − 0.05i; the two others dropped |
| 4.1 | [v74 Thm 69 (b)] b_k exact | k ≤ 60, 200 digits | 60 | b₁–b₃ = closed forms to 10⁻¹²⁰; b₄ … b₁₀ ∈ ℚ(√5) (relations to 10⁻¹⁹¹); b₂₀, b₄₀ as v74 | holds |
| 4.2 | [v74 §0 item 4] the Borel singularity | b₀ … b₆₀ | – | position 3.61855 (ratio), −3.61892, −3.61895 (Padé) vs 11π²/30 = 3.61886; simple pole in the Γ(k + ½) transform; constant C = 1.017–1.018 | holds, different constant (1.018, not 1.03) |
| 4.3 | [v74 §0 item 5] 𝔱 on the radius | – | – | – | dropped |
| 5.1 | [v86 §3 Remark 1] single directions | x = 0.3−0.6i, a = 0.37+0.1i, 2 α, 4 pairings | 16 | single 0.5–6.2, means 1.4–17 (fail); C₁ → C₁ 2.6·10⁻⁴⁰ | holds (the law fails as stated) |
| 5.2 | [v85 §2, v95 Lemma P74] against BLR Theorem 1.1, §2.3 | reading (summarising tool) | – | definitions agree; the exponents and the matrix are not in the paper | holds |
| 5.3 | [round 10, 1.4] the sign rule at even N | – | – | – | dropped |

## Dropped

| item | reason | what it would need |
|---|---|---|
| Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i | My route T (Theorem 38's series below the axis) loses more than 108 and more than 216 digits at the first two. One run at 65 digits did not finish in 30 minutes (with three other jobs on two cores). By every estimate −4 − 0.001i is worse. | Either a few hundred digits and some hours per point, or a route without the cancellation, e.g. the period integral along a path at a fixed distance from the axis with the root continued by hand (round 6's P_quad), whose cost does not grow with 1/\|Im τ\|. |
| Lemma P5 (ii) at −2 − 0.1i and −0.5 − 0.01i | Near the negative axis the admissible lines of v35 have angles below 0.025 and 0.01, so the kernel integral needs very long lines. Each evaluation of 1/Φ_b there takes products of a few hundred factors at 20 digits; one point did not finish in 20 minutes. | Kernel integrals by my Theorem 38 (series route) with c₀ = 0 below the axis, instead of quadrature; or more time. |
| Theorem 33 at −20 − 0.08i | Not finished at 60 digits in 20 minutes. | A longer run. Round 10's route T needed 142 s at −8 − 0.05i with 35 digits. |
| v74 §0 item 5 (𝔱 on the radius) | 𝔱 is defined through v72's frame, which I have not implemented. | 𝔱 from v72, then the same Laplace expansion. |
| The even-N sign rule of round 10, 1.4 | At even N there is no extra term of the odd-N kind. The expansion at ζ is multiplied by the dual factor 𝒪(ζ̄e^{−4π²/(N²w)}) (round 5), whose first coefficients −1, −i, e(−1/6), e(−p/8) at N = 2, 4, 6, 8 are known. The odd-N rule e((N − 3)(N + 1)p̄/(8N)) does not give them (N = 2: e(−3/16) against −1), but it is normalised by i·conj(c₀), which at even N belongs to a different object. | A statement of what the even-N analogue should be (which constant, normalised by what); then round 5's fits of the dual factor would test it. |

## Not tested

- Observation M7 of v89 (τ(d)R_μ), which explains 5.1.
- Bringmann–Lovejoy–Rolen in the PDF itself; Zwegers 2012 (not open access).
