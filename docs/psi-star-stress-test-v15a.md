# Stress test, round 15a: k = 1, the member y = q (Theorems 94, 92)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v15a.md`. This session also ran rounds 13 and 14.

Scripts: `psi_star/stress15a/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v85` … `v99`.

**Done:** Priority 1 in full, as tests and readings.
**Not done:** Priorities 2 and 3.

## Summary

**Nothing is violated, and the readings found no gap.**

- **Theorem 94 (a) holds exactly to Q⁶⁰⁰.** For every N = 0 … 24, the coefficient c_N of ζ^{2N} was built from the triple-sum definition, ½[Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ)] with t_k from its definition. It equals −(Q)∞Σ_{b≥N+1} Q^{(N+1)b}/(Q)_{N+b}.
  - Pitfall: t_k must be computed to precision N + k² + 2k, because it is multiplied by Q^{−k(k+2)/4}. My first run without this showed false failures from N = 9 on.
- **Theorem 94 (b), (c) hold exactly to Q³⁰⁰.** For k = −4 … 5, Ĝ(−Q^k) from its definition (the rule, the recursion of Θr, Hi, Tt) equals the double sums of (b). Also Ĝ(−1) = ½𝔐 and C(1) = −½(𝔐 + 𝔇). Control: weight 1 in place of ½ on the window fails.
- **Lemma P68** holds exactly for N ≤ 8 and N ≤ L ≤ N + 6.
- **Theorem 92 (Observation M7) holds to 10⁻²⁹** at four Q (including Q = 0.1 − 0.55i and 0.6·e^{2i}), three directions d and two z: 24 cases.
  - Control: λ_r(−d) in place of λ_r(d) (the other pairing of the direction) is off by at least 0.5 (relative).
- **Lemma P64** (R_μ as a bilateral series) holds to 10⁻³⁰, and **Lemma P65** (the connection at μ = Q^{1/2}) to 3·10⁻³⁰.

## Table

| Item | Test | Label |
|---|---|---|
| Lemma P68 | exact, 63 (N, L) | **holds** |
| Theorem 94 (a) | exact to Q⁶⁰⁰, N ≤ 24 | **holds** |
| Theorem 94 (b), (c) | exact to Q³⁰⁰, k = −4 … 5 | **holds** |
| Theorem 92 | 24 cases, 30 digits; control | **holds** (10⁻²⁹) |
| Lemmas P64, P65 | 24 / 8 cases | **holds** (10⁻³⁰) |

## Readings

**Theorem 94 and Lemma P68 (v92 §1). Read line by line. Holds.**
- Lemma P68: Euler's two series multiply to (xQ; Q)_N, a polynomial of degree N, so any truncation L ≥ N gives the value at x = 1. Correct.
- (a): the identity (m − k)(m + k + 2)/4 = (m − N)(N + 1) for m + k = 2N, the use of Euler's identity for t_k, and the change of variables a = N + 1, b = m − N are all right. The absolute convergence of Hi·Tt (t_k = O(Q^{(k+1)(k+2)/2})) is right.
- (b): the induction for Θr in both directions and the symmetry n ↦ 2k − 2 − n of θ_n at ζ = εQ^{k/2} are right. The window 0 ≤ n ≤ 2k − 2 corresponds to a + 1 − 2k ≤ b ≤ a − 1.
- (b) leans on Theorem 86 (c) of v85, which I did not re-read. I took the definition of Ĝ from it, and the exact agreement confirms the transcription.

**Theorem 92 (v90 §3) with Lemmas P65, P66. Read line by line. Holds.**
- Lemma P66: I redid the recursion c_k = (w/(rQ))·r^{k+2}(r^k − 1)·c_{k+2}. Then c₀ = 0; c_k = 0 for k ≥ 1 by divergence (the ratio grows like |r|^{−k}); and c_k = 0 below by descent.
  - The curves z = −w/(rd²) stay off the excluded set and cover the domain.
  - On a curve, the shift z → z/Q is d → rd. Correct.
- Lemma P65: the theta product j_r(x)j_r(−x) = j(x²)J_r²/J and the coefficient comparison by Euler's identity reduce the lemma to J_r = J·(r; r²)∞. Correct.
- Theorem 92 checks the three polar sets:
  - the spiral, allowed by Lemma P66;
  - d ∈ r^ℤ, by Lemma P65 and the residue (res) of m;
  - μ = 1, by the residue of 𝔢 and λ_r(±r^{−1/2}) = 1.

  These lean on Theorem 87 of v86, Theorem 90 of v89, (m3), (λ1), (λ2) and Lemma P51 of v83, which I did not re-read. The numerics confirm the conclusion directly.

## Not tested

- Priority 2: Theorems 90, 91 (with the wrong pairing), 93, 95, 96, Lemma P69, Theorem 107.
- Priority 3: Corollary 5 (the L-values) and the constants of Lewis–Zagier. The source is reachable (arXiv math/0101270, round 14b) but was not compared.
