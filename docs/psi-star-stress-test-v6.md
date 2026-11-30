# Stress test, round 6: addenda v49–v56 (Proposition K′, the period integrals, the other sides, order 3, general z)

30 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v6.md`. Subjects: `docs/addendum-v49.md` … `docs/addendum-v56.md`. Scripts: `psi_star/stress6/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v51`–`v56` (check scripts included). I reused my own code of rounds 4 and 5 (`psi_star/stress4/`: kernel and state integrals, Φ_b, the round-4 formula for ψ; `psi_star/stress5/`: own fitted expansions).

Done in the suggested order: Priorities 5, 6, 1 in full, Priority 7 in part, Priority 4. **Not done: Priorities 2 and 3** (see the last section).

## Summary

**Nothing is violated. Theorem 33, Proposition P7 and Proposition K′ hold at every edge I could reach, and every proof I read is right, including the root bookkeeping near the cuts.**

- **The period integrals (P5): all hold.**
  - Theorem 33 (N = P) and Lemma P3 (ii): at 22 points, from both sides of the negative real axis (Im τ = ±0.001 … ±0.1), near the positive axis from below, |τ| = 0.014 and |τ| = 50. Three independent evaluations: N from my round-4 kernel integrals (or from the q-series above the axis), P from my own quadrature with the root continued by hand, and the theta series of Lemma P3. Worst 7.8·10⁻¹⁸ (q-series at τ = −2 + 0.02i, where the series is slow), otherwise ≤ 1.1·10⁻¹⁹.
  - Corollary B: the S-law and T-law of Φ̃ − R to 7·10⁻²¹ at six τ down to Im τ = 0.25; ∂/∂τ̄ to 6·10⁻¹¹ (central differences, h = 10⁻⁶). Without R the S-law fails by 0.16–0.38, so the test has teeth.
  - Lemma P5, Lemma P6 (ii), Theorem 34: on both sides of both real half-axes at distance 0.01–0.1, at |x| = 0.03 and |x| = 5, to ≤ 1.3·10⁻²⁰. The first sheet at −1/x is off by 0.9–3.1 below the axis, as Lemma P5 (ii) says it must be.
- **The other sides (P6): all hold.**
  - The law (Q2) of the χ-pair from the q-series against −3κJ₀Π(2u), at nine u including Im u = 0.05: ≤ 1.2·10⁻²⁰.
  - Theorem 35 (i) below the axis at nine u including Im u = −0.001: ≤ 2.5·10⁻¹⁹. Theorem 35 (iii) for f₀, f₁ from the kernel integrals at six x: ≤ 1.1·10⁻²⁰.
  - **The 2/3 is real.** The defining series of χ₀, χ₁ summed outside the disc give 2 − A, −q·B (to 3·10⁻²¹), and that pair does not satisfy the continued law: it satisfies it with ⅔N_χ (residual exactly N_χ/3 at every point). By uniqueness it cannot be the other side.
  - Order 3: (W3) from the q-series of f and ω at eight τ, Theorem 36 below the axis at nine τ, f⋆(1/q) = 2ψ(q) and f⋆ = f: all ≤ 1.2·10⁻¹⁹.
- **Proposition K′ (P1): holds.** Both identities at 21 points, with |p| up to 0.954, Re x down to −3.5, and q near −1, i, e(1/3) and e(1/5). Worst 6.7·10⁻²⁹ (at |p| = 0.954). With the principal power P^{3/4} instead of e^{−3πi/(2x)} the identity fails by 0.2 to 2.4 at 10 of the 21 points. So the pitfall is real, and v49 handles it correctly.
  - J₂ has the series S(−w) through w⁵ exactly and consistently at w⁶, at eight w.
- **General z (P7, partial): holds.** Turning the line from b·L* to round 4's line changes I(a/b) by ≤ 3·10⁻²⁴ at eight points. (M1) and (M2) hold to 3·10⁻²⁶ (5·10⁻²⁴ at x = 0.1 − 0.05i). (★) is exact to q¹⁵⁰⁰.
- **The Bessel series (P4): converge, and the full sums change nothing.**
  - The ratio of consecutive terms tends to −1/8 at q = 1 and e(1/3), and to ½ at q = −1, as v49 §6 says.
  - The part of the primary terms beyond the coefficients v48 used is at most 1.0·10⁻⁸ at round 5's 31 rounding failures. None of them changes.

---

## Table

### Priority 5: the period integrals (v51, v52)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 5.1 | [v51 Lemmas P1 (ii), P4; v53 law of h] transformation of the theta vectors | both sides by series | 6 | 5.7·10⁻²⁶ | holds |
| 5.2 | [v51 Thm 33] N = P above the axis near the negative real axis | τ = −2 + 0.02i, −0.5 + 0.01i, −8 + 0.1i, −1 + 0.001i; N from the q-series (the kernel integrals cannot reach this region; 5.11) | 4 | 7.8·10⁻¹⁸ (series-limited) | holds |
| 5.3 | [v51 Thm 33] N = P below the axis | τ = 0.5 − 0.01i, 3 − 0.05i, 0.01 − 0.01i, ±30 − 40i, −2 − 0.3i, −2 − 0.6i, −0.5 − 0.1i, −0.5 − 0.25i, −8 − i, −8 − 3i; N from the kernel integrals | 11 | 2·10⁻²⁰ | holds |
| 5.4 | [v51 Thm 33] small and large \|τ\| above | 0.01 + 0.01i, ±30 + 40i | 3 | 4.8·10⁻²⁰ | holds |
| 5.5 | [v51 Lemma P3 (ii)] ½Θ̂ − ½c𝒮Θ̂(−1/τ) = P below the axis | the 15 points below the axis, including −2 − 0.02i, −0.5 − 0.01i, −1 − 0.001i | 15 | 6.8·10⁻¹⁹ (τ = −1 − 0.001i) | holds |
| 5.6 | [v51 Thm 33 proof] the root on the path; the decomposition into the axis plus twice the cut | the root continued by hand; sign of the cut term fixed at τ = −1 − i against a ray path | 1 | 6·10⁻¹⁴ (quadrature) with sign +, 2.0 with sign − | as claimed |
| 5.7 | [v51 Cor B] Ĥ(τ) = (−iτ)^{−1/2}𝒮Ĥ(−1/τ), Ĥ(τ+2) = diag·Ĥ(τ) | τ = i, 0.3 + 0.9i, −0.45 + 0.95i, 0.2 + 0.25i, −0.9 + 0.3i, 0.1 + 3i | 6 | 6.8·10⁻²¹; without R: 0.16–0.38 | holds |
| 5.8 | [v51 Cor B] ∂Ĥ/∂τ̄ = −κ(2i Im τ)^{−1/2}·conj ĝ(τ) | the same 6 τ, central differences | 6 | 6.2·10⁻¹¹ (= h²) | holds |
| 5.9 | [v52 Lemma P5 (i)] M = 2κc₀𝒮Π(−1/x) above | x = 0.5 + 0.05i, 0.5 + 0.01i, 2 + 0.1i, 0.05 + 0.02i, 0.6 + 0.5i, −0.5 + 0.05i, −0.5 + 0.01i, −2 + 0.1i, −3 + 4i | 9 | 1.3·10⁻²⁰ | holds |
| 5.10 | [v52 Lemma P5 (ii)] below: M = 2κc₀𝒮Π^ρ(−1/x) (Re x > 0), = 2κc₀𝒮[E − Y](−1/x) | x = 0.5 − 0.05i, 0.5 − 0.01i, 2 − 0.1i, 0.05 − 0.02i, 0.6 − 0.5i, −0.5 − 0.05i, −2 − 0.1i, −3 − 4i | 8 | Π^ρ: 4.2·10⁻²¹; E − Y with Y on the straight segment: quadrature-limited, converging (2 − 0.1i: 1.6·10⁻², 1.2·10⁻³, 9.9·10⁻⁶ with 16, 128, 512 pieces) | holds |
| 5.11 | the same, x = −0.5 − 0.01i | round-4 kernel integral does not converge there ("line too long") | 1 | – | could not test |
| 5.12 | [v52 Thm 34] 2κc₀𝒮Y(−1/x) = −(Θ_B, Θ_A)(4x) | Re x > 0: x = 0.5 − 0.05i, 0.5 − 0.01i, 2 − 0.1i, 0.02 − 0.02i, 3 − 4i, 0.6 − 0.5i | 6 | 5.4·10⁻²¹ | holds |
| 5.13 | [v52 Thm 34] ψ₀° = −½A(Q²), ψ₁° = −½Q·B(Q²), ψ° from the kernel integrals with the other side of φ (independent of Y) | x = 0.5 − 0.05i, 0.5 − 0.01i, 2 − 0.1i, ±0.5 − 0.05i, −2 − 0.1i, ±0.02 − 0.02i, ±3 − 4i, 0.6 − 0.5i | 10 | 1.4·10⁻²⁰; at ±3 − 4i ψ₁ to 8·10⁻¹³ relative, 5·10⁻²³ absolute (ψ₁° ≈ 6·10⁻¹²) | holds |
| 5.14 | [v53 Lemma P6 (ii)] M(x) = 2κJ₀Π(4x) on the cut plane | the 16 points of 5.9, 5.10 | 16 | 1.3·10⁻²⁰ | holds |
| 5.15 | proofs read | Lemma P2 (partial fractions, Abel bounds, both interchanges); Theorem 33 second half (the argument sum in (−π, 2π)); Lemma P3 (ii); Corollary B; Lemma P5 (ii) (the region between the paths avoids the cut of ρ); Theorem 34 (constant −1, 𝒮² = 1); Lemma P6 | – | no error found | correct |

### Priority 6: the other sides (v53, v54)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 6.1 | [v53 §3] law (Q2) of Ξ = (𝔮^{71/120}χ₁, 𝔮^{−1/120}(χ₀ − 2)) with N_χ = −3κJ₀Π(2u); χ by direct summation | u = i, 0.3 + 0.9i, −0.45 + 0.6i, 0.2 + 0.1i, −0.5 + 0.05i, 0.05 + 0.05i, 3 + 0.2i, −7 + 0.3i, 0.1 + 2.5i | 9 | 1.2·10⁻²⁰ | holds |
| 6.2 | [v53 Thm 35 (i)] −(3/2)(Θ_B, Θ_A)(2u) satisfies the continued law | u = 0.5 − 0.6i, ±0.4 − 0.02i, ±2 − 0.05i, ±0.01 − 0.01i, 5 − 7i, −1 − 0.001i | 9 | 2.5·10⁻¹⁹ (−1 − 0.001i) | holds |
| 6.3 | [v54 §2] the q-series outside of χ₀, χ₁ | X = 1.3 + 0.6i, −0.9 + 1.1i, 0.2 − 1.5i, 1.02 + 0.05i, −1.03 + 0.02i | 5 | = 2 − A, −q·B to 8·10⁻¹⁹; ≠ the law's value (0.09–1.6) | holds |
| 6.4 | [v54 §0 item 3] is the q-series outside a solution of the law? | the 9 u of 6.2 | 9 | no: residual = N_χ/3 at every point (0.3333) | as claimed (2/3 is real) |
| 6.5 | [v53 Thm 35 (iii)] f̂° = M − c₀𝒮Θ^{AB}(−1/x) = (Θ_B, Θ_A)(4x), M from the kernel integrals | x = 0.6 − 0.5i, ±0.5 − 0.05i, 2 − 0.1i, 0.05 − 0.02i, −3 − 4i | 6 | 1.1·10⁻²⁰ | holds |
| 6.6 | [v53 Thm 35 (ii)] F₀, F₁ | a definition (linearity); no independent law of the F-pair in the project | – | – | not testable as stated |
| 6.7 | [v53 Prop. P7, Thm 35 (i)] proof read | existence (P3 generalised), uniqueness (c(u)c(−1/u) = −1 below), completion, k·e^{πi/4}√60 = −3/2, J₀𝒮 = −𝒮J₀, (𝒮J₀)² = 1 | – | no error found | correct |
| 6.8 | [v54 Lemma P8, (W3)] law of h₃; F₃ − (−iτ)^{−1/2}ρ₃F₃(−1/τ) = N₃, f, ω by direct summation | τ = i, 0.3 + 0.9i, 0.45 + 0.7i, −0.4 + 0.1i, 0.2 + 0.05i, 2.5 + 0.2i, −6 + 0.3i, 0.05 + 0.05i | 2 + 8 | 1.2·10⁻¹⁹ | holds |
| 6.9 | [v54 Thm 36] the vector (2Q^{1/24}ψ(Q), …) below the axis | τ = 0.4 − 0.7i, −0.3 − 0.9i, ±0.5 − 0.02i, ±3 − 0.1i, ±0.02 − 0.02i, 4 − 6i | 9 | 3.3·10⁻²⁰ | holds |
| 6.10 | [v54 §2] f⋆(1/q) = 2ψ(q); f⋆ = f inside | X = 1.3 + 0.6i, −0.9 + 1.1i, 1.01 + 0.03i; q = 0.5 + 0.3i, −0.7 + 0.2i | 5 | 6.9·10⁻²¹ | holds |
| 6.11 | (W3) against a printed source | Watson 1936 / Zwegers 2001 not in reach | – | – | could not test (6.8 is a test from the q-series instead) |

### Priority 1: Proposition K′ (v49 §3)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | proof | Proposition J at k = 0, 2 (sign patterns), the 2 × 2 inversion, det = E₀E₂ − O₀O₂ from Theorem 32 (c) at ζ = i, E₂ = A(P), O₀ = iP^{3/4}B(P) with n = 2k, 2k + 1 | – | no error found | correct |
| 1.2 | 𝒪 = E₂J₀ + O₀J₂ and G(−1; q) = O₂J₀ + E₀J₂, J by quadrature | x = 0.3 + 0.8i, 1 + i, 3 + 0.5i, 4 + 1.5i, −2 + 0.4i, −0.7 + 0.3i, 0.7 + 0.12i, −1.3 + 0.15i, 2.5i, 0.05 + 0.08i, −3.5 + 0.9i, 2 + 0.06i (\|p\| = 0.954), 10 + 5i, 0.02 + 0.3i | 14 | 6.7·10⁻²⁹ | holds |
| 1.3 | the same with q near other roots of unity | x = 1 + 0.05i, 1 + 0.02i (q near −1, \|q\| = 0.94), ±0.5 + 0.05i (i), 2/3 + 0.04i (e(1/3)), 0.4 + 0.04i (e(1/5)), −1 + 0.05i | 7 | 3.1·10⁻²⁷ | holds |
| 1.4 | the same with x = −2 + 0.06i, −1 + 0.03i | the quadrature line of round 4 does not converge | 2 | – | could not test |
| 1.5 | P^{3/4} = e^{−3πi/(2x)} (pitfall) | the 21 points, principal power instead | 21 | fails by 0.2–2.4 at 10 points (Re x < 0, or q near a root of unity) | as claimed |
| 1.6 | [v49 §3] J₀ ~ c₀e^{E/w}S(w), J₂ ~ c₀e^{−E/w}S(−w) | w = 0.2, 0.2e^{±0.5i}, 0.12e^{i}, 0.1, 0.1e^{−1.2i}, 0.08e^{0.3i}, 0.06; S to w⁴ | 8 | (ratio − S₄)/w⁵ is c₅ + c₆w for J₀ and −c₅ + c₆w for J₂: sum/w = 0.022, 0.020, 0.020 at w = 0.2, 0.1, 0.06 | holds |

### Priority 7: general z (v55, v56), partial

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 7.1 | [v55 §1] I(a/b) along b·L* = along round 4's line (turning the line) | (x, a) = (0.3 − 0.8i, 0.37), (−0.5 − 0.6i, 0.2 + 0.1i), (0.8 − 0.5i, 1), (2 − 0.3i, ½), (−2 − 0.3i, ¼), (0.05 − 0.1i, 0.7), (0.3 − 0.8i, 0.3 + 0.6i), (4 − 3i, 0.1) | 8 | 3.2·10⁻²⁴ | holds |
| 7.2 | [v55 §1] (M1), (M2) | x = 0.3 − 0.8i, −1.5 − 0.2i, 2 − 0.15i, 0.1 − 0.05i, −0.4 − 1.5i; c real and complex | 5 | 4.8·10⁻²⁴ | holds |
| 7.3 | [v55 §0 item 6] (★) | integer power series | to q¹⁵⁰⁰ | exact | holds |
| 7.4 | Theorems 37, 38; Corollaries E, F; Lemma P10; c₀ near the ends of its range; a near the poles | – | – | – | not tested |

### Priority 4: the Bessel series (v49 §6)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 4.1 | ratio of consecutive terms → E/S | q = 1 (80 own coefficients): −0.1218 at j = 78, n = 10 (→ −1/8); q = e(1/3): −0.119; q = −1: 0.483 (→ ½); n = 10, 500, 2000, 5986 | 16 | as claimed. Also c_{j+1}/(j·c_j)·E = −0.1250 (q = 1), 0.50002 (q = −1) | holds |
| 4.2 | q = i | own coefficients usable only to j ≈ 40 (the last ones are fit noise) | – | ratio 0.47 at j = 34 | holds as far as tested |
| 4.3 | full sum against v48's truncated one at round 5's 31 rounding failures | primary terms Z₁ … Z₁₂, tail beyond v48's number of coefficients | 31 | change ≤ 1.0·10⁻⁸ | no rounding failure changes |

---

## Findings, by how much depends on them

1. **Theorem 33 and its consequences stand at the edges (5.2–5.8, 5.15).** The sign of the root on each piece of the path is right on both sides of the negative real axis, and the decomposition "imaginary axis plus twice the cut" has sign + (the other sign is off by 2.0). Corollary A (via Lemma P3) and Corollary B hold, and Corollary B is not trivial at the points tested (without R the S-law fails by 0.16–0.38).
2. **Lemma P5 (ii) and Theorem 34 stand (5.9–5.14).** The second sheet is what M is below the axis: Π^ρ agrees to 4·10⁻²¹, the first sheet is off by order 1. The form of v53, M = 2κJ₀Π(4x), holds on both sides. A numerical warning for anyone checking these lemmas: Y along the straight segment 0 → −τ′ is a badly conditioned quadrature near the real axis, because g^{AB} oscillates there. With 4 pieces the error is 10⁻¹ at x = 0.5 − 0.01i, and with 512 pieces it is still 10⁻⁵ at x = 2 − 0.1i. The path through Π^ρ (imaginary axis) is fine.
3. **Proposition P7 and Theorem 35 stand, and the 2/3 is genuine (6.1–6.7).** The q-series outside of χ₀, χ₁ satisfies the law with ⅔N_χ, so it is not a solution of the continued law, and Theorem 35 (i) is the solution. I found no convergent q-series representation of χ₀ with the law's value. Through Ramanujan's relations χ₀ = 2F₀ − φ₀(−q) the series of F₀ and φ₀ diverge term by term outside the disc. I did not try Hecke-type double sums.
4. **Proposition K′ stands (1.1–1.5), including at |p| = 0.95 and near the roots of unity −1, i, e(1/3), e(1/5).** "P^{3/4} = e^{−3πi/(2x)}" is necessary: the principal power breaks the identity at half the points.
5. **J₂ ~ S(−w) (1.6):** consistent with v50 §4 through the sixth coefficient. The sum of the two normalised residuals is 2c₆w with the same c₆ at three |w|.
6. **Order 3 (6.8–6.10):** (W3) holds from the q-series, so the quotation from memory is right at least numerically. Theorem 36 holds below the axis, including near both real half-axes.
7. **Minor numerical limits:**
   - the round-4 kernel and state-integral lines do not converge within Im x ≈ ±0.05 of the negative real axis (5.11, 1.4); there I used the q-series above the axis, and below nothing;
   - for q = i my own fitted coefficients degrade beyond j ≈ 40 (4.2).

## Not tested

- **Priority 2 (the complete expansion at q = 1, A and B separately, a third exponential, the sign rule at N = 3, 5, 7):** not done; time.
- **Priority 3 (the Habiro test, GSWZ §1.6–1.7, the figure-eight coefficients, the traces):** not done; time. The GSWZ reading also needs the paper.
- **Priority 7:** Theorems 37, 38, Corollaries E, F, Lemma P10, the points with c₀ near −½ and 3/2 and a near the poles; only the line, (M1), (M2) and (★) were tested.
- **Priority 5:** comparison with Dabholkar–Murthy–Zagier §9.5 (needs the paper and their normalisation). Theorem 33 directly below the negative real axis within |Im τ| < 0.1, because no independent evaluation of N reaches there; Lemma P3 (ii) was tested there.
- **Priority 6:** (W3) against a printed source; F₀, F₁ beyond their definition.
