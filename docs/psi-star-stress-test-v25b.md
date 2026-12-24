# Stress test, round 25b: the Bringmann–Lovejoy–Rolen block: v209, the Habiro congruences and radial limits (v249–v251), M21, v253

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–25a. Brief: `docs/psi-star-stress-test-brief-v25b.md`. Scripts: `psi_star/stress25b/` (README there). Output: `psi_star/stress25b/run_log.txt`. Branch: `stress-test-v25b`.

**Own code.** Nothing from `psi_star/v94` … `v141`, `v209`, `v249` … `v253` or `v271` was imported, copied or opened. That includes the check scripts.

**Tools.** numpy, mpmath, python-flint, and a small C kernel for the radial sums.

## Summary

- **Nothing is violated.** All of Priority 1 was done. Of Priority 2, M21 and v253 were done; the rest is listed under "Not tested".
- **v209, the vector of the second family.**
  - *The construction.* I built the 6k(k + 1) functions from the definitions of v209: lattice points of each class, weights w decided in integers, the twist e(B((n, ν), b)) = (−1)^{n−ν}. Theorem 219 (a), (c), (d) holds on my K₀-series to 7·10⁻²¹ for k = 1, 2, 3, which validates the construction (classes, weights, signs).
  - *Corollary 72 (b), the non-vanishing.* No u_{α,β} vanishes for k ≤ 8 (text: k ≤ 5).
  - *Observation M84 (a)* extends exactly to k ≤ 8: the coefficient vectors have full rank 12, 36, 72, 120, 180, 252, 336, 432 modulo 2³¹ − 1. For k = 7, 8 this needs frequencies up to |Q| = 16: with |Q| ≤ 6 the rank is only 328 and 412, because some u start at frequencies near 3.5 and 4.0.
  - *Observation M84 (b)* holds exactly for |n| ≤ 1920 (twice the text): all 160 + 80 + 80 coefficients agree, and no other frequencies occur. The overall sign agrees with sgn = +1.
- **Theorem 220.** The expansions at x₀ = 0, ½, ⅓ from above and below coincide, for k = 1, 2, 3 and two functions each (u_{(2k,1)} and 𝔳 + 𝔴 at (1, 1)).
  - I fitted a cubic in x − x₀ to 25 points on each side. The limits agree to 10⁻⁹–10⁻⁵ in 13 of the 18 cases. In the other five the agreement is 1–6·10⁻⁴, within 3× the residual of the fit.
  - The slopes agree to better than 10⁻³ relative.
  - At x₀ = 0 the limits are 2, 4 (k = 1), 2, 6 (k = 2) and 2, 10 (k = 3).
  - **The distance matters** (the slip noted in v209's check, here made quantitative): the term x⁻¹W·F(−1/x) is e^{−2π·Im(−1/x)/(16pp′)}. At the distance 10⁻³ used in v209 for k = 1 this is small, but for k = 3 it is not. My first run at 10⁻³/c² gave a "disagreement" of 0.2–1.1 for k = 3. At ε = 2π·0.7/(35·16pp′·c²) everything agrees.
- **v249–v251.**
  - *The congruences, exactly:*
    - Theorem 273 (a), (b) as identities in ℤ[q, 1/q] for M ≤ 36 (text 14);
    - Theorem 274 (1), coefficientwise in x, for M ≤ 28 (text 8);
    - Theorem 277 (1) for κ ≤ 12, M ≤ 18.
  - *The radial limits, at all 46 roots of unity of order ≤ 12, from the q-series:*
    - P₁ → −F₁(1/ζ) = 2P₁^term(ζ) and P₃ → F₃(1/ζ) = 2P₃^term(ζ) (factor 2), to 1.5·10⁻³ after extrapolation. The factor-1 alternative is ≥ 0.50 away.
    - G₁, G₃ at x = 0.5, 0.7i (factor 1) to 10⁻⁶.
    - u_{−κ} (κ ≤ 5) to 7·10⁻³ and V_{−κ} (κ ≤ 5, factor 1) to 1.3·10⁻².
    - Corollary 113 (the finite sums) to 10⁻¹².
- **A pitfall worth recording.** In plain double precision the products (Q)_n·h_n first become astronomically small (about e^{−c/t}) and then grow back. Summed naively they underflow to 0, and the "second copy" of the sum is lost. My first run then gave exactly half the limit at ζ = 1: 0.5 instead of 1, for t ≤ 5·10⁻⁴. This is the factor-2 phenomenon of v250, produced by underflow. The check of v249 records the same kind of slip. With the products carried in log scale (the C kernel), the sums agree with a 60-digit mpmath summation to 10⁻¹¹ at ζ = 1 and 6·10⁻¹⁰ at ζ = e^{2πi/7}, t = 5·10⁻⁴.
- **Priority 2.**
  - M21: all four formulas exactly to p¹²⁰⁰ (text p²⁴⁰).
  - v253: Theorem 281 and Corollary 114 for every m ≤ 20 (text m ≤ 12), every primitive root, every choice of x₂ and γ (53 532 cases), to 2·10⁻³⁷.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v209 construction | Theorem 219 (a), (c), (d) on my K₀-series, k ≤ 3, two τ | **holds** (7·10⁻²¹) |
| 2 | v209 Corollary 72 (b) | no u_{α,β} = 0, k ≤ 8 | **holds** |
| 3 | v209 Observation M84 (a) | rank 6k(k + 1) mod 2³¹ − 1, k ≤ 8 | **holds** (frequencies to \|Q\| = 16 needed for k = 7, 8) |
| 4 | v209 Observation M84 (b) | u_{(2,1)}, u_{(1,1)}, u_{(3,1)} against T(n), \|n\| ≤ 1920 | **holds** (all 320 coefficients) |
| 5 | v209 Theorem 220 | k = 1, 2, 3; x₀ = 0, ½, ⅓; two functions; cubic fits above and below | **holds** (within the fit accuracy) |
| 6 | v249 Theorem 273 | identities, M ≤ 36 | **holds** |
| 7 | v250 Theorem 274 (1) | two-variable congruences, M ≤ 28 | **holds** |
| 8 | v251 Theorem 277 (1) | κ ≤ 12, M ≤ 18 | **holds** |
| 9 | v249 Corollary 113 | finite sums at 46 roots | **holds** (10⁻¹²) |
| 10 | v250 Theorem 275 (2), (3) | radial limits of G₁, G₃ (\|x\| < 1) and P₁, P₃ (x = 1) | **holds** (factor 1 and factor 2 as stated) |
| 11 | v251 Theorems 276 (3), 277 (2) | radial limits of u_{−κ}, V_{−κ}, κ ≤ 5 | **holds** (factor 2 and factor 1 as stated) |
| 12 | v113 Observation M21 | four formulas to p¹²⁰⁰ | **holds** |
| 13 | v253 Theorem 281, Corollary 114 | m ≤ 20, 53 532 cases | **holds** (2·10⁻³⁷) |
| 14 | v251 Theorem 278; v271; M11–M14, M17, M23, M24, M27, v128 | — | **could not test** (see Not tested) |

## Details

**The K₀-series** (`blr209.py`).
- For a class with X₀ = 4p·x₁ and Y₀ = 4p′·x₂, the lattice points are enumerated with numpy in the two cones p′|X| ≥ p|Y| (Q > 0) and |X| ≤ |Y| (Q < 0), up to |Q| ≤ T.
- The weight is 1 inside a cone and ½ on its boundary. The twist of U is (−1)^{n−ν}. Coefficients are kept exact in ½ℤ.
- Theorem 219 is evaluated with mpmath Bessel K₀ at τ = 0.3 + 0.9i and −0.4 + 1.1i: (a) u(−1/τ) = C·𝔳(τ), (c) 𝔴(−1/τ) = K·𝔴(τ), (d) u(τ + 1) = e(Q(a))u(τ).
- The rank is computed by Gaussian elimination modulo 2³¹ − 1 on the coefficient vectors of the 6k(k + 1) functions u, 𝔳 + 𝔴, 𝔳 − 𝔴.

**Theorem 220** (`blr209_b.py`).
- F_g is summed over all frequencies with e^{−2π|m|·Im x} > e^{−40}, up to 1.46·10⁶ for k = 3 at x₀ = ⅓.
- The points are x₀ + ε·s·e^{±iθ}, with s ∈ {0.4, …, 1} and θ ∈ {π/4, …, 3π/4}.
- Selected limits:
  - x₀ = ½: 1.7320508 + 1.0000000i for u_{(2,1)} (k = 1), the same from both sides to 9·10⁻¹⁰;
  - x₀ = ⅓, k = 3: −5.2184 + 6.0639i (u_{(6,1)}) from both sides, to 2.6·10⁻⁴; the fit residual there is 9·10⁻⁵.

**Radial limits** (`p1_radial.py`).
- For each root of order m: t = t₀/2^k, k = 0, …, 5, with t₀ = min(0.004, 0.08/m²). Each series is summed to n = 80/t, and the result is extrapolated by a least-squares cubic in t.
- The error of the P₁ limit grows with the order: 4·10⁻¹¹ (m = 1), 10⁻⁷ (m = 2), 8·10⁻⁶ (m = 3), …, 2·10⁻³ (m = 10, 12). The asymptotic regime starts later for larger m.
- u_{−κ} is obtained from u₀ = −P₁ and u_{−1} = −Q·P₃ (Corollary 7 of v102) by the three-term relation. So its test also checks that the terminating sums satisfy the same relation.
- V₀ and V_{−1} come from the Habiro forms of σ*, σ (as in v251 §3) and the recurrence.

**Habiro congruences** (`p1_habiro.py`).
- Laurent polynomials are stored as q^{−s}·P(q) with python-flint fmpz_poly. A congruence modulo (q)_M or (q²; q²)_M is checked as P mod D = 0, since q is a unit modulo D.
- *My slip:* in the first run of Theorem 277 (1) I wrote (−q)^{n+1} instead of q^{n+1} in σ^{(2M)}(−q) = 1 − Σ q^{n+1}(−q; −q)_n, and the test failed. It is correct as printed.

**v253** (`p2_v253.py`). x₁ is uniform in the square [−0.9, 0.9]², seed 25. Both checks are relative.

## Readings

No proof was read line by line in this round. The definitions of v209 §0 and of v95 §1 (Zwegers' functions, as quoted) were checked through Theorem 219 (row 1).

## Not tested

- **v251 Theorem 278** (all k, both families). It needs the truncated lattice values of v154 Corollary 29 at level M + c; not built.
- **v271** (Lemmas P366–P368, Corollary 138, Observations M112, M113): not started.
- **Priority 2, the observations of v101–v136:**
  - M11–M14 to Q¹²⁰⁰ (this needs the negative cone sums of the first family);
  - M17 (v109), M23 (v116), M24 (v119): this needs U, V of v117–v119 and the chain under them;
  - M27 (v136);
  - the closed forms of v128.

  None of these was started.
- **Priority 3** (what rounds 13–16 left out): not started.
