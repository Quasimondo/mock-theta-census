# Stress test, round 26c: v243 (Theorems 261, 262, Lemma P328) and the z-family paper at the edges

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–26b. Brief: `docs/psi-star-stress-test-brief-v26c.md`. Scripts: `psi_star/stress26c/` (README there). Output: `psi_star/stress26c/run_log.txt`. Branch: `stress-test-v26c`.

**Own code.** Nothing from `psi_star/v231` … `v246`, the paper's `anc/` and `review/`, or `psi_star/stress24c`, `stress24d`, `stress25c`, `stress25d` was imported, copied or opened. That includes my own code of 25c and 25d: Faddeev's function, the contours and the Padé constructions were written again. The reports of 25c and 25d were read.

**Tools.** python-flint (fmpz_poly over ℤ and pairs for ℤ[ω₃], arb), numpy, mpmath.

## Summary

- **Nothing in the theorems is violated.** All of Priority 1 was done. Priorities 2 and 3 were not. One statement of my own 25d report (a proposed text change) was wrong in a phase; the corrected law is below.
- **v243 Lemma P328 (c), the Eisenstein resonance:**
  - For χ (d with gcd(d, 6) = 1) and ρ (d = 2p, 3 ∤ d), the exact Φ_d-valuations of Q_M(z_M), P_M(z_M) in ℤ[ω₃][q] were computed for M = 6, 12, …, 36. That is 168 valuations; the 18 Dec check went to M ≤ 24.
  - None is below the bound ⌈⌊M/p⌋/2⌉ resp. ⌊M/(2p)⌋. **Every one equals it**: the bounds are exact here.
  - Without the resonance (χ with z₀ = −q), Φ₅ and Φ₇ do not divide Q_M at all.
- **Theorem 262**, f, ω, χ, ρ, M ≤ 36:
  - g_M = g^{(0)}g^{(1)} divides B_{M,M} and A_{M,M}.
  - gcd(B, A)/g_M is a constant in every case: g_M is all of the common content.
  - deg B = deg A = (5δ/2)M² + O(M). deg g_M/M² is 0.178, 0.336, 0.111, 0.216 at M = 36, against 1/6, 1/3, 5/48, 5/24 (the excess is O(1/M)).
  - The Rogers–Fine forms of Step 1 agree with the definitions to 10⁻⁶⁰.
  - The linear forms were computed exactly (b^D B(1/b), b^D A(1/b) as Eisenstein integers) at b = 2, −2, 3, −3, −5, −7, M ≤ 30:
    - g_M(b) divides them;
    - log_{|b|}|B(1/b)| is constant in M;
    - log_{|b|}|L_M| = −EM² + O(M);
    - the finite-M exponents at M = 30 are 2.91–2.93 (f), 2.95–2.97 (ω), 3.05–3.09 (χ), 3.10–3.13 (ρ), rising towards 3, 3, 168/53, 168/53.
- **Theorem 261 (a)–(e), an interval certificate.**
  - I computed C(κ) exactly from the step functions of the proof: on (0, 2) finitely many terms plus κ² times a closed-form tail.
  - Exact pieces around κ\*, everything in python-flint arb: the minimum of μ on each piece is μ\* at κ\* (to 10⁻⁵⁷).
  - Elsewhere on (0, 60], with monotone interval bounds, μ − μ\* ≥ 0.0079 (a), 0.0124 (b), 0.0855 (d), 0.0542 (e). Beyond that, μ grows.
  - So κ\* = 3/2, 3/2, 1 and 0.9347817951… are the unique global minima, with the values 2.2828044509…, 2.8420351912…, 7/3 and 6.5037980901…. (c) is elementary; it was checked on a grid.
  - C(κ) agrees with deg g_M/M² by direct summation at M = 4000 (to the O(log M/M) term).
- **Theorem 261 (f) (negative base),** for (a) Euler's product and (b) σ\*, with the Padé data of v239 Lemma P320 and the iteration, at b = −2, −3, −5, −7 (and 2, 3), M ≤ 30:
  - g_M divides B and A.
  - log_{|b|}|B(1/b)| is constant.
  - The exponents at M = 30 are 2.2474–2.2501 (Euler) and 2.802–2.808 (σ\*), below and rising towards 2.2828, 2.8420. The values at b = 2 match those of v239's check and of 25c.
- **The paper, Theorem 2.5 near a = 0:** Π(1 + ρ₁) was obtained from Theorem 2.4, with J and I(a/b) computed by quadrature (see Details).
  - At a = 0.002: sup X|ρ₁| = 309.4 at X = 520. At a = 0.005: 124.3 at X = 208.
  - Against the law of 25d, |W|π/(e·Vol(z)): 309.2 at X = π/Vol = 520, and 123.7 at X = 208. Against 0.62/a: 310 and 124.
  - At X = 4000: X|ρ₁| = 1.152 for a = 0.005; 3.17 for a = 0.002, still in the tail of the bump (predicted X|W|e^{−2κ} = 2.94).
  - **The bump term is −W·z^{X/2}·e^{3πiX/5}·e^{−2κ}, not −W z^{X/2} e^{−2κ}** as I wrote in 25d. The extra fifth root of unity e^{3πiX/5} (X even) is independent of a. It was invisible in 25d because all X used there had X/2 ≡ 0 mod 5.
  - With it, R = (ρ₁ − (e^{t/6} − 1))/(We^{−2κ}) has |R| = 0.999–1.004, and its phase agrees with the law to ≤ 0.003π, wherever the term dominates.
- **Near a = 1:** X|ρ₁| = 1.1520 (a = 0.98) and 1.1524–1.1527 (a = 0.95) for every X from 100 to 1600. No bump: the constant stays 1.15. Xρ₂ = 0.022 and 0.054.
- **Theorem 2.3 (ii) at complex x** (a = 0.02, 0.05, 0.95, 0.98; arg x = π/12, π/6, π/3; |x| = 0.02, 0.01, 0.005, 0.002):
  - (ratio − 1)/|t| converges in all twelve cases. Its modulus is 0.012–0.020, as at |x| = 0.01 in 25d; at 0.02 and 0.01 the values agree with 25d to all printed digits.
  - The modulus does not depend on arg x to three digits, so ratio = 1 + c₁(a)t + … with one complex constant per a.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v243 Lemma P328 (c) | exact valuations, χ, ρ, M ≤ 36 | **holds** (bounds attained) |
| 2 | v243 Lemma P328 (b), Theorem 262 (divisors, gcd, degrees) | exact, M ≤ 36 | **holds** |
| 3 | v243 Theorem 262, linear forms | b = ±2, ±3, −5, −7, M ≤ 30 | **holds** |
| 4 | v243 Theorem 261 (a)–(e) | interval certificate (arb) | **holds** |
| 5 | v243 Theorem 261 (f) | Euler, σ\* at b = −2, −3, −5, −7, M ≤ 30 | **holds** |
| 6 | paper Theorem 2.5, a = 0.002, 0.005, X ≤ 4000 | via Theorem 2.4 | **holds**; C(a) ≈ \|W\|π/(e·Vol) ≈ 0.62/a; bump term −W z^{X/2} e^{3πiX/5} e^{−2κ} |
| 7 | paper Theorem 2.5, a = 0.95, 0.98, X ≤ 1600 | via Theorem 2.4 | **holds** (X\|ρ₁\| = 1.15) |
| 8 | paper Theorem 2.3 (ii), \|x\| ≤ 0.002 | bilinear form | **holds** |
| 9 | v233 Corollary 98; v234 M97 (b); v237 M99 (b) and valuations; growth at m = 45; g₃ radial limits | — | **could not test** (not run) |

## Details

**Padé data** (`pade262.py`).
- e_j, p_m are taken from Lemma P328 (b) with Q = q^δ, c = ε_c q^{2δ−1}, z₀ = ε_z q. W_k, U_k, V_k come from the stated recursion; B = Q_M(Q^M z₀)V_M, A = W_M P_M − Q_M U_M.
- Over ℤ[ω₃] a polynomial is a pair (A₀, A₁). For Φ_d with 3 ∤ d (irreducible over ℚ(ω₃)) the valuation of A₀ + ωA₁ is min(v(A₀), v(A₁)).

**The linear forms** (`p1_forms262.py`, `p1_neg261.py`).
- b^D B(1/b) and b^D A(1/b) are computed as exact integers, then ξ·(b^D B) − b^D A at E·M²·log₁₀|b| + 80 digits.
- My first version evaluated the polynomials in floating point at 1/b and lost as many digits as the coefficients have: the forms sat at the precision floor. My first σ\* run also had too few digits (D + 2M² instead of D + 4M²): its exponents came out above the limit, up to 3.48. Both are fixed; only the fixed runs are in the log.

**The certificate** (`p1_cert261.py`).
- x_m(κ) = max(a_m, b_m/κ): a_m = ⌈m/2⌉ resp. m/2, b_m = m resp. m − ½. The breakpoints b_m/a_m accumulate only at κ = 2, and C(κ) is continuous there.
- On an exact piece, C = α + γκ², μ is a quotient of two quadratics, and its critical points solve a quadratic (the cubic terms cancel). Endpoint and critical values are taken in arb at 200 bits.
- The interval bound μ ≥ E(κ₁)/(max_{[κ₁,κ₂]}(E − D) + C(κ₂)) is valid because E is increasing and C is non-decreasing; it is used on 12 000–13 400 intervals of length 0.0005–0.005.
- This certifies the minimisation for the C(κ) of the proof. It does not certify that these C(κ) are the true cyclotomic contents at κ ≠ M/M; that is reservation (1) of the 18 Dec reading, and unchanged.

**Faddeev's function and the integrals** (`fad26.py`, `p0_fad26.py`, `p0_thm24.py`).
- Λ(w) = log Φ_b(w/(2πb)) is computed from Faddeev's integral on Im s = ½. Im w is moved to |Im w| ≤ π/2 with the first functional equation. For Re w ≤ −3 the residue series is used (X ≥ 10), for Re w ≥ 3 the inversion relation.
- Checks at X = 4 … 4000: |Re Λ| on ℝ ≤ 10⁻¹³; inversion ≤ 1.3·10⁻¹⁰; series against the integral ≤ 10⁻¹²; the functional equation ≤ 6.5·10⁻¹³.
- J is integrated on L with δ = π/12; δ = π/8 agrees to 10⁻¹⁴.
- I(a/b): on the horizontal line through w₁ for a > ½. For a < ½ that line decays only at the rate arg(1 + W₁) ≈ −a, so it was tilted by 0.1 through w₁; it meets the zeros of Φ_b only beyond r = 30.
- With I((a − 1)/b) on the straight steepest-descent line through w₀, Theorem 2.4 is reproduced to ≤ 5·10⁻¹³ for a = 0.3, 0.5, 0.95 (X ≤ 80) and a = 0.05 (X ≤ 40).
- Near a = 0 at large X that line fails, as 24d found. There Π(1 + ρ₁) is taken from Theorem 2.4 (proved; in Lean as `N51.n51_thm14`). So rows 6 and 7 test Theorem 2.5's constants given Theorem 2.4, not Theorem 2.4 itself.

**Theorem 2.5 rows** (`p1_edge26.py`), a = 0.002:

| X | 100 | 260 | 400 | 520 | 702 | 1004 | 1506 | 2000 | 3002 | 4000 |
|---|---|---|---|---|---|---|---|---|---|---|
| X\|ρ₁\| | 132.8 | 253.9 | 299.0 | 309.4 | 293.0 | 234.1 | 133.2 | 68.9 | 15.7 | 3.17 |

a = 0.005: 62.8, 98.8, 124.3, 115.7, 73.5, 14.1, 1.28, 1.152 at X = 50, 100, 208, 300, 502, 1004, 2002, 4000. Xρ₂ = −a/2 to four digits (−0.0010, −0.0025). |E_J|·2√2 sin πa ≤ 0.26.

## Readings

- **v243 §1, Lemma P328 (b), (c), and §3, Theorem 262:** read; the statements are what the computation tests. In Step 3 for χ, the identities c^d = −ω^d, z_M^d = −ω^{2d} at q = ζ_d and the conclusion c^d + z_M^d ≡ 1 were redone by hand.
- **v243 §2, Theorem 261 (a), (b), (d), (e):** the piecewise forms of C(κ) on each stated interval agree with my exact C(κ). The certificate does not depend on the text's interval choices.

## Proposed changes to the text

1. **For the paper (remark after Corollary 10.5), correcting my proposal 1 of `docs/psi-star-stress-test-v25d.md`.**
   - For even X the term is −W·z^{X/2}·e^{3πiX/5}·e^{−2κ}, not −W·z^{X/2}·e^{−2κ}. The modulus, and so sup_X X|ρ₁| = |W|π/(e·Vol(z))(1 + o(1)) ≈ 0.62/a, is unchanged and is confirmed at a = 0.002, 0.005.
   - If the remark gives only the modulus, nothing needs correcting; if it gives the term, it should carry the factor e^{3πiX/5}.
   - Where the factor comes from (a second critical point whose value of V differs by 6π²/5 + 2π²a in real part, by the phase) is not established here.
2. No change proposed to v243.

## Not tested

- **Priority 2:** v233 Corollary 98 (needs 𝔤 and A of v231), v234 M97 (b), v237 M99 (b) and its valuations prime by prime, the growth statements of v231, v236, v237, v241 at m = 45.
- **Priority 3:** the g₃ radial limits at ‖α‖ < 1/6, 7 ≤ k ≤ 12.
- Theorem 261 (f) for W₂, L, ψ, φ, ν, Ψ₃ (only Euler, σ\* and the four functions of Theorem 262 at negative bases).
- Theorem 2.4 itself at large X near a = 0 (used, not tested, in rows 6 and 7).
