# Stress test, round 23a: the z-family at e^{2πi/X} on the real line (v248, v252, v254–v259, v262, v263)

23 Dec 2026. **Tester: Claude Opus 5.5.** Brief: `docs/psi-star-stress-test-brief-v23a.md`. Scripts: `psi_star/stress23a/` (README there), complete output `psi_star/stress23a/run_log.txt`, branch `stress-test-v23a`.

Own code throughout. Nothing from `psi_star/v12` … `v26` or `psi_star/v248` … `v263` (check scripts included) was imported, copied or opened. No earlier stress-test code is reused: Faddeev's Φ_b at real x was written new for this round (`phib.py`: the integral formula on the line Im w = π·b/2 by the trapezoid rule, the functional equation in steps of ib outside 0.6 of the strip). Before any integral was trusted it was checked against the product formula at Im x > 0 (agreement 10⁻¹⁴), and at x = 1/3, 1/41, 1/400 against Φ_b(y)Φ_b(−y) = Φ_b(0)²e^{πiy²} and both functional equations, also outside the strip (10⁻¹⁴ … 8·10⁻¹¹). Every state integral is computed on two lines, and the relative difference is printed beside the value.

Branches. Li₂ is principal. W is the root of W² + W = 1/z with Im W > 0, w₀ = Log W, and the square roots in Π are principal. Check against the text: Vol(½) = 1.0149416 = Cl₂(π/3), and X·|Y/Π − 1| at a = ½ is 1.5997, 1.5915, 1.5875 at X = 100, 200, 400, against |K(½)| = 1.5837. In v248, V(w) = Q(w) + Li₂(−e^w) carries the argument a′ of the integral at hand (v248 §2, the line defining Q). So V for the decaying integral I(a/b) has −2πi·a·w, not −2πi(a − 1)·w as in Corollary 112. See Readings.

## Summary

- **Nothing is violated.** All four priorities were run. Every statement tested holds, most of them with their constants measured.
- **Priority 1, the uniform volume rule (Corollaries 129, 130):** one constant C ≈ 2.7 serves the whole grid at both parities: a = 0.002 … 0.998, a = 10⁻⁵ … 1 − 10⁻⁵ in the scan, X = 10 … 801.
  - The ratio r/B (r = |Y/Π − 1|, B the bound of Corollary 130) settles at 1.16 … 1.59 for fixed a.
  - Its supremum over a ∈ (0, 1) is 1.64 at even X (attained near a = 0.44, where |K| is largest). At odd X it is 2.24 … 2.67, attained in the layer a ≈ 4/X … 7/X, and it does not grow with X: 2.665 at X = 51, 2.662 at X = 801.
  - K(a) = lim X(Y/Π − 1), by Richardson from the exact sums, agrees with the closed form at both parities to 10⁻⁶ … 3·10⁻⁵, with K(0⁺) = K(1⁻) = −11πi/30 and max |K| = 1.63268.
- **The layers (Corollaries 116, 117, 131):** the exponents are confirmed, not taken from the text.
  - With the trivial value subtracted, |(Y − τ)/Π − 1| → φ^{1−2c} at a = c/X and → φ^{−1−2c} at a = 1 − c/X, for c = 0.05, 0.5, 2, 5 and both parities. X·(r′ − claim) stays bounded (|·| ≤ 6.1) up to X = 3201.
  - Without the subtraction, the X^{−1/2} term of Corollary 117 is visible as an oscillation of ±10 % at X ≤ 1600.
- **Priority 2, the kernel term (Theorems 294, 296, 285):** J − I is computed as one integral (the Lemma P345 form). For every a tested, X·(i·P·e^{−πia}·K − 1/(1 − 2z)) tends to −2πi·c₁, c₁ = −3z/(1 − 2z)³, as a complex number. The distance halves with each doubling of X, from X = 100 to 1600.
  - Theorem 294 was tested at a = 2/X, 0.02, 0.06, 0.1, 0.105, 0.109, 0.11 and 0.1102 (γ = 0.110318). The O(1/X) constant does **not** grow as a₁ → γ: sup_X |D| = 11.1 at a = 0.1102 against 12.4 at a = 0.1. The restriction a₁ < γ is one of the proof's method, not of the statement.
  - Theorem 296 holds on [0.11, 1], a = 1 included.
  - Theorem 285 holds: the constant κ_e = (2√5/φ)^{1/2}, the factor φ^c and the phase 3π/4 − πX/120 all hold to O(1/X), at both parities, for c = 0.05 … 5. The O(1/X) constants are explicit: item 3 has X·(ratio − 1) → 19.5i, 15.6i, 12.4i, 9.5i, 27.8i for c = 0.05, 0.5, 1, 2, 5.
- **Priority 3, odd X:**
  - Theorem 282 holds to 3·10⁻¹⁴ in all 25 cases (X = 3, 5, 9, 15, 41).
  - Theorem 287 / Corollary 119 hold on both sides of θ_c ± 0.05 at X = 3, 5, 7. My own root θ_c = 0.674599479768 agrees with the text to all 12 digits.
  - Observation M104 holds, proved as Corollary 121: φ·I(b) = ω_X·I(b + 1/b) to 3·10⁻¹⁴ for X = 5 … 45, and c_X(1/X) vanishes at X = 5, 15, 25, 35, 45 (|c_X|/|I(b + 1/b)| ≤ 8·10⁻¹²).
  - Theorem 288: the bound |ρ| ≤ 2φ·e^{−Vol·X/π} holds with room. The measured ratio to the bound is 0.19 … 0.60, for X ≤ 161 wherever the integrals could be computed.
- **Priority 4:**
  - Theorems 289, 290 hold to 10⁻¹⁴ at three x above the axis and three real x, with one exception: the point (0, 2) at x = 1/21, where it holds to 4·10⁻⁸, limited by cancellation.
  - Theorem 271: the series β(t) of v248 holds to t³. The residual after K terms falls like t^{K+1} for K = 0 … 3. The closed form of c₁^{int} holds at a = 0.3, 0.8 for both integrals.
  - Theorem 272 (2): the leading term (with w_X = 1/3 at odd X and the phases), and the second term −2πi·s̄₁/X exactly, at both parities, for ψ₁* and ψ₀*. X·(X·R − c) converges (to −0.48 − 1.58i and 0.62 + 1.37i).
- **Readings:**
  - v262: Lemma P356 and Theorem 294, read line by line, **holds**.
  - v263: Lemma P357 (2), (3) and Theorem 296, read line by line, (1) read, **holds**.
  - One **gap** of notation, not of mathematics: the symbol V in v248 Theorem 271 changes meaning between the decaying integral and Corollary 112 (see Readings).
- **Could not test:** Theorem 288 at X ≥ 81 for a ≤ 0.1 and at X = 161 for a ≤ 0.2. There the growing integral I((a − 1)/b) has a cancellation of more than 10¹² on every straight line I tried: double precision gives up, not the statement. The brief's "κ_o" does not occur in any addendum; I tested κ_e.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | Cor 129/130, uniform bound | r/B on a = 0.002 … 0.998 × X = 50 … 801; fine scan i/500 and 10⁻³ … 10⁻⁵ from both ends, X = 10 … 801 | **holds**, C ≈ 2.7 (sup r/B = 1.94 on the grid, 2.67 in the scan) |
| 2 | K(a) (v262 check, v255) | Richardson at X = 400, 800 for each parity | **holds**, 10⁻⁶ … 3·10⁻⁵ |
| 3 | Cor 116/117, layer a = c/X | r′ = \|(Y − τ)/Π − 1\| → φ^{1−2c}, c = 0.05, 0.5, 2, 5, X = 100 … 3201 | **holds**, X(r′ − φ^{1−2c}) bounded (≤ 6.1) |
| 4 | Cor 131, layer a = 1 − c/X | r′ → φ^{−1−2c}, same c and X | **holds**, X(r′ − claim) bounded (≤ 4.2); the O(X^{−1/2}) of the text is the trivial value |
| 5 | Thm 294 | D = X(iPe^{−πia}(J − I) − 1/(1 − 2z)) at 8 values of a up to 0.1102, X = 100 … 1600 | **holds**; D → −2πic₁ like 1/X; constant bounded as a → γ |
| 6 | Thm 296 | the same for J on [0.11, 1], a = 1 − 2/X and a = 1 | **holds**; at a = 1: \|D + 2πic₁\| = 8.1, 4.9, 2.7, 1.4, 0.70 |
| 7 | Thm 285, items 1–3 | ratios to the leading terms, c = 0.05, 0.5, 1, 2, 5, X = 100 … 1601 | **holds**; X(ratio − 1) converges (constants in Summary) |
| 8 | Thm 282 | exact, X = 3, 5, 9, 15, 41, a = 0.13, 0.37, 0.5, 0.62, 0.95 | **holds**, ≤ 3·10⁻¹⁴ |
| 9 | Thm 287 | \|F/lim − 1\| for \|θ\| > θ_c at s = 10⁻² … 10⁻⁵ | **holds**; at θ_c + 0.05 slow: 1.2·10⁻⁴ (X = 3), 6·10⁻⁴ (X = 7) at s = 10⁻⁵ |
| 10 | Cor 119 (b) | log\|F\| − 2σ/(X²s) − ½log(1/s) for \|θ\| < θ_c | **holds**; constant to 3 digits from s = 10⁻⁴ |
| 11 | Obs M104 / Cor 121 (1), (3) | φI(b) = ω_X I(b + 1/b), c_X(1/X), X = 5 … 45 | **holds**, 3·10⁻¹⁴; zeros exactly at 5 \| X |
| 12 | Thm 288 | \|I(a/b)/I((a − 1)/b)\| against 2φe^{−Vol X/π}, X = 11 … 161, a = 0.05 … 0.95 | **holds** (ratio 0.19 … 0.60); **could not test** at small a for X ≥ 81 |
| 13 | Thm 289 | I(0), I(1/b), I(b), I(b + 1/b), 6 values of x | **holds**, ≤ 1.3·10⁻¹⁴ |
| 14 | Thm 290 | 6 lattice points × 6 values of x, λ by my own recurrences | **holds**, ≤ 2·10⁻¹⁴; (0, 2) at x = 1/21: 4·10⁻⁸ (cancellation 6·10⁴) |
| 15 | Thm 271 (1) | β(t) to t³ at a = ½ (growing) | **holds**: residual/\|t\|^{K+1} constant for K = 0 … 3 |
| 16 | Thm 271 (2) | c₁^{int}(W; 0) at a = 0.3, 0.8, both integrals | **holds**: ((ratio − 1)/t − c₁)/t constant |
| 17 | Thm 272 (2) | ψ₁*, ψ₀* at even and odd X = 100 … 3201 | **holds**: second term exact, X(XR − c) converges |
| R1 | v262 Lemma P356, Thm 294 | reading | **holds** |
| R2 | v263 Lemma P357, Thm 296 | reading | **holds** |
| R3 | v248 Thm 271, the symbol V | reading against the numbers | **gap** (notation only) |

## Details

**1. The bound.** r/B at fixed a (row X = 800/801): 1.16 (a = 0.05), 1.18 (0.1), 1.45 (0.3), 1.59 (0.5), 1.22 (0.7), 1.16 (0.9), 1.15 (0.95). In the scan (500 values of a plus 3 near each end):

| X | 10 | 11 | 20 | 21 | 50 | 51 | 100 | 101 | 200 | 201 | 400 | 401 | 801 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| sup r/B | 1.04 | 1.88 | 1.51 | 2.16 | 1.66 | 2.67 | 1.65 | 2.61 | 1.64 | 2.24 | 1.64 | 2.37 | 2.66 |

The even maxima are at a ≈ 0.44 and tend to |K(0.441)|·X/(X·B) ≈ 1.633. The odd maxima are in the layer, c = aX ≈ 4 … 7, where the decaying saddle and the trivial value (1 − 2z^X)/(1 − 2z), not just the 1/X term, set the error. That is the crossover of v262 Corollary 129 (3), and the bound covers it.

**3, 4. The layers.** Without the trivial value τ subtracted, a fit r_∞ + d/√X on the last three X misses the claim by up to 60 % at c = 5. That is the kernel term κ_e·φ^{1−c}X^{−1/2} of Corollary 117 at relative size, with an oscillating phase e^{−iπX/120}, so no fit in √X captures it. With τ subtracted, at X = 3200/3201: r′ = 1.541884 / 1.542597 (claim φ^{0.9} = 1.542020), 0.999580 / 0.999948 (1), 0.236040 / 0.236436 (0.236068), 0.013156 / 0.012819 (0.013156); on the other side 0.589013 / 0.588494 (φ^{−1.1} = 0.588998), 0.381737 / 0.381856 (0.381966), 0.090191 / 0.089773 (0.090170), 0.005027 / 0.005383 (0.005025). At odd X and c = 5 the difference X(r′ − claim) is a stable −1.1 (a = 5/X) and +1.15 (a = 1 − 5/X): an O(1/X) term, as stated.

**5, 6. The kernel term.** Controls first. J − I on the −45° and −60° lines agree to 3·10⁻¹⁵. J − I as one integral against J and I separately on L (−10°) agrees to 3.6·10⁻¹². I on L against I through its saddle agrees to 1.1·10⁻⁶ at X = 400, a = 0.08: that difference is the cancellation the brief warns of, and the one-integral form avoids it. J on the −30° and −20° lines agrees to 2.6·10⁻¹⁵. For a ≥ 0.1 the J − I line is turned to −60°, because there the decay on −45° is too slow (rate (γ − a)/√2). This turn sweeps no pole: the controls at a = 0.03, 0.08 confirm the equality.

|D − (−2πic₁)| at X = 100, 200, 400, 800, 1600:

| a | Thm | values | \|2πc₁\| |
|---|---|---|---|
| 2/X | 294 | 8.70 5.11 2.73 1.40 0.70 | 18.85 |
| 0.06 | 294 | 7.71 3.90 1.74 0.80 0.39 | 13.00 |
| 0.1102 | 294 | 4.28 1.43 0.58 0.27 0.13 | 7.08 |
| 0.11 | 296 | 4.15 1.43 0.59 0.27 0.13 | 7.10 |
| 0.5 | 296 | 0.012 0.006 0.003 0.002 0.001 | 0.70 |
| 0.99 | 296 | 7.46 4.59 2.55 1.34 0.68 | 18.63 |
| 1 | 296 | 8.06 4.91 2.69 1.39 0.70 | 18.85 |

At a = 0.11 the two theorems give the same number by two different integrals (J − I on −60°, J on −30°; I is exponentially small there). So the hand-over at a₁ is seamless.

**7. Theorem 285.** X·(ratio − 1) of item 2 is −0.091i, −0.48i, −1.99i, −8.42i, −55.0i for c = 0.05, 0.5, 1, 2, 5, close to −2.1·c²·i: the O(c²/X) of the proof, as the text says. Item 1 has the larger constant: 19.4i at c = 0.05, falling to 1.0i at c = 2 and −27.2i at c = 5. So the leading term of item 1 is 20 % off at X = 100 for small c. That is allowed by "1 + O_C(1/X)", but it is worth knowing when the formula is used at moderate X.

**9, 10. Stokes line.** Six cases on the growth side: the constant log|F| − 2σ(θ)/(X²s) − ½log(1/s) is stable to 3 digits from s = 10⁻⁴ (0.033, 0.046, −3.562, −2.793, −0.501, −0.506). On the limit side, |F/lim − 1| at s = 10⁻⁵ is 1.2·10⁻⁴, 2.4·10⁻⁴, 6·10⁻⁴ at θ = θ_c + 0.05 and 2·10⁻⁵ … 1·10⁻⁴ at θ = 2, falling like s. The series at X = 3, s = 10⁻⁴ cancels 79 digits. It was summed with dps = 30 + log₁₀(largest term) and confirmed at 15 more digits.

**12. Theorem 288.** The ratio |I(a/b)/I((a − 1)/b)|/(2φe^{−Vol·X/π}) at X = 41: 0.45, 0.49, 0.47, 0.40, 0.31, 0.24, 0.21, 0.20, 0.19 for a = 0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95; the same to 2 digits at X = 81, 161 where computable. The bound is sharp to a factor 2 … 5, independent of X: the exponent Vol·X/π is the right one.

## Readings

- **v262, Lemma P356 and Theorem 294: read line by line. Holds.**
  - Recomputed: sinh πγ = 1/(2√2), cosh πγ = 3/(2√2); 3 sin πa − i cos πa = −i(2e^{iπa} − e^{−iπa}), hence i·e^{−πia}/(2√2·sin π(a − iγ)) = 1/(1 − 2z); the two half-line exponents r(a − γ)/√2 and −r(1 + a − γ)/√2.
  - Also recomputed: G₀(s/X)/t = −iπX/24 − iγs + O(s²/X), from G₀(0) = −π²/12 and G₀′(0) = −log 2; and the prefactor P(2πb)^{−1}e^{−iπX/24}X^{−1} = e^{t/6}/(2√2π).
  - The sign chain J − I = −(…)(A_a + …) with A_a = −π/sin is correct.
  - Leaned on without re-reading: v256 Lemmas P345, P346 (the bound ψ ≤ −β|w| on ℓ); v19 Lemma B (i), (ii); v16 Lemma D. My numerics test the conclusion and the first correction, so they test these lemmas indirectly.
- **v263, Lemma P357 and Theorem 296: read line by line, except Lemma P357 (1), which I read but did not redo for the case Y ≥ π/2 beyond e^{π/2} − 1 > 3.8. Holds.**
  - Checked: the minimum of e^{−y·cot θ}cos y at y = π/2 + θ (value −0.067 at 45°); the convex set U_θ and the condition γ tan θ < a < 1 + γ tan θ for μ = a − iγ; |sin π(a − iγ)| ≥ sinh πγ; the right-half bound uses a ≤ 1 exactly where it must.
  - Same leaned-on lemmas as above.
- **v248 Theorem 271, the symbol V: gap (notation).**
  - Corollary 112 defines V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w).
  - Theorem 271 writes e^{V(w₁)/t} for the decaying integral I(a/b). With that V the formula is off by the factor e^{Xw₁}, exponentially, as my first run showed.
  - It is right with V = Q + Li₂, Q = −w²/2 − 2πia′w and a′ = a. This is the definition in §2 of v248 (V depends on the integral I(rb + a′/b)).
  - With it, the decaying formula and c₁^{int}(W₁; 0) hold (item 16).
  - So the mathematics is correct, but a reader who carries the V of Corollary 112, which is on the same page, into Theorem 271 (1) gets a wrong formula. Suggest writing V_{a′} or V_a in Theorem 271 (1).

## Not tested

- Theorem 288 at small a for X ≥ 81 (n/c in the log): the growing integral has more than 10¹² cancellation on every straight line. That would need a bent contour or higher precision.
- Theorem 271 (3), the bilinear combinations 𝓑₁ … 𝓑₄. Corollary 112 to orders beyond the second, except through Theorem 272.
- v257 Theorem 286 (the dual sum H) by itself: tested only through F in Theorem 287 and Corollary 119.
- Corollary 122 (all a = k/X): only k = 1 was tested.
- "κ_o" of the brief: no such constant in v255, v256, v262 or elsewhere in `docs/`. The layer constants tested are κ_e (Theorem 285 item 3, Corollary 117) and the odd/even forms of Corollaries 116–118 (rows 3, 7).
