# Stress test, round 27: the statements Lean still assumes (certificates P362–P365, Lemmas P298, P304, Theorem 183 (b), Theorem 2.4 near a = 0)

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–26d. Brief: `docs/psi-star-stress-test-brief-v27.md`. Scripts: `psi_star/stress27/` (README there). Output: `psi_star/stress27/run_log.txt`. Branch: `stress-test-v27`.

**Own code.** Nothing from `psi_star/v179`, `v182`, `v230` … `v232`, `v267` … `v270` (scripts), the paper's `anc/` and `review/`, `stress23b`, `stress24a`, `stress24d`, `stress25d`, `stress26c` was run, imported or copied. From the certificate tables (`v267/contours.json`, `v268/contours2.json`, `v269/windows.json`, `v269/high.json`, `v270/z1.json`) I read only the boxes of a and the contour parameters (direction θ, η_L, case, h, step angle ε, windows); every contour point, enclosure and geometric condition is computed by my own ball certifier `cert27.py`. No paper was read; none was needed.

**Tools.** python-flint 0.x (arb/acb, 80 bits) for the certificates; exact arithmetic over ℚ[w, 1/w] (python-flint fmpq_poly) and ℚ(√5) for Lemma P298; mpmath (22 to 110 digits); numpy (double) for the bulk of Theorem 2.4.

## Summary

- **Nothing is violated.** All four priorities were done.
- **Priority 1: all five certificates rebuilt and passed, with 0 failing boxes.** Every lemma holds with its stated constant. The margins are in the table. One sampled margin of the text was checked separately (P364 (c), 0.063): it is right.
- **v230 Lemma P298 (a), read line by line: no gap.** The procedure of the proof was carried out exactly over 𝕂 for j ≤ 20.
  - Each ϱ_j comes out as a polynomial in (1 + y/2)^{−1} of degree exactly 3j, with no positive power of 1 + y/2. This is sharper than ϱ_j ∈ 𝕂 = ℚ[y, (1 + y/2)^{−1}].
  - Independently, T_j at the conjugate saddle û^σ = π − i·log φ was computed from the functions themselves, in two different settings. It agrees with the exact ϱ_j(−1/φ) to 10⁻⁷⁹ relative, for every j ≤ 20.
  - PSLQ recovers the exact element of ℚ(√5) blindly for j ≤ 9. For larger j the denominators have too many digits for PSLQ (51 digits at j = 20).
  - β₁ = −(17√3/216)i at y = e^{2πi/3} to 10⁻¹¹¹. Part (c) holds exactly in ℚ(√5) for j ≤ 20.
- **v232 Lemma P304 (b), read line by line: no gap.** Every step that can be checked numerically holds:
  - the geometry of Γ (y_min = y₃ = 0.04075, Φ real on the graph, max H on the exit line 0.0093 against the bound 0.032);
  - Lemma P241 (a);
  - the path integral over Γ equals g₁ (to 10⁻¹⁸ or better for |σ| ≤ 4, 10⁻¹⁰ at σ = −8, limited by my quadrature);
  - ε₁/(t·e^{−γ₀ϰ}) does not change when t is halved (0.17 at σ = 0 up to 1.35 at σ = −8), so the t-dependence of the bound is the right one;
  - the whole formula is inside its bound at all τ tested.
- **v179 Theorem 183 (b), read: no gap.** The bound |c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋} holds at N = 4, 6 and t = 10⁻², 10⁻³, 10⁻⁴, in five forms, for all j, j′ ≤ 3N + 2. The exponent is sharp: the ratios converge to the nonzero limits at q = ζ.
- **The paper's Theorem 2.4 holds near a = 0.** At a = 0.002, 0.005, 0.01 and X = 50, 100, 200, 400, 800, 1600, both sides agree to 6·10⁻¹³ … 2·10⁻¹¹ relative (double precision). I((a−1)/b) was taken over the contour 𝖢 of §8.1.
  - Near a = 0 the three terms are of the same size for X ≤ 400 (e.g. a = 0.002, X = 400: |PJ| = 8.0, |P·I((a−1)/b)| = 6.5, |P·z^X·I(a/b)| = 8.2). So round 26c's use of the theorem there depends on all three terms, not only on the growing one.

## Table

| item | statement | test | result |
|---|---|---|---|
| P1 | v267 Lemma P362 (a ∈ [0.30, 0.95], c = 0.05) | own ball certificate on the contour rebuilt from θ, η_L, case: 65 table boxes × 16 sub-boxes, 16 683 certified boxes | **holds**; 0 failures; margin: certified with c = 0.169, refused with 0.176 (ray of zeros, a = 0.30, u ≈ 1.388) |
| P1 | v268 Lemma P363 (a ∈ [0.05, 0.30], c = 0.02, Re D ≤ 0) | seven-piece contour rebuilt from the rule of §1 and the step angle ε: 25 × 8 sub-boxes, 6 250 certified boxes; rays by their rates | **holds**; 0 failures; margin: certified with c = 0.058, refused with 0.066 (on U → Y, the piece of the ray of zeros, at a = 0.05, u ≈ 0.354) |
| P1 | v269 Lemma P364 (b) (two windows, c = 0.05 at both ends) | 50 × 8 sub-boxes, 11 054 (s₂ = half the distance) and 11 061 (s₂ of `windows.json`) certified boxes | **holds**, both versions; margins 0.444 ([15°, 30°], refused 0.451) and 0.176 ([30°, 60°], refused 0.184), both at a = 0.05 on U → Y, the ray of zeros (text, sampled: 0.446, 0.182, "both at a = 0.05, on the ray") |
| P1 | v269 Lemma P364 (c) (a ∈ [0.95, 0.99]) | 16 × 16 sub-boxes, 2 981 certified boxes | **holds**; certified with 0.050, refused with 0.058 at the real-axis point (a ≈ 0.990; box over-estimation); sampled true minimum 0.06278 at a = 0.99 on the real axis (η\* − 5·10⁻⁵), as the text's 0.063 |
| P1 | v270 Lemma P365 (a ∈ [0.95, 1], c = 0.05) | 20 × 16 sub-boxes, 3 519 certified boxes, ray r − ih by its rate h | **holds**; margin 0.451 (refused 0.459, core at a = 0.95) |
| P2 | v230 Lemma P298 (a) at û^σ | exact ϱ_j ∈ 𝕂 (j ≤ 20) against T_j from the functions (110 digits, two settings) | **holds**; 1.4·10⁻⁷⁹ relative; the two settings agree to 1.8·10⁻⁷⁸ |
| P2 | rationality of ϱ_j(−1/φ) | exact values in ℚ(√5); blind PSLQ | **holds**; PSLQ recovers the exact relation for j ≤ 9, none found (not a wrong one) for 10 ≤ j ≤ 20 |
| P2 | β₁ at y = e^{2πi/3} | 1/8 + ϱ₁(e^{2πi/3}) | **holds**: −(17√3/216)i to 8·10⁻¹¹²; \|β₂\| = 0.138921039 |
| P2 | Lemma P298 (b), (c) | α₁ = −√5/40, α₂ = 69/3200 from ϱ_j(φ); (c) exactly in ℚ(√5) | **holds** (7·10⁻¹¹², exact for j ≤ 20) |
| P2 | v232 Lemma P304 (b) | path integral over Γ = g₁; ε₁ and the whole formula against their bounds, nine τ | **holds** (see Details) |
| P3 | v179 Theorem 183 (b), the bound on c_{j,j′} | N = 4, 6; t = 10⁻², 10⁻³, 10⁻⁴; five forms; j, j′ ≤ 3N + 2 | **holds**; ratios bounded, converging to nonzero limits (sharp) |
| P4 | paper Theorem 2.4, a = 0.002, 0.005, 0.01, X ≤ 1600 | LHS exact (mpmath, up to 112 digits of cancellation); RHS with Faddeev's function at real b, I((a−1)/b) over 𝖢 | **holds**; max relative difference 2.0·10⁻¹¹ (18 cases) |

## Details

### Priority 1: the certificates

**The certifier** (`cert27.py`). D(w) = V(w) − V(w₀), with
- V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w);
- w₀ = log W₀, where W₀² + W₀ = e^{−2πia}, Im W₀ > 0.

All quantities are in acb balls (80 bits). For each box of a, W₀ is computed with the cut of the square root moved away from the box. The first attempt used the principal root on the whole box. Near a = ½ that ball crossed the cut and gave garbage, which the certifier refused (6.8·10⁶ failing boxes, not a pass).

The certifier has three kinds of piece, and each piece is bisected in u and a until it passes:
- **Core** w₀ + s·d. Im(e^{−iε}·D) is bounded below by its integral representation through d²V″: Im(e^{−iε}d²V″) ≥ 2c on the ball.
- **Other pieces.** Mean-value enclosures D(u, a) ∈ D(u_m, a_m) + D_u·Δu + D_a·Δa, with
  - D_u = V′·dw/du;
  - D_a = V′·dw/da − 2πi(w − w₀);
  - w₀′ = −2πi(1 + W₀)/(1 + 2W₀).
- **Infinite rays.** The first point, plus the rate. On the real axis the rate is η\* = 2π(1 − a), with Re V′ ≤ 0 for r ≥ log(1/φ). On the left ray it is μ = η_L − η\* − arcsin(e^{R_L}). On the ray r − ih it is h.

The geometric conditions of each lemma (iii), (ii) are checked in balls on the same sub-boxes. These are the distances |s|, π − Im w₀, η_L < 3π − 0.1, where the line meets the height π, λ(corner) < 0, and 0 < u < u_top for the ray of zeros.

**The margins** come from a separate bisection on c ("certified with c, refused with c + 0.008"). The smallest ratio printed on a passing run is not a margin, because the boxes are refined only until they pass.

**P362** (65 boxes of width 0.01, 16 sub-boxes each): 16 683 boxes, all geometry conditions true (1 040 sub-boxes each). The certified margin 0.169 equals the smallest value stated in the text.

**P363** (`contours2.json`, 25 boxes).
- The contour is rebuilt from the rule of v268 §1, as follows:
  - X = iπ + 0.04·e^{190°i} and Y = iπ + 0.15·e, with e = i·e^{iε_m};
  - d is the direction from w₀ (middle of the box) to X, and s₂ is half that distance; s₁ = 0.25;
  - K = w₀ − s₁d, and R is the point of the real axis seen from K (middle) in the direction −30°;
  - η_L = η\*(middle) + 1, and U is the point of the ray at that height.
- My directions d agree with the table's θ to 3·10⁻¹⁴ degrees.
- Conditions Im D ≥ 0.02·min(d², d) and Re D ≤ 0 on: the left ray, U → Y, Y → X, M(a) → X, the core, K(a) → R and the real axis.
- Geometry: Im < π at M, X, K; Re X, Re Y < 0; λ(X) < 0; Im K > 0; π − Im w₀ > 0.08; Re U ≤ −0.5; R > log(1/φ).
- Result: all true, 6 250 boxes. The margin, 0.058 (refused 0.066), is on U → Y, the piece of the ray of zeros, at a = 0.05 (parameter u ≈ 0.354).

**P364 (b)**: the same contour with e = i·e^{iε″}, and both end conditions Im(e^{−iε′}D), Im(e^{−iε″}D) ≥ 0.05·min(d², d). The ray rates are cos ε″·η\* and cos ε″·μ. Both versions of s₂ pass (the documentation gap of 23b has no consequence). The margins 0.444 and 0.176 are close to the text's sampled 0.446 and 0.182, and lie where the text puts them: at a = 0.05, on the ray (u ≈ 0.54 and 0.80 on U → Y).

**P364 (c)** (`high.json`, 16 boxes of width 0.0025): passes with the required c = 0.05. The bisection refuses 0.058 at the real-axis point near a = 0.990, so I sampled that point without balls: Im D/min(d², d) ≥ 0.06278 on the real axis at a = 0.99, which is η\* − 5·10⁻⁵, and 0.55 on the line. The text's "0.063" is right to its digits. The gap is the width of the ball of the arrival point, not the lemma.

**P365** (`z1.json`): 3 519 boxes; the ray r − ih with h ≥ 0.05 and R ≥ 0; margin 0.451, at the core at a = 0.95.

**No repair is needed**, so none was tried.

### Priority 2

**Lemma P298 (a), read line by line** (the points of §7 (i), (ii) for the second instance included):
- *E as the Borel transform of e^L − 1.* The Borel map τ^{m+1} ↦ s^m/m! sends products to convolutions, because s^a/a! ∗ s^b/b! = s^{a+b+1}/(a+b+1)!. So E = Σρ̂^{∗k}/k! is the transform of e^L − 1, and E = Σε_i s^{i−1}/(i−1)!.
- *The coefficient formula.* The Beta integral ∫₀¹ ϑ^{m−1/2}(1 − ϑ)^{i−1}dϑ = Γ(m + ½)Γ(i)/Γ(m + i + ½), and √2·2^m·Γ(m + ½) = √(2π)(2m − 1)!!. The term i = 0 (from ã) fits the same formula.
- *The derivatives.* d/dû = iθ, so 𝚽″ = −1 − y/2 and 𝚽^{(k)} = i^k·Li_{2−k}/2 = −i^{k−2}p_{k−2}(y)/2.
- *The expansion.* With x = −iX: i^{k−2}x^k = −X^k, so 𝚽(û\*) − 𝚽(û) = −(β/2)X²(1 + Σc_kX^k) with c_k = p_k/(β(k + 2)!).
- *The coordinate.* S² = −𝗌²/β; u′(𝗌) = (−i)(dX/dS)(i/β^{1/2}) = β^{−1/2}dX/dS; S^{2m} = (−β)^{−m}𝗌^{2m}.
- *The substitution.* (1 − z)/(1 − z\*) = 1 − y\*(e^X − 1) and y(X) = y\*e^X/(1 − y\*(e^X − 1)) have coefficients in ℚ[y\*].
- *Every D, every branch, every ℓ, c.* Two continuations of Li₂(e^{iû}) differ by a linear function of û (2πik·log z + const, with log z = iû + 2πil). Two continuations of (1 − z)^{−1/2} differ by a sign. The ε_i involve only the single-valued Li_{2−2k}. So only ℓ and c change, and the proof already shows that T_j depends on neither. The statement "every D, every branch" is therefore covered by "every ℓ, c" plus the locality of the Taylor coefficients. The text says so only implicitly ("ℓ does not enter").
- *(b), (c).* The Galois step: X_j = N(y)/(1 + y/2)^e with N ∈ ℚ[y], N(φ) = 0, and φ, −1/φ are the two roots of y² − y − 1. In (c), −φ/(1 + φ) = −1/φ; the two factors e^{−τ/8} multiply to e^{−τ/4}.
- **No gap.**

**The computation** (`p2_P298.py`).

*Part 1: exact.* The procedure of the proof, with every coefficient kept as an element of ℚ[w, 1/w], w = β = 1 + y/2 (so 𝕂 = ℚ[w, w^{−1}]). The steps:
- the series c_k;
- S = X(1 + Σc_kX^k)^{1/2};
- X(S) by Lagrange inversion;
- y(X), and p_n(y(X)) = (d/dX)^n y(X) (since θ = d/dX on functions of z = z\*e^X);
- the ε_i;
- the factor 𝐀/𝐀\*, u′, and T_j.

My first run had one wrong coefficient: the top order T_J, because u′(𝗌) loses one order of the series. Carrying one more order fixed it. That slip was mine, not the text's.

Results:
- **ϱ_j = P_j(w)/w^{3j} with deg P_j = 3j and P_j(0) ≠ 0, for every j ≤ 20**: a polynomial of degree exactly 3j in (1 + y/2)^{−1}. For example ϱ₁ = (−w³/12 − 11w²/24 + 5w/8 − 5/24)/w³.
- Values: ϱ₁(−1/φ) = −1/8 + √5/40, ϱ₂(−1/φ) = 47/1600 − √5/320, ϱ₃(−1/φ) = −29/9600 + 109√5/24000. The table of §6 (j ≤ 5) is reproduced at both points.

*Part 2: independent.* At û^σ:
- 𝚽 is Φ⁽⁻¹⁾ of the text, −(û − π)²/4 − Li₂(e^{−iû})/2 − π²/12, and 𝐀 = e^{iû/2}(1 − e^{iû})^{−1/2}.
- The ε_i(û) come from mpmath's polylog of negative order.
- Taylor coefficients are taken by Cauchy sums (radius 0.6, 384 points, 110 digits), with no derivative identities.
- The coordinate 𝗌 is inverted numerically, and the Beta-integral formula gives T_j.
- β = 0.690983005625 = 1 − 1/(2φ), and |𝚽′(û^σ)| = 7·10⁻¹¹².
- A second setting: −û²/2 + Li₂(e^{iû})/2 + πû with c = −3. This is the setting form of the text, on the sheet where the inversion formula of Li₂ gives Φ⁽⁻¹⁾ up to a linear function.

Results:
- The two settings agree to 1.8·10⁻⁷⁸.
- Both agree with the exact ϱ_j(−1/φ) to 1.4·10⁻⁷⁹ relative, for every j ≤ 20.
- The imaginary parts of the T_j are below 6·10⁻⁷⁵.

So the lemma's claim is confirmed at the conjugate saddle by a route that uses none of its algebra.

**Lemma P304 (b), read line by line** (with the points (iii), (iv) of §7 item 5):
- The identification of 𝔟 on (0, γ₀] by the identity theorem: the radius 0.26 of v210 overlaps the continuation.
- On Γ: Im u ≥ y_min = y₃ (numerically 0.040753, so "small t" means t < 0.0815). This gives:
  - |A| ≤ (1 − e^{−y₃})^{−1/2} = 5.0;
  - the bracket ≤ exp(c/ϰ) with c = e^{−y₃}/(6(1 − e^{−y₃})) = 4.0.
- Γ₁: Φ_c ≤ A₀ − γ₀ = 0, and |e^{Φ/τ}| = e^{Φϰ} ≤ 1.
- The AM–GM step 2(cs)^{1/2} ≤ tϰs + c/(tϰ), with tϰ = 1/(1 + σ²).
- |ε₁| ≤ C·ϰ^{−1}e^{−γ₀ϰ}, because on Γ₀ the factor e^{(Φ−A₀)/τ} = e^{−r/τ} combines with e^{−s/τ} into e^{−(r+s)ϰ}.
- **No gap.**

**Tests** (`p2_P304.py`, 22 digits).

The graph y(x), by Newton's method on Im Φ = 0:
- y(0⁺) − log φ = −2·10⁻¹⁷;
- y ≤ Cl₂(x)/(2x) on the grid, and Φ_c decreasing;
- |Im Φ| ≤ 7·10⁻²⁴ on the graph;
- the end of Γ₀ (Φ_c = 0) is at x₀ = 0.77441 (y = 0.39118), and r₃ = 4.79568;
- max H on the exit line, x ∈ [2.8, 42.8]: 0.0093 (at x = 4.99), against the text's bound h(2.8) < 0.032;
- Lemma P241 (a) at 2000 random (u, σ): the largest value of t·Re(Φ/τ) − H is −1.4·10⁻⁶.

The integrand of the proof is e^{−u²/(2τ)+iu/2}/(e^{iu}; e^{−2τ})_∞, from Lemmas P238 and P239. Its integral over Γ = Γ_L ∪ Γ₁⁻ ∪ Γ₀ ∪ Γ₁⁺ ∪ Γ_R equals g₁ = 𝒪(e^{−τ}) at every τ.

𝔟 is taken from the exact ϱ_j(φ) of the procedure: 𝔟(σ) = 𝔟₀Σ_{j≤30}ϱ_j(φ)Γ(½)/Γ(j + ½)σ^j, with 𝔟₀Γ(½)/(2π)^{1/2} = (2/√5)^{1/2} to 10⁻²³ and the last term 10⁻²⁸.

| t | σ | \|∫_Γ − g₁\|/\|g₁\| | \|ε₁\|/(t·e^{−γ₀ϰ}) | whole formula: \|diff\|/(t·e^{−γ₀ϰ} + (\|τ\|/t)^{1/2}e^{0.032/t − A₀ϰ}) |
|---|---|---|---|---|
| 0.040 | 0.0 | 3.95e-24 | 0.1674 | 0.02657 |
| 0.020 | 0.0 | 3.15e-23 | 0.1676 | 0.006206 |
| 0.040 | -1.0 | 4.39e-24 | 0.2367 | 0.0316 |
| 0.020 | -1.0 | 1.34e-23 | 0.2371 | 0.007378 |
| 0.040 | 4.0 | 1.11e-18 | 0.6899 | 0.05249 |
| 0.020 | 4.0 | 2.42e-23 | 0.6912 | 0.01246 |
| 0.040 | -8.0 | 1.23e-11 | 1.345 | 0.06929 |
| 0.020 | -8.0 | 2.29e-10 | 1.351 | 0.01693 |
| 0.010 | 2.0 | 1.16e-23 | 0.3752 | 0.0009518 |

ε₁ is computed as e^{−A₀/τ}∫_{Γ₀} − (Laplace integral over [0, γ₀]). At fixed σ, ε₁/(t·e^{−γ₀ϰ}) does not change when t is halved (0.1674/0.1676, 0.2367/0.2371, 0.6899/0.6912, 1.345/1.351), so ε₁ is of the order t·e^{−γ₀ϰ}, as the bound says, and not smaller. The ratio for the whole formula falls with t at every σ. The path integral at σ = −8 agrees with g₁ only to 10⁻¹¹ … 10⁻¹⁰; that is the limit of my quadrature (mpmath, degree 5, 22 digits) for the wide Gaussian there, and it is far below the size of ε₂.

### Priority 3: Theorem 183 (b)

**Read.**
- The count: the factors 1 + q^i with i ≡ M (mod N) are the ones that vanish at ζ, since ζ^i = −1 exactly then. Their number in [1, j − 1] is ⌊(j − 1 − M)/N⌋ + 1 = ⌊(j − 1 + M)/N⌋ (N = 2M); I checked this identity for j ≤ 500 and all even N ≤ 40.
- The other factors are at most 2, and the power of q is bounded for bounded j.
- The phase identity, the decomposition (2), and the H × H and H × L estimates were read: no gap.

**Tested** (`p3_thm183.py`). Five forms: (1, 1, 3), (3, −1, 3), (3, 1, 3), (3, 2, 3), (1, −1, 3), with various odd δ, ε and signs. For each, N = 4 and 6, t = 10⁻², 10⁻³, 10⁻⁴, and all j, j′ ≤ 3N + 2.
- The largest ratio |c_{j,j′}|/t^{k(j)+k(j′)} stays bounded as t decreases: from 2·10⁸ to 4.7·10⁸ (N = 4) and from 3·10¹⁰ to 9·10¹⁰ (N = 6).
- At t = 10⁻⁴ every ratio is within 3 % to 16 % of its limit at q = ζ, namely 4·Π_{i≢M} |1 + ζ^i|·Π_{i≡M} i, over both indices. None of these limits is 0.
- So the exponent cannot be raised. C grows quickly with N and J, as the theorem allows ("the constants depend on N, J").

### Priority 4: Theorem 2.4 near a = 0

**Left side.** Σ_{n<X/2} z^n q₀^{n(n+1)/2}(−q₀; q₀)_n in mpmath, with X·Cl₂(π/3)/(2π·2.3) + 40 digits. The terms reach 1.2·10¹¹² at X = 1600, while the sum is of size 10 to 3·10⁴. My first evaluation at 50 digits was garbage at X ≥ 800 for exactly this reason. A pitfall worth noting for anyone recomputing these sums.

**Right side** (`p4_thm24.py`), with b = X^{−1/2}, t = −2πi/X, and P = e^{π²/(12t)+t/6}/(√2b).

Faddeev's function at real b is computed through Λ(w) = log Φ_b, in four regimes:
- **|Re w| ≤ 4, |Im w| ≤ π/2:** the integral (5.2) on Im σ = ½, by the trapezoid rule. It is spectrally accurate: the poles are at 0, in, inX, so the strip of analyticity has half-width ½.
- **Other heights:** the functional equations Φ(w + 2πi) = Φ(w)/(1 + e^{Xw}) (p^{−1} = 1 for even X) and Φ(w + 2πix) = Φ(w)/(1 + e^{w+πix}). Up to X/2 steps, used only multiplicatively; on 𝖢₂ the zeros of the product are the poles of Φ, i.e. zeros of the integrand, as the paper says.
- **Re w < −4:** the residue series −(i/2)Σ_{X∤n}(−1)^n e^{nw}/(n·sin(πn/X)). The double poles at n = mX give O(e^{−4X}).
- **Re w > 4:** the inversion relation (5.3).

The regimes agree with each other to 10⁻¹² where they overlap.

The three integrals:
- **I((a−1)/b)** over 𝖢₁ … 𝖢₅ exactly as in §8.1.
- **I(a/b)** over the line Im w = η₁ of §7.
- **J(a/b)** over the real line (Proposition 7.1).

The ends |Re w| > 46, where 1/Φ = 1 (or the inversion relation with Λ(−w) = 0) holds to 10⁻¹⁹, are Gaussian chirp integrals done in closed form (erfc). The bulk uses Gauss–Legendre panels with at most 2.5 rad of phase each, up to 1.1·10⁷ nodes at X = 1600.

**My slip.** The first run had a sign error in the inversion branch of Λ. It showed up only near a = 0, as discrepancies of 10⁻² decaying like e^{−2aX}: at a = 0.3 that branch carries almost no weight. Changing the threshold 4 → 3 → 5 moved the result, which located the error. After the fix the result does not depend on the threshold (1.31·10⁻¹² for thresholds 3, 4, 5 at a = 0.002, X = 50).

**Validation** at a = 0.3 (X = 20, 50) and a = 0.1 (X = 100): 4·10⁻¹², 6·10⁻¹³, 1·10⁻¹².

| a | X | relative difference | \|PJ\| | \|P·I((a−1)/b)\| | \|P·z^X·I(a/b)\| | \|LHS\| |
|---|---|---|---|---|---|---|
| 0.002 | 50 | 1.3·10⁻¹² | 4.38 | 6.73 | 4.05 | 1.67 |
| 0.002 | 100 | 1.7·10⁻¹² | 6.41 | 9.09 | 5.46 | 3.98 |
| 0.002 | 200 | 2.8·10⁻¹² | 6.10 | 10.8 | 7.02 | 7.59 |
| 0.002 | 400 | 3.7·10⁻¹² | 8.02 | 6.45 | 8.19 | 18.4 |
| 0.002 | 800 | 8.9·10⁻¹² | 8.84 | 26.2 | 7.88 | 21.9 |
| 0.002 | 1600 | 1.9·10⁻¹¹ | 5.00 | 65.2 | 5.16 | 72.8 |
| 0.005 | 50 | 9.5·10⁻¹³ | 4.12 | 6.22 | 3.77 | 2.29 |
| 0.005 | 100 | 1.2·10⁻¹² | 5.68 | 6.68 | 4.73 | 7.46 |
| 0.005 | 200 | 1.8·10⁻¹² | 4.33 | 3.25 | 5.26 | 12.8 |
| 0.005 | 400 | 6.6·10⁻¹² | 4.47 | 24.1 | 4.60 | 15.1 |
| 0.005 | 800 | 1.1·10⁻¹¹ | 3.45 | 74.5 | 2.48 | 68.6 |
| 0.005 | 1600 | 2.0·10⁻¹¹ | 1.03 | 699 | 0.512 | 698 |
| 0.01 | 50 | 6.3·10⁻¹³ | 3.73 | 4.71 | 3.34 | 4.39 |
| 0.01 | 100 | 7.8·10⁻¹³ | 4.67 | 2.30 | 3.72 | 10.7 |
| 0.01 | 200 | 3.0·10⁻¹² | 2.32 | 17.0 | 3.25 | 11.5 |
| 0.01 | 400 | 5.3·10⁻¹² | 1.82 | 52.7 | 1.76 | 49.5 |
| 0.01 | 800 | 1.0·10⁻¹¹ | 1.34 | 494 | 0.362 | 492 |
| 0.01 | 1600 | 2.0·10⁻¹¹ | 1.00 | 3.28·10⁴ | 0.011 | 3.28·10⁴ |

The relative difference grows like X·10⁻¹⁴. This is the double-precision phase error of the chirp e^{−iXw²/(4π)} over w up to 46, not a property of the theorem.

## Readings

1. **The certificates are sound as statements.** My rebuild is independent of the scripts: own contour construction from the text's rules, own enclosures, own geometry. It certifies every lemma with its constant, and the margins match the text's sampled values. In two places my certificate is weaker than the truth:
   - P364 (c): 0.050 certified against the true 0.0628;
   - P363: 0.058 against the true value, which I did not sample.
   This is because my point enclosures are box-wide. It does not matter for the lemmas.
2. **ϱ_j has a smaller field than stated.** ϱ_j ∈ ℚ[(1 + y/2)^{−1}], of degree 3j, for j ≤ 20. The proof gives the reason: every c_k = p_k/(β(k+2)!) and every coefficient of y(X), ε_i, 𝐀/𝐀\* is a polynomial in y = 2(β − 1). That ϱ_j contains no positive power of β is therefore a cancellation, observed but not proved here. A plausible reason is homogeneity: T_j has weight j, each 1/β carries weight 1 in the scaling of the Laplace integral, and the degrees match exactly (3j). It is not needed for the lemma.
3. **Theorem 2.4 near a = 0 is a three-term identity.** For aX ≲ 2 none of the three terms dominates, and J and I(a/b) are as large as the left side. A use of the theorem in that range (as in round 26c) that keeps only the growing term would be wrong. As far as I can tell, 26c used the full right side. I did not reread its code (forbidden).
4. **Theorem 183 (b): the constants are large.** The bound is sharp in t, but C is about 10⁸ already at N = 4 and j, j′ ≤ 14. So the remainder O(t^J) becomes small only for quite small t at larger N.

## Proposed changes to the text

1. **v230, Lemma P298 (a)** (optional, a remark): "For j ≤ 20, ϱ_j is a polynomial of degree exactly 3j in (1 + y/2)^{−1} (stress test 27; not proved in general)." With ϱ₁ = −1/12 − 11/(24β) + 5/(8β²) − 5/(24β³), β = 1 + y/2, as an example.
2. **v230, proof of Lemma P298 (a)**, after "both choices of 𝗌": add one sentence on branches. "Two continuations of Li₂(e^{iû}) differ by a linear function of û, and two of (1 − e^{iû})^{−1/2} by a sign; the ε_i involve only the single-valued Li_{2−2k}. So 'every branch' is covered by 'every ℓ, c'."
3. **Paper, after Theorem 2.4** (optional): "Near a = 0 (aX ≲ 2) the three terms on the right are of the same size; none may be dropped." This is a reader's warning, not a correction.

## Not tested

- The Lean side: whether the Lean statements match these lemmas word for word. That is `docs/lean-review.md`'s business, not opened here.
- P362–P365 at other angles than the stated ones (the brief asked for the stated region).
- Theorem 183 (b) itself (the remainder O(t^J)). Round 22 did it; the brief asked for the bounds.
- Lemma P304 (b) for |σ| > 8; the bound is uniform only on |σ| ≤ Λ for fixed Λ.
