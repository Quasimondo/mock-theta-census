# Stress test of the proofs, third round (v3): the matrix chapter, addenda v30–v33

28 Nov 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v3.md`. Subject: `docs/addendum-v30.md` … `addendum-v33.md` (Part 9 of `docs/zfamily-theorems-v1.md`), with v27–v29 at the lowest priority. Scripts: `psi_star/stress3/` (one per block, fixed seeds, `README.md`; complete output in `run_log.txt`).

## Summary

**No claim was violated.** All four cruxes hold, on their stated domains and, where they make sense, beyond them:
- Lemma U (v31), with Lemma U0 and the application in Theorem 22 (i);
- Theorem 23 (v32);
- Lemma W and Theorem 24 (v33);
- Lemma B and Theorem 25 (v33).

So do the Priority 2 and 3 items I could test. The algebraic steps were checked exactly (sympy, integer and rational series, cyclotomic arithmetic); the analytic ones numerically, mostly at 22–40 digits.

What this round adds:

- **Lemma U is algebraically exact, and no divisor vanishes.** The reduction of 𝐀(z)𝐕(zq) = 𝐕(z)𝐀(z) to two scalar equations, the coefficient recursions, the case n = 0, the combined and the downward recursions, the row elimination to L·v₁ = 1 − g₀ and the recursion of Lemma U0 all check symbolically. Every factor divided by is 1 ± qᵏ with k ≠ 0, and |1 ± qᵏ| ≥ 1 − 1/|q| for |q| > 1, an explicit bound that is attained (k = −1 on the negative axis). The growth |u₋ₘ| ~ |q|^{m²/2} is confirmed down to |q| = 1.001. Theorem 22 (i), 𝐕 = 1, holds to 10⁻³⁵ … 10⁻⁴¹ at nine points with Im x < 0, including the badly conditioned point a = 1.25 + 0.1i, x = −0.3 − 0.2i of the brief (there one needs 40 digits: entries of 10⁹ against det 𝐒 = 20).
- **Theorem 23 holds wherever I could evaluate it, and Ω_γ is holomorphic at 0 with radius of convergence exactly ½.** Ω⁽³⁾ agrees with the series above the axis and with Ω⁽¹⁾, Ω⁽²⁾ below it to 10⁻²¹ … 10⁻²³, near −½, near −1, at |x| = 5 and down to distance 0.01 from the cut. Its value at 0, computed independently from 𝐒(a, 1) as a circle mean, agrees with v32 to all 10 digits printed. The Taylor coefficients at 0 grow like 2ᵏ·e^{A√k} (fit: 1/R = 2.0027 for Ω₃₃, with an e^{1.5√k} factor), the behaviour of an essential singularity at −½. Two consequences for numerics: a mean value over |x| = 0.4 with 48 points is off by 10⁻² (aliasing, not a failure), and |c_k|^{1/k} approaches 2 only slowly (1.99 at k = 160).
- **Lemma W holds exactly for every g ∈ Γ₀(2) with c ≤ 300** (110 000 words, three representatives (a, b) per (c, d), d from −2c to 2c). Every stated inequality holds. At every level of every word the moduli obtained by acting with the matrices satisfy ξ > 0 and ξ′ < 0, at 880 000 real points with cx + d > 0 (down to x + d/c = 10⁻³⁰ and up to x = 10³⁰). Words can be long: up to c/2 levels (150 at c = 300).
- **The hard point of the v33 check is not a counterexample.** At (17 5; 44 13), (a, x) = (0.3, 0.3 + 0.25i), the word passes through ξ′ = −0.614374 + 0.000310i. At 30 digits Theorem 24 (i) holds there to 9·10⁻²⁹ (first row, against F at g·x computed with 90 digits).
- **Λ_g is multiplicative** (open item 2 of v33) on 600 random pairs g₁, g₂ with c₁, c₂, c₁₂ > 0, to 8·10⁻³¹, and with g₁ or g₂ = Tⁿ.
- **Lemma B holds exactly.** tr 𝒜 is constant, equal to (−1)ᵏ, for all 46 coprime pairs h ≤ k ≤ 12, with the degree bound ≤ k/2. tr 𝒞 has degree h and leading coefficient (−1)^h·p^{h(h+1)} for h ≤ 8. The order of the factors is right; the reversed order fails. At +h/k both traces equal (−1)ᵏ, exactly, for all 43 coprime pairs h, k ≤ 8.
- **The jump across (−∞, −½) does not settle.** In the 2 × 2 block (by series, down to distance 0.0025) it grows as ε → 0 at most points, up to 10³ … 10⁵ near −1, −2, −3, and it fluctuates. Across (−½, 0) it falls linearly in ε. Relative to the size of the block it is of order 1 for every a tried (0.8 … 2 over 30 values of a at x₁ = −0.7 and −1.5, and at a = 0, ¼, ½, i); no value of a made it small.
- **A small correction to v29 (the later remark on f₁ψ₀ − f₀ψ₁).** The reduction itself holds. But Watson's bilateral sums B₀ = f₀ + 2ψ₀ and B₁ = f₁ + 2ψ₁ are not theta products. They are sums of two: exactly (to q³⁹⁹), B₀ = 2θ₄(−q)G(−q) − θ₄(q)G(q) and B₁ = 2θ₄(−q)H(−q) + θ₄(q)H(q). B₀ has a zero at q = −0.2869, inside the unit disc, so it has no product form. The conclusion of the remark (the expression is linear in the mock theta functions, with modular coefficients) is unaffected.

Labels as in rounds 1 and 2: **holds** (with how close), **holds, different constant**, **violated** (none), **could not test**.

## Table

"value" = the relative residual of an identity, or the quantity stated. Digits are those of the working precision after cancellation.

### Priority 1

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| U.1 | [v31 §3] Lemma U: the reduction of 𝐀(z)𝐕(zq) = 𝐕(z)𝐀(z) to u(z) = r(zq)/(zq²), s(z) = g(zq) − r(zq)/q and the two scalar equations | symbolic (sympy), entry by entry, then after the substitution | 4 + 2 | exact | holds |
| U.2 | the coefficient recursions g_n(1 − q^{2n}) = q(1 − qⁿ)u_{n−1}, u_n(q^{−n} − q^{n+1}) = …; n = 0; combined and downward recursions | Laurent polynomials of degree [−7, 7], symbolic | 14 + 3 | exact; at n = 0 the third equation is 0 = 0 and the fourth −u₀(q − 1) = 0 | holds |
| U.3 | the row: v₁(zq) = v₂(z) and the elimination to L·v₁ = 1 − g₀; Lemma U0's recursion c_n − qⁿ(1 + qⁿ)c_{n−1} = c·δ_{n,0} | symbolic | 2 | exact | holds |
| U.4 | every factor divided by is non-zero for \|q\| > 1 | 1 − qⁿ, 1 + qⁿ, 1 − q^{2n+1}, q^{−n} − q^{n+1}, 1 − q, 1 ± q^{−m}, 1 − q^{1−2m}; scan of 4000 q with \|q\| ∈ (1, 11], 30 % within 10⁻³ of the negative axis, k ∈ [−40, 40] | 6.4·10⁵ | min \|1 ± qᵏ\|/(1 − 1/\|q\|) = 1.0000: the bound \|1 ± qᵏ\| ≥ 1 − 1/\|q\| holds and is attained (k = −1, q < −1). No zero exists | holds, explicit constant |
| U.5 | the divergence step: \|u₋ₘ\|, \|c₋ₘ\| ~ \|q\|^{m²/2} | \|q\| = 1.001 (m to 4000), 1.01 on the negative axis, 1.1, 1.5 (negative axis), 3 | 6 | log\|u₋ₘ\|/(m²/2·log\|q\|) → 1 in every case (0.9994 at \|q\| = 1.001, m = 4001). Near the negative axis it starts above 1 and comes down (2.6 at m = 51, 1.04 at m = 401, \|q\| = 1.01) | holds |
| U.6 | [v31 §4] Theorem 22 (i): 𝐕(a) = 𝐒ᶜ(a, x)⁻¹𝐑(a′, x′)𝐒(a, x) = 1 | nine points with Im x < 0: \|q\| from 1.87 to 1900, q on the negative axis (x = 0.5 − 0.25i), Re x from −0.6 to 1.2, a complex, and a = 1.25 + 0.1i at x = −0.3 − 0.2i; 40 digits | 9 | \|𝐕 − 1\| ≤ 5.3·10⁻³⁶ (1.0·10⁻³⁵ at the a = 1.25 point), \|𝐑\| up to 1.7·10⁹ | holds |
| U.7 | the hypotheses of Lemma U for 𝐕: block form; det 𝐒 against the closed form (no zero); 𝐕(a + 1) = 𝐕(a); 𝐀𝐕(a + x) = 𝐕(a)𝐀 | points 7–9 of U.6 (for points 1–6 only \|𝐕 − 1\| was recorded) | 3 | det: 3.8·10⁻⁴⁰; period: 1.4·10⁻²⁰ (the a = 1.25 point; ≤ 4.4·10⁻³⁶ at the other two); commutation: 1.5·10⁻³⁶ | holds |
| U.8 | the supporting identities: 𝐒ᶜ(a + x) = 𝐒ᶜ(a)𝐀; 𝐒(a + 1) = 𝐂𝐒(a) on both half-planes; 𝐂ᶜ = conj 𝐂(−ā − 1, −x̄)⁻¹; conj p(−x̄) = p, conj T(−ā − 1, −x̄) = p⁴/T; p, T equal at (a′, x′); (a + 1)′ = a′ + 1 − 2x′ | points 7–9 of U.6, three more with Im x > 0; sympy | 6 | ≤ 2.7·10⁻³⁷ (𝐂ᶜ: 1.6·10⁻²⁹); exact | holds |
| U.9 | the counterexample 𝐕 = [1, −F(z), −F(zq); 0, 2, 0; 0, 0, 2] for \|q\| < 1; the bilateral sum solves L·y = 0; Proposition U (L𝒥 = 1, 𝒥(a) − 𝒥(a + 1) = 𝒾₀(a) at Im x < 0) | L·F = 1 exactly to q⁵⁹; two and three points | 7 | 1.3·10⁻²⁹; 2.9·10⁻³¹; 5·10⁻²³, 3·10⁻²⁴ | holds |
| T23.1 | [v32 §1] γ = T·S·T²·S·T (sign included) and the points of the word; S⁻¹(a′, x′ − 1) = T²S(a, x + 1) | sympy | 3 | exact | holds |
| T23.2 | 𝐉̃(−a′; x′ − 1) = E·𝐉̃(a; x + 1) | seven points, x near −0.55, −0.9, −1.05, 0 and \|x\| = 3.6; 30 digits | 7 | 3.6·10⁻²⁹ | holds |
| T23.3 | √(x′ − 1)/√(x + 1) = i·(1 + 2x)^{−1/2}, principal roots | upper half-plane: Re x from −10⁴ to 10⁴ (including −1 ± 10⁻⁹, −½ ± 10⁻⁹), Im x from 10⁻¹² to 10⁴ | 935 | 2·10⁻²⁰ (30 digits). In the lower half-plane the sign is −i at every point (not used by the proof) | holds |
| T23.4 | X₁ − X₂ = 2xx′ + 2, 1/X₁ − 1/X₂ = 2, a²/X₁ − a′²/X₂ = 2aa′, the dual-frame variables; C_T·diag(1, d, −d)·C_T = diag(1, id, −id); i·d = λ | sympy; 200 random points, Im x from 10⁻⁶ to 10, \|Re a\| ≤ 2 | 200 | exact; 1.5·10⁻²⁸ | holds |
| T23.5 | the domain: x + 1 ≤ 0 iff x ≤ −1, x′ − 1 ≥ 0 iff −1 ≤ x < −½ (and x = −½ excluded separately) | sympy; 20 000 random reals | 20 000 | exact; no exception | holds |
| T23.6 | Ω⁽³⁾ against 𝐉⁻¹Λ⁻¹𝐉′ above the axis | 13 points: x = 0.05 + 0.05i, −0.05 + 0.03i, −0.45 + 0.01i, −0.55 + 0.05i, −0.6 + 0.02i, −1.0 + 0.1i, −1.2 + 0.1i, −2.5 + 0.3i, 4 + 3i, …; a = 0.3 + 0.05i; 22 digits | 13 | 6.1·10⁻²² (\|Ω\| up to 160 at −0.55 + 0.05i) | holds |
| T23.7 | Ω⁽³⁾ against Ω⁽¹⁾ (and Ω⁽²⁾ for −½ < Re x < 0) below the axis | nine points: Re x from −1.5 to 0.5, near −1 and at 0.05 − 0.05i | 9 + 2 | 6.5·10⁻²² (Ω⁽¹⁾), 9·10⁻²¹ (Ω⁽²⁾) | holds |
| T23.8 | Ω⁽³⁾ continuous across (−½, 0) and (0, ∞); its 2 × 2 block (by series) across (−∞, −½] | x₀ = −0.4, −0.25, −0.1, 0.3, 1 at ε = 0.02 … 0.005 (quadrature); the block at ε down to 0.001 | 5 + 7 | across (−½, 0) and (0, ∞) the difference halves with ε at every point; across the cut it grows (see B.6). The series form of the block agrees with 𝐉⁻¹Λ⁻¹𝐉′ to 3·10⁻²⁶ at Im x down to 0.001 | holds |
| T23.9 | holomorphy at 0: mean value; negative Fourier modes | Ω(0.3, 0) from 𝐒(a, 1), conj 𝐒(−ā, 1), each a 24-point mean over \|x − 1\| = 0.2; circles \|x\| = 0.1, 0.25, 0.4 (24, 32, 48 and 128 points) | 4 circles | Ω(0) first row (1, 0.46127315692 − 0.33956055870i, 0.01972425163 + 0.48384336014i), v32 to all 10 digits. \|mean − Ω(0)\| = 4·10⁻¹² (r = 0.1, limited by Ω(0) itself), 2·10⁻⁸ (0.25), 10⁻² (0.4, 48 points: aliasing, see F2), 8·10⁻⁸ (0.4, 128 points); negative modes 2·10⁻¹⁷, 2·10⁻⁹, 2·10⁻³, 2·10⁻⁸ | holds |
| T23.10 | the radius of convergence of the Taylor series at 0 is ½ | 256 points on \|x\| = 0.45, k ≤ 160, a = 0.3; 20 digits | 3 entries | \|c_k\|^{1/k} at k = 160: 1.989 (Ω₁₂), 1.985 (Ω₂₂), 2.174 (Ω₃₃, decreasing from 2.227 at k = 40). Fit log\|c_k\| = k·s + A√k + B log k + C on k = 40 … 160: e^s = 2.0027, A = 1.54 for Ω₃₃ (rms 5·10⁻⁵); arg(c_{k+1}/c_k) → ±π: the singularity is at −½ | holds (radius ½; essential-type growth) |
| W.1 | [v33 §2] Lemma W: the word reproduces g and terminates; 0 < c₁ < c, m ≥ 1, 0 ≤ c₂ < c, c₂ even, g′ ∈ Γ₀(2), c₂ = 0 ⇒ g′ = T^{d₁} | all g with 0 < c ≤ 300, d ∈ [−2c, 2c] coprime to c, three representatives (a, b) each; exact integers | 109 980 words, up to 150 levels | no failure | holds |
| W.2 | the positivity chain, the closed forms of ξ, ξ′, and at every level of the iterated word the acted moduli ξ > 0, ξ′ < 0 | each word at x + d/c = 10⁻¹, 10⁻⁶, 10⁻³⁰, x = 10⁶, 10³⁰ and three random rationals; exact fractions | 879 840 | no failure | holds |
| W.3 | Lemma Σ, including E^m; 𝐁(x̃ + 2) = E·𝐁(x̃) | m = −2 … 3, two points each; 22 digits | 12 | 1.1·10⁻²²; 9.5·10⁻²³ | holds |
| W.4 | Theorem 24 (i) along the word | g = γ, (3 2; 4 3), (5 2; 12 5), (1 0; 4 1), (7 2; 10 3), (11 4; 30 11), (17 5; 44 13) (one to three levels) at points with Im g·x from 10⁻³ to 0.3 | 8 | 2.6·10⁻²¹ | holds |
| W.5 | the hard point of the v33 check: (17 5; 44 13) at (0.3, 0.3 + 0.25i), intermediate modulus −0.614374 + 0.000310i | 30 digits; first row against F(z_g), F(z_g q_g) at 90 digits (the H-rows would need about 400 digits there) | 1 | 8.6·10⁻²⁹ | holds |
| W.6 | Theorem 24 (iii), c < 0, by reflection | g = (1 0; −2 1), (3 −2; −4 3), (13 −5; −44 17) | 3 | 1.2·10⁻²² | holds |
| W.7 | not proved in v33: Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P) | 600 random pairs with c₁, c₂, c₁₂ > 0, \|c\| ≤ 40, random P; 200 pairs with g₁ or g₂ = Tⁿ; 30 digits | 1000 | 8.4·10⁻³¹ | holds (numerically) |
| B.1 | [v33 §3] Lemma B: tr 𝒜(z) constant at x₀ = −h/k; the degree bound ≤ k/2; 𝒜(zq₀) = A(z)⁻¹𝒜(z)A(z) | exactly in ℚ(ω_k)[1/z], all coprime 1 ≤ h ≤ k ≤ 12; degree with q generic, k ≤ 10 | 46 + 10 + 3 | constant in every case, equal to (−1)ᵏ; degree ≤ k/2; 8·10⁻³⁰ | holds |
| B.2 | tr 𝒞 is a polynomial of degree h in T with leading coefficient (−1)^h·p^{h(h+1)}; C_b⁻¹ = [0, −1; −T/p, −T] | p, T generic, h ≤ 8 (sympy) | 9 | exact | holds |
| B.3 | the order of the factors: B(a − h) = C_b(a − h)⁻¹ ⋯ C_b(a − 1)⁻¹·B(a) | the block of 𝐒 by series at x = 0.3 + 0.4i, h = 1, 2, 3 | 3 | 2·10⁻²⁵; the reversed order fails (1.0, 9·10⁻⁶) | holds |
| B.4 | at x₀ = +h/k both traces agree | exactly in ℚ(ω_{2h}), all coprime h, k ≤ 8 | 43 | tr of C_b(a + h − 1)⋯C_b(a) is constant and equal to (−1)ᵏ = tr 𝒜 in every case; at −h/k it varies with T (three examples) | holds |
| B.5 | the deduction of Theorem 25: det 𝐒 ≠ 0 at real x₀ < 0; x₁ < −½ ⇒ x₁′ > ½; 𝐉(−a) = Λ𝐉(a)Ω₋₁ with Ω₋₁ = 𝐒(a, x)⁻¹𝐒ᶜ(−a, x), Λ = diag(1, e^{−2πia}, e^{−2πia}) | closed form at five x₀ and three a; sympy; three points (22 digits) | 15 + 1 + 3 | \|det 𝐒\| between 4·10⁻²⁵ and 10¹⁰, never 0; x′ − ½ = −1/(4x + 2) > 0; 1.6·10⁻²² | holds |
| B.6 | the jump of Ω_γ across (−∞, −½) (2 × 2 block, by series) | x₁ from −0.52 to −3 (12 values), ε = 0.02, 0.01, 0.005, 0.0025; scan over 30 values of a at x₁ = −0.7, −1.5 | 48 + 60 | see F4: grows or fluctuates as ε → 0, never tends to 0; relative jump |Ω₊ − Ω₋|/max|Ω±| between 0.82 and 1.99 over all a tried; across (−½, 0) it falls like ε | consistent with Theorem 25 |

### Priority 2

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| P2.1 | [v30 §3] Lemma E: C₁ = sup_{s≤0} \|1/Φ_b\|, C₂ = sup_{s≥0} \|e^{πiy²}/Φ_b\|, C₃ = sup \|1/(1 + e^{2πy/b})\| on the line | \|x\| = 0.3, 1, 3; arg x = 10° … 178° | 24 | C₁ ≤ 4.7, C₂ ≤ 10.2, C₃ ≤ 37 (at 178°). C₃ grows like 1/(90° − \|arg b\|) (5.4, 9.6, 18.7, 37 at 165°, 172°, 176°, 178°); C₁, C₂ grow more slowly | holds, constants explicit |
| P2.2 | Theorem 20 and det 𝐒 at the edges | \|q\| = 0.94, 0.98 (arg x = 1.15°, 0.09°); arg x = 170° at \|x\| = 0.51, 0.91, 2.03; \|x\| = 0.014 (\|q\| = 0.94) and \|x\| = 7; a = 1.7 and −0.8 + 0.5i; 22 digits | 9 | 3.8·10⁻¹⁹ (x = 2 + 0.003i), elsewhere ≤ 5·10⁻²²; det ≤ 5·10⁻²² | holds |
| P2.3 | Theorem 21 (T), (γ) with λ = δ/δ′ against its formula; E₂² = −1 as a cocycle relation, Λ(E₂²) = diag(1, e^{−2πia}, e^{−2πia}); Proposition Q (ii) I(u; x) = I(u; 1/x) | three, three, two and four points (two with Im x < 0); 22 digits | 12 | 1.2·10⁻²², 1.1·10⁻²², 1.2·10⁻²², 3·10⁻²³ | holds |
| P2.4 | (R1)–(R4), (A0), (A1) and the two-line derivation of (R3), (R4) | exact integer series | to q⁷⁹⁷ | all six identities exact; the derivation checks symbolically | holds |
| P2.5 | [v31] Proposition 1 at random points; Proposition 2's domain | eight random (a, x), Re a ∈ [−1, 1.5], Im x ∈ [0.1, 2]; sympy | 8 + 1 | 2.3·10⁻²²; {x′ ≥ 0} = (−∞, −½) ∪ [0, ∞), as stated | holds |
| P2.6 | [v33 §4] c_k(z) as exact rational functions; Proposition T to order 8 | c_k for k ≤ 8 (sympy); against v3 at z = −1 and against F(z; e^{−t}); Proposition T at a = 0.3 + 0.4i, 0.1, and near the pole: \|1 − 2z\| = 0.188, 0.025; Taylor coefficients of Ω from 64 points on \|x\| = 0.2, 40 digits | 4·9 | c₀, c₁ as stated, only pole z = ½ (denominators (2z − 1)^{2k+1}); z = −1 values exact; the error of the truncated series scales as t⁹. Proposition T: residuals relative to the largest term ≤ 3·10⁻¹⁹ at all orders for the first three a; at \|1 − 2z\| = 0.025, 5·10⁻¹⁹ to order 6, 8·10⁻¹⁶ and 10⁻¹¹ at orders 7, 8 (coefficients up to 2·10⁴¹; at 25 digits the same orders fail completely, so this is cancellation) | holds |
| P2.7 | E₂⁴ = 1, E₂²T = TE₂² and the presentation ⟨T, E₂ \| E₂² = −1⟩ | exact; all reduced words with 1 … 6 letters E₂ separated by T^n, 0 < \|n\| ≤ 4 | 599 184 | E₂² = −1, so both relations hold; no reduced word is ±1; Σ_m = −γ^{−m} | holds (consistent with ℤ ∗ ℤ/2) |

### Priority 3

| id | where | domain tested | samples | worst value (where) | verdict |
|---|---|---|---|---|---|
| P3.1 | [v27] each correction answers round 2: F1 (Theorem 15′ with κ = X·Vol/2π), F2 (the measured sector), F3 (Lemma J: the turn is pointwise, x ≤ 1), F5 (the factor remark) | reading; and the facts behind Theorem 15′: \|Π\| in closed form, \|W\|·\|1 + W\| = 1, the ranges of \|W\| and \|(1 + 2W)/(1 + W)\|^{1/2}, X·T_dec and X·T_J at a = 0.001, X = 800 | 24 + 2000 | \|Π\|: 2·10⁻²⁸; \|W\| ∈ [0.6180, 1.6180], ratio ∈ [1.1755, 1.9021]; κ = 0.385, X·T_dec = 599.4, X·T_J = 5827, as stated | holds |
| P3.2 | [v28 §2] Proposition N (N1)–(N5) | exact (Laurent) series | to q³⁹⁹ | all nine identities exact (N4 needs n down to −60 and k up to 120 at this order) | holds |
| P3.3 | [v28 §1] Theorem 19: the exponent of ψ₁\* and f₁\* on rays arg x = ε | ψ₁\*: ε = 2° … 25°; f₁\*: ε = 0.5° … 5°; \|x\| = 0.016, 0.008, 0.004, series at up to 1000 digits | 39 | slope of log\|f\| + ½ log\|t\| against 1/\|t\| equals λ₁(ε) to 4 digits up to ε = 16° (0.0692 against 0.0688), beyond the proved 10°; λ₂(ε) for f₁\* up to 2.5° (0.0089 against 0.0095). Past the zero of λ the slope goes to 0, as the bounded terms take over | holds, also beyond the stated rays |
| P3.4 | [v29 §1] the two Casoratian identities; Rogers' false theta identity; the reduction f₁ψ₀ − f₀ψ₁ = ½(f₁B₀ − f₀B₁) = B₁ψ₀ − B₀ψ₁; "B_j are theta products" | exact series | to q²⁹⁹ (q³⁹⁹) | the identities and the reduction exact. B_j: see F5 — sums of two theta products, not products | holds; one wording correction |
| P3.5 | [v29 §3] 𝒲 equation, K(a) + K(a + 1) = −I(a/b), K = Σ_{j≥1}(−1)ʲI((a − j)/b), J(a/b) + J((a + 1)/b) = I(a/b), Theorem Z | four points, one with Re a = −1.3; 25 digits | 20 | ≤ 1.4·10⁻²⁴ | holds |

## Findings, ordered by how much depends on them

**F1. Lemma U and Theorem 22 (i) are sound, and the uniqueness step has an explicit margin.** The proof divides only by factors 1 ± qᵏ, k ≠ 0, which satisfy |1 ± qᵏ| ≥ 1 − 1/|q| for |q| > 1. So nothing vanishes anywhere on |q| > 1, including q on the negative real axis. As |q| → 1⁺ the bound degenerates, but only the rate of divergence slows down (|u₋ₘ| ~ |q|^{m²/2} is reached after m ≫ 1/log|q|), not the conclusion. Numerically 𝐕 = 1 to 35–41 digits. The application needs 𝐒ᶜ(a, x) and 𝐒(a′, x′) at Im x < 0, and with Re a ≥ 1 these are badly conditioned. At the brief's point a = 1.25 + 0.1i, x = −0.3 − 0.2i the entries reach 1.7·10⁹ (for 𝐑) and the period check 𝐕(a + 1) = 𝐕(a) loses 20 of 40 digits, as the brief warned. The identity itself still holds there to 10⁻³⁵. Since v32 gives an independent proof of the same statement (Theorem 22 (i) from Theorem 23), Theorem 22 now rests on two checked arguments.

**F2. Ω_γ is holomorphic at 0; its Taylor series has radius ½, with coefficients of essential-singularity type.** The fit log|c_k| = k·s + A√k + … gives e^s = 2.0027 with A ≈ 1.5 for Ω₃₃, and |c_k|^{1/k} rises towards 2 from below for Ω₁₂, Ω₂₂ (1.99 at k = 160). The argument of c_{k+1}/c_k tends to ±π, so the nearest singularity is the end point −½ of the cut, where x′ − 1 → ∞ and a′ → ∞. Two practical consequences:
- **Cauchy means need many points.** Over |x| = r with N points the aliasing error is of the order of the N-th Taylor term, about (2r)^N·e^{A√N}. At r = 0.4 and 48 points the mean is off by 10⁻² and the negative Fourier modes by 2·10⁻³, which looks like a failure of the mean-value property but is not: with 128 points on the same circle both drop to 8·10⁻⁸ and 2·10⁻⁸.
- **Proposition T**, which uses these coefficients, should be evaluated on circles of radius ≤ 0.2 (as v33 and my P2.6 do). Near the pole z = ½ it also needs extra digits: at |1 − 2z| = 0.025 the coefficients reach 10⁴¹, and at 25 digits orders 7, 8 come out wrong by 100 %, while at 40 digits they hold to 10⁻¹¹.

**F3. Lemma W and Theorem 24 hold exactly; Λ_g is multiplicative.** Every inequality of Lemma W holds for all g with c ≤ 300. More important for Theorem 24 (ii), the iterated word keeps ξ > 0 and ξ′ < 0 at every level, at real x arbitrarily close to −d/c. Numerically (i) holds for words of one to three levels and for c < 0. The v33 check's 3·10⁻³ at (17 5; 44 13) was its double-precision quadrature at the modulus −0.6144 + 0.0003i: at 30 digits the identity holds to 9·10⁻²⁹. The multiplicativity of Λ_g, open item 2 of v33, holds to 10⁻³⁰ on 1000 pairs. A proof should be short: Λ_g is the elementary part of Theorem 24 (i), and 𝐉 is invertible.

**F4. Lemma B is exact; the boundary is wild, not just a jump.** The traces behave exactly as stated, including the consistency at +h/k (value (−1)ᵏ there for all 43 pairs). The numerical jump of the block across (−∞, −½), measured by series on both sides, grows as ε → 0: at x₁ = −2 it is 8, 39, 910, 5·10⁵ for ε = 0.02, 0.01, 0.005, 0.0025. At other points it fluctuates (−0.8: 2.6, 0.25, 4.1, 3.7). It never tends to 0, and across (−½, 0) it falls linearly in ε, as it must. Theorem 25 concerns joint continuation in a; I looked for a single a at which the jump vanishes. Relative to the size of the block, |Ω₊ − Ω₋|/max |Ω±| at ε = 0.005 lies between 0.82 and 1.94 for 30 values of a (Re a = 0 … 0.9, Im a = −0.4, 0, 0.4) at x₁ = −0.7, and between 0.97 and 1.99 at x₁ = −1.5. At a = 0, ¼, ½ and i it is 1.69, 1.59, 1.85 and 0.995. So the jump is as large as the function itself for every a tried: no sign of a value of a at which Ω_γ(a, ·) would continue.

**F5. v29, later remark: B_j are not theta products.** Watson's bilateral sums B₀ = f₀ + 2ψ₀ and B₁ = f₁ + 2ψ₁ satisfy, exactly to q³⁹⁹,

  B₀ = 2θ₄(−q)G(−q) − θ₄(q)G(q),  B₁ = 2θ₄(−q)H(−q) + θ₄(q)H(q)

(from the chains (A0), (A1) of v30 §1 and their companions 2φ₀(−q²) − f₀ = θ₄G, f₁ + 2φ₁(−q²)/q = θ₄H). B₀ vanishes at q = −0.28685627, so it is not a product of factors (1 − ωqⁿ)^{±1} with |ω| = 1. Its product exponents grow like 3ⁿ, and those of B₁/3 are not integers. So "which are theta products (Watson 1937, §7; … Mc Laughlin (4.1), (4.2))" should read "which are theta functions (each a sum of two theta products)". The point of the remark stands: f₁ψ₀ − f₀ψ₁ = ½(f₁B₀ − f₀B₁) is linear in the mock theta functions with modular coefficients. I did not consult Mc Laughlin's paper; if its (4.1), (4.2) are products, they are of other functions.

**F6. Smaller points.**
- **[v31 §6, remark] large integrands at −ā.** At Im x < 0, 𝐒 and 𝐒ᶜ have entries up to 10²⁶ at Re a ≥ 1, against determinants of order 1. Working at 40 digits (with guard digits for the quadrature) is enough for every point tried. Reducing Re a with the dual shift, as v31 does, is the cheaper way.
- **Near the negative real axis the line method is impractical below a gap of about 5°.** At arg x = 173° (gap 3.4°) one evaluation of 𝐒 needs about 6·10⁵ nodes at 80 digits. So Theorem 20 and the first row of Ω were tested up to arg x = 170° (and |arg x| down to 0.09° on the positive side), and the 2 × 2 block, by series, much closer (distance 10⁻³ from the cut). This is a limit of the method, not of the claims.
- **[v33 Theorem 24]** the Euclid words are long for some g: up to c/2 levels (c₂ = 2c₁ − c can decrease by 2 per step). The proof does not depend on the length; numerically, long words multiply many matrices 𝐒^{±1}, which costs digits.
- **[v32 T23.3]** the branch identity √(x′ − 1)/√(x + 1) = i(1 + 2x)^{−1/2} holds on the whole upper half-plane, and with −i on the whole lower half-plane. The proof only uses Im x > 0 and then continues the right side, so this is consistent. A reader might be tempted to use λ below the axis, and there it would be wrong by a sign.
- **[v28 Theorem 19]** the asymptotic exponents hold numerically on rays beyond the proved ranges: λ₁ for ψ₁\* up to ε = 16° (it changes sign at 17.1°), λ₂ for f₁\* up to its zero at 2.52°.

## Not tested

- **Moduli within about 5° of the negative real axis** for the first row of 𝐒 and Ω. Only the 2 × 2 block (by series) was taken closer; see F6.
- **The analytic steps of Proposition E and Lemma E** (Morera, Fubini, the functional-equation bound near x₀ > 0) were read, not re-derived. Only the constants of Lemma E were measured.
- **Theorem 25's identity-theorem step** was read (it is standard), not tested; there is nothing numerical to test beyond B.1–B.6.
- **Proposition Q (iv)** (the residue sums diverge for Im x < 0) was not tested. It is a derivation, and Proposition Q (iii) covers the series side.
- **v28 Proposition N** was tested as exact series only, not the remark on generalised Nahm sums (N5's tetrahedron equation).
- **The modular reading of D(z) and of the right side of v29's identity**: open there, not tested.
- **Mc Laughlin's (4.1), (4.2) and Watson 1937**: not consulted (F5 rests on the exact series).
