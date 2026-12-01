# Stress test, round 8: the law at the cusp 1 (v72, v73), the growth rates (v71, v74), the uniqueness of v70

1 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v8.md`. Subjects: `docs/addendum-v70.md`–`v73.md`, and v74 for the constants of Theorem 62.

Scripts: `psi_star/stress8/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v74` or `psi_star/resurgence/`. The chain was tested at its links with quantities that do not come from the addenda:
- J and I below the axis: my Theorem 37 from round 6b (tested there against quadrature), and, as a second method, direct quadrature along b·L\*;
- I above the axis: my round-4 quadrature;
- N, M of the pair: my round-4 quadratures, and my Theorems 37, 38;
- G, W, 𝔱: my round-6b series.

Done: Priorities 1 and 2. **Not done: Priority 3** (the complete expansion at q = 1, the Habiro test, and Theorem 40, Lemma P13, Steps A, B of Theorem 43) for the fourth round running.

## Summary

**Nothing is violated.** S3, E and the route of Proposition U hold at every point, including |Re x| > 1 and Im x from −0.1 to −2. There are two corrections:
- **The second-order defect of v72 is not real.** At x = 0.3 − 0.6i, D·V₊ and D·G + d are 10⁻²³ with both of my independent N, M. v72's 10⁻¹² there came from its own N, M (its "class of v56"), as v72 suspected.
- **The exponent 1.1 in Theorem 62 is not sharp.** W(e^{−ε})/(¼ρ₊) − 1 decays like e^{−c/ε} with c ≈ π²/6 = 1.645, not 1.1.

There is also one notation trap: ϕ in v71–v74 is (√5 − 1)/2, not the golden ratio. With the golden ratio the constant of W would be off by ϕ².

- **S3 (Theorem 67), end to end.**
  - Ψ = 𝒩 + ℳ·G(−P) equals X·U₊ + Y·U₋ at 12 points (Re x = −2.3, −0.4, 0.3, 1.7; Im x = −0.1, −0.5, −2). At 22 digits the agreement is ≤ 2·10⁻²⁰; the row Im x = −2, where |Ψ| = 9·10⁻⁶, reaches 3·10⁻²⁸ at 32 digits.
  - The same holds with J, I by direct quadrature (second method) at 0.3 − 0.6i and −2.3 − 0.5i (|P| = 0.75): ≤ 1.3·10⁻²¹.
  - X and Y agree with their second forms (v73) to 10⁻²². Theorem 63 (a) holds.
  - Periodicity Ψ(x + 1) = Ψ(x + 2) = Ψ(x) holds at four x, to 10⁻¹⁹ … 10⁻²².
- **Fourier coefficients.** From 64 points on Im x = −0.15 (|Q| = 0.39), the coefficients of 2Ψ₁ and 2Ψ₀ for n = −3 … 30 agree with my exact series to a relative 9·10⁻¹⁶ at every n. The coefficients of Q⁻³ … Q⁰ vanish to 7·10⁻¹⁶. All coefficients of 2Ψ₁, 2Ψ₀, X and 2Y are integers to Q³⁰.
  - 2Ψ₁ continues 299124, 475884, 742334, 1138075, 1718178, 2558588, 3762756, 5470814, 7871252, 11215244, 15835748.
  - 2Ψ₀ reaches 459236 at Q²⁵, then 449910, 353694, 108768 and turns negative at Q²⁹ (−377699, −1241580).
- **Observation E (Theorem 64).**
  - Both relations hold at the 12 points: ≤ 10⁻¹⁸ at 22 digits, 3·10⁻²⁹ at 32.
  - With the principal power Q^{−1/4} in κ₋ the second relation fails by 2.0 at all six points with |Re x| > 1. This is the 24th-root-of-unity trap of the brief; v72's convention is right.
  - Step 1 (Proposition Q (ii)): I(a′/b; x) below the axis (my Theorem 37) equals I(a′/b; 1/x) above it (my round-4 quadrature) at a′ = ±½, x ± ½ and three x, to ≤ 1.2·10⁻²².
- **Lemma P41 and the route of Proposition U** (five x, including 1.7 − 0.1i and 0.3 − 0.1i).
  - I resolved the state-integral vector (c_aI(a/b))_a, from my Theorem 37, in the frame. Its components are −½κ₊B₁(−P) and ½κ₋A₁(−P) to ≤ 1.4·10⁻²² (Theorem 64, second column).
  - Its U₋-component equals P₀b·C″·(𝐯₁)₋, with C″ taken from my own Theorem 37 series and 𝐯₁ from the Υ q-series, to ≤ 1.4·10⁻²². This is the route by which Proposition U is proved, tested from the integral side.
  - 𝐯₁ has no U₊-component (≤ 2·10⁻²³ relative), and Proposition U holds numerically (≤ 9·10⁻²³).
  - Lemma P41 (i), (ii), the five values of (iii) and Lemma P37: ≤ 4·10⁻²⁰.
- **Theorem 63 (b), (c).**
  - (b) holds with my own Mordell integral at four x (≤ 8·10⁻²⁰).
  - (c): σ^h = ½κ₊s^h(−P) and Z = −2^{−12}Q^{−1}(−Q;Q)^{−24} hold. With W₁ = W + E(Z)s^h in the law (E = Z², e^Z, 3), the free component is X + E(Z)σ^h and Y is unchanged.
  - Z^d·σ^h·Q^d → 2^{−12d}·(−½) as Q → 0 (d = 1, 2; to 8 digits at Im x = −4), so X₁ has a pole of order d.
  - Two precision notes. At 1.7 − 0.1i, σ^h = 2·10⁻¹⁵ is a small difference of large terms: 7·10⁻⁷ at 22 digits, 5·10⁻²⁰ at 35. At −0.4 − 2i with E = e^Z, |Z| ≈ 70 makes X₁ ~ 10³⁰, and Y₁ is lost to that cancellation at 22 digits.
- **The defect D of v72 §3, Remark 1.**
  - At four x, with N, M of the pair from my round-4 quadratures and, independently, from my Theorems 37, 38: det D, D·V₊ and D·G + d are ≤ 3·10⁻²² in all cases. D·V₋ = 0.048–0.116, so D has rank one as v72 says.
  - At x = 0.3 − 0.6i, where v72 had 10⁻¹², I get 4·10⁻²³ and 2·10⁻²³ with my two methods. The 10⁻¹² was v72's own N, M.
- **Theorem 62 and v74 on the radii.**
  - W(−e^{−ε})·e^{−π²/(20ε)}/C with C = √2ϕ/5^{1/4} = 0.584500 tends to 1 (0.99891 at ε = 0.003125). Richardson extrapolation of log(ratio)/ε gives −0.3503288904, which is b₁ = 3/5 − 17√5/40 to 2.5·10⁻¹¹. The next term gives b₂ = 0.1261486, against v74's 12389/3200 − 67√5/40 = 0.126149.
  - W at R = +1: δ = |W/(¼ρ₊) − 1| is 1.8·10⁻⁷, 6·10⁻¹⁰, 1.3·10⁻¹⁵, 5.5·10⁻²⁶, 4.7·10⁻³⁷ at ε = 0.12, 0.08, 0.05, 0.03, 0.02. −ε·log(δ/√ε) oscillates around 1.64 (1.60, 1.64, 1.69, 1.63). So the true exponent is π²/6, and **1.1 holds but is not sharp**.
  - 𝔪(−R) at +1: equal to −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)} to 3·10⁻⁶ at ε = 0.1 and to 12 digits at ε ≤ 0.025.
  - 𝔪(−R) at −1 lies in (0, 1) and tends to ½.
  - ω(−R) at +1 lies in (0, 1 + (π/(8ε))^{1/2}) and tends to ⅓.
  - ε·log ω(−R) at −1 falls to 0.838 at ε = 0.006 (towards π²/12 = 0.822). ε·log φ₀, φ₁ at +1 fall to 0.101, 0.098 (towards π²/120 = 0.082).
  - φ₀, φ₁ at −1 → 1, −1 (0.9939, −0.9878 at ε = 0.006).
- **Off the radius, and Theorem 61.**
  - log|W|/Y at u = 1 − 1/w is the same for Re w = 0, 0.5, 3, 10, 30 to 1 % at Y = 10 and to 10⁻⁴ at Y = 80. It rises to 0.1502 at Y = 80, towards π/20 = 0.1571.
  - φ₀, φ₁ → 1, −1 also at Re w = 10, 30, 100 as Im w grows (0.984, −0.969 at w = 100 + 100i).
  - At Im w = 1 and Re w = 100 they are far from the limits (1.97 + 3.67i), which the theorem allows (|Re w| ≤ c₀).
- **Theorems 59, 60 (v70).** I searched numerically among truncated pairs of the shape. The homogeneous laws (H_F) and (H_Ψ) have exactly one null direction: singular values 1.8·10⁻¹⁵ against the next 1.1·10⁻⁵, and with longer truncation 3.7·10⁻²⁰ against 4.7·10⁻⁸. Its leading coefficients are 3, 1, 1, 2 (and −2 for (H_Ψ)), as for (A_h, B_h). The next coefficients are A₁: 2, 3, 1 and B₂: 1, 1, 0. So no second solution exists below this truncation.

---

## Table

### Priority 1: the law at the cusp 1 (v72, v73)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v72 S3 / v73 Thm 67] Ψ = X·U₊ + Y·U₋, J and I from my Theorem 37 | Re x ∈ {−2.3, −0.4, 0.3, 1.7} × Im x ∈ {−0.1, −0.5, −2} | 12 | 1.9·10⁻²⁰ (1.7 − 0.1i, \|P\| = 0.90); Im x = −2: 4.7·10⁻¹⁹ at 22 digits, 3.4·10⁻²⁸ at 32 | holds |
| 1.2 | the same, J and I by direct quadrature along b·L\* | 0.3 − 0.6i, −2.3 − 0.5i | 2 | 1.3·10⁻²¹ | holds |
| 1.3 | [v72 §3] Ψ(x + 1) = Ψ(x + 2) = Ψ(x) | 0.3 − 0.6i, −2.3 − 0.5i, 1.7 − 0.1i, −0.4 − 2i | 4 | 3.5·10⁻¹⁹ (−0.4 − 2i, \|Ψ\| = 9·10⁻⁶) | holds |
| 1.4 | Fourier coefficients against the exact series | 64 points on Im x = −0.15; n = −3 … 30 | 68 | relative 8.6·10⁻¹⁶ | holds; all coefficients integral to Q³⁰ |
| 1.5 | [v72 E / v73 Thm 64] ℳV±(−P) = κ±U± | the 12 points | 24 | 1.1·10⁻¹⁸ at 22 digits; 2.9·10⁻²⁹ at 32 | holds |
| 1.6 | κ₋ = i·Q^{−1/4}κ₊ with Q^{−1/4} = e^{2πix/4} | principal power as control | 12 | principal: fails by 2.0 at all 6 points with \|Re x\| > 1 | as claimed |
| 1.7 | [v73 Thm 64, Step 1] Proposition Q (ii) | a′ = −½, ½, x − ½, x + ½ at x = 0.3 − 0.6i, −2.3 − 0.5i, 1.7 − 0.4i | 12 | 1.2·10⁻²² | holds |
| 1.8 | [v73 Thm 64, column 2] (c_aI(a/b))_a = ½[−κ₊B₁U₊ + κ₋A₁U₋] | x = 0.3 − 0.6i, −2.3 − 0.5i, 1.7 − 0.1i, −0.4 − 2i, 0.3 − 0.1i | 5 | 1.4·10⁻²² | holds |
| 1.9 | [v73 Prop. U, its route] U₋-component of the state integrals = P₀b·C″·(𝐯₁)₋, C″ from my Theorem 37 | the same | 5 | 1.4·10⁻²² | holds |
| 1.10 | [v73 Prop. U] 𝐯₁ = −iQ^{−1/8}(Q²;Q²)∞U₋; (𝐯₁)₊ = 0 | the same | 5 | 8.9·10⁻²³; 1.7·10⁻²³ | holds |
| 1.11 | [v73 Lemma P41 (i), (ii), (iii); P37] | the same | 5 × 8 | 4.4·10⁻²⁰ (C at 1.7 − 0.1i) | holds |
| 1.12 | [v73 Thm 66, P39] X, Y second forms | the 12 points | 24 | 6.8·10⁻¹⁹ at 22 digits (Im x = −2); 2.7·10⁻²⁹ at 32 | holds |
| 1.13 | [v72 Thm 63 (a)] X = n₊ + ½κ₊W(−P), Y = n₋ + ½κ₋𝔱(−P) | the 12 points | 24 | 3.9·10⁻¹⁹ | holds |
| 1.14 | [v72 Thm 63 (b)] n₊ with my own Mordell integral | 4 x | 4 | 8.3·10⁻²⁰ | holds |
| 1.15 | [v72 Thm 63 (c)] σ^h, Z; X₁ = X + E(Z)σ^h, Y₁ = Y from the law; E = Z², e^Z, 3 | 4 x | 20 | ≤ 1.2·10⁻²¹; σ^h at 1.7 − 0.1i: 7·10⁻⁷ at 22 digits (\|σ^h\| = 2·10⁻¹⁵, cancellation), 5·10⁻²⁰ at 35 | holds |
| 1.16 | [v72 Thm 63 (c)] pole of Z at Q = 0 | x = 0.3 − iy, y = 1 … 4 | 8 | Z^dσ^hQ^d → −2^{−12d}/2 to 8 digits | holds |
| 1.17 | [v72 §3 Rem. 1] D·V₊ = 0, D·G + d = 0, rank D = 1 | x = 0.3 − 0.6i, −0.4 − 0.7i, −2.3 − 0.5i, 1.7 − 0.4i; two independent N, M of the pair | 8 | ≤ 2.7·10⁻²²; D·V₋ = 0.05 … 0.12 | holds (v72's 10⁻¹² was its own numerics) |

### Priority 2: the growth rates and the uniqueness of v70

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v71 Thm 62, v74] W(−e^{−ε}) ~ C·e^{π²/(20ε)}(1 + b₁ε + b₂ε² …), C = √2ϕ/5^{1/4}, ϕ = (√5 − 1)/2 | ε = 0.4 … 0.003125, Richardson | 8 | b₁: 2.5·10⁻¹¹; b₂ = 0.1261486 (v74: 0.126149) | holds |
| 2.2 | [v71 Thm 62] W = ¼ρ₊(1 + O(e^{−1.1/ε})) at R = +1 | ε = 2 … 0.02 | 13 | the error decays like e^{−c/ε}, c ≈ π²/6 (1.60 … 1.69 at ε ≤ 0.08) | holds, not sharp (true constant ≈ π²/6) |
| 2.3 | [v71 Thm 62] 𝔪(−R) at +1 | ε = 0.2 … 0.00625 | 6 | 3·10⁻⁶ at ε = 0.1; 12 digits at ε ≤ 0.025 | holds |
| 2.4 | [v71 Thm 62] 𝔪(−R) at −1 in (0, 1); ω(−R) at +1 in (0, 1 + (π/(8ε))^{1/2}) | the same | 12 | → ½; → ⅓ | holds |
| 2.5 | [v71 Thm 62] rates π²/12 (ω at −1), π²/120 (φ at +1) | the same | 12 | 0.838, 0.101 at ε = 0.006, falling | consistent (log corrections) |
| 2.6 | [v70 Thm 61 (a)] φ₀ → 1, φ₁ → −1 at −1 on the radius | the same | 6 | 0.9939, −0.9878 | holds |
| 2.7 | the rate at −1 off the radius | w = s + iY, s = 0, 0.5, 3, 10, 30; Y = 10 … 80 | 20 | log\|W\|/Y independent of s to 10⁻⁴ at Y = 80; 0.1502 → π/20 | holds |
| 2.8 | [v70 Thm 61 (b)] at large \|Re w\| | s = 10, 100; Y = 1 … 100 | 8 | → 1, −1 as Y grows; at Y = 1, s = 100: 1.97 + 3.67i (outside the theorem's \|Re w\| ≤ c₀) | holds |
| 2.9 | [v70 Thms 59, 60] null space of (H_F), (H_Ψ) among truncated pairs of the shape | 42 τ near \|τ\| = 1; 44 and 56 unknowns | 3 | one singular value 1.8·10⁻¹⁵ / 3.7·10⁻²⁰, next 1.1·10⁻⁵ / 4.7·10⁻⁸; leading coefficients 3, 1, 1, ±2 | holds |

---

## Findings, by how much depends on them

1. **The law at the cusp 1 holds link by link (1.1–1.13).** I tested Theorem 64 at its first step (Proposition Q across the axis). Theorem 67 holds at its end (S3 at 12 points and by Fourier coefficients to Q³⁰) and in between (Lemma P41, the second forms of X, Y). Proposition U's route holds from the integral side, the part the brief called weak by construction. None of these depends on code from v72–v74.
2. **v72's defect at 10⁻¹² is numerical (1.17).** With two independent sets of N, M of the pair, the rank-one statement holds to 10⁻²² at the point where v72 saw 10⁻¹².
3. **Theorem 62's exponent 1.1 at R = +1 is not sharp (2.2).** The correction W/(¼ρ₊) − 1 decays like e^{−π²/(6ε)} up to an oscillating factor and powers of ε. That is the size of 1/ρ₊, as if the next term were a constant times ρ₊⁰.
4. **Notation trap (2.1).** ϕ = (√5 − 1)/2 in v71–v74. A reader who takes ϕ to be the golden ratio gets a constant 2.6 times too large. v74 states the convention; v71's summary table does not repeat it next to the constant.
5. **New exact data.** 2Ψ₁, 2Ψ₀, X, 2Y are integral to Q³⁰. The coefficients of 2Ψ₀ peak at Q²⁵ and change sign at Q²⁹, as those of 2Ψ₁ do at Q¹² (v72 §3, Remark 3).

## Not tested

- **Priority 3 in full:** the complete expansion at q = 1 [v49 §2, §4]; the Habiro test [v50]; Theorem 40, Lemma P13, Steps A and B of Theorem 43. Not done in rounds 6–8.
- Theorem 60 for the inhomogeneous laws with Ramanujan's functions themselves. I searched only the homogeneous laws; the inhomogeneous statement follows from that by linearity, given Theorem 16.
- The proofs of v70–v73: I read only the parts that the tests touch (Theorem 64 Steps 1–5, Lemma P41, Proposition U, Theorem 63) and found no gap.
