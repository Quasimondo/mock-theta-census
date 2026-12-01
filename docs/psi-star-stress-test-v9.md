# Stress test, round 9: the other halves, the lattice, and the q-Borel sums on the other side (v75–v84)

1 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v9.md`. Subjects: `docs/addendum-v75.md`–`v84.md`.

Scripts: `psi_star/stress9/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v84` or `psi_star/resurgence/`. The chain was tested at its links with quantities that do not come from the addenda:
- J and I below the axis: my Theorem 37 from round 6b, and, as a second method, direct quadrature along b·L\*;
- N, M of the pair above the axis: my round-4 quadratures;
- G, W, 𝔱, V±: my round-6b series; s^h: my round-7 Weber functions;
- the q-Borel sums: typed in from v79 §1 and Theorem 78 of v81, summed in my own code (`borel9.py`);
- the lattice sums ν_i, Υ_i, Ψ_i, 𝔑_I, Θ^{(I)}: exact Laurent series from their definitions on all of ℤ (`lattice9.py`).

Done: Priorities 1 and 2. **Not done: Priority 3** (the complete expansion at q = 1, the Habiro test, Theorem 40 and Lemma P13), for the fifth round running. Theorem 43, which Priority 3 also names, is now Theorem 73 of v76, and that is tested here (2.1, 2.3).

## Summary

**Nothing is violated.** Theorem 82, Lemma P49 and Lemma P50, the three statements the brief made a stop condition, hold at every point I tried. There are three remarks and one limit of my own tools:
- **The control of Theorem 84 does not discriminate (1.14).** At the two points z = −1, −1/R², the wrong pairing ν̃ = e^{−2πiβ/u} satisfies the law as well as the right one, to the same 10⁻²⁰. That is no defect of Theorem 84: by Theorem 80 the vector (g_ν(−1), g_ν(−1/R²)) depends on ν only through T_B(−ν)², and T_B(−1/ν) = −T_B(−ν). The wrong pairing is ν ↦ 1/ν. A test of the pairing in the law of the pair needs other points z.
- **The annulus in Theorems 72 (c) and 73 (b) is only the proof's (2.2).** The closed forms for Υ and Θ are holomorphic in 0 < |z| < 1, and the lattice series converge there. Both identities hold at |z| = ½|q|, to 10⁻³⁸. For the signed sums Ψ (Theorem 74 (a)) the edge |z| = |q| is real: at |z| = 1.02|q| the series converges with ratio 0.98, and it matches only once the geometric tail is added (then 10⁻³⁶).
- **ε(−R) is exponentially small at x = 1.7 − 0.1i (1.10).** There ε(−R) = −s^h/8 ≈ 6·10⁻¹⁶. So the relative errors of 1.6·10⁻⁶ (24 digits) and 2·10⁻¹² (34 digits) are absolute errors of 10⁻²¹ and 10⁻²⁷. At 50 digits the relative error is 2·10⁻²¹. The identity holds.
- **My Theorem 37 series breaks down at large Im a (1.12).** For Observation L1 at k ≤ −4 (Im a up to 12), my round-6b Theorem 37 code loses accuracy: at Im x = −0.1 it stays at 10⁻¹² for k = −4 at 22 and 34 digits, and at Im x = −2 it is useless. Direct quadrature gives 10⁻³² at 32 digits for the same cells. This is a limit of my code, not of L1. It does not affect the other parts, where |Im a| ≤ 2.

The detail:

- **Theorem 82, end to end.**
  - f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a) holds for the three pairs at the 12 points of round 8, with Re x ∈ {−2.3, −0.4, 0.3, 1.7} and Im x ∈ {−0.1, −0.5, −2}.
  - Off the lattice (three a per point) the error is ≤ 2.9·10⁻²¹ at 22 digits.
  - At a 10⁻⁶ from the poles −μ⁻¹Q^k (k = 0, 1), where |F°| reaches 4·10⁴, the error is ≤ 2.3·10⁻¹⁷ at 22 digits. At 32 digits it is ≤ 5·10⁻²⁸ (two rows rerun), so the loss was conditioning.
  - The mean form F° = Φ[U°] holds with the same errors. The exception is the row Im x = −2, where |F°| = 8·10⁻⁶ and the relative error is 3·10⁻¹⁹ at 22 digits and 1.5·10⁻²⁹ at 32.
  - With J, I by direct quadrature (second method) at 0.3 − 0.6i and −2.3 − 0.5i: ≤ 8.6·10⁻²².
- **Theorem 83 (v84).**
  - The duality holds for every direction with ν = e^{2πiα/x}. I tried 5 x and 5 α each, including α within 0.003 of the lattice ℤ + xℤ: ≤ 5.1·10⁻²¹.
  - The pairing of v81, ν = e^{−2πiα/x}, fails by 0.45 … 10 at every one of the 25 cells, as v84 says.
- **Lemma P49 and Proposition Q (i).**
  - At 4 x × 2 a: L j₀ = 1, L i₀ = L i₁ = 0, the shifts a → a + 1 of (b), and, for g = g₋₁ + 0.7·n_P and for a generic g_ν, the period 1 and (E_{Q,1}) of Φ[g].
  - All hold to ≤ 5·10⁻²³ at 24 digits.
- **Lemma P50.**
  - 𝒦[n_P] = κ·n_Q holds at 5 x and 3 generic a to ≤ 4·10⁻²⁴.
  - At a 10⁻⁷ from the poles z = −Q^k (k = 0, 1, −1, 2), where both sides are up to 10⁶, it holds to ≤ 1.1·10⁻¹⁷.
  - One cell, x = −0.4 − 2i with k = 1, gave 1.9·10⁻¹³ at 24 digits by both methods. There the residue is small, so the pole parts cancel. At 34 digits it is 2.9·10⁻²³.
- **Theorem 81 / Lemma P52.**
  - ε(ν)κ₊ = ½(Q;Q²)²∞[ĉ − c_QT_Q(−μ)²] holds for the three points of order two and a generic direction, together with P52 (b)–(e).
  - I tested 6 x, towards the cusp down to |Q| = 5·10⁻¹³: ≤ 7·10⁻²⁰. The ε are from my Borel sums and my G.
  - The exception is the direction −R at 1.7 − 0.1i (third bullet above).
- **Theorem 80 completely** (the part the earlier spot check left open), at 5 x. The ε are from my Borel sums, and G from my W, 𝔱, V±:
  - the V₋-components of (g_ν(−1), g_ν(−1/R²)) − G vanish (≤ 4.6·10⁻²⁴, apart from 1.7 − 0.1i);
  - ε(−1) + ε(R) = 0, i.e. G = ½(g₋₁ + g_R);
  - ε(−1) = ⅛Π⁶J_B;
  - ε(−R) = −s^h/8, with s^h from my round-7 code.
  - All of these hold to ≤ 1.3·10⁻²³. At 1.7 − 0.1i the precision was ≤ 3·10⁻²¹ before the small-number effect above.
- **Observation L1** at k = −6 … 6, on the 12 points.
  - With J, I from my Theorem 37 at 22 digits it holds to ≤ 7.2·10⁻²⁰ wherever Im a ≤ 1: for k ≥ −3 when Im x ≥ −0.5, and for k ≥ −1 on the row Im x = −2.
  - Beyond that (Im a from 1.5 to 12) my Theorem 37 code fails. With quadrature I reran those cells at 7 points (k = −6 … −4 at Im x = −0.1, −0.5; k = −6 … −3 at Im x = −0.5, −2): ≤ 7.0·10⁻²² at 22 digits and ≤ 4.5·10⁻³² at 32. At Im x = −0.5 my Theorem 37 also recovers at 34 digits (5·10⁻²⁹ at k = −4), at Im x = −0.1 it does not (k = −5, −4 stay at 1.1·10⁻¹⁷, 3.5·10⁻¹²).
- **Theorem 84.** The law of the pair for the Borel sums holds at 4 u × 5 β with round 4's N, M: ≤ 2.7·10⁻²⁰ at 20 digits. The control does not discriminate (first bullet above).
- **v75.**
  - Lemma P43 is exact to r³⁰⁰: 𝒰(−1) = ϑ̂A₁ and r𝒰(−r²) = −ϑ̂A₂, with the bilateral sums from their definition. Also exact: ǔ = u − 𝒰(−1) and v̌ = v − 𝒰(−r²) against v75's single sums.
  - Theorem 70 holds above the axis with round 4's N, M at the 7 points of round 4 (|r̃| up to 0.56): 𝔟 = M·𝔟′ and w̌ = N + M·w̌′ to ≤ 9·10⁻²¹ at 20 digits.
  - Theorem 71 holds below the axis at 6 x. The difference of two candidates, ℳ·(½s^hV₊)(R), equals σ^h(Q)·U₊(Q) and has no U₋-component, to ≤ 4.9·10⁻²⁴ (Theorem 37 for ℳ) and ≤ 4.6·10⁻²⁴ (quadrature, at 5 of the 6 x). U₊ = (−Q;Q)∞(R₀, −QR₁) holds as well.
  - At 1.7 − 0.1i and 0.3 − 0.1i, σ^h is 1.7·10⁻¹⁵ and 4.6·10⁻¹⁶. The relative error there is 4·10⁻⁹ and 8·10⁻⁹, an absolute 7·10⁻²⁴ and 4·10⁻²⁴: the small-number effect of round 8's σ^h.
- **Priority 2, exact.**
  - Theorem 72 (a), (d) and Theorem 73 (a), (c) hold for every |i|, |I| ≤ 30 as exact Laurent series, 150 terms in q past the lowest exponent (200 in t). No coefficient differs. The definitions use β and θ extended to negative indices; the closed forms are as stated.
  - L(ν) = L(Υ) = 0 and L(Ψ)_i = −2(−1)ⁱq^{−i(i+1)/2}(−q;q)∞ hold exactly for −30 ≤ i ≤ 30.
  - Theorem 75 (c) holds exactly for i = −8 … 8 to q⁶⁰, with Ψ̂_i from the definitions of Ψ_i, ν_i, 𝔪, ĉ, and Λ_i from ρ_n.
  - The Lambert form of 2Ψ₁°, 2Ψ₀° (the Corollary of Theorem 75) agrees with round 8's exact X·U₊ + Y·U₋ to Q³⁰, coefficient by coefficient. This closes the "not checked" of the v77 spot check.
- **Priority 2, numerically.**
  - The generating functions of Theorems 72 (a), (c), 73 (a), (b) and 74 (a) hold at |z| = 1.25|q|, 1.02|q|, 0.5, 0.8, 0.9 (and at 0.5|q|, see above), at t = 0.25 + 0.2i. The error equals the size of the omitted terms (10⁻²⁸ at |z| = 0.9 with i up to 600).
  - Lemma P45 (a), (b) hold at four t (up to |t| = 0.93) at points outside the annulus, next to the forced zeros ±q^{1/2}, −1, t, and next to the poles. The precision is 30 digits, and at 50 digits it reaches 10⁻³⁸ next to the zeros.
- **Theorem 76** (Q = 0.15 + 0.1i, 200 digits; a, b complex).
  - (R) holds to 10⁻¹⁹⁸.
  - (b): for every a, b, [G_i − Σ_{n<N}c_nz_iⁿ]/(c_Nz_i^N) → 1, like |Q|^i, for N = 1 … 4.
  - (c): z_iG_i + ½ − (−1)ⁱbJ₁/(2(−Q;Q)∞) = O(|Q|^{|i|}) (ratio ≈ 2 at i = −6 … −22). For b ≠ 0, z_iG_i alternates between −0.4366 − 0.0558i and −0.5634 + 0.0558i, so there is no expansion in 1/z. For b = 0 the ratio test of the other half → 1 for N = 1, 2, 3.
  - (d): Y_a is independent of a (10⁻²⁰¹), and X_a − X₀ = −½a(Q;Q²)²∞ (10⁻²⁰⁰). At a = ĉ − 𝔪, (X, Y) equals round 8's exact series to 1.9·10⁻⁷⁵, which is the truncation at Q¹²⁰.
- **v79 Remark 2.**
  - I summed the series at z = 0 in base Q² with my own q-Laplace transform, normalised by S[ξⁿ] = Q^{−n(n−1)}zⁿ (checked to 10⁻⁵⁰), at Q = 0.2e^{0.3i}. The sequence G_i = S_{λQ^i}(z_i) solves (R).
  - Ψ* − Ψ = aν + bΥ holds with residual ≤ 1.4·10⁻⁴⁹ over n = −4 … 4, and b = T(−λ) holds to ≤ 3.5·10⁻⁴⁹ at 5 generic λ.
  - At λ = −1 and λ = −Q: b = 0 (10⁻⁵⁰), and (a + 𝔪)/c = −1 and +1. Next to −1 (λ = −1.02 + 0.01i), b = 0.0044 = T(−λ).

---

## Table

### Priority 1: the steps through the integrals (v80–v84, v75)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v83 Thm 82] f_{μ_k}(e^{2πia}) = Φ[g_{ν_k}](a), three pairs, J and I from my Theorem 37 | 12 x (Re x ∈ {−2.3, −0.4, 0.3, 1.7} × Im x ∈ {−0.1, −0.5, −2}); 3 a off the lattice | 108 | 2.9·10⁻²¹ | holds |
| 1.2 | the same next to the poles −μ⁻¹Q^k (a 10⁻⁶ away, \|F°\| up to 4·10⁴) | 12 x × 2 a | 72 | 2.3·10⁻¹⁷ at 22 digits; 5.1·10⁻²⁸ at 32 (2 rows) | holds |
| 1.3 | [v83 Thm 82] mean form F° = Φ[U°] | the same | 60 | 2.7·10⁻²¹; Im x = −2 (\|F°\| = 8·10⁻⁶): 2.8·10⁻¹⁹ at 22 digits, 1.5·10⁻²⁹ at 32 | holds |
| 1.4 | 1.1 with J, I by direct quadrature | 0.3 − 0.6i, −2.3 − 0.5i; 2 a | 12 | 8.6·10⁻²² | holds |
| 1.5 | [v84 Thm 83] duality for every direction, ν = e^{2πiα/x} | 5 x × 5 α, d(α, ℤ + xℤ) from 0.43 down to 0.003 | 25 | 5.1·10⁻²¹ | holds |
| 1.6 | v81's pairing ν = e^{−2πiα/x} as control | the same | 25 | fails by 0.45 … 10 everywhere | fails, as v84 says |
| 1.7 | [v83 Lemma P49 (a)–(c), Prop. Q (i)] L j₀ = 1, L i₀ = L i₁ = 0, shifts a → a + 1, period 1 and (E_{Q,1}) of Φ[g] for g = g₋₁ + 0.7n_P and g_ν | 4 x × 2 a | 80 | 5.0·10⁻²³ | holds |
| 1.8 | [v83 Lemma P50] 𝒦[n_P] = κn_Q | 5 x × 3 a | 15 | 3.6·10⁻²⁴ | holds |
| 1.9 | the same 10⁻⁷ from z = −Q^k, k = 0, 1, −1, 2 | 5 x × 4 | 20 | 1.1·10⁻¹⁷; x = −0.4 − 2i, k = 1: 1.9·10⁻¹³ at 24 digits (both methods), 2.9·10⁻²³ at 34 | holds |
| 1.10 | [v82 Thm 81, v84 Lemma P52 (b)–(e)] ε(ν)κ₊ = ½(Q;Q²)²[ĉ − c_QT_Q(−μ)²]; S-forms | 6 x, \|Q\| from 0.53 to 5·10⁻¹³; 3 points of order two + 1 generic direction | 24 | 7·10⁻²⁰ (cusp); direction −R at 1.7 − 0.1i: 1.6·10⁻⁶ at 24 digits, 2·10⁻¹² at 34, 2·10⁻²¹ at 50 (\|ε(−R)\| = 6·10⁻¹⁶) | holds |
| 1.11 | [v82 Thm 80] (g_ν(−1), g_ν(−1/R²)) = G + ε(ν)V₊; ε(−1) + ε(R) = 0; ε(−1) = ⅛Π⁶J; ε(−R) = −s^h/8 | 5 x; 4 directions | 35 | 1.3·10⁻²³ (1.7 − 0.1i: as in 1.10) | holds |
| 1.12 | [v80 Obs. L1] Φ[G](½ + kx) = F°(−q^k), k = −6 … 6 | the 12 points; quadrature at 7 of them for the cells with large Im a | 156 + 25 | Im a ≤ 1: 7.2·10⁻²⁰ (Theorem 37); larger Im a: my Theorem 37 fails (up to 10²⁷ at Im x = −2), quadrature 7.0·10⁻²² at 22 digits, 4.5·10⁻³² at 32 | holds |
| 1.13 | [v84 Thm 84] law of the pair for the Borel sums, round 4's N, M | 4 u × 5 β | 20 | 2.7·10⁻²⁰ | holds |
| 1.14 | the wrong pairing ν̃ = e^{−2πiβ/u} as control | the same | 20 | 2.4·10⁻²⁰: does not fail | not a control at z = −1, −1/R² (ε depends on T_B(−ν)², even under ν → 1/ν) |
| 1.15 | [v75 Lemma P43] 𝒰(−1) = ϑ̂A₁, r𝒰(−r²) = −ϑ̂A₂; ǔ, v̌ single sums | exact to r³⁰⁰ | 4 series | 0 mismatches | holds |
| 1.16 | [v75 Thm 70] 𝔟 = M𝔟′, w̌ = N + Mw̌′, round 4's N, M | τ = 0.3 + 0.8i, −0.4 + 0.6i, 0.9 + 0.5i, 0.7 + 0.15i, −0.8 + 0.12i, 2 + 3i, 0.05 + 0.3i | 14 | 9.0·10⁻²¹ | holds |
| 1.17 | [v75 Thm 71 (a)–(c)] ℳ(½s^hV₊)(R) = σ^h(Q)U₊(Q), no U₋-component; U₊ = (−Q;Q)(R₀, −QR₁) | 0.3 − 0.6i, −2.3 − 0.5i, 1.7 − 0.1i, −0.4 − 2i, −0.4 − 0.1i, 0.3 − 0.1i; ℳ by both methods (quadrature not at 1.7 − 0.1i) | 6 × 3 | 4.9·10⁻²⁴; where \|σ^h\| ~ 10⁻¹⁵: relative 8·10⁻⁹ = absolute 4·10⁻²⁴ | holds |
| 1.18 | [v75 Lemma P44] above the axis | – | – | – | could not test (no strip form of F above the axis in my code) |

### Priority 2: the q-series statements at their edges (v76–v79, v81, v82)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v76 Thm 72 (a), (d)] ν_i, Υ_i closed forms | i = −30 … 30, exact to 150 terms past the lowest exponent | 122 series | 0 mismatches | holds |
| 2.2 | [v76 Thm 72 (b), v73 P38 (i)] L(ν) = L(Υ) = 0, L(Ψ) = σ on ℤ | i = −30 … 30, exact | 183 | 0 mismatches | holds |
| 2.3 | [v76 Thm 73 (a), (c)] 𝔑_I, Θ^{(I)} closed forms (Theorem 43 of v60 at I = 0, 1) | I = −30 … 30, exact to 200 terms in t | 122 series | 0 mismatches | holds |
| 2.4 | [v76 Thm 72 (a), (c), 73 (a), (b); v77 Thm 74 (a)] generating functions over ℤ | t = 0.25 + 0.2i; \|z\| = 0.5\|q\|, 1.02\|q\|, 1.25\|q\|, 0.5, 0.8, 0.9; up to 600 terms | 29 | = truncation (10⁻²⁸ at \|z\| = 0.9); Ψ at 1.02\|q\|: 0.12 truncated, 1.3·10⁻³⁶ with the geometric tail | holds; Υ, Θ also below \|q\| |
| 2.5 | [v76 Lemma P45 (a), (b)] B, K as theta quotients | 4 t (\|t\| to 0.93) × 10 z: outside the annulus, next to ±q^{1/2}, −1, t and the poles | 80 | 1.1·10⁻²⁹ at 30 digits; next to zeros 2.6·10⁻¹⁸ at 30, 5·10⁻³⁸ at 50 | holds |
| 2.6 | [v77 Thm 75 (c)] Ψ̂_i = ĉν_i − (−1)ⁱΛ_iq^{−i(i−1)/2}/(2ψ) | i = −8 … 8, exact to q⁶⁰ | 17 series | 0 mismatches | holds |
| 2.7 | [v77 Thm 75, Corollary] Lambert form of 2Ψ₁°, 2Ψ₀° | against round 8's exact XU₊ + YU₋, to Q³⁰ | 2 series | 0 mismatches | holds |
| 2.8 | [v78 Thm 76 (b)] expansion at z → 0 for every solution | Q = 0.15 + 0.1i; 3 (a, b); N = 1 … 4; i = 8 … 20 | 48 | ratio − 1 = 3.6·10⁻⁸ at i = 20, N = 4 (falls like \|Q\|^i) | holds |
| 2.9 | [v78 Thm 76 (c)] z → ∞: −½ + (−1)ⁱbJ₁/(2(−Q;Q)); no expansion for b ≠ 0; other half for b = 0 | i = −6 … −22 | 27 | O(\|Q\|^{\|i\|}) with constant ≈ 2; ratio − 1 = 4·10⁻¹⁴ at i = −22 | holds |
| 2.10 | [v78 Thm 76 (d)] Y_a independent of a, X_a = X₀ − ½a(Q;Q²)²; canonical a against round 8 | 4 a | 8 | 10⁻²⁰⁰; 1.9·10⁻⁷⁵ against the exact series (truncation) | holds |
| 2.11 | [v79 Rem. 2] Borel sums at z = 0: (R), Ψ* − Ψ = aν + bΥ, b = T(−λ), λ = −1, −Q give b = 0 and (a + 𝔪)/c = ∓1 | Q = 0.2e^{0.3i}; 8 λ | 8 | 3.5·10⁻⁴⁹ | holds |
| 2.12 | [v82 Thm 80] completely | see 1.11 | | | holds |

---

## Findings, by how much depends on them

1. **The duality of D2 holds end to end with independent integrals and Borel sums (1.1–1.9, 1.12).** I tested Theorem 82 at 12 points, near the poles, by two methods for J and I, and in the mean form. Lemma P50 holds next to its poles, and Lemma P49 and Proposition Q (i) hold on their own. The three stop conditions of the brief are not met.
2. **v84's correction is right (1.5, 1.6, 1.10).** The duality holds in every direction with ν = e^{2πiα/x}, also within 0.003 of the lattice, and fails with v81's pairing at every one of 25 cells. The constants are the means of S_B over the points of order two (P52), down to |Q| = 5·10⁻¹³.
3. **Theorem 84's control is blind at the two points (1.14).** The law of the pair is tested only at z = −1, −1/R², and there g_ν depends only on T_B(−ν)², which does not change under ν → 1/ν. So the wrong pairing passes there. A test that separates the pairings needs g_ν at other z. The duality tests 1.5–1.6 do separate them.
4. **The annulus conditions in Theorems 72 (c) and 73 (b) are not needed (2.4).** For ν, Υ and Θ the lattice series and the closed forms are holomorphic in 0 < |z| < 1 and agree there. For Ψ the edge |z| = |q| is real: the poles at −q^k are not cancelled.
5. **Small values that look like large errors (1.10, 1.9, 1.2).** At 1.7 − 0.1i, ε(−R) = −s^h/8 is about 6·10⁻¹⁶. Next to a pole with a small residue, the pole parts of 𝒦[n_P] cancel. In both cases more digits close the gap completely.
6. **A limit of my round-6b Theorem 37 code (1.12).** For Im a ≳ 2 it loses accuracy, in places without recovery at higher precision. Earlier rounds used it only at |Im a| ≤ 2, where it agrees with quadrature. I flag it so that nobody reuses it beyond that range.

## Not tested

- **Priority 3:** the complete expansion at q = 1 [v49 §2, §4]; the Habiro test [v50]; Theorem 40 and Lemma P13 [v59–v61]. These are not done in rounds 6–9. Theorem 43 is covered through Theorem 73 (2.3, 2.4).
- **v75 Lemma P44** and the identity ℳ·𝔟(−p) = ½θ₄(q)(R₁, −R₀/q) above the axis. My code has N, M of the pair above the axis, but not the strip form 𝒩, ℳ of F there.
- Theorem 82 at a with |Im a| > 2, where my Theorem 37 code is unreliable. Quadrature alone would do, but is slow.
- The proofs of v75–v84: I read only the statements and the parts that the tests touch.
