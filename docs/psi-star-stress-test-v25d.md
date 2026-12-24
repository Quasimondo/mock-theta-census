# Stress test, round 25d: the z-family paper at the edges, Section 11, and v233

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–25c. Brief: `docs/psi-star-stress-test-brief-v25d.md`. Scripts: `psi_star/stress25d/` (README there). Output: `psi_star/stress25d/run_log.txt`. Branch: `stress-test-v25d`.

**Own code.** Nothing from `psi_star/v231` … `v246`, `census3/psi1_amp.py`, the paper's `anc/` and `review/`, or `psi_star/stress24c`, `stress24d` was imported, copied or opened. No earlier stress code was reused either; Faddeev's function, the contours and the series were written new for this round. The reports of 24c and 24d were read. `review/review-opus.md` was read only after the tests.

**Tools.** numpy (complex128, vectorised quadrature), mpmath (series, finite sums, Mordell integrals at 25–50 digits).

## Summary

- **Nothing is violated.** All of Priority 1 was done. Of Priority 2, v233 Theorem 244 and its table were tested at m = 3, 5, 7, 9, 15, 25 and all h; the rest of Priority 2 and Priority 3 was not.
- **Theorem 2.5 at the edge a → 0: the bound holds, and the growth of C(a) has a clean form.**
  - With the paper's contour 𝖢 for I((a−1)/b), every value reproduces the finite sum of Theorem 2.4 to 7·10⁻¹² or better (a = 0.01 … 0.98, X = 10 … 1600; one row, a = 0.01 at X = 10, to 1.3·10⁻⁹). 24d's failure was the contour, not the theorem.
  - Numerically, **ρ₁ = e^{t/6} − 1 − W·z^{X/2}·e^{−2κ} + O(1/X)**, with an O(1/X) part that is the same at every a tested: X·ρ₁ → −0.02 − 1.153i (a = 0.01, 0.02) and −0.054 − 1.159i (a = 0.05), against 1.153 at a = 0.95, 0.98.
  - The middle term has modulus |W|e^{−2κ}, the size of T_dec of Corollary 10.5. Times X it peaks at X = π/Vol(z), with value |W|π/(e·Vol(z)). Near a = 0, W → −φ and Vol(z) ≈ 2π a·log φ, so **sup_X X|ρ₁| ≈ φ/(2e·log φ·a) ≈ 0.62/a**: 61.86 at a = 0.01 (X ≈ 104), 30.9 at a = 0.02 (X ≈ 52), 12.4 at a = 0.05 (X ≈ 21). These match the computed values near those X: 61.86 (X = 120), 30.92 (X = 50), 12.6 (X = 30).
  - So C(a) grows exactly like 1/a, and only because of that term; at fixed a, X|ρ₁| falls back to about 1.15 once X ≫ 1/a (a = 0.01: 61.8 at X = 100, 13.9 at 400, 1.34 at 800, 1.15 at 1600).
  - The term is absent near a = 1: there X|ρ₁| = 1.1505–1.1526 for every X from 10 to 400.
  - Xρ₂ ≈ −a/2 near 0 (−0.0050, −0.0099, −0.0250) and about +0.054, +0.022 at a = 0.95, 0.98. |E_J|·2√2 sin πa ≤ 0.81 everywhere.
- **Theorem 2.3 (ii) at complex x** (a = 0.02, 0.05, 0.95, 0.98; arg x = π/12, π/6, π/3; |x| down to 0.01): (ratio − 1)/|t| settles at modulus 0.012–0.020 in every case. It is preasymptotic only at |x| = 0.3, arg x = π/12, a = 0.02 and 0.05 (up to 0.28). Holds.
- **Section 11** (Theorem 2.6 and its proof) read line by line: no gap. **Theorems 2.1, 2.2, 2.6 recomputed** at three new complex points, all integrals by quadrature along L.
  - Theorem 2.1: both formulas to 10⁻¹³ (one case 3·10⁻¹⁰).
  - Theorem 2.2: to 10⁻¹³ absolute.
  - Theorem 2.6 (i): to 10⁻¹³ absolute.
  - Theorem 2.6 (ii), (iii): to 6·10⁻¹⁴.
- **The concordance:** all entries located in the addenda, the statements are the ones named. Nothing to change.
- **v233 Theorem 244 and the table:** |ψ₁|/|E₁| and |ψ₀|/|E₀| agree with the table at all 46 cusps. The deviation falls with |E| as an O(1) error should: 3·10⁻⁵, 5·10⁻⁷, 8·10⁻⁹ at e^{π²/(60m²t)} = e⁸, e¹², e¹⁶, and |ψ| − tab·|E| stays constant.
  - Where the entry is 0, ψ₁ (resp. ψ₀) stays bounded. **It equals −½f₁ (resp. −½f₀) at the same point to 10⁻⁴²**, the working precision, at all 20 such cusps. This sharpens remark 5 of v233 (the shape from Bajpai–Kimport–Liang–Ma–Ricci): at those cusps the modular part is exponentially small, so the O(1) term is −½f₁(ζ) with no further constant.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | Faddeev implementation | product formula (complex x), \|Φ_b\| = 1, inversion, series | 3·10⁻¹³, 1·10⁻¹⁴, 6·10⁻¹², 7·10⁻¹⁴ |
| 2 | Theorem 2.5, a = 0.01, 0.02, 0.05, 0.95, 0.98, X ≤ 1600 | contour 𝖢, cross-checked with Theorem 2.4 | **holds**; C(a) ≈ max(1.16, 0.62/a), from a term −W z^{X/2} e^{−2κ} in ρ₁ |
| 3 | Theorem 2.5, ρ₂ and E_J | same runs | **holds** (\|Xρ₂\| ≤ 0.054, \|E_J\|·2√2 sin πa ≤ 0.81) |
| 4 | Theorem 2.3 (ii), complex x, a near 0 and 1 | bilinear form, \|x\| ≤ 0.3 | **holds** |
| 5 | Theorem 2.1 (both formulas) | 3 complex points, integrals along L | **holds** (≤ 3·10⁻¹⁰) |
| 6 | Theorem 2.2 | same | **holds** (10⁻¹³ absolute) |
| 7 | Theorem 2.6 (i), (ii), (iii) | same | **holds** |
| 8 | Section 11, proof | line by line | no gap |
| 9 | Concordance | addenda v12 … v30 | correct |
| 10 | v233 Theorem 244, Lemma P307 table | m ≤ 25, 46 cusps, in modulus | **holds** |
| 11 | v233, the bounded cases | ψ + ½f at 20 cusps | **holds**, and the bounded term is exactly −½f (10⁻⁴²) |
| 12 | v233 Corollary 98; v234 M97 (b); v237 M99 (b) and valuations; growth at m = 45 | — | **could not test** (not run) |

## Details

**Faddeev's function** (`zlib25.py`, `p0_faddeev.py`).
- Λ(w) = log Φ_b(w/(2πb)) is computed from Faddeev's integral by the trapezoid rule on Im s = ½ (step 0.02, |Re s| ≤ 30). Im w is first moved into the strip with the functional equation.
- At real x = 1/X, X ≥ 10, two closed forms replace the integral away from the centre: the residue series Σ_{X∤k} −i(−1)^k e^{kw}/(2k sin(πk/X)) for Re w ≤ −3, and the inversion relation for Re w ≥ 3.
- Checks:
  - Against the products (−q^{1/2}e^w; q)_∞/(−p e^{w/x}; p²)_∞ at three complex x: ≤ 2.6·10⁻¹³.
  - At X = 10, 100, 400: |Re Λ| on ℝ ≤ 1.4·10⁻¹⁴; inversion defect ≤ 6.4·10⁻¹²; series against the integral ≤ 6.8·10⁻¹⁴.

**Theorem 2.5** (`p1_edge.py`, `p1_edge_large.py`, `p1_edge_bump.py`).
- I((a−1)/b) is computed on the paper's contour 𝖢 (C1 … C5, Section 8.1): 20-point Gauss–Legendre panels of length ≤ x/2, and the Gaussian tail of C1 in closed form (erfc). I(a/b) is computed on the horizontal line through w₁ (Section 7), J(a/b) on L with δ = π/4.
- The finite sum of Theorem 2.4 is evaluated at 30 + X/3 digits. Every row reproduces it to ≤ 7·10⁻¹², apart from a = 0.01, X = 10, at 1.3·10⁻⁹.
- |Π| matches the formula (X/2)^{1/2}|(1+W)/(1+2W)|^{1/2}e^κ to 6 digits in every row.

X|ρ₁| (from `p1_edge.py` and `p1_edge_large.py`):

| X | a = 0.01 | 0.02 | 0.05 | 0.95 | 0.98 |
|---|---|---|---|---|---|
| 10 | 14.41 | 12.70 | 8.80 | 1.1505 | 1.1508 |
| 20 | 26.03 | 20.90 | 12.40 | 1.1517 | 1.1516 |
| 40 | 42.93 | 29.30 | 9.56 | 1.1522 | 1.1518 |
| 80 | 59.26 | 28.85 | 3.18 | 1.1525 | 1.1519 |
| 120 | 61.86 | 18.20 | 1.47 | 1.1525 | 1.1520 |
| 200 | 47.24 | 7.07 | 1.17 | 1.1526 | 1.1520 |
| 400 | 13.87 | 1.24 | 1.16 | 1.1526 | 1.1520 |
| 800 | 1.34 | 1.153 | 1.160 | | |
| 1600 | 1.152 | 1.153 | 1.160 | | |

The bump, R = (ρ₁ − (e^{t/6} − 1))/(W·e^{−2κ}) (`p1_edge_bump.py`):
- |R| = 0.994–1.004 at a = 0.01 (X = 50, 100, 150, 250) and a = 0.02 (X = 50, 75, 125).
- At a = 0.05 it is 0.98–1.03; there the term is no longer large against the O(1/X) part.
- arg R = π(aX − 1) every time: −π/2, 0, +π/2 for aX ≡ ½, 1, 3/2 (mod 2). So R = −e^{πiaX} = −z^{X/2}.

**Theorem 2.3 (ii) at complex x** (`p1_complex.py`).
- I((a−1)/b) is computed from the bilinear form of Theorem 2.2. That form was first checked against the double series D(u) (3.5·10⁻¹⁶ and 1·10⁻¹⁹).
- I((a−1)/b) is then compared with the prediction of Theorem 2.3 (ii). Values of (ratio − 1)/|t| at |x| = 0.01: between 0.012 and 0.020 in modulus, for all twelve (a, arg x).
- The sequence in |x| = 0.3, 0.1, 0.05, 0.03, 0.02, 0.01 is constant to two digits from |x| = 0.05 on, except a = 0.02, 0.05 at arg x = π/12, which settle by |x| = 0.03.

**Theorems 2.1, 2.2, 2.6** (`p1_sec11.py`).
- Points: x = 0.15 + 0.10i, a = 0.3; x = 0.08 + 0.10i, a = 0.85; x = 0.30 + 0.25i, a = 0.4 + 0.2i (complex a).
- All state and kernel integrals are computed by quadrature along L (δ = (π/2 − arg b)/2). The series F, F̌, 𝒲, 𝒢₀, 𝒢₁, f₀, f₁, ψ₀, ψ₁, F₀, F₁, φ₀, φ₁ are summed from their definitions, and the Mordell integrals L(r, α) by mpmath quadrature.
- Theorem 2.1 (2.6): 5.7·10⁻¹⁴, 1.2·10⁻¹⁴, 4·10⁻¹⁵. (2.7): 3.5·10⁻¹³, 2.7·10⁻¹⁰, 3·10⁻¹³.
- Theorem 2.2: absolute differences ≤ 1.6·10⁻¹³ at u = (a−1)/b, a/b, (a+1)/b.
  - The one large relative difference (point 2, u = (a+1)/b) is at |I| = 2.7·10⁻¹¹. That integral is cancellation of O(1) terms on L, so double-precision quadrature gives it only to about 10⁻¹¹ absolute; the bilinear form, at 30 digits, gives 1.6·10⁻¹³.
- Theorem 2.6 (i): the four state integrals against the closed forms to ≤ 1.8·10⁻¹³ absolute.
- Theorem 2.6 (ii): the four laws to ≤ 6·10⁻¹⁴.
- Theorem 2.6 (iii): M₁, M₀ against (60t/π)^{1/2}L(2/5, 10t), (60t/π)^{1/2}L(1/5, 10t) to ≤ 3.5·10⁻¹⁴.

**v233** (`p2_v233.py`).
- ψ₁, ψ₀ at ζe^{−t} are summed at 50 digits. t is chosen so that π²/(60m²t) = 8, 12, 16 (cancellation of up to 10 digits in the sum).
- The O(1) remainder |ψ| − tab·|E| is between −7 and +2 and constant in K to 0.1 at every cusp.
- The bounded values are listed in the log. Two examples:
  - ψ₁ at 2/15: 0.4749 + 0.2874i;
  - ψ₀ at 1/25: −0.6796 + 0.9649i.

## Readings

- **Section 11 (Theorem 2.6), line by line.** No gap. Checked by hand:
  - the substitutions of Lemma Dvalues;
  - the H-identities and the collapse to the four closed forms of (i), with the exponents −1/60, −19/60, 1/30, 19/30;
  - the derivations of (ii) at a = 1, at x + 1, at 0 and at x, and the coefficient arithmetic;
  - in (iii), the use of Watson's relations, the subtraction of the χ law, and (2/3)√135 = √60.
- **Theorem 2.5 and its proof** (line 905 ff.): the identification of the three terms with Theorem 2.4 is exact. My cross-check confirms it to 10⁻¹² at every computed point.
  - The proof's "|ρ₁| ≤ C(a)/X for X ≥ X₀(a), and enlarge C(a) for smaller X" is right. The numbers show what X₀(a) and C(a) are near a = 0: X₀(a) ≈ a few times 1/a, and C(a) ≈ 0.62/a.
- **The fractional powers** in H(y; q) of Theorem 2.2 are fixed by the convention of §2 (q^α = e^{2πixα}, p^α = e^{−πiα/x}), so (p²)^{m²/4} = p^{m²/2}. My first implementation took the principal logarithm of p² and failed at x = 0.08 + 0.1i. That was my slip, not the paper's; the convention is stated.
- **Concordance** (§12), entry by entry:
  - v12: Theorems A, B, C.
  - v18: Theorem Z and §2 ("Saddles and the volume").
  - v16: Lemmas Φ, S, F, D. v19: Lemma B and Lemma L. v26: Lemma L and Theorem 7′.
  - v19: Theorem 7. v22: Theorems 13, 14. v23: Lemma J and Theorem 15. v20: Lemmas R1, R2, R3. v25: R3′ and Theorem 18.
  - v27: Theorem 15′, whose four items are those of Theorem 2.5 and Corollary 10.5. v24: Proposition M and Theorems 16, 17. v30 §1: the relations (R3), (R4).
  - The notational remarks (w = e^{2πy/b} in v12, ψ₁* = F(−1; q)) agree with the addenda.

## Proposed changes to the text

1. **Remark after Corollary 10.5** (line 938: "In tests kept in the repository, X|ρ₁| is about 13 at a = 0.05 and larger at a = 0.01 …"). Proposed replacement for the sentence:
   - "Numerically ρ₁ = e^{t/6} − 1 − W z^{X/2} e^{−2κ} + O(1/X), with an O(1/X) term that does not grow as a → 0. X|ρ₁| tends to about 1.15 at every a, but the middle term, of the size of T_dec, makes sup_X X|ρ₁| = |W|π/(e Vol(z)) (1 + o(1)), reached near X = π/Vol(z). That is about 0.62/a as a → 0 (61.9 at a = 0.01, 12.4 at a = 0.05). Near a = 1 the term is absent and X|ρ₁| = 1.15 for all X."
   - This replaces "larger at a = 0.01" by a number and explains the asymmetry that the review (item 18) asks for.
2. **Optional, Theorem 2.5.** The term found here suggests the sharper form |ρ₁| ≤ C₀(a)/X + |W|e^{−2κ}(1 + o(1)), with C₀ bounded near a = 0. This is an observation, not proved. If the authors want a statement uniform near a = 0, this is the shape to aim for.
3. **Remark after Theorem 2.5** ("the proofs do not control them as a → 0 or a → 1"). Add: "numerically C(a) ≍ 1/a as a → 0 and C(a) stays bounded as a → 1 (Remark 10.7)."
4. **Section 12, Computations.** If the edge computation is wanted in the ancillary files, note that beyond X ≈ 100 near a = 0 the contour 𝖢 (not L) is needed. With it, Theorem 2.4 is reproduced to 10⁻¹¹ up to X = 1600.
5. No change proposed to Section 11, Theorems 2.1, 2.2, 2.6, or the concordance.

## Not tested

- **v233 Corollary 98** (needs 𝔤 and A of v231; not re-implemented in this round), and the remarks of v233 §3 apart from the bounded term (Priority 3).
- **v234 Observation M97 (b), v237 Observation M99 (b), the 𝔭₅-adic valuations of M99 prime by prime, the growth statements of v231, v236, v237, v241 at m = 45** (Priority 2): not run.
- Theorem 2.5 at a = 0.95, 0.98 beyond X = 400, and at a < 0.01.
- Theorem 2.3 (ii) at |x| < 0.01.
