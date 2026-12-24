# Stress test, round 25a: the odd–even partitions: the three certificates, n to 10⁵, the large orders, v221 and v224

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–24. Brief: `docs/psi-star-stress-test-brief-v25a.md`. Scripts: `psi_star/stress25a/` (README there). Output: `psi_star/stress25a/run_log.txt`. Branch: `stress-test-v25a`.

**Own code.** Nothing from `psi_star/v210` … `v232`, `stress23c`, `stress24a` or `stress24b` was imported, copied or opened. That includes the check scripts. I read only the reports of 23c, 24a and 24b. The exact values of α_j, β_j for j ≤ 8 in `psi_star/v45/run_log.txt` were used as reference data.

**Tools.** python-flint 0.9 (arb/acb balls, power series), mpmath, numpy.

## Summary

- **Nothing is violated.** All three certificates rebuild, with my own subdivision. Theorems 231, 233 and 243 hold at twenty n between 3·10⁴ and 10⁵. Every observation tested holds to at least twice its range.
- **The certificates (Priority 1).**
  - *Lemma P269 (v218), all of (a)–(e).* Certified with acb enclosures of f on whole boxes and adaptive bisection. No Lipschitz constant is needed.
  - The true margins agree with the text's computed values: boundary 0.38663; (e1)–(e5) 0.0171, 0.0418, 0.0336, 0.3881, 0.1988; max γ = 0.3330.
  - On the ray the true minimum of |f| is 0.3750 (at p itself) and the argument stays in 60.00°–66.42°. The text's 0.3738 and 59.72°–66.52° are its certified bounds, not the true values.
  - In (K) the true smallest D is 0.0518, against the text's 0.0502. It sits on the lower edge of Z, near u = −1.14 + 0.157i, σ = 0.40.
  - *Lemmas P275 (a), (b) (v220) and P278 (a)–(c) (v221).* Certified by adaptive cells, with the two derivative bounds rederived.
  - **One printed value is wrong in both texts; the bound still holds.** The largest value of E⁺ is 0.01358 at σ ≈ 18.3, Y ≈ 0.227. Both texts say 0.0133 at σ = 15.84 (v220) and 16.04 (v221); that is a smaller local maximum. The checks of v220 and v221 found the same, and the texts were not changed. The bounds 0.03 and 0.02 hold with room.
  - In P278 (c) the text's "0.1270 at σ = 3.86" lies outside the range of the lemma. Inside the range the maximum is 0.12662, at σ = √15.
- **n up to 10⁵ (Priority 1).** I computed β_j and α_j to j = 161 from the recipe (S) of v213. Midpoints at 2400 and 3200 bits agree to 10⁻⁵¹⁸ relative, and the values agree with the exact ones of v45 for j ≤ 8. Exact OE, c, V₁, p and g to n = 160 000 come from their definitions.
  - **Theorem 231:** |c − C_J − F₄|·n·e^{−√(Vn)/2} ≤ 0.202 at all twenty n. At n = 10⁵ the value is −0.123344, independent of the cut between 118 and 162 terms.
  - **Theorem 233:** log|−2p − C_J|/√n is between 0.298 and 0.313, well below 0.4999.
  - **Theorem 243:** |OE − M_J − (−1)ⁿW_J − F₄|·n^{5/4}·e^{−√(Vn)/2} ≤ 0.198.
- **The remainder of Theorem 243, split by period.** I took windows of 12 consecutive n and split the remainder by a discrete Fourier transform.
  - The q = ω part has period 3, in the pattern +0.336, −0.049, −0.287 (in units n^{−3/4}e^{0.468√n}). That pattern is stable from n = 12 000 to 10⁵.
  - The q = ±i part (the term j = 1) has period 4. Its amplitude oscillates between 0.03 and 0.10 in units n^{−5/4}e^{√(Vn)/2}.
  - The ω part falls from 0.82 (n = 12 000) to 0.0015 (n = 10⁵) in the same units.
  - **The ±i part overtakes at n ≈ 3.4·10⁴ against its envelope, and in every window from n ≈ 4·10⁴ on.** 24b predicted "comparable at 2–3·10⁴, dominant beyond about 5·10⁴". The crossover is a little earlier than that.
- **Priority 2.**
  - *v214, Observation M86:* holds to j = 161. κ(j, ⌊j/2⌋) − κ is 1.7·10⁻⁵¹ (β) and 6.9·10⁻⁵¹ (α) at j = 161, against 4·10⁻²⁰ at j = 60 in the text.
  - The rate S from the coefficients alone (4-term Richardson on j·c_j/c_{j+1}, windows from j = 100 and j = 150): iV to 3·10⁻¹⁰ and −2π²/5 to 1.4·10⁻⁹. These are the singularities found in 24a.
  - *Lemma P255:* the saddle values on the sheets are A₀ + 2π²ℤ and 9π²/20 + 2π²ℤ, and ±iV/2 + π²ℤ. The nearest distances are 2π²/5 and V.
  - *v221:* Corollary 88 (i) holds. Corollary 87 (a) and (b) hold within the errors they allow. Observation M88 (a) and (b) agree to 5·10⁻⁵. In M88 (c), two of the three grid values are 0.003 lower than the text's (0.433, 0.355 against 0.436, 0.358); the conclusion is unaffected.
- **Priority 3 (v224).**
  - M91: 127 pairs to n = 160 000, all at ⌊t_m + 17√3/216⌋.
  - M92: 123 triples to 160 000, all at the shifted indices. El Bachraoui's indices fail for three more even m (46, 49, 53).
  - M90 (b): the remainder is ≤ 1.3·10⁻³ of e^{√(Vn)/2} to n = 10⁵. M90 (c) holds to 800.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v218 Lemma P269 (a) | \|f\| ≥ 0.3855 on ∂G_i, winding 2 | **holds** (1105 boxes; true min 0.38663) |
| 2 | P269 (b) | x_♭, p, ρ\*, θ\*, arg p̂ | **holds** (ρ\* − 0.375 = −1.8·10⁻¹³, θ\* − π/3 = −4.5·10⁻¹³, arg p̂ = 8.913°) |
| 3 | P269 (c) | ray r ≤ 14: \|f\| ≥ 0.37, 55° ≤ arg f ≤ 68°; r ≥ 14: \|δ\| ≤ 0.075 | **holds** (true: 0.3750, 60.00°–66.42°; max \|δ\| = 0.0744; text's bound 0.07482) |
| 4 | P269 (d) (K) | u ∈ Z, 0.4 ≤ σ ≤ 8, 3-dimensional bisection | **holds** (2203 u-boxes); true smallest D = 0.0518 (text 0.0502) |
| 5 | P269 (e1)–(e5) | interval bisection in σ (and x̂) | **holds**; true margins = the text's to 4 digits |
| 6 | v220 Lemma P275 (a), (b), (c) | adaptive cells; (c) exactly | **holds**; max E⁺ = 0.01358 at σ = 18.29, not 0.0133 at 15.84 as printed |
| 7 | v221 Lemma P278 (a)–(c) | adaptive cells, σ ≤ 70 | **holds**; same E⁺ remark; (c) max 0.12662 at √15 |
| 8 | α_j, β_j, j < 162 | recipe (S), two precisions, v45, parity | **holds** (agreement 10⁻⁵¹⁸; v45 to 10⁻⁹⁰⁰; parity exact) |
| 9 | exact coefficients to 160 000 | (L1), direct to 3000, two prime sets | **holds** |
| 10 | v218 Theorem 231 | 20 n in [3·10⁴, 10⁵] | **holds**: \|R\| ≤ 0.202 in units n⁻¹e^{√(Vn)/2} |
| 11 | v220 Theorem 233 | same n | **holds**: −2p − C_J = e^{(0.30…0.31)√n} |
| 12 | v232 Theorem 243 | same n | **holds**: \|R\| ≤ 0.198 in units n^{−5/4}e^{√(Vn)/2} |
| 13 | Thm 243: period 3 against period 4 | 14 windows of 12 n | ω pattern exact; ±i overtakes at n ≈ 3.4–4·10⁴ |
| 14 | v214 Observation M86 | κ(j, K) to j = 161; S by Richardson on two windows | **holds** (10⁻⁵¹ at j = 161) |
| 15 | v214 Lemma P255 | saddle values on sheets \|a\| ≤ 3, \|b\| ≤ 1 | **holds** |
| 16 | v221 Corollary 88 (i) | 20 n, with S₆ and with two terms of the sixth roots | **holds**: ≤ 0.156, resp. ≤ 0.0015, in units n⁻¹e^{√(Vn)/3} |
| 17 | v221 Corollary 87 (a), (b) | 14 points q = ζe^{−τ} from the exact series | **holds** (see Details) |
| 18 | v221 Observation M88 (a)–(c) | maxima, rectangle table, grid margins | **holds**; (c) 0.433, 0.355 against 0.436, 0.358 |
| 19 | v224 M91 | pairs to 24 000 and 160 000 | **holds** (48 and 127 pairs, all predicted) |
| 20 | v224 M92 | triples to 160 000 | **holds** (123, all at the shifted indices) |
| 21 | v224 M90 (b), (c) | to n = 10⁵, resp. 800 | **holds** |

## Details

**Lemma P269** (`cert_P269.py`).
- *The function and its enclosures.* f(u) = iV/2 + u²/2 − Li₂(e^{iû})/2 is evaluated by acb on the whole box. Every box is checked to stay off the cut of Li₂: either Im û > 0, or Re û ∈ (0.1, 2.3).
- *(a) The boundary.* 800 segments, bisected until |f| > 0.3855 on the enclosure, gave 1105 boxes. The winding number is the sum of the principal increments; each piece's enclosure has angular half-width < π/2. Result: 2.000000.
- *(c) The ray.* 725 boxes for 0 ≤ r ≤ 14. Checked on each: |f| ≥ 0.37, Im(e^{−i55°}F) > 0, Im(e^{−i68°}F) < 0 and Re F > 0. For r ≥ 14, the inequality |Li₂(w)| ≤ 1.1|w| holds with 1.0002 at |w| = 7·10⁻⁴.
- *(d) The statement K.* Z is covered by boxes; a box that leaves Z is treated as part of Z. For each u-box, σ ∈ [0.4, 8] is split until one of three sufficient conditions holds:
  - Re(e^{−iφ}F) > γ_upper;
  - Re F < 0;
  - Im(e^{−i·m}F) < 0 with m = min(φ_lower, π/3 − 2·10⁻⁹), which means arg F < m.

  A failing σ-interval of width ≤ 0.02 splits the u-box. The result was 2203 u-boxes and 581 243 leaves.
- *The true smallest D.* D is as defined in the proof. I located it on a grid of Z made denser towards its lower edge, then refined: 0.0518 at u = −1.14 + 0.1568i, σ = 0.4025.
- *(e)* Interval bisection; the true minima were located on a grid of step 10⁻³ in σ.

**Lemmas P275, P278** (`cert_E.py`).
- The cells start geometric in Y and 0.05 wide in σ, and are bisected adaptively. The cell bound is E(centre) (a ball) plus the derivative bounds times the half-widths.
- The derivative bounds are rederived:
  - |∂E/∂Y| ≤ Y/4 + ½max(log 2, −log(1 − e^{−Y})), because 1 − e^{−Y} ≤ |1 ± w| ≤ 2;
  - |∂E/∂σ| ≤ Y/2, because |∂_σ log|1 ± e^{−xτ₁}|| ≤ xe^{−x}/(1 − e^{−x}) ≤ 1.
- Small Y: E ≤ ½(π²/6 − Li₂(e^{−Y₀})), the exact form of the text's integral. This is 0.0280 for Y₀ = 0.01 (needed below 0.03) and 0.0102 for Y₀ = 0.003.
- Large Y: −2.62²/8 + π²/12 = −0.0356.
- Largest cell bounds: 0.0219 (P275 (a)), 0.0548 (P275 (b)), 0.0200 (P278 (a)), 0.0275 (P278 (b)), 0.1345 (P278 (c)), each below its target.
- P275 (c): max e = π²/20 at Y = 2 log φ, to 20 digits.

**The coefficients** (`coeffs.py`).
- *Setup.* The recipe (S) as printed in v213. The non-Gaussian part of S/h together with the Gaussian is written as F(t)/h. F(t) = −Dw²/2 defines w; the series is inverted to t(w), and exp(G(t(w), h))·t′(w) is averaged in w.
- *The packing.* The two variables become one through w = s·x, h = s², whose x-degree is at most its s-degree, and the Kronecker substitution. One flint power-series exp of length 103 041 does the work.
- *The p_n(y)* are reduced exactly in ℤ[y] modulo y² + y + 1 (resp. y² + y − 1) before they become balls.
- *Precision.* The flint radii of the exp are far too pessimistic (about 10⁻⁵ relative at any precision), because sizes are mixed in the packing. So the error is measured by two precisions: the midpoints at 2400 and 3200 bits differ by ≤ 4·10⁻⁵¹⁹ (α) and 1.3·10⁻⁵⁹⁸ (β) relative for j < 162.
- *Checks.* The values of v45 (j ≤ 8) are reproduced to 10⁻⁹⁰⁰. The parity holds exactly: β_j is real for even j and imaginary for odd j, and α_j is real.

**Exact coefficients** (`exact.py`).
- Each series is computed modulo 32 primes below 2³¹. Division by 1 ∓ q^d is done by strided cumulative sums; then Chinese remainders (modulus 2⁹⁹²; the largest value is |OE(160 000)| ≈ 10²³⁹).
- (L1) holds exactly to q^{160 000}. The first 3000 coefficients equal a direct integer computation. The last 50 are unchanged with 32 other primes.

**Theorems 231, 233, 243** (`large_n.py`).
- *Formulas.* C_J uses 𝔅^{½}_j = (A/n)^{(2j+1)/4}I_{−j−½}(2√(An)). M_J and W_J use B_j = (A/n)^{(j+1)/2}I_{j+1}(2√(An)), as in v218 and v232. F₄ is the closed form of v218 for Theorem 231 and the B₀ form of v232 for Theorem 243. The powers are principal, which is consistent because the products are entire in A.
- *Results.* Theorem 231 lies in [−0.20, +0.20] in its unit, Theorem 243 in [−0.10, +0.20], with no trend.
- *The windows.*

| n₀ | ω part | ±i part | rest |
|---|---|---|---|
| 12 000 | 0.8202 | 0.0603 | 0.0003 |
| 20 004 | 0.3430 | 0.0819 | 0.0003 |
| 30 000 | 0.1367 | 0.0935 | 0.0001 |
| 32 004 | 0.1153 | 0.0828 | 0.0002 |
| 34 008 | 0.0979 | 0.0608 | 0.0002 |
| 36 000 | 0.0834 | 0.0302 | 0.0003 |
| 38 004 | 0.0713 | 0.0422 | 0.0003 |
| 40 008 | 0.0612 | 0.0808 | 0.0002 |
| 50 004 | 0.0297 | 0.0979 | 0.0001 |
| 60 000 | 0.0153 | 0.0387 | 0.0002 |
| 80 004 | 0.0046 | 0.0270 | 0.0002 |
| 99 984 | 0.0015 | 0.0851 | 0.0001 |

(units n^{−5/4}e^{√(Vn)/2}; "rest" is the energy at the frequencies other than 3, 4, 8, 9 of 12, so the split is clean)

**v221** (`p2_v221.py`).
- *Corollary 88 (i).* d⁻₀, d⁺₁ and d⁻₁ are the closed forms of v221 (M87) and the value of 24b. With them:
  - C⁽⁶⁾₁ = S₆ to 6 digits;
  - adding the second term of the sixth roots lowers the remainder from ≤ 0.156 to ≤ 0.0015 in units n⁻¹e^{√(Vn)/3}.
- *Corollary 87 (a).* t·log|v₁(−q)| is 0.0027–0.0045 at t = 0.005 and 0.0015–0.0020 at t = 0.0025. This is consistent with e^{0.0023/t} times a power of t.
- *Corollary 87 (b), σ < 0.* −2P against two terms has relative errors 8.9·10⁻⁶ to 8.9·10⁻⁴ at t = 0.0025.
- *Corollary 87 (b), σ > 0* (d⁺₀ = 0). The additive term O(e^{V/(72t)}) of the statement is as large as the main term there (ratio up to 11), and the errors 0.04–0.43 are within it.
- *Corollary 87 (b), σ = 0.* The statement gives no information there.
- *M88 (b).* Every entry of the table is reproduced to 5·10⁻⁵, with winding number 2 for all seven rectangles.

**v224** (`p3_v224.py`).
- *M91.* The pairs are exactly the predicted ones to 12 000, 24 000 and 160 000. ⌊t_m⌋ differs for m = 27, 32 (the text) and further 39, 40, 43, 46, 49, …
- *M92.* To 80 000: 86 triples, all shifted. The paper's failures are m = 27, 31, 32, 39, 43 (even) and 25, 26, 27, 40 (odd), as in the text. To 160 000: 123 triples, all shifted, with new paper failures at even m = 46, 49, 53. Δ± is as in the text.
- *M90 (c).*
  - g(n) = 0 for n = 2, 3, 4, 5, 25, 67 only, up to 800.
  - (1 + q)G(−1; q) begins 1 − q² − q⁶ + q¹¹.
  - Its largest coefficient is 24 062 to q⁴⁰⁰ and 111 270 868 to q⁸⁰⁰.
- *M90 (b).* I read W̃_J as Im[(1 + i)(2/√3)^{1/2}Σβ_jB_j(A₁, n)], from §1 item 4 of v224. With that reading, |g − (−1)ⁿW̃_J|·e^{−√(Vn)/2} ≤ 0.0013 at twelve n up to 10⁵. The leading term ratio is 0.997–1.015.

## Readings

No proof was read line by line in this round. Two derivative bounds of the proof of Lemma P275 were rederived (Details).

## Not tested

- The elementary facts (i)–(iv) after Lemma P269, which are grid-checked in the text.
- Lemma P270 and Lemma P271 of v218.
- Corollary 87 (b) beyond two terms of the sixth roots. Only d₀ and d₁ were at hand.
- M90 (a).
- The series of the fourth roots C⁽⁴⁾ (Corollary 85 (b) of v220).
