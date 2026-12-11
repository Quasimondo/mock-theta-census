# Mock theta search: addendum v165 (the radial limit of v159 proved for two factors 1/(−q): every such double sum with a positive definite form is bounded on every radius of odd order and tends to the finite sum f°(ζ); and near q = −1 the function d259 is 2(f₀ − f₁) up to a relative error of order t)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v164.md`. Task: open item 2 of v159 (a proof of Observation M39), and the constant 3 + √5 of v164.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v165/check_v165_168.py`, one script for v165 to v168, own code from the texts; nothing from `cells.py`, `ratio.py`, `shifted.py`, `limits.py`, `evenroots.py`; 6 minutes). The proof of **Theorem 156** was read step by step: the product bound and Π_{i=1}^{N}(1 + wζ^i) = 1 + w^N for odd N; |B_b| ≥ 1 + x_b − η; the two cases of step (4) (k − k₁ ≤ k₁ in the first; b₀ = ⌊k/2⌋ ≥ k₁, so x_{b₀} < ½, and m² ≥ k(b₀N + 1)N in the second); the summable bound and dominated convergence. No gap. Remark 1 from `census2/`: 300 functions with two factors 1/(−q) and no coupling factor (126, 158, 15, 1 by class), all positive definite; their 1525 cells at roots of odd order are all Q, and their 252 other cells all lie at roots of even order. **Observation M43**: d259 from its double sum, f₀, f₁ at q = −e^{−t} in ball arithmetic: the table at t = 0.0125 and 0.0025 to the printed digits; (X − 2f₀ + 2f₁)/(t·f₀) = 14.41, 14.05 at t = 0.005, 0.0025, extrapolated 13.68 against 6φ + 4 = 13.71.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in the proof. **Theorem 156** verified both via its explicit proof inequalities (`N = 3, 5`) and against `census2/` (`300` positive-definite two-`1/(−q)` functions: `1,525` `stageA`–`C` odd-order cells all `Q`, `252` non-`Q` all even, plus `56/56` `stageD` odd-order cells bounded); **Observation M43** verified in certified Arb ball arithmetic (`f₁/f₀ → −1.618034`, `(X − 2f₀ + 2f₁)/(t·f₀) → 13.7180` vs `6φ + 4 = 13.7082`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof).

Notation of v159: f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)}/((−q)_m(−q)_n), E(m, n) = (am² + 2bmn + cn² + dm + en)/2 an integer, the form positive definite; f°(ζ) of Lemma P155. Of v164: X = d259, f₀, f₁ the fifth-order mock theta functions, q = −e^{−t}; φ = (1 + √5)/2.

---

## 0. Summary

1. **Theorem 156 (proved, given Lemma P155 of v159; §1).** Let N be odd and ζ a primitive N-th root of unity. For two factors 1/(−q; q) and a positive definite form, the terms of f(ρζ) are bounded, for ρ₀ ≤ ρ < 1, by C·θ^{⌊m/N⌋+⌊n/N⌋} with constants C and θ < 1 that do not depend on ρ. Hence f is bounded on the radius and lim_{ρ→1} f(ρζ) = f°(ζ). This is Observation M39 of v159 for this type. For a factor (−q) it stays an observation. The census agrees: all 1525 cells at roots of odd order of its 300 functions of this type are bounded.
2. **Observation M43 (verified here; proved, given Theorem 159 and Corollary 34 (i) of v167, which are this statement; §2).** At q = −e^{−t}: f₁/f₀ → −φ, and (X − 2f₀ + 2f₁)/f₀ → 0 like (6φ + 4)·t = 13.7·t (measured: 14.0·t at t = 0.0025). So X = 2(f₀ − f₁)·(1 + O(t)), and the constant of v164 is 3 + √5 = 2(1 + φ).

---

## 1. The radial limit

**Theorem 156 (proved, given Lemma P155 of v159).** The statement of §0 item 1.

*Proof.* (0) Since the form is positive definite there are λ > 0 and C₀ ≥ 0 with E(m, n) ≥ λ(m² + n²) − C₀ for all m, n ≥ 0.

(1) For complex numbers a_i, b_i of modulus ≤ 1, |Π_{i<N}(1 + a_i) − Π_{i<N}(1 + b_i)| ≤ 2^{N−1}·Σ|a_i − b_i| (replace one factor at a time). For 0 ≤ w ≤ 1, Π_{i=1}^{N}(1 + wζ^i) = 1 + w^N, because Π_i (X − ζ^i) = X^N − 1 and N is odd.

(2) Let ρ₀ < 1, δ = 1 − ρ₀^N and η = N·2^{N−1}·δ. Let ρ₀ ≤ ρ < 1, q = ρζ, b ≥ 0 and B_b = Π_{i=1}^{N}(1 + q^{bN+i}). With w = ρ^{bN+1}: q^{bN+i} = ρ^{bN+i}ζ^i and 0 ≤ w − ρ^{bN+i} ≤ w(1 − ρ^{N−1}) ≤ δ. By (1), |B_b| ≥ 1 + x_b − η with x_b = ρ^{(bN+1)N}.

(3) Let c_N = min over 0 ≤ i < N and 0 ≤ w ≤ 1 of |1 + wζ^i|. It is positive, because ζ^i ≠ −1. For m = Nk + r, 0 ≤ r < N: |(−q; q)_m| ≥ c_N^N·Π_{b<k}(1 + x_b − η).

(4) Choose ρ₀ so that η ≤ 1/8 and 1 − η ≥ 2^{−λ/2}. The x_b decrease in b. Let k₁ be the number of b < k with x_b ≥ ½.
   - If k₁ ≥ k/2: Π_{b<k}(1 + x_b − η)^{−1} ≤ (3/2 − η)^{−k₁}(1 − η)^{−(k−k₁)} ≤ ((3/2 − η)(1 − η))^{−k/2} ≤ (64/77)^{k/2}.
   - If k₁ < k/2: then x_{b₀} < ½ for b₀ = ⌊k/2⌋. Since m ≥ kN and kN ≥ b₀N + 1, m² ≥ k·(b₀N + 1)N, so ρ^{λm²} ≤ x_{b₀}^{λk} < 2^{−λk}, and Π_{b<k}(1 + x_b − η)^{−1} ≤ (1 − η)^{−k} ≤ 2^{λk/2}.

   In both cases ρ^{λm²}/|(−q; q)_m| ≤ c_N^{−N}·θ^k with θ = max((64/77)^{1/2}, 2^{−λ/2}) < 1 and k = ⌊m/N⌋.

(5) So the term of f(ρζ) at (m, n) is at most ρ₀^{−C₀}·c_N^{−2N}·θ^{⌊m/N⌋+⌊n/N⌋} in absolute value, for every ρ in [ρ₀, 1). This bound is summable. Each term is continuous in ρ on [ρ₀, 1], since (−ζ; ζ)_m ≠ 0 (Lemma P155 (i)). By dominated convergence f(ρζ) tends to the sum of the terms at q = ζ, which is f°(ζ) by Lemma P155 (iii). ∎

*Remarks.* 1. The theorem does not use the census class. It says that every double sum of this type is bounded on every radius of odd order. The census agrees (`psi_star/v165/cells.py`, verified): it has 300 functions with two factors 1/(−q) and no coupling factor (quantum type 126, R type 158, neither 15, mock 1), all with a positive definite form, and each of their 1525 cells at a root of odd order (orders 1, 3, 5, 7) is Q, that is bounded. Their cells of type R, X and E, 252 in number, are all at roots of even order.

2. For a factor (−q)_m the terms grow like 2^{m/N} at ζ and the series diverges there; f° is the regularised value, and the argument does not apply. Observation M39 for that type (d900, orders 3, 5, 7) remains numerical.

3. The numerical side of the theorem is the table of v159 §2, where the four functions with two factors 1/(−q) agree with f°(ζ) to between 4·10⁻⁹ and 7·10⁻⁴ after extrapolation.

4. The coupling factor 1/(q)_{m+n} of the census is outside the theorem: it has poles at every root of unity.

5. The constants are far from sharp (η contains 2^{N−1}, so ρ₀ is very close to 1 for large N). The theorem gives the limit, not a rate; the corrections in 1 − ρ of v159 §2 are not controlled by it.

6. **What did not work:** nothing was tried that failed.

---

## 2. d259 against f₀ and f₁

**Observation M43 (verified here; proved, given Theorem 159 and Corollary 34 (i) of v167, which are this statement).** The statement of §0 item 2.

`psi_star/v165/ratio.py` (ball arithmetic):

| t | X/f₀ | f₁/f₀ | (X − 2f₀ + 2f₁)/f₀ | the same divided by t |
| --- | --- | --- | --- | --- |
| 0.05 | 6.47042 | −1.64562 | 1.17918 | 23.6 |
| 0.025 | 5.74371 | −1.62644 | 0.49083 | 19.6 |
| 0.0125 | 5.44144 | −1.62208 | 0.19727 | 15.8 |
| 0.0065 | 5.33552 | −1.62014 | 0.09524 | 14.7 |
| 0.004 | 5.29571 | −1.61933 | 0.05705 | 14.3 |
| 0.0025 | 5.27280 | −1.61884 | 0.03512 | 14.0 |

−φ = −1.61803 and 2 + 2φ = 5.23607. The combination 2f₀ − 2f₁ removes the leading term of X, and what is left is smaller by one power of t, not by an exponential factor. So this is the first term of an expansion of X/f₀ in powers of t (to every order: Theorem 158 of v166), and not an identity: no relation X = a·f₀ + b·f₁ + c·σ + d with polynomial coefficients of degree ≤ 8 exists (v163, Remark 6 (i)).

---

## 3. Open

1. A check of this addendum by the second instance.
2. The radial limit for a factor (−q): a proof that the regularised value is the limit.
3. The derivation of X ∼ 2(f₀ − f₁) at q = −1 from X = Σ q^{n²}σ_{n+1}/(−q)_n is Theorem 158 with Corollary 33 of v166; the coefficient of the next term is 6φ + 4. The lower bound for f₀ and the limit f₁/f₀ → −φ at q = −1 are Theorem 159 of v167. Whether they are in the literature was not searched; it should follow from the mock theta conjectures and the transformation of the Rogers–Ramanujan functions (not derived here).
4. The open items of v159 to v164.

## Scripts

`psi_star/v165/ratio.py` with `run_log.txt` (Observation M43); `psi_star/v165/cells.py` with `run_log_cells.txt` (Remark 1 to Theorem 156; it reads `census2/` and writes nothing); `psi_star/v165/README.md`. The proof of Theorem 156 has no script.
