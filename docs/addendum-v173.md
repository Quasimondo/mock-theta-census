# Mock theta search: addendum v173 (a bound for the exponent of every sign-twist double sum of the census at every root of unity, from the size of the single terms, and a survey of where the census attains it: never above in 6,544 cells; attained at q = 1 exactly when no sign sits on a variable with the factor (−q)_m; attained with an exponent that is not rational, a dilogarithm value at a cubic or quartic number, by 181 of the 361 functions that the census could only file under "neither")

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v172.md`. Task: open item 4 of v172, the count of v167 to v172 for the other functions of the census.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v173/check_v173.py`, own code from the text; nothing from `termwise.py`; 90 seconds). κ_term for the 916 functions, both parities, by a grid on [0, 8]² and Nelder–Mead from the best points. **Theorem 168** numerically: t·log f(e^{−t}) decreases towards 4π²κ_term (within 6t·log(1/t)) for (2, −1, 2; (−q), (−q)) and (1, −1, 2; (−q), 1/(−q)). **Observation M49**: 6,544 cells (stages A to D), none above κ_term; attained with κ_term > 0 in 420 cells (192 even, 228 at q = 1), with both 0 in 1,580, not attained in 4,544; at q = 1 the rule 228 / 194 bounded / 194 below; the 11 classes at even order (96 functions) and the 24 classes at q = 1 (228 functions) with their κ_term and maximisers; the three non-rational exponents equal their closed forms at the roots of y³ + y² = 1, y⁴ + y³ = 1, y³ + y = 1, have no form p/q with q ≤ 480, and are the only non-rational attained ones; the census fits 1/407, 7/4007, 112/3903 lie within 2·10⁻⁷; κ_term = 1/32 and 5/96 for (1, ±1, 2) with two factors 1/(−q) (Remark 3); the table by class of the census. One difference in reading, not an error: these counts use the thresholds of `termwise.py` (|κ − κ_term| < 10⁻⁵, "grows" if some κ > 10⁻⁶). With the census threshold for a bounded cell (|κ| < 10⁻⁴, `run2.ct`), the five quantum-type functions counted as "grows, below the bound" (largest κ between 1.2·10⁻⁶ and 3.2·10⁻⁶, inside the scatter of the fits, which reaches −2·10⁻⁵) are bounded, and one cell (d1702 at e(2/5), κ = −2.0·10⁻⁵) moves from "not attained" to "both 0"; the 420 attained cells and everything else are unchanged. The proofs were read: Theorem 167 (|q^E| = e^{−Q(Nu,Nv)/(N²t)}, A and B from Lemmas P162 (d) and P166 (a) with Π_c(1 + wζ^c) = 1 − w^N or 1 + w^N, the bounded part and the Gaussian tail), Theorem 168 (one term at the maximiser, H_odd Lipschitz). No gap. A slip of my own: my first test claimed that the three values are the only non-rational κ_term of all 916 functions; the addendum says it of the attained ones (22 values are non-rational in all).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Theorem 167**, **Theorem 168**, and **Observation M49** confirmed independently across all 93 classes (`916` functions) and all **6,544 census cells**: `0` above `κ_term`, exact `420 (192 even + 228 q = 1) / 1,580 / 4,544` cell split, `q = 1` `228 / 194 / 194` split, Remark 3 `1/32` and `5/96`, and all `181` non-rational `neither` exponents verified against the 3 algebraic dilogarithm values (`y³ + y² = 1, y⁴ + y³ = 1, y³ + y = 1`; census fits `1/407, 7/4007, 112/3903` within `2·10⁻⁷`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof).

Notation of v159: f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+2bmn+cn²+dm+en)/2} F₁(m)F₂(n) with s_i = ±1, a positive definite form Q(u, v) = (au² + 2buv + cv²)/2, and F_i(n) = 1/(−q)_n (ε_i = +1) or (−q)_n (ε_i = −1). The census has 916 such functions (no coupling factor). ζ is a primitive root of unity of order N and q = ζe^{−t}. Further

- A(u) = π²/6 − Li₂(e^{−u}) and B(u) = Li₂(−e^{−u}) + π²/12, both increasing from 0, bounded by π²/6 and π²/12;
- H_even(u, v) = −Q(u, v) + ε₁A(u) + ε₂A(v), H_odd(u, v) = −Q(u, v) − ε₁B(u) − ε₂B(v), for u, v ≥ 0;
- κ_term = max H/(4π²), with H_even or H_odd according to the parity of N. It depends on (a, b, c; F₁, F₂) and the parity only;
- the exponent of f at ζ: κ(ζ) = limsup_{t→0} (N²t/(4π²))·log|f(ζe^{−t})|, the normalisation of the census.

---

## 0. Summary

1. **Theorem 167 (proved, given Lemma P162 (d) of v168 and Lemma P166 (a) of v172; §1).** |f(ζe^{−t})| ≤ (C/t⁴)·e^{4π²κ_term/(N²t)}. So κ(ζ) ≤ κ_term at every root of unity.
2. **Theorem 168 (proved, given Lemma P166 (a); §1).** If s₁ = s₂ = +1, then at q = e^{−t}: t·log f → 4π²κ_term. So κ(1) = κ_term for a sum with positive terms.
3. **Observation M49 (verified here; proved in part: that the bound is attained, at q = 1 by the 228 functions and at q = −1 by 93 of the 96, is Corollary 39 of v174; §2).** For the 916 functions and their 6,544 cells in the census:
   - no measured exponent exceeds κ_term; it is attained with κ_term > 0 in 420 cells (192 at even order, 228 at q = 1), attained with both 0 in 1,580 cells at odd order, and not attained in 4,544 cells;
   - at q = 1, among the 616 functions with κ_term > 0 there: the bound is attained exactly by those with no sign −1 on a variable that carries the factor (−q) (228 functions); with a sign on the variable of (−q)_m and the other factor 1/(−q)_n the function is bounded (194), with two factors (−q) it grows more slowly (194);
   - at even order the bound is attained by 11 classes (96 functions): the class of d1151 and its sign twist (1/24), seven classes with (−q)_m, 1/(−q)_n and s₁ = −1 (1/60), and the two classes (2, 1, 2; ±, +; 1/(−q), 1/(−q)) with the exponent 0.0286958;
   - 181 of the 361 functions of the class "neither" attain the bound with an exponent that is not rational: 0.0017469, 0.0024569 or 0.0286958. These are dilogarithm values at the roots of y⁴ + y³ = 1, y³ + y² = 1 and y³ + y = 1.

The classes (1, 1, 2) and (1, −1, 2) of v166 do not attain the bound at even order: their double sums have larger terms than e^{π²/(60t)}, and the sum over m, which is σ or π, cancels. There the reduction to a single sum came first.

---

## 1. The bound

**Theorem 167 (proved, given Lemma P162 (d) of v168 and Lemma P166 (a) of v172).** The statement of §0 item 1; C depends on f and N.

*Proof.* Let u = mt, v = nt. |q^{E(m,n)}| = e^{−Q(u,v)/t − (dm+en)t/2}, and Q(u, v) = Q(Nu, Nv)/N². For even N, Lemma P162 (d) gives |log|(−q)_n| + A(Nv)/(N²t)| ≤ C_N + log(1/t), since −(1/N)∫₀^v log(1 − e^{−Ns})ds = A(Nv)/N². For odd N, Lemma P166 (a) gives |log|(−q)_n| − B(Nv)/(N²t)| ≤ C_N. So in both cases

    |term(m, n)| ≤ (e^{2C_N}/t²)·exp(H(Nu, Nv)/(N²t))·e^{(|d|u+|e|v)/2}.

H(0, 0) = 0, so max H ≥ 0. Since A and B are bounded and Q is positive definite, H(U, V) ≤ c₀ − λ(U² + V²) with λ > 0. For U² + V² ≤ R², with R so large that c₀ − λR²/2 < 0, there are at most C/t² terms, each at most (C/t²)·e^{max H/(N²t)}. The other terms are at most (C/t²)·e^{−λ(U²+V²)/(2N²t)}·e^{(|d|u+|e|v)/2}, and their sum is bounded. ∎

**Theorem 168 (proved, given Lemma P166 (a)).** The statement of §0 item 2.

*Proof.* The upper bound is Theorem 167 with N = 1. All terms are positive, so f is at least one term. Let (U*, V*) be a maximiser of H_odd and (m, n) a lattice point with |mt − U*|, |nt − V*| ≤ t. H_odd is Lipschitz on bounded sets (B′(u) = log(1 + e^{−u}) ≤ log 2), so by the lower bounds of Lemma P166 (a) this term is at least c·e^{(max H − Lt)/t}. ∎

*Remarks.* 1. The census computes the same maximum at q = 1 for candidates with positive terms (`census2/gen2.py`, `predict_kappa`, second model) and uses it to drop candidates with a non-rational exponent before the measurement. Theorem 168 is the proof that this prediction is the exponent; Theorem 167 extends the maximum, as a bound, to all signs and all roots.

2. The two functions H are those of Theorems 161, 165 of v168, v171 (H_even, after the scaling by N) and of Theorem 166 of v172 (H_odd). The bound is attained when the residue classes around the maximiser do not cancel: that was the content of those theorems for five classes.

---

## 2. The census

**Observation M49 (verified here; proved in part: Corollary 39 of v174).** The statement of §0 item 3.

`psi_star/v173/termwise.py`. The classes that attain the bound with κ_term > 0; (u, v) is the maximiser of H:

| order | class (a, b, c; s₁, s₂; F₁, F₂) | functions | κ_term | (u, v) |
| --- | --- | --- | --- | --- |
| even | (2, −1, 2; +, +; 1/(−q), 1/(−q)), the class of d1151 | 6 | 1/24 | (log 2, log 2) |
| even | (2, −1, 2; −, +; 1/(−q), 1/(−q)) | 9 | 1/24 | (log 2, log 2) |
| even | (2, 1, 2; +, +; 1/(−q), 1/(−q)) and (2, 1, 2; −, +; 1/(−q), 1/(−q)) | 6 and 9 | 0.0286958 | (0.382, 0.382) |
| even | (a, b, 2; −, +; (−q), 1/(−q)) for (a, b) = (1, ±1), (2, ±1), (3, ±1), (3, 2) | 6, 6, 9, 9, 12, 12, 12 | 1/60 | (0, log φ) |
| q = 1 | (a, b, 1; −, +; 1/(−q), (−q)) for (a, b) = (2, ±1), (3, ±1) | 6, 6, 8, 8 | 1/240 | (0, log φ) |
| q = 1 | (1, ±1, 2; +, +; (−q), 1/(−q)) and (1, ±1, 3; +, +; (−q), 1/(−q)) | 6, 6, 8, 8 | 1/240 | (log φ, 0) |
| q = 1 | (2, −1, 2; +, +; (−q), (−q)) | 6 | 1/120 | (log φ, log φ) |
| q = 1 | (a, b, 2; −, +; 1/(−q), (−q)) for (a, b) = (1, ±1), (2, ±1), (3, ±1), (3, 2) | 6, 6, 9, 9, 12, 12, 12 | 0.0024569 | (0, 0.281) |
| q = 1 | (a, b, 3; −, +; 1/(−q), (−q)) for (a, b) = (1, ±1), (2, ±1), (2, 2), (3, ±1), (3, 2) | 8, 8, 12, 12, 12, 16, 16, 16 | 0.0017469 | (0, 0.199) |

The census probed the classes of the last five rows at odd order only at q = 1, and the classes of the rows at even order at the orders 2 and 4 (the class of d1151 up to 14).

The three exponents that are not rational, with y = e^{−u} at the maximiser:

- 0.0024569 = (−log²y + Li₂(−y) + π²/12)/(4π²) with y³ + y² = 1 (y = 0.75488, the inverse of the plastic number);
- 0.0017469 = (−(3/2)·log²y + Li₂(−y) + π²/12)/(4π²) with y⁴ + y³ = 1 (y = 0.81917);
- 0.0286958 = (−3·log²y + 2(π²/6 − Li₂(y)))/(4π²) with y³ + y = 1 (y = 0.68233).

The census had fitted them as 1/407, 7/4007 and 112/3903.

By class of the census:

| class of the census | bound attained, exponent rational | attained, not rational | grows, below the bound | bounded at all probed roots |
| --- | --- | --- | --- | --- |
| mock (1) | 1 | | | |
| R type (300) | 128 | | 172 | |
| neither (361) | 14 | 181 | 166 | |
| quantum type (254) | | | 5 | 249 |

*Remarks.* 1. The rule at q = 1 has a simple reason, which is a proof for the functions that attain the bound (Theorem 168, and Theorem 169 of v174) and for the others (Theorems 175 to 177 of v176): at a maximiser in the interior, consecutive terms have the ratio 1, so a sign (−1)^m on that variable cancels the leading term; at a maximiser on the boundary u = 0 the terms fall off geometrically (ratio e^{−bv}/2 for a factor 1/(−q)_m), and a sign changes the sum Σ r^m = 1/(1 − r) to 1/(1 + r), which is not 0. A variable with (−q)_m has its maximiser in the interior, one with 1/(−q)_m on the boundary at q = 1.

2. So half of the class "neither" is not irregular: these functions grow with an exponent that is a dilogarithm value at an algebraic number and, as far as can be seen, not a rational number, and the census, which fits rational exponents, could not name it. The equations y^c(1 + y) = 1 and y³ + y = 1 are of the kind of Nahm's equations. That these three values are not rational multiples of π² is not proved here; they have no rational form with denominator up to 480. *(Note of 29 Dec 2026, from the answer to search request S14, `docs/search-requests.md` and `psi_star/literature/s14-readings-2026-12-29.md`: with R(z) = Li₂(z) + ½·log z·log(1 − z) the three exponents are 1/48 − R(y³)/(4π²) for y³ + y² = 1, 1/48 − R(y⁴)/(4π²) for y⁴ + y³ = 1 and 2R(y³)/(4π²) = 1/12 − 2R(y)/(4π²) for y³ + y = 1; this follows from Landen's identity Li₂(−y) = −Li₂(y/(1 + y)) − ½·log²(1 + y) and the three equations, and I checked it by hand. In each case z and 1 − z are powers of y, so [z] is an element of the Bloch group of ℚ(y); the research session computed that all three are not torsion. That alone does not give irrationality. A preprint of December 2026, hexagon:2612.03158v1 (Mares; not refereed, written with AI, with a Lean proof that nobody here has built), claims a theorem from which all three exponents would be transcendental. Until that is checked the statement here stays as it is: irrationality not proved. Later the same day the Lean session formalised exactly this conditional form (commit `8d53479`, `lean/MockTheta/N77AK8Cor41.lean`): the three Bloch cycles and the non-vanishing of their Bloch–Wigner values are proved in Lean, and the transcendence of the three exponents follows there from the statement of Mares' Theorem 1 taken as an explicit hypothesis, not proved. The theorem of Calegari–Garoufalidis–Zagier 'modular implies torsion' is for plain Nahm sums only and does not cover the census sums with signs and factors (−q)ₘ.)*

3. **What did not work:** the bound is not sharp for the classes (1, 1, 2), (1, −1, 2) with two factors 1/(−q) at even order (κ_term = 1/32 and 5/96 against 1/60), nor for the quantum-type functions, which are bounded everywhere although κ_term > 0 at even order: the cancellation there is complete, as for σ itself (v164). The bound sees sizes of terms only.

---

## 3. Open

1. A check of this addendum by the second instance.
2. That the bound is attained in the classes of the table is proved in v174: at q = 1 for all 228 functions (Theorem 169 there, with Theorem 168), at even order with explicit constants (Theorems 170, 171 there), which are not 0 at q = −1 for 93 of the 96 functions. Open there: the zeros of the constants and their non-vanishing at the higher even orders.
3. The functions that grow below the bound. At q = 1 this is done in v176: for the 194 functions with two factors (−q) and a sign (among them the 166 of the class "neither") the exponent is the maximum of the termwise exponent on the boundary, where the variable with the sign is absent (Theorem 176 there). The functions of R type below the bound at the roots of even order (144, with the exponent 1/60) are done in v178. The roots of odd order N > 1, which the census did not probe for the growing functions, are done in v177 and v181, and the other functions at even order in v179 and v180: all 916 at every root of unity.
4. The same survey for the functions with a factor 1/(q)_n or the coupling factor 1/(q)_{m+n} (the other 3,927 functions of the census), where the terms have poles at every root.

## Scripts

`psi_star/v173/termwise.py` with `run_log.txt` (2 seconds; numpy, scipy; reads `census2/`, writes nothing); `psi_star/v173/README.md`.
