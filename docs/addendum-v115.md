# Mock theta search: addendum v115 (the double sums G′(±1) of v114 and the series S_± of v113 are not mock modular: along tilted rays at p = −1 they grow with the volume of the ideal tetrahedron in the exponent, as ψ₁\* does; three simpler forms of G′; the fit to Hecke-type and Appell–Lerch sums finds nothing)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked to run the fit of the double sums G′(±1) of v114 to a Hecke-type form that v114 (open item 2) lists as not tried. Before fitting I simplified the sums (Lemma P96) and measured how they grow at roots of unity (Observation M22). The growth answers the question before the fit does: no form of that kind can exist, given the numerics (Corollary 11). The fit was run all the same, so that it is on record (§4): nothing, with both controls found.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Lemma P96: the three forms of G′(±1) equal the double sum of v114 exactly to p²⁰⁰; the recurrence of a_n = ω₀(p^{n+1}) for n = −6 … 19. Observation M22 at k = 2, α = 1.2 (30 digits, |t| = 0.028 … 0.06, fit A/|t| + B·log|t| + C): A = 0.479 for G′(1) and 0.475 for G′(−1) against 2Cl₂ sin|α|/4 = 0.473, within about 1 % at these heights. Not checked: odd k, S_±, Corollary 11 (a derivation), the Hecke and Appell–Lerch fit of §4.

*Results named for the map (Claude Opus, 9 Dec 2026; no new script):* Corollary 11, the derivation, read: on a ray the bound of modular growth gives |t|·log|F| ≤ 2πD·cos α + o(1) (arg X = π/2 − α, |X| = |t|/2π), which tends to 0 as |α| → π/2, against (Cl₂/2)·sin|α| from the law. Its input, Observation M22, is checked above; its conclusion is Corollary 14 of v121, whose proof I read and whose constants I recomputed in my check of v121.

Labels: **proved** (a complete argument is written here; nobody else has checked it), **verified** (numerics: exact power series, or direct summation with 300 to 400 bits), **derivation** (an argument that rests on a verified statement), **heuristic**, **from memory** (literature not rechecked).

Notation of v113, v114: p = Q^{1/2}, Q = e(x); w_s = p^{s(s+1)/2}/(p²; p²)_s; ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k}p^{k(k−1)}/(−p/y; p²)_k the second solution of Lemma P95; G′(ε) = Σ_{s≥0} w_s·ℱ̃(εp^{−s}) for ε = ±1; G(ε) = Σ_{r,s≥0} ε^r p^{r²+r−rs+s(s+1)/2}/((p³; p²)_r(p²; p²)_s), with S₊ = G(1), S₋ = −G(−1) the two series in Q of the correction of v111, and G(ε) = α_εℋ(ε) + β_εℋ(ε/p) + G′(ε) (Lemma P95 (iv)). New here: f(z) = Σ_{n≥0} (p; p²)_n zⁿ; ω₀(Y) = Σ_{s≥0} p^{s(s+1)/2}Y^s/(p²; p²)_s, which is ω(YQ^{1/4}; Q) of v111; a_n = ω₀(p^{n+1}). Cl₂ = Cl₂(π/3) = 1.0149416…, the volume of the regular ideal tetrahedron. For the growth: p = e(h/k)·e^{−t} with t = |t|·e^{−iα}, |α| < π/2, so α = 0 is the radius and |α| → π/2 is a ray tangent to the unit circle.

---

## 0. Summary

1. **Three simpler forms (Lemma P96; proved; §1).** ℱ̃(y) = (1 − p)·Σ_{n≥1} (−1)ⁿp^{n−1}(p; p²)_{n−1}·y^{−n} for |y| > |p|, and

   G′(ε) = (1 − p)·Σ_{n,s≥0} (−ε)^{n+1}·p^{n+sn+s(s+3)/2}·(p; p²)_n/(p²; p²)_s
   = (1 − p)·Σ_{n≥0} (−ε)^{n+1}·pⁿ·(p; p²)_n·a_n
   = −ε·(1 − p)·(p; p²)∞·Σ_{s,j≥0} p^{s(s+3)/2+j}/((p²; p²)_s(p²; p²)_j(1 + εp^{s+2j+1})).

   The a_n are values of the series ω of v111 at the points Q^{(2n+3)/4}, which are off the lattice, and satisfy a_n = a_{n+2} + p^{n+2}a_{n+1}.
2. **Growth at roots of unity (Observation M22; verified; §2).** At p = e(h/k)·e^{−t}:
   - odd k: log|G′(±1)| = (π²/6)·(3/10)·cos α/(k²|t|) + O(log|t|), for every odd k and h tried. This is the growth of the series ω₀ itself, a Nahm sum of rank one with effective central charge 3/5 in Q.
   - even k: log|G′(±1)| = max{ (π²/6)·x_ε·cos α, 2Cl₂·sin|α| }/(k²|t|) + O(log|t|), with x₋ = 1 and x₊ ≈ 5/7. The second term agrees with the measurements to four digits for 0.9 ≤ |α| ≤ 1.5 at k = 2, 4, 6.
   - The full series S₊, S₋ of v113 obey the same law at k = 2, 4 (summed directly from their definition).

   In the variable x, with Q = e(x): near x = 1, on the ray arg(x − 1) = ε′, |G′(±1)| and |S_±| grow like exp(Cl₂·cos ε′/(2π|x − 1|)). This is the law of ψ₁\*(e(x)) near x = 0 (Theorem 19 of v28), without its second term.
3. **Not mock modular (Corollary 11; derivation, given Observation M22 and the Lemma of v28 §1; §3).** G′(1), G′(−1), S₊, S₋ are not weakly holomorphic modular forms, mock modular forms, false theta functions or finite sums of products of these, for any weight and level. This conclusion has a proof in v121 that does not use Observation M22 (Corollary 14 there; see §3). In particular none is a Hecke-type double sum or an Appell–Lerch sum divided by a modular form. This explains the screen of v114: no eta product can remove the growth of the coefficients, and the predicted rates agree with the measured ones for six multipliers (§3).
4. **The fit, for the record (verified; §4).** No combination of M·G′(±1), M·G′(±1)/(1 − p), for ten multipliers M, lies in any of 1308 families of Hecke-type double sums or 220 families of Appell–Lerch sums (to p⁹⁰⁰). Both controls are found: the fifth order f₀ in Andrews' Hecke-type form and the third order f as an Appell–Lerch sum.
5. **What this changes.** The series in Q of the correction of v111 are not combinations of modular forms and mock theta functions. They are of the kind of this project's own functions ψ\*, f\*: the same exponent, at the point where Q^{1/2} = −1. The search for a mock theta identity for G′(±1) (v114, open item 2, the items listed as still open) is closed with a negative answer, as far as numerics can close it.

---

## 1. Lemma P96

**Lemma P96 (proved).** Three forms of the second solution and of the double sums. Let |p| < 1 and f(z) = Σ_{n≥0} (p; p²)_n zⁿ for |z| < 1.

- (i) (1 − z)·f(z) = 1 − pz·f(p²z), and f(z) = (p; p²)∞·Σ_{j≥0} p^j/((p²; p²)_j(1 − zp^{2j})).
- (ii) ℱ̃(y) = −(1 − p)·y^{−1}·f(−p/y) = (1 − p)·Σ_{n≥1} (−1)ⁿp^{n−1}(p; p²)_{n−1}·y^{−n} for |y| > |p|.
- (iii) G′(ε) = (1 − p)·Σ_{n,s≥0} (−ε)^{n+1}·p^{n+sn+s(s+3)/2}·(p; p²)_n/(p²; p²)_s.
- (iv) G′(ε) = (1 − p)·Σ_{n≥0} (−ε)^{n+1}·pⁿ·(p; p²)_n·a_n with a_n = ω₀(p^{n+1}), and a_n = a_{n+2} + p^{n+2}·a_{n+1}, a_n → 1.
- (v) G′(ε) = −ε·(1 − p)·(p; p²)∞·Σ_{s,j≥0} p^{s(s+3)/2+j}/((p²; p²)_s(p²; p²)_j(1 + εp^{s+2j+1})).

Proof. (i) (p; p²)_{n+1} = (p; p²)_n·(1 − p^{2n+1}) gives f(z) = 1 + z·f(z) − pz·f(p²z). For the second formula, (p; p²)_n = (p; p²)∞/(p^{2n+1}; p²)∞ = (p; p²)∞·Σ_j p^{(2n+1)j}/(p²; p²)_j by Euler's identity, and Σ_n zⁿp^{2nj} = 1/(1 − zp^{2j}); the double series converges absolutely for |z| < 1.

(ii) For |y| > |p| put u = −p/y, |u| < 1. By the q-binomial series, 1/(u; p²)_k = Σ_{m≥0} [k+m−1, m]·u^m with Gaussian binomial coefficients in base p². The double series over k ≥ 1, m ≥ 0 converges absolutely, so the terms with k + m = n can be collected: the coefficient of y^{−n} in ℱ̃(y) is

  −(1 − p)·Σ_{k=1}^{n} p^{k(k−1)}·(−p)^{n−k}·[n−1, k−1] = −(1 − p)·(−p)^{n−1}·Σ_{i=0}^{n−1} (−1)^i p^{i²}·[n−1, i] = −(1 − p)·(−p)^{n−1}·(p; p²)_{n−1},

with i = k − 1, since p^{i(i+1)}·(−p)^{−i} = (−1)^i p^{i²}, and by the q-binomial theorem Σ_i (−1)^i q^{i(i−1)/2}·[N, i]_q·X^i = (X; q)_N at q = p², X = p. This is the second expression, and the first is the same series written with f.

(iii) In G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}) the argument has modulus |p|^{−s} ≥ 1 > |p|, so (ii) applies with y^{−n} = εⁿp^{sn}. With n − 1 in place of n: w_s·p^{s(n+1)+n} = p^{n+sn+s(s+3)/2}/(p²; p²)_s. The double series converges absolutely.

(iv) Sum over s first: Σ_s p^{s(s+1)/2+s(n+1)}/(p²; p²)_s = ω₀(p^{n+1}). The recurrence: ω₀(Y) − ω₀(Yp²) = Σ_{s≥1} p^{s(s+1)/2}Y^s/(p²; p²)_{s−1} = pY·ω₀(Yp), at Y = p^{n+1}. This is the recurrence of Lemma P92 (i) of v111.

(v) Sum over n first: Σ_n (−ε)^{n+1}·p^{n(s+1)}·(p; p²)_n = −ε·f(−εp^{s+1}), and (i). ∎

Remarks.

- **Two values.** f(p) = ℱ(−1)/(1 − p) (proved: (ii) at y = −1 and ℱ̃(−1) = ℱ(−1), Lemma P95), which is Σ_j (−1)^j p^{j(3j+2)}(1 + p^{2j+1}), a false theta function, by Observation M21 (verified). And p·f(p²) = 1 − (p; p²)∞ (proved), by telescoping: (p; p²)_n·p^{2n+1} = (p; p²)_n − (p; p²)_{n+1}. With (i), every f(p^{s+1}), s ≥ 0, is a combination of 1 and one of these two with Laurent polynomials as coefficients. So for ε = −1 form (iii) is again a split of the kind of Lemma P94, with another remainder. It was not pursued.
- **What form (iv) shows.** G′(ε) is a sum over the values of ω at the points Q^{(2n+3)/4}, the same values that enter A_t of v113. They are not modular: the modular values of ω are at the powers of Q^{1/2} (Rogers' series z₀₀, …, z₁₁).

---

## 2. Observation M22

**Observation M22 (verified by direct summation; not proved).** The growth of G′(±1) and of S_± at roots of unity. Let p = e(h/k)·e^{−t}, t = |t|·e^{−iα}.

- (i) *Odd k, radial.* For h/k = 0/1, 1/3, 1/5, 2/5, 1/7, 2/7, 3/7, 1/9, 1/15 and ε = ±1: log|G′(ε)| = (π²/6)·x/(k²t) + b·log t + c with x = 0.2998 … 0.3001; b = 0.97, 1.02 at k = 1 (the factor 1 − p) and |b| ≤ 0.03 otherwise.
- (ii) *Odd k, tilted.* At h/k = 1/3 the slope v(α) = (6/π²)·k²·d log|G′|/d(1/|t|) is 0.2868, 0.2478, 0.1866, 0.1088, 0.0511, 0.0213 at α = 0.3, 0.6, 0.9, 1.2, 1.4, 1.5, against (3/10)·cos α = 0.2866, 0.2476, 0.1865, 0.1087, 0.0510, 0.0212. So the exponent is real.
- (iii) *Even k, radial.* For ε = −1: x = 1.0000 … 1.0004 and |b| ≤ 0.06 at h/k = 1/2, 1/4, 1/6, 1/8, 3/8, 1/10, 3/10, 1/12, 1/14, 3/14, 5/14, 1/16, 1/20, 1/28, 5/28. For ε = +1: x = 0.7143, b = −0.50 at 1/2, 1/4, 1/6, 1/8, 3/8, 1/10, 3/10, 1/12, 5/14, 1/16, 1/20, 5/28, the same numbers to four digits at all of these; at 1/14, 3/14, 1/28 the three-parameter fit fails (the slopes change sign).
- (iv) *Even k, tilted.* At h/k = 1/2, 1/4, 1/6 and for both ε: v(α) = 0.9666, 1.1501, 1.2160, 1.2309 at α = 0.9, 1.2, 1.4, 1.5, against (6/π²)·2Cl₂·sin α = 0.9666, 1.1502, 1.2161, 1.2309 (the last measured value is 1.2308 for ε = −1 at k = 2, 4). For ε = −1 and α = 0.3, 0.6: v = 0.955, 0.825 against cos α = 0.9553, 0.8253.
- (v) *The full series.* For G(1) = S₊ and G(−1) = −S₋, summed directly from the definition, at h/k = 1/2 and 1/4: v(α) = 0.9666, 1.1501, 1.2160 at α = 0.9, 1.2, 1.4, for both. At p → 1 radially the slope is 0.707 for G(1) and 0.285 for G(−1). On the radius at p = −1 the full series G(±1) do not grow at the rate of G′(±1): |t|·log|G(±1)| is between −0.1 and 0.12 for |t| = 0.05 … 0.2 (v121, `psi_star/v121/ray.py`; added 4 Dec 2026).

Remarks.

- **The even cusps (interpretation).** Near an even cusp there are two kinds of terms: one with a real exponent, (π²/6)·x_ε/(k²t), and a pair with the imaginary exponents ±2i·Cl₂/(k²t). On the radius the pair only oscillates. On a tilted ray one of the two grows like exp(2Cl₂·sin|α|/(k²|t|)) and wins for |α| above 0.68 (ε = −1). No real part of that exponent is visible: at α = 1.4 the measured 1.2160 leaves room for less than 0.001·(π²/6).
- **Where x₋ = 1 comes from (heuristic).** Not explained. For n → ∞ the terms of form (iv) tend to pⁿ·(p; p²)∞, and (p; p²)∞ has x = 1 at every even k; but the same term would be there for ε = +1, so this explains nothing (corrected 4 Dec 2026, after v116).
- **The numbers 3/10 and 5/7 (from memory).** ω₀ is a Nahm sum of rank one with A = 1/2 in the base Q; its effective central charge is 3/5, which is 3/10 in p. G(1) is a Nahm sum of rank two whose matrix is the inverse of the matrix (2, 2; 2, 4) of the Andrews–Gordon identities modulo 7; for inverse matrices the effective central charges add up to the rank, so G(1) has 2 − 4/7 = 10/7 in Q, which is 5/7 in p. The measured 0.707 (a two-point slope, without the correction for a power of t) fits. The same 0.7143 appears for G′(1) at the even cusps: it is the action at a stationary point on the cubic of the heptagon (v116 §2; corrected 4 Dec 2026).
- **In the variable x.** For even k = 2k′ the point is Q = e(h/k′)·e^{−2t} with Q^{1/2} on the branch that tends to a root of unity of even order. At k = 2: x − 1 = it/π, so arg(x − 1) = π/2 − α =: ε′ and the law (iv) reads |G′| ≈ exp(Cl₂·cos ε′/(2π|x − 1|)). Theorem 19 (a) of v28 is |ψ₁\*(e(x))| ≈ exp((Cl₂·cos ε − (π²/3)·sin ε)/(2π|x|)) on arg x = ε.

---

## 3. Corollary 11 and the growth of the coefficients

**Corollary 11 (a derivation here from Observation M22 and the Lemma of v28; the conclusion is proved in v121: Corollary 14 there, given Theorem 124).** The double sums and the series in Q are not mock modular. Suppose that the law of Observation M22 (iv), (v) holds: at p = −e^{−t}, on every ray with 0.9 ≤ |α| < π/2, |t|·log|F| → (Cl₂/2)·sin|α| for F = G′(1), G′(−1), G(1), G(−1). Then none of the four, as a function of x/2 (so that p is the nome), is a weakly holomorphic modular form, a mock modular form in the sense of the Lemma of v28 §1, a false or partial theta function, or a finite sum of products of these, for any weight, level and multiplier system. In particular none is a Hecke-type double sum over a cone with rational data, or an Appell–Lerch sum, divided by a modular form, nor a finite sum of such.

Derivation. The Lemma of v28 §1 says that every function of the classes named has modular growth at 0: |F| ≤ C·|X|^{−B}·exp(D·sin(arg X)/|X|) in every cone, with one D for all cones. The classes are mapped to themselves by SL₂(ℤ) (with a change of group and multiplier), and the bound for partial theta functions depends on the imaginary part only, so the same holds at every cusp; here at X = x/2 − 1/2, where arg X = π/2 − α and |X| = |t|/(2π). So |t|·log|F| ≤ 2πD·cos α + o(1) on the ray, which tends to 0 for |α| → π/2. The law gives (Cl₂/2)·sin|α| → Cl₂/2 > 0. ∎

Remarks.

- **What is assumed.** The law is measured at |α| ≤ 1.5 and |t| ≥ 0.005, to four digits. It is not proved, and the Corollary as derived here is not a theorem. Its conclusion for S₊, S₋, G′(1), G′(−1) has a proof in v121 that does not use Observation M22: the asymptotic formula on the single ray arg x = arctan ½ at p = −1 (Theorem 124 there; in the notation here α = 1.107), a lemma of Phragmén–Lindelöf type by which one ray and a bound on the radius are enough (Lemma P101), and Corollary 14. It rests on two inequalities for explicit functions that are verified on grids (added 4 Dec 2026). A proof would start from form (iii) or (v) of Lemma P96 by the method of v19, v20.
- **Consistency.** G − G′ = α_εℋ(ε) + β_εℋ(ε/p) is a theta quotient times a product, if Observation M21 holds, so G and G′ must have the same imaginary exponent. They do, and the two were summed from different formulas.
- **Series over cones with irrational data** are not excluded, as in v28.

**The screen of v114 explained (heuristic, with a check).** For an eta product M = Π (p^d; p^d)∞^{e_d} put f(k) = Σ_d e_d·gcd(d, k)²/d, so that log|M| = −(π²/6)·f(k)·cos α/(k²|t|) + … at the cusp h/k. A term exp(c/t) at a cusp gives coefficients of size exp(2·Re√(cn)) (circle method, not carried out). For M·G′ this is c = (π²/6)·(3/10 − f(k))/k² at odd k, which is harmless if f(k) ≥ 3/10, and c = (−(π²/6)·f(k) + 2i·Cl₂)/k² at even k, for which Re√c = √((|c| + Re c)/2) is positive whatever f(k) is. So for every eta product M the coefficients of M·G′ should grow like exp(κ√n) with some κ = κ(M) > 0, and the multiplier m of v114, which has f = 1/4 at odd k, is short by 1/20 there. The predicted rates against the measured slopes of log(max|c_n|) in √n, from blocks of 500 coefficients up to p⁴⁰⁰⁰ (the slope lies below the rate because of the power of n):

| M | predicted rate (k) | slope, G′(1) | slope, G′(−1) |
|---|---|---|---|
| 1 | 1.405 (1) | 1.306 | 1.270 |
| m = (p²; p²)³/((p; p)(p⁴; p⁴)) | 0.574 (1) | 0.516 | 0.514 |
| (p; p) | 0.696 (2) | 0.634 | 0.679 |
| (p; p)(p²; p²) | 0.448 (2) | 0.397 | 0.430 |
| (p; p)² | 0.537 (2) | 0.508 | 0.507 |
| (p; p)³ | 0.448 (2) | 0.423 | 0.404 |

The order of the six is reproduced, including that (p; p)² is worse than (p; p)(p²; p²). On the circle |p| = e^{−0.02} the largest values of (p; p)∞·G′(±1) are next to p = −1 and off the radius, at the angle 29/59 of the full turn.

---

## 4. The fit

Run as asked, although §3 says in advance that it cannot succeed for multipliers that are modular forms. Series to p⁹⁰⁰, ranks modulo a prime.

- **Targets:** M·G′(ε) and M·G′(ε)/(1 − p) for ε = ±1 and M = 1, m, (p; p), (p; p)², (p; p)(p²; p²), (p²; p²), (p²; p²)²/(p; p), (p; p)²/(p²; p²), (p²; p²)/(p; p), (p²; p²)²/(p⁴; p⁴): 40 series of rank 40. The test for a family is whether a non-trivial combination of the 40 lies in its span.
- **Hecke type:** p^{sh}·Σ_{n≥0} Σ_{j∈R(n)} σ(n, j)·p^{(An²+Bn−Cj²−Dj)/2}, sh = 0, 1, 2; σ = 1, (−1)ⁿ, (−1)^j, (−1)^{n+j}; R(n): |j| ≤ n, or −n ≤ j < n, or 0 ≤ j ≤ n, or |j| ≤ n/2; 1 ≤ A, C ≤ 12 with C < A (C < 4A for the last range); B ≡ A mod 2, −A ≤ B ≤ min(3A, 14); D ≡ C mod 2, |D| ≤ min(2C, 8). One family for each (A, C, σ, R): 1308 families, at most 378 generators each. Differences such as (1 − p^{4n+2}) are inside a family.
- **Appell–Lerch type:** p^{sh}·Σ_{n∈ℤ} σⁿp^{(An²+Bn)/2}/(1 − τp^{Cn+D}), sh = 0, 1, 2; σ, τ = ±1; 1 ≤ A ≤ 10, 1 ≤ C ≤ 6; B ≡ A mod 2, |B| ≤ A; 0 ≤ D < C. One family for each (A, C, σ, τ): 220 families, at most 198 generators each.
- **Result:** none. **Controls:** (p; p)∞·f₀(p) for the fifth order f₀ is found at (A, C) = (5, 2), σ = (−1)^j, |j| ≤ n (Andrews' form), and (p; p)∞·f(p) for the third order f at (A, C) = (3, 1), σ = τ = −1 (both from memory, and confirmed by the run).

---

## 5. Numerics

All in `psi_star/v115/`, complete logs. Lemma P96: the forms (ii) to (v) and both parts of (i) as exact power series to p³⁰⁰, for ε = ±1, against the definition of v114. Observation M22: G′ from form (iv), with a_n from its recurrence run downwards from n = 90/Re t, in 300-bit arithmetic; the evaluator agrees with the power series to p⁴⁰⁰⁰ at three points to all digits printed. Radial fits from t = τ/k², τ = 0.016, 0.020, 0.025, 0.032; slopes on rays from |t| = 0.02/k² and 0.03/k². G(±1) from the definition as a double sum, 400 bits, checked against its power series at one point.

---

## 6. Open

1. **A proof of the law of Observation M22 (iv)**, which would make Corollary 11 a theorem. The model is v19, v20 (the leading term for ψ₁\*). v116 locates the law and makes it precise: at p = −e^{−t} the blocks a_n are values of ω at imaginary argument, with a saddle point at a sixth root of unity and the action ±i·Cl₂(π/3); G′(ε) and G(ε) are 𝔄·exp(σi·Cl₂/(2t))·(1 + O(t)) on tilted rays, with an explicit amplitude 𝔄, verified to corrections of the order of t; not proved there. The conclusion of Corollary 11 is proved in v121 by another route (§3, Remark "What is assumed"); Observation M22 itself, at the other cusps and in the other directions, is not proved.
2. **Is G′(±1), or S_±, a member of a family like 𝔉(z, y; q) of this project?** The family of v18 is built on the fifth order functions (matrix 2); here the one-variable pieces ℱ̃(εp^{−s}) are third order functions (ν, φ and a false theta function), so a third order analogue of the family is the natural candidate. Not examined.
3. **The irregular cusps** 1/14, 3/14, 1/28 for G′(1), and why its real exponent at the even cusps is 5/7. The second part is answered in v116 §2: 5/7 is the action at a stationary point on the cubic of the heptagon.
4. **What the tetrahedron volume means for (†).** The corrections 𝒞₂ of Theorem 121 at the special points are (series in Q)·(tenth order mock theta or false theta function in Q̃). The series in Q are now known not to be mock modular. Whether the combination that enters (†) is better behaved was not examined.

---

## 7. Scripts

`psi_star/v115/`: `common.py` (G′(±1) as exact series from form (iii)), `forms.py` (Lemma P96; log `run_log_forms.txt`), `cusps.py` (Observation M22 (i) to (iv); `run_log_cusps.txt`), `splus.py` (Observation M22 (v); `run_log_splus.txt`), `coeffs.py` (the table of §3; `run_log_coeffs.txt`), `hecke.py` (the fit of §4; `run_log_hecke.txt`).
