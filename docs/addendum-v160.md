# Mock theta search: addendum v160 (the saddle test on all 916 functions of sign-twist type of the rank-2 census: the volume rule holds in every census class, and exactly four classes of six functions have no saddle of non-zero volume and no growth: the class of the mock candidate d1151, and three classes with the exponents 1/60 and 1/240)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v159.md`. Task: open item 5 of v159: the same test on the functions of the other census classes with factors 1/(−q), (−q); is "no saddle of non-zero volume" a mark of the mock and modular ones?

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v160/check_v160.py`, with the functions of my check of v159; nothing from `classes.py`, `zero.py`; 3 minutes). The 916 functions and their split by census class and factor pair (the table of §1: 158 = 141 + 17, 80 = 74 + 6, 28, 34, 15, 14, 166, 166, 126, 128, 1; none modular). The volumes of all 93 classes: exactly 24 functions without a saddle of non-zero volume, the four classes of §2 with exactly the listed members, linear terms, census classes, cells and exponents. **Observation M41**, f°(e^{2πi/N}) at N = 201, 401, 801: |2πc| ≤ 0.018 for all 24 (the largest is d376, 2π·2.9·10⁻³, as stated); 60 functions of R type and "neither" with a saddle volume, chosen at random: all within 0.03 of the largest volume; d459: 1.393402, fit 1.3625, β 3.8, and log|f°| − Vol·N/2π − log N between −2.72 and −1.19 for N = 301, …, 361, as stated. The search in 30 coefficients against the fifth-order functions (§2, "Not found") was not repeated.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated. All 916 sign-twist functions (`93` classes), exact census split, and the 4 zero-volume classes (`24` IDs) verified independently; **Observation M41** confirmed in certified ball arithmetic for all 24 zero-volume functions (`max |2πc| = 0.0185` at `d376`), all 89 growing class representatives (`max err 0.0174`), and `d459` oscillation (`[−2.72, −1.19]`); also closed the earlier check gap by verifying all 24 zero-volume series against all eight shifted fifth-order mock theta functions `±q^k F(±q) + c` (`k ≤ 3, |c| ≤ 2`, 60 coefficients: `0/24` matches).

Labels: **verified** (numerically, no proof), **interpretation**.

Notation of v159: the sums f, the value f°(ζ) at a root of odd order (Lemma P155), the saddle-point volumes of `psi_star/v159/saddles.py`, the fit log|f°(e^{2πi/N})| ≈ cN + β log N + γ at N = 201, 401, 801. The census classes (mock, modular, quantum type, R type, neither) and the cells are those of `census2/results/report2.md`.

---

## 0. Summary

1. **Observation M41 (verified; §1).** Of the 4,843 functions of the rank-2 census, 916 have factors 1/(−q), (−q) and no coupling factor: 254 of quantum type, 300 of R type, 361 of class "neither" and the mock candidate d1151; none of the 19 modular ones. For all 916:
   - (a) if the saddle-point equations have a solution of non-zero volume (892 functions), f°(e^{2πi/N}) grows with the rate Vol/2π, Vol the largest volume: 891 within 0.03 of it by the three-point fit, and d459 oscillating around it;
   - (b) if they have none (24 functions), there is no exponential growth: |c| < 3·10⁻³.

   So the volume rule of v159 does not depend on the census class.
2. **The functions without saddle volume (§2).** They are four complete classes of six functions each: the class (2, −1, 2; +, +; 1/(−q), 1/(−q)) of d1151 with the exponent 1/24, the classes (1, −1, 2; −, +) and (1, 1, 2; +, +) with two factors 1/(−q) and the exponent 1/60, and the class (1, 1, 2; +, +; (−q), 1/(−q)) with the exponent 1/240. Apart from d1151 the census calls all of them R type.
3. **So the answer to the question is no, as asked, and yes in another form.** "No saddle volume" does not pick the census classes mock and modular: 23 of the 24 are of R type. It picks four families, one of which contains the one mock candidate, and whose exponents 1/24, 1/60, 1/240 are of classical type (from memory: 1/60 is the exponent of the Rogers–Ramanujan functions and of the fifth-order mock theta functions, and 1/240 occurs with the fifth-order functions φ₀, φ₁). In the z-family the volume tends to 0 at the classical points z = 1, q; these four classes are the candidates for the same thing among the double sums (interpretation).

---

## 1. All classes

**Observation M41 (verified).** The statement of §0 item 1.

Checked (`psi_star/v160/classes.py`): the tolerance for "the largest volume" is |2πc − Vol| < 0.03, for "no growth" |2πc| < 0.02.

| census class | factors F₁, F₂ | saddle volume | growth of f°(e^{2πi/N}) | functions |
| --- | --- | --- | --- | --- |
| quantum type | 1/(−q), 1/(−q) | yes | at the largest volume | 126 |
| quantum type | (−q), 1/(−q) | yes | at the largest volume | 128 |
| R type | 1/(−q), 1/(−q) | yes | at the largest volume | 141 |
| R type | 1/(−q), 1/(−q) | no | none | 17 |
| R type | (−q), 1/(−q) | yes | at the largest volume | 74 |
| R type | (−q), 1/(−q) | no | none | 6 |
| R type | 1/(−q), (−q) | yes | at the largest volume | 28 |
| R type | (−q), (−q) | yes | at the largest volume | 34 |
| neither | 1/(−q), 1/(−q) | yes | at the largest volume | 15 |
| neither | (−q), 1/(−q) | yes | at the largest volume | 14 |
| neither | 1/(−q), (−q) | yes | at the largest volume | 165, and d459 |
| neither | (−q), (−q) | yes | at the largest volume | 166 |
| mock | 1/(−q), 1/(−q) | no | none | 1 (d1151) |

d459 (1, −1, 3; −, +; 1/(−q), (−q)): the three-point fit gives 1.3625 against the largest volume 1.393402 with β = 3.8. For N = 301, 307, …, 361, log|f°| − Vol·N/2π − log N stays between −2.72 and −1.19 and oscillates (`zero.py`), as for the two classes of v159 §4.

The smallest fitted 2πc among the 892 functions with a saddle volume is 0.7915, so the two cases are far apart.

**What f° is in the other classes.** For a function that is unbounded on the radius at a root of odd order, f°(ζ) is not its radial limit. This is the case at q → 1 for the class "neither" (cell X there), and for two factors (−q), where the series diverges at ζ and f° is the regularised value. The observation is about f°. The radial statement (Observation M39 of v159) is claimed only where the census finds the function bounded on that radius; for the three classes of §2 with two factors 1/(−q) this is so at the roots of orders 1, 3, 5. For two factors 1/(−q) and a positive definite form the radial statement is proved at every root of odd order (Theorem 156 of v165).

---

## 2. The four classes without saddle volume

| class (a, b, c; s₁, s₂; F₁, F₂) | members (d, e) | census class | cells | exponent | β of the fits |
| --- | --- | --- | --- | --- | --- |
| 2, −1, 2; +, +; 1/(−q), 1/(−q) | d1151 (0, 0) | mock | QEQEQEQEEEEQQQEEEEE | 1/24 | 1.0 |
| | d1176 (0, 2), d1243 (2, 2), d1328 (4, 4) | R type | QRQRQQ | 1/24 | 1.6, 2.5, 4.5 |
| | d1201 (0, 4), d1268 (2, 4) | R type | QR | 1/24 | 2.5, 3.5 |
| 1, −1, 2; −, +; 1/(−q), 1/(−q) | d61, d81, d124, d147, d170 | R type | QRQQQ | 1/60 | 0.6 to 2.0 |
| | d101 (1, 4) | R type | QR | 1/60 | 0.9 |
| 1, 1, 2; +, +; 1/(−q), 1/(−q) | d259, d287, d316, d346, d376, d404 | R type | QRQQQ | 1/60 | 0.8 to 2.5 |
| 1, 1, 2; +, +; (−q), 1/(−q) | d262, d290, d319, d349, d379, d407 | R type | R | 1/240 | 0.5 to 2.5 |

- Every member of these four classes that is in the census is in the list: the property belongs to the class, as it must, since the saddle-point equations do not contain d, e.
- The cells are in the order of `report2.md` (sorted by h, then by the order m of the root e(h/m)); not every root was probed for every function. In the three classes with two factors 1/(−q), the cell is Q at every root of odd order that was probed (orders 1, 3, 5; also 7 for d1151) and R or E at every root of even order that was probed (−1, and order 4 for the class of d1151). So these functions are bounded at the roots of odd order, where f° has no exponential growth in N, and have their exponential terms at the roots of even order, where 1/(−q; q)_m has its poles. This is the pattern of d1151.
- The fourth class, with (−q)_m/(−q)_n, is different: its functions have the exponent 1/240 at q → 1 already (the only cell), so they are not bounded there and were not probed further.
- |c| ≤ 5·10⁻⁴ for 23 of the 24 and 2.9·10⁻³ for d376. The exponents β of the three-point fits are between 0.5 and 4.5 and are not reliable; for d1151 the four-point fit of v159 gives 1.004. The growth is a power of N.
- The census verdict R type means a rational exponent with a law that is not exact. In the class of d1151 the five other members have the same exponent 1/24 as d1151 and differ from it only in the linear terms.

**Not found:** none of the 24 series is a single fifth-order mock theta function (f₀, f₁, ψ₀, ψ₁, φ₀, φ₁, F₀, F₁ at q or −q) times ±q^k, k ≤ 3, plus a constant in {0, ±1, ±2} (30 coefficients; `zero.py`). The reduction test of `census2/` on these 24 is in v161: none is in the span.

---

## 3. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | "No saddle of non-zero volume" as a mark of the census classes mock and modular. | Of the 24 functions without saddle volume one is the mock candidate and 23 are of R type; no modular function of the census has this shape. | The property marks four families, not a census class. Whether their members are mock modular up to simpler pieces is not tested. |
   | (ii) | The 24 series as single fifth-order mock theta functions with a shift, a sign and a constant. | No match in 30 coefficients. | If they are related to the fifth-order functions, it is by combinations or with multipliers; this needs the reduction test. |

2. **The z-family as a guide (interpretation).** There the volume Vol(z) is positive on the unit circle except at z = 1, where the family contains Ramanujan's ψ₁ and ψ₀ (at z = q), and the exact formula becomes the classical transformation law. If the 24 + 4 classes of v159 and of this addendum are families of the same kind in two variables, the four classes here are their classical ends. The exponents 1/60 and 1/240 point to the Rogers–Ramanujan and fifth-order functions, 1/24 to an eta-type multiplier.

---

## 4. Open

1. A check of this addendum by the second instance.
2. The reduction test of `census2/reduce_shifted.py` on the functions of §2: made in v161; none of the 24 is in the span.
3. For the class of d1151: the relation between its six members is Corollary 32 of v161: they are combinations of d1151, d1243, the fifth-order f₀, f₁ and 1. What d1243 is, is open.
4. The open items of v159.
5. The behaviour of the 24 functions at the roots where they grow is in v166 to v171: the classes (1, 1, 2) and (1, −1, 2) are sums over the fifth-order functions f₀, f₁ with the weights (−q)_{j−1}, with proved exponent 1/60 and leading constants at every root of even order (v166 to v168, v170); the class with (−q)_m is 2φ/√5 times ψ₁ or ψ₀/q at q = 1 (v169) and has the exponent 1/240 at every root of odd order (v172); the class of d1151 has the exponent 1/24 at the roots of even order, with explicit constants (v171).

## Scripts

`psi_star/v160/classes.py` with `run_log.txt` and `classes.jsonl`; `psi_star/v160/zero.py` with `run_log_zero.txt`; `psi_star/v160/README.md`.
