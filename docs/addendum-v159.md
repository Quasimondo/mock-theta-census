# Mock theta search: addendum v159 (the functions of quantum type of the rank-2 census: an exact value at the roots of unity of odd order, and a volume rule. All 254 functions of sign-twist type grow like e^{Vol·N/2π} at e^{2πi/N}, with Vol the largest dilogarithm volume of the saddle-point equations of the sum; they form 24 classes with 17 volumes; the mock candidate d1151 has no saddle and no growth)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v158.md`. Task: the volume test for the 270 functions of quantum type of the rank-2 census, which `census2/results/final-analysis.md` (Claude Opus, 1 and 2 Dec) lists as the next step and which was not made.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v159/check_v159.py`, own code from the text; nothing from `rootval.py`, `saddles.py`, `survey.py`; 8.5 minutes). The selection from `census2/` (254 functions; the label confirms that the census stores b with 2b·mn in E) and the 24 classes of 6 to 16 members. The saddle volumes by my own elimination (sympy resultant, all roots, the Bloch–Wigner D): the largest volume of every class as in the table of §4, 17 distinct, the six classes whose largest volume is a saddle in one variable as listed, 2G for d2835, 3/2 and 2 times 0.942707, d900's 0.471354 in two variables, and no saddle of non-zero volume for d1151. **Lemma P155**: f°(ζ) as the finite sum in ball arithmetic against the double series at q = ζ summed over 12 periods (d429, d2613, d3711; N = 3, 5, 7). The proof was read ((ii): aN + d is even for N odd). **Observation M40**: one member of each class at N = 401, 801, 1601: 2πc within 2·10⁻⁵ of the largest volume (1.3·10⁻⁴ for the oscillating class 1.328182), β within 0.025 of 1 or ½, the same digits as the table of §4; d1151: 2πc = −6·10⁻⁵, β = 1.004; 40 further members chosen at random at N = 201, 401, 801: all within 3·10⁻³ except two of the oscillating class (1.319, 1.332 against 1.328182), none at a smaller volume of the list. **Observation M39** by direct summation in double precision (numpy), at 1 − ρ = 8, 4, 2, 1·10⁻⁴ with three Richardson steps: d2613 at e(1/3), e(1/5) to 4·10⁻⁹, 9·10⁻⁸; d429 to 1·10⁻⁶, 4·10⁻⁵ (unextrapolated 2·10⁻³ to 10⁻²). Slips of my own: `acb.exp_pi_i(arb)` gives infinite balls in this version of python-flint (the first run crashed); tolerances too strict for the 12-period sum and for roots found from double-precision coefficients.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in the proof of **Lemma P155**. Independent SymPy resultant saddles confirmed all 24 classes (17 distinct volumes, 6 edge classes, `2G`, Weeks `0.942707`, `3/2×`, `2×`, `d900`, `d1151` zero); **Lemma P155** verified via certified `acb_poly` Bluestein convolution vs direct `O(N²)` finite sums (`< 10⁻⁶⁵`) and 16-period direct series (`N = 3, 5, 7, 9`); **Observation M39** confirmed for `d1151, d429, d2613, d3711` (`≤ 6.46·10⁻⁴`) and `d900` in Arb (`≤ 1.49·10⁻³`); **Observation M40** confirmed in certified ball arithmetic for all 24 class representatives + `d1151` at `N = 401, 801, 1601` (`≤ 2.07·10⁻⁵` non-oscillating, `1.33·10⁻⁴` oscillating, `d2236` oscillation) and all 254 quantum-type functions at `N = 201, 401, 801` (`245/254 < 3·10⁻³`, `9` oscillating).

Labels: **proved** (a complete argument is written here), **verified** (numerically, no proof), **heuristic**, **from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 is not needed here. The sums of the rank-2 census (`census2/README.md`) are

    f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{E(m,n)} F₁(m) F₂(n),   E(m, n) = (a·m² + 2b·mn + c·n² + d·m + e·n)/2,

with s₁, s₂ = ±1, a ≡ d and c ≡ e mod 2 (so E is an integer), and each factor F one of 1/(−q; q)_k and (−q; q)_k ("sign-twist type"; the census also has 1/(q; q)_k and a coupling factor, not treated here). The ids d429, d900, … are those of `census2/cands2.json`. D is the Bloch–Wigner dilogarithm, D(z) = Im Li₂(z) + arg(1 − z)·log|z|. ε = +1 for a factor 1/(−q), ε = −1 for a factor (−q).

---

## 0. Summary

1. **Lemma P155 (proved; §1).** Let N be odd and ζ a primitive N-th root of unity. Then (−ζ; ζ)_{Nk+r} = 2^k·(−ζ; ζ)_r and ζ^{E(m,n)} depends only on m, n mod N. So for two factors 1/(−q) the double series converges absolutely at q = ζ, and its sum is

       f°(ζ) = g₁·g₂·Σ_{0≤r,s<N} s₁^r s₂^s ζ^{E(r,s)} F₁(r) F₂(s),        g = 1/(1 − s/2) for a factor 1/(−q).

   For a factor (−q) the sum over the periods is Σ_k (2s)^k, which diverges; f°(ζ) is defined by the same formula with g = 1/(1 − 2s).
2. **Observation M39 (verified here; proved, given Theorem 156 of v165 for two factors 1/(−q), and Theorem 179 of v177 for a factor (−q)_m with the sign −1 and a factor 1/(−q)_n, which together are this statement for the five functions named and for every sign-twist function of the census that is bounded at the roots of odd order; §2).** f°(ζ) is the radial limit of f at ζ: for d1151, d429, d2613, d3711 (two factors 1/(−q)) and for d900 (one factor (−q), the regularised value), at the roots of order 3, 5, 7, with relative differences between 4·10⁻⁹ and 7·10⁻⁴ after extrapolation. One value costs O(N²) operations: a second for N = 400, against 25 minutes for a probe of the census.
3. **Observation M40 (the volume rule; verified; §4).** For each of the 254 functions of quantum type with these factors,

       log|f°(e^{2πi/N})| = (Vol/2π)·N + β·log N + O(1)     (N odd, N → ∞),

   where Vol is the largest of the volumes |ε₁D(−x) + ε₂D(−y)| over the solutions of the saddle-point equations s₁x^a y^b = (1 + x)^{ε₁}, s₂x^b y^c = (1 + y)^{ε₂}, and of the volumes |D(−x)| of the equations in one variable with the other index at 0. β = 1 if the largest volume belongs to a saddle in two variables and β = ½ if it belongs to one in one variable. Checked for all 254 with N ≤ 801 (245 within 3·10⁻³ of the volume by a three-point fit, the other 9 oscillate around it), and to about 10⁻⁵ for one member of each class with N ≤ 1601.
4. **The classes (§4).** The volume does not depend on the linear terms d, e. The 254 functions fall into 24 classes (a, b, c, s₁, s₂, F₁, F₂) of 6 to 16 members with 17 distinct volumes between 0.791583 and 1.962738. Among them are the volume of the Weeks manifold 0.942707 (from memory), 3/2 and 2 times it, and 2G = 1.831931 (G Catalan's constant). The volumes are identified in v183: every saddle gives an element of the Bloch group of a number field; nine of the 17 are, up to a factor 1, 2 or 4, volumes of manifolds of the SnapPy census to 25 digits (1.962738 is twice the volume of the Meyerhoff manifold, 1.588647 that of m006(3,1), 0.791583 half that of m007(3,2)), and eight are not matched.
5. **The control.** d1151, the mock candidate, has the same shape (two factors 1/(−q)), but its saddle-point equations have no solution with non-zero volume, and f°(e^{2πi/N}) grows like N, with no exponential.

So the class "quantum type" of the rank-2 census consists, as far as it is of sign-twist type, of functions with the behaviour of ψ₁\* (bounded on every radius, exponential growth of the values along e^{2πi/N} with a hyperbolic volume as rate), and the 266 independent directions of `final-analysis.md` are members of 24 families whose members differ by the linear terms. What did not work is in §6.

---

## 1. The value at a root of odd order

**Lemma P155 (proved).** Let N be odd, ζ a primitive N-th root of unity, and a ≡ d, c ≡ e mod 2.

(i) (−ζ; ζ)_{Nk+r} = 2^k·(−ζ; ζ)_r for k ≥ 0, 0 ≤ r < N, and (−ζ; ζ)_r ≠ 0.

(ii) ζ^{E(m+N,n)} = ζ^{E(m,n+N)} = ζ^{E(m,n)}, and s^{Nk+r} = s^k·s^r for s = ±1.

(iii) If F₁ = 1/(−q)_m and F₂ = 1/(−q)_n, the series f(ζ) converges absolutely and equals f°(ζ) of §0.

*Proof.* (i) Π_{j=0}^{N−1} (X − ζ^j) = X^N − 1; at X = −1 this gives Π_j (1 + ζ^j) = 1 − (−1)^N = 2. The factors 1 + ζ^j are periodic in j, and none vanishes, because −1 is not an N-th root of unity. (ii) E(m + N, n) − E(m, n) = N·(2am + aN + 2bn + d)/2, and aN + d is even. (iii) By (i), (ii) the term at (Nk + r, Nl + s) is (s₁/2)^k (s₂/2)^l times the term at (r, s). ∎

For a factor (−q)_m the term at Nk + r is (2s₁)^k times the term at r, and the series diverges at ζ. f°(ζ) takes Σ_k (2s)^k = 1/(1 − 2s), the value of the geometric series by continuation (1/3 for s = −1, −1 for s = 1).

The lemma is a statement about the series at the point ζ. It does not say that f(ρζ) → f°(ζ) for ρ → 1: the double series is not a power series in ρ, and Abel's theorem does not apply to it. That is Observation M39, and for two factors 1/(−q) Theorem 156 of v165.

---

## 2. The radial limit

**Observation M39 (verified here; proved, given Theorem 156 of v165 for two factors 1/(−q), which also shows that such a function is bounded on every radius of odd order, and Theorem 179 of v177 for a factor (−q)_m with the sign −1 and a factor 1/(−q)_n).** For a function of the census with factors 1/(−q), (−q) that is bounded on the radius at a root ζ of odd order, lim_{ρ→1} f(ρζ) = f°(ζ).

Checked (`rootval.py`): f(ρζ) by direct summation at 1 − ρ = 8, 4, 2, 1·10⁻⁴, three Richardson steps, against f°(ζ).

| function | factors | ζ = e(1/3) | e(1/5) | e(2/5) | e(1/7) |
| --- | --- | --- | --- | --- | --- |
| d1151 | 1/(−q), 1/(−q) | 3·10⁻⁷ | 1·10⁻⁵ | 1·10⁻⁵ | 1·10⁻⁴ |
| d429 | 1/(−q), 1/(−q) | 1·10⁻⁶ | 4·10⁻⁵ | 3·10⁻⁵ | 3·10⁻⁴ |
| d2613 | 1/(−q), 1/(−q) | 4·10⁻⁹ | 9·10⁻⁸ | 3·10⁻⁷ | 8·10⁻⁷ |
| d3711 | 1/(−q), 1/(−q) | 3·10⁻⁶ | 1·10⁻⁴ | 8·10⁻⁵ | 7·10⁻⁴ |
| d900 | (−q), 1/(−q) | 8·10⁻⁶ | 3·10⁻⁵ | 2·10⁻⁵ | 4·10⁻⁶ |

(relative differences; for d900 the steps are 8, 4, 4, 1 times larger and the sums are in ball arithmetic). The differences are of the size of the extrapolation error: the corrections in 1 − ρ have large coefficients (the fits of stage D of the census give slopes of several hundred). For d900 the agreement confirms the regularised factor 1/3.

d1151 is in the list although it is not of quantum type: its exponential terms are at the roots of even order, and at the roots of odd order it is bounded (`final-analysis.md`).

---

## 3. The saddle-point equations (heuristic)

With x = ζ^r, y = ζ^s and ζ = e^{2πi/N}, Euler–Maclaurin gives (−ζ; ζ)_r ≈ exp((N/2πi)·(−Li₂(−x) − π²/12)), and ζ^{a r²/2} = exp((N/2πi)·a·(log x)²/2). So the term of f°(ζ) is exp((N/2πi)·V(x, y)) up to factors of order 1, with

    V = (a·L_x² + 2b·L_xL_y + c·L_y²)/2 + πi·(L_x if s₁ = −1) + πi·(L_y if s₂ = −1) + ε₁Li₂(−x) + ε₂Li₂(−y),     L = log.

The linear terms d, e contribute x^{d/2}y^{e/2}, of order 1. ∂V/∂L_x = ∂V/∂L_y = 0 modulo 2πi is

    s₁·x^a·y^b = (1 + x)^{ε₁},        s₂·x^b·y^c = (1 + y)^{ε₂},

and at a solution Im V = ε₁D(−x) + ε₂D(−y) up to multiples of π·log|x|, π·log|y| from the branches. The sums over r and s are not sums over a period of a periodic function (Lemma P155 (i): the summand at r + N is ½ or 2 times that at r), so the edges r = 0 and s = 0 contribute too: there one index is at 0 and the other has the saddle of the equation in one variable, s₁x^a = (1 + x)^{ε₁} or s₂y^c = (1 + y)^{ε₂}, with the volume |D(−x)|. A saddle in two variables gives a prefactor N (N² terms, width N^{1/2} in each variable), one in one variable N^{1/2}.

This says which numbers can occur as rates. It does not say which saddles contribute. `saddles.py` solves the equations (resultant, then all roots) and lists the volumes.

Examples. d429 (a, b, c = 1, −1, 3): y = x/(1 + x) and 2x³ + 4x² + 4x + 1 = 0. d2613 (3, −1, 1; s₁ = −1): y = x/(1 − x) and x³ − x² − x − 1 = 0. Both cubics have the discriminant −44, and both give 1.588647. d900 ((−q)_m/(−q)_n; 2, −1, 1; s₁ = −1): in two variables x³ − x − 1 = 0 with |−D(−x) + D(−y)| = 0.471354 (and D(−x) = 0.942707); in one variable x²(1 + x) = −1, that is x³ + x² + 1 = 0 (discriminant −31), with |D(−x)| = 0.791583.

---

## 4. The volume rule

**Observation M40 (verified).** The statement of §0 item 3.

Checked (`survey.py`), for all 254 functions of quantum type with factors 1/(−q), (−q) and no coupling factor (126 with two factors 1/(−q), 128 with (−q)_m/(−q)_n):

- **All 254, N = 201, 401, 801,** fit of log|f°| by cN + β log N + γ. For 245 functions 2πc is within 3·10⁻³ of the largest volume of the list of §3 (median deviation 6·10⁻⁵): 191 at a saddle in two variables, 54 at one in one variable (22 in m, 32 in n). β is within 0.2 of 1, respectively ½, for 243 of the 245.
- **The other 9** belong to two classes with the same largest volume 1.328182. Their three-point fits give 2πc between 1.308 and 1.339 and erratic β. For d2236, log|f°| − Vol·N/2π − log N stays between −3.15 and −2.85 for N = 301, 307, …, 361 and oscillates slowly: two terms interfere. For the class (3, −1, 3; −, +) with two factors 1/(−q), v184 identifies them: saddles of the volumes 1.328182 and 1.256523, whose terms differ by the factor e^{−0.0114·N} only (Observation M66 (c) there); the class of d2236, (2, 1, 3; −, +; (−q), 1/(−q)), is its mirror class in the sense of v182 and has the same saddle volumes (Lemma P177 (iii) of v183).
- **In no case is the rate a smaller volume of the list,** and in no case is it 0. The lists have 1 to 8 volumes.
- **One member of each class, N = 201, 401, 801, 1601** (fit from the last three):

| class (a, b, c; s₁, s₂; F₁, F₂) | members | example | largest volume | saddle | 2πc (fit) | β |
| --- | --- | --- | --- | --- | --- | --- |
| 3, 1, 1; −, +; 1/(−q), 1/(−q) | 8 | d2829 | 0.791583 | m | 0.791597 | 0.496 |
| 2, −1, 1; −, +; (−q), 1/(−q) | 6 | d900 | 0.791583 | m | 0.791596 | 0.497 |
| 3, −1, 1; −, +; (−q), 1/(−q) | 8 | d2619 | 0.846406 | m | 0.846394 | 0.503 |
| 1, 1, 3; +, +; 1/(−q), 1/(−q) | 8 | d681 | 0.942707 | n | 0.942705 | 0.501 |
| 3, 2, 3; −, +; 1/(−q), 1/(−q) | 16 | d4526 | 0.942707 | n | 0.942699 | 0.502 |
| 1, −1, 3; −, +; 1/(−q), 1/(−q) | 8 | d437 | 0.942707 | n | 0.942726 | 0.495 |
| 3, −1, 3; −, +; 1/(−q), 1/(−q) | 16 | d3768 | 1.328182 | m, n | 1.328049 | 1.025 |
| 2, 1, 3; −, +; (−q), 1/(−q) | 12 | d2075 | 1.328182 | m, n | 1.328224 | 0.992 |
| 2, −1, 3; −, +; (−q), 1/(−q) | 12 | d1666 | 1.362985 | m, n | 1.362966 | 1.005 |
| 3, 1, 3; −, +; 1/(−q), 1/(−q) | 16 | d4211 | 1.362985 | m, n | 1.362978 | 1.002 |
| 3, −1, 3; +, +; 1/(−q), 1/(−q) | 10 | d3711 | 1.414061 | m, n | 1.414055 | 1.002 |
| 1, −1, 3; −, +; (−q), 1/(−q) | 8 | d443 | 1.459020 | m, n | 1.459022 | 1.000 |
| 3, 1, 3; −, +; (−q), 1/(−q) | 16 | d4217 | 1.481811 | m, n | 1.481807 | 1.001 |
| 1, 1, 3; −, +; (−q), 1/(−q) | 8 | d700 | 1.533904 | m, n | 1.533896 | 1.002 |
| 3, −1, 1; −, +; 1/(−q), 1/(−q) | 8 | d2613 | 1.588647 | m, n | 1.588646 | 1.000 |
| 1, −1, 3; +, +; 1/(−q), 1/(−q) | 8 | d429 | 1.588647 | m, n | 1.588646 | 1.000 |
| 2, 1, 1; −, +; (−q), 1/(−q) | 6 | d1060 | 1.588647 | m, n | 1.588639 | 1.002 |
| 3, 2, 3; +, +; 1/(−q), 1/(−q) | 10 | d4516 | 1.700343 | m, n | 1.700344 | 1.000 |
| 2, 2, 3; −, +; (−q), 1/(−q) | 12 | d2329 | 1.738087 | m, n | 1.738071 | 1.004 |
| 3, 2, 3; −, +; (−q), 1/(−q) | 16 | d4532 | 1.828721 | m, n | 1.828714 | 1.002 |
| 3, 1, 1; −, +; (−q), 1/(−q) | 8 | d2835 | 1.831931 | m, n | 1.831922 | 1.003 |
| 1, 1, 3; −, +; 1/(−q), 1/(−q) | 8 | d694 | 1.885415 | m, n | 1.885397 | 1.005 |
| 3, −1, 3; −, +; (−q), 1/(−q) | 16 | d3728 | 1.948712 | m, n | 1.948691 | 1.006 |
| 3, 1, 3; +, +; 1/(−q), 1/(−q) | 10 | d4201 | 1.962738 | m, n | 1.962728 | 1.003 |

  The differences are between 6·10⁻⁷ and 2·10⁻⁵, and 1.3·10⁻⁴ for the oscillating class.
- **The control d1151** (2, −1, 2; +, +; 1/(−q), 1/(−q)): `saddles.py` finds no solution with non-zero volume in two variables or in one. The fit gives c = −1·10⁻⁵ and β = 1.004: f°(e^{2πi/N}) grows like N.

---

## 5. Numerics

| Script | What | Time |
| --- | --- | --- |
| `psi_star/v159/rootval.py` | f°(ζ) (ball arithmetic, precision 64 + 1.2N bits); Observation M39 for five functions at four roots | 1 minute |
| `psi_star/v159/saddles.py` | the saddle-point equations and their volumes | (module) |
| `psi_star/v159/survey.py` | Observation M40: all 254 functions, the 24 classes, the controls; writes `survey.jsonl` | 4 to 6 minutes with 2 workers |

The scripts read `census2/cands2.json` and `census2/results/report2.json` and change nothing in `census2/`.

---

## 6. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | The radial limit by direct sums at 1 − ρ = 4·10⁻³ and 2·10⁻³ with one extrapolation step. | Differences of 1 to 25 per cent from f°(ζ), growing with N. | The corrections in 1 − ρ have coefficients of several hundred. Steps down to 10⁻⁴ and three Richardson steps are needed. |
   | (ii) | The same in double precision for d900 (a factor (−q)). | Garbage below 1 − ρ = 2·10⁻⁴ (values of 10⁸ to 10⁶⁶). | The terms grow like 2^{m/N} before they decay, and q^{bmn} is as large as e^{(1−ρ)M²}. Ball arithmetic with a longer cut and more precision is needed. |
   | (iii) | For d900: the rate as the volume of the saddle in two variables, 0.471354, also with shifts by multiples of (π/2)·log\|x\|, (π/2)·log\|y\|. | The fitted rate is 0.79159; no such combination gives it. | The partial sums show where the growth sits: the column n = 0 alone, Σ_r (−1)^r ζ^{r²}(−ζ; ζ)_r, has the rate of the whole sum. It is the saddle in one variable at the edge n = 0, with β = ½. After this the edges were added to the list for every function. |
   | (iv) | A three-point fit for every function. | Fails for 9 functions of two classes (β between 0.1 and 2.8). | Two saddles of the same volume; the difference from Vol·N/2π + log N is bounded and oscillates. |

2. **The picture (interpretation).** The single sum ψ₁\*(q) = Σ (−1)ⁿq^{n(n+1)/2}(−q; q)_n is bounded on every radius and its values at e^{2πi/X}, X even, grow with the rate Cl₂(π/3)/2π (Theorems 13 to 15 of the z-family). The functions here do the same at odd N, with volumes of saddle-point equations in two variables. In the z-family the linear term is the Jacobi variable z, and the volume does not depend on its integer shifts. Here the volume does not depend on d, e. So the natural objects are the 24 two-variable families Σ z₁^m z₂^n s₁^m s₂^n q^{(am²+2bmn+cn²)/2} F₁(m)F₂(n), and the question is whether they have an exact formula by state integrals in two variables, as the z-family has in one.

3. **The volumes.** 0.942707 is, from memory, the volume of the Weeks manifold; here it is D(−x) at a root of x³ − x − 1 (discriminant −23). 1.414061 and 1.885415 are 3/2 and 2 times it. 1.831931 is 2G. 1.588647 belongs to the cubic field of discriminant −44, and 0.791583 to that of discriminant −31. The other eleven were not identified. No comparison with a census of hyperbolic manifolds was made.

4. **Why the largest volume.** The rule "the largest volume of the list" is an observation. A saddle-point analysis would have to show that this saddle is on the deformed contour. The control shows that the rule is not empty: d1151 has no saddle of non-zero volume. For the 126 functions with two factors 1/(−q) and odd quadratic coefficients, v184 derives the term of each saddle with its constant, for every numerator h of the root e(−h/p) and both parities of p, and finds every tested saddle of positive volume present (Observations M63 to M66 there); the contour argument is still missing.

5. **The roots of even order.** There 1/(−ζ; ζ)_m has poles for m ≥ N/2 and the series has no value at ζ. The functions of quantum type are bounded on these radii too (the census), by cancellation. Nothing here says anything about their values there.

---

## 7. Open

1. A check of this addendum by the second instance.
2. A proof of Observation M39 for a factor (−q), where f° is the regularised value. For two factors 1/(−q) it is Theorem 156 of v165 (dominated convergence along the radius).
3. A proof of the volume rule for one class, for example d2613 or d429 (the tribonacci polynomial).
4. Are the 24 classes families in the sense of the z-family: is there an exact formula with state integrals in two variables, and a law under the modular group? For 12 of the classes the behaviour of the values at −h/p is in v184: x → −1/x leads from the function to a pair of partner sums at the root e(p/2h), not back to the function.
5. The 16 functions of quantum type with factors 1/(q; q) (two of them with the coupling factor). The same test for the functions of the other classes of the census with factors 1/(−q), (−q) is made in v160 (Observation M41): the rule holds for all 916, and the 24 functions without a saddle of non-zero volume are four complete classes, among them that of d1151.
6. The values at the roots of even order: v179 and v180 (the radial limits), v184 (their growth along e(−h/p), with the same saddles as at odd order).
7. The identification of the 17 volumes with volumes of hyperbolic manifolds or orbifolds, and a search of the literature for double sums of this shape (none was made).

## Scripts

`psi_star/v159/rootval.py`, `saddles.py`, `survey.py` with `run_log_rootval.txt`, `run_log_survey.txt`, `survey.jsonl`; `psi_star/v159/README.md`.
