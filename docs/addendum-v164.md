# Mock theta search: addendum v164 (Theorem 154 near q = −1: the term (q; q²)∞·σ grows like e^{π²/24t} and the remainder cancels it completely; what is left grows like t^{−1/2}e^{π²/60t} and is, numerically, (3 + √5) times the fifth-order mock theta function f₀; this is where the exponent 1/60 of the census comes from)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v163.md`. Task: open item 5 of v163, in the form proposed by ChatGPT's note (v163, Remark 5 (c)): how do the two terms of Theorem 154 behave near q = −1, and why does the census find the exponent 1/60 there?

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v163/check_v163_164.py`, own code; nothing from `minus1.py`; ball arithmetic; one minute). d259 at q = −e^{−t} from its double sum, not from Theorem 154; σ from its definition; (q; q²)∞ through Euler's pentagonal series (as a product it converges only like e^{−tj}, which my first version did not allow for). The table of §1 at t = 0.0125, 0.0065, 0.003 to the printed digits, and Theorem 154 at q = −e^{−t} to below 10⁻⁶⁰ relative. **Observation M42** from t = 0.0065, 0.003 and 0.002 (smaller than in the addendum): exponents 0.16453 (X), 0.16449 (f₀) against π²/60 = 0.16449, and 0.41127 for the product form against π²/24; X < 0; X/f₀ = 5.3355, 5.2804, 5.2653, extrapolated quadratically to 5.23617 against 3 + √5 = 5.23607.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated. **Observation M42** verified in certified Arb ball arithmetic at `q = −e^{−t}` (`t = 0.0125, 0.0065, 0.003`), confirming Theorem 154 against the direct double sum to `< 10⁻⁵⁵` relative, cancellation from `10⁵⁹` to `10²⁵`, fitted exponents `0.16463` (`π²/60`) and `0.41136` (`π²/24`), and quadratic extrapolation `X/f₀ → 5.23698` vs `3 + √5 = 5.23607`.

Labels: **verified** (numerically, no proof), **interpretation**, **from memory**.

Notation of v163. X(q) := 𝔉_B(1, 0) = d259 = Σ q^{(m²+2mn+2n²+m)/2}/((−q)_m(−q)_n) = (q; q²)∞·σ − 2·Rem, Rem = Σ_{n≥1} (−1)^n q^{n²}Q_n/(q²; q²)_n. f₀ = Σ q^{n²}/(−q)_n is the fifth-order mock theta function. q = −e^{−t}, t → 0⁺.

---

## 0. Summary

**Observation M42 (verified here; proved in part: the exponent π²/60 in (c) and the limit (d) are Corollary 34 of v167; (a), (b) and the power of t in (c) are numerical; §1).** At q = −e^{−t}:

(a) σ(q) → −2, and (q; q²)∞·σ ≈ e^{π²/(24t)} in absolute value (fitted exponent 0.41130 against π²/24 = 0.41123).

(b) 2·Rem/((q; q²)∞·σ) → 1: the remainder cancels the first term. At t = 0.003 the two terms are of size 10⁵⁹ and their difference X is of size 10²⁵.

(c) X = d259 grows like t^{−1/2}·e^{π²/(60t)} (fitted exponent 0.16456 against π²/60 = 0.16449, power of t −0.47), and is negative for all t tested.

(d) X/f₀ → 3 + √5 = 5.2361 (extrapolated value 5.2363), where f₀ has the exponent π²/60 and the power t^{−1/2} (fit: 0.16449 and −0.500).

So near q = −1 the function d259 is, to leading order, a constant times the fifth-order f₀, and the exponent 1/60 that the census finds for the class at q = −1 is that of f₀ (from memory: the Rogers–Ramanujan exponent, through the mock theta conjectures). The product form of Theorem 154 hides this: its two terms are each larger by the factor e^{(π²/24 − π²/60)/t} = e^{π²/(40t)}.

**Why (interpretation).** By the first formula of Theorem 154, X = Σ_n q^{n²}·σ_{n+1}/(−q)_n. This is the series of f₀ with the extra factor σ_{n+1}, which varies slowly where the terms are large. The product form writes σ_{n+1} = (−1)^n(σ − 2Q_n)/(q)_n and separates σ from Q_n; near q = −1 the factor (q)_n is exponentially small for the relevant n, so σ − 2Q_n is a small difference of two numbers of size 2.

---

## 1. Numerics

`psi_star/v164/minus1.py` (real ball arithmetic, 600 + 3/t bits). X from its double sum, σ from σ = 1 + Σ (−1)^n q^{n+1}(q)_n, the product and Rem from their definitions; the identity of Theorem 154 holds in every row to the working precision.

| t | X = d259 | σ | (q; q²)∞ | 2·Rem | X/((q; q²)∞σ) | X/f₀ |
| --- | --- | --- | --- | --- | --- | --- |
| 0.4 | −5.567 | −1.354 | 2.749 | 1.845 | 1.5 | 8.086 |
| 0.1 | −94.85 | −3.057 | 60.84 | −91.11 | 0.51 | 7.037 |
| 0.05 | −711.1 | −2.429 | 3724 | −8336 | 7.9·10⁻² | 6.470 |
| 0.025 | −2.436·10⁴ | −2.173 | 1.391·10⁷ | −3.020·10⁷ | 8.1·10⁻⁴ | 5.744 |
| 0.0125 | −2.353·10⁷ | −2.080 | 1.939·10¹⁴ | −4.032·10¹⁴ | 5.8·10⁻⁸ | 5.441 |
| 0.0065 | −6.033·10¹² | −2.040 | 2.994·10²⁷ | −6.109·10²⁷ | 9.9·10⁻¹⁶ | 5.336 |
| 0.0045 | −5.527·10¹⁷ | −2.028 | 4.875·10³⁹ | −9.886·10³⁹ | 5.6·10⁻²³ | 5.304 |
| 0.003 | −5.838·10²⁵ | −2.018 | 3.405·10⁵⁹ | −6.872·10⁵⁹ | 8.5·10⁻³⁵ | 5.280 |

- Fits of log|·| by c/t + b·log t + a from the last three values of t: X: c = 0.16456, b = −0.472; (q; q²)∞σ: c = 0.41130, b = 0.028; f₀: c = 0.16449, b = −0.500.
- The slopes of log|X| against 1/t between neighbouring t fall from 0.545 to 0.1663.
- X/f₀ extrapolated to t = 0: 5.2341 (linear in t, last two values), 5.2363 (quadratic, last three). 3 + √5 = 5.23607.
- σ(−1) = −2 exactly: in σ = 1 + Σ (−1)^n q^{n+1}(q)_n only the terms n = 0, 1 are non-zero at q = −1.

---

## 2. Remarks

1. **The constant.** 3 + √5 = 2φ² with φ the golden ratio is a guess from four digits. The heuristic of §0 predicts a constant: the value of the factor σ_{n+1} at the saddle point of the series of f₀, where q^n tends to a number of the golden-ratio field. Numerically X = 2(f₀ − f₁)·(1 + O(t)) and f₁/f₀ → −φ, which gives 2(1 + φ) = 2φ² (Observation M43 of v165). Corollary 33 of v166 derives X/f₀ = 2 − 2f₁/f₀ + O(t), and Theorem 159 of v167 proves f₁/f₀ → −φ; so the constant is proved (Corollary 34 of v167).

2. **The census exponent.** With the normalisation of the census, an exponent κ at a root of order m means growth e^{4π²κ/(m²t)}; for m = 2 and κ = 1/60 this is e^{π²/(60t)}, as found here.

3. **What this does not show.** It is one function, d259, on one radius. The other members of the class and of the class (1, −1, 2) were not computed; by the same heuristic they should behave like combinations of f₀ and f₁.

4. **What did not work:** nothing was tried that failed.

---

## 3. Open

1. A check of this addendum by the second instance.
2. A proof of (c), (d). Theorem 158 of v166 gives d259 = −2Σ_{j≤J}(−q)_{j−1}Φ(−2j) + O(t^{⌈J/2⌉−2}e^{π²/(60t)}) with a complete proof, and Corollary 33 there gives (d) from the asymptotics of f₀ and f₁ at q = −1, which are Theorem 159 of v167. The power t^{−1/2} in (c) is not proved (the bounds of v167 are t^{1/2} and t^{−2}).
3. An exact identity behind (d): for the class (1, −1, 2) there is one (Theorem 157 of v166, a convergent sum over Φ(e + 2j)); for d259 and its class the corresponding series diverges and is an expansion at q = −1 only.
4. The other members of the two classes: covered by Theorem 158 of v166 for e ≥ 0.

## Scripts

`psi_star/v164/minus1.py` with `run_log.txt`; `psi_star/v164/README.md`.
