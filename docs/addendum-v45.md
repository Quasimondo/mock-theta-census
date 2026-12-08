# Mock theta search: addendum v45 (the constants in closed form: the expansions at q = 1 and q = −1 to all orders, and the parity term of OE(n) seen directly)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: derive the two constants of v43 and v44 in closed form. Result: c₁ = √5/40 and κ = 17√3/216, as the first terms of two expansions whose coefficients are computed exactly to any order. With these coefficients the parity term of v44 is visible by plain subtraction: OE(n) minus the main term equals (−1)ⁿ·W(n) to 16 digits at n = 6000. One earlier number is corrected: the value of κ that v43 gave by extrapolation was wrong in the fifth digit; κ = 0.1363188… (§4). Scripts and output are in `psi_star/v45/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v45/check_v45.py`, own code; a spot check).
- (i) The first coefficients, fitted (degree 8, ε = 1/40 … 1/120) from 𝒪 and G(i) summed directly. G(i; e^{−ε}) is O(1) but its terms reach e^{π²/(20ε)}, so I summed it at 130 digits.
  - For 𝒪: −√5/40 and 69/3200 to 12 digits.
  - For G(i): κ = 17√3/216 to 10 digits and −4321/31104 to 7 digits.
- (ii) With my own exact OE(n) and the exact coefficients of §0 to order 8, (OE − M)/((−1)ⁿW) − 1 is 4.7·10⁻⁶, 1.5·10⁻⁹ and −2.7·10⁻⁹ at n = 800, 1600, 1601, the values of the run log. The 16-digit statement at n = 6000 needs the coefficients beyond order 8 to more digits than the log prints; I did not repeat it.

`formal.py` (the exact coefficients) and the divergence rates were read, not recomputed. v46 and v47 are readings of the literature and were not checked.

Labels: **derivation** (a formal computation without error bounds: Euler–Maclaurin for the Pochhammer symbol, sum replaced by integral, Laplace expansion at one saddle), **verified** (numerics, or exact arithmetic where stated), **literature**.

Notation of v43, v44: G(s; q) = Σ s^m q^{m(m+1)/2}/(q²;q²)_m, 𝒪(q) = G(1; q), OE(n) its coefficients; q = e^{−ε}; Cl₂ = Cl₂(π/3).

---

## 0. Summary

1. **The expansions (derivation; verified to 10⁻³⁰ and 10⁻²²).**

     𝒪(e^{−ε}) = √(2/√5)·e^{π²/(20ε)}·[ 1 − (√5/40)·ε + (69/3200)·ε² − (1669√5/384000)·ε³ + (155187/20480000)·ε⁴ − … ],
     G(i; e^{−ε}) = √(2/√3)·e^{i·Cl₂/(2ε)}·[ 1 − (17√3/216)·i·ε − (4321/31104)·ε² + (16874869√3/100776960)·i·ε³ + (25218124997/29023764480)·ε⁴ − … ].

   The coefficients alternate between rational numbers and rational multiples of √5, resp. of i√3. They are computed exactly to order 14 (`formal.py`; any order is possible).
2. **The two constants.** c₁ = √5/40 = 0.0559017 (v43 had a 5-digit match). κ = 17√3/216 = 0.1363188.
3. **The coefficients of 𝒪 (derivation; verified).** With α_j, β_j the coefficients of εʲ in the two brackets, A₀ = π²/20 and A = i·Cl₂/2:

     M(n) = √(2/√5)·Σ_j α_j·(A₀/n)^{(j+1)/2}·I_{j+1}(2√(A₀n)),
     W(n) = Re{ (1 + i)·√(2/√3)·Σ_j β_j·(A/n)^{(j+1)/2}·I_{j+1}(2√(An)) },
     OE(n) = M(n) + (−1)ⁿ·W(n) + (remainder).

   With 15 terms of each series the remainder is 5·10⁻¹⁷ of W at n = 6000 (and W is 5·10⁻¹⁴ of M there). log|remainder|/√n rises slowly, from 0.1 at n = 200 to 0.42 at n = 6000; this is the level expected from the roots of unity of order 3 and 4.
4. **Both series diverge factorially (verified from 14 coefficients).** α_{j+1}/α_j ≈ −0.2536·j and β_{j+1}/β_j ≈ −0.986·i·j. The second rate is 1/Cl₂ = 0.985: the Borel singularity of the series at the saddle e^{iCl₂/(2ε)} is the conjugate saddle, at distance i·Cl₂. The first rate is close to 10/(4π²) = 0.2533.
5. **Checks of the method.** For the Rogers–Ramanujan functions (A = 2) the same program gives a_k = (−1/60)^k/k! and (11/60)^k/k! exactly for k ≤ 6, as it must for q^{1/60} and q^{−11/60} times modular functions.

---

## 1. The formal expansion

Consider F_s(e^{−h}) = Σ_m s^m Q^{Am²/2 + Bm}/(Q;Q)_m with Q = e^{−h} and s a root of unity. Here A = ½, B = ¼, Q = q², h = 2ε.

*Step 1 (the summand).* With x = Q^m, u = log x:

  log[Q^{Am²/2+Bm}/(Q;Q)_m] = Φ(u)/h − ½·log(2π/h) + B·u − ½·log(1 − x) − h/24 − Σ_{k≥1} B_{2k}·h^{2k−1}·Li_{2−2k}(x)/(2k)!,

with Φ(u) = π²/6 − Li₂(e^u) − A·u²/2. This uses 1/(Q;Q)_m = (xQ;Q)∞/(Q;Q)∞, the Euler–Maclaurin expansion of log(x;Q)∞, and the modular transformation of (Q;Q)∞ (exact up to exponentially small terms).

*Step 2 (the sum).* Σ_m s^m(…) is replaced by ∫ dm = ∫ du/h, with s^m = e^{−λu/h}, λ = log s. The branch of log s is the Fourier mode of the Poisson summation; the dominant one is taken (λ = 0 for s = 1, λ = πi/2 for s = i).

*Step 3 (the saddle).* Φ′(u) − λ = 0 means 1 − X = s·X^A. For s = 1: X = (3 − √5)/2 (Jang's Q), Φ₀ = π²/10. For s = i: X = e^{−πi/3}, and Φ₀ − λu₀ = i·Cl₂. Divided by h = 2ε these are the exponents π²/(20ε) and i·Cl₂/(2ε).

*Step 4 (Laplace).* With D = −Φ″(u₀) = A + y, y = X/(1 − X), the leading constant is X^B/√(X + A(1 − X)), which is √(2/√5) and √(2/√3). All higher derivatives are polynomials in y, because dy/du = y(1 + y). The correction series 1 + a₁h + a₂h² + … comes from expanding the exponential of all non-Gaussian terms and integrating against e^{−Dt²/2}. The first coefficient in closed form:

  a₁ = [ −A³ + 12A²B² + y·(−2A³ + 12A²B + 3A² + 24AB² − 12AB − 3A) + y²·(3A² + 12AB − 6A + 12B² − 12B + 2) ] / (24·(A + y)³).

At A = ½, B = ¼: a₁ = −√5/80 at y = (√5 − 1)/2 and a₁ = −17√3·i/432 at y = e^{−2πi/3}. The coefficient of εᵏ is 2ᵏ·a_k.

What is not shown: that the saddle chosen in step 3 is the one that the integration contour passes, that the other Fourier modes are smaller, and error bounds. The leading term for s = 1 is Zagier's formula for Nahm sums, which Jang uses (**literature**); the higher terms can also be obtained by the methods of Zagier and of Garoufalidis–Zagier, with which I did not compare.

---

## 2. Numerical checks (`psi_star/v45/run_log.txt`)

Relative error of (leading term) × (series truncated after K terms), against the series summed directly:

| ε | 𝒪, K = 2 | 𝒪, K = 4 | 𝒪, K = 14 | G(i), K = 2 | G(i), K = 4 | G(i), K = 14 |
|---|---|---|---|---|---|---|
| 1/8 | 1.8·10⁻⁵ | 2.0·10⁻⁷ | 6.1·10⁻¹³ | 5.2·10⁻⁴ | 8.8·10⁻⁵ | 1.5·10⁻⁴ |
| 1/32 | 2.9·10⁻⁷ | 2.2·10⁻¹⁰ | 7.4·10⁻²² | 8.8·10⁻⁶ | 1.0·10⁻⁷ | 2.6·10⁻¹³ |
| 1/128 | 4.6·10⁻⁹ | 2.2·10⁻¹³ | 7.4·10⁻³¹ | 1.4·10⁻⁷ | 1.0·10⁻¹⁰ | 2.7·10⁻²² |

The errors fall like ε^{K+1} until the divergence of the series sets in (G(i) at ε = 1/8).

The coefficients, with K + 1 terms of M and 15 terms of W:

| n | OE/M₀ − 1 | OE/M₁ − 1 | OE/M₂ − 1 | OE/M₁₄ − 1 | (OE − M₁₄)/((−1)ⁿW) | remainder/W |
|---|---|---|---|---|---|---|
| 100 | 5.0·10⁻³ | 8.6·10⁻³ | 8.5·10⁻³ | 8.5·10⁻³ | 1.0294 | 2.9·10⁻² |
| 400 | −2.3·10⁻³ | −4.3·10⁻⁴ | −4.6·10⁻⁴ | −4.6·10⁻⁴ | 1.0000048 | 4.8·10⁻⁶ |
| 1600 | −9.5·10⁻⁴ | 6.0·10⁻⁶ | −2.1·10⁻⁷ | −1.6·10⁻⁷ | 1.0000000015 | 1.5·10⁻⁹ |
| 3200 | −6.8·10⁻⁴ | 3.2·10⁻⁶ | −1.7·10⁻⁸ | −1.4·10⁻¹¹ | 1.00000000001 | 5.1·10⁻¹² |
| 6000 | −5.0·10⁻⁴ | 1.7·10⁻⁶ | −6.7·10⁻⁹ | −5.4·10⁻¹⁴ | 1 + 5·10⁻¹⁷ | 4.9·10⁻¹⁷ |

Once the main term is taken with enough terms, OE/M − 1 stops improving exactly at the level W/M, and the difference is (−1)ⁿ·W(n). The method of v44 (differences of order 24) is no longer needed.

Exact checks (`formal.py`): a₁ from the program against the closed formula at both saddles; the Rogers–Ramanujan functions to order 6.

---

## 3. Remarks

- **Two number fields.** At q = 1 the saddle lies in ℚ(√5) (the golden ratio, as for the Rogers–Ramanujan functions). At q = −1 it lies in ℚ(√−3), the field of the figure-eight knot and of the tetrahedron volume. The same series 𝒪 carries both.
- **Resurgence.** The factorial growth of the β_j with rate 1/Cl₂ says that the two oscillating exponentials e^{±iCl₂/(2ε)} at q = −1 are each other's Borel singularities. This is the structure found for the ψ\*-family in v13 and v17.
- **The remainder.** After M and W the next contributions should come from the primitive third and fourth roots of unity. From v44 the radial exponent at third roots is π²/180, which gives e^{0.47√n}; the measured remainder (c ≈ 0.42 at n = 6000 and rising) is compatible. Not analysed further.

---

## 4. Correction to v43 and v44

v43 gave κ by extrapolation from three phase values at ε = 1/64, 1/128, 1/256, to five digits. The fifth digit was wrong, because the third phase value was wrong in the fifth digit: at ε = 1/256 the terms of the series reach 10⁵⁵, and the 60 digits of working precision used there were too few. With 140 digits the three values are −0.136253, −0.136302, −0.136315, and they converge to −17√3/216 = −0.136319 with differences that fall by the factor 4. The script and log of v43 are corrected (`psi_star/v43/j1_jang.py` now uses 140 digits), and the text of v43 has the closed form. v44 used the extrapolated value in W(n). Its script, log and table were regenerated with the closed form on 4 Dec 2026: the two-term prediction changes from the sixth digit on, and T/prediction − 1 by at most one unit in the second digit in the rows of its table. The independent check of v43 did not cover this row. (This paragraph was reworded on 4 Dec 2026 so that it no longer quotes the wrong values; they are in the git history.)

---

## 5. Open

1. **Proofs** (unchanged from v43, v44): the expansions in sectors with bounds, and the circle method. The formal expansion here says what the terms are; it proves nothing. The leading terms of both expansions are proved in v189, with error bounds in a sector (Lemma P189 and Corollary 49 there), and with them the leading parity term of OE(n) (Theorem 195). v190 proves both expansions to every order in a sector, from another integral, and its coefficients are the α_j, β_j computed here for j ≤ 20, exactly (Lemmas P192, P193 there); that the two recipes agree for all j is open.
2. **The next exponentials** in OE(n): the third and fourth roots of unity, by the same expansion with s a root of unity of higher order.
3. **The rate 0.2536 of the α_j**: which saddle or Fourier mode is the Borel singularity at distance about 4π²/10.

**Later remark (v48).** Items 2 and 3 are done in `docs/addendum-v48.md`, after the stress test of round 4: the expansions at every root of unity (the fourth roots come before the third), and the Borel singularity −2π²/5 is the second solution x = (3 + √5)/2 of the saddle equation, with Stokes constant 1/π. v48 also finds terms that this addendum does not have: dual terms at q = −1, with exponents ±i·Cl₂/2 − π²T.

---

## 6. Scripts (`psi_star/v45/`)

- `formal.py [order]`: the formal expansion in exact arithmetic over ℚ(√d); prints the coefficients at both saddles and runs the exact checks. No external modules.
- `t1_test.py [a b]`: the coefficients against the generating functions (ε = 1/4 … 1/128) and against exact OE(n) up to n = 6001; uses `../v44/o1_coeffs.py` for OE(n).
- `run_log.txt`: output of `python3 formal.py 8` followed by `python3 t1_test.py` (5 seconds). `README.md`.
