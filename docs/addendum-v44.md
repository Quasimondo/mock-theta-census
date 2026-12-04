# Mock theta search: addendum v44 (the number of odd-even partitions: a second term for Jang's formula and an oscillating parity term)

Session of 29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the follow-up proposed in v43: use the behaviour of 𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m at q = −1 to say more about its coefficients OE(n) than the leading term of Jang's theorem (arXiv:1703.01837). Result: a prediction with two parts, both confirmed against the exact numbers up to n = 6000. Nothing here is proved. Scripts and output are in `psi_star/v44/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v44/check_v44.py`, own code; a spot check). I computed OE(n) exactly by my own recursion; OE(0..19) and the 44-digit length of OE(6000) agree with the log. Using the constants of v43 as stated (κ = 0.13635 as measured there), at n = 400, 1600, 6000:
- OE/M − 1 = −4.3·10⁻⁴, 6.0·10⁻⁶ and 1.7·10⁻⁶;
- T/P − 1 = −5.2·10⁻⁵, 4.3·10⁻⁵ and 1.1·10⁻⁵ for the differences of order 24.

These are the values of §2. The derivation of §1 and the radial growth at other roots of unity were read, not recomputed.

Labels: **verified** (numerics against exact integers), **derivation** (a formal computation: a contour integral of an asymptotic expansion, without error bounds), **literature**.

Notation. OE(n) = coefficient of qⁿ in 𝒪(q). Cl₂ = Cl₂(π/3) = 1.0149416…; I_ν the modified Bessel function. Constants from v43:

  λ = √(2/√5), A₀ = π²/20, c₁ = √5/40 (verified to 5 digits);  α = √(2/√3), A = i·Cl₂/2, κ = 17√3/216 = 0.136319 (closed form of v45; in v43 it was measured to four digits).

---

## 0. Summary

1. **The main term with a second term (derivation; verified).**

     M(n) = λ·[ (A₀/n)^{1/2}·I₁(2√(A₀n)) − c₁·(A₀/n)·I₂(2√(A₀n)) ],  OE(n) = M(n)·(1 + O(1/n)).

   Its leading behaviour is Jang's formula e^{π√(n/5)}/(2√5·n^{3/4}). At n = 6000 Jang's leading term is off by 4·10⁻³, the first Bessel term by 5·10⁻⁴, and M(n) by 1.7·10⁻⁶.
2. **The parity term (derivation; verified).** The alternating part of OE(n) is (−1)ⁿ·W(n) with

     W(n) = Re{ (1 + i)·α·[ (A/n)^{1/2}·I₁(2√(An)) − i·κ·(A/n)·I₂(2√(An)) ] }.

   Its size is about n^{−3/4}·e^{√(Cl₂·n)}, and it oscillates in n like cos(√(Cl₂·n) + phase). So the difference between the counts for even and odd n is governed by the volume of the regular ideal tetrahedron.
3. **How it was tested.** W is far below the truncation error of M (W/M = 5·10⁻¹⁴ at n = 6000), so it cannot be seen by subtracting M. Differences of order 24 remove every smooth term and keep the alternating one: T(n) = Σ_j (−1)^j·C(24, j)·OE(n + j) agrees with (−1)ⁿ·Σ_j C(24, j)·W(n + j) to between 4·10⁻⁶ and 2·10⁻³ for n from 200 to 6000, with values from 10¹¹ to 10³⁷.
4. **Other roots of unity (verified, radial growth only).** At roots of unity of odd order k = 3, 5 the growth exponent of 𝒪 is consistent with π²/(20k²); at even order (2, 4, 6, 8, 10, 12) it tends to 0. So after q = 1, the point q = −1 gives the next largest contribution to OE(n), which is the term W.

---

## 1. The derivation

For a function with f(e^{−ε}) = C·e^{B/ε}·εʲ near ε = 0, the contribution of this singular point to the coefficient of qⁿ is

  (1/2πi)·∫ εʲ·e^{B/ε + nε} dε = (B/n)^{(j+1)/2}·I_{j+1}(2√(Bn)).

- **q = 1.** v43: 𝒪(e^{−ε}) = λ·e^{A₀/ε}·(1 − c₁ε + O(ε²)). This gives M(n). The leading term of I₁ gives λ·A₀^{1/4}·e^{2√(A₀n)}/(2√π·n^{3/4}) = e^{π√(n/5)}/(2√5·n^{3/4}), which is Jang's Theorem 1.1 (**literature**).
- **q = −1.** v43: 𝒪(−e^{−ε}) = ½·[(1 + i)·G(i; e^{−ε}) + (1 − i)·G(−i; e^{−ε})] with G(±i; e^{−ε}) = α·e^{±iCl₂/(2ε)}·(1 ∓ iκε + O(ε²)). For complex ε each of the two terms is exponentially large on one side of the real axis, although their sum is bounded on it. The two terms give complex conjugate contributions to the coefficient of qⁿ in 𝒪(−q), which is (−1)ⁿ·OE(n). Their sum is W(n). Since 2√(An) = (1 + i)·√(Cl₂·n), the size is e^{√(Cl₂·n)} and the phase rotates with √(Cl₂·n).

What is missing for a proof: the expansions of v43 hold on the radius only (and are numerical there); a proof needs them in a sector, with bounds on the rest of the circle. For q = 1 Jang avoids this with a Tauberian theorem, which gives the leading term only.

---

## 2. Numerical checks (`psi_star/v44/run_log.txt`)

OE(n) is computed exactly (integers) up to n = 6100; OE(6000) has 44 digits.

| n | OE/Jang − 1 | OE/(first Bessel term) − 1 | OE/M − 1 | W/M |
|---|---|---|---|---|
| 100 | −2.2·10⁻² | 5.0·10⁻³ | 8.6·10⁻³ | 8.3·10⁻³ |
| 101 | −4.0·10⁻² | −1.3·10⁻² | −9.4·10⁻³ | 9.6·10⁻³ |
| 400 | −1.6·10⁻² | −2.3·10⁻³ | −4.3·10⁻⁴ | −4.6·10⁻⁴ |
| 401 | −1.5·10⁻² | −1.4·10⁻³ | 4.8·10⁻⁴ | −4.6·10⁻⁴ |
| 1600 | −7.7·10⁻³ | −9.5·10⁻⁴ | 6.0·10⁻⁶ | −1.6·10⁻⁷ |
| 6000 | −4.0·10⁻³ | −5.0·10⁻⁴ | 1.7·10⁻⁶ | −5.4·10⁻¹⁴ |

For n = 100, 101, 400, 401 the remaining error of M has the size and the alternating sign of W: there the parity term is visible directly.

| n | T(n) | prediction, two terms of W | T/prediction − 1 |
|---|---|---|---|
| 200 | −2.51154701·10¹¹ | −2.51134388·10¹¹ | 8.1·10⁻⁵ |
| 400 | −4.70217452·10¹³ | −4.70241511·10¹³ | −5.1·10⁻⁵ |
| 800 | 5.44518884·10¹⁵ | 5.45493001·10¹⁵ | −1.8·10⁻³ |
| 1600 | −6.17348779·10²¹ | −6.17321521·10²¹ | 4.4·10⁻⁵ |
| 3200 | −1.39465812·10²⁸ | −1.39484684·10²⁸ | −1.35·10⁻⁴ |
| 6000 | −5.4381689·10³⁷ | −5.43810891·10³⁷ | 1.1·10⁻⁵ |

The one-term prediction (without κ) is off by 10⁻³ to 5·10⁻². The same differences applied to the two-term main term M, as an estimate of what the smooth part leaves, are below 2 in absolute value for all these n. The larger relative errors (n = 800, 3200) occur near zeros of the oscillation.

Radial growth, ε·log|𝒪(ζ·e^{−ε})| at ε = 1/128: 0.4930 at ζ = 1 (π²/20 = 0.4935); k² times the value is 0.51 at k = 3 and k = 5 (ζ = e(1/k)), still decreasing; the values at k = 2, 4, 6, 8, 10, 12 are between −0.004 and 0.003.

---

## 3. Open

1. **A proof**, which would need the expansions of v43 in sectors (Laplace's method for the state integrals of Proposition J, as in v19) and bounds away from q = ±1. With them the circle method would give OE(n) = M(n) + (−1)ⁿW(n) with all terms of both series.
2. **The constants** c₁ and κ in closed form, and the further terms.
3. **The next contributions**: from the fourth roots of unity and from the third roots of unity; their exponents off the radius were not measured.
4. Whether the parity term has a combinatorial meaning: 𝒪_e − 𝒪_o counts odd-even partitions of even n minus those of odd n.

---

**Later remark (v45, 29 Nov).** Items 2 and (in part) 1 of §3 are done in `docs/addendum-v45.md`: c₁ = √5/40 and κ = 17√3/216 = 0.1363188, with all further terms of both series in exact form. With them OE(n) − M(n) = (−1)ⁿ·W(n) holds to 16 digits at n = 6000 by plain subtraction.

**Correction (4 Dec 2026; the text corrected in place).** The first version of this addendum and of `o1_coeffs.py` used for κ the value extrapolated in v43, which was wrong in the fifth digit. The script now has the closed form, the log is regenerated, and the notation line, the table of the alternating part in §2 and the range quoted in §0 item 3 are those of the new log. Against the first version the two-term prediction changes from the sixth digit on, and T/prediction − 1 by at most one unit in the second digit in the rows of the table (at n = 5000, which sets the lower end of the range in §0 item 3, from 3.4·10⁻⁶ to 3.7·10⁻⁶); nothing else changes. The independent check at the top was made with the earlier value of κ, so two of its three figures for T/P − 1 differ from the table by one unit in the second digit. The earlier wording is in the git history of this file.

---

## 4. Scripts (`psi_star/v44/`)

- `o1_coeffs.py`: exact OE(n) to n = 6100; the main term; the differences of order 24 against the prediction (a few seconds).
- `r1_roots.py`: radial growth at roots of unity of order up to 12, 80 digits.
- `run_log.txt`: output of the two scripts in this order. `README.md`.
