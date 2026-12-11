# Mock theta search: addendum v183 (the saddle volumes of v159 against hyperbolic 3-manifolds: every saddle of a sign-twist sum gives an element of the Bloch group of a number field; in the six fields with one complex place the volumes are 6, 12, 18 or 24 times |d|^{3/2}ζ_F(2)/(4π²)^{n−1}; 17 of the 101 volumes are, up to a factor 1, 2 or 4, volumes of manifolds of the SnapPy census to 25 digits, among them the three smallest closed manifolds: Weeks, Meyerhoff and m007(3,1); and the non-rational growth exponents 0.0024569 and 0.0017469 at odd order are the values of the Rogers dilogarithm at the real place of the fields whose complex place gives the volumes of the Weeks and of the Meyerhoff manifold)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v182.md`. Task: the volumes of the volume rule of v159 (Observation M40), against the hyperbolic 3-manifolds of the census.

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v183/check_v183.py`, own code from the text; nothing from `volumes.py`; six minutes; PARI through cypari2, mpmath, SnapPy). **Lemma P177** (ii): k_c(v_c) = π²/12 + L(−y_c) to 100 digits for c = 1, 2, 3; (iii): 24 pairs of mirror classes among the 93, each with the same set of non-zero volumes to 25 digits. **Observation M60**: for the 93 classes, the saddle solutions in two variables (the roots y of the resultant in x, then x from both equations, polished to 120 digits) and in one variable: 999 solutions, 101 pairs (field, non-zero volume) in 33 fields; the field of a solution as polredabs of the factor of the resultant in y after x = T − 3y that vanishes at x + 3y. One difference of counting: the 999 solutions lie in 37 fields; the four more (ℚ, ℚ(√5), ℚ(√2) and a quartic field of discriminant −400) carry only the volume 0, so "33 number fields" counts the fields with a non-zero volume. The largest volume of each of the 24 classes of quantum type: the 17 values of the table, each with the degree and discriminant of its field; the one-variable polynomials and their volumes as in the table. **Observation M61**: in the six fields with one complex place every volume is 6, 12, 18 or 24 times 𝔅(F) to 25 digits (ζ_F(2) from PARI's lfun). **Observation M62**: all 223,672 manifolds of the two orientable censuses against kV, k = 1, 2, 3, 4, 6, 8, 12: 17 volumes confirmed at 25 digits with ManifoldHP (58 distinct near misses within 3·10⁻⁶ discarded; the text has 57, a count that depends on the edge of the window); the first three manifolds of the closed census are m003(−3,1), m003(−2,3), m007(3,1); for 16 of the 17 the field of a tetrahedron shape (algdep, degree ≤ 10) of one of the two matched manifolds with the fewest tetrahedra contains the field of the saddle, not for m082(1,3), as stated. Which shape fields one sees depends on the triangulation: for 1.414061 the shapes of m009(4,1) do not show the cubic field of discriminant −23, those of m003(−3,4) do. The later remark 2 of §3 on m082(1,3) (commit 346916e) is checked in `check_v183b.py`: the saddle field K₁ = ℚ[x]/(x⁴ + x² − 2x + 1) (discriminant 272, subfield ℚ(i)) and the shape field K₂ = ℚ[x]/(x⁴ − x³ − 2x² − x + 1) (discriminant −1156, subfield ℚ(√17)) are D₄ quartics with the same Galois closure, ζ_{K₁}(2)/ζ_{ℚ(i)}(2) = ζ_{K₂}(2)/ζ_{ℚ(√17)}(2) = 0.784807005216512… to 32 digits, and vol(m082(1,3)) = 3𝔅(K₂) = 2·1.393402… to 25 digits. The proofs were read: P177 (i) in Λ²(F^×) ⊗ ℚ ((−x) ∧ x = 0, both equations give b·(x ∧ y) and b·(y ∧ x)), (ii) (c·v_c = log(1 + y_c)), (iii) (X = 1/x and [1/z] = −[z]). No gap; the remarks on Borel's theorem, Nahm's conjecture and the knot complements are marked as from memory or interpretation in the text, and I did not check them. Slips of my own: PARI's polroots returned about 38 correct digits where I had assumed 120, so my first residual test discarded every two-variable solution (now polished with mpmath); the same field was counted twice under different variable names (now substituted to x before polredabs); and SnapPy's `name()` of a closed census manifold omits the Dehn filling (now `str(M)`) (all three recorded in `docs/checking-pitfalls.md`).

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Lemma P177** (ii) **extended to `c = 1..5`** (`max err 6.05·10⁻¹²²`) and (iii) verified across all `24` mirror class pairs (`< 10⁻³⁰`); **Observation M60** independently recomputed via PARI resultants + 120-dps Newton polish (`999` solutions, `101` `(field, vol > 0)` pairs in `33` fields, `37` total including `4` zero-vol fields); **Observation M61** verified across all `6` one-complex-place fields (`10` volumes: `V/𝔅(F) ∈ {6, 12, 18, 24}` to `9.41·10⁻⁴⁹`); **Observation M62** independently scanned all `223,672` SnapPy census manifolds (`17/17` matches `< 10⁻²⁵`, `16/17` shape-field containment, `m082(1,3)` `D₄` pair `L`-function quotient difference `4.01·10⁻⁵¹`).

Labels: **proved** (a complete argument is written here), **verified** (numerically, no proof), **classical**, **literature** (looked up on 7 Dec 2026), **from memory**, **interpretation**.

Notation of v159. A class is (a, b, c; s₁, s₂; F₁, F₂) with ε = +1 for a factor 1/(−q) and ε = −1 for (−q). Its saddle-point equations are

    s₁x^a y^b = (1 + x)^{ε₁},     s₂x^b y^c = (1 + y)^{ε₂}        (two variables),          s·x^c = (1 + x)^ε        (one variable, the other index at 0),

and the volume of a solution is |ε₁D(−x) + ε₂D(−y)|, respectively |D(−x)|, with D the Bloch–Wigner dilogarithm. L(x) = Li₂(x) + ½·log|x|·log(1 − x) is the Rogers dilogarithm (for x < 1). For a number field F of degree n with discriminant d and one complex place put 𝔅(F) = |d|^{3/2}ζ_F(2)/(4π²)^{n−1}. Manifolds are named as in SnapPy (m003(−3,1) and so on).

---

## 0. Summary

1. **Lemma P177 (the saddles as elements of the Bloch group; proved; §1).** (i) For a solution (x, y) of the equations in two variables, ξ = ε₁[−x] + ε₂[−y] satisfies ε₁·(−x) ∧ (1 + x) + ε₂·(−y) ∧ (1 + y) = 0 in Λ²(F^×) ⊗ ℚ, F = ℚ(x, y); for a solution in one variable, (−x) ∧ (1 + x) = 0 there. So ξ is in the Bloch group of F, tensored with ℚ, and the volume is the value of the Bloch–Wigner function on it at a complex place of F. (ii) For a factor (−q) without a sign and the coefficient c, the growth exponent of v174 to v181 is k_c(v_c) = π²/12 + L(−y_c), with y_c the real root of y^c(1 + y) = 1; the volumes of the same one-variable saddle are |D(−y)| at the complex roots of the same polynomial. (iii) The mirror of v182 maps the solutions of a class to those of its mirror by x → 1/x and keeps ξ, so mirror classes have the same volumes.
2. **Observation M60 (the fields; verified, with exact factorisations; §2).** The 93 classes of sign-twist sums of the census have 999 saddle solutions, with 101 pairs (field, non-zero volume) in 33 number fields; four more fields (ℚ, ℚ(√5), ℚ(√2) and a quartic field of discriminant −400) carry only the volume 0, so that the solutions lie in 37 fields. The 17 largest volumes of the 24 classes of quantum type (v159) lie in 16 fields: ℚ(i), the cubic fields of discriminant −23, −31, −44, the quartic fields of discriminant −283 and 229, four quintic fields, a sextic field, three fields of degree 8 and two of degree 11 (table in §2).
3. **Observation M61 (the fields with one complex place; verified to 25 digits; §2).** In the six fields with one complex place, ℚ(i), ℚ(√−3) and those of discriminant −23, −31, −44, −283, every volume is 6, 12, 18 or 24 times 𝔅(F): 1.831931 = 6𝔅 = 2G; 1.014942 = 6𝔅; 0.791583 = 6𝔅; 0.471354, 0.942707, 1.414061, 1.885415 = 6, 12, 18, 24 times 𝔅 for the discriminant −23; 1.588647 = 6𝔅; 0.981369, 1.962738 = 12𝔅, 24𝔅 for −283.
4. **Observation M62 (manifolds of the census; verified to 25 digits; §3).** For 17 of the 101 volumes, V, 2V or 4V is the volume of a manifold of the SnapPy census (11,031 closed and 212,641 cusped manifolds), and in 16 of these cases the field of a tetrahedron shape of that manifold is or contains the field of the saddle. Among them:

   | volume of the saddle | field (discriminant) | census |
   | --- | --- | --- |
   | 0.942707 | cubic (−23) | the Weeks manifold m003(−3,1), the smallest closed manifold |
   | 0.981369 | quartic (−283) | the Meyerhoff manifold m003(−2,3), the second smallest |
   | 1.014942 | ℚ(√−3) | m007(3,1), the third smallest; 2V is the figure-eight knot complement m004 |
   | 1.414061 = (3/2)·0.942707 | cubic (−23) | m003(−3,4), m009(4,1) |
   | 1.588647 | cubic (−44) | m003(−5,4), m006(3,1) |
   | 1.831931 = 2G | ℚ(i) | m009(5,1), m006(1,3), m010(−2,3), … |
   | 1.885415 = 2·0.942707 | cubic (−23) | m007(5,1), m006(−1,3), … |
   | 1.962738 = 2·0.981369 | quartic (−283) | m006(2,3), m017(−1,3) |
   | 0.791583 | cubic (−31) | 2V: m007(3,2), m007(4,1) |
   | 1.459020, 1.738087, 1.729743, 1.693726 | quintic (4417, 7684, 2617, 1777) | 4V: v2517, t05443; 2V: m084, m085; 2V: m221(3,2); 2V: m189(−4,3) |

   Of the 17 largest volumes of v159, nine are matched in this way and eight are not (0.846406, 1.328182, 1.362985, 1.481811, 1.533904, 1.700343, 1.828721, 1.948712; fields with two to five complex places).
5. **The exponents at odd order and the volumes (§1, §4).** By Lemma P177 (ii) the three exponents of the functions with a factor (−q) without a sign belong to the three polynomials y^c(1 + y) − 1:

   | c | field | real root: exponent k_c(v_c)/(4π²) | complex roots: volume |
   | --- | --- | --- | --- |
   | 1 | ℚ(√5) | 1/240 (π²/60 = π²/12 + L(−1/φ)) | none (the field is totally real) |
   | 2 | cubic, discriminant −23 | 0.0024569 | 0.942707, the Weeks manifold |
   | 3 | quartic, discriminant −283 | 0.0017469 | 0.981369, the Meyerhoff manifold |

   So the two exponents that are not rational are the real companions of the two smallest volumes of closed hyperbolic 3-manifolds: the same element [−y] of the Bloch group, read at the real place by the Rogers dilogarithm and at the complex place by the Bloch–Wigner dilogarithm.

---

## 1. The saddles and the Bloch group

**Lemma P177 (proved).** The statements of §0 item 1.

*Proof.* (i) In Λ²(F^×) ⊗ ℚ the elements ±1 are trivial, so (−x) ∧ x = 0 and (−x) ∧ w = x ∧ w. By the first equation, ε₁·(−x) ∧ (1 + x) = (−x) ∧ (1 + x)^{ε₁} = x ∧ (s₁x^a y^b) = b·(x ∧ y). By the second, ε₂·(−y) ∧ (1 + y) = y ∧ (s₂x^b y^c) = b·(y ∧ x). The sum is 0. In one variable (−x) ∧ (1 + x)^ε = x ∧ (s·x^c) = 0. The Bloch group is the kernel of [z] → z ∧ (1 − z) modulo the five-term relations, and 1 − (−x) = 1 + x (**classical**; this is the remark of Nahm and Zagier for sums of this type, **from memory**).

(ii) k_c(V) = −cV²/2 + Li₂(−e^{−V}) + π²/12, and at the maximum e^{−v_c} = y_c with y_c^c(1 + y_c) = 1, so c·v_c = log(1 + y_c) and −c·v_c²/2 = ½·log(y_c)·log(1 + y_c). Hence k_c(v_c) = Li₂(−y_c) + ½·log(y_c)·log(1 + y_c) + π²/12 = L(−y_c) + π²/12. The one-variable saddle equation of this factor is s·x^c = (1 + x)^{−1} with s = +1, the same polynomial.

(iii) Let the variable x have the factor 1/(−q), the coefficient α and the sign σ: σx^α y^b = 1 + x. Its mirror has (−q), α − 1 and the coupling −b: σX^{α−1}y^{−b}(1 + X) = 1. With X = 1/x this is σx^{−α}y^{−b}(1 + x) = 1, the same equation. The equation of the other variable has x^b, and in the mirror X^{−b}: the same. In ξ the term [−x] with ε = +1 becomes −[−1/x], and [1/z] = −[z] in the Bloch group. ∎

*Remark.* By Borel's theorem the Bloch–Wigner values of the Bloch group of a field with one complex place are rational multiples of one number, which is a rational multiple of |d|^{1/2}ζ_F(2)/π^{2n−2} (**literature**, as stated by Zagier; **from memory**). Observation M61 is this with the multiples 6, 12, 18, 24 of 𝔅(F). For fields with r₂ > 1 complex places the values at the different places are independent in general, which fits the fact that there the volumes of one class are several unrelated numbers.

---

## 2. The fields

**Observations M60, M61 (verified).** The statements of §0 items 2 and 3.

`volumes.py`, parts 1 and 2. The solutions are computed to 120 digits from the resultant of the two equations. The field of a solution is found exactly: θ = x + 3y is a root of one irreducible factor of the resultant of the two equations after x = T − 3y, and this factor (reduced by PARI's `polredabs`) defines the field. ζ_F(2) is PARI's `lfun`.

The largest volume of each class of quantum type:

| volume | classes of v159 | saddle | field | degree, complex places, discriminant | census |
| --- | --- | --- | --- | --- | --- |
| 0.791583 | (3, 1, 1; −, +), (2, −1, 1; −, +; (−q), ·) | one variable | x³ + x − 1 | 3, 1, −31 | 2V: m007(3,2), m007(4,1) |
| 0.846406 | (3, −1, 1; −, +; (−q), ·) | one variable | x⁴ − x + 1 | 4, 2, 229 | no match |
| 0.942707 | (1, 1, 3; +, +), (3, 2, 3; −, +), (1, −1, 3; −, +) | one variable | x³ − x² + 1 | 3, 1, −23 | m003(−3,1) |
| 1.328182 | (3, −1, 3; −, +), (2, 1, 3; −, +; (−q), ·) | two | x⁸ − x⁶ − x⁵ + 2x⁴ + x³ + x² + 1 | 8, 4, 16573601 | no match |
| 1.362985 | (2, −1, 3; −, +; (−q), ·), (3, 1, 3; −, +) | two | x⁸ − x⁵ + 2x⁴ + x + 1 | 8, 4, 16243264 | no match |
| 1.414061 | (3, −1, 3; +, +) | two | x⁶ − x⁵ + 2x⁴ − 2x³ + 2x² − 2x + 1 | 6, 3, −10051 | m003(−3,4), m009(4,1) |
| 1.459020 | (1, −1, 3; −, +; (−q), ·) | two | x⁵ − 2x⁴ + 2x³ − x² − 1 | 5, 2, 4417 | 4V: v2517, t05443 |
| 1.481811 | (3, 1, 3; −, +; (−q), ·) | two | x¹¹ − x⁶ − 2x⁵ − x⁴ + x³ + 3x² + 3x + 1 | 11, 5, −288477009179 | no match |
| 1.533904 | (1, 1, 3; −, +; (−q), ·) | two | x⁵ − x⁴ + x³ − x² + 2x − 1 | 5, 2, 2665 | no match |
| 1.588647 | (3, −1, 1; −, +), (1, −1, 3; +, +), (2, 1, 1; −, +; (−q), ·) | two | x³ − x² + x + 1 | 3, 1, −44 | m003(−5,4), m006(3,1) |
| 1.700343 | (3, 2, 3; +, +) | two | x⁵ − x − 1 | 5, 2, 2869 | no match |
| 1.738087 | (2, 2, 3; −, +; (−q), ·) | two | x⁵ − x³ − x² − 1 | 5, 2, 7684 | 2V: m084, m085, o9_00000, o9_00001 |
| 1.828721 | (3, 2, 3; −, +; (−q), ·) | two | x⁸ − 2x⁶ − x⁵ + x⁴ + x³ + 1 | 8, 4, 10625093 | no match |
| 1.831931 | (3, 1, 1; −, +; (−q), ·) | two | x² + 1 | 2, 1, −4 | m009(5,1), m006(1,3), m010(−2,3), m011(1,3) |
| 1.885415 | (1, 1, 3; −, +) | two | x³ − x² + 1 | 3, 1, −23 | m007(5,1), m006(−1,3), m016(−3,2), m017(−3,2) |
| 1.948712 | (3, −1, 3; −, +; (−q), ·) | two | x¹¹ − x⁸ − x⁷ + x³ + 3x² + 3x + 1 | 11, 5, −361954584407 | no match |
| 1.962738 | (3, 1, 3; +, +) | two | x⁴ − x − 1 | 4, 1, −283 | m006(2,3), m017(−1,3) |

Classes without a second entry have two factors 1/(−q). For 1.414061 the sextic field contains the cubic field of discriminant −23, and the value is 18𝔅 of that field.

The polynomials in one variable (part 3), with all their volumes:

| factor, sign, c | polynomial | discriminant | volumes |
| --- | --- | --- | --- |
| (−q), +, 1, 2, 3 | y² + y − 1, y³ + y² − 1, y⁴ + y³ − 1 | 5, −23, −283 | none, 0.942707, 0.981369 |
| (−q), −, 1, 2, 3 | x² + x + 1, x³ + x² + 1, x⁴ + x³ + 1 | −3, −31, 229 | 1.014942, 0.791583, 0.594841 and 0.846406 |
| 1/(−q), +, 2, 3 | x² − x − 1, x³ − x − 1 | 5, −23 | none, 0.942707 |
| 1/(−q), −, 2, 3 | x² + x + 1, x³ + x + 1 | −3, −31 | 1.014942, 0.791583 |

So x^n = x + 1 gives the golden ratio (n = 2), the field of the Weeks manifold (n = 3, the plastic number) and that of the Meyerhoff manifold (n = 4), and for n = 5 the field of discriminant 2869 of the class (3, 2, 3; +, +).

ζ_F(2) for the six fields with one complex place: 1.506703010 (ℚ(i)), 1.285190955 (ℚ(√−3)), 1.191303238 (−31), 1.110001006 (−23), 1.413892910 (−44), 1.056940575 (−283); the ten quotients V/𝔅(F) are integers to 25 digits.

---

## 3. The census of manifolds

**Observation M62 (verified).** The statement of §0 item 4.

`volumes.py`, part 4. The volumes of all manifolds of SnapPy's `OrientableClosedCensus` (11,031; volumes 0.9427 to 6.4535) and `OrientableCuspedCensus` (212,641; to 10.1494) are compared with kV for k = 1, 2, 3, 4, 6, 8, 12 and each of the 101 volumes V, first within 3·10⁻⁶ in double precision, then to 25 digits with SnapPy's high precision (`ManifoldHP`) against V at 120 digits. 57 coincidences within 3·10⁻⁶ (58 in the independent check; the count depends on the edge of the window) fail at 25 digits and are discarded; 17 volumes are left with a match. For each of them the shapes of the tetrahedra of the first matched manifold are recognised as algebraic numbers (60 digits, PARI's `algdep`, degree ≤ 10), and their fields are compared with the field of the saddle.

| V | field of the saddle | k | manifolds with the volume kV | field of a shape |
| --- | --- | --- | --- | --- |
| 1.831931 | ℚ(i) | 1 | m009(5,1), m006(1,3), m009(−5,1), m010(−2,3) | the same |
| 1.014942 | ℚ(√−3) | 1 | m007(3,1) | the same |
| 0.791583 | cubic, −31 | 2 | m007(3,2), m007(4,1) | the same |
| 0.471354 | cubic, −23 | 2 | m003(−3,1) | sextic, contains it |
| 0.942707 | cubic, −23 | 1 | m003(−3,1) | sextic, contains it |
| 1.414061 | cubic, −23 | 1 | m003(−3,4), m009(4,1) | sextic, contains it |
| 1.885415 | cubic, −23 | 1 | m007(5,1), m006(−1,3), m016(−3,2), m017(−3,2) | the same |
| 1.588647 | cubic, −44 | 1 | m003(−5,4), m006(3,1) | sextic, contains it |
| 0.981369 | quartic, −283 | 1 | m003(−2,3) | degree 8, contains it |
| 1.962738 | quartic, −283 | 1 | m006(2,3), m017(−1,3) | the same |
| 1.393402 | quartic, 272 | 2 | m082(1,3) | quartic of discriminant −1156 and a field of degree 8: another field, with the same Galois closure (remark 2) |
| 1.156318 | quartic, 117 | 2 | m022(2,3), m038(−5,1), m023(−5,1) | degree 8, contains it |
| 1.729743 | quintic, 2617 | 2 | m221(3,2), m220(−3,2) | the same |
| 1.459020 | quintic, 4417 | 4 | v2517, t05443 | the same |
| 1.738087 | quintic, 7684 | 2 | m085, m084, o9_00000, o9_00001 | the same |
| 1.693726 | quintic, 1777 | 2 | m189(−4,3) | the same |
| 1.414061 | sextic, −10051 | 1 | m003(−3,4), m009(4,1) | the same |

The first three manifolds of the closed census are m003(−3,1), m003(−2,3) and m007(3,1), with the volumes 0.942707, 0.981369, 1.014942. They are the Weeks manifold, the Meyerhoff manifold and the manifold called Vol3, the three smallest closed orientable hyperbolic 3-manifolds; the Weeks manifold is the smallest (Gabai, Meyerhoff and Milley), its volume is 3·23^{3/2}ζ_k(2)/(4π⁴) = 12𝔅(k) for the cubic field k of discriminant −23 generated by a root of x³ − x + 1, and all three are arithmetic (**literature**).

*Remarks.* 1. **What a match means.** A volume equal to 25 digits together with the same field is strong evidence that ξ, or a multiple of it, is the Bloch invariant of the manifold; it is not a proof, and no geometric reason for the manifold is given here (**interpretation**). For the arithmetic fields the match is forced once the multiple of 𝔅(F) is known: the volumes of the arithmetic manifolds of a field are rational multiples of 𝔅(F).

2. **The case m082(1,3): two fields with one L-function.** Its volume is 2·1.393402 to 25 digits, but the shapes of its triangulation generate a quartic field K₂ of discriminant −1156 = −2²·17² (one complex place, quadratic subfield ℚ(√17)) and a field of degree 8, and the field K₁ of the saddle (discriminant 272 = 2⁴·17, two complex places, quadratic subfield ℚ(i)) is not contained in them. This is not a numerical accident: K₁ and K₂ both have the Galois group D₄ and the same Galois closure of degree 8, so ζ_{K₁}/ζ_{ℚ(i)} and ζ_{K₂}/ζ_{ℚ(√17)} are the same Artin L-function (**classical** for such pairs of fields; the two quotients at s = 2 agree to 30 digits, 0.784807005…). The volume of m082(1,3) is 3𝔅(K₂), so the manifold is of the arithmetic size of K₂, and the saddle element of K₁ has the values ±1.393402 at the two complex places of K₁, each half of that volume. That the two regulators are rational multiples of each other is what Borel's theorem suggests for the part of the Bloch groups that belongs to this L-function (**interpretation**; not proved here).

3. **The eight volumes without a match** belong to fields with two to five complex places. They may be volumes of manifolds outside the census (the closed census ends at 6.45, and only the multiples up to 12 were tried), of orbifolds, or of no manifold at all.

---

## 4. Remarks

1. **The exponents and the volumes.** The functions of the census that grow at odd order because of a factor (−q) without a sign have the exponent k_c(v_c)/(4π²) (v174, v176, v177, v181), and the functions of quantum type have values at e(1/N) that grow like e^{Vol·N/2π} (v159). Lemma P177 (ii) says that for c = 2 and c = 3 the first number and one of the second kind come from one element of the Bloch group of one field: 4π²·0.0024569 = π²/12 + L(−y₂) and 0.942707 = |D(−y)| for the real and the complex roots of y³ + y² = 1; 4π²·0.0017469 = π²/12 + L(−y₃) and 0.981369 for y⁴ + y³ = 1. For c = 1 the field is ℚ(√5), there is no complex place, the element is torsion, and the exponent is the rational 1/240 of the fifth-order functions. This is the pattern of Nahm's conjecture (modular behaviour when the element is torsion), seen here in the non-modular cases (**interpretation**).

2. **The mirror.** By Lemma P177 (iii) a class and its mirror have the same volumes (checked for 24 pairs of classes). For example the class of d1152 (two factors (−q), form (2, −1, 2)) has the volume 1.414061 = (3/2)·Vol(Weeks) of its mirror class (3, −1, 3; +, +). For d1152 itself this volume is not a growth rate at the roots of even order, where the function has a finite limit; what it means for d1152 is open.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the field of a solution by PARI's `algdep` on x + 3y, degree by degree up to 18 | for fields of degree above 12 it returned polynomials with huge coefficients or took minutes | the field is now found exactly, as a factor of a resultant |
| `algdep` of degree 1 for a complex number | PARI error (domain) | start at the degree where it applies; not needed in the final script |
| a census match within 3·10⁻⁶ in double precision | 57 candidates fail at 25 digits (the cusped census has 2·10⁴ manifolds per unit of volume) | every match is confirmed at 25 digits |
| the invariant trace field of a manifold from SnapPy | needs Sage, which is not installed | the fields of the tetrahedron shapes are used instead; they contain the invariant trace field, so "contains the field of the saddle" is weaker than equality of invariant trace fields |
| installing SnapPy with pip at the start | refused by the permission check of the session | SnapPy and cypari were already installed; nothing was installed |

---

## 5. Open

1. A check of this addendum by the second instance.
2. Are the elements ξ Bloch invariants of the matched manifolds, and is there a geometric reason (a triangulation whose gluing equations are the saddle equations)? For Nahm sums of knot complements this is the known mechanism (**from memory**).
3. The eight unmatched volumes; the invariant trace fields (with Sage). For m082(1,3): a proof that the saddle element of K₁ and the Bloch invariant of the manifold in K₂ correspond.
4. The volumes at the roots of odd order versus even order for the mirror pairs. The relation between the limits at the roots of even and of odd order is the subject of v184: for the 126 functions with two factors 1/(−q) the two kinds of values have the same saddles (x ↔ 1/x) and the same volumes as growth rates along e(−h/p); the volume of the Weeks manifold is the rate of 32 of them.

## Scripts

`psi_star/v183/volumes.py` with `run_log.txt` (1 minute; mpmath, cypari, snappy; reads `census2/cands2.json`, writes nothing); `psi_star/v183/README.md`.
