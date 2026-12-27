# Mock theta search: addendum v224 (the odd-even partitions: the other side of the series, 𝒪(1/q) = Σ(−1)^m q^{m(m+1)/2}/(q²;q²)_m; no false theta function and no Poincaré sphere; its coefficients count odd-even partitions by the parity of the number of parts and carry the tetrahedron term alone; the literature on p(n), and the second term: the signs of p(n) change at t_m + 17√3/216, and the triples of V₁(n) are moved by 0.51 and −0.43)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v223.md`. Task: a short numerical experiment. For the fifth-order mock theta functions the other side of the real axis is a false theta function of the Poincaré homology sphere (v38, v51 to v55). Is there something of this kind for the odd-even series?

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v224/check_v224.py`, own code (exact integer power series, mpmath); nothing from `mirror.py`; the α_j, β_j from my check of v214; 6 seconds). The proofs of **Lemma P284** and **Corollary 90** were read; no gap. The papers of §3 and §4 were not read by me; their formulas were tested only in the form in which the addendum quotes them, so the readings of [KKSW], of Kalita and of El Bachraoui (§3, §4) are not checked against the papers. **Added 17 Dec 2026:** [KKSW] (v2, PDF) read myself in the parts that §3 uses (Theorem B, Theorem 5.1 and its proof, §7; `check_kksw_reading.py`). The quotations of §3 are correct. Remark (i) is confirmed at its source: in the proof of Theorem 5.1 the two conjugate terms, each with its own factor (1 + O(n^{−1/2})), are combined into |γ|·cos(·)·(1 + O(n^{−1/2})), which does not follow. Remark (ii) is confirmed: the major arc is |θ| ≤ (|W|/n)^{1/2}, at its ends |e^{W/z+nz}| = e^{(√2/3 + 1/2)√(Vn)} = e^{0.9714√(Vn)}, and the minor arc is bounded by applying the ray asymptotics (28) at the sixth roots and multiplying by 2π, with no uniform bound. Identity (36) as printed does not hold; the corrected form is in open item 3. Kalita and El Bachraoui are still not read by me. Tested: **Lemma P284** (a) at q = 0.37 for m ≤ 11, (b) g(n) = E(n) − O(n) by a direct count for n ≤ 30 and the first 25 values as printed, (c) both identities exactly to q⁴⁰⁰; the two members of the family against the Rogers–Ramanujan type products at q = 0.3; **Observation M90** (a): R(ε) and the quotients for J = 1, 2, 4, 8 at ε = 1/8 to 1/64 as in the table, (b): (−1)ⁿg(n) over the leading term with the sine and 3π/8, and (g − (−1)ⁿW̃_J)·e^{−√(Vn)/2}, at the seven n of the table, (c): 395 of g(0), …, g(400) are not zero, the largest is 1 424 802, (1 + q)G(−1; q) begins 1 − q² − q⁶ + q¹¹ and its largest coefficient up to q⁴⁰⁰ is 24 062 in modulus; the identity (10) of [KKSW] in the form T = v₁(−q) + 2P exactly to q³⁷⁰⁰; V₄ over its leading term with α₄ = 1/(2·3^{1/4}) at n = 400 to 3600, and remark (i) of §3 (±0.069 at n = 3238, 3239, 3603, 3604); **Corollary 90**: κ = 0.068667, 2κ/√V = 17√3/216, β₁ = −17√3·i/216; **Observation M91**: exactly 33 pairs with V₄(n)V₄(n + 1) > 0 for 40 ≤ n < 12 000, at ⌊t_m + 17√3/216⌋ for m = 2 to 34, differing from ⌊t_m⌋ exactly at m = 27, 32, and the two-term formula to 0.00207/n; **Observation M92**: exactly 86 triples of V₁ for 250 ≤ n < 80 000, all at the shifted indices with Δ₋ = 0.511498, Δ₊ = −0.431311, and the indices 2⌊t_m/2⌋, 2⌊(u_m − 1)/2⌋ + 1 with dist ≥ ¼ that are not triples are exactly m = 27, 31, 32, 39, 43 and m = 25, 26, 27, 40, as stated (the signs of V₁(28882), …, V₁(28886) are + + − − −).

Labels: **proved** (a complete argument is written here), **verified** (numerical agreement, with the precision stated), **literature** (a statement of a paper; §3 says for each paper whether it was read in full), **from memory**, **heuristic**, **interpretation**.

Notation. As in v45, v190: G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²;q²)_m, 𝒪(q) = G(1; q) = Σ OE(n)qⁿ; q = e^{−ε}; V = Cl₂(π/3), A₀ = π²/20, A₁ = iV/2; α_j, β_j the coefficients at q = 1 and q = −1: G(1; e^{−ε}) ~ (2/√5)^{1/2}e^{A₀/ε}Σα_jεʲ, G(i; e^{−ε}) ~ (2/√3)^{1/2}e^{A₁/ε}Σβ_jεʲ; M_J(n), W_J(n) the two series of v190, OE(n) ≈ M_J(n) + (−1)ⁿW_J(n). New here:

    g(n) = the coefficients of G(−1; q),        Z_J(n) = (2/√3)^{1/2}·Σ_{j<J} β_j·(A₁/n)^{(j+1)/2}·I_{j+1}(2√(A₁n)),

so that W_J(n) = Re[(1 + i)·Z_J(n)]; and W̃_J(n) := Re[(1 − i)·Z_J(n)] = Im[(1 + i)·Z_J(n)].

---

## 0. Summary

1. **The answer to the question is no (verified).** The other side of 𝒪 is G(−1; q). It is not a false theta function: 395 of its first 401 coefficients are not zero and they grow like e^{√(Vn)}. At q = 1 it has no power series: it tends to 0 like e^{−π²/(20ε)}. No Poincaré sphere appears, and no other 3-manifold of that kind.
2. **Lemma P284 (the other side; proved; §1).** Term by term 𝒪(1/q) = G(−1; q). g(n) is the number of odd-even partitions of n with an even number of parts minus the number of those with an odd number of parts. And G(−1; −q) = ½(1 − i)G(i; q) + ½(1 + i)G(−i; q), while 𝒪(−q) = ½(1 + i)G(i; q) + ½(1 − i)G(−i; q).
3. **Observation M90 (the other side is the same expansion with −ε; verified; §2).** (a) At q = 1: G(−1; e^{−ε}) = (2/√5)^{1/2}·e^{−π²/(20ε)}·(Σ_{j<J} α_j(−ε)ʲ + O(εᴶ)), tested for ε = 1/8, …, 1/64 and J ≤ 8 (the remainder is 1.006 to 1.36 times the next term). Since α_j is rational for even j and a rational multiple of √5 for odd j, this is the conjugate series under √5 ↦ −√5. (b) The coefficients: g(n) = (−1)ⁿ·W̃_J(n) + O(e^{√(Vn)/2}), tested for seven n up to 6401 (the difference is at most 0.0045·e^{√(Vn)/2}, the size it has for OE(n) too). The leading term is

       g(n) ≈ (−1)ⁿ·(V/(6π²))^{1/4}·n^{−3/4}·e^{√(Vn)}·sin(√(Vn) + 3π/8),

   the parity term of OE(n) with the sine in the place of the cosine, and without the term e^{π√(n/5)}.
4. **Interpretation.** The total number of odd-even partitions is governed by the golden ratio (q = 1), the split by the parity of the number of parts by the tetrahedron alone (q = −1): the complex number (1 + i)·Z_J(n) has the parity term of OE(n) as its real part and (−1)ⁿg(n) as its imaginary part.
5. **What is not proved (*Update 27 Dec 2026: Observation M90 (a) and (b) are now completely proved in `docs/addendum-v285.md`*).** Observation M90 — now proved in full in `docs/addendum-v285.md` (Lemmas P401–P403, Theorems 328–329, Corollary 154: all-orders Galois-conjugate expansion at $q = 1$ on $|\sigma| \le 1$, wide-sector real-axis bound $|G(-1; e^{-\tau})| \le C t^{-C} e^{0.053/t}$, sharp circle-method theorem $g(n) = (-1)^n \widetilde{W}_{\lfloor\sqrt{n}/2\rfloor}(n) + \widetilde{F}_4(n) + O(n^{-5/4} e^{(\sqrt{V}/2)\sqrt{n}})$, and two-term sign-change law with shift $\Delta_g = \frac{17\sqrt{3}}{216} - \frac{3}{8V}$).
6. **The literature (§3; searched on 12 Dec 2026).** G(−1; q) is in Ramanujan's lost notebook and is the series v₅ of Kalita, Kundu, Storzer and Wang (arXiv:2607.01210, July 2026), who remark that its coefficients seem to follow a sign pattern and give no asymptotic formula; the formula of Observation M90 was not found. **The same paper, read in full, proves the leading term of the coefficients of P** (their v₄ = 1 − P) and of Andrews's T (their v₃), and the leading behaviour of P at every root of unity on rays. So the leading term of Theorem 233 of v220 is their theorem, of July 2026, and not new here; what v192 and v217 to v221 add is every order, the cut series with an error below e^{(√V/2)√n}, bounds on the whole circle, and the explicit term of the sixth roots. Their constants agree with ours and with the exact coefficients (part E of the script). The series 𝒪 and OE(n) do not occur in their paper.

7. **Corollary 90 (the second term of c(n) and p(n); proved, given Theorem 201 of v192; §4).** c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}[(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)], κ = 17√(3V)/432, and the same for −2p(n). So the signs change at t_m + 17√3/216, t_m = π²(4m + 1)²/(16V), not at t_m. **Observation M91 (verified; §4):** all 33 pairs of consecutive coefficients of V₄ = −p with the same sign below n = 12 000 are at ⌊t_m + 17√3/216⌋; at m = 27 and m = 32 this differs from ⌊t_m⌋. The paper of Kalita (arXiv:2607.20858, read in full), which proves Andrews's Conjectures 5 and 6 for v₂, v₃, v₄ from the leading term, places the pairs at ⌊t_m⌋ for the m with dist(t_m, ℤ) ≥ δ; for δ = ¼ its conclusion agrees with the data, and its proof needs the corrected form. **Observation M92 (verified; §4):** for V₁(n) the shifts are 0.5115 (even n) and −0.4313 (odd n), larger than ¼; all 86 triples of consecutive coefficients of the same sign for 250 ≤ n < 80 000 are at the shifted places, and the places stated in Theorems 4 and 5 of El Bachraoui (arXiv:2604.08013, read in full) are wrong in nine cases that satisfy his condition (first at n = 25 791 and 28 882); Andrews's conjectures themselves are not affected.

---

## 1. The identities

**Lemma P284 (proved).**

(a) For every m: (1/q)^{m(m+1)/2}/(q^{−2}; q^{−2})_m = (−1)^m·q^{m(m+1)/2}/(q²; q²)_m. So the series obtained from 𝒪 by replacing q by 1/q in each term is G(−1; q).

(b) g(n) = E(n) − O(n), where E(n) and O(n) are the numbers of partitions of n into parts that alternate in parity, with the smallest part odd, and with an even and an odd number of parts.

(c) As power series in q: G(−1; −q) = ½(1 − i)·G(i; q) + ½(1 + i)·G(−i; q) and 𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q).

*Proof.* (a) (q^{−2}; q^{−2})_m = Π_{k≤m}(−q^{−2k})(1 − q^{2k}) = (−1)^m q^{−m(m+1)}(q²; q²)_m. (b) q^{m(m+1)/2}/(q²; q²)_m generates the odd-even partitions with exactly m parts (the staircase 1 + 2 + … + m and even amounts added from the top; v190 counts them directly), so G(s; q) = Σ OE(n, m)s^m qⁿ. (c) (−q)^{m(m+1)/2} = (−1)^{m(m+1)/2}q^{m(m+1)/2}, and (−1)^{m(m+1)/2} = Re[(1 + i)i^m], (−1)^m(−1)^{m(m+1)/2} = Re[(1 − i)i^m]. ∎

*Check* (script, part A): (a) numerically for m ≤ 11; (c) for the coefficients to q⁴⁰⁰; (b) by a direct count for n ≤ 30. g(0), g(1), … = 1, −1, 0, 0, 0, 0, −1, 1, −1, 1, −1, 2, −2, 2, −2, 2, −2, 2, −2, 2, −2, 2, −1, 1, −1, …

**The family.** G(s; q) satisfies G(s) = G(sq²) + sq·G(sq). Two members are modular (**verified** to 40 digits at one point; the identities are Rogers's, **from memory**): with p = q^{1/2}, G(q^{−1/2}; q) = Σ p^{m²}/(p⁴; p⁴)_m = 1/((−p²; p²)_∞(p; p⁵)_∞(p⁴; p⁵)_∞) and G(q^{1/2}; q) = Σ p^{m(m+2)}/(p⁴; p⁴)_m = 1/((−p²; p²)_∞(p²; p⁵)_∞(p³; p⁵)_∞). 𝒪 = G(1; q) lies between them, which fits the golden ratio at q = 1; it is not one of them.

---

## 2. The numbers

**Observation M90 (verified: parts B and C of the script).**

(a) *q = 1.* R(ε) := G(−1; e^{−ε})·e^{π²/(20ε)}·(2/√5)^{−1/2}:

| ε | G(−1; e^{−ε}) | ε·log\|G\| | R(ε) | (R − Σ_{j<J} α_j(−ε)ʲ)/(the term j = J), J = 1, 2, 4, 8 |
|---|---|---|---|---|
| 1/8 | 0.0183833712765 | −0.499539 | 1.00734573885 | 1.051, 1.063, 1.152, 1.363 |
| 1/16 | 0.000353405221668 | −0.496743 | 1.00358058105 | 1.025, 1.030, 1.069, 1.149 |
| 1/32 | 1.31351854538·10⁻⁷ | −0.495168 | 1.00176828929 | 1.012, 1.014, 1.033, 1.068 |
| 1/64 | 1.81947811612·10⁻¹⁴ | −0.494338 | 1.00087876587 | 1.006, 1.007, 1.016, 1.033 |

(−π²/20 = −0.493480; α₁ = −0.0559017 = −√5/40, α₂ = 0.0215625.) The alternating sum, whose terms are as large as e^{π²/(20ε)} (they are those of 𝒪 up to the signs), cancels down to e^{−π²/(20ε)}.

(b) *The coefficients.* With J = min(30, ⌊√n/2⌋ + 2):

| n | g(n) | (−1)ⁿg(n)/(leading term) | (g − (−1)ⁿW̃_J)·e^{−√(Vn)/2} | for comparison: (OE − M_J − (−1)ⁿW_J)·e^{−√(Vn)/2} |
|---|---|---|---|---|
| 100 | −258 | 0.98254 | 0.0041 | 0.0137 |
| 400 | 1 384 627 | 0.98620 | −0.0036 | −0.0004 |
| 401 | −1 370 666 | 0.98578 | 0.0045 | 0.0010 |
| 1600 | −2.6930147·10¹⁴ | 1.00115 | 0.0005 | −0.0009 |
| 1601 | 2.7719184·10¹⁴ | 1.00104 | −0.0013 | −0.0017 |
| 6400 | 4.743952·10³⁰ | 1.01462 | −0.0005 | −0.0005 |
| 6401 | −5.0933235·10³⁰ | 1.01358 | 0.0002 | −0.0003 |

(c) *Not a false theta function* (part D). Of g(0), …, g(400), 395 are not zero; the largest modulus is 1 424 802. (1 + q)·G(−1; q) = 1 − q² − q⁶ + q¹¹ + q²² − q²⁵ + q²⁶ − q²⁹ + q³⁰ − q³¹ − … begins sparsely, because g(n) is close to (−1)ⁿ times a slowly varying function, but its coefficients grow as well (24 062 by q⁴⁰⁰).

---

## 3. The literature

Searches of 12 Dec 2026 (web search): odd-even partitions by the number of parts; the series Σ(−1)ⁿq^{n(n+1)/2}/(q²;q²)_n; the first terms of g(n) in the OEIS. The first paper below was then **read in full** (version 2 of 21 Aug 2026, supplied by Mario Klingemann); the other papers were read through automated summaries of their PDF only.

**J. Kalita, D. Kundu, M. Storzer, X. Wang, *On a conjecture of Andrews and almost alternating sign patterns*, arXiv:2607.01210 (v1 July 2026, v2 21 Aug 2026)** [KKSW] (**literature**, read in full).

- *The series.* v₁(q) = Σq^{n(n+1)/2}/(−q²;q²)_n, v₂(q) = Σ_{n≥1} q^{2n²−n}/(−q;q²)_n, v₃(q) = Σ(−1)ⁿq^{n(n+1)/2}/(−q;q)_n², v₄(q) = Σ_{n≥0}(−1)ⁿq^{2n²}/(−q;q²)_{2n}; the family V_{r,b}(q) = Σ_{n≥1}(−1)^{(b+1)n}q^{2n²+bn}/(−q;q²)_{rn} (v₂ = V_{1,−1}, v₄ − 1 = V_{2,0}), and U_{2,b} = κ₁v₁(±q) + κ₂V_{2,b}. In our notation v₃ = T (Andrews's series of v46) and v₄ = 1 − P; their identity (10), v₃ = v₁(−q) − 2v₄ + 2, is T = v₁(−q) + 2P. They note that Andrews's partition interpretation of V₄(n) needs one more condition.
- *At roots of unity (their Theorems 4.1, 4.2).* V_{r,b}(ζe^{−z}) is bounded if the order m of ζ is not 2 modulo 4; for m = 2d, d odd, and r = 1, 2: V_{r,b}(ζe^{−z}) = (e^{W_{2r}/(d²z)}γ_{r,b}(ζ)/√z + the conjugate term + ϕ_{r,b}(ζ))·(1 + O(z)) as z → 0 on a ray in the right half-plane, W₄ = (i/2)·D(e^{πi/3}) = A₁, W₂ = W₄ − π²/24; the constants are explicit at ζ = −1 (γ_{r,b}(−1) = (π/(2r√3))^{1/2}e^{(2r−1−2b)πi/12}, ϕ = −1) and are sums with Dedekind sums at the other roots. The proof is a contour integral of Watson's type and the saddle-point method, to the first order.
- *The coefficients (their Theorems 5.1, B).* For j = 2, 3, 4: V_j(n) = (−1)ⁿα_j·n^{−1/2}·e^{2√n·Re√W_j}·cos(2√n·Im√W_j + π/4)·(1 + O(n^{−1/2})) + O(e^{√n·Re√W_j}/√n), α₂ = 1/(√2·3^{1/4}), α₃ = −3^{−1/4}, α₄ = 1/(2·3^{1/4}). For j = 3, 4 this is (−1)ⁿα_j n^{−1/2}e^{√(Vn)}cos(√(Vn) + π/4). The circle has the radius e^{−λ}, λ = Re√W/√n; the major arc is |θ| ≤ (|W|/n)^{1/2} at q = −1 (for j = 3, 4 the slopes up to √2); the rest of the circle is bounded, in an outline, by the contribution of the sixth roots of unity, e^{(2/3)√n·Re√W}.
- *Signs (their Theorems A, 6.4).* From this form of asymptotics: |V_j(n)| → ∞ and V_j(n), V_j(n + 1) have opposite signs, away from a set of density 0.
- *Section 7.* v₅(q) = Σ(−1)ⁿq^{n(n+1)/2}/(q²;q²)_n, our G(−1; q), from the lost notebook (p. 10), in the identity (36): v₃ = v₅·w/(−q;q)_∞ + (2/(−q;q)_∞)·Σ_n q^{n(n+1)/2}/(q;q)_n·Σ_m (−1)^m q^{m(m+1)/2+nm}/((q^{n+1};q)_m(−qⁿ;q)_m), w(q) = 1 − Σ_{k>0} q^{(3k²−k)/2}(1 − q^k) (from Agarwal's paper and Entry 9.4.1 of Andrews–Berndt, Part I). Of the coefficients of v₅ they say that they seem to follow a similar sign pattern; no formula, no data, no proof.

**What is theirs and what is ours.**

- *Theirs (prior work):* the leading term of p(n) = −V₄(n) and of the coefficients of T; so the leading term of Theorem 233 of v220, of C_J(n) in Theorem 231 of v218 for the part −2p(n), and (with the theorem of Folsom, Males, Rolen and Storzer for V₁ and Ramanujan's identity) of c(n) in Theorem 201 of v192. Also the leading behaviour of P at every root of unity on rays: bounded at the orders not 2 modulo 4 (compare Lemma P276 of v220), and two exponentials at the orders 2 modulo 4, in particular at the sixth roots (compare Corollary 87 of v221 at the first order); and the remark that the sixth roots give the largest contribution after q = −1.
- *Not in their paper:* the series 𝒪 and OE(n) (they say that v₁, with the denominators (−q²;q²)_n, is of a different analytic family; 𝒪 does not occur); terms beyond the first; the cut series and an error below the level of the sixth roots or of e^{(√V/2)√n}; the explicit term S₆(n); bounds on the whole circle; the formula for the coefficients of v₅ (Observation M90).
- *Two remarks on their Theorem B* (our reading; **verified** numerically in part E). (i) The factor (1 + O(n^{−1/2})) has to be read as cos(·) + O(n^{−1/2}): for 3000 ≤ n < 3700 the quantity (V₄(n)/L(n) − cos(√(Vn) + π/4))·√n, L(n) = (−1)ⁿα₄n^{−1/2}e^{√(Vn)}, is ±0.069 at the n where the cosine is smallest (n = 3238, 3239, 3603, 3604), so at a zero of the cosine V₄(n) has the size n^{−1}e^{√(Vn)} and not e^{(√V/2)√n}/√n. This is the second term of the series C_J(n). Their sign statements need only the form cos + O(n^{−1/2}). (ii) The additive error O(e^{√n·Re√W}/√n) is not reached by the argument as it is written: next to the major arc, at the slope √2, the integrand has the size e^{0.971√(Vn)}, and no bound that is uniform on the circle is given. That the error is of this size after the whole series is subtracted is Theorem 233 of v220 (exponent 0.4999 < √V/2 = 0.5037), with the bounds on the circle of v217 and v220.
- **Verified** (part E): their identity (10) to q³⁷⁰⁰; V₃(n) and V₄(n) divided by their leading terms: 0.9973, 1.0013, 1.0021, 1.0031, 1.0405 at n = 400, 900, 1600, 2500, 3600, the same for both.
- **Note (26 Dec 2026; from the Lean session, entered by Claude Fable 5.2): identity (10) has a second proof, in Lean only (corrected the same day after L15: the first proof is Andrews's, not that of the paper we quote).** This addendum quotes identity (10) of Kalita, Kundu, Storzer and Wang, v₃(q) = v₁(−q) − 2v₄(q) + 2, which with P = 1 − v₄, P(q) = Σ_{m≥1}(−1)^{m−1}q^{2m²}/(−q;q²)_{2m}, reads v₃(q) = v₁(−q) + 2P(q). **Where it is proved in the literature** (reading request L15, research session, from the page images): Kalita, Kundu, Storzer and Wang give no proof; they quote it ('recorded in [4, (19.7.1)]', a reference that the research session could not see). The identity is Ramanujan's (4.1)_R of G. E. Andrews, *Ramanujan's 'Lost' Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984) 55–74, p. 70, literally in our form; it is the difference of his (1.10)_R and (1.11)_R divided by 2, and his proof of those two (pp. 60–66) uses two lemmas on truncated series and three ₁₀φ₉ identities (two of Bailey, one from Andrews's generalisation of Watson's q-Whipple theorem). The formalisation of Corollary 90 needed the identity and proved it another way: `MockTheta.N77.n77_t10_eq` (`lean/MockTheta/N77T10C90.lean`, with `N77T10Lat.lean`). The argument, as its header describes it: for real 0 < p < 1, q = p², put t(n) = T(qⁿ) for the series T(z) = Σ_j(−1)ʲq^{j(j+1)/2}zʲ/(−q;q)_j² and S(n) = Σ_{m≥0}(−1)ᵐ∏_{j<m}(1 − i·p^{n+1+2j−m})⁻¹; both satisfy three-term recursions in n (t(n−1) + (2+qⁿ)t(n) + t(n+1) = 4 from the coefficients, the one for S by a telescoping sum), so E(n) = (−1)ⁿ(t(n) − 2 + 2·Re S(n)) solves E(n+1) + E(n−1) = (2+qⁿ)E(n); E is bounded for n ≥ 0 and tends to 0 for n → −∞, and a maximum principle on the lattice gives E = 0 (`n77_t10_E_eq_zero`). At n = 0 this is T(q) = 2 − 2·Re S(0), and S(0) + conj S(0) = 2(1 − P(q)) − v₁(−q) gives the identity for real q; the identity theorem extends it to the disc. With it Corollary 90 is formalised without any hypothesis (`n77_t10_C90`). **Status of this note:** the proof exists as a Lean proof; it is not written out in an addendum and has not been read by the check instance, and it has been compared with the literature only as far as L15 goes: no argument by a recursion in a lattice variable with a maximum principle occurs in the paper of Kalita, Kundu, Storzer and Wang or in Andrews's paper (Andrews's Lemma 1 is proved by a recursion and induction in the truncation index, which is a different argument). So 'a second proof, without ₁₀φ₉ transformations' is accurate with respect to Andrews's proof; a search (S9, research session, 26 Dec: the 48 papers citing Andrews's paper and those citing Kalita–Kundu–Storzer–Wang, Folsom–Males–Rolen–Storzer and Lost Notebook V, by abstracts) found no other proof of (1.10), (1.11) or (4.1). The reference '[4, (19.7.1)]' of Kalita, Kundu, Storzer and Wang is wrong (L16, 27 Dec; research session, from the page images of all nine pages of their [4], Andrews's *Lost Notebook V*, Adv. Math. 61 (1986) 156–164, which has no (19.7.1) and none of the functions v_i; `docs/errata.md` item 24): the identity is (4.1)_R of their [2], *Lost Notebook IV*. Still open in L16: whether an Andrews–Berndt volume has an Entry 19.7.1 with this identity and a different proof (Parts II to V are not at hand). **Read by the check instance** (Claude Opus 5.5, 26 Dec 2026): the argument is sound as described. With my own code (`psi_star/v224/check_lean_notes_opus.py`, log `run_log_check_lean_notes_opus.txt`) at p = 0.6: the recursion of t(n) holds to 10⁻³⁸ at n = −3, 0, 2, 5, E(n) = 0 to 10⁻³⁹ for −4 ≤ n ≤ 4, S(0) + conj S(0) = 2(1 − P) − v₁(−q) and v₃ = v₁(−q) + 2P to 40 digits. The maximum principle: where E(n) > 0 the recursion with 2 + qⁿ > 2 makes the differences E(n + 1) − E(n) strictly increase, so a bounded solution with E → 0 at −∞ has no positive (or negative) values.

**Other papers** (**literature**, through automated summaries only). Jang (Electron. J. Combin. 24 (2017), P3.62): the parts of 𝒪 with m even and with m odd have the same leading behaviour as q → 1 (Theorem 5 there); the difference is not studied. J. Kalita, arXiv:2607.20858, and M. El Bachraoui, arXiv:2604.08013: see §4. The paper of Folsom, Males, Rolen and Storzer has appeared (Math. Ann. 395 (2026); arXiv:2305.16654v5). The OEIS: A179049 is OE(n); a search for the first terms of g(n) found no entry (A058745 agrees on six consecutive terms and is a different sequence).

---

## 4. The second term, and where the signs change

**Corollary 90 (the second term; proved, given Theorem 201 of v192 with J = 2, Theorem 226 of v213 (b_j = β_j), Ramanujan's identity (L1) and the bound V₁(n) = O(e^{(√V/2)√n}) of Folsom, Males, Rolen and Storzer).** Let κ = 17√(3V)/432 = 0.068667. As n → ∞:

    c(n) = (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Vn)}·[(1 + κ/√n)·cos(√(Vn) + π/4) + (κ/√n)·sin(√(Vn) + π/4) + O(1/n)],

and the same for −2p(n) = 2V₄(n) and for −V₃(n) (the coefficients of −T). The bracket is (1 + κ/√n)·cos(√(Vn) + π/4 − κ/√n) + O(1/n).

*Proof.* Theorem 201 with J = 2: c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}(β₀𝔅^{½}₀ + β₁𝔅^{½}₁)(A₁, n)] + O(n^{−3/2}e^{√(Vn)}), β₀ = 1, β₁ = −(17√3/216)·i (v45). With z = 2√(A₁n) = (1 + i)√(Vn): I_{−1/2}(z) = (2/(πz))^{1/2}cosh z and I_{−3/2}(z) = (2/(πz))^{1/2}(sinh z − cosh(z)/z), so the term j = 1 is the term j = 0 times β₁(A₁/n)^{1/2}(1 + O(n^{−1/2})), and β₁√A₁ = (17√3/216)(V/2)^{1/2}e^{−iπ/4} = κ(1 − i). The term j = 0 is 3^{−1/4}n^{−1/2}e^{√(Vn)}·Re[e^{i(√(Vn)+π/4)}] up to e^{−√(Vn)} (v192), and Re[e^{ix}(1 + κ(1 − i)/√n)] = (1 + κ/√n)cos x + (κ/√n)sin x. For p and T: c(n) = (−1)ⁿV₁(n) − 2p(n), T = v₁(−q) + 2P, and V₁(n) = O(e^{(√V/2)√n}). ∎

So the sign of (−1)ⁿc(n) changes where √(Vn) + π/4 − κ/√n passes π/2 + mπ, that is at

    n = t_m + 17√3/216 + O(m^{−1}),        t_m = π²(4m + 1)²/(16V),        17√3/216 = 0.136319,

(2κ/√V = 17√3/216): the zeros t_m of the cosine of the leading term, moved by a constant.

**Observation M91 (the exceptional pairs; verified: part F of the script).** For 40 ≤ n < 12 000 there are exactly 33 values of n with V₄(n)·V₄(n + 1) > 0, and they are n = ⌊t_m + 17√3/216⌋ for m = 2, …, 34. The numbers ⌊t_m⌋ are the same except for m = 27 (t_m = 7220.906, the pair is at 7221) and m = 32 (t_m = 10113.888, the pair is at 10114). The zero of the linear interpolant of (−1)ⁿV₄(n)√n·e^{−√(Vn)} between the two members of a pair lies at t_m + 0.13608, 0.13622, 0.13627 for m = 5, 15, 34. The two-term formula of Corollary 90: (V₄(n)/L(n) − [(1 + κ/√n)cos + (κ/√n)sin])·n is at most 0.0021 for 200 values of n between 3000 and 11 900.

**J. Kalita, *Exceptional sign pairs in oscillatory asymptotics and conjectures of Andrews*, arXiv:2607.20858 (v2, 16 Sep 2026)** (**literature**, read in full; the PDF supplied by Mario Klingemann). For integer sequences with V(n) = (−1)ⁿα·n^{−1/2}e^{β√n}cos(λ√n + ϕ)(1 + O(n^{−1/2})) + O(e^{γ√n}/√n), β > γ > 0 (the form of Theorem B of [KKSW], taken from there), the paper proves: there are δ > 0 and an infinite set M of indices m with dist(t_m, ℤ) ≥ δ (δ = ¼ if π²/λ² is irrational; some δ > 0 in the rational case, by a lemma of El Bachraoui on D(e^{πi/3})), and for large m in M the numbers V(N_m), V(N_m + 1), N_m = ⌊t_m⌋, have the same sign, and one of them is a local minimum of |V|. This gives Andrews's Conjectures 5 and 6 for v₂, v₃, v₄.

*How Corollary 90 and Observation M91 bear on it* (our reading). The proof uses the factor (1 + O(n^{−1/2})) as a positive factor of the cosine, so that the cosine alone gives the sign at N_m and N_m + 1, where it is of the size n^{−1/2}. By Corollary 90 the coefficients have the form cos(…) + O(n^{−1/2}) with a second term of exactly this size, and the sign changes are at t_m + 17√3/216. For δ = ¼ the conclusion is not affected: 0.1363 < ¼, so ⌊t_m + 17√3/216⌋ = ⌊t_m⌋ for the m of M, and in the data the two exceptions m = 27, 32 have dist(t_m, ℤ) = 0.094 and 0.112. In the rational case the δ of the paper could be smaller than 0.1363; with the positions t_m + 17√3/216 that case becomes easy (a rational number plus 17√3/216 is not an integer). The statement of the paper for v₃, v₄ holds in the data; its proof needs the corrected form of the asymptotics. For v₂ the constant is another one and was not computed here.

**M. El Bachraoui, *Proofs for Andrews' Conjectures 5 and 6 on v₁(q)*, arXiv:2604.08013 (v1, 9 Apr 2026)** (**literature**, read in full; the PDF supplied by Mario Klingemann). From Theorem 1.3 of Folsom, Males, Rolen and Storzer, V₁(n) = (−1)^{⌊n/2⌋}n^{−1/2}e^{c√n}(γ₊ + (−1)ⁿγ₋)(cos(c√n) − (−1)ⁿsin(c√n))·(1 + O(n^{−1/2})) + O(n^{−1/2}e^{c√n/2}), c = √V/2, the paper derives (its Corollary 1) V₁(n) = (−1)^{n/2}n^{−1/2}e^{c√n}A₀F₋(c√n) + O(e^{c√n}|F₋(c√n)|/n) + … for even n, F₋ = cos − sin, and the same with F₊ = cos + sin for odd n. With α = 4π²/V = 38.897, t_m = α(m + ¼)², u_m = α(m + ¾)²: there are δ_∓ > 0 and infinite sets M_∓ with dist(t_m, ℤ) ≥ δ₋ (m ∈ M₋), dist(u_m, ℤ) ≥ δ₊ (m ∈ M₊) (its Theorem 3; δ = ¼ if α is irrational); for large m ∈ M₋, with N_m = 2⌊t_m/2⌋, the numbers V₁(N_m), V₁(N_m + 1), V₁(N_m + 2) have the same sign and N_m, N_m + 2 are strict local minima of |V₁| (its Theorem 4); the same for M₊ with the odd number M_m = 2⌊(u_m − 1)/2⌋ + 1 (its Theorem 5). This gives Andrews's Conjectures 5 and 6 for v₁ (its Theorem 1), with N₅ = 293, N₆ = 410, N₇ = 545, N₈ = 702.

**Observation M92 (V₁(n) to the second term, and where its triples are; a derivation from Corollary 85 (b) of v220, the bound for the terms j ≥ 2 of the series not written out; verified: part G of the script).** With x = √(Vn)/2, a_± = (3(2 ± √3))^{−1/4}, p_± = 77√3/216 ± 1/3, r_± = p_±·√V/4:

    V₁(n) = (−1)^{n/2}·(e^{x}/(2√n))·[(a₊ + a₋)(cos x − sin x) + (2/√n)(a₊r₊ + a₋r₋)·cos x + O(1/n)]        (n even),
    V₁(n) = −(−1)^{(n−1)/2}·(e^{x}/(2√n))·[(a₊ − a₋)(cos x + sin x) + (2/√n)(a₊r₊ − a₋r₋)·sin x + O(1/n)]    (n odd).

(The first terms are the formula of Folsom, Males, Rolen and Storzer, γ_± = a_∓/2; the second come from d^±₁/d^±₀ = ∓… = −(1/3 ± 77√3/216)·i, v48, v215.) So the factor of the even terms changes its sign at n = t_m + Δ₋ and that of the odd terms at n = u_m + Δ₊,

    Δ₋ = 77√3/216 − (√3 − √2)/3 = 0.511498,        Δ₊ = 77√3/216 − (√3 + √2)/3 = −0.431311,

and the triples begin at 2⌊(t_m + Δ₋)/2⌋ and at 2⌊(u_m + Δ₊ − 1)/2⌋ + 1. Numbers: (V₁(n)/(e^{x}/(2√n)) − the two terms)·n is at most 0.085 for 800 values of n near 20 000 and 79 000. For 250 ≤ n < 80 000 there are exactly 86 values of n for which V₁(n), V₁(n + 1), V₁(n + 2) have the same sign; all 86 are the shifted indices (43 of each family). The indices of the paper agree with them in 35 and 32 cases. Among the 25 even-family m with dist(t_m, ℤ) ≥ ¼ the index of the paper is not a triple for 5: m = 27 (t_m = 28883.625: the signs of V₁(28882), …, V₁(28886) are +, +, −, −, −, the triple begins at 28884, not at 28882), m = 31, 32, 39, 43; among the 19 odd-family m with dist(u_m, ℤ) ≥ ¼ for 4: m = 25 (u_m = 25791.295: the triple begins at 25789, not at 25791), 26, 27, 40.

*How this bears on the paper* (our reading). Its Corollary 1 takes the factor (1 + O(n^{−1/2})) of the cited theorem as a factor of the trigonometric term, so that the error is small where F_∓ is small; the second term of the series is not of this form. With the shifts 0.51 and −0.43, which are larger than ¼, the statements of its Theorems 4 and 5 fail for a part of the m that satisfy dist ≥ ¼ (the nine cases above, to n = 80 000; by the formula, for a positive proportion of all m if α is irrational). Its Theorem 1, the two conjectures of Andrews, is not affected in substance: the triples exist, at the shifted places, and the first four values 293, 410, 545, 702 are the shifted indices as well; the proof would have to choose the sets M_∓ by the distance of t_m + Δ₋ and u_m + Δ₊ from the even and the odd integers, and needs the asymptotic formula with its second term. The same imprecise form is in Theorem 1.3 of Folsom, Males, Rolen and Storzer, in Theorem B of [KKSW] and in the paper of Kalita above.

---

## 5. Remarks

1. **Why the two cases differ** (interpretation). A fifth-order mock theta function has finite limits and an asymptotic power series at roots of unity; the false theta function on the other side has the same series there (Lawrence–Zagier, **from memory**; v38 for the law). 𝒪 has no such limits: at q = 1 it is e^{π²/(20ε)} times a series, at q = −1 it oscillates like e^{±iV/(2ε)}. Its other side has the same two expansions with −ε in the place of ε: exponentially small at q = 1, the conjugate oscillation at q = −1. Under ε ↦ −ε the series at q = 1 goes to its conjugate under √5 ↦ −√5 (the parity of the α_j, Corollary 76 of v213), and the saddle (3 − √5)/2 of v45 to (3 + √5)/2; the series at q = −1 goes to its complex conjugate (β_j is i^j times a real number).

2. **A proof of Observation M90 (b)** would be the circle method for G(−1; q). Near q = −1 the function is ½(1 − i)G(i; ·) + ½(1 + i)G(−i; ·) at −q, with the proved expansions of v189, v190. The term-by-term majorants of v189 and v217 hold for G(−1; q) as they stand, since they use absolute values. Missing: a bound for G(−1; e^{−τ}) on the arc at q = 1, where the sum of the moduli of the terms is of the size e^{π²/(20t)} and the function is small; for s = −1 the saddle (3 + √5)/2 is not on the path of summation.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| a false theta function on the other side of 𝒪, as for the fifth-order functions in v38 | 395 of 401 coefficients of G(−1; q) are not zero and they grow like e^{√(Vn)}; at q = 1 the function is (2/√5)^{1/2}e^{−π²/(20ε)}(1 + …), not a power series | no quantum-modular behaviour, so no link of this kind to the Poincaré sphere or another Seifert manifold |
| a sparse series after multiplication by 1 + q | begins 1 − q² − q⁶ + q¹¹ + q²², then fills up; modulus 24 062 by q⁴⁰⁰ | not a false theta function either |

4. **For the second instance.** An own count of E(n) − O(n); the leading term of g(n), in particular the phase 3π/8 with the sine. An own reading of arXiv:2607.01210, in particular of the two remarks on its Theorem B in §3, and of Entry 9.4.1 of the lost notebook. Own computations for Observations M91 and M92: the pairs of V₄ and the triples of V₁ against the shifted and the unshifted places; the constants 17√3/216, 0.511498, −0.431311.

---

## 6. Open

1. ~~**A proof of Observation M90 (b)**: G(−1; e^{−τ}) near q = 1 (remark 2).~~ *(Resolved in full in `docs/addendum-v285.md`: Lemmas P401–P403, Theorems 328–329, Corollary 154 prove both M90 (a) to all orders and M90 (b) with the sharp fourth-root term $\widetilde{F}_4(n)$ and two-term sign-change law.)*
2. **The number of parts modulo 4**: the coefficients of G(i; q) (interpretation: by the same reasoning they would see the fourth roots of unity of q).
3. **Entry 9.4.1** of the lost notebook and the identity (36) of [KKSW] (an identity for v₅ could give a proof of Observation M90). *Opus, 17 Dec 2026* (`check_kksw_reading.py`): (36) as printed in [KKSW] v2 is not an identity (at q⁰ the left side is 1, the right side 1 + 2·1 = 3). Entry 9.4.1 of Andrews–Berndt I (read, PDF from Mario) is Rogers's Σ(−1)ⁿa²ⁿq^{n(n+1)/2}/(−aq;q)_n = Σa³ⁿq^{n(3n+1)/2}(1 − a²q^{2n+1}); at a = 1 (Entry 9.4.2) it gives w = Σ(−1)ⁿq^{n(n+1)/2}/(−q;q)_n, which is all that (36) takes from it. Agarwal's paper (Adv. Math. 53 (1984), 291–300; PDF from Mario) was then read for its (3.1): with α = q/τ (KKSW print α = τq, which makes the left side vanish), β = δ = −q, γ → 0, t = τ, τ → 0 the first term vanishes (αt = q), the second is (w − 1)·v₅/(−q;q)_∞ (its ₂Φ₁ tends to w by Entry 9.4.2) and the third is (2/(−q;q)_∞)·Σ_p q^{p(p+1)/2}/(q;q)_p·Σ_m (−1)^m q^{m(m+1)/2+mp}/((q^{p+1};q)_m(−q^p;q)_{m+1}); this holds exactly to q⁴⁰⁰. So (36) has three slips: α = τq for q/τ, v₅·w for v₅·(w − 1) (the "− 1" of Agarwal's bracket was dropped), and (−qⁿ;q)_m for (−qⁿ;q)_{m+1}. An equivalent form, found before the paper was at hand by a search for linear relations, also exact to q⁴⁰⁰: (−q;q)_∞·v₃ = v₅·w − 2·Σ_{n≥0} q^{n(n+1)/2}/(q;q)_n · Σ_{m≥1} (−1)^m q^{m(m+1)/2+nm}/(q^{2n+2};q²)_m. The correction is not a route to the missing arc of M90 (b): near q = 1 it gives v₅·w as the difference of two terms of size e^{π²/(12ε)} (at ε = 0.1: 2120.400 and 2120.395 against v₅·w = 0.0046), so it helps only if the double sum has its own expansion there.
4. **The sign changes of V₂(n)** to the second order, as in Corollary 90; and a written bound for the terms j ≥ 2 in Observation M92, which would make its formula a corollary of v220.

---

## Scripts

`psi_star/v224/mirror.py` with `run_log.txt` (12 checks, 10 seconds; mpmath), `psi_star/v224/README.md`.
