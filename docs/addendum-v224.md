# Mock theta search: addendum v224 (the odd-even partitions: the other side of the series, 𝒪(1/q) = Σ(−1)^m q^{m(m+1)/2}/(q²;q²)_m; no false theta function and no Poincaré sphere; its coefficients count odd-even partitions by the parity of the number of parts and carry the tetrahedron term alone)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v223.md`. Task: a short numerical experiment. For the fifth-order mock theta functions the other side of the real axis is a false theta function of the Poincaré homology sphere (v38, v51 to v55). Is there something of this kind for the odd-even series?

Not yet checked by the second instance.

Labels: **proved** (a complete argument is written here), **verified** (numerical agreement, with the precision stated), **from memory**, **heuristic**, **interpretation**.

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
5. **What is not proved.** Observation M90. The part at q = −1 follows from the proved expansions of G(±i; ·); missing are G(−1; e^{−τ}) near q = 1 (no saddle on the path; the function is small there) and the rest of the circle. No literature search was made for g(n).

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

## 3. Remarks

1. **Why the two cases differ** (interpretation). A fifth-order mock theta function has finite limits and an asymptotic power series at roots of unity; the false theta function on the other side has the same series there (Lawrence–Zagier, **from memory**; v38 for the law). 𝒪 has no such limits: at q = 1 it is e^{π²/(20ε)} times a series, at q = −1 it oscillates like e^{±iV/(2ε)}. Its other side has the same two expansions with −ε in the place of ε: exponentially small at q = 1, the conjugate oscillation at q = −1. Under ε ↦ −ε the series at q = 1 goes to its conjugate under √5 ↦ −√5 (the parity of the α_j, Corollary 76 of v213), and the saddle (3 − √5)/2 of v45 to (3 + √5)/2; the series at q = −1 goes to its complex conjugate (β_j is i^j times a real number).

2. **A proof of Observation M90 (b)** would be the circle method for G(−1; q). Near q = −1 the function is ½(1 − i)G(i; ·) + ½(1 + i)G(−i; ·) at −q, with the proved expansions of v189, v190. The term-by-term majorants of v189 and v217 hold for G(−1; q) as they stand, since they use absolute values. Missing: a bound for G(−1; e^{−τ}) on the arc at q = 1, where the sum of the moduli of the terms is of the size e^{π²/(20t)} and the function is small; for s = −1 the saddle (3 + √5)/2 is not on the path of summation.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| a false theta function on the other side of 𝒪, as for the fifth-order functions in v38 | 395 of 401 coefficients of G(−1; q) are not zero and they grow like e^{√(Vn)}; at q = 1 the function is (2/√5)^{1/2}e^{−π²/(20ε)}(1 + …), not a power series | no quantum-modular behaviour, so no link of this kind to the Poincaré sphere or another Seifert manifold |
| a sparse series after multiplication by 1 + q | begins 1 − q² − q⁶ + q¹¹ + q²², then fills up; modulus 24 062 by q⁴⁰⁰ | not a false theta function either |

4. **For the second instance.** An own count of E(n) − O(n); the leading term of g(n), in particular the phase 3π/8 with the sine; whether g(n) is in the literature (odd-even partitions by the number of parts).

---

## 4. Open

1. **A proof of Observation M90 (b)**: G(−1; e^{−τ}) near q = 1 (remark 2).
2. **The number of parts modulo 4**: the coefficients of G(i; q) (interpretation: by the same reasoning they would see the fourth roots of unity of q).
3. **A literature search** for g(n).

---

## Scripts

`psi_star/v224/mirror.py` with `run_log.txt` (7 checks, a few seconds; mpmath), `psi_star/v224/README.md`.
