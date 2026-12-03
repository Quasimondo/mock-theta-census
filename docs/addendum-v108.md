# Mock theta search: addendum v108 (the consistency test for the period route to M11 at k = 2: the matrix of theta quotients intertwines the transformation matrices of k = 1 and k = 2; what remains is one relation for the six remainders)

Session of 3 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the check announced in `addendum-v105.md` §4, as a gate before another attempt at Observation M11 for k = 2. Result: it passes, to 80 digits. So the period route is consistent, and the statement that would prove M11 and M15 for k = 2 is now one explicit relation (†) for the six remainder series. (†) is not proved.

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v108/check_v108.py`, own code from the text; nothing from `intertwine.py`; 45 digits). Observation M16: the matrix m(z) built from the theta tables of v106 (with ε_a and the fractional powers of §0 item 1) satisfies m(z)W₁ = W₂m(−1/z) to 1.5·10⁻⁴⁵ and m(z + 1) = D₂m(z)D₁⁻¹ to 10⁻⁴⁵ at three z (|m| ≈ 2); W₁² = W₂² = 1. Controls: with the rows of W₂ permuted (β ↔ β′) the relation fails by 2.9, without the signs ε_a by 2.7. Not checked: the derivation of (†) in §2 and (†) itself.

Labels: **verified** (numerically, to the stated precision), **derivation**.

Notation. z in the upper half plane, Q = e(z) = e^{2πiz}. Components a = (α, β); Q_k(a) = α²/(8p) − β²/(8p′) with p = 2k + 3, p′ = 2k + 1. N_a^−(Q) = Q^{−Q_k(a)}𝒩⁻_a(Q) the series of negative coefficients of v99 §3 (𝒩⁻ the negative cone sum with integer exponents, v105). N₁(z) = (N⁻_{(3,1)}, N⁻_{(1,1)}) for k = 1 and N₂(z) = (N⁻_a)_a for the six components of k = 2. W_k = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)) and D_k = diag(e(−Q_k(a))) (v99). f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}. u₀ = −𝒩⁻_{(3,1)}, u₋₁ = −Q·𝒩⁻_{(1,1)} (k = 1; Theorem 103 of v96).

---

## 0. Summary

1. **The matrix m.** By Observation M15 (v105) and Theorems 116, 117 (v106), for k = 2: 𝒩⁻_a = ε_a·(𝒜\*_a u₀ + ℬ\*_a u₋₁ + 𝒞\*_a) with ε_a = −1 for α = 5 and +1 for α = 3, 1, and (Q)∞𝒜\*_a, (Q)∞ℬ\*_a the theta series of the two tables of v106. In terms of the vectors: N₂(z) = m(z)·N₁(z) + ĉ(z), with the 6 × 2 matrix

     m(z)_{a,(3,1)} = −ε_a·e((Q₁(3,1) − Q₂(a))z)·𝒜\*_a(Q),   m(z)_{a,(1,1)} = −ε_a·e((Q₁(1,1) + 1 − Q₂(a))z)·ℬ\*_a(Q),

   and ĉ(z)_a = ε_a·e(−Q₂(a)z)·𝒞\*_a(Q). The fractional powers cancel: every entry of m is a combination of the series Σ_s (−1)ˢe(z(70s + a)²/280) divided by η(z) (for instance m_{(5,3),(3,1)} = (ϑ₁ + ϑ₂₉)/η).
2. **Observation M16 (verified to 80 digits at three points; not proved).** m(z)·W₁ = W₂·m(−1/z), and m(z + 1) = D₂·m(z)·D₁⁻¹.
3. **What remains (derivation, §2).** Given M16, Observation M15 for k = 2 (all six components, in particular M11) is equivalent, up to the uniqueness argument of v96, to

     (†)  ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)   for Im z > 0,

   where Ψ_k = F − x⁻¹W_k·F(−1/x) is the period function of the vector of k (v99, Theorem 109), holomorphic on the cut plane.

---

## 1. Observation M16

**Observation M16 (verified).** For z = (√(1 − y²)·σ + iy) with (y, σ) = (0.3, +), (0.4, −), (0.6, +): the largest entry of m(z)W₁ − W₂m(−1/z) is below 5·10⁻⁸¹, with entries of m of size up to 1.3 (`intertwine.py`, 80 digits). m(z + 1) = D₂m(z)D₁⁻¹ to 7·10⁻⁸¹ (this one is clear from the exponents).

The points lie on the unit circle, so that Im z = Im(−1/z) is small on both sides: |Q| = 0.15, 0.08, 0.02, and at 80 digits the terms up to Q⁹⁷, Q⁷³, Q⁴⁹ of the theta series are tested. (A first test with Im z about 1 was nearly blind to the theta characteristics: only the first terms matter there.) Controls: with the sign of the two rows α = 3 changed the difference is 2.2; with f(9) replaced by f(11) in one entry it is 7·10⁻¹¹, the size of the first term that changes.

*Remarks.*

1. **This could be proved** by a finite exact computation: η and the series ϑ_a have explicit transformation matrices under z ↦ −1/z with entries in a cyclotomic field, and M16 is then an identity between constant matrices. Not done.
2. **What it tests.** M16 involves all fifteen theta characteristics of Theorems 116, 117, the signs ε_a, and the matrices W₁, W₂ of v99, which come from Zwegers' formula and know nothing of the rule. So it is a test of the whole description of k = 2, independent of the power series comparisons.
3. **The positive side is different.** The corresponding coefficients above the axis (the same series of rational functions read at q) are not theta series over (q)∞: (q)∞ times the coefficient of g₀ in F₁(2, 1; q) is 1 + q² + q³ + … with slowly growing positive coefficients (scratch computation; not identified).

---

## 2. What remains

**(derivation.)** By v99 (Theorem 109 and its proof), F_k(x) = −N_k(−x) for Im x < 0 satisfies F_k(x) − x⁻¹W_kF_k(−1/x) = Ψ_k(x). With x = −z:

  N_k(z) + z⁻¹W_k·N_k(−1/z) = −Ψ_k(−z)   (Im z > 0, k = 1, 2).

Insert N₂ = mN₁ + ĉ and use M16:

  N₂(z) + z⁻¹W₂N₂(−1/z) = m(z)·[N₁(z) + z⁻¹W₁N₁(−1/z)] + ĉ(z) + z⁻¹W₂ĉ(−1/z) = −m(z)Ψ₁(−z) + ĉ(z) + z⁻¹W₂ĉ(−1/z).

So the relation for k = 2 holds if and only if (†) holds. Conversely, if (†) is proved for the remainders defined by the rule (ĉ from 𝒞\* = Σ_κ h_κc_κ, six explicit series in Q with polynomial c_κ), then the vector R̂ = mN₁ + ĉ built from the rule satisfies the same two relations (under z ↦ −1/z and z ↦ z + 1) as N₂, and the difference is a vector Δ with Δ(z) = −z⁻¹W₂Δ(−1/z), Δ(z + 1) = D₂Δ(z); the uniqueness argument used for k = 1 (Lemma P70 of v93, as in the proof of Theorem 103 of v96) would then give Δ = 0. Its hypotheses for k = 2 are not rechecked here.

*Remarks.*

1. (†) says that the six series ĉ are, in the language of mock modular forms, objects whose failure of modularity is the explicit function mΨ₁ − Ψ₂. The remainders are sums of polynomials: nothing divergent enters them (v104 §6 item 3).
2. Above the axis the analogous relation holds (it follows from Theorem 113 and the paper), for the same series of rational functions read at q. A proof of (†) would have to explain why the relation survives the passage from q to 1/q for these series. This is the same question as for k = 1, where it was answered by the state integrals; here the series are more explicit.
3. A numerical test of (†) would be a test of M15 in another form and adds nothing to the power series comparisons.

---

## 3. Numerics

| script | statement | result |
|---|---|---|
| `psi_star/v108/intertwine.py` | m(z)W₁ = W₂m(−1/z) at three points on the unit circle, 80 digits | differences below 5·10⁻⁸¹ |
| | m(z + 1) = D₂m(z)D₁⁻¹ | 7·10⁻⁸¹ |
| | controls: sign of the rows α = 3 changed; f(9) replaced by f(11) | 2.2; 7·10⁻¹¹ |

---

## 4. Open

1. (†). No idea yet that I would rely on.
2. An exact proof of M16 (Remark 1 of §1).
3. The positive counterparts of 𝒜\*, ℬ\* (Remark 3 of §1).
4. The hypotheses of Lemma P70 for the vector of k = 2.

---

## 5. Scripts

`psi_star/v108/intertwine.py`, `run_log.txt`, `README.md`.
