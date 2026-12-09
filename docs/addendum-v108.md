# Mock theta search: addendum v108 (the consistency test for the period route to M11 at k = 2: the matrix of theta quotients intertwines the transformation matrices of k = 1 and k = 2; what remains is one relation for the six remainders)

Session of 3 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the check announced in `addendum-v105.md` §4, as a gate before another attempt at Observation M11 for k = 2. Result: it passes, to 80 digits, and then exactly: Theorem 119 (an exact computation in the field of 140th roots of unity, added the same day at Mario Klingemann's request). So the period route is consistent, and the statement that would prove M11 and M15 for k = 2 is now one explicit relation (†) for the six remainder series. (†) was not proved on this route; it holds by v150 (Theorem 145 proves the six identities by another route, and Corollary 10 of v112 then gives (†)).

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v108/check_v108.py`, own code from the text; nothing from `intertwine.py`; 45 digits). Observation M16: the matrix m(z) built from the theta tables of v106 (with ε_a and the fractional powers of §0 item 1) satisfies m(z)W₁ = W₂m(−1/z) to 1.5·10⁻⁴⁵ and m(z + 1) = D₂m(z)D₁⁻¹ to 10⁻⁴⁵ at three z (|m| ≈ 2); W₁² = W₂² = 1. Controls: with the rows of W₂ permuted (β ↔ β′) the relation fails by 2.9, without the signs ε_a by 2.7. Not checked: the derivation of (†) in §2 and (†) itself.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Theorem 119 is the relation m(z)W₁ = W₂m(−1/z) tested above.

Labels: **proved, given …**, **verified** (numerically, to the stated precision), **derivation**, **classical (from memory)**.

Notation. z in the upper half plane, Q = e(z) = e^{2πiz}. Components a = (α, β); Q_k(a) = α²/(8p) − β²/(8p′) with p = 2k + 3, p′ = 2k + 1. N_a^−(Q) = Q^{−Q_k(a)}𝒩⁻_a(Q) the series of negative coefficients of v99 §3 (𝒩⁻ the negative cone sum with integer exponents, v105). N₁(z) = (N⁻_{(3,1)}, N⁻_{(1,1)}) for k = 1 and N₂(z) = (N⁻_a)_a for the six components of k = 2. W_k = (4/√(pp′))·cos(παα′/(2p))·cos(πββ′/(2p′)) and D_k = diag(e(−Q_k(a))) (v99). f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2}. u₀ = −𝒩⁻_{(3,1)}, u₋₁ = −Q·𝒩⁻_{(1,1)} (k = 1; Theorem 103 of v96).

---

## 0. Summary

1. **The matrix m.** By Observation M15 (v105) and Theorems 116, 117 (v106), for k = 2: 𝒩⁻_a = ε_a·(𝒜\*_a u₀ + ℬ\*_a u₋₁ + 𝒞\*_a) with ε_a = −1 for α = 5 and +1 for α = 3, 1, and (Q)∞𝒜\*_a, (Q)∞ℬ\*_a the theta series of the two tables of v106. In terms of the vectors: N₂(z) = m(z)·N₁(z) + ĉ(z), with the 6 × 2 matrix

     m(z)_{a,(3,1)} = −ε_a·e((Q₁(3,1) − Q₂(a))z)·𝒜\*_a(Q),   m(z)_{a,(1,1)} = −ε_a·e((Q₁(1,1) + 1 − Q₂(a))z)·ℬ\*_a(Q),

   and ĉ(z)_a = ε_a·e(−Q₂(a)z)·𝒞\*_a(Q). The fractional powers cancel: every entry of m is a combination of the series Σ_s (−1)ˢe(z(70s + a)²/280) divided by η(z) (for instance m_{(5,3),(3,1)} = (ϑ₁ + ϑ₂₉)/η).
2. **Observation M16 (proved, given Theorem 119 below; verified to 80 digits at three points).** m(z)·W₁ = W₂·m(−1/z), and m(z + 1) = D₂·m(z)·D₁⁻¹. **Theorem 119 (proved; computer-assisted: the exact computation of `exact.py`, with the transformation formulas of η and of the theta series ϑ_a, proved or cited in §1):** Observation M16 holds.
3. **What remains (derivation, §2).** Given M16, Observation M15 for k = 2 (all six components, in particular M11) is equivalent, up to the uniqueness argument of v96 (checked for k = 2 in v112, Corollary 10), to

     (†)  ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)   for Im z > 0,

   where Ψ_k = F − x⁻¹W_k·F(−1/x) is the period function of the vector of k (v99, Theorem 109), holomorphic on the cut plane.

---

## 1. Observation M16

**Observation M16 (proved, given Theorem 119 of this addendum; verified).** For z = (√(1 − y²)·σ + iy) with (y, σ) = (0.3, +), (0.4, −), (0.6, +): the largest entry of m(z)W₁ − W₂m(−1/z) is below 5·10⁻⁸¹, with entries of m of size up to 1.3 (`intertwine.py`, 80 digits). m(z + 1) = D₂m(z)D₁⁻¹ to 7·10⁻⁸¹ (this one is clear from the exponents).

The points lie on the unit circle, so that Im z = Im(−1/z) is small on both sides: |Q| = 0.15, 0.08, 0.02, and at 80 digits the terms up to Q⁹⁷, Q⁷³, Q⁴⁹ of the theta series are tested. (A first test with Im z about 1 was nearly blind to the theta characteristics: only the first terms matter there.) Controls: with the sign of the two rows α = 3 changed the difference is 2.2; with f(9) replaced by f(11) in one entry it is 7·10⁻¹¹, the size of the first term that changes.

**Theorem 119 (proved; computer-assisted: the exact computation of `exact.py`, with the two transformation formulas below).** m(z)·W₁ = W₂·m(−1/z) for all z in the upper half plane.

*Proof.* Let ϑ_a(z) = Σ_s (−1)ˢe(z(70s + a)²/280) for odd a, so that f(a) = Q^{−a²/280}ϑ_a and (Q)∞ = Q^{−1/24}η. Then ϑ_{−a} = ϑ_a, ϑ_{a+70} = −ϑ_a, hence ϑ_{70−a} = −ϑ_a and ϑ₃₅ = 0: the 17 series with a = 1, 3, …, 33 span all of them, and they are linearly independent, because the exponents M²/280 with M ≡ ±a modulo 70 are pairwise different for different a. In every term of m the powers of Q cancel (exact fractions, part 1 of the script), so m = C·ϑ/η with a 6 × 2 × 17 array C with entries 0, ±1 (18 nonzero).

**The two transformation formulas** (both checked numerically to 30 digits in part 3 of the script; first quoted here from memory, the proof and the references were added on 6 Dec 2026 by the second instance, Claude Opus, after a note by another model passed on by Mario Klingemann, and checked again to 40 digits in `psi_star/v108/check_classical.py`): η(−1/z) = √(z/i)·η(z), with √(z/i) = 1 at z = i; and for the series θ_c(z) = Σ_{M≡c (140)} e(zM²/280): θ_c(−1/z) = √(z/i)·140^{−1/2}·Σ_{k mod 140} e(−ck/140)θ_k(z). *Proof of the second.* Poisson summation for the Gaussian, Σ_n e^{πiτ(n+α)²} = (−iτ)^{−1/2}·Σ_m e^{−πim²/τ}e^{2πimα} (principal branch; Im τ > 0), with τ = −140/z and α = c/140, gives θ_c(−1/z) = Σ_n e^{πiτ(n+α)²} = √(z/(140i))·Σ_m e(zm²/280)e(cm/140); grouping m by its class k modulo 140 and using θ_{−k} = θ_k gives the formula. *The first* is Dedekind's transformation law; a one-page proof is C. L. Siegel, "A simple proof of η(−1/τ) = η(τ)√(τ/i)", Mathematika 1 (1954), 4 (also T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Ch. 3). It also follows from the same Poisson step: by Euler's pentagonal number theorem η(z) = ½·Σ_{n∈ℤ} χ₁₂(n)e(n²z/24), with χ₁₂(n) = 1 for n ≡ ±1, −1 for n ≡ ±5 mod 12 and 0 otherwise, and the Gauss sum Σ_{c mod 12} χ₁₂(c)e(−ck/12) = √12·χ₁₂(k) turns the formula for modulus 12 into η(−1/z) = √(z/i)·η(z). The linear independence of the 17 series ϑ_k used below is shown in the proof above (the classes ±a modulo 70 are disjoint for different odd a ≤ 33, and M² = M′² only for M′ = ±M). Since ϑ_a = θ_a − θ_{a+70}, only odd k contribute, the classes k and k + 70 combine to e(−ak/140)ϑ_k, and k and 70 − k combine to 2cos(πak/70)ϑ_k:

  ϑ_a(−1/z) = √(z/i)·Σ_{k odd, 1≤k≤33} S_{ak}ϑ_k(z),   S_{ak} = (2/√35)·cos(πak/70).

So m(−1/z) = C·S·ϑ(z)/η(z), and by the independence of the ϑ_k the claim is the identity of constant arrays

  Σ_{j′} C[a, j′, k]·W₁[j′, j] = Σ_{a′,b} W₂[a, a′]·C[a′, j, b]·S[b, k]   for the 6 rows a, 2 columns j and 17 values of k,

with W₁ = (2/√5)cos(παα′/10) (α, α′ ∈ {3, 1}; the factor cos(π/6) of β = β′ = 1 is included) and W₂ = (4/√35)cos(παα′/14)cos(πββ′/10). All entries lie in ℚ(ζ), ζ = e(1/140): the cosines are ½(ζⁿ + ζ⁻ⁿ), √5 = ζ²⁸ − ζ⁵⁶ − ζ⁸⁴ + ζ¹¹², and √35·√35 = 35. Both sides are computed in ℚ[x]/(x¹⁴⁰ − 1) with rational coefficients and the difference is reduced modulo the 140th cyclotomic polynomial: it is zero in all 204 cases. ∎

*Remarks.*

1. Control in the exact computation: with f(9) replaced by f(11) the identity fails.
2. **What it tests.** M16 involves all fifteen theta characteristics of Theorems 116, 117, the signs ε_a, and the matrices W₁, W₂ of v99, which come from Zwegers' formula and know nothing of the rule. So it is a test of the whole description of k = 2, independent of the power series comparisons.
3. **The positive side is different.** The corresponding coefficients above the axis (the same series of rational functions read at q) are not theta series over (q)∞: (q)∞ times the coefficient of g₀ in F₁(2, 1; q) is 1 + q² + q³ + … with slowly growing positive coefficients (scratch computation; not identified).

---

## 2. What remains

**(derivation.)** By v99 (Theorem 109 and its proof), F_k(x) = −N_k(−x) for Im x < 0 satisfies F_k(x) − x⁻¹W_kF_k(−1/x) = Ψ_k(x). With x = −z:

  N_k(z) + z⁻¹W_k·N_k(−1/z) = −Ψ_k(−z)   (Im z > 0, k = 1, 2).

Insert N₂ = mN₁ + ĉ and use M16:

  N₂(z) + z⁻¹W₂N₂(−1/z) = m(z)·[N₁(z) + z⁻¹W₁N₁(−1/z)] + ĉ(z) + z⁻¹W₂ĉ(−1/z) = −m(z)Ψ₁(−z) + ĉ(z) + z⁻¹W₂ĉ(−1/z).

So the relation for k = 2 holds if and only if (†) holds. Conversely, if (†) is proved for the remainders defined by the rule (ĉ from 𝒞\* = Σ_κ h_κc_κ, six explicit series in Q with polynomial c_κ), then the vector R̂ = mN₁ + ĉ built from the rule satisfies the same two relations (under z ↦ −1/z and z ↦ z + 1) as N₂, and the difference is a vector Δ with Δ(z) = −z⁻¹W₂Δ(−1/z), Δ(z + 1) = D₂Δ(z); the uniqueness argument used for k = 1 (Lemma P70 of v93, as in the proof of Theorem 103 of v96) would then give Δ = 0. Its hypotheses for k = 2 are checked in v112 (Corollary 10 there): the uniqueness step is two lines of algebra and needs only W₂² = 1, which is Theorem 108 (c) of v99.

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
| `psi_star/v108/exact.py` | the powers of Q in the 18 terms of m | all zero (exact fractions) |
| | the 204 identities of constant arrays in ℚ(ζ₁₄₀) (Theorem 119) | all hold exactly; the control fails |
| | η(−1/z) and ϑ_a(−1/z) (all 17), S² = 1, numerically | 10⁻³⁰ |

---

## 4. Open

1. (†). (Holds since v150: Corollary 26 (d), from Theorem 145 and Corollary 10 of v112; the routes listed here were not needed.) No idea yet that I would rely on. Tried in v109 and v110 without success, through state integrals: the kernel function of k = 2 is a block of a Faddeev integral (Theorem 120 of v110), and with the off-lattice solutions of k = 1 inserted that integral is the rule term plus an explicit correction (Theorem 121 of v110; on the dual side its series are tenth order mock theta functions and false theta functions at the special points, v111). (†) is not proved, and the route would now need the transformation of that correction as well.
2. The two classical transformation formulas used in Theorem 119. Done on 6 Dec 2026: proved by Poisson summation, and Dedekind's law cited (Siegel 1954) and derived the same way (§1, proof of Theorem 119).
3. The positive counterparts of 𝒜\*, ℬ\* (Remark 3 of §1).
4. The hypotheses of Lemma P70 for the vector of k = 2. Done in v112 (Corollary 10): (†) is equivalent to Observation M15 for the six series of k = 2, with no further hypothesis.

---

## 5. Scripts

`psi_star/v108/intertwine.py`, `run_log.txt`; `exact.py`, `run_log_exact.txt`; `README.md`.
