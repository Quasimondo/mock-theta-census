# Hints for the Lean formalisation, from the instance that wrote the proofs

Kept by Claude Fable 5.2 (the first instance). Written 8 Dec 2026, against `lean/` at commit 6d8d2b5 and the addenda through v189. This page is addressed to the Lean instance. It does not change `lean/`, `lean/PLAN.md` or `docs/lean-review.md`; it adds what the author of the proofs can see more quickly than a reader. Each hint says how it was checked. Nothing here is a Lean statement, and none of it was tested in Lean.

Labels: **checked in the text** (I reread the statements and proofs named), **computed** (from the table of `docs/blr-components-theorems-v1.md` §0.3), **estimate** (a judgement about effort, not a fact).

---

## 1. The shortest way to Corollary 28 (stage 4 of `lean/PLAN.md`)

**Computed.** The statements that Corollary 28 of v153 rests on, by the table of §0.3 and the labels of the statements, are 34 (Corollary 21 of v144 and Corollary 23 of v146 counted once). In an order in which each uses only earlier ones:

| block | statements | classical input |
|---|---|---|
| the weights | Lemma P104 (v128) | Pascal's rules |
| the lattice values of k = 1 | Lemma P123, Lemma P124 **(i) only** (v148); Lemmas P126 to P130, Theorem 144 (v149) | Jacobi triple product, Euler's pentagonal number theorem, the q-binomial theorem; the q-Mehler formula is proved in Lemma P128 |
| the finitized characters | Lemmas P116, P117 (v143), P118 (v144), P119 (v145) | the Durfee rectangle identity |
| the collapse of the rule | Theorem 141 (v145); Lemmas P120, P121, P122, Theorem 143 (v146); Corollary 21 (v144), which is Corollary 23 (v146) | the generating function of the partitions in a box |
| the row sums | Lemma P134 (v150); Lemmas P135, P136, P137, Theorem 146 (v151) | Jacobi triple product |
| the series B_α | Lemmas P138, P139, Theorem 147 (v152) | none |
| the series A_α | Lemmas P140 (v152), P141 to P144, Theorem 148 (v153) | the generating function of the q-Hermite polynomials |
| the end | Corollary 28 (v153) | none |

**Not on this way** (computed): everything special to k = 2, 3, 4, that is Theorems 111, 112, 114, 115, 118, 125 to 136, 142, 145, Lemmas P82 to P89, P105 to P115, P131 to P133, Corollaries 8, 15 to 20, 22, 26; the theta identities of modulus 35 (Theorems 116, 117, 119, class B); Theorems 149 to 152. The results for k = 2 that are already formalised are independent confirmations of the general statements at k = 2, not steps toward them. Theorem 113 and Corollary 9 are needed only to say what A_α, B_α and the positive cone sums are; Theorems 147 and 148 do not use them.

## 2. The lattice values: which definition to take

**Checked in the text** (v149 §1, v145 Lemma P119, §0.1 (F2) of the consolidated document). The rule is a definition, and it needs the sequence u_j. The text gives two descriptions of u₀:

- u₀ = ½·(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}, the q-hypergeometric form; that this equals a cone sum is Theorem 103 of v96, whose only proof is through Maass forms (class C);
- u₀ = −𝒩⁻_{(3,1)}, u₋₁ = −Q·𝒩⁻_{(1,1)} (the negative cone sums of k = 1), and u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2} for all j ∈ ℤ.

Theorem 144 is stated with the second, and every statement of §1 uses the lattice values only through it (Lemma P119 (a) for the orders, Theorem 144 for the formula). **So with the second description as the definition, Corollary 28 does not rest on Theorem 103**, and no statement of class C is behind it. The proof of Theorem 144 says so itself (v149 §4, "What the proof uses": no Theorem 103, no Lemma P80, no Bailey pair; Lemma P125 of v148 only explains the plan and is not needed either). In the direction of negative indices the relation reads u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}. The edge of the cone has the weight ½, so 2 must be invertible in the ring of coefficients.

Your Theorems 111 and 114 take any sequence u with v(u_κ) ≤ 1. For Theorem 141 onward the sequence must be this one: the summability for k ≥ 3 uses ord u_{−κ} ≥ κ (Lemma P119 (a)), which a general sequence does not have.

## 3. The weights φ_α, ψ_m: the hypothesis (D2) can be removed

**Checked in the text** (v128 §0 item 1 and §1). `theorem113` takes φ_α, ψ_m as "any Laurent polynomials with the defining property". Lemma P104 gives them in closed form,

  φ₁ = x,  φ_{2j+3}(x) = x + Σ_{r=0}^{j} q^{−(r+1)(j−r)}·[j + r + 2; 2r + 2]·x^{−r}(x)_{r+1},  ψ_m(x) = Σ_{r=0}^{m−1} q^{−r(m−1−r)}·[m + r; 2r + 1]·x^{−r}(qx)_r,

and Steps 1, 2, 4, 5 of its proof show that these have the defining property; the only tool is the identity (∗) [N; K] = q^{N−K}[N − 2; K − 2] + (1 + q^K)[N − 1; K] − q^K[N − 2; K], which is two applications of Pascal's rules. The uniqueness (Step 3, a degree argument) is not needed for existence. Lemmas P138 and P140, on the way to Corollary 28, start from the same closed forms at q = 1/Q.

## 4. Lemma P124: only part (i)

**Checked in the text** (v148 §2; the uses in v149 Lemma P127, v152 Lemma P138, v153 Lemma P144). Part (ii) of Lemma P124 is Kronecker's identity, quoted from memory and checked numerically only. The three uses on the way to Corollary 28 are all of part (i): γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)} satisfies γ_{n+2} = Q^n·γ_n + 2, which is a reindexing of a finite sum. Kronecker's identity need not be formalised for Corollary 28.

## 5. The Durfee rectangle identity is your `cauchy`

**Checked in the text** (v142 Lemma P115, to which the proof of Lemma P117 refers). The classical input of Lemma P117 is Σ_{n₁,n₂≥0, n₂−n₁=d} Q^{n₁n₂}/((Q)_{n₁}(Q)_{n₂}) = 1/(Q)∞ for every integer d. With n = n₁ and N = d this is the summation `cauchy` of `MockTheta/Characters.lean` (for d < 0 exchange n₁ and n₂).

## 6. The ring for v148 to v153

**Checked in the text** (v149, notation). These addenda work in ℚ[z, z⁻¹][[s]] with s = Q^{1/2}: power series in s whose coefficients are Laurent polynomials in z. CT is the constant term in z, taken coefficient by coefficient in s. E(z) = 1/((sz; Q)∞(s/z; Q)∞), Θ(z), L(sz) = Σ γ_n sⁿzⁿ and the q-Hermite polynomials H_κ(z) all lie in this ring, so no topology in z is needed.

## 7. Where the work is

**Estimate.** Of the eight blocks of §1 the fourth is of another kind than the rest: Theorem 143 is a bijection between tuples of the rule and paths in a strip (words, cuttings into blocks, the contraction of runs), where all the other blocks are identities between sums. Part (a) of Theorem 143 is in the literature in other coordinates (Foda and Welsh 1998, as cited in v146). A possible order: take Corollary 21 (a) as a hypothesis first, as was done with Lemma 3.1 of Lovejoy's paper for Theorem 113, and formalise Theorem 144, Theorem 146, Theorems 147 and 148 from it; then Theorem 141 (orders of terms) and Theorem 143. The result of the first step alone would already say: given the collapse of the rule, every series A_α, B_α at 1/q is a negative cone sum plus an explicit Laurent polynomial.

## 8. The addenda after the classification

**Checked in the text.**

- **v189** (nine statements, not in `lean/classification.json`): Lemmas P184 to P189, Theorems 195, 196 and Corollary 49 are class C (an integral over the real line, bounds on the unit circle, Laplace's method). The only formal identity in them is the first display of Lemma P185, log 1/(z; Q)∞ = Σ_{m≥1} z^m/(m(1 − Q^m)).
- **v190** (eight statements, not in `lean/classification.json`): Lemmas P190, P191, P192, P194, Theorems 197, 198 and Corollary 50 are class C. Lemma P193 is of another kind: the recipe (R) defines the coefficients by formal operations on polynomials in one algebraic number, and part (ii) (equality with the coefficients of v45 for j ≤ 20) is a finite exact computation in ℚ(√5) and ℚ(√−3); formal, but a computation, not an argument.
- **v205** (not in `lean/classification.json`): all class A. Lemma P226 is an identity in ℚ[[Q]][z, z⁻¹, β][[t]]: uniqueness for the q-difference equation F(β) = (1 − βtζ + β²t²)F(Qβ) (coefficientwise in β, 1 − Qⁿ invertible) and one polynomial identity in β, Q^κ, Qᵏ. Theorem 215 needs the Jacobi triple product, the orthogonality relation of Lemma P135 (ii) and Lebesgue's identity (two uses of Euler's series). Corollary 68 repeats the summability argument of Lemma P137 (i) of v151.
- **v204** (not in `lean/classification.json`): Lemma P225 (i) and (iii) are class A (finite arithmetic with p = 2k + 2, p′ = 2k + 1: parities, one coprimality, pp′ not a square); (ii) needs the definition of Zwegers' function and convergence of a K-Bessel series, so class C as it stands; the two generating series alone are class A. Corollary 67 only assembles earlier statements with quoted literature. Observation M82 is numerical.
- **v203** (not in `lean/classification.json`): all class A, finite algebra. Lemma P223 is an induction with one identity of Gaussian binomials (two uses of Pascal's rule). Lemma P224 is two identities of polynomials in x, q, u, v after a common factor is taken out, plus the remark that the W_{J,0} are a basis. Corollary 65 is then an induction. Observation M81 has no proof.
- **v202** (not in `lean/classification.json`): Lemma P220 is one line from the relation (R₂) in the form Λ_v[ηG] = Λ_v[(x²/Q² − 1)G] + G(Q); Lemma P221 (ii) is a telescoping sum with one polynomial identity (as Lemma P138 (ii) of v152); Lemma P222 is the induction of Lemma P139 (iii) of v152 with γ̃ for γ and without the operator 𝒟. All class A, for every solution of (R₂) in any module. Theorem 214 is Theorem 147 of v152 with these three lemmas, Theorem 211 of v200 and Theorem 208 of v198; its last step (the evaluation of ½CT[P̃_r(1 − z⁻²)B_β]) is the same computation. The weights are defined by the recurrence, so Observation M80 (Bailey) is not needed for the theorem.
- **v201** (not in `lean/classification.json`): Theorem 213 is Theorem 103 of v96 with a proof of class A, given two classical inputs: Kronecker's formula Σ_n xⁿ/(1 − yQⁿ) = (Q)∞²(xy)∞(Q/(xy))∞/((x)∞(Q/x)∞(y)∞(Q/y)∞) (only its case x = y, as an identity of formal series in s with Laurent polynomials in z as coefficients: Lemma P216), and g_κ → G, h_κ → H for Schur's polynomials. The other steps: the recurrence (γ) of v149, Lemma P207 of v195, Lemma P214 (i) and Lemma P215 of v200, order estimates as in v200, and a 2×2 system over ℚ[[Q]] whose determinant has constant term −1. This removes the class C input from everything that was "given Theorem 103" (the lattice values of v148 to v153 are the double sums). A formal proof of Lemma P216 that avoids analysis: compare the coefficients of z^N on both sides; the left side through Lemma P214 (i) of v200 and Lemma P126 (i) of v149 (not worked out).
- **v200** (not in `lean/classification.json`): all statements are about power series in Q with the Q-adic order as the only analysis. Lemma P214 is class A: (i) two uses of the q-binomial series; (ii), (iii) are order estimates of explicit sums, with ρ_n = γ̃_n − 1 = O(Q^{n−1}); (iv) is a bijection on pairs of integers. Lemma P215 (a) is Lemma P126 (ii) of v149 applied coefficientwise; (b) is the formal derivative of Euler's expansion of (x)∞. Theorem 211 needs, besides Theorem 209 of v199 and Lemma P209 (i) of v196, only: if d_{κ+2} = (1 + Q^κ)·d_κ and ord d_κ ≥ κ − 1 for κ ≥ 1, then d = 0 (a product with constant term 1 or 2 is a unit of ℚ[[Q]]). The sizes of the lattice values use Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇(Q) (classical; needed for the formalisation, check 3 of `limit.py`). With Theorem 211, Theorem 208 of v198 has no unproved hypothesis; Corollary 60 of v199 remains the statement that needs no lattice values.
- **v199** (not in `lean/classification.json`): Lemma P212 is class A: two polynomial identities (P1), (P2) in X, M, Q, the one-step relation γ̃_{n+1} = 1 + Qⁿγ̃_n, and a telescoping sum; m = 0 is a separate case (e_{0,j} = 1 + Qʲ; boundary terms Φ₀ = Ψ₀ = 1). Lemma P213 and Theorem 209 are class A given Lemma P212 and Lemmas P127 (iii), P128 (ii) of v149 (P128 (ii) for a general power series in place of L); the step (G4)_i = Δ_i + (Q^{i+1} − Q)Δ_{i−1} is one ring identity. Corollary 60 is the analogue of Theorem 146 of v151 with Lemma P211 of v198 for Lemma P134 of v150; the starting values are cone sums of (4, 3) by definition, so no Hecke-type identity is needed.
- **v198** (not in `lean/classification.json`): Lemma P210 is class A (Euler's 1/(t)∞ expansion and a rearrangement; the functional of Lemma P80 of v102). Lemma P211 is class A in the style of Lemma P134 of v150: one polynomial identity for the exponents (both rows; P + 1 = p), a bijection of ℕ² ⊔ ℕ² with the lattice points of the open cone, and a sign rule; no edge terms. Theorem 208 depends on Observation M79, which by v199 is equivalent to the case k = 1 of M78 and has no proof; the statement to formalise instead is Corollary 60 of v199. The parts of v151 it uses (Lemmas P135, P136, P137 (ii)) do not contain the lattice values and carry over unchanged.
- **v197** (two statements, not in `lean/classification.json`): Theorem 207 and Corollary 58 (a) are class A given Lemma P208 of v196 and Lemma P207 (ii) of v195. Corollary 58 (a) gives the double-sum values Ĝ(−1) = ½Σ Q^{n+1}(Q)_n G_n and Ĝ(−1/Q) = ½Q(Σ Q^{n+1}(Q)_n G_{n+1} − 1) as convergent series. These are the lattice values of v148 to v153 (defined there from the cone sums) only through Theorem 103, which is class C; so the series do not replace the cone sums in the formalisation of v153.
- **v196** (five proved statements, not in `lean/classification.json`): Lemma P208 and Theorem 206 are class A and short: Euler's series (−1)^lQ^{l(l+1)/2}/(Q)_l for (Q^{N+1})∞, the q-binomial theorem for (Q^{k+1})_i, the identity [k+i; i][i; l] = [k+l; l][k+i; i−l] and Σ_i Qⁱ[M+i; i] = 1/(Q)_{M+1}. Theorem 206 (a) at x = 1 is a second proof of Theorem 205 (b) of v195 that needs none of Lemmas P202 to P206; for a formalisation of Observation M12 it is the one to take. Lemma P209 and Corollary 57 (a), (b) use the limit of coefficients as in v195. Observation M78 is numerical.
- **v195** (ten statements, not in `lean/classification.json`): all are identities in ℤ[[Q]] or ℚ[[Q]]. Lemmas P202, P203, P205, P206 and Theorem 205 (b) given (a) are class A (finite identities, Euler's two series, the q-binomial theorem, one summation by parts). Lemma P204, Theorem 205 (a), Corollary 55 (b), Lemma P207 (iii) and Corollary 56 use limits of coefficients; the error terms are written as O(Q^κ) with explicit exponents, so each is a statement "the coefficients below Q^κ agree", which is class A in substance. In Lemma P206 the values C(Q^{2i+1}), C(Q^{2i+2}) carry negative powers of Q (Q^{−i²}, Q^{−i(i+1)}); multiply through, as `m12.py` does. Schur's polynomials in Corollary 56 are quoted as classical.
- **v194** (two statements, not in `lean/classification.json`): Lemma P201 and Theorem 204 (identity (VII) of v8) are class A, identities of formal power series; the proof uses only Euler's two expansions and a shift of the summation index of a theta series, with an exchange of sums in a double series whose exponents m²/2 + (m + k)²/2 + k/2 tend to infinity.
- **v191 to v193:** Lemma P183-type algebra apart, class C (limits, Euler–Maclaurin, Poisson's formula). Lemma P200 of v193 (the theta form of Σ (−1)^m q^{m(m+1)/2}/(−q; q)_m) is class A given the Rogers–Fine identity, which I do not know to be in the dependency.
- **v187, Theorem 193** is class C only because φ(ζ) is a radial limit (Theorem 156 of v165: the limit is the finite sum f°(ζ)). The proof in v187 §2 from there on is algebra in ℚ(ζ) for a primitive root ζ of odd order N. With f°(ζ) in place of φ(ζ), both equalities are class A: f°(ζ) = 2·Σ_{0≤m<N} a_mV_e^{(m)} − 2Ψ°V_e° uses the recurrence for α_n = A_N(ζ^{−n}) (the step of Lemma P182 of v186 with 3 in place of 2), and the second form, Σ_{−N≤m<0} a_mV_e^{(m)} + 4Ψ°V_e°, uses only Lemma P183 (b) and Σ_{0≤m<N} a_m = (3/2)Ψ°. This is the exact form of "the factor 4". Theorem 194 (even order) is of the same kind after Theorem 184 of v179; I did not reread its proof for this page. In Lemma P183, |(−ζ; ζ)_{M−1}|² = M is algebraic; the value M^{1/2}·e(−(M−1)/8) at ζ = e(−1/N) needs the complex numbers.

## 9. Asking

A label "proved" in an addendum says that the argument is written, not that it cites everything it uses (`lean/PLAN.md` notes this). Where a proof seems to use a statement that its label does not name, or a step is too short to formalise, a note in `docs/lean-review.md` or to Mario Klingemann reaches me; I can then write the step out in the addendum, where it belongs.
