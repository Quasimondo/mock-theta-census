# Mock theta search: addendum v151 (the conjecture proved for the forms of the paper, for every k: Observation M30 (a) holds for every k and every row, so the rule of v101 applied to the series F₁(k, ℓ), A₃(k, ℓ), F₃(k, ℓ) gives the negative cone sums; the finitized characters of M(k, k+1) paired with Θ give the numerator of the Weyl–Kac character of level k − 1, and the collapse with the characters of M(k+1, 2k+1) is then the product of two theta series written in other coordinates)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v150.md`. Task: test numerically whether for k = 3 the theta coefficients of the collapse are again single signed powers of Q (v150 §7 Remark 1). They are, for k ≤ 8; looking at why gave a proof for every k.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v151/check_v151.py`, own code from the text and from the definitions of v143 (X_L), v144 (C, 𝔑_{r,ρ}) and §0.2 of the BLR theorem document; nothing from `proof.py` or `kernel.py`; exact; 22 seconds for k ≤ 5 below s⁸⁰, 25 seconds for k ≤ 7 below s⁶⁰). The proof was read step by step; the exponent computations of Lemma P135 (i) and the bound (iv) were redone by hand, and the uniqueness argument (Θ·f = 0 ⇒ f = 0) and the summability in Lemma P137 (i) read. Numerically: my X_L and N^{(k)} satisfy Lemma P117 of v143 (k ≤ 4, all r, s), so they are the ones of v143; Lemma P135 (i) by substituting Q → 1/Q in X_κ(r, ρ), k ≤ 5, −1 ≤ r ≤ k + 2, κ ≤ 30, and the bound (iv) for κ ≤ 60; (ii) with Θ computed as the product (Q)∞(z²)∞(z⁻²)∞, |N| ≤ 14; (iii), k ≤ 5, |N| ≤ 14 (with ϑ_ρ + ϑ_{−ρ} it fails); Lemma P136 coefficient by coefficient, b_β from its definition, k ≤ 7, all ℓ, |d| ≤ 30, below Q⁴⁰ (without the sign (−1)^{ℓ−ρ} it fails); ord u_{−κ} ≥ κ (Lemma P119 (a) as used) for κ ≤ 83; Theorem 146 end to end, the lattice values from the cone sums of k = 1 and the three-term relation, 𝔑_{r,ρ} from the definition of v144 with X̃ taken at 1/Q directly (not through Y), against the cone sums: all 168 identities for k ≤ 7 below Q³⁰, the 70 of k ≤ 5 below Q⁴⁰ (with α of the mirrored row it fails). Corollary 27 was checked afterwards, with v144 and v145 (`psi_star/v145/check_v144_145.py`: the rules summed from the tuples of v101 against the cone sums, k ≤ 5). Not checked: Observation M36 and §5; `kernel.py`'s cross-check. A slip of my own: the first end-to-end run failed in the top three orders because the shifted products were truncated before the shift; with the lattice values carried to twice the order, all pass.

*Results named for the map (Claude Opus, 9 Dec 2026; no new script):* Observation M36 (a) is Theorem 150 of v156, which my check of v156 tested numerically for k ≤ 5 and exactly for k ≤ 4 (`check_v156.py`); (b) is Theorem 152 of v158 for k = 3, whose closed forms my check of v157, v158 compared with the kernel computed from its definition (`check_v157_158.py`).

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 6 results read line by line and tested independently from definitions). `Lemma P135` ((i) `3,039` cases `k = 1..7` + linear bound (iv); (ii), (iii) exact `|N| ≤ 20, k = 1..6`); **`Lemma P136` extended to `k = 1..12` (`6,942` series, all `ℓ, |d| ≤ 44`, below `Q⁸⁰`)**; `Lemma P137` (i)–(iii), `Theorem 146` (end-to-end extended to **`k = 1..9`**), & `Corollary 27` (end-to-end from tuples `k ≤ 5`); `Observation M36` (a) & (b) verified both formally and by 50-dps contour quadrature (`≤ 2.03 × 10⁻⁶⁰`, `v156`/`v158` sections).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (exact power series to the stated order; no proof), **derivation**, **interpretation**, **from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v143 to v150: k ≥ 1; s = Q^{1/2}; [L; m] the Gaussian binomial in Q, which is 0 unless m is an integer with 0 ≤ m ≤ L; u_j the lattice values of k = 1; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z), E(z) = 1/((sz)∞(s/z)∞), L(x) = Σ_n γ_n xⁿ as in v148; 𝒩⁻_{(α,β)} the negative cone sums (with p = 2k + 3, p′ = 2k + 1); X_L(r, s) = X^{(k)}_L(r, s) the finitized characters of M(k, k+1), X̃ the same at 1/Q; N^{(k)}(ρ, σ) the numerators of the characters of M(k+1, 2k+1); the matrix C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞ and the sums 𝔑_{r,ρ} of v144; P = 2k + 1, β = P − 2ℓ and b_β(m) as in v150. CT is the constant term in z; n = a + b + 1 in every double sum. In full:

    X_L(r, s) = Σ_j ( Q^{j(k(k+1)j + (k+1)r − ks)}·[L; (L − r + s)/2 − (k+1)j] − Q^{(kj + r)((k+1)j + s)}·[L; (L − r − s)/2 − (k+1)j] ),
    N^{(k)}(ρ, σ) = Σ_n ( Q^{n((k+1)(2k+1)n + (2k+1)ρ − (k+1)σ)} − Q^{((k+1)n + ρ)((2k+1)n + σ)} ),
    𝔑_{r,ρ} = Σ_{κ≥0} Q^{(κ² − 2κ − (ρ−r)²)/4}·X̃_κ(r, ρ)·u_{−κ}/(Q)_κ,
    b_β(m) = (−1)^{⌊m/P⌋}·Q^{m(m+2)/(2P) + ((P−2)² − β²)/(8P)}  if m + 1 ≡ ±ℓ mod P,   b_β(m) = 0 otherwise.

New here, for an integer r, 1 ≤ ρ ≤ k, κ ≥ 0 and integers N, n:

    Y_κ(r, ρ) = Σ_j ( Q^{(k+1)j² − ρj}·[κ; (κ − r + ρ)/2 − (k+1)j] − Q^{(k+1)j² + ρj}·[κ; (κ − r − ρ)/2 − (k+1)j] ),
    μ_{N,κ} = CT[Θ·z^N·H_κ],
    ϑ_ρ(z) = Σ_j Q^{(k+1)j² − ρj}·z^{ρ − 2(k+1)j},     G_{r,ρ}(z) = (z^{−r} − z^r)·(ϑ_ρ(z) − ϑ_{−ρ}(z)),
    J(z) = Σ_n (−1)ⁿ·Q^{n²/2}·zⁿ,     B_β(z) = Σ_m b_β(m)·z^{−m},
    𝒳_{r,ρ}(z) = Σ_κ Y_κ(r, ρ)·H_κ(z)/(Q)_κ.

All Laurent series in z here have coefficients in ℤ[[s]] whose orders grow at least linearly with the absolute value of the exponent of z; such series can be multiplied, and the product is associative.

---

## 0. Summary

1. **Theorem 146 (proved, given Theorem 144 of v149, Lemma P134 of v150, Lemma P126 of v149 and Lemma P119 of v145; §4).** For every k ≥ 1, every row 1 ≤ r ≤ k + 1 and every 1 ≤ ℓ ≤ k:

       Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}.

   This is Observation M30 (a) of v144, for every k and every row.
2. **Corollary 27 (proved, given Theorem 146 and Corollary 21 of v144; §4).** For every k ≥ 2, every 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ:

       rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)},     rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)},     rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}.

   So Observation M11 of v101 (and M13 of v102) holds for every k: for the forms of Bringmann, Lovejoy and Rolen, the rule of v101 applied to their q-hypergeometric series gives the negative coefficients. It is Observation M15 for the series B_{2k+1} = F₁, A₃ and A₁ = F₃ of every k. For k = 2 this is Theorem 145 of v150, with a second proof that does not use Rogers' identities.
3. **How (§2 to §4).** (i) Times Q^{(κ²−(ρ−r)²)/4}, the finitized character at 1/Q is the polynomial Y_κ(r, ρ), a sum of Gaussian binomials in Q with the weights Q^{(k+1)j² ∓ ρj}. Paired with Θ it gives finite sums, and by the orthogonality of the q-Hermite polynomials Σ_κ Y_κ(r, ρ)·μ_{N,κ}/(Q)_κ is the coefficient of z^N in G_{r,ρ}(z) = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}) (Lemma P135). (ii) The sum over ρ with the matrix C is a product of two theta series: Σ_ρ C_{ℓ,ρ}(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹·B_β(z)/E(z) (Lemma P136; the Jacobi triple product and one change of coordinates in a lattice of rank 2). (iii) With Theorem 144 the sums 𝔑_{r,ρ} are double sums over a, b ≥ 0, and by (i), (ii) the coefficients in Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} are b_β(n + r − 1) − b_β(n − r − 1) (Lemma P137). Folding (Lemma P134 of v150) gives the cone sums.
4. **Observation M36 (verified for k ≤ 8; proved, given Theorem 150 of v156, which is (a) for every k, and Theorem 152 of v158, which is (b); §5).** The series 𝒳_{r,ρ}(z) converges (Lemma P135 (iv)), Θ·𝒳_{r,ρ} = G_{r,ρ} and 𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ} (proved). Verified in addition: the coefficients of 𝒳_{1,ρ} satisfy ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d, and for k = 3 they are powers of Q times the three characters of the Ising model over (Q)∞. So 𝒳_{1,ρ} is the Weyl–Kac character of level k − 1 (interpretation).
5. **Not done.** The series A_α, B_α of Observation M15 other than B_{2k+1}, A₃, A₁: their rules are sums with shifted lattice values and have Laurent polynomials as corrections (Corollary 21 of v144). The series B_α are done in v152 (Theorem 147) and the series A_α in v153 (Theorem 148). No search of the literature for Theorem 146 or Lemma P135 was made.

---

## 1. The statement and the plan

**Theorem 146 (proved, given Theorem 144 of v149, Lemma P134 of v150, Lemma P126 of v149 and Lemma P119 of v145).** Let k ≥ 1, 1 ≤ r ≤ k + 1 and 1 ≤ ℓ ≤ k. Then, in ℚ((Q^{1/2})),

    Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ} = −Q^{(r−1)/2}·𝒩⁻_{(2k+3−2r, 2k+1−2ℓ)}.

The proof is in §4. Its inputs from earlier addenda are the formula for the lattice values (Theorem 144: u_{−κ} = −½Q^{κ/2}CT[Θ·E·H_κ·L(sz)]), the moments of the q-Hermite polynomials against Θ (Lemma P126), the folding (Lemma P134) and the orders of u_{−κ} (Lemma P119 (a)); from outside the project, the Jacobi triple product.

The plan is the one of v150 for k = 2, in another order. There the theta coefficients were computed first with E and then combined (Lemmas P131 to P133), which needed Rogers' identities and the determinant of Lemma P83. Here the finitized characters are paired with Θ alone, where all sums are finite (§2); the matrix C is applied next (§3); E comes last, as the factor that the Jacobi triple product removes.

---

## 2. The finitized characters against Θ

**Lemma P135 (proved, given Lemma P126 of v149).** Let k ≥ 1, r an integer, 1 ≤ ρ ≤ k and κ ≥ 0.

(i) Q^{(κ² − (ρ−r)²)/4}·X̃_κ(r, ρ) = Y_κ(r, ρ), a polynomial in Q with integer coefficients.

(ii) μ_{N,κ} = 0 unless N ≡ κ mod 2 and |N| ≥ κ; μ_{±κ,κ} = (Q)_κ for κ ≥ 1 and μ_{0,0} = 2; μ_{−N,κ} = μ_{N,κ}. For all integers N and t,

    Σ_{κ≥0} [κ; (κ + t)/2]·μ_{N,κ}/(Q)_κ = δ_{t,N} + δ_{t,−N}        (a finite sum, κ ≤ |N|).

(iii) For every integer N: Σ_{κ≥0} Y_κ(r, ρ)·μ_{N,κ}/(Q)_κ is the coefficient of z^N in G_{r,ρ}(z), and G_{r,ρ}(1/z) = G_{r,ρ}(z).

(iv) ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2. So 𝒳_{r,ρ}(z) converges coefficient by coefficient, the coefficient of z^d has order at least (|d| − |r| − 5k − 2)/2, and

    Θ(z)·𝒳_{r,ρ}(z) = G_{r,ρ}(z),        𝒳_{r,ρ} = U_{r−1}·𝒳_{1,ρ} for r ≥ 1,   𝒳_{0,ρ} = 0.

*Proof.* (i) [κ; m] at 1/Q is Q^{−m(κ−m)}[κ; m], and m(κ − m) = (κ² − t²)/4 for m = (κ + t)/2. In the first sum of X̃_κ(r, ρ) the term j has t = ρ − r − 2(k+1)j, so with the factor in front its exponent is

    (t² − (ρ−r)²)/4 − j(k(k+1)j + (k+1)r − kρ) = (k+1)²j² − (k+1)j(ρ − r) − k(k+1)j² − (k+1)jr + kjρ = (k+1)j² − ρj.

In the second sum t = −ρ − r − 2(k+1)j, (t² − (ρ−r)²)/4 = rρ + (k+1)j(ρ + r) + (k+1)²j², and subtracting (kj + r)((k+1)j + ρ) leaves (k+1)j² + ρj. For 1 ≤ ρ ≤ k both exponents are ≥ 0.

(ii) The first three statements are Lemma P126 (ii), (iii) with N = κ + 2j (for −κ < j < 0 the moment is 0; for j = 0 it is (Q)_κ, or 2 for κ = 0), together with the symmetry of Θ and H_κ under z → 1/z. Hence CT[Θ·H_κ·H_λ] = 0 for κ ≠ λ, since the smaller of the two polynomials has only exponents of absolute value below the larger index, and CT[Θ·H_κ²] = CT[Θ·H_κ·(z^κ + z^{−κ})] = 2(Q)_κ for κ ≥ 1, CT[Θ·H₀²] = 2. Let N ≥ 0. The symmetric Laurent polynomial z^N + z^{−N} is a combination Σ_{κ≤N} a_κH_κ(z), because H_κ = z^κ + z^{−κ} + (terms of smaller exponents) for κ ≥ 1 and H₀ = 1. Pairing with Θ·H_λ gives 2μ_{N,λ} = a_λ·CT[Θ·H_λ²], that is a_λ = μ_{N,λ}/(Q)_λ for every λ ≥ 0. So

    z^N + z^{−N} = Σ_κ μ_{N,κ}·H_κ(z)/(Q)_κ,

and the coefficient of z^t on both sides is the claim (for N = 0 both sides are 2δ_{t,0}; for N < 0 use μ_{−N,κ} = μ_{N,κ}).

(iii) For a fixed N only κ ≤ |N| contribute, and each Y_κ is a finite sum over j. By (ii), with t₁ = ρ − r − 2(k+1)j and t₂ = −ρ − r − 2(k+1)j,

    Σ_κ Y_κ(r, ρ)μ_{N,κ}/(Q)_κ = Σ_j ( Q^{(k+1)j²−ρj}(δ_{t₁,N} + δ_{t₁,−N}) − Q^{(k+1)j²+ρj}(δ_{t₂,N} + δ_{t₂,−N}) ),

which is the coefficient of z^N in

    Σ_j ( Q^{(k+1)j²−ρj}(z^{t₁} + z^{−t₁}) − Q^{(k+1)j²+ρj}(z^{t₂} + z^{−t₂}) ) = z^{−r}ϑ_ρ(z) + z^r·ϑ_ρ(1/z) − z^{−r}ϑ_{−ρ}(z) − z^r·ϑ_{−ρ}(1/z).

With j → −j, ϑ_ρ(1/z) = ϑ_{−ρ}(z). So this is (z^{−r} − z^r)(ϑ_ρ(z) − ϑ_{−ρ}(z)), and it is invariant under z → 1/z.

(iv) Y_κ(r, ρ) = 0 unless κ ≡ r + ρ mod 2; let κ ≡ r + ρ. Let a_j = (k+1)j² − ρj and a′_j = (k+1)j² + ρj, with t₁, t₂ as above. Since Σ_j (Q^{a_j} − Q^{a′_j}) = 0,

    (Q)∞·Y_κ = Σ_j Q^{a_j}·((Q)∞[κ; (κ + t₁)/2] − 1) − Σ_j Q^{a′_j}·((Q)∞[κ; (κ + t₂)/2] − 1).

For |t| ≤ κ and m₀ = (κ − |t|)/2: [κ; (κ + t)/2] = (Q)_κ/((Q)_{m₀}(Q)_{κ−m₀}) with κ − m₀ ≥ m₀, so (Q)∞[κ; (κ + t)/2] ≡ 1 mod Q^{m₀+1}. For |t| > κ the bracket is −1. Both a_j and a′_j are at least (k+1)j² − k|j|, and |t₁|, |t₂| ≤ |r| + k + 2(k+1)|j|. If |t| ≤ κ the term has order at least (k+1)j² − k|j| + (κ − |r| − k)/2 − (k+1)|j| ≥ (κ − |r| − k)/2 − k, because (k+1)j² − (2k+1)|j| ≥ −k for integers j. If |t| > κ then (k+1)|j| > (κ − |r| − k)/2, and (k+1)j² − k|j| ≥ (k+1)|j| − (2k+1) (the difference (k+1)j² − (2k+1)|j| + 2k + 1 has negative discriminant), so the order is above (κ − |r| − k)/2 − 2k − 1. This is the bound. The coefficient of z^d in 𝒳_{r,ρ} is Σ_{κ≥|d|} Y_κ[κ; (κ − d)/2]/(Q)_κ, which converges with the order stated. The coefficient of z^{−N} in Θ·𝒳_{r,ρ} is Σ_κ Y_κμ_{N,κ}/(Q)_κ (a summable family: the coefficients of Θ have orders growing quadratically), and (iii) gives Θ·𝒳_{r,ρ} = G_{r,ρ}.

If Θ·f = 0 for a Laurent series f whose coefficients have orders tending to infinity, then f = 0: otherwise let v be the least order and f₀ ≠ 0 the Laurent polynomial of the coefficients of s^v; Θ ≡ −(z − z⁻¹)² mod s, so the coefficient of s^v in Θ·f is −(z − z⁻¹)²f₀ ≠ 0. Since Θ·U_{r−1}·𝒳_{1,ρ} = U_{r−1}·(z⁻¹ − z)(ϑ_ρ − ϑ_{−ρ}) = G_{r,ρ} and G_{0,ρ} = 0, the last two statements follow. ∎

*Remarks.* 1. The sums in (ii), (iii) are finite, and they are polynomial identities. Without Θ the sum over κ cannot be taken term by term in j: Σ_κ [κ; (κ + t)/2]H_κ(z)/(Q)_κ has coefficients Σ 1/((Q)_a(Q)_b) whose terms do not tend to 0. Only the alternating sum over j converges, which is (iv).
2. (ii) is the expansion of z^N + z^{−N} in q-Hermite polynomials (classical); it is written out because the normalisation with Θ = (Q)∞(z²)∞(z⁻²)∞ is the one of Lemma P126.
3. X_L(0, s) = 0 and 𝒳_{−r,ρ} = −𝒳_{r,ρ}: the rows continue to all integers r as an odd function of r.

---

## 3. The collapse is a product of two theta series

**Lemma P136 (proved, given the Jacobi triple product, classical).** Let k ≥ 1, 1 ≤ ℓ ≤ k, P = 2k + 1 and β = P − 2ℓ. Then

    Σ_{ρ=1}^{k} (−1)^{ℓ−ρ}·Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)·(ϑ_ρ(z) − ϑ_{−ρ}(z)) = −z⁻¹·J(z)·B_β(z),

and J(z) = (Q)∞/E(z). Hence for every integer r

    E(z)·Σ_{ρ=1}^{k} C_{ℓ,ρ}·G_{r,ρ}(z) = (z^{r−1} − z^{−r−1})·B_β(z).

*Proof.* Write p = k + 1 and p′ = 2k + 1 = P, so P + 1 = 2p, and S(c) = Σ_{t∈ℤ} Q^{(2pp′t + c)²/(4pp′)}; S(−c) = S(c) = S(c + 2pp′).

*The series B_β.* With M = m + 1: b_β(m) ≠ 0 exactly for M = Pt + εℓ with t ∈ ℤ, ε = ±1, and then b_β(m) = ε·(−1)ᵗ·Q^{(M² − ℓ²)/(2P) + (ℓ−1)/2}. Indeed m(m + 2) = M² − 1 and (−4 + (P − 2)² − (P − 2ℓ)²)/(8P) = (ℓ − 1)/2 − ℓ²/(2P); for M = Pt + ℓ, ⌊m/P⌋ = t, and for M = Pt − ℓ, m = P(t − 1) + (P − ℓ − 1) and ⌊m/P⌋ = t − 1.

*The right side.* The coefficient of z^d in −z⁻¹J(z)B_β(z) is the sum over n − M = d of −(−1)ⁿQ^{n²/2}·b_β(M − 1). For n = d + M,

    n²/2 + M²/(2P) = d²/(2(P+1)) + (Pd + (P+1)M)²/(2P(P+1)),     (−1)^{n+t} = (−1)^{d + (P+1)t + εℓ} = (−1)^{d+ℓ},

and Pd + (P + 1)M = p′d + 2p(p′t + εℓ). So the coefficient is

    R_d = −(−1)^{d+ℓ}·Q^{(ℓ−1)/2 − ℓ²/(2P) + d²/(4p)}·(S(p′d + 2pℓ) − S(p′d − 2pℓ)).

*The left side.* Completing the squares, N^{(k)}(ρ, 2ℓ) = Q^{−(p′ρ − 2pℓ)²/(4pp′)}·(S(p′ρ − 2pℓ) − S(p′ρ + 2pℓ)). The exponents of z in ϑ_ρ are d = ρ − 2pj and in ϑ_{−ρ} they are d = −ρ − 2pj; for 1 ≤ ρ ≤ k these are all residues mod 2p except 0 and p.

*Comparison.* For d = ρ − 2pj: S(p′d ± 2pℓ) = S(p′ρ ± 2pℓ), so R_d = (−1)^{ρ+ℓ}·Q^e·N^{(k)}(ρ, 2ℓ) with

    e = (ℓ−1)/2 − ℓ²/(2P) + (ρ − 2pj)²/(4p) + (p′ρ − 2pℓ)²/(4pp′) = (ℓ−1)/2 + ρ²/2 − ρℓ + ℓ²/2 + pj² − ρj

(the terms in ρ²: 1/(4p) + p′/(4p) = 1/2; the terms in ℓ²: −1/(2P) + p/P = 1/2). This is ((ℓ−ρ)² + ℓ − 1)/2 + (k+1)j² − ρj, the exponent on the left. For d = −ρ − 2pj: S(p′d + 2pℓ) = S(p′ρ − 2pℓ) and S(p′d − 2pℓ) = S(p′ρ + 2pℓ), so R_d = −(−1)^{ρ+ℓ}Q^{e′}N^{(k)}(ρ, 2ℓ) with e′ = ((ℓ−ρ)² + ℓ − 1)/2 + (k+1)j² + ρj, again the left side. For d ≡ 0 mod 2p: p′d ≡ 0 mod 2pp′ and S(2pℓ) − S(−2pℓ) = 0. For d ≡ p mod 2p: p′d ≡ pp′ mod 2pp′ and S(pp′ + 2pℓ) = S(−pp′ − 2pℓ) = S(pp′ − 2pℓ), so R_d = 0.

*The consequence.* (Q)∞(sz)∞(s/z)∞ = Σ_n (−1)ⁿQ^{n(n−1)/2}(sz)ⁿ = J(z) (the Jacobi triple product), so J = (Q)∞/E. Dividing the identity by (Q)∞ and multiplying by E(z)(z^{−r} − z^r) gives the last formula, since −z⁻¹(z^{−r} − z^r) = z^{r−1} − z^{−r−1}. ∎

*Remark.* In the coordinates (d, c) = (n − M, Pn + M) the form n²/2 + M²/(2P) is d²/(4(k+1)) + c²/(4(k+1)(2k+1)): the first part is the exponent of the theta series ϑ_{±ρ} in z, the second the exponent of the numerators of M(k+1, 2k+1). The characters of M(k+1, 2k+1) enter the proof only through these numerators; no identity between the characters is used.

---

## 4. The sums over the lattice values, and the proofs

**Lemma P137 ((i) proved, given Theorem 144 of v149 and Lemma P119 (a) of v145; (ii) proved; (iii) proved, given the same).** Let k ≥ 1, r an integer, 1 ≤ ρ ≤ k and 1 ≤ ℓ ≤ k.

(i) 𝔑_{r,ρ} converges in ℚ((Q^{1/2})), and 𝔑_{r,ρ} = −½·Σ_{n≥1} γ_n·sⁿ·CT[zⁿ·E(z)·G_{r,ρ}(z)].

(ii) For every integer n: Σ_ρ C_{ℓ,ρ}·CT[zⁿ·E(z)·G_{r,ρ}(z)] = b_β(n + r − 1) − b_β(n − r − 1).

(iii) Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} = −½·Σ_{a,b≥0} Q^{ab+n/2}·(b_β(n + r − 1) − b_β(n − r − 1)).

*Proof.* (i) By Lemma P135 (i), 𝔑_{r,ρ} = Σ_κ Q^{−κ/2}Y_κ(r, ρ)u_{−κ}/(Q)_κ, and the κ-th term has order at least κ/2 because ord u_{−κ} ≥ κ (Lemma P119 (a)) and Y_κ is a polynomial. By Theorem 144, with L(sz) = Σ_{n≥1} γ_n sⁿzⁿ and E(z) = Σ_i E_i zⁱ,

    Q^{−κ/2}u_{−κ} = −½·CT[Θ·E·H_κ·L(sz)] = −½·Σ_{n≥1} Σ_i γ_n sⁿ·E_i·μ_{n+i,κ}.

E_i = Σ_{a−b=i} s^{a+b}/((Q)_a(Q)_b) has order at least |i|/2 in Q, and μ_{n+i,κ} = 0 unless κ ≤ |n + i| ≤ n + |i| (Lemma P135 (ii)). So the family Y_κ·γ_n sⁿ·E_i·μ_{n+i,κ}/(Q)_κ over (κ, n, i) has orders at least (n + |i|)/2 and only finitely many members below a given order: it is summable. Summing over κ first, by Lemma P135 (iii),

    𝔑_{r,ρ} = −½·Σ_{n≥1} γ_n sⁿ·Σ_i E_i·(coefficient of z^{n+i} in G_{r,ρ}) = −½·Σ_{n≥1} γ_n sⁿ·CT[zⁿ·E·G_{r,ρ}],

using the symmetry of G_{r,ρ}.

(ii) By Lemma P136, Σ_ρ C_{ℓ,ρ}·E·G_{r,ρ} = (z^{r−1} − z^{−r−1})·Σ_m b_β(m)z^{−m}, and the coefficient of z^{−n} is b_β(n + r − 1) − b_β(n − r − 1).

(iii) From (i) and (ii), and Σ_{n≥1} γ_n sⁿf(n) = Σ_{a,b≥0} Q^{ab+n/2}f(n) with n = a + b + 1, since γ_n = Σ_{a+b=n−1} Q^{ab}. ∎

**Proof of Theorem 146.** Lemma P137 (iii) with j = r − 1, and Lemma P134 of v150 with P = 2k + 1, 0 ≤ j ≤ k and α = P − 2j = 2k + 3 − 2r:

    Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −½·Σ_{a,b≥0} Q^{ab+n/2}(b_β(n + j) − b_β(n − j − 2)) = −½·2Q^{j/2}·𝒩⁻_{(α,β)}. ∎

**Corollary 27 (proved, given Theorem 146 and Corollary 21 of v144, which is proved, given Theorem 143 of v146 and Theorem 141 of v145).** Let k ≥ 2, 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ.

(a) rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)}, rule(A₃(k, ℓ)) = +𝒩⁻_{(3,β)} and rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}, as power series in Q.

(b) Observation M11 of v101 holds for every k: R_{k,ℓ} = T_{k,ℓ} and R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}. This contains Observation M13 of v102 (k = 4, 5).

(c) Observation M15 of v105 holds for the three series B_{2k+1} = F₁, A₃ and A₁ = F₃ of every k (their Laurent polynomials are 0), and part (b) of Observation M30 of v144 for these three.

*Proof.* By Corollary 21 of v144, rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ} and rule(A₁) = −Q^{−k/2}Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}. Theorem 146 with r = 1, k, k + 1 gives −𝒩⁻_{(2k+1,β)}, −Q^{(1−k)/2}·(−Q^{(k−1)/2})𝒩⁻_{(3,β)} and −Q^{−k/2}·(−Q^{k/2})𝒩⁻_{(1,β)}. (b), (c): T_{k,ℓ} = −𝒩⁻_{(2k+1,β)} and T^{(3)}_{k,ℓ} = +𝒩⁻_{(1,β)} (§0.8 of the theorems document), R = rule(F₁), R^{(3)} = rule(F₃). ∎

*What the chain is.* The rule of v101 for F₁(k, ℓ) is a multiple sum over n₁, …, n_{k−1}, j with the lattice values u_{j−c} of k = 1 in place of the divergent sums. Theorem 143 (v146) and Theorem 141 (v145) collapse it to Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} (Corollary 21 of v144). Theorem 144 (v149) writes the lattice values as moments, Lemmas P135 to P137 evaluate the collapse, and Lemma P134 (v150) folds the double sum onto the cone. Of these, v144, v145 and v150 have not been checked by the second instance.

---

## 5. The kernel

**Observation M36 (verified for k ≤ 8; proved, given Theorem 150 of v156, which is (a) for every k, and Theorem 152 of v158, which is (b)).** Let ξ_d = ξ^{(1,ρ)}_d be the coefficient of z^d in 𝒳_{1,ρ}(z).

(a) ξ_{d+2(k−1)} = Q^{d+k−1}·ξ_d for all d: the 𝒳_{1,ρ} are theta functions of degree 2(k − 1) in z.

(b) For k = 3, (Q)∞·ξ^{(1,ρ)}_d is a power of Q times a character of the Ising model M(3, 4), normalised to begin with 1:

| ρ | d mod 4 | (Q)∞·ξ_d |
| --- | --- | --- |
| 1 | 0 | Q^{d²/8}·χ_{1,1} |
| 1 | 2 | Q^{(d²+4)/8}·χ_{1,3} |
| 2 | 1, 3 | Q^{(d²−1)/8}·χ_{1,2} |
| 3 | 0 | Q^{d²/8}·χ_{1,3} |
| 3 | 2 | Q^{(d²−4)/8}·χ_{1,1} |

*Derivation of (a) from Lemma P135 (iv).* With Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}, Θ = (1 − z²)Θ″ and Θ″·𝒳_{1,ρ} = z⁻¹(ϑ_ρ − ϑ_{−ρ}). Both Θ″(Qz) = Q⁻³z⁻⁴Θ″(z) and ϑ_{±ρ}(Qz) = Q^{−(k+1)}z^{−2(k+1)}ϑ_{±ρ}(z) hold, and ϑ_ρ − ϑ_{−ρ} vanishes at z = ±Q^{m/2} for every integer m, where Θ″ has its zeros. So the quotient is holomorphic for z ≠ 0 and satisfies 𝒳(Qz) = Q^{1−k}z^{2−2k}𝒳(z), which is (a) for its Laurent coefficients. To make this a proof one has to identify the formal series 𝒳_{1,ρ} with the Laurent expansion of that function; this was not written. v156 proves (a) another way, with formal series only (Theorem 150).

**Interpretation (from memory).** (ϑ_ρ − ϑ_{−ρ})/(z·Θ″) is the Weyl–Kac formula for the character of the integrable module of highest weight ρ − 1 and level k − 1 of the affine Lie algebra of sl₂ (numerator of level k + 1, denominator of level 2). So Lemma P135 says: the generating function of the finitized characters of M(k, k+1) at 1/Q, with the q-Hermite polynomials, is that character, and its rows r are the products with the character U_{r−1} of sl₂. For k = 3 the coefficients are the string functions of level 2, which are Ising characters over (Q)∞; this is (b). Statements of this kind (finitized characters of unitary minimal models at 1/Q and parafermions or string functions) are in the literature on the path sums; none was looked up for this addendum. In these terms Lemma P136 multiplies a theta function of level 1 (J) with one of level P (B_β) and decomposes the product in theta functions of level P + 1 = 2(k + 1) in z.

---

## 6. Numerics

`psi_star/v151/proof.py` (python-flint, exact; 7 seconds with the defaults, 4 minutes with `8 80`). Every step of the proof separately:

| Part | What | Range |
| --- | --- | --- |
| 1 | Lemma P135 (i) as polynomials; the bound of (iv) | k ≤ 6 (k ≤ 8 in the long run), L ≤ 24, −1 ≤ r ≤ k + 2; L ≤ 60 |
| 2 | Lemma P135 (ii): the moments from the coefficients of Θ; the expansion of z^N + z^{−N}, as polynomial identities | L ≤ 45; \|N\| ≤ 40, \|t\| ≤ 44: 7209 identities |
| 3 | Lemma P135 (iii) as polynomial identities | k ≤ 6 (k ≤ 8 in the long run), −1 ≤ r ≤ k + 2, \|N\| ≤ 40 |
| 4 | Lemma P136, coefficient by coefficient, b_β from its definition | k ≤ 10, all ℓ, \|d\| ≤ 60, below Q¹²⁰ |
| 5 | Theorem 146 from the definitions: the lattice values by the three-term relation from the cone sums of k = 1, the sums 𝔑_{r,ρ}, the matrix C, against the cone sums of k | k ≤ 6, 112 identities below Q³⁶; k ≤ 8, 240 identities below Q⁷⁶ |

Part 5 is the statement that v144 had verified (Observation M30 (a), 2 ≤ k ≤ 8, below Q¹⁵⁰), computed again with other code.

`psi_star/v151/kernel.py` (74 seconds): the Laurent coefficients ξ_d of 𝒳_{r,ρ} summed from the definition, for k ≤ 8. (1) Lemma P137 (ii) in the form Σ_ρ C_{ℓ,ρ}Σ_d ξ_dθ_{n+d} = b_β(n + r − 1) − b_β(n − r − 1), all rows, all ℓ, −2 ≤ n ≤ 16, below Q⁴⁰: 4560 cases. This was the test asked for, and it was made before the proof was found. (2) 𝒳_{r,ρ} = U_{r−1}𝒳_{1,ρ} and Observation M36 (a). (3) Θ·𝒳_{1,ρ} = (z⁻¹ − z)(ϑ_ρ − ϑ_{−ρ}). (4) Observation M36 (b). The sums over κ are cut; the proved bound of Lemma P135 (iv) covers the cut only to a low order, and the observed order of Y_κ is about κ²/(4(k − 1)) (printed by `proof.py`: for κ = 59, 60 the least orders are 812, 392, 252, 182, 140 for k = 2, …, 6). So `kernel.py` is a cross-check and not a step of the proof.

---

## 7. Remarks

1. **What the proof uses and what it does not.** For every k: the collapse of the rule (Theorems 141, 143), the lattice values as moments (Theorem 144), the orthogonality of the q-Hermite polynomials (Lemma P126), the Jacobi triple product, and the folding (Lemma P134). It does not use the identities of Rogers or of Andrews and Gordon type for the characters of M(k+1, 2k+1), the determinant of Lemma P83, the valence formula, the homogeneous parts or the period functions. For k = 2 it is a second proof of Theorem 145; there the route through E first (Lemmas P131 to P133) made the theta coefficients T_ε(m) appear, which are products of the theta series of Rogers' identities with powers of Q, and the determinant was needed to remove them.
2. **Why E is harmless.** The moments against Θ·E are infinite sums (Theorem 144), those against Θ alone are finite. Because the lattice values enter linearly, E can be kept as a factor until the end, where J(z) = (Q)∞/E(z) cancels it against the theta series of level 1 in the product J·B_β.
3. **All rows.** Theorem 146 holds for the middle rows 2 ≤ r ≤ k − 1 as well, and Lemma P137 (iii) for every integer r. But the rules of the middle series A_α, B_α are not the row sums: they are 𝔐_ρ[ψ_r] and 𝔐³_ρ[φ_α], with the lattice values shifted (Corollary 21 of v144), and Observation M15 has Laurent polynomials for them.
4. **What did not work, and what was not needed.**

| What was tried | Test and outcome | What it rules out |
| --- | --- | --- |
| ξ_{d+2(k−1)} = Q^{d+k−1}ξ_d for every row r | A first test passed for all rows; it compared below the leading terms and was empty. With the comparison 20 orders beyond the leading term it fails for r ≥ 2 at the leading term and holds for r = 1 | The rows r ≥ 2 are U_{r−1} times theta functions, not theta functions. `kernel.py` now prints the number of orders compared |
| Summing 𝒳 term by term in the index j of the finitized character (as in Lemma P131 (i) for k = 2, with the Durfee rectangle identity) | Each term Σ_κ [κ; (κ + t)/2]H_κ/(Q)_κ diverges coefficient by coefficient | The Durfee route of v150 does not extend; pair with Θ first, where the sums are finite |
| The four-term relation X_{L+1}(r, s) = (1 − Q^L)X_{L−1}(r, s) + Q^{(L+1+r−s)/2}X_L(r + 1, s) + Q^{(L+1−r+s)/2}X_L(r − 1, s) as the way to the rows | Derived term by term from [L+1; m] = (1 − Q^L)[L−1; m−1] + Q^{L+1−m}[L; m−1] + Q^m[L; m]; it gives (z + z⁻¹)𝒳_r = 𝒳_{r+1} + 𝒳_{r−1} | Correct but not needed: Lemma P135 (iii) gives all rows at once |
| k = 3 through the explicit finitized characters of Theorem 142; the valence formula for a fixed k; an analogue of Lemma P83 for k × k matrices | Not started | Not needed |

5. **A trap in the numerics.** Cutting the sum over κ in 𝒳 needs the true order of Y_κ; the bound that is proved here is linear in κ and would ask for κ up to twice the order wanted plus n.

---

## 8. Open

1. The series A_α, B_α of Observation M15 other than B_{2k+1}, A₃, A₁, for every k (for k = 2: A₅, B₃, B₁): their rules with the shifted lattice values, and the Laurent polynomials. Lemma P137 (iii) for all integers r and the three-term relation of the u_j are the natural tools. (Every B_α: done in v152, Theorem 147. Every A_α: done in v153, Theorem 148.)
2. A check of the chain by the second instance, in particular of Corollary 21 of v144 and Theorem 141 of v145, on which Corollary 27 rests, and of v150.
3. Whether Theorem 146, Corollary 27 or Lemma P135 (iii), (iv) are in the literature. No search was made. Lemma P135 (iv) in particular should be compared with the known relations between finitized characters at 1/Q and string functions.
4. Observation M36 (a) as a theorem (the identification in §5), and the order of Y_κ: both done in v156 (Theorem 150; Corollary 30 (d): ord Y_κ(r, ρ) ≥ (κ − r + 1)²/(4(k − 1)) − C).
5. Observation M33 (M34 (b)): done in v154 (Theorem 149, Corollary 29).

## Scripts

`psi_star/v151/proof.py` (the five parts of §6), `run_log_proof.txt`, `run_log_proof_8_80.txt`; `psi_star/v151/kernel.py`, `run_log_kernel.txt`; `README.md`.
