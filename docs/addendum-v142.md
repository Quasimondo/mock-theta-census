# Mock theta search: addendum v142 (k = 4: the coefficients of the collapse are the finitized characters of the minimal model M(4,5); Observation M28 proved: the sixteen coefficient series are the characters of M(5,9), and their determinant is Q⁻¹ by the Macdonald identity of type C₄)

Session of 5 to 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v141.md`, which had found Observation M28 numerically. Another model (ChatGPT) took a first step towards a proof: it summed the systems of Theorems 131 and 132 against the weights Q^{m²}/(Q)_{2m} and Q^{m²+m}/(Q)_{2m+1} and obtained q-difference systems for the generating functions (§6, with two factors corrected here). While that step was checked here, the coefficient sequences turned out to be Bailey pairs with one monomial at each index; the identification with the finitized characters, the proofs and the determinant were done here without the other model.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v142/check_v142.py`, own code from v101, v136–v138 and this text; nothing from the scripts of v136–v142; exact Laurent polynomials and power series). Lemma P114 (a)–(e) for L ≤ 24 and r, s in −6 … 10 (all relations, symmetries, zeros, (R1), X₀). Theorem 137 (c) against the rule itself: the terms T_ℓ[s, κ] summed from the triple sum equal the formula with η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j) and the weights K(i, 0), J(i, 0), U_i, V_i − (1 + Q)U_i, exactly, in 450 cases (ℓ = 1, …, 4, s, κ ≤ 14); the double-sum forms of K, K°, J of v137, v138. Lemma P115 for r = 0 … 6, s = −2 … 8 below Q²⁸⁰. Theorem 139: det Λ = Q⁻¹ below Q²⁸⁰; the general statement for M(k+1, 2k+1) for k = 1 … 6 (here verified to k ≤ 5). Corollary 18 for i, m ≤ 12, exactly. All agree. Controls: one sign of η changed fails Theorem 137 (c) and Theorem 139; the exponent of Q in the general statement shifted by one fails for every k.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v142/check_further_v142.py`, exact below Q²⁸⁰):* Theorem 138 directly for all sixteen (ℓ, j): Λ_{ℓ,j} summed from the formula of Theorem 137 (c) used in the proof equals η_{ℓ,j}·N(ρ_j, 2ℓ)/(Q)∞; with η_{1,2} of the other sign it fails. Corollary 19 is Theorem 136 (c) with Λ from the table of M28 (a), which is Theorem 138, and det Λ = Q⁻¹: both checked end to end against the rule in my check of v141 (`check_v141.py`), and Theorem 139 above. *Correction of my note above:* its test of Lemma P115 skipped every pair with r − s odd (the factor Q^{(r−s)²/4} is then not an integer power, and the script passed over those pairs instead of clearing the fraction). The eight such pairs with 1 ≤ r, s ≤ 4 are now covered through Theorem 138; the others with r − s odd remain untested.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **literature (read)** (the statement was read, through a retrieval of the paper; the proof was not), **verified** (exact, to the stated range; no proof), **derivation**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v137 to v141: k = 4, 1 ≤ ℓ ≤ 4; [n; k] the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; the sequences a_m, b_m, c_m, e_m (Theorem 131 (b)), A_m, B_m, c°_m, e°_m (Theorem 132 (b)), g_m, h_m, g°_m, h°_m, G_n, H_n, G°_n, H°_n (Theorems 133, 134); the sums K, J, K°, J°; the table of Theorem 136 (b) with its exponents g and coefficients (α, β); the series Λ_{ℓ,j} and the lattice sums 𝔏_j of Theorem 136 (c). New here:

- N(ρ, σ) = Σ_{n∈ℤ} [Q^{n(45n+9ρ−5σ)} − Q^{(5n+ρ)(9n+σ)}] for all integers ρ, σ (v141 had 1 ≤ ρ ≤ 4, 1 ≤ σ ≤ 8).
- ρ₁, ρ₂, ρ₃, ρ₄ = 1, 3, 2, 4, and the monomials η_{ℓ,j} of the table of Observation M28 (a):

  | ℓ | η_{ℓ,1} | η_{ℓ,2} | η_{ℓ,3} | η_{ℓ,4} |
  | --- | --- | --- | --- | --- |
  | 1 | 1 | −Q | −1 | −Q² |
  | 2 | −Q | 1 | 1 | 1 |
  | 3 | Q³ | −1 | −Q | −Q⁻¹ |
  | 4 | −Q⁶ | Q | Q³ | Q⁻¹ |

- coef_{ℓ,j}(s): the four coefficient sequences of row ℓ of the table of Theorem 136 (b), as they enter Λ_{ℓ,j}: coef_{ℓ,1} = α and coef_{ℓ,2} = β in the column "even κ", coef_{ℓ,3} = α + (1 + Q)β and coef_{ℓ,4} = β in the column "odd κ". So Λ_{ℓ,j} = Σ_s (−1)ˢ·Q^g·coef_{ℓ,j}(s)/(Q)_s.
- Y_L(u, v) and X_L(r, s), defined in §1.

---

## 0. Summary

1. **Lemma P114 (proved; §1).** The Laurent polynomials X_L(r, s) = Σ_k {Q^{k(20k+5r−4s)}·[L; (L−r+s)/2 − 5k] − Q^{(4k+r)(5k+s)}·[L; (L−r−s)/2 − 5k]} satisfy X_L(r, s) = X_{L−1}(4−r, 5−s) + Q^{(L−r+s)/2}·X_{L−1}(r−1, s) for all integers r, s and L ≥ 1, they vanish for r = 0, and X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ 4. For 1 ≤ r ≤ 3 and 1 ≤ s ≤ 4 they are the finitized characters of the minimal model M(4,5).
2. **Theorem 137 (proved; §2).** For ℓ = 1, …, 4, j = 1, …, 4 and every s of the parity of the column: (−1)ˢ·Q^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j). So each of the sixteen coefficient sequences of the collapse of the rule is, up to a monomial, X_s(ℓ, ρ) with the length L = s, the row r = ℓ and ρ = 1, 3 (even κ) or 2, 4 (odd κ).
3. **Theorem 138 (proved, given the Durfee rectangle identity, classical; §3).** (Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ) for all sixteen series. This is part (a) of Observation M28. It rests on Lemma P115: Σ_L Q^{L²/4}·X_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N(s, 2r)/(Q)∞ for all integers r, s.
4. **Theorem 139 (proved, given the Macdonald identity of type C₄, literature (read); §4).** det (Λ_{ℓ,j}) = Q⁻¹. The identity is used in the determinant form of Rosengren and Schlosser. This is part (b) of Observation M28. The same argument gives det (Q^{−ρℓ}·N^{(k)}(ρ, 2ℓ))_{ρ,ℓ=1..k} = Q^{−k(k+1)(2k+1)/6}·(Q)∞^k for the characters of M(k+1, 2k+1), every k ≥ 1 (a derivation; verified for k ≤ 5).
5. **Corollary 18 (proved, given Theorem 131 of v137 and Theorem 132 of v138; §5).** J(i, m+1) − J(i, m) = −Q·K(i, m+1) + Q(1 − Q^{2m+1})·K(i, m) and J°(i, m+1) − J°(i, m) = −Q·K°(i, m+1) + Q(1 − Q^{2m+2})·K°(i, m) for all i, m ≥ 0. So the systems of Theorems 131 and 132 have order three, not four.
6. **Corollary 19 (proved, given Theorem 136 of v141, the Durfee rectangle identity and the Macdonald identity of type C₄; §5).** R_{4,ℓ} = (1/(Q)∞)·Σ_j η_{ℓ,j}·N(ρ_j, 2ℓ)·𝔏_j, and the matrix is invertible over ℚ((Q)): the four series R_{4,ℓ} and the four lattice sums 𝔏_j determine each other.
7. **Not done.** What is not understood is unchanged: the four single sums 𝔏_j over the lattice values. Also open: the homogeneous parts for k = 4 (their type is Observation M31 of v145), F₃(4, ℓ), k = 5.

---

## 1. The finitized characters

For integers L ≥ 0, u, v put

    Y_L(u, v) = Σ_{k∈ℤ} Q^{20k²+uk}·[L; v − 5k],

a finite sum, and for integers r, s with L ≡ r − s mod 2

    X_L(r, s) = Y_L(5r − 4s, (L − r + s)/2) − Q^{rs}·Y_L(5r + 4s, (L − r − s)/2).

Written out, this is the sum of item 1 of §0, because 20k² + (5r + 4s)k + rs = (4k + r)(5k + s).

**Lemma P114 (proved).**

- (a) Y_L(u, v) = Y_L(−u, L − v). Y_L(u, v) = Q^{20+u}·Y_L(u + 40, v − 5). For L ≥ 1: Y_L(u, v) = Y_{L−1}(u, v − 1) + Q^v·Y_{L−1}(u − 5, v).
- (b) X_L(−r, −s) = X_L(r, s). X_L(r, −s) = −Q^{−rs}·X_L(r, s). X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, 5) = 0.
- (c) For L ≥ 1 and all integers r, s with L ≡ r − s mod 2:

      (R1)   X_L(r, s) = X_{L−1}(4 − r, 5 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s).

- (d) Y₀(u, v) = Q^{20k²+uk} if v = 5k, and 0 if 5 does not divide v. Hence X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ 4.
- (e) For L ≥ 1:

      (i)   X_L(1, s) = X_{L−1}(3, 5 − s),
      (ii)  X_L(2, s) = X_{L−1}(2, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s),
      (iii) X_L(3, s) = X_{L−1}(1, 5 − s) + Q^{(L−3+s)/2}·X_{L−1}(2, s),
      (iv)  X_L(4, s) = Q^{(L−4+s)/2}·X_{L−1}(3, s) = Q^{(L−4+s)/2}·X_L(1, 5 − s).

- (f) For L ≥ 2, with x₁(L) = X_L(1, s), x₂(L) = X_L(2, 5 − s), x₃(L) = X_L(3, s) (so L ≡ s + 1 mod 2):

      (S)   x₁(L) = x₁(L−2) + Q^{(L+1−s)/2}·x₂(L−2),
            x₂(L) = x₂(L−2) + Q^{(L−3+s)/2}·x₁(L−2) + Q^{(L+3−s)/2}·x₃(L−2),
            x₃(L) = x₃(L−2) + Q^{(L−3+s)/2}·x₂(L−2) + Q^{L−3+s}·x₁(L−2),

  and, for L ≡ s mod 2,

      (D)   X_L(2, s) − X_{L−2}(2, s) = Q^{(L+2−s)/2}·X_{L−2}(1, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s).

**Proof.** (a) The first: replace k by −k and use [L; x] = [L; L − x]. The second: replace k by k + 1; 20(k+1)² + u(k+1) = 20k² + (u + 40)k + 20 + u. The third: [L; x] = [L−1; x−1] + Q^x·[L−1; x] holds for L ≥ 1 and every integer x (for x < 0 and x > L both sides vanish; x = 0 and x = L are 1 = 1). With x = v − 5k the factor Q^x turns Q^{20k²+uk} into Q^v·Q^{20k²+(u−5)k}.

(b) Write v₁ = (L − r + s)/2 and v₂ = (L − r − s)/2 = v₁ − s. The first relation is the first of (a) applied to both terms: L − (L + r − s)/2 = v₁ and L − (L + r + s)/2 = v₂. The second is the definition with the two terms exchanged. X_L(r, 0) = 0 is clear. X_L(0, s) = Y_L(−4s, (L+s)/2) − Y_L(4s, (L−s)/2) = 0 by the first of (a). X_L(r, 5) = Y_L(5r − 20, v) − Q^{5r}·Y_L(5r + 20, v − 5) with v = (L − r + 5)/2, which is 0 by the second of (a).

(c) Apply the third of (a) to both terms of X_L(r, s):

    X_L(r, s) = [Y_{L−1}(5r − 4s, v₁ − 1) − Q^{rs}·Y_{L−1}(5r + 4s, v₂ − 1)] + [Q^{v₁}·Y_{L−1}(5(r−1) − 4s, v₁) − Q^{rs+v₂}·Y_{L−1}(5(r−1) + 4s, v₂)].

The second bracket is Q^{v₁}·X_{L−1}(r − 1, s): the second arguments are ((L−1) − (r−1) ± s)/2 = v₁, v₂, and rs + v₂ − v₁ = (r − 1)s. The first bracket is X_{L−1}(4 − r, 5 − s). By definition

    X_{L−1}(4 − r, 5 − s) = Y_{L−1}(4s − 5r, (L + r − s)/2) − Q^{(4−r)(5−s)}·Y_{L−1}(40 − 5r − 4s, (L + r + s)/2 − 5).

By the first of (a), Y_{L−1}(4s − 5r, (L + r − s)/2) = Y_{L−1}(5r − 4s, (L − 1) − (L + r − s)/2) = Y_{L−1}(5r − 4s, v₁ − 1). By the second and then the first of (a), Y_{L−1}(40 − 5r − 4s, (L + r + s)/2 − 5) = Q^{5r+4s−20}·Y_{L−1}(−5r − 4s, (L + r + s)/2) = Q^{5r+4s−20}·Y_{L−1}(5r + 4s, v₂ − 1), and (4 − r)(5 − s) + 5r + 4s − 20 = rs.

(d) [0; x] is 1 for x = 0 and 0 otherwise. In X₀(r, s) the first term is not zero only if s − r = 10k and the second only if r + s = −10k; for 1 ≤ r, s ≤ 4 this leaves the first term with k = 0, r = s.

(e) (R1) with r = 1, 2, 3, 4 and X_{L−1}(0, ·) = 0. The second form of (iv) is (i) with 5 − s in place of s.

(f) x₁(L) = X_{L−1}(3, 5 − s) by (i), and (iii) at L − 1 with 5 − s gives X_{L−2}(1, s) + Q^{(L+1−s)/2}·X_{L−2}(2, 5 − s). x₂(L) = X_{L−1}(2, s) + Q^{(L+3−s)/2}·X_{L−1}(1, 5 − s) by (ii) with 5 − s; here X_{L−1}(2, s) = X_{L−2}(2, 5 − s) + Q^{(L−3+s)/2}·X_{L−2}(1, s) by (ii) and X_{L−1}(1, 5 − s) = X_{L−2}(3, s) by (i). x₃(L) = X_{L−1}(1, 5 − s) + Q^{(L−3+s)/2}·X_{L−1}(2, s) by (iii), with the same two values. (D): by (ii), X_L(2, s) = X_{L−1}(2, 5 − s) + Q^{(L−2+s)/2}·X_{L−1}(1, s), and by (ii) at L − 1 with 5 − s, X_{L−1}(2, 5 − s) = X_{L−2}(2, s) + Q^{(L+2−s)/2}·X_{L−2}(1, 5 − s). ∎

## 2. The coefficients of the collapse

**Theorem 137 (proved).** Let k = 4.

- (a) *The sequences of Theorems 131 and 132.* For all m ≥ 0:

      a_m = X_{2m}(1, 1),   b_m = −X_{2m}(1, 3),   c_m = −Q²·X_{2m}(3, 1),   e_m = X_{2m}(3, 3),
      A_m + (1 + Q)B_m = X_{2m+1}(1, 2),   B_m = X_{2m+1}(1, 4),
      c°_m + (1 + Q)e°_m = −Q²·X_{2m+1}(3, 2),   e°_m = −X_{2m+1}(3, 4).

- (b) *The sequences of Theorems 133 and 134.* For all m ≥ 0 and n ≥ −1:

      g_m = X_{2m+1}(2, 1),   h_m = −Q⁻¹·X_{2m+1}(2, 3),
      g°_m + (1 + Q)h°_m = X_{2m}(2, 2),   h°_m = Q⁻¹·X_{2m}(2, 4),
      G_n = X_{2n+3}(1, 4) = X_{2n+2}(3, 1) = Q^{−n}·X_{2n+3}(4, 1),
      H_n = −Q⁻²·X_{2n+3}(1, 2) = −Q⁻²·X_{2n+2}(3, 3) = −Q^{−n−3}·X_{2n+3}(4, 3),
      G°_n + (1 + Q)H°_n = X_{2n+2}(1, 3) = Q^{−n}·X_{2n+2}(4, 2),   and = X_{2n+1}(3, 2) for n ≥ 0,
      H°_n = Q⁻²·X_{2n+2}(1, 1) = Q^{−n−3}·X_{2n+2}(4, 4),   and = Q⁻²·X_{2n+1}(3, 4) for n ≥ 0.

- (c) *In one formula.* For ℓ, j = 1, …, 4 and every s in the column of j in the table of Theorem 136 (b):

      (−1)ˢ·Q^g·coef_{ℓ,j}(s) = η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4}·X_s(ℓ, ρ_j).

- (d) *First-order relations.* For all m ≥ 0:

      c_{m+1} − c_m = −Q·a_{m+1} + Q(1 − Q^{2m+1})·a_m,   e_{m+1} − e_m = −Q·b_{m+1} + Q(1 − Q^{2m+1})·b_m,
      c°_{m+1} − c°_m = −Q²·A_{m+1} + Q²(1 − Q^{2m+2})·A_m,   e°_{m+1} − e°_m = −Q²·B_{m+1} + Q²(1 − Q^{2m+2})·B_m.

The theorem uses only the definitions of the sequences: the recurrences and initial values of Theorems 131 (b) and 132 (b), and the formulas of Theorems 133 (b) and 134 (b) (recalled in the proof).

**Proof.** *Step 1: the system (S) in the index m.* Fix s ∈ {1, 2, 3, 4} and let σ ∈ {0, 1} be the parity of s + 1. Write x_i[m] = x_i(2m + σ) for the three sequences of Lemma P114 (f), and δ = (σ + 1 − s)/2, ε = (σ − 1 + s)/2, so that δ + ε = σ. Then (S) at L = 2m + 2 + σ reads

    x₁[m+1] = x₁[m] + Q^{m+1+δ}·x₂[m],
    x₂[m+1] = x₂[m] + Q^{m+ε}·x₁[m] + Q^{m+2+δ}·x₃[m],
    x₃[m+1] = x₃[m] + Q^{m+ε}·x₂[m] + Q^{2m+2ε}·x₁[m].

The values are (δ, ε) = (0, 0), (0, 1), (−1, 1), (−1, 2) for s = 1, 2, 3, 4.

*Step 2: elimination of x₂.* From the first equation x₂[m] = Q^{−m−1−δ}(x₁[m+1] − x₁[m]). Put this into the second equation and multiply by Q^{m+2+δ}:

    (E1)   x₁[m+2] = (1 + Q)·x₁[m+1] − Q(1 − Q^{2m+1+σ})·x₁[m] + Q^{2m+4+2δ}·x₃[m].

Put it into the third equation:

    (E2)   x₃[m+1] − x₃[m] = Q^{ε−δ−1}·(x₁[m+1] − (1 − Q^{2m+1+σ})·x₁[m]).

Apply (E2) at m + 1 and replace x₁[m+2] by (E1): x₃[m+2] − x₃[m+1] = Q^{ε−δ−1}·(Q·x₁[m+1] + Q^{2m+3+σ}·x₁[m+1] − Q(1 − Q^{2m+1+σ})·x₁[m] + Q^{2m+4+2δ}·x₃[m]) = Q(x₃[m+1] − x₃[m]) + Q^{2m+2+2ε}·x₁[m+1] + Q^{2m+3+σ}·x₃[m], that is

    (E3)   x₃[m+2] = (1 + Q)·x₃[m+1] − Q(1 − Q^{2m+2+σ})·x₃[m] + Q^{2m+2+2ε}·x₁[m+1].

*Step 3: comparison with Theorems 131 (b) and 132 (b).* Those sequences are defined by

    a_{m+2} = (1 + Q)a_{m+1} − Q(1 − Q^{2m+1})a_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+2})c_m − Q^{2m+4}a_{m+1},
    A_{m+2} = (1 + Q)A_{m+1} − Q(1 − Q^{2m+2})A_m − Q^{2m+2}c°_m,   c°_{m+2} = (1 + Q)c°_{m+1} − Q(1 − Q^{2m+3})c°_m − Q^{2m+6}A_{m+1},

the same for (b, e) and for (B, e°), and the initial values (a₀, c₀) = (1, 0), (a₁, c₁) = (1, −Q²), (b₀, e₀) = (0, 1), (b₁, e₁) = (−1, 1 + Q), (A₀, c°₀) = (1, 1 + Q − Q²), (A₁, c°₁) = (0, 1 + Q − Q⁴), (B₀, e°₀) = (0, −1), (B₁, e°₁) = (1, −1 − Q²). The pair (A + (1 + Q)B, c° + (1 + Q)e°) satisfies the odd system too, with the initial values (1, −Q²), (1 + Q, −Q² − Q³ − Q⁴).

- s = 1 (σ = 0, δ = ε = 0): (E1), (E3) are the system of (a, c) for the pair (x₁, −Q²x₃).
- s = 3 (σ = 0, δ = −1, ε = 1): (E1), (E3) are the system of (b, e) for the pair (−x₁, x₃).
- s = 2 (σ = 1, δ = 0, ε = 1): (E1), (E3) are the system of (A, c°) for the pair (x₁, −Q²x₃).
- s = 4 (σ = 1, δ = −1, ε = 2): (E1), (E3) are the system of (B, e°) for the pair (x₁, −x₃).

The initial values. By Lemma P114 (d), X₀(r, s) = δ_{rs}; by (e), X₁(1, 2) = X₀(3, 3) = 1, X₁(3, 2) = X₀(1, 3) + X₀(2, 2) = 1, X₁(2, 3) = X₀(2, 2) + Q·X₀(1, 3) = 1, X₁(1, 4) = X₀(3, 1) = 0, X₁(3, 4) = X₀(1, 1) + Q·X₀(2, 4) = 1, X₁(2, 1) = X₀(2, 4) + X₀(1, 1) = 1. So (x₁[0], x₂[0], x₃[0]) = (1, 0, 0), (1, 1, 1), (0, 1, 1), (0, 1, 1) for s = 1, 2, 3, 4, and by Step 1 (x₁[1], x₃[1]) = (1, 1), (1 + Q, 1 + Q + Q²), (1, 1 + Q), (1, 1 + Q²). In each case the pair of Step 3 has the initial values listed above. A system of this kind determines both sequences from their values at m = 0, 1. This proves (a).

*Step 4: (d).* (E2) in the four cases, with the pairs of Step 3: Q^{ε−δ−1} = Q⁻¹, 1, Q, Q² for s = 1, 2, 3, 4. For s = 2 this gives the relation for the pair (A + (1 + Q)B, c° + (1 + Q)e°), for s = 4 the relation for (B, e°); subtracting (1 + Q) times the second from the first gives the relation for (A, c°).

*Step 5: (b).* Theorems 133 (b) and 134 (b) define g_m = Q^{−m−2}(c_m − c_{m+1}) and h_m = Q^{−m−2}(e_m − e_{m+1}); g°₀ = 1, h°₀ = 0 and g°_m = Q^{−m−2}(c°_{m−1} − c°_m), h°_m = Q^{−m−2}(e°_{m−1} − e°_m) for m ≥ 1; G_n = Q^{−n−3}(g_{n+2} − g_{n+1}) − Q⁻¹a_{n+2}, H_n = Q^{−n−3}(h_{n+2} − h_{n+1}) − Q⁻¹b_{n+2}; G°_n = Q^{−n−2}(g°_{n+2} − g°_{n+1}) − A_{n+1}, H°_n = Q^{−n−2}(h°_{n+2} − h°_{n+1}) − B_{n+1}.

By the third equation of Step 1 and (a), with (ii) of Lemma P114 (e) for the last step of each line:

    g_m = Q^{−m}(x₃[m+1] − x₃[m]) = X_{2m}(2, 4) + Q^m·X_{2m}(1, 1) = X_{2m+1}(2, 1)   (s = 1),
    h_m = −Q^{−m−2}(x₃[m+1] − x₃[m]) = −Q⁻¹(X_{2m}(2, 2) + Q^{m+1}·X_{2m}(1, 3)) = −Q⁻¹·X_{2m+1}(2, 3)   (s = 3),
    g°_m + (1 + Q)h°_m = Q^{−m}(x₃[m] − x₃[m−1]) = X_{2m−1}(2, 3) + Q^m·X_{2m−1}(1, 2) = X_{2m}(2, 2)   (s = 2, m ≥ 1),
    h°_m = Q^{−m−2}(x₃[m] − x₃[m−1]) = Q⁻¹(X_{2m−1}(2, 1) + Q^{m+1}·X_{2m−1}(1, 4)) = Q⁻¹·X_{2m}(2, 4)   (s = 4, m ≥ 1),

and for m = 0: g°₀ + (1 + Q)h°₀ = 1 = X₀(2, 2), h°₀ = 0 = X₀(2, 4).

By (D) of Lemma P114 (f) with L = 2n + 5 and s = 1, 3, and with L = 2n + 4 and s = 2, 4:

    g_{n+2} − g_{n+1} = Q^{n+3}·X_{2n+3}(1, 4) + Q^{n+2}·X_{2n+4}(1, 1),   so G_n = X_{2n+3}(1, 4),
    h_{n+2} − h_{n+1} = −Q^{n+1}·X_{2n+3}(1, 2) − Q^{n+2}·X_{2n+4}(1, 3),   so H_n = −Q⁻²·X_{2n+3}(1, 2),
    (g° + (1 + Q)h°)_{n+2} − (g° + (1 + Q)h°)_{n+1} = Q^{n+2}·X_{2n+2}(1, 3) + Q^{n+2}·X_{2n+3}(1, 2),   so G°_n + (1 + Q)H°_n = X_{2n+2}(1, 3),
    h°_{n+2} − h°_{n+1} = Q^{n}·X_{2n+2}(1, 1) + Q^{n+2}·X_{2n+3}(1, 4),   so H°_n = Q⁻²·X_{2n+2}(1, 1);

in each line the subtracted term of the definition cancels the second term, by (a). The other forms follow from (i) and (iv) of Lemma P114 (e): X_L(1, s) = X_{L−1}(3, 5 − s) and X_L(4, s) = Q^{(L−4+s)/2}·X_L(1, 5 − s) for L ≥ 1. For L = 0 (n = −1 in the last two lines) the forms with r = 4 hold by Lemma P114 (d): X₀(1, 3) = 0 = X₀(4, 2) and X₀(1, 1) = 1 = X₀(4, 4).

*Step 6: (c).* Row by row from the table of Theorem 136 (b) and (a), (b). Row 1: s = 2m, g = m² = s²/4, coefficients X_s(1, 1) and −X_s(1, 3), so η = 1 and −Q; s = 2m + 1, g = m² + m = (s² − 1)/4, coefficients X_s(1, 2) and X_s(1, 4), so with (−1)ˢ = −1: η = −1 and −Q². Row 2: s = 2m + 1, g = (s² + 3)/4, coefficients X_s(2, 1) and −Q⁻¹X_s(2, 3): η = −Q and 1; s = 2m, g = s²/4, coefficients X_s(2, 2) and Q⁻¹X_s(2, 4): η = 1 and 1. Row 3: s = 2n + 2, g = s²/4 + 2, coefficients X_s(3, 1) and −Q⁻²X_s(3, 3): η = Q³ and −1; s = 2n + 1, g = (s² + 3)/4, coefficients X_s(3, 2) and Q⁻²X_s(3, 4): η = −Q and −Q⁻¹. Row 4: s = 2n + 3, g = (s² + 2s + 9)/4, coefficients Q^{−(s−3)/2}X_s(4, 1) and −Q^{−(s+3)/2}X_s(4, 3): η = −Q⁶ and Q; s = 2n + 2, g = s²/4 + s/2 + 1, coefficients Q^{−s/2+1}X_s(4, 2) and Q^{−s/2−2}X_s(4, 4): η = Q³ and Q⁻¹. In each case the exponent is (s² − (ℓ − ρ)²)/4 plus that of η. ∎

## 3. The sixteen series

**Lemma P115 (proved, given the Durfee rectangle identity, classical).** For all integers r, s, in ℚ((Q^{1/4})):

    Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N(s, 2r)/(Q)∞.

**Proof.** The classical input: Σ_{n₁,n₂≥0, n₂−n₁=d} Q^{n₁n₂}/((Q)_{n₁}(Q)_{n₂}) = 1/(Q)∞ for every integer d. Fix k. In the first term of X_L(r, s) the binomial is [L; n₁] with n₁ = (L − r + s)/2 − 5k; put n₂ = L − n₁, so n₂ − n₁ = d with d = r − s + 10k. As L runs over the admissible values, (n₁, n₂) runs over all pairs of integers with n₂ − n₁ = d and n₁ + n₂ ≥ 0, and [L; n₁]/(Q)_L is 1/((Q)_{n₁}(Q)_{n₂}) for n₁, n₂ ≥ 0 and 0 otherwise. Also L²/4 = n₁n₂ + d²/4. So Σ_L Q^{L²/4}·[L; n₁]/(Q)_L = Q^{d²/4}/(Q)∞, and the first terms sum to

    (1/(Q)∞)·Σ_k Q^{20k²+(5r−4s)k+(r−s+10k)²/4} = (Q^{(r−s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r−9s)k}.

In the same way, with d = r + s + 10k, the second terms sum to (Q^{rs+(r+s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r+9s)k} = (Q^{(r−s)²/4}/(Q)∞)·Σ_k Q^{45k²+(10r+9s)k+2rs}. The two sums over k are the two sums of N(s, 2r) (in the first replace k by −k). The order of the term (k, L) is at least 20k² − |u|·|k| + L²/4 − |rs| with u = 5r ∓ 4s, and a term with index k vanishes unless L ≥ 10|k| − |r| − |s|; so only finitely many terms lie below a given order and the interchange of the sums is legitimate. ∎

**Theorem 138 (proved, given the Durfee rectangle identity, classical).** For ℓ, j = 1, …, 4: (Q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ). This is Observation M28 (a) of v141.

**Proof.** By Theorem 137 (c), Λ_{ℓ,j} = η_{ℓ,j}·Q^{−(ℓ−ρ_j)²/4}·Σ_s Q^{s²/4}·X_s(ℓ, ρ_j)/(Q)_s, the sum over all s ≥ 0 with s ≡ ℓ − ρ_j mod 2; this is the range of s of the column (in the table n ≥ −1, and n ≥ 0 for ℓ = 3 with odd κ, give all s ≥ 0 of the parity). Lemma P115 with r = ℓ, s = ρ_j. ∎

## 4. The determinant

**The input (literature (read): H. Rosengren and M. Schlosser, Elliptic determinant evaluations and the Macdonald identities for affine root systems, Compositio Math. 142 (2006), arXiv:math/0505213, Proposition 6.1, type C_n).** With θ(x; p) = (x; p)∞(p/x; p)∞:

    det_{1≤i,j≤n} ( x_i^{j−n−1}·θ(−p^j x_i^{2n+2}; p^{2n+2}) − x_i^{n+1−j}·θ(−p^j x_i^{−2n−2}; p^{2n+2}) )
        = ((p; p)∞ⁿ/(p^{2n+2}; p^{2n+2})∞ⁿ)·Π_i x_i⁻¹θ(x_i²; p)·Π_{i<j} x_i⁻¹θ(x_i x_j; p)θ(x_i/x_j; p).

The statement was read through a retrieval of the paper; its proof was not read. The script checks it numerically for n = 1, …, 4 at p = 0.11 and complex x_i (relative difference below 10⁻³²).

**Theorem 139 (proved, given the Macdonald identity of type C₄, literature (read)).** det (Λ_{ℓ,j})_{ℓ,j=1..4} = Q⁻¹. Equivalently det (η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q⁻¹·(Q)∞⁴. This is Observation M28 (b) of v141.

**Proof.** *Step 1: the theta functions.* Put n(ρ, 2ℓ) = Q^{(9ρ−10ℓ)²/180}·N(ρ, 2ℓ). Since (9ρ + 10ℓ)² − (9ρ − 10ℓ)² = 360ρℓ, and with u = 10m + ρ,

    n(ρ, 2ℓ) = Σ_m [Q^{(90m+9ρ−10ℓ)²/180} − Q^{(90m+9ρ+10ℓ)²/180}] = Q^{5ℓ²/9}·Σ_{u≡ρ mod 10} Q^{9u²/20}·(Q^{−uℓ} − Q^{uℓ}).

*Step 2: the entries of the Macdonald determinant.* By the triple product, θ(y; P) = (1/(P; P)∞)·Σ_m (−1)^m P^{m(m−1)/2} y^m. With n = 4, P = p¹⁰ and y = −p^j x^{±10} the first entry term is x^{j−5}θ(−p^j x¹⁰; p¹⁰) = (1/(p¹⁰; p¹⁰)∞)·Σ_m p^{5m²+(j−5)m}·x^{10m+j−5}, and 5m² + (j − 5)m = (u² − (j − 5)²)/20 with u = 10m + j − 5. So the entry is

    (p^{−(j−5)²/20}/(p¹⁰; p¹⁰)∞)·Σ_{u≡j−5 mod 10} p^{u²/20}·(x^u − x^{−u}).

Now put p = Q⁹ and x_i = Q^i (i = ℓ = 1, …, 4), and replace u by −u: with ρ = 5 − j the entry (ℓ, j) is

    (Q^{−9ρ²/20}/(Q⁹⁰; Q⁹⁰)∞)·Σ_{u≡ρ mod 10} Q^{9u²/20}·(Q^{−uℓ} − Q^{uℓ}) = Q^{−9ρ²/20−5ℓ²/9}·n(ρ, 2ℓ)/(Q⁹⁰; Q⁹⁰)∞.

The columns j = 1, 2, 3, 4 are ρ = 4, 3, 2, 1; reversing four columns does not change the sign. With Σρ² = Σℓ² = 30 the left side is Q^{−27/2−50/3}·det (n(ρ, 2ℓ))_{ℓ,ρ=1..4}/(Q⁹⁰; Q⁹⁰)∞⁴.

*Step 3: the product.* θ(1/y; p) = −y⁻¹θ(y; p) and θ(y; p) = θ(p/y; p). With x_i = Q^i: Π_i x_i⁻¹ = Q⁻¹⁰, Π_{i<j} x_i⁻¹ = Q⁻¹⁰, and the six factors θ(Q^{i−j}; Q⁹) (i < j) are −Q^{−d}θ(Q^d; Q⁹) with d = j − i = 1, 1, 1, 2, 2, 3: sign +, power Q⁻¹⁰. The theta factors are θ(Q^a; Q⁹) with a = 2, 4, 6, 8 (from x_i²), a = 3, 4, 5, 5, 6, 7 (from x_i x_j) and a = 1, 1, 1, 2, 2, 3 (from x_j/x_i). Up to a ↔ 9 − a each of a = 1, 2, 3, 4 occurs four times, so the product of the sixteen factors is (Π_{a=1}^{8} (Q^a; Q⁹)∞)⁴ = ((Q)∞/(Q⁹; Q⁹)∞)⁴. The right side is therefore ((Q⁹; Q⁹)∞⁴/(Q⁹⁰; Q⁹⁰)∞⁴)·Q⁻³⁰·(Q)∞⁴/(Q⁹; Q⁹)∞⁴, and

    det (n(ρ, 2ℓ))_{ℓ,ρ=1..4} = Q^{27/2+50/3−30}·(Q)∞⁴ = Q^{1/6}·(Q)∞⁴.

*Step 4: the monomials.* Write η_{ℓ,j} = ε·Q^c. From the table: c + ρ_jℓ = ℓ(ℓ + 1)/2 + f(ρ_j) with f(1), f(2), f(3), f(4) = 0, 1, 3, 5, and ε = (−1)^{ℓ+1}·ε′(ρ_j) with ε′(1) = 1, ε′(2) = ε′(3) = ε′(4) = −1. Also N(ρ, 2ℓ) = Q^{−9ρ²/20+ρℓ−5ℓ²/9}·n(ρ, 2ℓ). So η_{ℓ,j}·N(ρ_j, 2ℓ) = (−1)^{ℓ+1}Q^{ℓ(ℓ+1)/2−5ℓ²/9}·ε′(ρ_j)Q^{f(ρ_j)−9ρ_j²/20}·n(ρ_j, 2ℓ): a factor of the row times a factor of the column. The row signs multiply to +1, the column signs to −1, and the order ρ = 1, 3, 2, 4 of the columns gives another −1. The exponents add up to 20 + 9 − 27/2 − 50/3 = −7/6. Hence det (η_{ℓ,j}·N(ρ_j, 2ℓ)) = Q^{−7/6}·Q^{1/6}·(Q)∞⁴ = Q⁻¹·(Q)∞⁴, and det Λ = Q⁻¹ by Theorem 138. ∎

**For every k (a derivation, given the same identity for C_k; verified for k ≤ 5).** Let N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1, the numerators of the characters of M(k+1, 2k+1). The same steps with n = k, p = Q^{2k+1}, x_i = Q^i give

    det (Q^{−ρℓ}·N^{(k)}(ρ, 2ℓ))_{ρ,ℓ=1..k} = Q^{−k(k+1)(2k+1)/6}·(Q)∞^k.

The count of Step 3 is general: among 2ℓ, ℓ_i + ℓ_j and ℓ_j − ℓ_i (1 ≤ ℓ ≤ k, 1 ≤ ℓ_i < ℓ_j ≤ k) every class {a, 2k + 1 − a}, a = 1, …, k, occurs exactly k times. Reason: ±1, …, ±k are the non-zero residues mod 2k + 1. A non-zero residue c is a sum a + b of two non-zero residues in 2k − 1 ordered ways, one of them with a = b. So c and −c together have 2 representations with a = b, which belong to one factor θ(x_i²), and 4k − 4 with a ≠ b; a factor θ(x_i x_j) or θ(x_i/x_j) of the class accounts for four of these, (a, b), (b, a), (−a, −b), (−b, −a). That makes 1 + (k − 1) factors. The exponent and the sign were not followed through the steps for general k; they are those of the script for k ≤ 5 (the term of the identity permutation is Q^{−Σℓ²}). For k = 4 the formula is Step 3 above.

## 5. Two corollaries

**Corollary 18 (proved, given Theorem 131 of v137 and Theorem 132 of v138).** For all i, m ≥ 0:

    J(i, m+1) − J(i, m) = −Q·K(i, m+1) + Q(1 − Q^{2m+1})·K(i, m),
    J°(i, m+1) − J°(i, m) = −Q·K°(i, m+1) + Q(1 − Q^{2m+2})·K°(i, m).

**Proof.** K(i, m) = a_mK(i, 0) + b_mJ(i, 0) and J(i, m) = c_mK(i, 0) + e_mJ(i, 0) (Theorem 131 (b)); K°(i, m) = A_mU_i + B_mV_i and Q·J°(i, m) = c°_mU_i + e°_mV_i (Theorem 132 (b)). Theorem 137 (d). ∎

With (A) and (B) of Theorem 131 the first relation at m = 0 is an identity; for m ≥ 1 it is new. It replaces the equation (b) of the system of Theorem 131, which has order two, by one of order one: in m the pair (K(i, ·), J(i, ·)) satisfies a system of order three, (a) for K and this relation for J. The script checks both relations directly from the double sums (i, m ≤ 6).

**Corollary 19 (proved, given Theorem 136 of v141, the Durfee rectangle identity and the Macdonald identity of type C₄).** For ℓ = 1, …, 4:

    R_{4,ℓ} = (1/(Q)∞)·[η_{ℓ,1}N(1, 2ℓ)·𝔏₁ + η_{ℓ,2}N(3, 2ℓ)·𝔏₂ + η_{ℓ,3}N(2, 2ℓ)·𝔏₃ + η_{ℓ,4}N(4, 2ℓ)·𝔏₄],

and the 4 × 4 matrix of the coefficients has determinant Q⁻¹. So (𝔏₁, …, 𝔏₄) = Λ⁻¹·(R_{4,1}, …, R_{4,4}) with Λ⁻¹ = Q·adj Λ, whose entries are Q/(Q)∞³ times cubic polynomials in the numerators N(ρ, 2ℓ).

**Proof.** Theorem 136 (c), Theorems 138, 139. ∎

In particular the coefficient of u₀ in the rule is a character: h₀(ℓ) = Λ_{ℓ,1} = η_{ℓ,1}·N(1, 2ℓ)/(Q)∞ (K(0, 0) = 1, J(0, 0) = 0).

## 6. The weighted generating functions

This is the step of the other model (ChatGPT), with two factors corrected. It is not used in the proofs above.

Put ω_m = Q^{m²}/(Q)_{2m}, ω°_m = Q^{m²+m}/(Q)_{2m+1}, 𝖳f(x) = f(Q²x), and 𝒜(x) = Σ_m ω_m a_m xᵐ, ℬ, 𝒞, ℰ likewise with b, c, e; 𝒜°(x) = Σ_m ω°_m A_m xᵐ, ℬ°, 𝒞°, ℰ° likewise with B, c°, e°. Then Λ_{1,1} = 𝒜(1), Λ_{1,2} = ℬ(1), Λ_{1,3} = −𝒜°(1) − (1 + Q)ℬ°(1), Λ_{1,4} = −ℬ°(1). With

    p(𝖳) = Q𝖳⁻¹ − (1 + Q) + 𝖳 = (𝖳 − 1)(𝖳 − Q)/𝖳,   p°(𝖳) = 𝖳⁻¹ − (1 + Q) + Q𝖳 = (1 − 𝖳)(1 − Q𝖳)/𝖳,
    r(𝖳) = p(𝖳)·p(𝖳/Q²),   r°(𝖳) = p°(𝖳)·p°(𝖳/Q²),

one has p(Q^{2m}) = ω_{m−1}/ω_m and p°(Q^{2m}) = ω°_{m−1}/ω°_m for m ≥ 1, and p(1) = p°(1) = 0. Summing the recurrences of Theorems 131 (b), 132 (b) against the weights gives (**proved**, an equivalent form of the recurrences):

    r(𝖳)𝒜 = (1 + Q)x·p(𝖳)𝒜 − Qx²𝒜 + Q²x²𝖳(𝒜 − 𝒞),
    r(𝖳)𝒞 = (1 + Q)x·p(𝖳)𝒞 − Qx²𝒞 + Q³x²𝖳𝒞 − Q²x·𝖳p(𝖳)𝒜,
    r°(𝖳)𝒜° = (1 + Q)x·p°(𝖳)𝒜° − Qx²𝒜° + Q³x²𝖳𝒜° − Q²x²𝖳𝒞°,
    r°(𝖳)𝒞° = (1 + Q)x·p°(𝖳)𝒞° − Qx²𝒞° + Q⁴x²𝖳𝒞° − Q⁴x·𝖳p°(𝖳)𝒜°,

and the same for (ℬ, ℰ), (ℬ°, ℰ°). The systems are homogeneous: because p(1) = p°(1) = 0 the sums Σ_m ω_m f_{m+1}x^{m+1} = p(𝖳)F and Σ_m ω_m f_{m+2}x^{m+2} = r(𝖳)F have no boundary terms. (The other model's version had other factors p, p° and, as a consequence, inhomogeneous constants; its r, r° and the values at x = 1 were right.) By Theorem 137 (d) there is also a relation of first order: (p(𝖳) − x)𝒞 = −Q(p(𝖳) − x)𝒜 − Q²x·𝖳𝒜.

Theorem 138 gives the values at x = 1. The functions of x themselves were not examined.

## 7. Numerics

`psi_star/v142/bailey.py`; groups 1, 2, 6 exact (Laurent polynomials in Q), groups 3 to 5 power series with python-flint, exact to the stated orders, and one numerical check with mpmath.

| Group | What | Range |
| --- | --- | --- |
| 1 | Lemma P114: (a) to (f) | L ≤ 12, −6 ≤ r ≤ 8, \|s\| ≤ 11 (2242 triples); (e), (f) for L ≤ 14 |
| 2 | Theorem 137 (c): the sixteen sequences in one formula | s ≤ 27 (224 cases) |
| 2 | Theorem 137 (a), (b), (d) | m ≤ 12, −1 ≤ n < 12; (d) for m < 24 |
| 2 | Corollary 18 from the double sums; K(0, m) = X_{2m}(1, 1), K(1, m) = X_{2m}(1, 1) + X_{2m}(1, 3) | i, m ≤ 6; m ≤ 10 |
| 3 | Lemma P115 | −2 ≤ r ≤ 6, −3 ≤ s ≤ 7 (99 pairs), below Q¹³⁰ |
| 4 | Theorem 138, from the definition of Λ_{ℓ,j} | sixteen series below Q¹⁸⁰ |
| 5 | Theorem 139: the exponents and signs of Step 4; det (η N) = Q⁻¹(Q)∞⁴; det Λ = Q⁻¹ | below Q¹⁰⁰ |
| 5 | The Macdonald identity of type C_n, numerically | n = 1, …, 4; relative difference 8·10⁻³³ |
| 5 | The count of the classes; det (Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²}(Q)∞^k | k ≤ 12; k ≤ 5 below Q¹²⁰ |
| 6 | p, p° as ratios of the weights; the four equations coefficient by coefficient | m ≤ 13 |

How it was found. Solving Σ_j α_j·[2n; n−j] = a_n for α gave α₀ = 1, α₁ = −Q, α₄ = −Q¹², α₅ = Q¹⁹ + Q²¹, α₆ = −Q³⁰, …: one monomial at each index, with period 5 in the index and exponents (4j² ∓ j)/5. The same held for b, c, e and, in the odd case, for B, e° and A + (1 + Q)B, but not for A and c° alone. For ℓ = 4 the sequences are of this kind only after multiplication by Q^N (s = 2N or 2N + 1); a first try with (1 − Q^{s+1}) times the sequence in the basis [s + 1; ·] gave nothing sparse. The four exponent patterns are those of X_L(r, s) with r = ℓ.

## 8. Remarks

1. **The literature (literature (read), statements only).** X_L(b, a) is the bosonic side B of Melzer's polynomial identities for the unitary minimal model M(r−1, r) at r = 5, in the form of S. O. Warnaar, Fermionic solution of the Andrews–Baxter–Forrester model II: proof of Melzer's polynomial identities, arXiv:hep-th/9508079, eq. (2.1): B = Σ_j {q^{j(r(r−1)j+rb−(r−1)a)}·[L; (L+a−b)/2 − rj] − q^{((r−1)j+b)(rj+a)}·[L; (L−a−b)/2 − rj]}, for a = 1, …, r − 1 and b = 1, …, r − 2. Its fermionic side for r = 5, a = b = 1 and L = 2m is the double sum K(0, m) = Σ Q^{2(a²−ad+d²)}·[d; 2a]·[m+a; 2d] (m₁ = 2d, m₂ = 2a, the Cartan matrix of A₂). So a_m = K(0, m) = X_{2m}(1, 1) is one of Melzer's identities; according to that paper Berkovich proved the case a = 1 and the paper itself proves all of them. Here it is proved from Theorem 131 and Lemma P114, without those papers. The same paper states (its eq. (2.8), attributed to O. Foda and Y.-H. Quano, Virasoro character identities from the Andrews–Bailey construction, arXiv:hep-th/9408086) that a Bailey chain of length one applied to these polynomial identities gives the characters χ_{a,2b} of M(r, 2r−1), which for r = 5 is M(5,9) with the labels (ρ, 2ℓ) of Observation M28. Lemma P115 is that step. The row ℓ = 4 (b = 4) is outside the range b ≤ r − 2 of those identities; here it is covered by Lemma P114 (e) (iv), which expresses X_L(4, s) by X_L(1, 5 − s).
2. **Bailey pairs.** For L = 2n the definition of X gives X_{2n}(r, s) = Σ_j α_j·[2n; n − j] with α supported on j ≡ ±(r − s)/2 and ±(r + s)/2 mod 5, one or two monomials at each index; for L = 2n + 1 the same with [2n + 1; n − j]. So X_{2n}(r, s)/(Q)_{2n} is the second member of a Bailey pair relative to 1, and Lemma P115 is the limiting case of Bailey's lemma for it. For k = 3 the Bailey pair of the proof is I(3) of Theorem 128 (v133); whether it is a finitized character of M(3,4) in the same sense was not checked.
3. **The pattern in k (interpretation).** k = 4: the coefficients of the collapse are the finitized characters of M(4,5), and their sums are the characters of M(5,9). The guess for general k is M(k, k+1) and M(k+1, 2k+1); the determinant formula of §4 holds for these characters for every k. This is Observation M29 of v143, proved in v146 (Theorem 143): for every k the terms of the rule, for F₁ and for F₃, are of this form, in the variables of the rule; the comparison with the variables of v125 for k = 3 is Theorem 142 of v145.
4. **Orders.** By Theorem 137 (c) the coefficient (−1)ˢQ^g·coef_{ℓ,j}(s) is η_{ℓ,j}·Q^{(s²−(ℓ−ρ_j)²)/4} times a Laurent polynomial, and for ℓ = 4 that polynomial is Q^{(s−4+ρ)/2}·X_s(1, 5 − ρ) by Lemma P114 (e) (iv). This agrees with the orders that stress test round 14c measured for the terms of the rule, s²/4 for ℓ = 1, 2, 3 and s²/4 + s/2 for ℓ = 4 (`docs/psi-star-stress-test-v14c.md`); Lemma P113 (a) has the weaker bound s²/4 − s − 5.
5. **What this does not touch.** The lattice sums 𝔏_j, that is the remainder; see v125 §4 and v141 §4.

## 9. Open

1. A second-instance check of this addendum.
2. The homogeneous parts for k = 4: the sums 𝔏_j with a_κ, b_κ in place of u_{−κ}. Not theta series over (Q)∞; small coefficients only over (Q)∞² (Observation M31 of v145). No closed form.
3. F₃(4, ℓ) and the middle components; k = 5. Done in v143 and v146 (Observation M29, proved for every k as Theorem 143 of v146): the coefficients for k = 5 are the finitized characters of M(5,6), the rank is 3 + 2, and F₃ has the same coefficients for every k. The middle components are not done.
4. The generating functions of §6 as functions of x.

## Scripts

`psi_star/v142/bailey.py` (the six groups of §7), `run_log.txt`, `README.md`.
