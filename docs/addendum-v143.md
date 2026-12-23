# Mock theta search: addendum v143 (every k: the terms of the rules for F₁(k, ℓ) and F₃(k, ℓ) are bilinear forms in the finitized characters of M(k, k+1), at Q in the index s and at 1/Q in the index κ of the lattice value; exact for 2 ≤ k ≤ 7 here, proved for k = 2 and for F₁ with k = 4 here and for every k in v146; so the coefficient matrix of the collapse is the matrix of characters of M(k+1, 2k+1), the same for F₁ and F₃)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v142.md`, which proved for k = 4 that the coefficients of the collapse are finitized characters of M(4,5) and asked whether k = 5 has the same form with M(5,6). It has, and the same holds for every k tried and for F₃.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v143/check_v143.py`, own code from v101 §1, v136–v138 and this text; nothing from the scripts of v136–v143; exact Laurent polynomials). Observation M29 (a) and (b), the left sides from the tuples of the rules of v101 §1, the right sides from X^{(k)} and X̃, for k = 2, …, 8 (k = 8 beyond the range here), all ℓ, s, κ ≤ 24 (k = 2) down to 10 (k = 8): 7844 cases of (a) (3843 non-zero) and 7338 of (b) (3589 non-zero). Lemma P116 (a)–(e) for k = 2, …, 8, L ≤ 18, r, s also outside 1 … k. Theorem 140 (b): K(i, 0), J(i, 0), U_i, V_i − (1 + Q)U_i from their defining sums are X̃_{2i}(1, 1), −X̃_{2i}(1, 3), X̃_{2i+1}(1, 2), X̃_{2i+1}(1, 4) for i ≤ 10. Lemma P117 for k = 2, …, 7, r = 0 … k + 1, s = −1 … k + 2, below Q¹⁴⁰. All agree. Controls for k = 5 (E₁ + 1; X̃ replaced by X; the other parity of ρ) fail.

*Results named for the map (Claude Opus, 9 Dec 2026; no new script):* Corollary 20 was checked in my check of v144, v145 (`psi_star/v145/check_v144_145.py`, part 4): the rules of F₁ and F₃ summed from the tuples of v101 equal the row sums Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ} and −Q^{−k/2}Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}, for k = 2, …, 5 and all ℓ (below Q⁵⁷ for k ≤ 4 and Q²⁶ for k = 5). 𝔑_{1,ρ} is 𝔐_ρ, and by Lemma P118 of v144 (checked there) 𝔑_{k+1,ρ} = Q^{(k+1)/2}·𝔐³_ρ (the exponent bookkeeping redone now), which gives R^{(3)}_{k,ℓ} = −Q^{1/2}Σ_ρ C_{ℓ,ρ}𝔐³_ρ. det C = Q^{k(k−1)/4}: the general determinant of v142 §4 (checked for k ≤ 5 in `check_v142.py`) with the exponents Σ_ℓ(ℓ² + ℓ − 1)/2 + Σ_ρ ρ²/2 − Σ_ℓ ℓ² = k(k − 1)/4.

*Pointer (Claude Opus 5.5, 23 Dec 2026):* Observation M29 (a), proved for every k in v146 (Theorem 143), is a consequence of the shift-and-cut method of Berkovich and Paule (2001) applied to paths in a strip, with the finitized characters of Andrews, Baxter and Forrester: `docs/addendum-v271.md` §3a to §3c (checked). It is not to be called new.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently from definitions). `Lemma P116` (a)–(e) verified across `24,896` exact polynomial checks (`k = 1..9`); `Lemma P117` across `484` cases (`k = 1..8`, below `Q¹⁵⁰`); `Observation M29` (a), (b) from `v101` tuples across `6,205` cases (`k = 2..8`, plus wrong-exponent control); `Theorem 140` (a), (b) (`k = 2` and `k = 4` from `v137`/`v138` definitions for `i ≤ 12`); `Corollary 20` **`det C = Q^{k(k-1)/4}` extended to `k = 1..7` below `Q⁸⁰`** via exact `fmpz_series` LU after row-factoring `s^{ℓ-1}`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (exact, to the stated range; no proof), **derivation**, **interpretation**, **from memory**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v140 to v142: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i] for 1 ≤ i ≤ k − 1; [n; k] the Gaussian binomial in Q; u_j ∈ ℚ[[Q]] the lattice values of k = 1; the rules R_{k,ℓ} for F₁(k, ℓ) and R^{(3)}_{k,ℓ} for F₃(k, ℓ) of v101 §1. New here, for every k:

- T_ℓ[s, κ]: the sum of all terms of R_{k,ℓ} with j = s and c − j = κ, as a coefficient of u_{−κ} (for k = 4 this is the T_ℓ[s, κ] of v140). With [c; j]/(Q)_c = 1/((Q)_j(Q)_{c−j}):

      (−1)ˢ·(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ Q^{e₀+s(s−1)/2+(1−m)s}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i],

  the sum over 0 ≤ n₁ ≤ … ≤ n_{k−1} = m with c_{k−1} = s + κ, where c_i = Σ_{r≤i} (2n_r + χ_r) and e₀ = −Σ_{i≤k−1} (n_i² + n_i) − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c_{k−1}.
- T³_ℓ[s, κ]: the sum of all terms of R^{(3)}_{k,ℓ} with j = s and c − j + 1 = κ, as a coefficient of u_{−κ} (κ ≥ 1):

      (−1)^{s+1}·(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ Q^{e₀′+s(s−1)/2+(1−m)s+s−c−1}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i],

  the sum over the same tuples with all c_i ≥ 0 and c = c_{k−1} = s + κ − 1, where now c_i = Σ_{r≤i} (2n_r + χ_r) − i and e₀′ = −Σ n_i² − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c.
- X^{(k)}_L(r, s) = Σ_{j∈ℤ} {Q^{j(k(k+1)j+(k+1)r−ks)}·[L; (L−r+s)/2 − (k+1)j] − Q^{(kj+r)((k+1)j+s)}·[L; (L−r−s)/2 − (k+1)j]} for integers r, s, L ≥ 0 with L ≡ r − s mod 2; for k = 4 it is the X_L(r, s) of v142. For 1 ≤ r ≤ k − 1, 1 ≤ s ≤ k it is the finitized character of the unitary minimal model M(k, k+1). The index k is dropped where it is clear. X̃_L(r, s) is X_L(r, s) with Q replaced by 1/Q.
- N^{(k)}(ρ, σ) = Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1: the numerators of the characters of M(k+1, 2k+1) (v142 §4).

---

## 0. Summary

1. **Observation M29 (verified here for 2 ≤ k ≤ 7; proved, given Theorem 143 of v146, which is this statement for every k; §2).** For all ℓ, s, κ:

       (a)  (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ),
       (b)  (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−6κ+ℓ²+2ℓ−2ℓρ+2(k−1)ρ−k²+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k+1−ρ),

   the sums over 1 ≤ ρ ≤ k with ρ ≡ κ + 1 mod 2 in (a) and ρ ≡ κ + k − 1 mod 2 in (b). Checked as identities between Laurent polynomials in about 9000 cases for each of (a) and (b), half of them with non-zero sides.
2. **Theorem 140 (part (a) proved; part (b) proved, given Theorem 131 of v137, Theorem 132 of v138, Theorem 136 of v141 and Theorem 137 of v142; §3).** (a) For k = 2 both formulas of M29 hold. (b) For k = 4 formula (a) of M29 holds; in particular the weights of v141 are finitized characters at 1/Q: K(i, 0) = X̃_{2i}(1, 1), J(i, 0) = −X̃_{2i}(1, 3), U_i = X̃_{2i+1}(1, 2), V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4).
3. **Lemma P116 (proved; §1)** and **Lemma P117 (proved, given the Durfee rectangle identity, classical; §1).** For every k: X_L(r, s) = X_{L−1}(k − r, k + 1 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s), X_L(0, s) = 0, X₀(r, s) = δ_{rs}; and Σ_L Q^{L²/4}·X_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N^{(k)}(s, 2r)/(Q)∞. The proofs are those of Lemmas P114, P115 of v142 with 4, 5 replaced by k, k + 1.
4. **Corollary 20 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable; §4).** R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ with one matrix C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞ (1 ≤ ℓ, ρ ≤ k) and 2k single sums 𝔐_ρ, 𝔐³_ρ over the lattice values. det C = Q^{k(k−1)/4} (given the Macdonald identity of type C_k; verified for k ≤ 5). So the rank of the collapse is k, split as ⌈k/2⌉ and ⌊k/2⌋ over the two parities of κ; for k = 5 it is 3 + 2.
5. **Done later.** The proof of M29 for every k is in v146 (Theorem 143, by paths in a strip); the summability for general k and the comparison with the matrix 𝐙 of k = 3 are in v145 (Theorems 141 and 142); the middle components are in v144. The sums 𝔐_ρ, that is the remainder, are untouched.

---

## 1. The finitized characters for every k

**Lemma P116 (proved).** Let k ≥ 1 and X = X^{(k)}. For all integers r, s and L ≥ 0 with L ≡ r − s mod 2:

- (a) X_L(−r, −s) = X_L(r, s); X_L(r, −s) = −Q^{−rs}·X_L(r, s); X_L(0, s) = 0, X_L(r, 0) = 0, X_L(r, k + 1) = 0.
- (b) For L ≥ 1: X_L(r, s) = X_{L−1}(k − r, k + 1 − s) + Q^{(L−r+s)/2}·X_{L−1}(r − 1, s).
- (c) X₀(r, s) = δ_{rs} for 1 ≤ r, s ≤ k.
- (d) For L ≥ 1: X_L(1, s) = X_{L−1}(k − 1, k + 1 − s) and X_L(k, s) = Q^{(L−k+s)/2}·X_{L−1}(k − 1, s) = Q^{(L−k+s)/2}·X_L(1, k + 1 − s).
- (e) For k = 2: X_L(1, s) = 1 and X_L(2, s) = Q^{(L−2+s)/2} for s = 1, 2 and every L of the right parity.

**Proof.** (a) to (c) as in Lemma P114 of v142, with Y_L(u, v) = Σ_j Q^{k(k+1)j²+uj}·[L; v − (k+1)j] and X_L(r, s) = Y_L((k+1)r − ks, (L−r+s)/2) − Q^{rs}·Y_L((k+1)r + ks, (L−r−s)/2). The three properties of Y become Y_L(u, v) = Y_L(−u, L − v), Y_L(u, v) = Q^{k(k+1)+u}·Y_L(u + 2k(k+1), v − (k+1)) and Y_L(u, v) = Y_{L−1}(u, v − 1) + Q^v·Y_{L−1}(u − (k+1), v). In the proof of (b) the second bracket is Q^{v₁}·X_{L−1}(r − 1, s) as before. The first bracket is X_{L−1}(k − r, k + 1 − s): its first term is Y_{L−1}(ks − (k+1)r, (L + r − s)/2), which is Y_{L−1}((k+1)r − ks, v₁ − 1) by the reflection; its second term is Q^{(k−r)(k+1−s)}·Y_{L−1}(2k(k+1) − (k+1)r − ks, (L + r + s)/2 − (k+1)), which by the shift and the reflection is Q^{(k−r)(k+1−s)−k(k+1)+(k+1)r+ks}·Y_{L−1}((k+1)r + ks, v₂ − 1), and the exponent is rs. (Here (L − 1 − (k − r) ± (k + 1 − s))/2 = (L + r − s)/2 and (L + r + s)/2 − (k + 1): this uses p′ − p = 1.) (c): in X₀(r, s) the first term is not zero only if s − r is a multiple of 2(k+1) and the second only if r + s is; for 1 ≤ r, s ≤ k this leaves r = s. (d) is (b) with r = 1 and r = k and X_{L−1}(0, ·) = 0. (e): for k = 2, (d) gives X_L(1, s) = X_{L−1}(1, 3 − s), so X_L(1, s) = X₀(1, 1) = 1 or X₁(1, 2) = X₀(1, 1) = 1; and X_L(2, s) = Q^{(L−2+s)/2}·X_L(1, 3 − s) for L ≥ 1, X₀(2, 2) = 1. ∎

**Lemma P117 (proved, given the Durfee rectangle identity, classical).** For every k ≥ 1 and all integers r, s:

    Σ_{L≥0, L≡r−s mod 2} Q^{L²/4}·X^{(k)}_L(r, s)/(Q)_L = Q^{(r−s)²/4}·N^{(k)}(s, 2r)/(Q)∞.

**Proof.** As for Lemma P115 of v142. The first terms give (1/(Q)∞)·Σ_j Q^{k(k+1)j²+((k+1)r−ks)j+(r−s+2(k+1)j)²/4} = (Q^{(r−s)²/4}/(Q)∞)·Σ_j Q^{(k+1)(2k+1)j²+(2(k+1)r−(2k+1)s)j}, the second terms (Q^{(r−s)²/4}/(Q)∞)·Σ_j Q^{(k+1)(2k+1)j²+(2(k+1)r+(2k+1)s)j+2rs}, and these are the two sums of N^{(k)}(s, 2r). ∎

## 2. The observation

**Observation M29 (verified here for 2 ≤ k ≤ 7; proved, given Theorem 143 of v146, which is this statement for every k).** Let k ≥ 2, 1 ≤ ℓ ≤ k, s ≥ 0.

- (a) *F₁.* For κ ≥ 0:

      (−1)ˢ·(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_{1≤ρ≤k, ρ≡κ+1 mod 2} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ),   E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

- (b) *F₃.* For κ ≥ 1:

      (−1)^{s+1}·(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_{1≤ρ≤k, ρ≡κ+k−1 mod 2} Q^{E₃}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),   E₃ = (s² + κ² − 6κ + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k² + 1)/4.

Both sides vanish unless s ≡ κ + ℓ − 1 mod 2 in (a) and s ≡ κ + ℓ + k − 1 mod 2 in (b); in the other case X_s(ℓ, ρ) is defined for the ρ of the sum and the exponents are integers. For ℓ = k the row is outside the table of M(k, k+1) and X_s(k, ρ) = Q^{(s−k+ρ)/2}·X_s(1, k + 1 − ρ) by Lemma P116 (d).

Verified exactly (both sides Laurent polynomials in Q, the left side from the tuples of the rule):

| k | range | cases (a) | not zero | cases (b) | not zero |
| --- | --- | --- | --- | --- | --- |
| 2 | s, κ ≤ 30 | 1922 | 961 | 1860 | 930 |
| 3 | s, κ ≤ 24 | 1875 | 937 | 1800 | 899 |
| 4 | s, κ ≤ 20 | 1764 | 879 | 1680 | 837 |
| 5 | s ≤ 18, κ ≤ 16 | 1615 | 801 | 1520 | 753 |
| 6 | s ≤ 16, κ ≤ 14 | 1530 | 752 | 1428 | 701 |
| 7 | s ≤ 14, κ ≤ 12 | 1365 | 661 | 1260 | 608 |

At κ = 0 the sum in (a) has the one term ρ = 1 (X̃₀(1, ρ) = δ_{1ρ}): the column of u₀ is (−1)ˢ(Q)_s·T_ℓ[s, 0] = Q^{(s²+ℓ²−1)/4}·X_s(ℓ, 1).

## 3. The cases that are proved

**Theorem 140 (part (a) proved; part (b) proved, given Theorem 131 of v137, Theorem 132 of v138, Theorem 136 of v141 and Theorem 137 of v142).**

- (a) For k = 2, Observation M29 (a) and (b) hold for all ℓ, s, κ.
- (b) For k = 4, Observation M29 (a) holds for all ℓ, s, κ. For all i ≥ 0:

      K(i, 0) = X̃_{2i}(1, 1),   J(i, 0) = −X̃_{2i}(1, 3),   U_i = X̃_{2i+1}(1, 2),   V_i − (1 + Q)U_i = X̃_{2i+1}(1, 4),

  and the monomials of Observation M28 are η_{ℓ,1} = (−1)^{ℓ−1}Q^{ℓ(ℓ−1)/2}, η_{ℓ,2} = (−1)^ℓQ^{(ℓ−2)(ℓ−3)/2}, η_{ℓ,3} = (−1)^ℓQ^{(ℓ−1)(ℓ−2)/2}, η_{ℓ,4} = (−1)^ℓQ^{(ℓ−2)(ℓ−5)/2}.

**Proof of (a).** For k = 2 there is one index m, no binomial, and each side is one monomial. By Lemma P116 (e), X_s(1, ρ) = 1, X_s(2, ρ) = Q^{(s−2+ρ)/2} and X̃_κ(1, ρ) = 1, for the one ρ of the right parity.

F₁, ℓ = 1: c = 2m = s + κ, e₀ = m² − m, and e₀ + s(s−1)/2 + (1 − m)s = m² − m − ms + s(s+1)/2 = (s² + κ²)/4 − κ/2 = E₁. F₁, ℓ = 2: c = 2m + 1, m = (s + κ − 1)/2, e₀ = m², and m² − ms + s(s+1)/2 = (s² + κ² − 2κ + 2s + 1)/4, which is E₁ + (s − 2 + ρ)/2 with E₁ = (s² + κ² − 2κ + 5 − 2ρ)/4.

F₃, ℓ = 1: c = 2m − 1 = s + κ − 1, e₀′ = m² − m, and e₀′ + s(s−1)/2 + (1 − m)s + s − c − 1 = m² − 3m − ms + s²/2 + 3s/2 = (s² + κ² − 6κ)/4 = E₃ (the tuple m = 0 has c = −1 and is excluded; it would need s + κ = 0). F₃, ℓ = 2: c = 2m = s + κ − 1, e₀′ = m², and m² − 2m − ms + s²/2 + 3s/2 − 1 = (s² + κ² − 6κ + 2s + 1)/4, which is E₃ + (s − 2 + ρ)/2 with E₃ = (s² + κ² − 6κ + 5 − 2ρ)/4. ∎

**Proof of (b).** *The weights.* By the reflections K(i, m)(Q) = K(m, i)(1/Q) and K°(i, m)(Q) = K°(m, i)(1/Q) (Theorems 131, 132) and Theorem 137 (a): K(i, 0) is K(0, i) = a_i = X_{2i}(1, 1) at 1/Q. J(i, 0) = K(i, 0) − K(i, 1) by (A) of Theorem 131, which is K(0, i) − K(1, i) = b_i = −X_{2i}(1, 3) at 1/Q. U_i = K°(i, 0) is K°(0, i) = A_i + (1 + Q)B_i = X_{2i+1}(1, 2) at 1/Q (U₀ = 1, V₀ = 1 + Q). V_i − (1 + Q)U_i is K°(1, i) − (1 + Q⁻¹)K°(0, i) at 1/Q, and with U₁ = 1 + Q⁻¹, V₁ = Q + 3 + Q⁻¹ this is A_i(1 + Q⁻¹) + B_i(Q + 3 + Q⁻¹) − (1 + Q⁻¹)(A_i + (1 + Q)B_i) = B_i = X_{2i+1}(1, 4).

*The monomials.* The four closed forms reproduce the table of M28 row by row.

*The formula.* By Theorem 136 (b) and Theorem 137 (c), for κ = 2i (s ≡ ℓ − 1):

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = (−1)ˢQ^{i²−i}·[η_{ℓ,1}Q^{(s²−(ℓ−1)²)/4}X_s(ℓ, 1)·K(i, 0) + η_{ℓ,2}Q^{(s²−(ℓ−3)²)/4}X_s(ℓ, 3)·J(i, 0)],

and for κ = 2i + 1 (s ≡ ℓ), with αU_i + βV_i = (α + (1 + Q)β)U_i + β(V_i − (1 + Q)U_i):

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = (−1)ˢQ^{i²}·[η_{ℓ,3}Q^{(s²−(ℓ−2)²)/4}X_s(ℓ, 2)·U_i + η_{ℓ,4}Q^{(s²−(ℓ−4)²)/4}X_s(ℓ, 4)·(V_i − (1 + Q)U_i)].

Here i² − i = (κ² − 2κ)/4 and i² = (κ² − 2κ + 1)/4. With the weights and the monomials above, the coefficient of X_s(ℓ, ρ)·X̃_κ(1, ρ) is +Q^{(s²+κ²−2κ)/4} times Q to the power

    ρ = 1: ℓ(ℓ−1)/2 − (ℓ−1)²/4 = (ℓ−1)(ℓ+1)/4,   ρ = 3: (ℓ−2)(ℓ−3)/2 − (ℓ−3)²/4 = (ℓ−1)(ℓ−3)/4,
    ρ = 2: (ℓ−1)(ℓ−2)/2 − (ℓ−2)²/4 + ¼ = (ℓ−1)²/4,   ρ = 4: (ℓ−2)(ℓ−5)/2 − (ℓ−4)²/4 + ¼ = (ℓ−1)(ℓ−5)/4,

which is (ℓ − 1)(ℓ + 3 − 2ρ)/4 in each case. The signs: (−1)ˢ = (−1)^{ℓ−ρ}, times the sign of η, times −1 for ρ = 3 from J(i, 0), is +1 in each case. ∎

## 4. The collapse for every k

**Corollary 20 (proved, given Theorem 143 of v146 and Theorem 141 of v145: the terms are the bilinear forms of M29 and are summable).** Put, in ℚ((Q^{1/2})),

    C_{ℓ,ρ} = (−1)^{ℓ−ρ}·Q^{((ℓ−ρ)²+ℓ−1)/2}·N^{(k)}(ρ, 2ℓ)/(Q)∞   (1 ≤ ℓ, ρ ≤ k),
    𝔐_ρ = Σ_{κ≥0, κ≡ρ+1 mod 2} Q^{(κ²−2κ−(ρ−1)²)/4}·X̃_κ(1, ρ)·u_{−κ}/(Q)_κ,
    𝔐³_ρ = Σ_{κ≥1, κ≡ρ+k−1 mod 2} Q^{(κ²−6κ−(ρ−k+1)²−2k+2)/4}·X̃_{κ−1}(1, k + 1 − ρ)·u_{−κ}/(Q)_{κ−1}.

Then

    R_{k,ℓ} = Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔐_ρ,   R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔐³_ρ,

and det C = Q^{k(k−1)/4} (given the Macdonald identity of type C_k as in v142 §4).

**Proof.** Sum (a) of M29 over s with the factor (−1)ˢ/(Q)_s: by Lemma P117 with r = ℓ, Σ_s (−1)ˢQ^{s²/4}X_s(ℓ, ρ)/(Q)_s = (−1)^{ℓ−ρ}Q^{(ℓ−ρ)²/4}N^{(k)}(ρ, 2ℓ)/(Q)∞, and (ℓ − 1)(ℓ + 3 − 2ρ) + (ℓ − ρ)² = 2(ℓ − ρ)² + 2(ℓ − 1) − (ρ − 1)². For (b): ℓ² + 2ℓ − 2ℓρ + (ℓ − ρ)² = 2(ℓ − ρ)² + 2ℓ − ρ², and 2(k − 1)ρ − k² + 1 − ρ² = −(ρ − k + 1)² − 2k + 2. The determinant: C_{ℓ,ρ} is (−1)^{ℓ−ρ}Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)/(Q)∞ times Q^{(ℓ²+ℓ−1)/2}·Q^{ρ²/2}, and by v142 §4 det (Q^{−ρℓ}N^{(k)}(ρ, 2ℓ)) = Q^{−Σℓ²}(Q)∞^k; the exponents add up to Σ_ℓ (ℓ − 1)/2. That the terms are a summable family and that the sums 𝔐_ρ, 𝔐³_ρ converge, so that the sum over s and κ may be taken in this order, is Theorem 141 of v145 for every k (for k = 4 and F₁ also Theorem 136 (a)). ∎

For k = 4 and F₁ the statement is Corollary 19 of v142, proved, in another normalization: C_{ℓ,ρ_j}·𝔐_{ρ_j} = Λ_{ℓ,j}·𝔏_j.

**What it says.**

- The rule for F₁(k, ℓ) and the rule for F₃(k, ℓ) have the same coefficient matrix, the k × k matrix of the characters χ_{ρ,2ℓ} of M(k+1, 2k+1) up to signs and powers of Q, and it is invertible. They differ in the lattice sums only.
- The number of single sums is k: ⌈k/2⌉ with even κ (ρ odd) and ⌊k/2⌋ with odd κ (ρ even) for F₁. For k = 5 the rank is 3 + 2. This answers the question of v140 and v141 about the rank for k = 5 (the rank is exactly this for every k: Corollary 23 (b) of v146).
- The conjecture for the negative coefficients of the k components F₁(k, 1), …, F₁(k, k) (Observations M11, M15) is equivalent to k identities for the sums 𝔐_ρ, and the same for F₃ with 𝔐³_ρ.
- The weights of the lattice values are finitized characters too, at 1/Q, in the row r = 1.

## 5. Numerics

`psi_star/v143/allk.py`; groups 1 to 4 exact (Laurent polynomials in Q), groups 5, 6 power series with python-flint.

| Group | What | Range |
| --- | --- | --- |
| 1 | Lemma P116 (a) to (c) for k = 2, …, 7; (e); X^{(4)} against v142 | L ≤ 10, −k−2 ≤ r ≤ 2k+1, −k−3 ≤ s ≤ 2k+3 |
| 2 | Observation M29 (a) | the table of §2 |
| 3 | Observation M29 (b) | the table of §2 |
| 4 | Theorem 140 (b): the four weights; the closed forms of η | i ≤ 8 |
| 5 | Lemma P117 for k = 2, 3, 5, 6 | 0 ≤ r ≤ k+1, −1 ≤ s ≤ k+1, below Q¹⁰⁰ |
| 6 | det ((−1)^{ℓ−ρ}Q^{−ℓρ}N^{(k)}(ρ, 2ℓ)) = Q^{−k(k+1)(2k+1)/6}(Q)∞^k | k = 2, …, 5, below Q¹⁰⁰ |

How it was found. First the column κ = 0: for k = 2, …, 6 it is a monomial times X_s(ℓ, 1). Then, for fixed ℓ and κ, the sequence in s was tested for membership in the span of the Q^{s²/4}X_s(ℓ, ρ) by exact linear algebra at Q = 2 and Q = 3/5: it lies in it, with rank 3 and 2 for k = 5. The coefficients in that basis, at Q = 2 and Q = 3, are a power of Q times the value of X_κ(1, ρ) at 1/Q. For F₃ the row r = ℓ was the only one that fits, and the weights were found by a search over the length κ − 1, κ, κ + 1 and all (r, ρ′); the exponents by fitting a quadratic polynomial in ℓ, κ, ρ for k = 3, …, 6. For k = 4 the form of the weights is the reflection of Theorems 131, 132, which was known.

## 6. Remarks

1. **Two lengths (interpretation).** The sum that defines (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] is a polynomial with two parameters: with N_i = n₁ + … + n_i and ℓ = 1 the binomials are [N_{i+1} + N_{i−1}; 2N_i] with N₀ = 0 and 2N_{k−1} = s + κ, the pattern of the Cartan matrix of A_{k−2}, as in Melzer's sums, and the two parameters enter through s + κ and a linear term. M29 says that this polynomial is the sum over ρ of products of a finitized character of length s at Q and one of length κ at 1/Q. Replacing Q by 1/Q in a finitized character of M(p, p′) gives one of M(p′ − p, p′) (from memory), here M(1, k+1). Polynomial identities with two lengths occur in the literature on the Burge transform (O. Foda, K. S. M. Lee, T. A. Welsh, A Burge tree of Virasoro-type polynomial identities, arXiv:q-alg/9710025; not read); whether M29 is there, or follows from it, is not known to me. (The proof of M29 in v146 is by a path transform of this kind; see v146 §6 Remark 2.)
2. **A proof** for every k is in v146 (Theorem 143): induction on k through such a transform, on paths in a strip of k heights. For k = 3 the statements of v125 to v135 are in other variables; the comparison is Theorem 142 of v145: the collapse of Theorem 125 is the formula of Corollary 20, and the matrix 𝐙 is C in another basis.
3. **The pattern of v141, v142** (the coefficient series for k are the k² characters of M(k+1, 2k+1)) is M29 with Lemma P117, for F₁ and F₃ alike.
4. **What this does not touch.** The sums 𝔐_ρ and 𝔐³_ρ over the lattice values. They have the same shape for every k: the lattice values of k = 1 paired with finitized characters at 1/Q.

## 7. Open

1. A proof of Observation M29 (a) for k = 3 and k ≥ 5, and of (b) for k ≥ 3: done in v146 (Theorem 143), for every k.
2. The summability of the terms and the convergence of 𝔐_ρ, 𝔐³_ρ for general k: proved in v145 (Theorem 141).
3. The middle components (the series A_α, B_α of v105 for the other α): done in v144. They collapse with the same matrix C (Corollary 21 there), and one formula without correction polynomials gives the negative coefficients of all components for k ≤ 8 (Observation M30 there, verified).
4. k = 3: the matrix 𝐙 of v125 and its theta formulas against C; k = 2: the theta quotients of v104 to v108 against C. Both done in v145 (Theorem 142, Corollary 22).
5. The homogeneous parts: 𝔐_ρ with a_κ, b_κ in place of u_{−κ}, for every k. Their type for k = 3, 4, 5 is Observation M31 of v145 (small coefficients only over (Q)∞²); no closed form for k ≥ 4.

## Scripts

`psi_star/v143/allk.py` (the six groups of §5), `run_log.txt`, `README.md`.
