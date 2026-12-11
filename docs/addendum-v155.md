# Mock theta search: addendum v155 (the method of v154 for k ≥ 2, a negative result: the row sums with the moments of S in place of the lattice values differ from the negative cone sums by a series that is a polynomial for k = 1 and for no tested case with k ≥ 2; a partner of the theta functions of level 2k + 1 made of partial theta functions, which is S for k = 1, fails as well)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v154.md`, whose open item 4 it takes up: the row sums of k ≥ 2 as moments of one series, as a way to a form of the negative coefficients without the lattice values of k = 1.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v155/check_v155.py`, own code from the text and from v151, v154; nothing from `rows.py`; the helpers for X, Y_κ, N^{(k)}, b_β and the cone sums are those of my check of v151; exact, series in s; 5 seconds for k ≤ 5 below Q¹²⁰). The bracket is computed from its definition s^{1−r}·Σ_M b[M](f_{M−r} − f_{M+r}), not from the reduced form of §1. b[M] = b_β(M − 1) has the closed form of §0 and is odd. The coefficients of S from the simple fractions of v154 §6 Remark 4 agree with the double sum of §1 (N ≤ 5, below Q³⁰). **⟨L(sz) + L(s/z)⟩_r = 4𝒩⁻_{(2k+3−2r,β)}** for k ≤ 5, every ℓ, 1 ≤ r ≤ k + 1 (70 cases, below Q¹²⁰). **Lemma P148** for f = F from the left side, with C_{ℓ,ρ} from N^{(k)}, Y_κ and π_κ from their recurrence: k = 2, ℓ = 1, 2, r = 1, 2, 3, below Q³⁶ (against ⟨S⟩_r instead it fails). **Observation M37 (a)**: the seven polynomials for k = 1; for 2 ≤ k ≤ 5 (68 cases) all coefficients from Q⁶⁰ to Q¹¹⁹ positive and nonzero up to the top; the table for k = 2; 1640 to 8112 at Q⁵⁹ and 182482 at Q¹¹⁹ (ℓ = r = 1), as stated; the products with (Q)∞ and (Q²; Q²)∞ have 95 to 120 nonzero coefficients of 120 over all 68 cases. **(b)**: for k = 1, −s·B̂(s)/2 = (Q)∞ and the partner weights are those of S; for k ≥ 2, −s·B̂/2 has constant term 1, ⟨F^{(k)}_β⟩_r has coefficients of both signs in the top 30 orders in every case, the first terms and the sizes 130 and 2738 for k = 2, ℓ = r = 1 as stated; after multiplication with −s·B̂/2, 67 to 110 nonzero coefficients of 120 over all cases (the addendum quotes 91 to 102 for the cases it prints; not sparse either way: a theta series has about 15 nonzero coefficients below Q¹²⁰). Numerically (30 digits, Q = 0.3): Θ·E = (z − z⁻¹)z⁻¹B₁(z) (§3), the quasi-periodicity E^{(k)}_β(Qz) = −Q^{2−P/2}z^{4−P}E^{(k)}_β(z) for k ≤ 3, and the partial theta values of §4 Remark 2 for i ≤ 3. The proof of Lemma P148 was read (orthogonality, Lemma P136, E·J = (Q)∞), and the reduction of the bracket of a symmetric series to the form of §1 (oddness of b). No gap. That ⟨F⟩_r is not a polynomial for k ≥ 2 is, as the addendum says, an observation on truncated series. Slips of my own, all of truncation: the bracket divides by s^{r−1}, so the coefficient series need a margin (the first run gave wrong top coefficients); the list of b[M] was cut too low for the tails T_i of the partner (the last weight differed); and two runs were killed for memory (exact Gaussian binomials for large κ).

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (both results read line by line and tested independently from definitions). `Lemma P148` (`70` exact bracket identities `⟨L(sz) + L(s/z)⟩_r = 4𝒩⁻` for `k ≤ 5` below `Q¹⁴⁰`, plus direct left-hand side check for `k = 2, 3`); `Observation M37` (a), (b) extended to **`Q¹⁴⁰`** across all `68` cases (`2 ≤ k ≤ 5`), confirming `min_nz = (95, 67)/120`.

Labels: **proved, given …**, **verified**, **derivation** (a computation written out but not checked step by step by a script), **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v151, v154: k ≥ 1, 1 ≤ ℓ ≤ k, P = 2k + 1, β = P − 2ℓ, p = 2k + 3; s = Q^{1/2}; the lattice values u_j of k = 1; H_κ, Θ, E, J(z) = (Q)∞/E(z), L(x) = Σ γ_n xⁿ, S(z), the polynomials π_κ, v_κ = Q^{κ/2}·CT[½Θ·E·S·H_κ] (v154); Y_κ(r, ρ), 𝒳_{r,ρ} = Σ_κ Y_κ(r, ρ)H_κ/(Q)_κ, G_{r,ρ} = Θ·𝒳_{r,ρ}, C_{ℓ,ρ}, B_β(z) = Σ_m b_β(m)z^{−m} (v151); 𝒩⁻_{(α,β)} the negative cone sums. New here:

- b[M] = b_β(M − 1), so b[M] = ε(−1)ᵗQ^{(M²−ℓ²)/(2P)+(ℓ−1)/2} for M = Pt + εℓ and 0 otherwise; b[−M] = −b[M], b[M + P] = −Q^{M+P/2}·b[M].
- θ_r(z) = (z^r − z^{−r})·z⁻¹·B_β(z) = Σ_M b[M]·(z^{r−M} − z^{−r−M}), for an integer r ≥ 1.
- For a symmetric series f(z) = Σ_N f_N z^N:   ⟨f⟩_r = s^{1−r}·CT[f·θ_r] = s^{1−r}·Σ_M b[M]·(f_{M−r} − f_{M+r}) (the *bracket*; a series in Q for the series f used here).
- F(z) = S(z) + L(sz) + L(s/z) = Π(z)/E(z) (Corollary 29 of v154).
- T_i = Σ_{M>Pi} b[M]s^M and B̂(s) = Σ_M b[M]s^M (a theta constant; −s·B̂(s)/2 is a series in Q with constant term 1).

---

## 0. Summary

1. **Lemma P148 (proved, given Lemmas P135, P136 of v151; §1).** Let f be a symmetric series (a power series in s whose coefficient of s^m is a Laurent polynomial in z of degree ≤ m), and x_κ = Q^{κ/2}·CT[½Θ·E·f·H_κ] its moments. Then for every k, ℓ and r

       Σ_ρ C_{ℓ,ρ}·Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ = ½·s^{r−1}·⟨f⟩_r.

   So a row sum with any sequence of moments in place of the lattice values is a constant term against the one theta function θ_r. For f = −½(L(sz) + L(s/z)) the left side is Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} (Theorem 144), and Theorem 146 says ⟨L(sz) + L(s/z)⟩_r = 4·𝒩⁻_{(2k+3−2r, β)} for 1 ≤ r ≤ k + 1.
2. **What the method of v154 gives for every k (proved, given Lemma P148, Theorems 146, 149; §1).** For 1 ≤ r ≤ k + 1:

       −4·𝒩⁻_{(2k+3−2r, β)} = ⟨S⟩_r − ⟨F⟩_r.

   ⟨S⟩_r is twice the row sum with the moments v_κ of S in place of the lattice values, divided by s^{r−1}; it is a convergent sum over the coefficients of S, which are q-hypergeometric. ⟨F⟩_r is twice the row sum with the polynomials π_κ. So the question is whether ⟨F⟩_r is elementary.
3. **Observation M37 (verified; §2).** (a) For k = 1, ⟨F⟩_r is a polynomial for every r (a finite sum, by Corollary 29; r ≤ 7: 0, 2, 6, 8 + 2Q, 8 + 4Q², …). For 2 ≤ k ≤ 5, every ℓ and 1 ≤ r ≤ k + 1 (68 cases) it is not a polynomial below Q¹²⁰: from Q⁶⁰ on all coefficients are positive, and they grow (k = 2: between 1640 and 8112 at Q⁵⁹; 182482 at Q¹¹⁹ for ℓ = r = 1); the products with (Q)∞ and with (Q²; Q²)∞ are not sparse. (b) The partner S^{(k)}_β of θ_r made of partial theta functions (§2), which is S for k = 1, does not give a polynomial either for 2 ≤ k ≤ 5: its bracket has coefficients of both signs that grow, and the product with the theta constant B̂(s) is not sparse.
4. **Why k = 1 is different (interpretation; §3).** θ_r = U_{r−1}·Θ·E^{(k)}_β with the theta quotient E^{(k)}_β = (z − z⁻¹)z⁻¹B_β(z)/Θ(z). For k = 1 this is E, the reciprocal of a theta function, whose expansion in the H_κ has the coefficients s^κ; then ⟨F⟩_r is a finite combination of the π_κ. For k ≥ 2 it is a quotient of positive index, the expansion of θ_r/Θ in the H_κ is infinite, and the recurrence of v154, which rests on E, does not apply to it.

What this means: the moments of S do not give a form of the negative coefficients of k ≥ 2 without a second, non-elementary series. This extends Observation M35 (b) of v148 (the single sums of k = 2) to the combinations with the characters, for k ≤ 5. What did not work is in §4 Remark 1, with the tests.

---

## 1. The bracket

**Lemma P148 (proved, given Lemmas P135, P136 of v151).** For f and x_κ as in §0 item 1, and every k ≥ 1, 1 ≤ ℓ ≤ k and integer r ≥ 1:

    Σ_{ρ=1}^{k} C_{ℓ,ρ}·Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·x_κ/(Q)_κ = ½·CT[f(z)·θ_r(z)] = ½·s^{r−1}·⟨f⟩_r.

*Proof.* The order of x_κ is ≥ κ (as (F2) of v154 §1) and the order of Y_κ(r, ρ) is ≥ (κ − r − 5k − 2)/2 (Lemma P135), so the sum over κ converges, and by the orthogonality Σ_κ Q^{−κ/2}Y_κx_κ/(Q)_κ = CT[½Θ·E·f·𝒳_{r,ρ}] = ½·CT[E·f·G_{r,ρ}]. Here G_{r,ρ} = (z^{−r} − z^r)(ϑ_ρ − ϑ_{−ρ}) (Lemma P135), C_{ℓ,ρ} = (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)/(Q)∞, and Σ_ρ (−1)^{ℓ−ρ}Q^{((ℓ−ρ)²+ℓ−1)/2}N^{(k)}(ρ, 2ℓ)(ϑ_ρ − ϑ_{−ρ}) = −z⁻¹J(z)B_β(z) (Lemma P136). So Σ_ρ C_{ℓ,ρ}G_{r,ρ} = J(z)·θ_r(z)/(Q)∞, and E·J = (Q)∞. ∎

*The three cases.* Write R[x] for the left side.

- f = −½(L(sz) + L(s/z)): x_κ = u_{−κ} (Theorem 144 of v149), so R[u] = Σ_ρ C_{ℓ,ρ}𝔑_{r,ρ} = −Q^{(r−1)/2}𝒩⁻_{(2k+3−2r,β)} for 1 ≤ r ≤ k + 1 (Theorem 146 of v151), that is ⟨L(sz) + L(s/z)⟩_r = 4·𝒩⁻_{(2k+3−2r,β)}. (This is Lemma P137 of v151 in the present notation: ⟨L(sz) + L(s/z)⟩_r = 2s^{1−r}·Σ_{n≥1} γ_n sⁿ(b[n + r] − b[n − r]).)
- f = S: x_κ = v_κ (Lemma P146 of v154). With the coefficients of S, [z^N]S = s^{|N|}𝔰_{|N|}, 𝔰_N = Σ_n (Q)_nQ^{n+1}·Σ_j [n + N + j; n][n + j; n]Qʲ = Σ_i w_iQ^{iN} (v154 §6 Remark 4):

      ⟨S⟩_r = 2·s^{1−r}·( 𝔰₀·b[r] + Σ_{n≥1} 𝔰_n·sⁿ·(b[n + r] − b[n − r]) ).

- f = F: x_κ = π_κ (Corollary 29 of v154).

Since v_κ = 2u_{−κ} + π_κ (Theorem 149), R[v] = 2R[u] + R[π], which is −4·𝒩⁻_{(2k+3−2r,β)} = ⟨S⟩_r − ⟨F⟩_r for 1 ≤ r ≤ k + 1.

---

## 2. Observation M37

*The partner.* For k = 1 the weights of S are w_i = Q^{−i(i+1)}(𝒫_i/(Q)∞ − 1) with the partial sums 𝒫_i of the pentagonal series, and (derivation, verified in part 5 of the script) (Q)∞ = −(s/2)·B̂(s) and (Q)∞ − 𝒫_i = −s·T_i for the theta coefficients b[M] of k = 1: b[M]s^M runs through the pentagonal terms. So

    w_i = −2·Q^{−i(i+1)}·T_i/B̂(s)   (k = 1),

the tail of the theta constant beyond M = Pi, divided by the theta constant. For general k and β define S^{(k)}_β(z) = Σ_i w_i·(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)) with these weights for the b[M] of (k, β), and F^{(k)}_β = S^{(k)}_β + L(sz) + L(s/z). It is the series whose poles at sQⁱz = 1 carry 2Q^{−i(i+1)}·(1 − T_i/B̂(s)), the part of the theta constant up to M = Pi over the whole; the value of θ_r at the pole is a multiple of B̂(s), so the residues of F^{(k)}_β·θ_r contain no quotient. This was the reason to try it.

**Observation M37 (verified).**

(a) *The series S.* For k = 1 and r ≤ 7, ⟨F⟩_r = s^{1−r}·Σ_{j=0}^{r−1} Σ_κ s^{−κ}π_κ·CT[Θ·z^{r−1−2j}·H_κ]/(Q)_κ, a finite sum, and it is the polynomial 0, 2, 6, 8 + 2Q, 8 + 4Q², 8 − 4Q + 2Q² + 4Q³ + 2Q⁴, 8 − 4Q − 6Q² + 4Q³ + 6Q⁴ + 4Q⁶ for r = 1, …, 7. For 2 ≤ k ≤ 5, every ℓ and 1 ≤ r ≤ k + 1 (68 cases), below Q¹²⁰: ⟨F⟩_r has nonzero coefficients beyond Q⁴⁰; all coefficients from Q⁶⁰ to Q¹¹⁹ are positive; the products with (Q)∞ and (Q²; Q²)∞ have between 97 and 112 nonzero coefficients of 120 in the cases printed. First terms for k = 2:

| ℓ, r | ⟨F⟩_r |
| --- | --- |
| 1, 1 | −2Q + 2Q² + 4Q³ + 2Q⁴ + 2Q⁶ + 4Q⁸ + 6Q¹⁰ + 2Q¹¹ + … |
| 1, 2 | 2 − 2Q + 4Q² + 4Q³ + 2Q⁴ + 2Q⁵ + 6Q⁶ + 4Q⁷ + 6Q⁸ + … |
| 1, 3 | 4 + 4Q² + 2Q³ + 2Q⁴ + 4Q⁵ + 10Q⁶ + 10Q⁷ + 12Q⁸ + … |
| 2, 1 | 2Q + 2Q² − 2Q³ + 4Q⁴ + 6Q⁶ + 4Q⁷ + 4Q⁸ + 8Q⁹ + … |
| 2, 2 | 4Q + 2Q² + 2Q³ + 4Q⁴ + 6Q⁵ + 8Q⁶ + 4Q⁷ + 12Q⁸ + … |
| 2, 3 | 2 + 4Q + 4Q² + 4Q³ + 10Q⁴ + 6Q⁵ + 10Q⁶ + 10Q⁷ + 12Q⁸ + … |

For k = 2 the identity of Lemma P148 for f = F was also checked from the left: the row sums with π_κ, summed through the characters, give ½·s^{r−1}⟨F⟩_r (ℓ = 1, 2, r = 1, 2, 3, below Q³⁶).

(b) *The partner.* For k = 1 the weights −2Q^{−i(i+1)}T_i/B̂(s) are the weights of S (10 weights below Q⁶⁵; 15 below Q¹²⁵). For 2 ≤ k ≤ 5, every ℓ and 1 ≤ r ≤ k + 1, ⟨F^{(k)}_β⟩_r is not a polynomial below Q¹²⁰: the coefficients have both signs and grow (k = 2, ℓ = r = 1: −2Q + 4Q³ + 2Q⁴ − 4Q⁶ − 2Q⁷ + 2Q⁸ − …, largest absolute value 130 below Q⁶⁰ and 2738 below Q¹²⁰), and the product with −s·B̂(s)/2 has between 91 and 102 nonzero coefficients of 120 in the cases printed.

---

## 3. Why k = 1 is different (interpretation)

By Lemma P123 of v148, CT[Θ·E·z^N] = τ(N) − τ(N − 2), and τ(N) = b[N + 1] for the b[M] of k = 1; so Θ·E = (z − z⁻¹)·z⁻¹B₁(z), and θ_r = U_{r−1}(z)·Θ(z)·E(z) with U_{r−1} = (z^r − z^{−r})/(z − z⁻¹). Then ⟨F⟩_r = s^{1−r}·CT[Π·Θ·U_{r−1}], a finite combination of the π_κ with κ ≤ r − 1.

For general k put E^{(k)}_β = (z − z⁻¹)·z⁻¹B_β(z)/Θ(z), so that θ_r = U_{r−1}·Θ·E^{(k)}_β. From b[M + P] = −Q^{M+P/2}b[M] and Θ(Qz) = Q⁻³z⁻⁴·((1 − Q²z²)/(1 − z²))·Θ(z) one gets (derivation) E^{(k)}_β(Qz) = −Q^{2−P/2}·z^{4−P}·E^{(k)}_β(z). For k = 1 this is E(Qz) = −sz·E(z), the behaviour of the reciprocal of a theta function, and the coefficients of E in the basis H_κ are s^κ; the relations (1 − sQⁿz)(1 − sQⁿ/z)𝓔_n = 𝓔_{n−1}, on which v154 rests, are relations for E. For k ≥ 2 the exponent 4 − P is negative: E^{(k)}_β is a theta quotient of positive index with poles at the zeros of Θ off the unit circle, its coefficients in the basis H_κ are finite sums of the b[M] (of the size Q^{κ²/(2P)}), and they satisfy no relation of this kind. In the language of v154: the moments of S are known against Θ·E, and θ_r/Θ is not a polynomial multiple of E.

---

## 4. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | The method of v154 for k ≥ 2: the moments v_κ of S in place of the lattice values in the row sums, with the hope that the difference to the negative cone sums, ⟨F⟩_r, is a polynomial as for k = 1. | Part 4 of `rows.py`: not a polynomial in any of the 68 cases with 2 ≤ k ≤ 5, below Q¹²⁰; positive, growing coefficients. | The polynomials π_κ of k = 1 enter the row sums of k ≥ 2 through infinite sums. No shortcut; the same conclusion as Observation M35 (b) of v148, now for the combinations with the characters and for k ≤ 5. |
   | (ii) | A product that makes ⟨F⟩_r sparse. | In the script: (Q)∞ and (Q²; Q²)∞, k ≤ 5. In a scratch run for k = 2 below Q¹⁰⁰, not kept: also (Q)∞², (Q; Q²)∞, (Q)∞²/(Q²; Q²)∞, (Q²; Q²)∞²/(Q)∞. At least 82 of 100 coefficients nonzero in every case. | ⟨F⟩_r is not one of these products times a sparse series. Other products, or a sum of two terms, were not tried. |
   | (iii) | A partner that depends on k: weights made of the partial theta functions of B_β at the poles, which is S for k = 1 (§2). | Part 5: not a polynomial for 2 ≤ k ≤ 5; signed, growing coefficients; not sparse after multiplication with the theta constant. | The cancellation of the theta constant in the residues is not enough. The partner has no q-hypergeometric form that is known, so even a positive outcome would not have answered the question by itself. |

2. **A lead that was not followed (derivation, not checked by a script).** With 𝒯_r(c) = b[r] + Σ_{n≥1} cⁿ(b[n + r] − b[n − r]) one has ⟨S⟩_r = 2s^{1−r}·Σ_i w_i·𝒯_r(sQⁱ). The partial theta function Σ_{M≥1} b[M]c^M at c = sQⁱ is (−1)ⁱQ^{−Pi(i+1)/2}·T_i, and w_i = −Q^{−i(i+1)}·Σ_{|m|>i} (−1)^m Q^{m(3m−1)/2}/(Q)∞. So (Q)∞·⟨S⟩_r is, up to finitely many terms for each i, a sum over i ≥ 0, |m| > i, M > Pi of signed powers of Q with the quadratic form (3m² + M²/P − p·i²)/2 of signature (2, 1), positive on the cone of summation; its part in (M, i) is the binary form of the cone sums 𝒩⁻. So the row sums with the moments of S are, times (Q)∞, sums over a cone of a ternary form. Whether such sums satisfy a relation with the binary cone sums was not examined.

3. **The values for k = 1 and r > 2.** The polynomials of Observation M37 (a) for r ≥ 3 are the combinations of π₀, …, π_{r−1} belonging to U_{r−1}; they are consequences of Corollary 29 and carry no new information.

---

## 5. Numerics

`psi_star/v155/rows.py` (python-flint, exact; 1 second; `python3 rows.py 120 5`, 2 seconds, `run_log_120_5.txt`).

| Part | What | Range (second run) |
| --- | --- | --- |
| 1 | ⟨L(sz) + L(s/z)⟩_r = 4·𝒩⁻_{(2k+3−2r,β)} against the cone sums | k ≤ 3, every ℓ, 1 ≤ r ≤ k + 1: 20 cases, below Q⁶⁰ (Q¹²⁰) |
| 2 | k = 1: ⟨F⟩_r against the finite sum of Corollary 29; polynomial | r ≤ 7, below Q⁶⁰ (Q¹²⁰) |
| 3 | k = 2: Lemma P148 for f = F, the left side from C_{ℓ,ρ}, Y_κ(r, ρ), π_κ | ℓ = 1, 2, r = 1, 2, 3, below Q³⁶ |
| 4 | Observation M37 (a) | 2 ≤ k ≤ 4: 38 cases below Q⁶⁰ (2 ≤ k ≤ 5: 68 cases below Q¹²⁰) |
| 5 | Observation M37 (b); the weights of the partner for k = 1 | the same |

---

## 6. Open

1. A check of this addendum by the second instance.
2. The lead of §4 Remark 2: a relation between the ternary sums (Q)∞·⟨S⟩_r and the binary cone sums.
3. A form of the negative coefficients of k ≥ 2 without the lattice values of k = 1 remains open (§0.5 of the theorems document). What exists: the rule with the lattice values (Corollaries 27, 28), the double sums over a, b ≥ 0 of signed powers (Lemma P134 of v150), and with v154 the lattice values themselves as single sums over the numbers H_m(1) minus polynomials.

## Scripts

`psi_star/v155/rows.py` with `run_log.txt` and `run_log_120_5.txt`; `psi_star/v155/README.md`.
