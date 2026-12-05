# Mock theta search: addendum v136 (k = 4: the collapse holds term by term, with four explicit kernel weights that are finite sums; numerical here, proved in v137 to v141; with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). After `addendum-v135.md` ChatGPT turned to the kernels for k = 4, which v125 §3 (d) had only as numerical ranks. Who did what: ChatGPT first tried to sum the innermost index at generic t (a ₄φ₄, set aside), then derived the coefficient of u_{−κ} in the form below, ran the tests proposed here and found the ranks, the basis rows, the polynomials and the Casoratians; the order of the steps (coefficient of u_{−κ} first, as in the proof of Theorem 125), the reasons why no single summation closes the finite sum, and the test of the rank term by term are from this session. All numbers below were recomputed here with my own code, directly from the rule of v101 (`psi_star/v136/`).

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v136/check_v136.py`, own code written from the notation line and §1; nothing from `rank4.py`; exact rational arithmetic at Q = 2/9, −5/13, 3/17, none of them used here or by ChatGPT). T_ℓ[s, κ] from the rule: Observation M27 (a) holds for ℓ = 1, …, 4, s ≤ 12, κ ≤ 16; for each parity of κ the 50 nonzero rows (ℓ, s ≤ 24) on the 16 columns κ ≤ 31 have rank 2, and the basis rows of (c) span them; w_i, w′_i, v_i, v′_i of §0 item 2 are the basis rows for κ ≤ 31; the Remark holds symbolically for i ≤ 8. All agree. Control: with n₁ added to the exponent e₀ of the rule the rank becomes 3.

Labels: **verified** (exact rational arithmetic at the stated values of Q, or symbolic in Q for the stated cases; no proof), **derivation**, **proved** (one small remark).

Notation of `docs/blr-components-theorems-v1.md` §0.2 (v101, v125): |Q| < 1; u_j the lattice values of k = 1; for k = 4 and 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i] (i = 1, 2, 3), χ = χ₁ + χ₂ + χ₃; R_{4,ℓ} = rule(F₁(4, ℓ)), the sum over 0 ≤ n₁ ≤ n₂ ≤ m and 0 ≤ j ≤ c of

  Q^{e₀}·[n₂−n₁+c₁; c₁]·[m−n₂+c₂; c₂]/(Q)_c · (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·u_{j−c},

c₁ = 2n₁ + χ₁, c₂ = 2(n₁+n₂) + χ₁ + χ₂, c = 2(n₁+n₂+m) + χ, e₀ = −Σ(n_i² + n_i) − (n₂−n₁)c₁ − (m−n₂)c₂ + mc (n₃ = m). New: T_ℓ[s, κ] is the sum of all terms with j = s and c − j = κ; it is a finite sum, over n₁ + n₂ + m = M with M = (s + κ − χ)/2, and it is zero unless s ≡ κ + χ (mod 2) and M ≥ 0. So R_{4,ℓ} = Σ_κ h_κ(ℓ)·u_{−κ} with h_κ(ℓ) = Σ_s T_ℓ[s, κ]. x = 1/Q.

---

## 0. Summary

1. **Observation M27 (verified here; proved in v137 to v141: (a) is Theorem 135 of v140, (b) and (c) are Corollary 17 of v139, (d) is Theorem 136 of v141; §1).** For k = 4 and each parity of κ, the rows T_ℓ[s, ·], over all four ℓ and all s, span a space of dimension 2. A basis is ℓ = 1 with s = 0, 2 (even κ) and with s = 1, 3 (odd κ). Exact at Q = 1/7 and Q = −3/11 for s ≤ 20, κ ≤ 25; symbolic in Q for the cases listed in §2.
2. **Four kernel weights.** The basis rows are the weight of k = 2 times a polynomial in 1/Q: for κ = 2i, w_i = Q^{i²−i}·P_{i,2i}/(Q)_{2i} and w′_i = Q^{i²−i+1}·P_{i+1,2i}/((Q)_{2i}(Q)₂); for κ = 2i + 1, v_i = −Q^{i²}·P_{i+1,2i+1}/((Q)_{2i+1}(Q)₁) and v′_i = −Q^{i²+2}·P_{i+2,2i+1}/((Q)_{2i+1}(Q)₃), with P the finite double sum of §1 (a).
3. **What it says.** The collapse for k = 4 has the form of k = 3 (Theorem 125) before the sum over s is taken: each term is a combination, with coefficients that do not depend on κ, of four fixed sequences in κ. So R_{4,ℓ} is a combination of four single sums Σ w_i u_{−2i}, Σ w′_i u_{−2i}, Σ v_i u_{−2i−1}, Σ v′_i u_{−2i−1}. This sharpens v125 §3 (d) for k = 4, where the rank 2 was seen after summation.
4. **The weights are not hypergeometric terms.** The polynomials have no product form, and the Casoratian of w, w′ is not a product (§2). For k = 3 the corresponding polynomial is (−x^{1/2}; x)_i; it is the part n₁ = 0 of P here.
5. **Not done.** F₃; k = 5. (That the coefficient series are the characters of M(5,9) and that their determinant is Q⁻¹, Observation M28 of v141, is proved in v142.) (Part (a) is proved in v140, Theorem 135; parts (b), (c) in v137 to v139; part (d), with the coefficients as functions of s, in v141, Theorem 136.)

---

## 1. The statement

**Observation M27 (verified here; proved in v137 to v141: (a) is Theorem 135 of v140, (b) and (c) are Corollary 17 of v139, (d) is Theorem 136 of v141; with another model).** Let k = 4.

- (a) *The terms (proved in v140, Theorem 135; first a derivation by ChatGPT, verified exactly for ℓ = 1, …, 4, s ≤ 8, κ ≤ 12 at Q = 1/7).* T_ℓ[s, κ] = (−1)ˢ·Q^{F}·P^{(ℓ)}_{M,κ}/((Q)_κ(Q)_s) with M = (s + κ − χ)/2,

    F = M² + M(χ₁ + χ₂ + 2χ₃ − κ) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃ − κχ + κ(κ−1)/2,
    P^{(ℓ)}_{M,κ} = Σ_{0≤n₁≤n₂, n₁+2n₂≤M} Q^{H}·[n₁+n₂+χ₁; n₂−n₁]·[M+n₁+χ₁+χ₂; M−n₁−2n₂],
    H = 2n₁² + 2n₁n₂ + 2n₂² + (2χ₁ + χ₂ − κ)n₁ + (χ₁ + 2χ₂ − κ)n₂.

  Write P_{M,κ} for ℓ = 1 (all χ_i = 0).
- (b) *Rank two.* For even κ and for odd κ separately, the vectors (T_ℓ[s, κ])_κ, for ℓ = 1, …, 4 and all s, span a space of dimension 2.
- (c) *Basis.* For even κ = 2i the rows T₁[0, ·] and T₁[2, ·], that is w_i and w′_i of §0, span it; for odd κ = 2i + 1 the rows T₁[1, ·] and T₁[3, ·], that is v_i and v′_i. So there are rational functions A, B of Q with

    T_ℓ[s, 2i] = A_{ℓ,s}·w_i + B_{ℓ,s}·w′_i,  T_ℓ[s, 2i+1] = A°_{ℓ,s}·v_i + B°_{ℓ,s}·v′_i  for all i.

- (d) *Consequence (proved in v141, Theorem 136, in ℚ((Q)); first stated given (b), (c) for all s and κ and the convergence of the sums over s).* R_{4,ℓ} = λ_ℓ·Σ_i w_i u_{−2i} + λ′_ℓ·Σ_i w′_i u_{−2i} + μ_ℓ·Σ_i v_i u_{−2i−1} + μ′_ℓ·Σ_i v′_i u_{−2i−1} with λ_ℓ = Σ_s A_{ℓ,s}, λ′_ℓ = Σ_s B_{ℓ,s}, μ_ℓ = Σ_s A°_{ℓ,s}, μ′_ℓ = Σ_s B°_{ℓ,s}.

**Remark (proved).** The part n₁ = 0 of P_{i,2i} is Σ_{n₂} Q^{2n₂²−2in₂}[i; 2n₂], the sum over even d of [i; d]·Q^{d(d−1)/2}(Q^{1/2−i})^d; by the q-binomial theorem it is the part with integer powers of x in (−Q^{1/2−i}; Q)_i = Π_{m=1}^{i}(1 + x^{m−1/2}) = (−x^{1/2}; x)_i. This product, divided into its parts with integer and half-integer powers, is what gives the two weights of 𝔘 for k = 3. The terms with n₁ ≥ 1 are new for k = 4 (the first is x⁶ in p₃).

**Why no single summation closes P (a derivation).** With N = n₁ + n₂ and d = n₂ − n₁ the quadratic part of H is (3/2)N² + d²/2, and the first q-binomial is [N + χ₁; d]: at fixed N the sum over d would be the q-binomial theorem, as for k = 3, if the second q-binomial did not depend on d. It does, through m − n₂ = M − (3N + d)/2. If instead N and m − n₂ are fixed, the second q-binomial is constant but s = 2M + χ − κ varies with d, the factor 1/(Q)_s enters, and the exponent of the whole term is (3/4)d² plus linear terms, which is not the form that the q-Gauss sum evaluates.

## 2. Numerics

`psi_star/v136/rank4.py`, log `run_log.txt` (twenty seconds). T is computed from the rule as written in the notation line, not from (a).

| check | range | result |
|---|---|---|
| (a): T from the rule against the formula with F, P, H | ℓ = 1…4, s ≤ 8, κ ≤ 12, exact at Q = 1/7 | equal |
| (b), (c): rank of the 42 rows (ℓ, s), s ≤ 20, on the 13 columns κ ≤ 25 of one parity; the two basis rows span all rows | exact at Q = 1/7 and at Q = −3/11, both parities | rank 2; true |
| Σ_{s≤60} T_ℓ[s, κ] against h_κ(ℓ) summed as in `psi_star/v125/rank.py` | κ ≤ 12, Q = 1/7 | difference 2·10⁻³⁸ |
| (c) symbolic in Q: A, B from κ of two values of i, tested on the next three | the eight cases below | true |

ChatGPT found the same ranks at Q = 1/7 and Q = 1/5, and checked its symbolic decompositions for κ ≤ 13.

**The polynomials** p_i = P_{i,2i}, p′_i = P_{i+1,2i} in x = 1/Q:

| i | p_i | p′_i |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 1 | 2 |
| 2 | 1 + x² | 2 + x + 2x² |
| 3 | 1 + x² + x³ + x⁴ + x⁶ | 2 + x + 3x² + 2x³ + 3x⁴ + x⁵ + x⁶ |
| 4 | 1 + x² + x³ + 2x⁴ + x⁵ + 2x⁶ + x⁷ + 2x⁸ + x⁹ + x¹⁰ | 2 + x + 3x² + 3x³ + 5x⁴ + 4x⁵ + 5x⁶ + 3x⁷ + 4x⁸ + 2x⁹ + 2x¹⁰ |

(i = 5, 6 are in the log; the coefficients are non-negative.) ChatGPT factored p_i for i ≤ 10 over ℚ: p₄, p₅, p₆ are irreducible, p₇, p₈ have a few cyclotomic factors and one factor of degree 24 and 22.

**The Casoratian** C_i = w_i·w′_{i+1} − w_{i+1}·w′_i: C₀ = Q/((1−Q)⁴(1+Q)²), C₁ = Q²/((1−Q)⁸(1+Q)⁴(1+Q²)(1+Q+Q²)), and C₂ has the numerator Q·(Q⁶ + Q⁴ − 1); ChatGPT reports a factor of degree 13 with nine terms in the numerator of C₃. If w and w′ spanned the solutions of a recurrence of order two with coefficients rational in Q and Qⁱ, the quotients C_{i+1}/C_i would be values of one rational function; the numerators do not look like that. So the two weights should be kept as finite sums.

**Some coefficients** (symbolic in Q):

| ℓ, s, parity of κ | A | B |
|---|---|---|
| 1, 4, even | −Q⁵/(Q)₄ | Q³/((1−Q)(1−Q⁴)) |
| 2, 3, even | Q²/(Q)₃ | −Q/(1−Q) |
| 3, 4, even | −Q⁴(1+Q)/(Q)₄ | Q³(1−Q⁵)/((1−Q)(1−Q³)(1−Q⁴)) |
| 4, 5, even | Q⁹(1+Q)/(Q)₅ | −Q⁸/((1−Q)(1−Q³)(1−Q⁴)) |
| 2, 2, odd | 1 | −(1−Q³)/Q² |
| 3, 3, odd | Q(Q⁴−Q−1)/((1−Q²)(1−Q³)) | (1+Q²)/Q |
| 4, 4, odd | −Q⁵(Q⁴−Q−1)(1−Q)/(Q)₄ | −Q³/(1−Q²) |
| 1, 5, odd | Q⁷(Q³−Q−1)(1−Q)/(Q)₅ | Q⁴(1−Q³)/((1−Q)(1−Q⁴)(1−Q⁵)) |

(The script prints these in factored form; the table rewrites the denominators with the factors 1 − Qⁿ.)

## 3. Remarks

1. **What a proof needs.** Statement (c) for ℓ = 1 says: for every m ≥ 2 the sequence i ↦ Q^{F}·P_{i+m,2i} is a combination of i ↦ Q^{i²−i}P_{i,2i} and i ↦ Q^{i²−i+1}P_{i+1,2i} with coefficients free of i. This is a relation between three finite double sums, and it should follow from the Pascal relations of the two q-binomials in P, perhaps after finding the right recurrence in M at fixed κ. For the other ℓ the same with the χ_i in P.
2. **The side of s.** For k = 3 the factors in s are terms of the series Z_ℓ, ζ_ℓ, as simple as the weights in κ. Here the coefficients A, B have the denominators (Q)_s and numerators with factors such as Q⁴ − Q − 1 and Q³ − Q − 1 in the basis chosen; another basis of the two-dimensional space may make both sides simpler. This was not examined.
3. **The ranks of v125 §3 (d).** For k = 4 they follow from (b), given the convergence of the sums over s. For k = 5 the same test was not run.
4. **Set aside.** The sum over the innermost index before the coefficient of u_{−κ} is taken is a non-terminating series in the contour variable t of ₄φ₄ type with a relation between its parameters; no transformation was found for it, and the proof of Theorem 125 does not suggest that one is needed. A search for a recurrence of order two in i for h_{2i}(ℓ), with polynomial coefficients of total degree at most 7 in Q and Qⁱ, found none; the Casoratians explain why.

## 4. Open

1. Observation M27 is proved: part (a) in v140 (Theorem 135), parts (b), (c) in v137 to v139 (Theorems 131 to 134, Corollary 17), part (d) in v141 (Theorem 136).
2. The coefficient series: they are, in a suitable basis, the sixteen characters of M(5,9) with determinant Q⁻¹ (Observation M28 of v141, proved in v142: Theorems 138, 139).
3. A better basis of the two spaces (Remark 2); F₃(4, ℓ) and the middle components; k = 5.

## Scripts

`psi_star/v136/rank4.py` (the five groups of checks of §2), `run_log.txt`, `README.md`.
