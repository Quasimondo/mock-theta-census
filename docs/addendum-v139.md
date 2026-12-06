# Mock theta search: addendum v139 (k = 4: ℓ = 2, 3, 4 lie in the spaces of ℓ = 1; parts (b), (c) of Observation M27 for all ℓ, given its part (a), which is proved in v140; with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). After `addendum-v138.md`. Who did what: ChatGPT found and proved the case ℓ = 2: the identities (E), (O) and the endpoint (O₀) below, through the generating functions of v137, v138 and a boundary correction, and the extension of the system of v138 to m = −1 that gives the endpoint. From this side: the check of that argument, the termwise form of (E) and (O) (Pascal's rule and two shifts, no generating function), the remark that ℓ = 2 lands in the same space as ℓ = 1, the cases ℓ = 3, 4 through (C1), (C2) of Lemma P110, and the script.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v140/check_v137_140.py`, one script for v137 to v140, own code from the texts, v101 §1 and v136; nothing from the scripts of v137–v140 or of ChatGPT; exact, Laurent polynomials in Q; one second). **Theorem 133**: (E) and (O) termwise for −2 ≤ i ≤ 6, m ≤ 6 (i + m ≥ 0), and the two minors Q² and 1 of (c). **Theorem 134** (a) for M, κ ≤ 12. Lemma P112 is tested through (O) at m = 0. Corollary 17 is the combination; its content (rank two over all ℓ, s, with the stated bases) was checked at three rational values of Q in my check of v136.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exact, by the script).

Notation of `docs/blr-components-theorems-v1.md` §0.2, of v136, v137 and v138: [n; k] the Gaussian binomial in Q; P^{(ε,δ)}_{M,κ} the family of v137 §4, so that the sums of Observation M27 (a) are P^{(0,0)} for ℓ = 1, P^{(1,0)} for ℓ = 2 and P^{(1,1)} for ℓ = 3, 4; K, J, a_m, b_m, c_m, e_m as in Theorem 131; K°, J°, U_i, V_i, A_m, B_m as in Theorem 132, and c°_m, e°_m for the sequences c_m, e_m there; E = 2(a²−ad+d²). J°(i, −1) is defined by the same sum as J°(i, m), with m = −1. Coefficients:

    g_m = Q^{−m−2}(c_m − c_{m+1}),  h_m = Q^{−m−2}(e_m − e_{m+1})  (m ≥ 0),
    g°₀ = 1, h°₀ = 0,  g°_m = Q^{−m−2}(c°_{m−1} − c°_m),  h°_m = Q^{−m−2}(e°_{m−1} − e°_m)  (m ≥ 1).

---

## 0. Summary

1. **Theorem 133 (proved, given Theorems 131, 132 and Lemma P112; §1, §2).** ℓ = 2: P^{(1,0)}_{i+m,2i} = Q^{i−m−2}·(J(i, m) − J(i, m+1)) and P^{(1,0)}_{i+m,2i+1} = Q^{i−m−1}·(J°(i, m−1) − J°(i, m)), termwise. Hence both arrays have rank exactly two, in Qⁱ times the spaces of ℓ = 1.
2. **Theorem 134 (proved, given Theorem 133 and Lemma P110; §1, §3).** ℓ = 3, 4: P^{(1,1)}_{M−2,κ} = Q^{κ−1}·[Q^{−M}(P^{(1,0)}_{M,κ} − P^{(1,0)}_{M−1,κ}) − P^{(0,0)}_{M,κ}]. Hence both arrays of P^{(1,1)} have rank exactly two, in Q^{2i} times the spaces of ℓ = 1.
3. **Corollary 17 (proved, given Theorems 131, 132, 133, 134 and Theorem 135 of v140, which is part (a) of Observation M27).** Parts (b) and (c) of Observation M27: for each parity of κ the rows T_ℓ[s, ·], over all four ℓ and all s, lie in the two-dimensional space spanned by w, w′ (even κ) or v, v′ (odd κ).
4. **What is left of M27.** Part (a), the formula for T_ℓ[s, κ], is proved in v140 (Theorem 135); part (d) is proved in v141 (Theorem 136). The coefficient series are identified in v141 (Observation M28); the proof is in v142.

---

## 1. The statements

**Lemma P112 (proved, given Lemma P111 of v138).** Put ℋ₋₁ = Σ_{d≥0} Q^d·S_d/(Qw; Q)_{2d}. Then Σ_{i≥0} zⁱ·J°(i, −1) = ℋ₋₁/(1 − z), and ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w). Hence J°(i, −1) = J°(i, 0) + Q·U_i for all i ≥ 0.

**Theorem 133 (proved, given Theorems 131, 132 and Lemma P112; with another model).**

- (a) *Termwise.* For all integers i and all m ≥ 0:

    (E)  P^{(1,0)}_{i+m,2i} = Q^{i−m−2}·(J(i, m) − J(i, m+1)),
    (O)  P^{(1,0)}_{i+m,2i+1} = Q^{i−m−1}·(J°(i, m−1) − J°(i, m)).

- (b) *In the spaces of ℓ = 1.* For all i, m ≥ 0:

    P^{(1,0)}_{i+m,2i} = Qⁱ·(g_m·K(i, 0) + h_m·J(i, 0)),   P^{(1,0)}_{i+m,2i+1} = Qⁱ·(g°_m·U_i + h°_m·V_i).

  In particular (O₀): P^{(1,0)}_{i,2i+1} = Qⁱ·U_i.
- (c) *Rank.* Both arrays (over i, m ≥ 0) have rank exactly 2; the minors at i, m ∈ {0, 1} are Q² (even κ) and 1 (odd κ).

**Theorem 134 (proved, given Theorem 133 and Lemma P110 of v137).**

- (a) For all κ and all M ≥ 0:

    (★)  P^{(1,1)}_{M−2,κ} = Q^{κ−1}·[Q^{−M}·(P^{(1,0)}_{M,κ} − P^{(1,0)}_{M−1,κ}) − P^{(0,0)}_{M,κ}].

- (b) For all i ≥ 0 and n ≥ −1:

    P^{(1,1)}_{i+n,2i} = Q^{2i}·(G_n·K(i, 0) + H_n·J(i, 0)),   G_n = Q^{−n−3}(g_{n+2} − g_{n+1}) − Q^{−1}a_{n+2},  H_n = Q^{−n−3}(h_{n+2} − h_{n+1}) − Q^{−1}b_{n+2},
    P^{(1,1)}_{i+n,2i+1} = Q^{2i}·(G°_n·U_i + H°_n·V_i),   G°_n = Q^{−n−2}(g°_{n+2} − g°_{n+1}) − A_{n+1},  H°_n = Q^{−n−2}(h°_{n+2} − h°_{n+1}) − B_{n+1}.

- (c) Both arrays have rank exactly 2; the minors at i, n ∈ {0, 1} are Q⁴ − Q² − Q (even κ) and −Q (odd κ).

**Corollary 17 (proved, given Theorems 131, 132, 133, 134 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** Let k = 4. For every ℓ and s there are rational functions of Q, free of i, with

    T_ℓ[s, 2i] = A_{ℓ,s}·w_i + B_{ℓ,s}·w′_i,   T_ℓ[s, 2i+1] = A°_{ℓ,s}·v_i + B°_{ℓ,s}·v′_i   for all i ≥ 0,

with w, w′, v, v′ the four weights of v136. These are parts (b) and (c) of Observation M27 (the dimension is 2 by Theorems 131 (c), 132 (c)).

## 2. Proof of Lemma P112 and Theorem 133

**Lemma P112** (the argument is ChatGPT's). The proof of Lemma P111 (a) uses only n = i + m + 1 ≥ 0 and a ≤ 2d, so it holds for m = −1 with the sum over i ≥ 0; the term with index d of ℋ₋₁ has order at least 3d/2 − 1/2 in z. The second relation of Lemma P111 (b) is derived term by term in d and holds for m = −1 as well: ℋ₁ = (1 + Q)ℋ₀ − Q(1 − Q)ℋ₋₁ − Q³ℱ₀. From (A°), (B°): Q·ℋ₁ − (1 + Q²)·Q·ℋ₀ = −Q³ℱ₀ + Q³(1 − Q)(w − 1), that is ℋ₁ − (1 + Q²)ℋ₀ + Q²ℱ₀ = Q²(1 − Q)(w − 1). The difference of the two relations, divided by Q(1 − Q), is ℋ₋₁ − ℋ₀ = Q·ℱ₀ + Q(1 − w). Divide by 1 − z: Q(1 − w)/(1 − z) = −Q·w touches only z^{−1}. ∎

**Theorem 133 (a).** With a → a + 1 in the last form of J (notation of v137): J(i, m) = −Σ_{a,d≥0} Q^{E+2a+1−d−2id}·[d; 2a+1]·[i+m+a+1; 2d]. By Pascal's rule [n+1; k] − [n; k] = Q^{n+1−k}[n; k−1],

    J(i, m) − J(i, m+1) = Σ Q^{E+2a+1−d−2id}·Q^{i+m+a+2−2d}·[d; 2a+1]·[i+m+a+1; 2d−1].

Put d → d + 1 (E becomes E − 2a + 4d + 2): the exponent is E + a + (1 − 2i)d + (m + 2 − i) and the binomials are [d+1; 2a+1]·[i+m+a+1; 2d+1], the summand of P^{(1,0)}_{i+m,2i} times Q^{m+2−i}. This is (E). In the same way J°(i, m) = −Σ Q^{E+2a+1−2d−2id}·[d; 2a+1]·[i+m+a+2; 2d], the difference J°(i, m−1) − J°(i, m) has the factor Q^{i+m+a+2−2d}·[i+m+a+1; 2d−1], and d → d + 1 gives the exponent E + a − 2id + (m + 1 − i) with the binomials of P^{(1,0)}_{i+m,2i+1}. This is (O).

**(b).** Insert Theorem 131 (b) in (E), and Theorem 132 (b) in (O) for m ≥ 1. For m = 0, (O) and Lemma P112 give P^{(1,0)}_{i,2i+1} = Q^{i−1}·Q·U_i.

**(c).** Rank at most 2 by (b). The four values at i, m ≤ 1 from the definition: 1, 1 + Q, 1 + Q, 1 + 2Q + 2Q² (even κ), with determinant Q²; for odd κ, by (b), the columns m = 0, 1 are QⁱU_i and Q^{i−1}((Q² − 1)U_i + V_i), with determinant U₀V₁ − U₁V₀ = 1. ∎

## 3. Proof of Theorem 134 and Corollary 17

**Theorem 134 (a).** (C1) of Lemma P110 at (ε, δ) = (1, 0), with M − 1 in place of M (allowed for M − 1 ≥ −1): P^{(1,0)}_{M,κ} = P^{(1,0)}_{M−1,κ} + Q^M·P^{(1,−1)}_{M,κ}. (C2) at δ = −1: P^{(1,−1)}_{M,κ} = P^{(0,0)}_{M,κ} + Q^{1−κ}·P^{(1,1)}_{M−2,κ}. Eliminate P^{(1,−1)}.

**(b).** Even κ = 2i, M = i + n + 2: P^{(0,0)}_{M,2i} = K(i, n+2) = a_{n+2}K(i, 0) + b_{n+2}J(i, 0), and P^{(1,0)}_{i+m,2i} for m = n + 2, n + 1 ≥ 0 by Theorem 133 (b); the powers are Q^{2i−1}·Q^{−i−n−2}·Qⁱ = Q^{2i−n−3}. Odd κ = 2i + 1: P^{(0,0)}_{M,2i+1} = K°(i, n+1) = A_{n+1}U_i + B_{n+1}V_i, and the powers are Q^{2i}·Q^{−i−n−2}·Qⁱ.

**(c).** Rank at most 2 by (b); the minors by the script (group 3). ∎

**Corollary 17.** By M27 (a), T_ℓ[s, κ] = (−1)ˢQ^F·P^{(χ₁,χ₂)}_{M,κ}/((Q)_κ(Q)_s) with M = (s + κ − χ)/2. In F, M² − Mκ = ((s − χ)² − κ²)/4 has no product of s and κ, and the other terms are linear in s and in κ; so F = f_ℓ(κ) + g_ℓ(s) with f_ℓ(κ) = κ²/4 − κ(1 + χ₁ + χ₂)/2. By Theorems 131 to 134, as a function of i the sum P^{(χ₁,χ₂)}_{M,κ} is Q^{(χ₁+χ₂)i} times a combination, with coefficients free of i, of K(i, 0), K(i, 1) for κ = 2i and of U_i, V_i for κ = 2i + 1. For κ = 2i: f_ℓ(2i) + (χ₁ + χ₂)i = i² − i, the exponent in w_i, w′_i. For κ = 2i + 1: f_ℓ(2i+1) + (χ₁ + χ₂)i = i² plus a constant, the exponent in v_i, v′_i. The ranges fit: for ℓ = 2 the sums are P^{(1,0)}_{i+m,κ} with m ≥ 0; for ℓ = 3, 4 they are P^{(1,1)}_{i+n,κ} with n ≥ −1 (n = −1 occurs for s = 0 with ℓ = 3 and even κ, for s = 1 with ℓ = 4 and even κ, and for s = 0 with ℓ = 4 and odd κ). ∎

## 4. Numerics

`psi_star/v139/all_l.py`, exact (Laurent polynomials in Q with integer coefficients; nothing is truncated). All pass.

| Group | What | Range |
| --- | --- | --- |
| 1 | (E), (O) (with J°(i, −1) from its sum), Lemma P112 on the finite sums, (O₀) | i ≤ 9, m ≤ 7 |
| 2 | Theorem 133 (b) with the coefficients from the recurrences of v137, v138; the two minors | i ≤ 9, m ≤ 7 |
| 3 | (★); Theorem 134 (b); the two minors | M ≤ 10, κ = −1, …, 8; i ≤ 9, −1 ≤ n ≤ 6 |
| 4 | Corollary 17 at the level of the sums: with the exponent F of M27 (a), Q^{F−i²+i}·P^{(ℓ)}_{M,2i} in the span of K(i, 0), K(i, 1) and Q^{F−i²}·P^{(ℓ)}_{M,2i+1} in the span of U_i, V_i | ℓ = 1, …, 4, s ≤ 13, i ≤ 8 (56 rows) |

First coefficients: G₋₁ = 0, H₋₁ = −Q⁻², so P^{(1,1)}_{i−1,2i} = −Q^{2i−2}J(i, 0), which is (C4) of Lemma P110; G°₋₁ = −Q⁻² − Q⁻¹, H°₋₁ = Q⁻².

## 5. Remarks

1. **Why ℓ = 2 is a difference.** J is the difference of the sums with [d; 2a] and [d+1; 2a] in the first binomial; a difference in m then lowers the lower index of the second binomial by one, and the two shifts turn both binomials into those of P^{(1,0)}. So the ℓ = 2 sum is a second difference of the ℓ = 1 family, once in each binomial.
2. **The route through generating functions.** ChatGPT obtained (E) and (O) from T_d(w) = Σ_a Q^{2a²+a}wᵃ[d+1; 2a+1] = −w⁻¹S_{d+1}(w/Q) and a generating identity with a finite correction at negative powers of z. The termwise proof makes the correction unnecessary; the generating functions are still needed for the endpoint (Lemma P112).
3. **One space for all ℓ.** That the spaces coincide is more than rank two for each ℓ; it is what M27 (b) states and what the collapse of v136 §0 item 3 uses.

## 6. Open

1. A written proof of M27 (a), the formula for T_ℓ[s, κ]: done in v140 (Theorem 135).
2. The convergence of the sums over s in M27 (d): done in v141 (Theorem 136). The coefficient series: they are the sixteen characters of M(5,9) with determinant Q⁻¹ (Observation M28 of v141, proved in v142: Theorems 138, 139).
3. F₃(4, ℓ) and the middle components; k = 5.

## Scripts

`psi_star/v139/all_l.py` (the four groups of §4), `run_log.txt`, `README.md`.
