# Mock theta search: addendum v137 (k = 4: the array P_{i+m,2i} has rank two; a proof of Observation M27 for ℓ = 1 with κ and s even, with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). After `addendum-v136.md` the two models looked for a proof of Observation M27. Who did what: ChatGPT reduced the first case (m = 2) to an identity between two double sums (its identity (10), here (A) in the form K(i,1) = L(i,0)), wrote out the derivation of the generating function of Lemma P109 (a) for all m, found the recurrence (R), ran exact symbolic checks of every relation proposed here (the two relations (C2), (C3), the certificates, the system, C_m and D_m for m ≤ 6), and tested and discarded several forms of the system (§6). From this side: the reflection and the symmetric form, the family P^{(ε,δ)} with the relations (C1) to (C3) in their correct form, the generating function, the q-difference system (a), (b), the two telescoping certificates, relation (B), and the argument of §3. Three objections by ChatGPT to (A), (a), (b) were answered by hand and withdrawn by it after a check with the full sums. The script of this addendum was written here and repeats none of ChatGPT's code.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v140/check_v137_140.py`, one script for v137 to v140, own code from the texts, v101 §1 and v136; nothing from the scripts of v137–v140 or of ChatGPT; exact, Laurent polynomials in Q; one second). **Theorem 131**: (A), (B), (a), (b) in their stated ranges for −2 ≤ i ≤ 6, m ≤ 6; (b) the recurrences for a, b, c, e and K(i, m) = a_mK(i, 0) + b_mJ(i, 0), J likewise, m ≤ 7, i ≤ 6; (c) a_m = C_m, b_m = C_m − D_m, J(i, 0) = −v_i; (d) the reflection K(i, m)(Q) = K(m, i)(1/Q), i, m ≤ 6; (e) for i ≤ 8 (with Q² in place of Q it fails). The (a, d) form of P_{M,κ} equals the (n₁, n₂) form of Theorem 135, M, κ ≤ 12. Lemma P109 was read (Pascal's rule, the generating function, the telescoping certificates) and is tested through its consequences, the relations of Theorem 131 (a). Corollary 15 is algebra from Theorems 131 and 135. Not checked: Lemma P110 and the remarks of §5, §6.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v141/check_further_v137_141.py`, own code; P^{(ε,δ)} written new from §4; exact):* Lemma P110: (C1) in 1572 cases (ε ∈ {0, 1}, −3 ≤ δ ≤ 3, −3 ≤ κ ≤ 8, M ≤ 9 with M ≥ −ε − δ), (C2) and (C3) in 840 cases each (M = 0 … 9), (C4) for i ≤ 8 with v_i = K(i, 1) − K(i, 0); and P^{(0,0)}_{i+m,2i} = K(i, m).

Labels: **proved** (a complete argument is written here; the two classical inputs are named in §2), **proved, given …**, **verified** (exact, by the script), **derivation**, **heuristic**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136: |Q| < 1 or Q an indeterminate; [n; k] is the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; P_{M,κ} is the finite double sum of Observation M27 (a) for ℓ = 1. With a = n₁ and d = n₁ + n₂ it reads P_{M,κ} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−κd}·[d; 2a]·[M+a; 2d]. For integers i, m with m ≥ 0 put

    K(i, m) = P_{i+m,2i} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−2id}·[d; 2a]·[i+m+a; 2d],
    L(i, m) = Σ_{a,d≥0} Q^{2(a²−ad+d²)−2id}·[d+1; 2a]·[i+m+a; 2d],
    J(i, m) = K(i, m) − L(i, m) = −Σ_{a,d} Q^{2(a²−ad+d²)−2id+d+1−2a}·[d; 2a−1]·[i+m+a; 2d]

(all three vanish for i < −m; the last form is Pascal's rule). C_m = K(0, m), D_m = K(1, m), u_i = K(i, 0), v_i = K(i, 1) − K(i, 0). z is an indeterminate, w = 1/z, and series are elements of ℚ(Q)((z)); 1/(Qw; Q)_{2d} means z^{2d}Q^{−d(2d+1)}/Π_{j=1}^{2d}(1 − zQ^{−j}), expanded in powers of z. For n ≥ 0

    R_n = Σ_{a≥0} Q^{2a²}·wᵃ·[n; 2a],   S_n = −Σ_{a≥1} Q^{2a²−2a+1}·wᵃ·[n; 2a−1],
    F_m = wᵐ·Σ_{d≥0} Q^{(2m+1)d}·R_d/(Qw; Q)_{2d},   H_m = wᵐ·Σ_{d≥0} Q^{(2m+2)d}·S_d/(Qw; Q)_{2d}.

The term with index d of F_m or H_m has order at least 3d/2 − m − 1 in z, so the sums converge in ℚ(Q)((z)).

---

## 0. Summary

1. **Theorem 131 (proved, given Lemma P109; §1, §3).** The array K(i, m) = P_{i+m,2i}, i, m ≥ 0, has rank two: K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0)) for all i, m ≥ 0. The pair (K, J) satisfies a closed system of four relations in m with coefficients that are polynomials in Q and Q^{2m}, free of i.
2. **What it proves of v136.** For ℓ = 1 with κ and s even, parts (b) and (c) of Observation M27 hold for all s and κ: T₁[2m, 2i] = A_m·w_i + B_m·w′_i with explicit A_m, B_m (Corollary 15; the formula of M27 (a) is proved in v140, Theorem 135). The case ℓ = 1 with κ, s odd is proved in v138 (Theorem 132), ℓ = 2, 3, 4 in v139 (Theorems 133, 134).
3. **How.** The generating function in i of K(·, m) is a single sum over d of Q^{(2m+1)d}·R_d/(Qw; Q)_{2d} (Lemma P109 (a)), where R_d is the part with integer powers of w in (t; Q)_d, t² = Qw. The coefficient ratio in d gives a system of order four in m (two components, each of order two); two telescoping certificates give the two initial relations that cut the four dimensions down to two.
4. **Why the Casoratians of v136 are not products.** C_m and D_m solve the system of order four; the second-order recurrences in m that rank two implies have coefficients that are quotients of 2 × 2 determinants of its solutions.
5. **Symmetry (proved).** K(i, m)(Q) = K(m, i)(1/Q), and so K(i, m) = u_i(Q)·u_m(1/Q) + v_i(Q)·v_m(1/Q).
6. **Lemma P110 (proved; §4).** Three contiguous relations of the family P^{(ε,δ)}_{M,κ} with monomial coefficients, one of them inhomogeneous. They are not used in the proof; they show that v_i is, up to a power of Q, the sum of ℓ = 3 at M = i − 1.
7. **Not done here.** (The odd case for ℓ = 1 is done in v138, Theorem 132, the other ℓ in v139, the convergence in M27 (d) in v141, Theorem 136; the coefficient series are identified in v141, Observation M28, and this is proved in v142.)

---

## 1. The statements

**Lemma P109 (proved).** Let m ≥ 0.

- (a) *Generating functions.* Σ_{i≥−m} zⁱ·K(i, m) = F_m/(1 − z) and Σ_{i≥−m} zⁱ·J(i, m) = H_m/(1 − z).
- (b) *The polynomials.* R₀ = 1, S₀ = 0, and for d ≥ 1: R_d = R_{d−1} − Q^{d−1}·S_{d−1}, S_d = S_{d−1} − Q^d·w·R_{d−1}. Hence Q^d·S_d = R_d − R_{d+1} and

    (R)  R_{d+1} = (1 + Q)·R_d − Q·(1 − Q^{2d−1}w)·R_{d−1}  (d ≥ 1).

- (c) *The system in m.*

    (a)  F_{m+2} = (1 + Q)·F_{m+1} − Q(1 − Q^{2m+1})·F_m − Q^{2m+2}·H_m + Q·wᵐ(1 − w)(1 − w/Q),
    (b)  H_{m+2} = (1 + Q)·H_{m+1} − Q(1 − Q^{2m+2})·H_m − Q^{2m+4}·F_{m+1}.

- (d) *The two initial relations.*

    (A)  F₁ = F₀ − H₀ − (1 − w),
    (B)  H₁ = (1 + Q)·H₀ − Q²·F₀.

**Theorem 131 (proved, given Lemma P109; with another model).**

- (a) *The system.* For all m ≥ 0 and all i ≥ 0:

    (A)  K(i, 1) = K(i, 0) − J(i, 0),  that is K(i, 1) = L(i, 0),
    (B)  J(i, 1) = (1 + Q)·J(i, 0) − Q²·K(i, 0),
    (a)  K(i, m+2) = (1 + Q)·K(i, m+1) − Q(1 − Q^{2m+1})·K(i, m) − Q^{2m+2}·J(i, m),
    (b)  J(i, m+2) = (1 + Q)·J(i, m+1) − Q(1 − Q^{2m+2})·J(i, m) − Q^{2m+4}·K(i, m+1).

  (B) and (b) hold for all integers i, (a) for i ≥ −m, (A) for i ≠ −1.
- (b) *Two dimensions.* Define a_m, b_m, c_m, e_m ∈ ℤ[Q] by (a₀, b₀, c₀, e₀) = (1, 0, 0, 1), (a₁, b₁, c₁, e₁) = (1, −1, −Q², 1 + Q) and

    a_{m+2} = (1 + Q)a_{m+1} − Q(1 − Q^{2m+1})a_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+2})c_m − Q^{2m+4}a_{m+1},

  and the same two recurrences for (b, e) in place of (a, c). Then for all i, m ≥ 0

    K(i, m) = a_m·K(i, 0) + b_m·J(i, 0),   J(i, m) = c_m·K(i, 0) + e_m·J(i, 0).

- (c) *Rank two.* a_m = C_m and b_m = C_m − D_m, and J(i, 0) = −v_i. So

    K(i, m) = C_m·K(i, 0) + (D_m − C_m)·(K(i, 1) − K(i, 0))  for all i, m ≥ 0,

  and the array (K(i, m))_{i,m≥0} has rank exactly 2 (its minor at i, m ∈ {0, 1} is 1).
- (d) *Reflection.* K(i, m)(Q) = K(m, i)(1/Q) for all i, m ≥ 0. With (c): K(i, m) = u_i(Q)·u_m(1/Q) + v_i(Q)·v_m(1/Q).
- (e) *The first case.* K(i, 2) = (1 + Q + Q²)·K(i, 1) − Q·K(i, 0).

**Corollary 15 (proved, given Theorem 131 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** For k = 4, ℓ = 1 and all i, m ≥ 0, with w_i, w′_i the weights of v136 §0 item 2 (not the variable w of this addendum):

    T₁[2m, 2i] = A_m·w_i + B_m·w′_i,   A_m = Q^{m²}(2C_m − D_m)/(Q)_{2m},   B_m = Q^{m²−1}(Q)₂(D_m − C_m)/(Q)_{2m}.

*Proof.* By M27 (a) with χ = 0, T₁[2m, 2i] = Q^{m²+i²−i}·K(i, m)/((Q)_{2i}(Q)_{2m}), and w_i = Q^{i²−i}K(i, 0)/(Q)_{2i}, w′_i = Q^{i²−i+1}K(i, 1)/((Q)_{2i}(Q)₂). Insert Theorem 131 (c). ∎

## 2. Proof of Lemma P109

Two classical facts are used: Pascal's rule in its two forms [n; k] = [n−1; k] + Q^{n−k}[n−1; k−1] = Q^k[n−1; k] + [n−1; k−1] (n ≥ 1), and Σ_{N≥k} [N; k]·y^N = y^k/(y; Q)_{k+1}.

**(b).** By Pascal's rule, R_d − R_{d−1} = Σ_a Q^{2a²}wᵃ·Q^{d−2a}[d−1; 2a−1] = −Q^{d−1}S_{d−1}, and S_d − S_{d−1} = −Σ_a Q^{2a²−2a+1}wᵃ·Q^{d−2a+1}[d−1; 2a−2]; with a → a + 1 the exponent is 2a² + d and the sum is −Q^d·w·R_{d−1}. Then R_{d+1} = R_d − Q^dS_d = R_d − Q·Q^{d−1}S_{d−1} + Q^{2d}w·R_{d−1} = R_d − Q(R_{d−1} − R_d) + Q^{2d}w·R_{d−1}, which is (R).

**(a).** Let top ∈ {0, 1}. In Σ_{i≥−m} zⁱ Σ_{a,d} Q^{2(a²−ad+d²)−2id}[d+top; 2a][i+m+a; 2d] put n = i + m and y = zQ^{−2d}. Every term has a ≤ 2d (if d ≥ 1 then 2a ≤ d + 1 ≤ 4d; if d = 0 then a = 0), so the sum over n is Σ_{n≥0} yⁿ[n+a; 2d] = y^{2d−a}/(y; Q)_{2d+1}. Here (y; Q)_{2d+1} = (1 − z)·Π_{j=1}^{2d}(1 − zQ^{−j}) = (1 − z)·z^{2d}Q^{−d(2d+1)}(Qw; Q)_{2d}. Collecting the powers, the exponent of Q is 2(a²−ad+d²) + 2md − 2d(2d−a) + d(2d+1) = 2a² + (2m+1)d and the power of z is −m − a. The sum over a is then Σ_a Q^{2a²}wᵃ[d+top; 2a] = R_{d+top}. For top = 0 this is the first formula; the difference of the two is the second, by R_d − R_{d+1} = Q^dS_d.

**(c).** Put ρ_d = R_d/(Qw; Q)_{2d}, σ_d = S_d/(Qw; Q)_{2d} and π_d = (1 − Q^{2d−1}w)(1 − Q^{2d}w) = 1 − (1 + Q^{−1})w·Q^{2d} + Q^{−1}w²·Q^{4d}. By (b), for d ≥ 1: π_dρ_d = ρ_{d−1} − Q^{d−1}σ_{d−1} and π_dσ_d = σ_{d−1} − Q^dw·ρ_{d−1}. Multiply the first by wᵐX^d with X = Q^{2m+1} and sum over d ≥ 0 (all sums converge): the left side is F_m − (1 + Q^{−1})F_{m+1} + Q^{−1}F_{m+2}, the right side is wᵐπ₀ + X·F_m − X·H_m with π₀ = (1 − w/Q)(1 − w). This is (a). Multiply the second by wᵐX^d with X = Q^{2m+2}: the left side is H_m − (1 + Q^{−1})H_{m+1} + Q^{−1}H_{m+2}, the right side X·H_m − Q·X·F_{m+1} (σ₀ = 0). This is (b).

**(d).** *(A).* By Q^dS_d = R_d − R_{d+1}, F₀ − F₁ − H₀ = Σ_{d≥0} Q^d(R_{d+1} − Q^{2d}w·R_d)/(Qw; Q)_{2d}. The term d = 0 is 1 − w. For d ≥ 1 the term is G_{d+1} − G_d with

    G_d = z·Q^{1−d}·(R_d − R_{d−1})/(Qw; Q)_{2d−2}.

Indeed, with x = Q^d and (R), the term times (Qw; Q)_{2d} is x(1 + Q − x²w)R_d − x(Q − x²w)R_{d−1}; G_{d+1}(Qw; Q)_{2d} = (z/x)(Q·R_d − (Q − x²w)R_{d−1}) and G_d(Qw; Q)_{2d} = (zQ/x)(R_d − R_{d−1})(1 − x²w/Q)(1 − x²w). The coefficients of R_d agree: (zQ/x)(1 − (1 − x²w/Q)(1 − x²w)) = x(1 + Q) − x³w. Those of R_{d−1} agree: (z/x)(Q − x²w)(−1 + 1 − x²w) = −x(Q − x²w). Now G₁ = 0 since R₁ = R₀, and G_d has order at least 3d/2 − 2 in z, so Σ_{d≥1} = 0.

*(B).* H₁ − (1 + Q)H₀ + Q²F₀ = Σ_{d≥0} Q^d[(Q^{2d}w − 1 − Q)(R_d − R_{d+1}) + Q²R_d]/(Qw; Q)_{2d}. The term d = 0 is Q². For d ≥ 1 the term is G_{d+1} − G_d with

    G_d = [Q^{2−d}·z·(R_d − R_{d−1}) + Q^{d+1}·R_{d−1}]/(Qw; Q)_{2d−2}.

With x = Q^d and (R), the term times (Qw; Q)_{2d} is Qx(1 + 2Q − x²w)R_d − x(1 + Q − x²w)(Q − x²w)R_{d−1}; G_{d+1}(Qw; Q)_{2d} = (Qz/x)(Q·R_d − (Q − x²w)R_{d−1}) + Q²x·R_d and G_d(Qw; Q)_{2d} = [(Q²z/x)(R_d − R_{d−1}) + Qx·R_{d−1}](1 − x²w/Q)(1 − x²w). Coefficients of R_d: Q²z/x + Q²x − (Q²z/x)(1 − x²w/Q)(1 − x²w) = Qx(1 + 2Q − x²w). Coefficients of R_{d−1}: (Q − x²w)[−Qz/x + (Qz/x − x)(1 − x²w)] = −x(1 + Q − x²w)(Q − x²w). Here the lower end does not vanish: G₁ = Q². At the upper end G_d → 0 in ℚ(Q)((z)) (order at least 3d/2 − 2 in z). So Σ_{d≥1} = −Q², and with the term d = 0 the whole sum is 0. ∎

## 3. Proof of Theorem 131

**(a).** Divide the four relations of Lemma P109 (c), (d) by 1 − z and compare the coefficients of zⁱ, using Lemma P109 (a). The inhomogeneous terms are Q·wᵐ(1 − w)(1 − w/Q)/(1 − z) = w^{m+2} − Q·w^{m+1} and −(1 − w)/(1 − z) = w; they touch only the coefficients of z^{−m−2}, z^{−m−1} and of z^{−1}.

**(b).** Induction on m with (a): m = 0 is trivial, m = 1 is (A), (B), and the step is (a), (b), whose coefficients do not depend on i.

**(c).** K(0, 0) = K(0, 1) = K(1, 0) = 1 and K(1, 1) = 2 from the definition (for K(1, 1) the terms (a, d) = (0, 0), (0, 1)). By (A), J(i, 0) = K(i, 0) − K(i, 1) = −v_i, so J(0, 0) = 0 and J(1, 0) = −1. Put i = 0 and i = 1 in (b): C_m = a_m and D_m = a_m − b_m.

**(d).** [n; k] at 1/Q is Q^{−k(n−k)}[n; k]. In the summand of K(m, i) at 1/Q the exponent becomes −2(a²−ad+d²) + 2md − 2a(d − 2a) − 2d(i + m + a − 2d) = 2(a²−ad+d²) − 2id, the exponent of K(i, m), with the same two binomials.

**(e).** (a) at m = 0 with J(i, 0) = K(i, 0) − K(i, 1). ∎

## 4. Contiguous relations of the family

For integers δ, κ, M and ε ∈ {0, 1} put

    P^{(ε,δ)}_{M,κ} = Σ_{a≥0, d≥2a} Q^{E}·[d+ε; 2a+ε]·[M+a+ε+δ; 2d+ε+δ],   E = E_{ε,δ}(a, d; κ) = 2(a²−ad+d²) + (ε−δ)a + (ε+2δ−κ)d.

For ε, δ ∈ {0, 1} with δ ≤ ε these are the sums P^{(ℓ)}_{M,κ} of v136 (χ₁ = ε, χ₂ = δ); K(i, m) = P^{(0,0)}_{i+m,2i}. The sum is empty for M < 0.

**Lemma P110 (proved).**

- (C1) P^{(ε,δ)}_{M+1,κ} = P^{(ε,δ)}_{M,κ} + Q^{M+1}·P^{(ε,δ−1)}_{M+1,κ} for M ≥ −ε − δ.
- (C2) P^{(1,δ)}_{M,κ} = P^{(0,δ+1)}_{M,κ} + Q^{3+2δ−κ}·P^{(1,δ+2)}_{M−2,κ}.
- (C3) P^{(0,δ)}_{M,κ} = Q^{6+3δ−2κ}·P^{(1,δ+3)}_{M−3,κ} + Q^{2+2δ−κ}·P^{(0,δ+2)}_{M−2,κ} + [M+δ; δ].
- (C4) For i ≥ 0: v_i = Q^{i+1}·P^{(0,−1)}_{i+1,2i} = Q^{2−2i}·P^{(1,1)}_{i−1,2i}; the second equality is proved, given Theorem 131 (a), relation (A).

*Proof.* (C1): Pascal's rule [n+1; k] = [n; k] + Q^{n+1−k}[n; k−1] on the second binomial, n = M + a + ε + δ, k = 2d + ε + δ, and E_{ε,δ} + a − 2d = E_{ε,δ−1}. The rule fails only for n + 1 = k = 0, which needs M + 1 + a = 2d = −ε − δ and is excluded by M ≥ −ε − δ. (C2), (C3): Pascal's rule [n; k] = Q^{n−k}[n−1; k−1] + [n−1; k] on the first binomial, n = d + ε, k = 2a + ε. In the first part E_{ε,δ} + d − 2a = E_{ε−1,δ+1} with the same second binomial. In the second part put d → d + 1: E_{ε,δ}(a, d+1; κ) = E_{ε,δ+2}(a, d; κ) + 2 + ε + 2δ − κ and the binomials are those of P^{(ε,δ+2)}_{M−2,κ} (the new term d = 2a − 1 vanishes). For ε = 1 always n ≥ 1; this is (C2). For ε = 0 the term a = d = 0 is not covered by the rule and gives [M+δ; δ]; the first part is the sum with ε = −1 over a ≥ 1, and (a, d) → (a + 1, d + 2) turns it into Q^{6+3δ−2κ}·P^{(1,δ+3)}_{M−3,κ} (the exponents: E_{−1,δ+1}(a+1, d+2; κ) = E_{1,δ+3}(a, d; κ) + 6 + 3δ − 2κ). This is (C3). (C4): the first equality is (C1) at (ε, δ, M, κ) = (0, 0, i, 2i). For the second, d → d + 1 gives P^{(0,−2)}_{i+2,2i} = Q^{−2i−2}·L(i, 0), and (C3) at δ = −2, M = i + 2, κ = 2i gives L(i, 0) = Q^{2−2i}·P^{(1,1)}_{i−1,2i} + K(i, 0); by (A), L(i, 0) − K(i, 0) = v_i. ∎

P^{(1,1)}_{M,κ} is the sum of ℓ = 3 (and of ℓ = 4) in v136. So the second weight of ℓ = 1 is, up to a power of Q, the first term (s = 0) of ℓ = 3.

## 5. Numerics

`psi_star/v137/system.py`, exact (Laurent polynomials in Q with integer coefficients; no series are truncated, every check is an identity of finite sums or of polynomials in w). All pass.

| Group | What | Range |
| --- | --- | --- |
| 1 | K against P_{i+m,2i} in the form of v136; the reflection; the four values at i, m ≤ 1 | i ≤ 9, m ≤ 8 |
| 2 | (C1) to (C3), and (C1) at δ = 0 in the form used; the only failures of (C1) without its condition | δ = −3, …, 3, M ≤ 8, κ = −1, …, 6 |
| 3 | S_n as a sum; Lemma P109 (b); (R); the two certificates as polynomial identities in w | d ≤ 12 |
| 4 | Theorem 131 (a): (A), (B), (a), (b), with the terms at negative i | −m − 2 ≤ i ≤ 9, m ≤ 6 |
| 5 | a_m = C_m, b_m = C_m − D_m from the recurrences; (c) directly; J(i, m) from (b); the symmetric form; (e); (C4) | m ≤ 12; i ≤ 9, m ≤ 8 |

Group 4 tests the statements that the proof derives from the generating functions on the finite sums themselves, so it does not depend on Lemma P109 (a). First values: C₂ = 1 + Q², D₂ = 2 + Q + 2Q², C₃ = 1 + Q² + Q³ + Q⁴ + Q⁶, D₃ = 2 + Q + 3Q² + 2Q³ + 3Q⁴ + Q⁵ + Q⁶; c₂ = −Q² − Q³ − Q⁴, e₂ = 1 + Q + Q² + Q³ + Q⁴. ChatGPT's checks, with its own code: (C2), (C3) for δ = −3, …, 3, M ≤ 7, κ = −1, …, 5; the certificates; (A), (B) and (a), (b) for m ≤ 2 as series through z⁸; C_m, D_m for m ≤ 6 from the system against the direct sums.

## 6. Remarks

1. **The shape of k = 3 again (derivation).** With t² = Qw, the q-binomial theorem gives (t; Q)_d = R_d + S_d/t. So F_m and H_m are the parts with integer and with half-integer powers of w of the one series Σ_d x^d·(t; Q)_d/(t²; Q)_{2d}, at x = Q^{2m+1} and x = Q^{2m+2}. The functions E, O of Theorem 126 (v131) are the same two parts of Σ Q^{n²}(∓r; Q)_n xⁿ/(Q)_{2n}, and equations (e1), (e2) there correspond to (a), (b) here.
2. **The Casoratians.** v136 found that the Casoratian of the two weights is not a product, and ChatGPT found the same in the direction of m (W_m = C_mD_{m+1} − C_{m+1}D_m: 1, Q, −Q²(Q⁶ − Q² − 1)); by (d) the two are mirror images under Q → 1/Q. The reason is item 4 of §0: (a_m, c_m) and (b_m, e_m) are two solutions of a system of order four, and W_m is a 2 × 2 minor of them, not the determinant of a system of order two with polynomial coefficients.
3. **Negative i.** The relations hold for the coefficients of all powers of z except the two or three named in (a); this is where K(i, m) with −m ≤ i < 0 enters, and why the statements for i ≥ 0 are clean.
4. **What was tried and set aside.** A recurrence K(i, m+2) = α_mK(i, m+1) + β_mK(i, m) with coefficients by Cramer's rule (it restates rank two; the coefficients are not rational in Q^m in any visible way). A 2 × 2 transfer matrix with entries rational in Q^m (it would force a product for the Casoratian; withdrawn). The four-index form of the bilinear identity with a q-Vandermonde sum over the totals a + c, d + e (blocked: the first binomials depend on the split). A first-order system in m for four sums with offsets ε, δ ∈ {0, 1} and a matrix free of i (ChatGPT, exact: it fails; Pascal's rule brings in Q^{i+m+1}, and the offset that occurs is δ = −1). The chain δ = 0, −1, −2, … at ε = 0 (by (C1) these are differences of K in m and carry nothing new). A first form of (C2), (C3) with a weight Q^{−4d} (an arithmetic slip; no such weight occurs) and without the term [M+δ; δ]. Elimination among (C1) to (C3) at fixed κ for the case m = 2 (it returns to the identity K(i, 1) = L(i, 0)). Three counterexamples to (A), (a), (b) from single terms of the d-sums (the relations hold only for the full sums: several d contribute to one power of z). An earlier remark here that (C1) holds for all M was wrong; its condition is M ≥ −ε − δ.

## 7. Open

1. Observation M27 for ℓ = 1 with κ and s odd, the array P_{i+m+1,2i+1}: done in v138 (Theorem 132), by the same method with Q^{(2m+2)d} in place of Q^{(2m+1)d} in the generating function.
2. ℓ = 2, 3, 4: done in v139 (Theorems 133, 134), by termwise relations with ℓ = 1 and (C1), (C2); part (b) of M27 for all ℓ jointly is Corollary 17 there.
3. The convergence of the sums over s in M27 (d): done in v141 (Theorem 136). The coefficient series: identified there (Observation M28: characters of M(5,9)) and proved in v142 (Theorems 137 to 139).
4. A closed form or a combinatorial meaning for C_m, D_m; the series F₀, H₀ as q-series in two variables.

## Scripts

`psi_star/v137/system.py` (the five groups of §5), `run_log.txt`, `README.md`.
