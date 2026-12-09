# Mock theta search: addendum v138 (k = 4: the array P_{i+m+1,2i+1} has rank two; Observation M27 for ℓ = 1 with κ and s odd, with another model)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who carried the messages to and from another model, ChatGPT). The odd case that `addendum-v137.md` left open. Who did what: ChatGPT set up the odd array, found its rank two in an exact finite test (i, m ≤ 7), derived the generating function and the system (O4) below and the reflection, and wrote the proof of the certificate in the form of §2 (c) for arbitrary c₃, c₄. From this side: the two initial relations (A°), (B°) and the certificate with two parameters (found by the method of v137 §2 (d), by solving for all telescoping relations of this shape), the check of (O4), the correction of one coefficient in ChatGPT's table (B₃, confirmed by it against the finite sum), and the argument of §3. The script was written here and repeats none of ChatGPT's code.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v140/check_v137_140.py`, one script for v137 to v140, own code from the texts, v101 §1 and v136; nothing from the scripts of v137–v140 or of ChatGPT; exact, Laurent polynomials in Q; one second). **Theorem 132**: (A°), (B°), (a°), (b°) in their stated ranges for −3 ≤ i ≤ 6, m ≤ 5; (b) K°(i, m) = A_mU_i + B_mV_i and Q·J°(i, m) = c_mU_i + e_mV_i with the recurrences as stated, m, i ≤ 6; (c) the values U₀, V₀, U₁, V₁; (d) the reflection, i, m ≤ 6. Lemma P111 was read and is tested through Theorem 132 (a). The derivation of §2 (the two-parameter family) is not checked.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v141/check_further_v137_141.py`, exact):* Corollary 16 against the rule itself: (Q)_{2i+1}(Q)_{2m+1}·T₁[2m+1, 2i+1] summed from the tuples of v101 equals −Q^{m²+m+i²}(A_mU_i + B_mV_i), with A_m, B_m from the recurrences of Theorem 132 (b), for m, i ≤ 6 (with the weights v_i, v′_i of v136 and A°_m, B°_m inserted this is the corollary); with the other sign it fails.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exact, by the script), **heuristic**.

Notation of `docs/blr-components-theorems-v1.md` §0.2, of v136 and of v137: [n; k] the Gaussian binomial in Q, zero unless 0 ≤ k ≤ n; P_{M,κ} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−κd}·[d; 2a]·[M+a; 2d] (ℓ = 1); w = 1/z; series in ℚ(Q)((z)); R_n, S_n and the recurrence (R) as in v137 (Lemma P109 (b)), so Q^d·S_d = R_d − R_{d+1} = −Q·R_d + (Q − Q^{2d}w)·R_{d−1}. For integers i, m with m ≥ 0 put

    K°(i, m) = P_{i+m+1,2i+1} = Σ_{a,d≥0} Q^{2(a²−ad+d²)−(2i+1)d}·[d; 2a]·[i+m+1+a; 2d],
    L°(i, m) = the same with [d+1; 2a] in place of [d; 2a],   J°(i, m) = K°(i, m) − L°(i, m)

(all vanish for i < −m − 1), U_i = K°(i, 0) = P_{i+1,2i+1}, V_i = K°(i, 1) = P_{i+2,2i+1}, and

    ℱ_m = w^{m+1}·Σ_{d≥0} Q^{(2m+2)d}·R_d/(Qw; Q)_{2d},   ℋ_m = w^{m+1}·Σ_{d≥0} Q^{(2m+3)d}·S_d/(Qw; Q)_{2d}.

---

## 0. Summary

1. **Theorem 132 (proved, given Lemma P111; §1, §3).** The array K°(i, m) = P_{i+m+1,2i+1}, i, m ≥ 0, has rank exactly two: K°(i, m) = A_m·U_i + B_m·V_i with A_m, B_m ∈ ℤ[Q] given by a system of order four in m.
2. **What it proves of v136.** With Theorem 131 of v137: parts (b) and (c) of Observation M27 hold for ℓ = 1, for all s and κ (for ℓ = 1, s and κ have the same parity). T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i with explicit coefficients (Corollary 16; the formula of M27 (a) is proved in v140, Theorem 135). ℓ = 2, 3, 4 are proved in v139 (Theorems 133, 134).
3. **How.** As in v137, with the half step: the generating function in i has Q^{(2m+2)d} where the even case has Q^{(2m+1)d}, and the two components change places (R_d now goes with the even powers Q^{(2m+2)d}). The two initial relations come from one telescoping certificate with two free parameters. That the relations of this shape are exactly a two-parameter family is a derivation, not a proof (§2); the proof does not use it, and a computation in round 13d of the stress test supports it.
4. **Symmetry (proved).** K°(i, m)(Q) = K°(m, i)(1/Q).
5. **Not done here.** (ℓ = 2, 3, 4 are done in v139, the convergence in M27 (d) in v141, Theorem 136; the coefficient series are identified in v141, Observation M28, and this is proved in v142.)

---

## 1. The statements

**Lemma P111 (proved, given Lemma P109 of v137).** Let m ≥ 0.

- (a) *Generating functions.* Σ_{i≥−m−1} zⁱ·K°(i, m) = ℱ_m/(1 − z) and Σ_{i≥−m−1} zⁱ·J°(i, m) = ℋ_m/(1 − z).
- (b) *The system in m.*

    ℱ_{m+2} = (1 + Q)·ℱ_{m+1} − Q(1 − Q^{2m+2})·ℱ_m − Q^{2m+3}·ℋ_m + Q·w^{m+1}(1 − w)(1 − w/Q),
    ℋ_{m+2} = (1 + Q)·ℋ_{m+1} − Q(1 − Q^{2m+3})·ℋ_m − Q^{2m+5}·ℱ_{m+1}.

- (c) *The certificate.* For any c₃, c₄ put c₁ = c₄(Q³ − 1 − Q⁻¹) + c₃(Q − 1 − Q⁻¹) and c₂ = c₄(Q + Q⁻¹) + c₃Q⁻¹. For d ≥ 1 let T_d = [c₁Q^{2d}R_d + c₂wQ^{4d}R_d + c₃Q^{3d}S_d + c₄wQ^{5d}S_d]/(Qw; Q)_{2d}, the term with index d of (c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w. Then T_d = G_{d+1} − G_d with

    G_d = [−(c₃ + c₄)·z·R_d + (c₄·Q^{2d+1} + (c₃ + c₄)·Q·z)·R_{d−1}]/(Qw; Q)_{2d−2}.

- (d) *The two initial relations.*

    (A°)  Q·ℋ₀ = (1 + Q − Q²)·ℱ₀ − ℱ₁ + (w − 1)(w + Q² − Q),
    (B°)  Q·ℋ₁ = (1 + Q − Q⁴)·ℱ₀ − (1 + Q²)·ℱ₁ + (w − 1)((1 + Q²)w + Q² − Q).

**Theorem 132 (proved, given Lemma P111; with another model).**

- (a) *The system.* For all m ≥ 0 and all i ≥ 0:

    (A°)  Q·J°(i, 0) = (1 + Q − Q²)·K°(i, 0) − K°(i, 1),
    (B°)  Q·J°(i, 1) = (1 + Q − Q⁴)·K°(i, 0) − (1 + Q²)·K°(i, 1),
    (a°)  K°(i, m+2) = (1 + Q)·K°(i, m+1) − Q(1 − Q^{2m+2})·K°(i, m) − Q^{2m+3}·J°(i, m),
    (b°)  J°(i, m+2) = (1 + Q)·J°(i, m+1) − Q(1 − Q^{2m+3})·J°(i, m) − Q^{2m+5}·K°(i, m+1).

  (b°) holds for all integers i, (a°) for i ≥ −m − 1, (A°) and (B°) for i ≠ −1, −2.
- (b) *Two dimensions.* Define A_m, B_m, c_m, e_m ∈ ℤ[Q] by (A₀, B₀) = (1, 0), (A₁, B₁) = (0, 1), (c₀, e₀) = (1 + Q − Q², −1), (c₁, e₁) = (1 + Q − Q⁴, −1 − Q²) and

    A_{m+2} = (1 + Q)A_{m+1} − Q(1 − Q^{2m+2})A_m − Q^{2m+2}c_m,   c_{m+2} = (1 + Q)c_{m+1} − Q(1 − Q^{2m+3})c_m − Q^{2m+6}A_{m+1},

  and the same for (B, e) in place of (A, c). Then for all i, m ≥ 0

    K°(i, m) = A_m·U_i + B_m·V_i,   Q·J°(i, m) = c_m·U_i + e_m·V_i.

- (c) *Rank two.* U₀ = 1, V₀ = 1 + Q, U₁ = 1 + Q⁻¹, V₁ = Q + 3 + Q⁻¹, with determinant 1; so the array (K°(i, m))_{i,m≥0} has rank exactly 2, and A_m = V₁·K°(0, m) − V₀·K°(1, m), B_m = K°(1, m) − U₁·K°(0, m).
- (d) *Reflection.* K°(i, m)(Q) = K°(m, i)(1/Q) for all i, m ≥ 0.

**Corollary 16 (proved, given Theorem 132 and Theorem 135 of v140, which is part (a) of Observation M27 of v136).** For k = 4, ℓ = 1 and all i, m ≥ 0, with v_i, v′_i the weights of v136 §0 item 2:

    T₁[2m+1, 2i+1] = A°_m·v_i + B°_m·v′_i,   A°_m = Q^{m²+m}(Q)₁·A_m/(Q)_{2m+1},   B°_m = Q^{m²+m−2}(Q)₃·B_m/(Q)_{2m+1}.

*Proof.* By M27 (a) with χ = 0, s = 2m + 1, κ = 2i + 1 and M = i + m + 1 the exponent is F = m² + m + i², so T₁[2m+1, 2i+1] = −Q^{m²+m+i²}·K°(i, m)/((Q)_{2i+1}(Q)_{2m+1}); and v_i = −Q^{i²}U_i/((Q)_{2i+1}(Q)₁), v′_i = −Q^{i²+2}V_i/((Q)_{2i+1}(Q)₃). Insert Theorem 132 (b). ∎

With Corollary 15 of v137 this gives parts (b), (c) of Observation M27 for ℓ = 1 (given its part (a)).

## 2. Proof of Lemma P111

**(a).** As Lemma P109 (a) of v137, with n = i + m + 1 in place of i + m: the sum over n is the same, the factor Q^{−(2i+1)d} = Q^{−d}·Q^{−2(n−m−1)d} gives the exponent 2a² + (2m+3)d − d = 2a² + (2m+2)d of Q and the power z^{−m−1−a}. For L° the sum over a gives R_{d+1}, and R_d − R_{d+1} = Q^dS_d.

**(b).** With ρ_d, σ_d, π_d as in the proof of Lemma P109 (c): π_dρ_d = ρ_{d−1} − Q^{d−1}σ_{d−1} and π_dσ_d = σ_{d−1} − Q^dw·ρ_{d−1} for d ≥ 1. Multiply the first by w^{m+1}X^d with X = Q^{2m+2} and sum: ℱ_m − (1 + Q⁻¹)ℱ_{m+1} + Q⁻¹ℱ_{m+2} = w^{m+1}π₀ + X·ℱ_m − X·ℋ_m. Multiply the second by w^{m+1}X^d with X = Q^{2m+3}: ℋ_m − (1 + Q⁻¹)ℋ_{m+1} + Q⁻¹ℋ_{m+2} = X·ℋ_m − Q·X·ℱ_{m+1}.

**(c)** (the proof in this form is ChatGPT's). Write x = Q^d, y = x²w, C = c₃ + c₄, and use (Qw; Q)_{2d} as the common denominator; (Qw; Q)_{2d}/(Qw; Q)_{2d−2} = (1 − y/Q)(1 − y). By Q^dS_d = −Q·R_d + (Q − y)R_{d−1}, the numerator of T_d is n₁R_d + n₂R_{d−1} with

    n₁ = x²(c₁ − Qc₃) + x²y(c₂ − Qc₄) = (x²/Q)·[c₃(y − Q − 1) + c₄(Q⁴ − Q − 1 + y)],   n₂ = x²(c₃ + c₄y)(Q − y).

The numerator of G_{d+1} − G_d is N_{d+1} − N_d(1 − y/Q)(1 − y) with N_{d+1} = −C·z·R_{d+1} + (c₄Q³x² + CQz)R_d and N_d = −C·z·R_d + (c₄Qx² + CQz)R_{d−1}. Insert (R) in the form R_{d+1} = (1 + Q)R_d − (Q − y)R_{d−1}. The coefficient of R_{d−1} is (Q − y)·[Cz − (c₄x² + Cz)(1 − y)] = (Q − y)·x²(c₃ + c₄y) = n₂ (zy = x²). The coefficient of R_d is −Cz(1 + Q) + c₄Q³x² + CQz + Cz(1 − y/Q)(1 − y) = c₄Q³x² − Cx²(1 + 1/Q) + Cx²y/Q = n₁.

**(d).** The term d = 0 of (c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁)/w is c₁ + c₂w (S₀ = 0). G₁ = c₄Q³ − C(1 − Q)z, and G_d has order at least 3d/2 − 2 in z, so G_d → 0 and Σ_{d≥1} T_d = −G₁. Hence

    Q·(c₁ℱ₀ + c₂ℱ₁ + c₃ℋ₀ + c₄ℋ₁) = Qw(c₁ + c₂w − G₁) = (w − 1)·[c₃(w + Q² − Q) + c₄((1 + Q²)w + Q² − Q)].

(c₃, c₄) = (1, 0) is (A°), (0, 1) is (B°). ∎

*How the certificate was found (derivation).* For a general combination of the four series and G_d = [α(x)R_d + β(x)R_{d−1}]/(Qw; Q)_{2d−2}, comparing the coefficients of R_{d−1} gives α in terms of β, and those of R_d a q-difference equation for β whose solutions of the needed shape are b₀x² + b₋₁z. Matching the four powers of y gives b₀ = Qc₄, b₋₁ = Q(c₃ + c₄) and the two conditions on c₁, c₂; c₃, c₄ stay free. So, within this ansatz for β, the telescoping relations between ℱ₀, ℱ₁, ℋ₀, ℋ₁ form a two-parameter family, which is what cuts the four dimensions of (b) down to two. This is a derivation: other shapes of β were not excluded here. The proof of Theorem 132 uses only the certificate, not this count. Round 13d of the stress test (`docs/psi-star-stress-test-v13d.md`) computed the solution space for α, β in a box of monomials x⁰…x⁶, z⁻³…z³ and found dimension exactly 2.

## 3. Proof of Theorem 132

**(a).** Divide the relations of Lemma P111 (b), (d) by 1 − z and compare the coefficients of zⁱ with Lemma P111 (a). The inhomogeneous terms are Q·w^{m+1}(1 − w)(1 − w/Q)/(1 − z) = w^{m+3} − Q·w^{m+2}, (w − 1)(w + Q² − Q)/(1 − z) = w² + (Q² − Q)w and (w − 1)((1 + Q²)w + Q² − Q)/(1 − z) = (1 + Q²)w² + (Q² − Q)w; they touch only negative powers of z.

**(b).** Induction on m: m = 0, 1 are the definitions of U, V and (A°), (B°); the step is (a°), (b°) (multiply (b°) by Q).

**(c).** The four values from the definition (for V₁ = P_{3,3} the terms (a, d) = (0, 0), (0, 1), (1, 2)); then (b) at i = 0, 1 and Cramer's rule with determinant 1.

**(d).** As Theorem 131 (d): in the summand of K°(m, i) at 1/Q the exponent becomes −2(a²−ad+d²) + (2m+1)d − 2a(d − 2a) − 2d(i + m + 1 + a − 2d) = 2(a²−ad+d²) − (2i+1)d. ∎

## 4. Numerics

`psi_star/v138/odd.py`, exact (Laurent polynomials in Q with integer coefficients; nothing is truncated). All pass.

| Group | What | Range |
| --- | --- | --- |
| 1 | K° against P_{i+m+1,2i+1} in the form of v136; the reflection; U₀, V₀, U₁, V₁ and the determinant | i ≤ 9, m ≤ 8 |
| 2 | the certificate of Lemma P111 (c) as a polynomial identity in w | (c₃, c₄) = (1, 0), (0, 1), (2, −3), (5, 7); d ≤ 12 |
| 3 | Theorem 132 (a) on the finite sums, with the terms at negative i | −m − 4 ≤ i ≤ 9, m ≤ 6 |
| 4 | A_m, B_m from the recurrences against the rows i = 0, 1; (b) directly; the values below; no negative powers | m ≤ 12; i ≤ 9, m ≤ 8 |

A₂ = Q(Q³ − Q − 1), B₂ = 1 + Q + Q²; A₃ = Q(Q² + Q + 1)(Q⁵ − Q⁴ + Q² − Q − 1), B₃ = 1 + Q + 2Q² + Q³ + Q⁴ + Q⁵ + Q⁶; K°(0, 3) = P_{4,1} = 1 + Q + Q² + 2Q³ + 2Q⁴ + 2Q⁵ + 2Q⁶ + Q⁷ + Q⁸. ChatGPT's checks, with its own code: the rank-two identity for i, m ≤ 7; A₃, B₃ and P_{4,1} from the finite sum.

## 5. Remarks

1. **Even and odd together.** In the notation of v137 §6 Remark 1, with Φ(x) = Σ_d x^d·R_d/(Qw; Q)_{2d} and Ω(x) = Σ_d x^d·S_d/(Qw; Q)_{2d}: the even case uses Φ at x = Q^{2m+1} and Ω at Q^{2m+2}, the odd case Φ at Q^{2m+2} and Ω at Q^{2m+3}. Both systems are the one pair of q-difference equations of order two in x → Q²x for (Φ, Ω) of v137 §2 (c), read at odd and at even powers of Q.
2. **The basis.** In the even case K(i, 0), J(i, 0) is a basis with polynomial coefficients for everything; here U, V play that part and J° needs the factor Q. The coefficients A_m have negative terms (A₂ = Q⁴ − Q² − Q); B_m has non-negative coefficients in the range computed.
3. **A slip caught.** ChatGPT's first table had B₃ = 1 + Q + Q² + Q³ + 2Q⁴ + Q⁵ + Q⁶; the relation (B°) predicted the value above, and the finite sum P_{4,1} confirmed it. An attempt by ChatGPT to check the certificate with S_d taken as the odd part of (t; Q)_d left a residual; S_d is t times the odd part (t² = Qw).

## 6. Open

1. ℓ = 2, 3, 4: done in v139 (Theorems 133, 134; Corollary 17 for all ℓ jointly).
2. The convergence of the sums over s in M27 (d): done in v141 (Theorem 136). The coefficient series: identified there (Observation M28) and proved in v142 (Theorems 137 to 139).
3. Closed forms or a combinatorial meaning for A_m, B_m, C_m, D_m.

## Scripts

`psi_star/v138/odd.py` (the four groups of §4), `run_log.txt`, `README.md`.
