# Mock theta search: addendum v195 (Observation M12 of v101 proved: σ\*(q) = −2·(q; q)∞·Σ_{c,d≥1} q^{c(2d−1)}/(q; q)_{c+d−1}; the proof is a recurrence on the lattice, a limit along it, and Euler's two series; the double sum of the rule is the sum of tails of Li, Ngo and Rhoades together with its correction term; for the double sums of k = 1 the same method gives the three-term relation and one linear relation, not Theorem 103)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v194.md`. Task: a direct proof of Observation M12 of v101, and of Theorem 103 of v96 if the same idea reaches it.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v195/check_v195.py`, own code from the text; nothing from `m12.py`; exact integer power series below Q²⁶⁰; 47 seconds). All proofs were read: the reindexing and the oriented sums of Lemma P202, the summation by parts of Lemma P203, the split at N = κ in Lemma P204 with its error terms, the telescoping of Theorem 205 (a), the q-binomial step of Lemma P205, the two first-order recurrences and the fitting of the two triangular sums in Lemma P206, the proof of Corollary 55 (b) with ĉ_μ, and Lemma P207, Corollary 56. No gap. Numerically: Lemma P202 (i) for −12 ≤ M < 12, (ii) Ω(M) = 2S_M with order M, (iii); Lemma P203 for −14 ≤ j ≤ 4; Lemma P204, the order of A_{−κ} + 2κ − 2𝔇 is exactly κ for κ ≤ 14; Theorem 205 (a), and A₀ = twice the double sum summed directly; Theorem 205 (b), that is Observation M12 of v101; Lemma P205; Lemma P206, with (i), (ii) for i ≤ 5, Euler's series and C(Q) = −Σ_l (−1)^lQ^{l²}/(Q; Q²)_l; Corollary 55 (a), (b), (c), and the order 2μ + 1 of ĉ_μ + μ − 𝔇(Q²) for μ ≤ 8; Lemma P207 (i), (ii) for −12 ≤ j ≤ 4, (iii) (order ≥ κ − 1; 2 at κ = 1), (iv) for −4 ≤ k ≤ 4 against the double sums in the form of Lemma P80 of v102, and A′₀ = 𝔐; Corollary 56 with G, H from the Rogers–Ramanujan sums and as limits of Schur's polynomials, and its consequence H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭 with P₁, P₃ from the cone sums (which is Theorem 103 of v96 used as an input, as in the text). All agree. *15 Dec 2026:* the proof of Corollary 56 by congruences from the Lean formalisation (`docs/lean-proof-notes-v201.md`, note 6: G_m = G_{m+1} + Q^{m+1}G_{m+2}, G = g_{κ+1}G_κ + Q^κg_κG_{κ+1}, H = h_{κ+2}G_{κ+1} + Q^{κ+1}h_{κ+1}G_{κ+2}, hence G ≡ g_{κ+1} mod Q^κ and H ≡ h_{κ+2} mod Q^{κ+1}, with no Schur polynomials and no limits) was read step by step; no gap. Each identity of the note and the corollary hold exactly below Q⁶⁰ (`psi_star/v201/check_lean_notes_6_7.py`).

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 205, Corollaries 55–56, and Lemmas P202–P207. Independent `python-flint` verification confirms Lemma P202 for `−20 ≤ M ≤ 20`, Lemma P203 for `−16 ≤ j ≤ 6`, Lemma P204 for `1 ≤ κ ≤ 16` (exact valuation `κ` attained throughout), Theorem 205 (a)–(b) (Observation M12) below `Q^{600}`, Lemma P205 and Lemma P206 (i)–(ii) (`i ≤ 6`), Corollary 55 (a)–(c), Lemma P207 (i)–(iv) (`−15 ≤ j ≤ 5`, `1 ≤ κ ≤ 16`), and Corollary 56 below `Q^{300}`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **classical**, **literature**.

Notation. Q is the variable (q in v101); every statement is an identity in ℤ[[Q]] or ℚ[[Q]], and limits are limits of coefficients; O(Q^κ) stands for a series of order at least κ. (x)_n = (x; Q)_n unless a second base is written. σ\*(Q) := −2·Σ_{n≥0} Q^{n+1}(Q²; Q²)_n as in v101. 𝔇 = Σ_{n≥1} Qⁿ/(1 − Qⁿ). A sum Σ_{m=1}^{K} with K < 0 means −Σ_{m=K+1}^{0} (so that Σ_{m=1}^{K} − Σ_{m=1}^{K′} = Σ_{m=K′+1}^{K} always). New here:

    Ω(M) = Σ_{m=1}^{2M} Q^{m(2M+1−m)/2}   (M ∈ ℤ),        S_N = Σ_{d=1}^{N} Q^{(N+1−d)(2d−1)},
    A_j = Σ_{N≥0} (Q^{N+1})∞·Ω(N + j)   (j ∈ ℤ),          C(z) = Σ_{n≥1} (Q²; Q²)_{n−1}·zⁿ,
    Y = Σ_{n≥1} (−Q)_{n−1}·Qⁿ/(1 − Qⁿ).

So C(Q) = −σ\*(Q)/2, and (Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1} = Σ_{N≥1} (Q^{N+1})∞·S_N (put N = c + d − 1). For k = 1 (§5): Ω′(M) = Σ_{a=1}^{M} Q^{a(M+1−a)}, A′_j = Σ_{N≥0} (Q^{N+1})∞·Ω′(N + j); G = Σ Q^{n²}/(Q)_n and H = Σ Q^{n²+n}/(Q)_n are the Rogers–Ramanujan series; P₁, P₃ the cone sums of v85 and v93; Ĝ(−Q^k) the sums of Theorem 94 (b) of v92; 𝔐 = Σ_{a,b≥1} Q^{ab}(Q^{a+b})∞ (v92).

---

## 0. Summary

1. **Theorem 205 (Observation M12 of v101; proved; §1 to §3).**

       (a)   (Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1} = (1/(2·(−Q)∞))·Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞],
       (b)   (Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1} = Σ_{n≥0} Q^{n+1}(Q²; Q²)_n = −σ\*(Q)/2.

   (b) is M12. The proof uses Euler's two series, the q-binomial theorem and two first-order recurrences; no modular or Maass forms.
2. **Lemmas P202 to P204 (proved; §1, §2).** The double sum is A₀/2. The sums A_j satisfy A_j = (1 + Q^{−j−1})·A_{j+1} − 2 for every integer j, and A_{−κ} = −2κ + 2𝔇 + O(Q^κ). A first-order recurrence has one free constant; the limit fixes it. That is (a).
3. **Lemma P205 (proved; §3).** 2Y = Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]. **Lemma P206 (proved; §3).** Y = (−Q)∞·C(Q); that is, with c_n = (Q²; Q²)_{n−1}Qⁿ, Σ c_n/(Q)_n = (−Q)∞·Σ c_n. Together with (a) this is (b).
4. **Corollary 55 (§4).** (a) Σ_{n≥0} [1/(−Q)_n − 1/(−Q)∞] = −σ\*(Q) − 𝔇/(−Q)∞ (**literature**: Li–Ngo–Rhoades, Part I, introduction, with a reference to Andrews, Jiménez-Urroz and Ono; **proved** here independently). So twice the double sum of the rule of v101 is the sum of tails of σ at 1/q plus the term 𝔇/(−Q)∞, and that term is the limit of Lemma P204. (b) −σ\*(Q)/2 = (Q; Q²)∞·𝔇(Q²) + Σ_{i≥0} [(Q; Q²)_i − (Q; Q²)∞] (**proved**, by the method of item 2 applied to the series of σ\* itself; a case of the general theorem of Andrews, Jiménez-Urroz and Ono, quoted from memory). (c) Σ_{n≥1} (−Q)_{n−1}Qⁿ/(1 − Qⁿ) = −(−Q)∞·σ\*(Q)/2 (**proved**): the partitions of N in which only the largest part may repeat are counted by the coefficients of −(−Q)∞σ\*/2.
5. **Lemma P207 (proved; §5).** The double sums of k = 1: Ĝ(−Q^k) = ½·Q^{−k}·A′_k for every integer k (this part is Lemma P80 of v102 in the present notation); A′_{j+1} = Q^{j+1}(A′_{j−1} − A′_j + 2), which is the three-term relation of the lattice values, proved here in three lines from the sums themselves; and A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1}).
6. **Corollary 56 (proved; §5).** H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1 with 𝔭 = Σ_{κ≥2} Q^κp_κ = Q² + 2Q³ + 3Q⁴ + 4Q⁵ + 6Q⁶ + …, p_κ the polynomials of §5. Given Theorem 103 of v96: H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭.
7. **Not done: a direct proof of Theorem 103.** The relation there is of second order; the limit gives one linear relation (item 6) and a second is missing. §7 lists what was tried, with the tests. Done in v201 (Theorem 213 there): the second relation is Σ_κ Q^κA′_{−κ}/(Q)_κ = 0 together with the same for the constant terms.

What this changes: M12 was the last of the two "rule" identities of v101 without proof (M11 is Corollary 27 of v151). The method — treat the regularised double sum as one member of a lattice family, prove the recurrence from the definition, and read the free constant off a limit — is new in the project.

---

## 1. The lattice family

**Lemma P202 (proved).** For every integer M:

- (i) Ω(M + 1) = Q^{M+1}·(Ω(M) + 2);
- (ii) Ω(M) = 2·S_M for M ≥ 1, Ω(0) = 0, and Ω(M) has order M;
- (iii) Ω(−r) = −2 − Ω(r − 1) for r ≥ 1.

*Proof.* (i) m(2M + 3 − m) = (m − 1)(2M + 2 − m) + 2M + 2, so with m′ = m − 1 the exponent of Ω(M + 1) is (M + 1) + m′(2M + 1 − m′)/2, and Ω(M + 1) = Q^{M+1}·Σ_{m′=0}^{2M+1} Q^{m′(2M+1−m′)/2}. The terms m′ = 0 and m′ = 2M + 1 are 1, the others are Ω(M). For M < 0 the same computation holds with the oriented sums: Σ_{m=1}^{2M+2} = Σ_{m′=0}^{2M+1} = Σ_{m′=1}^{2M} + [m′ = 0] + [m′ = 2M + 1] is an identity of oriented sums. (ii) The exponent is invariant under m → 2M + 1 − m, which exchanges odd and even m; for m = 2d − 1 it is (2d − 1)(M + 1 − d). The smallest exponent is M, at m = 1. (iii) Ω(−r) = −Σ_{m=1−2r}^{0} Q^{m(1−2r−m)/2}; with m = −i this is −Σ_{i=0}^{2r−1} Q^{i(2r−1−i)/2} = −2 − Σ_{i=1}^{2r−2} Q^{i(2r−1−i)/2} = −2 − Ω(r − 1). ∎

So Ω(M) ∈ ℤ[Q] for every M, A_j ∈ ℤ[[Q]] (for N + j ≥ 1 the term has order N + j), and by (ii)

    A₀ = 2·Σ_{N≥1} (Q^{N+1})∞·S_N = 2·(Q)∞·Σ_{c,d≥1} Q^{c(2d−1)}/(Q)_{c+d−1}.

*Where the family comes from.* Formally Σ_n Q^{jn}·Q^{−n(n+1)/2}(Q)_n, the series of σ at 1/Q with a variable z = Q^j, becomes Q^{−j}(Q)∞Σ_{N,n} Q^{(n+1)(2(N+j)−n)/2}/(Q)_N after Euler's expansion of (Q)_n. The exponent is positive for 0 ≤ n ≤ 2(N + j) − 1. The rule of v101 keeps this window and halves; A_j is the same for every j, with the oriented window when N + j < 0. Only the definition of A_j is used below.

**Lemma P203 (proved).** A_j = (1 + Q^{−j−1})·A_{j+1} − 2 for every integer j.

*Proof.* By Lemma P202 (i), A_{j+1} = Q^{j+1}·Σ_{N≥0} Q^N(Q^{N+1})∞·X_N with X_N = Ω(N + j) + 2. Now Q^N(Q^{N+1})∞ = (Q^{N+1})∞ − (Q^N)∞, and (Q⁰)∞ = 0. Summation by parts: Σ_{N=0}^{K} [(Q^{N+1})∞ − (Q^N)∞]·X_N = (Q^{K+1})∞X_K + Σ_{N=0}^{K−1} (Q^{N+1})∞(X_N − X_{N+1}). For K → ∞, X_K → 2 (Lemma P202 (ii)) and X_N − X_{N+1} = Ω(N + j) − Ω(N + j + 1). So A_{j+1} = Q^{j+1}(2 + A_j − A_{j+1}). ∎

## 2. The limit, and Theorem 205 (a)

**Lemma P204 (proved).** For κ ≥ 1: A_{−κ} = −2κ + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^κ).

*Proof.* Split A_{−κ} at N = κ. For N = κ + M with M ≥ 0 the terms are (Q^{κ+M+1})∞Ω(M) = Ω(M) + O(Q^{κ+M+1+M}), with sum Σ_{M≥0} Ω(M) + O(Q^{κ+3}) (Ω(0) = 0). For N = κ − r with 1 ≤ r ≤ κ, Lemma P202 (iii) gives (Q^{κ−r+1})∞·(−2 − Ω(r − 1)). First, −2·Σ_{N=0}^{κ−1} (Q^{N+1})∞ = −2κ + 2·Σ_{i=1}^{κ} [1 − (Qⁱ)∞] = −2κ + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^{κ+1}). Second, −Σ_{M=0}^{κ−1} (Q^{κ−M})∞Ω(M) = −Σ_{M=0}^{κ−1} Ω(M) + O(Q^κ), because 1 − (Q^{κ−M})∞ = O(Q^{κ−M}) and Ω(M) = O(Q^M); and Σ_{M≥κ} Ω(M) = O(Q^κ). The two sums Σ_M Ω(M) cancel. ∎

(Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇, classical; it is not needed: the sum enters Theorem 205 (a) as it stands.)

**Proof of Theorem 205 (a).** Let Π_i = (−1; Q)_i = 2·(−Q)_{i−1}, so Π_i = (1 + Q^{i−1})Π_{i−1} and Π∞/Π_i = (−Qⁱ)∞. Lemma P203 at j = −κ is A_{−κ} = (1 + Q^{κ−1})A_{1−κ} − 2, so A_{−κ}/Π_κ = A_{1−κ}/Π_{κ−1} − 2/Π_κ and

    A₀ = A_{−κ}/Π_κ + 2·Σ_{i=1}^{κ} 1/Π_i = (1/Π∞)·[(−Q^κ)∞·A_{−κ} + 2·Σ_{i=1}^{κ} (−Qⁱ)∞].

By Lemma P204, (−Q^κ)∞·A_{−κ} = −2κ + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^κ) (A_{−κ} is a power series, and (−Q^κ)∞ = 1 + O(Q^κ)). Hence A₀ = (2/Π∞)·(Σ_{i=1}^{κ} [(−Qⁱ)∞ − 1] + Σ_{i≥1} [1 − (Qⁱ)∞]) + O(Q^κ), and κ → ∞ gives A₀ = (1/(−Q)∞)·Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞]. ∎

## 3. From the tails to σ\*

**Lemma P205 (proved).** 2Y = Σ_{i≥1} [(−Qⁱ)∞ − (Qⁱ)∞].

*Proof.* 2·(−Q)_{n−1}/(1 − Qⁿ) = (−1)_n(Q)_{n−1}/(Q)_n, and (Q)_{n−1} = (Q)∞/(Qⁿ)∞ = (Q)∞·Σ_{m≥0} Q^{nm}/(Q)_m. So 2Y = (Q)∞·Σ_{m≥0} (1/(Q)_m)·Σ_{n≥1} (−1)_nQ^{n(m+1)}/(Q)_n. By the q-binomial theorem the inner sum is (−Q^{m+1})∞/(Q^{m+1})∞ − 1, and (Q)∞/((Q)_m(Q^{m+1})∞) = 1. ∎

**Lemma P206 (proved).** Y = (−Q)∞·C(Q).

*Proof.* (−Q)_{n−1}/(1 − Qⁿ) = (Q²; Q²)_{n−1}/(Q)_n, so Y = Σ_{n≥1} c_n/(Q)_n with c_n = (Q²; Q²)_{n−1}Qⁿ. By Euler, (Q)∞/(Q)_n = (Q^{n+1})∞ = Σ_{k≥0} (−1)^kQ^{k(k+1)/2}Q^{nk}/(Q)_k, so

    (Q)∞·Y = Σ_{k≥0} [(−1)^kQ^{k(k+1)/2}/(Q)_k]·C(Q^{k+1})

(the double series converges: the term has order n + nk + k(k + 1)/2).

*The values C(Q^j).* From (Q²; Q²)_n = (Q²; Q²)_{n−1}(1 − Q^{2n}): (1 − z)·C(z) = z − z·C(zQ²), that is C(zQ²) = 1 + (1 − 1/z)·C(z). Put u_l = (−1)^lQ^{l²}/(Q; Q²)_l and w_j = (−1)^jQ^{j(j+1)}/(Q²; Q²)_j. For i ≥ 0:

    (i)    C(Q^{2i+1}) = (−1)^{i+1}·Q^{−i²}·(Q; Q²)_i·Σ_{l>i} u_l,
    (ii)   C(Q^{2i+2}) = (−1)^{i+1}·Q^{−i(i+1)}·(Q²; Q²)_i·Σ_{j>i} w_j.

For (i) let α_i = Π_{l=1}^{i} (1 − Q^{1−2l}) = (−1)^iQ^{−i²}(Q; Q²)_i, so 1/α_i = u_i, and t_i = C(Q^{2i+1})/α_i. The functional equation at z = Q^{2i−1} gives t_i = t_{i−1} + u_i. Since C(Q^{2i+1}) = O(Q^{2i+1}) and 1/α_i = O(Q^{i²}), t_i → 0. Hence t_i = −Σ_{l>i} u_l. (At i = 0: C(Q) = −Σ_{l≥1} (−1)^lQ^{l²}/(Q; Q²)_l, the classical second form of −σ\*/2.) For (ii) the same with ε_i = Π_{l=1}^{i} (1 − Q^{−2l}) = (−1)^iQ^{−i(i+1)}(Q²; Q²)_i, 1/ε_i = w_i, s_i = C(Q^{2i+2})/ε_i, s_i = s_{i−1} + w_i for i ≥ 1 (z = Q^{2i}), s_i → 0.

*The sum.* For k = 2i the coefficient is Q^{i(2i+1)}/(Q)_{2i}, and Q^{i(2i+1)}·Q^{−i²}(Q; Q²)_i/(Q)_{2i} = Q^{i²+i}/(Q²; Q²)_i; so the term is −w_i·Σ_{l>i} u_l. For k = 2i + 1 the coefficient is −Q^{(i+1)(2i+1)}/(Q)_{2i+1}, and Q^{(i+1)(2i+1)−i(i+1)}(Q²; Q²)_i/(Q)_{2i+1} = Q^{(i+1)²}/(Q; Q²)_{i+1}; so the term is −u_{i+1}·Σ_{j>i} w_j. Therefore

    (Q)∞·Y = −Σ_{l≥1} u_l·[Σ_{i<l} w_i + Σ_{j≥l} w_j] = −(Σ_{l≥1} u_l)·(Σ_{j≥0} w_j) = C(Q)·(Q²; Q²)∞,

by Euler's series Σ_j (−1)^jQ^{j(j+1)}/(Q²; Q²)_j = (Q²; Q²)∞. Divide by (Q)∞. ∎

The two triangular sums fit together to a full product; no remainder is left. The computation uses that the lattice z = Q^{k+1}, k ≥ 0, is the union of the two lattices of C (odd and even exponents), and that Euler's coefficients in base Q, for even k and for odd k, become those of base Q² after multiplication by the factors α_i and ε_i.

**Proof of Theorem 205 (b).** By (a), Lemma P205 and Lemma P206: A₀ = 2Y/(−Q)∞ = 2·C(Q), and the double sum is A₀/2. ∎

## 4. Sums of tails

**Corollary 55.**

- (a) (**literature**; **proved** here.) Σ_{n≥0} [1/(−Q)_n − 1/(−Q)∞] = −σ\*(Q) − 𝔇/(−Q)∞.
- (b) (**proved**.) −σ\*(Q)/2 = (Q; Q²)∞·𝔇(Q²) + Σ_{i≥0} [(Q; Q²)_i − (Q; Q²)∞], with 𝔇(Q²) = Σ Q^{2n}/(1 − Q^{2n}).
- (c) (**proved**.) Y = −(−Q)∞·σ\*(Q)/2.

*Proof.* (c) is Lemma P206.

(a) 1/(−Q)_n − 1/(−Q)∞ = [(−Q^{n+1})∞ − 1]/(−Q)∞, so the left side is (1/(−Q)∞)·Σ_{i≥1} [(−Qⁱ)∞ − 1] = (2Y − Σ_{i≥1} [1 − (Qⁱ)∞])/(−Q)∞ by Lemma P205. Now Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇 (classical): 1 − (Qⁱ)∞ = Σ_{m≥i} Q^m(Q^{m+1})∞, so the sum is Σ_m m·Q^m(Q^{m+1})∞, the derivative at x = 1 of Σ_{m≥0} x^mQ^m(Q)∞/(Q)_m = (Q)∞/(xQ)∞. With (c) the left side is −σ\* − 𝔇/(−Q)∞.

(b) This is the method of §2 applied to C. By Euler, (Q²; Q²)_{n−1} = (Q²; Q²)∞·Σ_{d≥0} Q^{2nd}/(Q²; Q²)_d, so C(z) = Ĉ(z) := (Q²; Q²)∞·Σ_{d≥0} zQ^{2d}/((Q²; Q²)_d(1 − zQ^{2d})). Ĉ is defined for every z outside {Q^{−2d}}, and (1 − z)Ĉ(z) = z − zĈ(zQ²) holds there: Ĉ(zQ²) = Ĉ(z) − (Q²; Q²)∞Σ_d Q^{2d}·zQ^{2d}/((Q²; Q²)_d(1 − zQ^{2d})), so Ĉ(z) − zĈ(z) + zĈ(zQ²) = (Q²; Q²)∞Σ_d zQ^{2d}/(Q²; Q²)_d = z. Put ĉ_μ = Ĉ(Q^{1−2μ}) for μ ≥ 0; it is in ℤ[[Q]], the terms with d < μ being −1/((Q²; Q²)_d(1 − Q^{2(μ−d)−1})). The equation at z = Q^{1−2μ} is ĉ_{μ−1} = 1 + (1 − Q^{2μ−1})·ĉ_μ, hence

    C(Q) = ĉ₀ = Σ_{i<μ} (Q; Q²)_i + (Q; Q²)_μ·ĉ_μ.

With λ = Σ_{r≥0} Q^{2r+1}/(1 − Q^{2r+1}): the terms d ≥ μ of ĉ_μ/(Q²; Q²)∞ sum to λ/(Q²; Q²)∞ + O(Q^{2μ+2}); the terms d < μ, with 1/(1 − x) = 1 + x/(1 − x), are −Σ_{d<μ} 1/(Q²; Q²)_d − λ/(Q²; Q²)∞ + O(Q^{2μ+1}). So ĉ_μ = −μ + Σ_{d=1}^{μ} [1 − (Q^{2d}; Q²)∞] + O(Q^{2μ+1}) = −μ + 𝔇(Q²) + O(Q^{2μ+1}), and C(Q) = Σ_{i<μ} [(Q; Q²)_i − (Q; Q²)_μ] + (Q; Q²)_μ·𝔇(Q²) + O(Q^{2μ+1}). Let μ → ∞. ∎

*The literature.* (a) is displayed in the introduction of Li, Ngo and Rhoades, *Renormalization and quantum modular forms, Part I* (arXiv:1311.3043; in `docs/library.md`, read by the second instance), as the sum of tails for σ at 1/q, with a reference to (3.27) of Andrews, Jiménez-Urroz and Ono for the evaluation; I saw the formula in a search result on 9 Dec 2026 and did not open the PDF. Their renormalisation is S[σ] = (sum of tails) − (ghost) = −σ\*. In these terms Theorem 205 says A₀ = S[σ]: **the value that the rule of v101 gives to the series of σ at 1/q is one half of the renormalised sum of tails**, the half being the same as in the formal identity Σ (−1)ⁿ(q)_n = σ(q)/2. Lemma P204 produces the ghost: the constant 2𝔇 of the limit becomes the term 𝔇/(−Q)∞.

## 5. The same for k = 1: one relation, not two

**Lemma P207 (proved).**

- (i) Ω′(M + 1) = Q^{M+1}·(Ω′(M − 1) + 2) for every integer M; Ω′(−1) = −1 and Ω′(−r) = −2 − Ω′(r − 2) for r ≥ 2.
- (ii) A′_{j+1} = Q^{j+1}·(A′_{j−1} − A′_j + 2) for every integer j.
- (iii) A′_{−κ} = −2κ + 1 + 2𝔇 + O(Q^{κ−1}) for κ ≥ 1.
- (iv) Ĝ(−Q^k) = ½·Q^{−k}·A′_k for every integer k, with Ĝ(−Q^k) the sums of Theorem 94 (b) of v92 (Lemma P80 of v102: with B = b + k the oriented window is its Σ_{a,B≥1} − Σ_{a,B≤0}; the proof is repeated for completeness). In particular A′₀ = 𝔐.

*Proof.* (i) a(M + 2 − a) = (a − 1)(M − (a − 1)) + M + 1, so Ω′(M + 1) = Q^{M+1}·Σ_{a′=0}^{M} Q^{a′(M−a′)}, and the terms a′ = 0, M are 1 (oriented sums as in Lemma P202). Ω′(−r) = −Σ_{i=0}^{r−1} Q^{i(r−1−i)}. (ii) As in Lemma P203: A′_{j+1} = Q^{j+1}Σ_N Q^N(Q^{N+1})∞(Ω′(N + j − 1) + 2), and summation by parts gives Q^{j+1}(2 + A′_{j−1} − A′_j). (iii) As in Lemma P204; the term r = 1 is −(Q^κ)∞ in place of −2(Q^κ)∞, which gives the 1; the sums Σ_M Ω′(M) cancel. (iv) With N = a + b − 1 the term Q^{−k}·Q^{a(N+k+1−a)} is Q^{ab+k(a−1)}, the summand of Theorem 94 (b). The exponent a(b + k) − k is invariant under (a, b) → (b + k, a − k). For k ≥ 0 this reflection maps {a ≥ 1, b ≥ a} onto {b ≥ 1 − k, b ≤ a − 2k}, and together with {a ≥ 1, b ≥ a + 1 − 2k} (where N ≥ 0 forces b ≥ 1 − k) this is {a ≥ 1, b ≥ 1 − k}, the window 1 ≤ a ≤ N + k, each point once: weight ½ on it. For k < 0 the same reflection maps R = {a ≥ 1, b ≥ a} onto R′ = {b ≥ 1 − k, b ≤ a − 2k}, the window W = {a ≤ b ≤ a − 2k} is invariant, and ½(1_R + 1_{R′} − 1_W) is ½ on {a ≥ 1, b ≥ 1 − k}, −½ on {a ≤ 0, b ≤ −k} and 0 elsewhere (four cases, each one line), which is the oriented window. ∎

(ii) is the three-term relation u_{j+1} = 1 + Q^{j−1}(u_{j−1} − Q·u_j) for u_j = Ĝ(−Q^j). In v92 it came from the q-difference equation of v85 (Theorem 86); here it is read off the sums. v102 writes u_j as a contour integral (Theorem 110 there); the limit (iii) was not looked at there.

**Corollary 56 (proved).** Let g, h, p be the sequences of polynomials with x_{κ+2} = x_{κ+1} + Q^κx_κ (+1 for p), (g₀, g₁) = (0, 1), (h₀, h₁) = (1, 0), p₀ = p₁ = 0, and 𝔭 = Σ_{κ≥0} Q^κp_κ. Then

    H·A′₀ + G·A′₋₁ = 2𝔇 + 2𝔭 − 1.

*Proof.* (ii) at j = −κ − 1 is A′_{−κ−2} = A′_{−κ−1} + Q^κA′_{−κ} − 2. So a_κ = A′_{−κ}/2 satisfies a_{κ+2} = a_{κ+1} + Q^κa_κ − 1 and a_κ = g_κa₁ + h_κa₀ − p_κ. g_{κ+1} = Σ_n Q^{n²}[κ − n; n] and h_{κ+2} = Σ_n Q^{n²+n}[κ − n; n] (Schur's polynomials, classical; by induction from the q-Pascal rule), so g_κ → G and h_κ → H. p_K − (K − 1) = Σ_{κ=0}^{K−2} Q^κp_κ → 𝔭. By (iii), a_κ + κ → ½ + 𝔇. So G·a₁ + H·a₀ − 𝔭 + 1 = ½ + 𝔇. ∎

Given Theorem 103 (A′₀ = −2P₁, A′₋₁ = −2P₃): H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭.

**What is missing for Theorem 103.** The recurrence (ii) has two free constants. Backwards (κ → ∞) its solutions are a dominant one, of order Q⁰ in a_κ, and a recessive one, a_κ of exact order κ(κ − 1)/2 + const. The limit sees the dominant part only. So the method proves one linear relation between A′₀ and A′₋₁, and Theorem 103 would follow from (1) the relation of Corollary 56 for the cone sums P₁, P₃ themselves, which is a statement about the constant terms ỹ_κ of Theorem 144 of v149 as κ → ∞, and (2) one more relation, for instance P₁ = −𝔐/2 alone. For (2) the step that worked for σ\* is Lemma P206, and it needs a convergent series with a first-order q-difference equation whose value is the cone sum (C(z) for σ\*). For P₁ no such series is known; that is the question of Bringmann, Lovejoy and Rolen.

## 6. Numerics

`psi_star/v195/m12.py`, 4 seconds; exact integer series, to Q⁴⁰⁰ unless noted.

| | statement | result |
|---|---|---|
| 1 | Lemma P202 (i)–(iii), −9 ≤ M ≤ 9 | exact |
| 2 | Lemma P203, −12 ≤ j ≤ 4 | no residual below Q⁴⁰⁰ |
| 3 | Lemma P204: order of A_{−κ} + 2κ − 2𝔇, κ = 1, …, 12 | κ in every case |
| 4 | Theorem 205 (a) | exact |
| 5 | Lemma P205 | exact |
| 6 | Lemma P206: (i), (ii) for i ≤ 6; Σ w_j = (Q²; Q²)∞; C(Q) = −Σ u_l; Y = (−Q)∞C(Q) | exact |
| 7 | Theorem 205 (b) = M12 | all coefficients below Q²⁰⁰⁰ (803 not zero, largest 3 in absolute value); A₀ = 2C(Q) |
| 8 | Corollary 55 (a), (b); in the proof of (b), the order of ĉ_μ + μ − 𝔇(Q²) for μ = 1, …, 12 (2μ + 1 in every case); Cohen's cone sum for σ\* (classical, quoted from memory) against C(Q) | exact |
| 9 | Lemma P207 (ii), −11 ≤ j ≤ 4; (iii): order κ − 1 for κ ≥ 2; (iv), −4 ≤ k ≤ 4; A′₀/2 = −P₁, A′₋₁/2 = −P₃ against the cone sums (Theorem 103; not used); Corollary 56 with G, H from both definitions | exact |

## 7. Remarks

1. **Why this was not found before.** v101 left M12 as an observation; what I tried first here looked for a term-by-term identity or a refinement by a variable (item 4). The identity is not termwise in any index tried. What works is to stop looking at the double sum alone: it is the value at one point of a family with a first-order recurrence, and such a value is fixed by one limit.
2. **Class.** Theorem 205 is an identity of formal power series (class A in the sense of `lean/PLAN.md`); Lemma P204 and the proof of (a) use limits of coefficients, with the explicit error terms given.
3. **Other first-order cases.** The same should apply wherever the series at 1/q has a first-order equation in z: the companions of σ in Q(√2) and Q(√3) (Corson, Favero, Liesinger and Zubairy; Lovejoy; done in v206: for Q(√2) the relation in j has three terms, and the rule gives the known companions through a parameter a in which the relation is of first order; for Lovejoy's series of Q(√3) the series at 1/q converges), and F₂, F₄ of Bringmann, Lovejoy and Rolen for k = 1 (done in v196, which also has a second proof of Theorem 205 (b) in five lines, by Lemma P208 there, and the same identity with a variable x).
4. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| Theorem 103 as Σ_{a,b≥0} Q^{ab}·w_{a+b+1} = 0 with w_n = Qⁿ(Q^{n+1})∞ + Q^{n/2}θ_n (θ_n of Lemma P123 of v148), refined by x^{a−b} | the coefficients δ_d of x^{±d} to Q⁶⁰: δ₀ = 2(Q − Q³ − Q⁵ + Q⁹ + Q²³ − Q³¹ − Q³⁷ + Q⁴⁷ − …) is sparse and not 0; δ_d for d ≥ 1 is not sparse; the partial sums δ₀ + 2Σ_{d≤D} δ_d show no closed form | the identity holds at x = 1 only; the difference of the two functions of x satisfies a first-order equation with a right side that is not zero |
| the same, termwise in n | θ_n is one or two monomials, Qⁿ(Q^{n+1})∞ an infinite product | no |
| Theorem 103 by uniqueness in the three-term relation | the difference of the two families solves the homogeneous relation; forwards (j → +∞) every solution has order about j²/4, backwards one is recessive with order κ²/2 | two conditions are needed and limits give one (Corollary 56) |
| σ\*: a weight ϑ_N of one monomial with −σ\*/2 = Σ S_N·ϑ_N (as Lemma P130 of v149 for P₁) | greedy solution from the lowest coefficient: consistent for N = 1, 2 only | not of that shape; not needed |
| the last step with a parameter: (−aQⁱ)∞ in place of (−Qⁱ)∞ | the two sides have different parity in a, and the coefficients of a^k are not polynomials | the step uses (−Q)∞(Q; Q²)∞ = 1; Lemma P206 does not need a parameter |

## 8. Open

1. The check by the second instance.
2. Theorem 103 directly: the two points of §5.
3. Whether Theorem 205 (b) is in the literature. Corollary 55 (a) is; the double sum I have not seen. Not searched beyond one query.
4. The other first-order cases of Remark 3 (F₂, F₄: v196; the fields Q(√2), Q(√3): v206).

## Scripts

`psi_star/v195/m12.py` with `run_log.txt` (19 checks, 4 seconds; exact integer arithmetic, no libraries); `psi_star/v195/README.md`.
