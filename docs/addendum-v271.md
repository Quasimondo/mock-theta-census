# Mock theta search: addendum v271 (what the polynomials H_n of Bringmann, Lovejoy and Rolen count at 1/Q, and what the collapse of v143, v146 says there: the index c of the rule is the number of parts of Gordon-type partitions with bounded parts, and the generating function by size and number of parts is a bilinear form in the finitized characters of M(k, k+1); compared with Warnaar's two theorems)

Session of 23 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task, from the preparation of the all-k paper (`papers/blr-negative-coefficients-all-k/`): equation (1.3) of Bringmann, Lovejoy and Rolen says that H_n at 1/q is a generating function of Gordon-type partitions, for which Warnaar gave a fermionic and a bosonic polynomial formula; is our collapse (v143, v146) one of the known formulas? Answer: **no, it is a statement of another kind, and the comparison gives it a combinatorial meaning.** Warnaar's theorems are about the whole polynomial for each n. The collapse is about its pieces by the number of parts.

Not yet checked by a second instance.

**Searched first** (`tools/results_find.py`: topic "Every k: the proof"; keywords Gordon, number of parts, Warnaar; ids Observation M29, Theorem 143, Corollary 23). Related: v101 (the rule; H_n at 1/Q as a Laurent polynomial in Qⁿ), v143 (Observation M29, the terms T_ℓ[s, κ]), v146 (Theorem 143: M29 for every k, paths in a strip, Foda and Welsh), v105 (the pairs). Nothing in the repository states the meaning of the index c or uses Warnaar's paper; `docs/library.md` had it as "not read" until today.

Labels: **proved**, **proved, given …**, **verified** (exact, to the stated range), **literature (read)**: read from the page image; **literature (text layer)**: read from the text layer of the PDF only.

Notation. k ≥ 2, 1 ≤ ℓ ≤ k, b ∈ {0, 1}, χ_t = [ℓ > t]; H_n(k, ℓ; b; q) = Σ_{n₁≤…≤n_{k−1}≤n_k=n} Π_{i=1}^{k−1} q^{n_i²+(1−b)n_i}·[n_{i+1} − n_i + c_i; n_{i+1} − n_i], c_i = Σ_{r≤i} (2n_r + χ_r) − bi, with [A; B] = 0 unless 0 ≤ B ≤ A. X_L(r, s) = X^{(k)}_L(r, s) the finitized characters of M(k, k+1) of v143 §0, X̃ the same at 1/Q; T_ℓ[s, κ] as in v143. From Warnaar (arXiv:q-alg/9601012, = Comm. Math. Phys. 184 (1997) 203–232), **literature (read)**: for K ≥ 1, 1 ≤ i, i′ ≤ K + 1, L ≥ 2, G_{K,i,i′;L}(q) is the generating function of the partitions Σ_{j=1}^{L−1} j·f_j with f₁ ≤ i − 1, f_{L−1} ≤ i′ − 1 and f_j + f_{j+1} ≤ K for 1 ≤ j ≤ L − 2; and

  (W5) G_{K,i,i′;L} = Σ_{ν₁,…,ν_K ≥ 0} q^{N₁²+…+N_K²+N_i+…+N_K}·Π_{j=1}^{K} [ν_j + m_j; ν_j],  N_j = ν_j + … + ν_K,  m_j = j(L − 2) + min(j, i − 1) + min(j, i′ − 1) − 2(N₁ + … + N_j)

(his Theorem 5 with the (m, n)-system (1.12) solved for m, a term with some m_j < 0 being 0). For L = 1 put G = 1.

---

## 0. Summary

1. **Lemma P366 (proved): the dictionary.** With N_t = n − n_t (1 ≤ t ≤ k − 1) and ν_j = n_{j+1} − n_j, the term of the tuple (n₁, …, n_{k−1}) in H_n(k, ℓ; b; 1/Q) is Q^{(k−1)bn−(k−1)n(n+1)} times the term of (ν₁, …, ν_{k−1}) in (W5) for K = k − 1, i = ℓ, i′ = k, L = 2n − b + 1; the binomial coefficients are the same, c_j = m_j, and

     c_{k−1} = (k − 1)(2n − b) + ℓ − 1 − 2(N₁ + … + N_{k−1}).

   So (1.3) of Bringmann, Lovejoy and Rolen, H_n(k, ℓ; b; 1/Q) = Q^{(k−1)bn−(k−1)n(n+1)}·G_{k−1,ℓ,k;2n−b+1}(Q), is (W5) read term by term.
2. **Lemma P367 (proved, given the proof of Theorem 5 in §5 of Warnaar, literature (text layer); verified for K ≤ 3, L ≤ 7).** The terms of (W5) with N₁ + … + N_K = P are the generating function of the partitions above with exactly P parts.
3. **Corollary 138 (proved, given Lemma P367 and Theorem 143 of v146).** For n ≥ 0 and P ≥ 0 let g_n(P; Q) be the generating function, by size, of the partitions with parts at most 2n, exactly P parts, at most ℓ − 1 parts equal to 1, at most k − 1 parts equal to 2n, and f_j + f_{j+1} ≤ k − 1. Put c = 2(k − 1)n + ℓ − 1 − 2P. If c < 0 then g_n(P) = 0, and if c ≥ 0:

     (Q)_c·g_n(P; Q) = Q^{(k−1)n(n+1)}·Σ_{s+κ=c} (−1)ˢ·[c; s]·Q^{−κn}·Σ_{1≤ρ≤k, ρ≡κ+1 (2)} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ),  E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

   Equivalently H_n(k, ℓ; 0; 1/Q) = Σ_{s,κ≥0} T_ℓ[s, κ]·Q^{−κn}, where for each c only s + κ = c with 0 ≤ c ≤ 2(k − 1)n + ℓ − 1 contributes, and the part with s + κ = c is Q^{−(k−1)n(n+1)}·g_n(P).
4. **Against Warnaar's bosonic formula (literature (read): his Theorem 6, verified as read).** Theorem 6 writes G_{K,i,i′;L} as one alternating sum over j of q-multinomial coefficients [L; a]_K^{(r)} with a = ½(KL + K ∓ s − r + 1) + (2K + 3)j: modulus 2K + 3 = 2k + 1, no grading by the number of parts. Corollary 138 has the grading, modulus k(k + 1) twice (once at Q and once at 1/Q), and ordinary Gaussian binomials. They are two different formulas for related objects, and neither is a rewriting of the other that I can see.
5. **What this does not settle.** Whether the formula of Corollary 138 is in the literature. The places to look are named in §3. No claim of novelty is made.

---

## 1. The dictionary

**Lemma P366 (proved).** The statements of §0 item 1.

*Proof.* Let n₁ ≤ … ≤ n_{k−1} ≤ n_k = n and N_t = n − n_t, so N₁ ≥ … ≥ N_{k−1} ≥ N_k = 0, and ν_j = N_j − N_{j+1} = n_{j+1} − n_j ≥ 0; every (ν₁, …, ν_{k−1}) with N₁ ≤ n arises once, and if N₁ > n then m₁ = 2n − b + χ₁ − 2N₁ < 0, so the term of (W5) is 0. With K = k − 1, i = ℓ, i′ = k, L = 2n − b + 1: min(j, i′ − 1) = j and min(j, ℓ − 1) = Σ_{t≤j} χ_t, so

  m_j = j(2n − b − 1) + Σ_{t≤j} χ_t + j − 2Σ_{t≤j} N_t = Σ_{t≤j} (2(n − N_t) + χ_t) − bj = c_j.

So [ν_j + m_j; ν_j] = [n_{j+1} − n_j + c_j; n_{j+1} − n_j], and for j = k − 1 this is the formula for c_{k−1}. At 1/Q, [A + c; A] becomes Q^{−Ac}[A + c; A], so the term of H_n(k, ℓ; b; 1/Q) is the same product of binomials times Q^E with

  E = −Σ_{i<k} (n_i² + (1 − b)n_i) − Σ_{i<k} ν_i c_i.

Put γ_t = 2n − 2N_t + χ_t − b, so c_i = Σ_{t≤i} γ_t and Σ_i ν_i c_i = Σ_t γ_t Σ_{i≥t} (N_i − N_{i+1}) = Σ_t γ_t N_t = Σ_t (2n − b + χ_t)N_t − 2ΣN_t². And Σ_i (n_i² + (1 − b)n_i) = (k − 1)(n² + (1 − b)n) − (2n + 1 − b)ΣN_t + ΣN_t². Hence

  E = −(k − 1)(n² + (1 − b)n) + ΣN_t² + Σ_t (1 − χ_t)N_t = (k − 1)bn − (k − 1)n(n + 1) + N₁² + … + N_{k−1}² + N_ℓ + … + N_{k−1},

since 1 − χ_t = [t ≥ ℓ]. ∎

*Remark.* Bringmann, Lovejoy and Rolen say that (1.3) follows "by comparing with Theorem 5" of Warnaar after changes of variable; the lemma writes the change out. Checked term by term (check 1: 431 tuples).

## 2. The number of parts

**Lemma P367 (proved, given the proof of Theorem 5 in §5 of Warnaar; verified).** The statement of §0 item 2.

*Proof (from Warnaar's §5, read in the text layer; the figures were not looked at).* There a partition is a lattice path with heights f_j. A path is generated from the minimal path of content (ν₁, …, ν_K), which has ν_t columns of height t separated by empty columns, by elementary moves; every path arises from exactly one minimal path (his Proposition 4), and (W5) is the sum over the contents of the generating functions of the paths so generated (his Proposition 5). An elementary move takes one unit of height from a column to the next column, so it does not change Σ f_j. The minimal path of content ν has Σ_t t·ν_t = N₁ + … + N_K parts. ∎

Checked against a direct count of the partitions by size and number of parts: K ≤ 3, all i, i′, L ≤ 7, 174 cases (check 2).

**Corollary 138 (proved, given Lemma P367 and Theorem 143 of v146).** The statements of §0 item 3.

*Proof.* Take b = 0, so L = 2n + 1 and the partitions of G_{k−1,ℓ,k;2n+1} are those of the statement. By Lemmas P366 and P367, Q^{−(k−1)n(n+1)}·g_n(P; Q) is the sum of the terms of H_n(k, ℓ; 0; 1/Q) with c_{k−1} = c. If c < 0 there is no such term. In such a term the last factor is Q^{−(n−m)c}[n − m + c; c] with m = n_{k−1}, and

  [n − m + c; c] = (Q^{n−m+1})_c/(Q)_c = Σ_{s=0}^{c} (−1)ˢ Q^{s(s+1)/2−sm}·Q^{sn}/((Q)_s(Q)_{c−s}).

This is the expansion that defines T_ℓ[s, κ] in v143 (κ = c − s; the power of Qⁿ is Q^{(s−c)n} = Q^{−κn}), and it vanishes identically for the tuples with m > n, because then 1 − Q⁰ is a factor of (Q^{n−m+1})_c (c ≥ 2m). So the sum of the terms with c_{k−1} = c is Σ_{s+κ=c} T_ℓ[s, κ]Q^{−κn}, with T_ℓ[s, κ] the sum over all tuples as in v143. Theorem 143 of v146 (Observation M29 (a)) gives (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{E₁}X_s(ℓ, ρ)X̃_κ(1, ρ); multiply by (Q)_c. ∎

Checked from the definitions (direct count of the partitions on the left, the sums X on the right): k = 2, 3, 4, all ℓ, n ≤ 3 (k = 4: n ≤ 2), all P: 148 cases, 116 of them non-zero; with ρ ≡ κ instead of ρ ≡ κ + 1 the identity fails (checks 3, 4).

*Remarks.*

1. **What the rule does, in these words.** For fixed κ the coefficient of Q^{−κn} in H_n(k, ℓ; 0; 1/Q) does not depend on n, and the rule replaces Σ_n Q^{−κn}·Q^{−n(n+1)}(Q)_n by the lattice value u_{−κ}. So the rule acts on the generating function of these partitions in the two variables Q (size) and Q^{−n}, where 2n is the bound on the parts. The number of parts enters through c = s + κ.
2. **The case b = 1** (the series F₃, A_α) should give the same statement with Observation M29 (b); the extra factors of the rule for F₃ have to be separated from H_n first. Not done.
3. **k = 2.** Here K = 1: partitions into parts at most 2n with f_j + f_{j+1} ≤ 1 and f₁ ≤ ℓ − 1, the partitions of Schur's finite form of the Rogers–Ramanujan identities. Each piece is a single term (m is determined by c), and Corollary 138 is the expansion of one Gaussian binomial together with Observation M29 for k = 2 (Theorem 140 (a) of v143).

## 3. Literature

- **Read today, from page images** (`docs/library.md`): Warnaar's Theorem 5 and Theorem 6 with Definition 1 (pages 3 to 6 of the preprint); both verified as read (K ≤ 3; checks 2 and 5 and `papers/blr-negative-coefficients-all-k/anc/check_literature.py`). The rest of his paper from the text layer.
- **Named there and not read:** Date, Jimbo, Kuniba, Miwa, Okado, Nucl. Phys. B 290 (1987) 231–273, "an altogether different alternating-sign expression for G in terms of q-binomials" (Warnaar's words; text layer). Schilling's two papers on q-multinomials. Andrews, *Partitions and Durfee dissection*, Amer. J. Math. 101 (1979).
- **Where a formula like Corollary 138 might be (from memory; none read, titles to be confirmed):** A. Berkovich and P. Paule, two papers on variants of the Andrews–Gordon identities and lattice paths (Ramanujan J. 5, 2001); work on Gordon partitions by the number of parts or by parity (Andrews 2010, Kurşungöz); Bressoud's lattice paths (Lecture Notes in Math. 1395). The path picture of v146 is that of Foda and Welsh (read; their generating function is Theorem 143 (a)); the bilinear form of M29 was not found there.
- **For the all-k paper:** Section 5 can state what H_n at 1/Q counts ((1.3) of [BLR] with Lemma P366) and say that the terms of the rule are the pieces by the number of parts. Nothing about the collapse is to be called new on the strength of this addendum.

## 4. Scripts

`psi_star/v271/check_v271.py` (own code from the definitions; 5 checks, all pass, under a second; log `run_log_check.txt`): 1 the dictionary term by term (431 tuples, k = 2, 3, 4, both b, n ≤ 3); 2 Lemma P367 (174 cases); 3 Corollary 138 (148 cases); 4 a control; 5 Warnaar's Theorem 6 as read (145 cases).
