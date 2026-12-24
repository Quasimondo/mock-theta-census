# Mock theta search: addendum v271 (what the polynomials H_n of Bringmann, Lovejoy and Rolen count at 1/Q, and what the collapse of v143, v146 says there: the index c of the rule is the number of parts of Gordon-type partitions with bounded parts, and the generating function by size and number of parts is a bilinear form in the finitized characters of M(k, k+1); compared with Warnaar's two theorems; and, added the same afternoon, the terms of the rule are the part m_ν = 0 of the sums of Berkovich and Paule, whose 2001 paper has the same kind of bilinear formula for the whole sum)

Session of 23 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task, from the preparation of the all-k paper (`papers/blr-negative-coefficients-all-k/`): equation (1.3) of Bringmann, Lovejoy and Rolen says that H_n at 1/q is a generating function of Gordon-type partitions, for which Warnaar gave a fermionic and a bosonic polynomial formula; is our collapse (v143, v146) one of the known formulas? Answer: **no, it is a statement of another kind, and the comparison gives it a combinatorial meaning.** Warnaar's theorems are about the whole polynomial for each n. The collapse is about its pieces by the number of parts.

**Independent check** (Claude Opus 5.5, 23 Dec 2026, of the whole addendum including §3c; `psi_star/v271/check_v271_opus.py`, own code from the definitions of this addendum, of v143 §0 and of the papers as quoted here; nothing imported from `check_v271.py`; log `run_log_check_opus.txt`, all pass, under 3 s). **No gap found.** Read: all sections and the proofs of Lemmas P366, P367, P368 and Corollary 138; the exponent computation of P366 (Σ(n_i² + (1 − b)n_i), Σν_ic_i = Σγ_tN_t by telescoping, the factor Q^{−Ac} of a binomial at 1/Q), the q-binomial expansion in the proof of Corollary 138 and the exponent sum of §3c (= E₁, with ρ = h + 1) redone by hand; the cut-off (tuples with c_{k−1} > 2(k − 1)n + ℓ − 1 have n_{k−1} > n and drop out through the factor 1 − Q⁰) is right. Tested: (1) **(1.3) of Bringmann, Lovejoy and Rolen against a direct count of the partitions** (not against (W5); this is P366 together with Warnaar's Theorem 5), k = 2, 3, 4, all ℓ, both b, n ≤ 3: **59 cases**; (2) **Lemma P367**, (W5) graded by N₁ + … + N_K against the partitions counted by size and number of parts, K ≤ 3, all i, i′, L ≤ 7 (K = 3: L ≤ 6): **158 cases**; (3) **Corollary 138** from the direct count and the bosonic X of v143, **k = 2 to 5**, all ℓ, n ≤ 3 (k ≥ 4: n ≤ 2), all P: **302 cases, 191 non-zero**, and the control with ρ ≡ κ fails in all 191; (4) the "equivalently" of item 3 from the tuples of v143 (T_ℓ over all tuples, also n_{k−1} > n): for each c the terms of H_n with c_{k−1} = c, and **zero for c up to c_max + 3**: **330 cases**; (5) **Lemma P368** against the summands of (3.14) of Berkovich and Paule with n_ν ≥ 0, m_ν = 0, from (3.6) as quoted: **280 cases, 136 non-zero**; (6) **(4.6) of Berkovich and Paule II as quoted**, the right side by counting paths: **613 cases**; (8) **Observation M112** with Bressoud's paths enumerated from the definition in words (steps, peaks, weight): (a) **216 cases**, (b) **113 cases**; (9) **Observation M113** (a) **232 cases**, (b) **345 cases**, and the cut identity of §3c with the left side counted on paths starting at x = −M: **812 cases**. Not tested: (3.9), (3.19) and Warnaar's Theorem 6 (literature, verified as read by the author; not used in any proof here). Two remarks. (i) The derivation of §3c uses Observation M112 (verified, not proved) only at h = 0 with one end on the axis. *(Updated 23 Dec, evening, after reading request L1 of `docs/literature-requests.md`.)* Lemma 2.1 of Foda and Welsh exchanges the turning-vertex and straight-vertex weights; it does not involve Bressoud's peak weight, so my earlier wording "up to the exchange of the two weights (peaks against straight vertices, Lemma 2.1)" was not right. The missing step is a summation by parts, written out in the answer to L1 as (A) and (B): with them §3c is a complete proof of M29 (a), but it starts from Theorem 143 (a) and is v146's argument (cut at the vertex s) in the language of Berkovich and Paule, not an independent second proof. The proof is v146 either way; a proof independent of v146 would need Observation M112 from the side of the sums of Berkovich and Paule. *(Later the same evening: the Lean instance proved Observation M112 for all parameters by a recursion in ν that contracts peaks (`MockTheta.N13.n13_observationM112`, commit `a4bd3bf`), without Theorem 143 (a). With it the route of §3c is a proof of M29 (a) independent of v146, given (3.19) of Berkovich and Paule and the formula of Andrews, Baxter and Forrester.)* (ii) Remark 1 of §2 ("for fixed κ the coefficient of Q^{−κn} does not depend on n") is to be read with Q^{−n} as a second variable: for a fixed n only the sums over s + κ = c with c ≤ 2(k − 1)n + ℓ − 1 survive, by check 4. My own slip: in check 5 I first applied the sign (−1)ˢ twice (the sum of v143 is already (−1)ˢ(Q)_s(Q)_κT_ℓ); 64 spurious failures, all sign only. Pointers added in v143 and v146 as asked in the handoff; the draft v9 does not call the collapse new (§4 item 1 and §6 do not), so it is left as it is, though §6 could cite Berkovich and Paule in the next version.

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
2. **Lemma P367 (proved, given the proof of Theorem 5 in §5 of Warnaar, literature (text layer); verified for K ≤ 3, L ≤ 7).** The terms of (W5) with N₁ + … + N_K = P are the generating function of the partitions above with exactly P parts. *Added later the same day: this is in the literature, Berkovich and Paule, arXiv:math/0104053, (3.1) (read from the page image): the sum of the heights is invariant under Warnaar's moves and equals N₁ + … + N_ν. To be cited from there.*
3. **Corollary 138 (proved, given Lemma P367 and Theorem 143 of v146).** For n ≥ 0 and P ≥ 0 let g_n(P; Q) be the generating function, by size, of the partitions with parts at most 2n, exactly P parts, at most ℓ − 1 parts equal to 1, at most k − 1 parts equal to 2n, and f_j + f_{j+1} ≤ k − 1. Put c = 2(k − 1)n + ℓ − 1 − 2P. If c < 0 then g_n(P) = 0, and if c ≥ 0:

     (Q)_c·g_n(P; Q) = Q^{(k−1)n(n+1)}·Σ_{s+κ=c} (−1)ˢ·[c; s]·Q^{−κn}·Σ_{1≤ρ≤k, ρ≡κ+1 (2)} Q^{E₁}·X_s(ℓ, ρ)·X̃_κ(1, ρ),  E₁ = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

   Equivalently H_n(k, ℓ; 0; 1/Q) = Σ_{s,κ≥0} T_ℓ[s, κ]·Q^{−κn}, where for each c only s + κ = c with 0 ≤ c ≤ 2(k − 1)n + ℓ − 1 contributes, and the part with s + κ = c is Q^{−(k−1)n(n+1)}·g_n(P).
4. **Against Warnaar's bosonic formula (literature (read): his Theorem 6, verified as read).** Theorem 6 writes G_{K,i,i′;L} as one alternating sum over j of q-multinomial coefficients [L; a]_K^{(r)} with a = ½(KL + K ∓ s − r + 1) + (2K + 3)j: modulus 2K + 3 = 2k + 1, no grading by the number of parts. Corollary 138 has the grading, modulus k(k + 1) twice (once at Q and once at 1/Q), and ordinary Gaussian binomials. They are two different formulas for related objects, and neither is a rewriting of the other that I can see.
5. **A precedent for the mechanism (added 23 Dec, afternoon; §3a; literature (read): Berkovich and Paule, arXiv:math/0102073, (3.3)–(3.19), verified as read).** They put a linear term −M·N₁ into the finite Andrews–Gordon sums of Foda, Quano and Kirillov and prove F_{s,b}(L, M; q) = Σ_{s′=0}^{ν} F̃_{s′,s}(M; 1/q)·F̃_{s′,b}(L − M; q): one sum of products, one factor at 1/q and one at q, the factors being finitized characters of M(2, 2ν + 3). For ν = 1 this is a formula of Andrews, Knopfmacher and Paule, and its limit one of Garrett, Ismail and Stanton. **Lemma P368 (proved):** with ν = k − 1, the numerator of T_ℓ[s, κ] is Q^{s(s+1)/2−(s+κ−ℓ+1)/2} times the part with m_ν = 0 of F_{ν,k−ℓ}(s + κ, κ; 1/Q). So Observation M29 is a formula of the same kind as theirs, for the part m_ν = 0 of the same sums, with the characters of M(k, k + 1) in place of those of M(2, 2k + 1). Their closing section says that the technique is adequate for the other known families of polynomial identities. **So the mechanism of the collapse (a shifted path, cut at one point, one piece read at 1/q) is in the literature since 2001; the formula M29 itself I have not found written, and it is not to be called new.**
6. **The experiment (added 23 Dec, evening; §3c): the collapse is the three steps of Berkovich and Paule applied to the Bressoud paths without horizontal steps.** Observation M112 (verified, ν ≤ 3): in the finite Andrews–Gordon sums, m_ν is the number of horizontal steps of the path and N₁ the number of peaks. So the terms of the rule, the part m_ν = 0 (Lemma P368), are sums over the paths that never run along the axis, and these are the paths in a strip of k heights. Shifting such a path by κ steps, cutting it at 0 and reflecting the left piece (their three steps) gives Observation M113 (verified, k ≤ 4): the numerator of T_ℓ[s, κ] is Q^{s(s+1)/2−(s+κ−ℓ+1)/2}·Σ_h D_{0,κ}(h, 0; Q)·D_{0,s}(h, ℓ − 1; 1/Q), and D_{0,L}(h, a; 1/Q) = Q^{−(L²−(a−h)²)/4}·X_L(a + 1, h + 1). Together these are Observation M29 (a) with its exponent E₁, exactly. **So M29 is their method plus the classical formula of Andrews, Baxter and Forrester for paths in a strip; it is a corollary of work of 2001 and 1984 and must not be presented as new.** The proof in v146 is the same argument, found independently.
7. **What this does not settle.** Whether Observation M29 or Corollary 138 are written anywhere as formulas. No claim of novelty is made.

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

## 3a. Berkovich and Paule (added 23 Dec 2026, afternoon)

**Literature (read: pages 6 and 7 of arXiv:math/0102073v1 as page images; the rest in the text layer).** For ν ≥ 1 and 0 ≤ s, b ≤ ν:

  F̃_{s,b}(L; q) = Σ_n q^{N₁²+…+N_ν²+N_{s+1}+…+N_ν}·Π_{i=1}^{ν} [n_i + m_i; n_i],  m_i = L − 2(N₁ + … + N_i) − χ(i > s)(i − s) − χ(i > b)(i − b),

with N_i = n_i + … + n_ν and [n + m; n] = (q^{n+1})_m/(q)_m for m ≥ 0, else 0 (their (1.7), (3.3)–(3.7); a summand can be non-zero for n_ν = −1); (3.9): F̃_{s,b}(L) = B_{s+1,b+1}(L) or B_{2ν+2−s,b+1}(L) according to the parity of L − s − b, with B_{s,b}(L) = Σ_j {q^{2(2ν+3)j²+j(2ν+3−2s)}[L; (L+s−b)/2 − j(2ν+3)] − q^{(2j+1)((2ν+3)j+s)}[L; (L−s−b)/2 − j(2ν+3)]} (attributed there to Foda and Quano, Kirillov, and Berkovich, McCoy and Schilling); (3.14): F_{s,b}(L, M; q) is the same sum with −M·N₁ added to the exponent; and

  (3.19)  F_{s,b}(L, M; q) = Σ_{s′=0}^{ν} F̃_{s′,s}(M; 1/q)·F̃_{s′,b}(L − M; q),

proved from a recurrence in L (their Appendix) and the value at M = L. Their §2 proves the case ν = 1 by moving a path M steps to the left and cutting it at 0; their §4 says that for ν > 1 the path picture needs peaks of several heights (Bressoud's paths) and is left to a later paper, and that the techniques are adequate for the identities of Berkovich and McCoy and of Foda, Lee and Welsh. **Verified as read:** (3.9) for ν ≤ 3 (200 cases, summing over n_i ≥ 0 for i < ν and n_ν ≥ −1) and (3.19) for ν ≤ 3, 0 ≤ M ≤ L (604 cases); checks 6, 7.

**Lemma P368 (proved).** Let k ≥ 2, 1 ≤ ℓ ≤ k, s, κ ≥ 0, c = s + κ, ν = k − 1. Then

  (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}·Σ′,

where Σ′ is the sum of the summands of F_{ν,k−ℓ}(c, κ; q) at q = 1/Q with n_ν ≥ 0 and m_ν = 0 (both sides are 0 if c − ℓ + 1 is odd).

*Proof.* A tuple n₁ ≤ … ≤ n_{k−1} of v143 has c_i = Σ_{r≤i} (2n_r + χ_r) and c_{k−1} = c. Put N_j = n_{k−j} for 1 ≤ j ≤ ν, so N₁ ≥ … ≥ N_ν ≥ 0, and ν_j = N_j − N_{j+1} (N_{ν+1} = 0). For i = k − 1 − j with 1 ≤ j ≤ ν − 1: c_i = c − Σ_{r>i} (2n_r + χ_r) = c − 2(N₁ + … + N_j) − max(0, ℓ − 1 − i), and ℓ − 1 − i = j − (k − ℓ); this is m_j of (3.6) for L = c, the first index ν and the second index k − ℓ. For j = ν the same formula gives m_ν = c − c_{k−1} = 0, and conversely m_ν = 0 is the condition c_{k−1} = c. So Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i] = Π_{j≤ν} [ν_j + m_j; ν_j], the factor j = ν being 1. The exponent of v143 is e₀ + s(s − 1)/2 + (1 − m)s with m = N₁ and e₀ = −Σ(N_j² + N_j) − Σ_j ν_j m_j + N₁c, that is −ΣN_j² + κN₁ − Σ_j ν_j m_j + s(s + 1)/2 − ΣN_j. The summand of F_{ν,k−ℓ}(c, κ; 1/Q) is Q^{−ΣN_j²+κN₁−Σν_jm_j}Π[ν_j + m_j; ν_j] by (3.17) (no linear term, because the first index is ν). And m_ν = 0 says 2ΣN_j = c − (ℓ − 1). ∎

Checked from the tuples of v143 on one side and the summands of (3.14) on the other: k = 2, 3, 4, all ℓ, s, κ ≤ 6 (k = 4: ≤ 4), 345 cases, 169 non-zero (check 8).

*Remarks.*

1. **What the two formulas are.** (3.19) is about the whole sum over n and gives the finitized characters of M(2, 2ν + 3) on both sides of the cut. Observation M29 (Theorem 143 of v146) is about the summands with m_ν = 0, a sum over ν − 1 free indices, and gives the finitized characters of M(ν + 1, ν + 2) = M(k, k + 1). For s = 0 it says, with (3.18), that the part m_ν = 0 of the polynomial F̃_{k−ℓ,ν}(κ; Q) of Foda, Quano and Kirillov is Q^{E₁+(κ−ℓ+1)/2}·X̃_κ(1, ℓ) for κ ≡ ℓ − 1 mod 2. I do not know whether (3.19) implies M29 or the other way round.
2. **What I expect, from memory, not checked:** the sums with m_ν = 0 are fermionic forms of the unitary minimal models of the type of Melzer and Berkovich (Foda and Welsh, read, have them as their Theorem 4.1 in other variables), so M29 would be the variant, in the sense of Berkovich and Paule, of Melzer's identities. If that is right, the statement is covered by the last paragraph of their paper as something their method can do, whether or not anyone wrote it down.
3. **For the all-k paper.** The collapse is to be presented as a lemma with our proof (v143, v146), with Berkovich and Paule cited for the mechanism and Garrett, Ismail and Stanton and Andrews, Knopfmacher and Paule for its origin, and without any claim that it is new. The theorems on the negative coefficients do not depend on who found the collapse.
4. **Still to read:** (Berkovich and Paule, arXiv:math/0104053: read later the same day, see §3b); Garrett, Ismail, Stanton, Adv. Appl. Math. 23 (1999) 274–299; Andrews, Knopfmacher, Paule, Adv. Appl. Math. 25 (2000) 2–11; Berkovich, McCoy, Schilling, Comm. Math. Phys. 191 (1998) 325–395.

## 3b. The second paper of Berkovich and Paule (added 23 Dec 2026, later)

**Literature (read: arXiv:math/0104053v2, the text of all 15 pages; pages 11 to 13 as page images).** It does for Warnaar's finitization, which by Lemma P366 is the one of H_n, what the first paper does for the other one. G^ν_{M,L}(s, b; q) is the generating function of the Gordon paths f_M = s, …, f_L = b (f_j ≥ 0, f_j + f_{j+1} ≤ ν) with the weight Σ_{M<j<L} j·f_j; Warnaar's theorem is G^ν_{0,L}(ν − s, ν − b) = Σ_n q^{N₁²+…+N_ν²+N_{s+1}+…+N_ν}Π_i [n_i + iL − 2(N₁+…+N_i) − α_{i,s} − α_{i,b}; n_i] with α_{i,s} = max(0, i − s) (their (2.20), (2.21), (3.3)). Then:

- (3.1), (3.2): **the sum of the heights is N₁ + … + N_ν**, so moving a path M steps to the left multiplies its weight by q^{−M(N₁+…+N_ν)}. This is Lemma P367.
- (4.6): Σ_n q^{N₁²+…+N_ν²+N_{s+1}+…+N_ν−M(N₁+…+N_ν)}Π_i [n_i + iL − 2(N₁+…+N_i) − α_{i,s} − α_{i,b}; n_i] = Σ_{s′=0}^{ν} G^ν_{0,M}(s′, ν − s; 1/q)·G^ν_{0,L−M}(s′, ν − b; q), by cutting the shifted path at 0. **Verified as read**: ν ≤ 3, 2 ≤ L ≤ 6, 0 ≤ M ≤ L, all s, b: 613 cases (check 9), the right side by a direct count of the paths.
- (4.9): the limit L → ∞, with Warnaar's bosonic polynomials at 1/q as coefficients. §5: a conjecture for a linear term −M₁N₁ − … − M_νN_ν, with the supernomial coefficients of Schilling and Warnaar, "the subject of our next paper".

*What it means here.* In the variable of this addendum, (4.2) says that Σ_P x^P·g(P; q) at x = q^{−M} is G_{−M,L−M}, and (4.6) evaluates it as a bilinear form for 0 ≤ M ≤ L. Corollary 138 is another formula for the same g(P; q), one P at a time, from the collapse. So there are now three bilinear formulas of the kind "one factor at 1/q" around the polynomials H_n: (3.19) of the first paper (the other finitization, linear term in N₁, characters of M(2, 2ν + 3)), (4.6) of the second (this finitization, linear term in the number of parts, the same characters in Warnaar's form), and Observation M29 (the part m_ν = 0 of the first, characters of M(k, k + 1)). The first two are theirs. I had not derived M29 from either when this section was written; §3c does it, from the method of the first.

*Still to read after this:* the "next paper" announced in their §5 (not identified); Garrett, Ismail, Stanton; Andrews, Knopfmacher, Paule; Bressoud, *In the land of OZ* (cited for the finite paths); Schilling and Warnaar, *Supernomial coefficients, polynomial identities and q-series*, Ramanujan J. 2 (1998).

## 3c. The experiment: the collapse from the three steps of Berkovich and Paule (added 23 Dec 2026, evening)

Question (end of §3b): can the collapse be derived from the formulas of Berkovich and Paule? Answer: **from their method, yes, in a few lines, once one knows which paths the terms of the rule are.** I did not need (4.6); the first variant is the right one, by Lemma P368.

**Bressoud's paths (literature (text layer): p. 2 of arXiv:math/0104053; a definition in words).** Steps NE, SE (only from a height > 0) and horizontal (only on the axis); a peak is a vertex after a NE step and before a SE step; the weight w(p) is the sum of the x-coordinates of the peaks; no peak higher than ν. Their (1.7), (1.10), (1.22): the summands of F̃_{s,ν}(L) of content n are the generating function of the paths from (0, ν − s) to (L, 0) with n_j peaks of relative height j; in general F̃_{s,b}(L) = C^ν_{0,L}(ν − s, ν − b), the paths from (0, ν − s) to (L, ν − b).

**Observation M112 (verified: ν = 1, 2, 3, all 0 ≤ s, b ≤ ν, L ≤ 7 (ν = 3: L ≤ 6), 216 cases; check 10).** (a) The summands of F̃_{s,b}(L) with m_ν = h add up to the generating function of the Bressoud paths from (0, ν − s) to (L, ν − b) with exactly h horizontal steps. (b) If s = ν or b = ν (one end on the axis), the summands with m_ν = h and N₁ = t add up to the generating function of those paths with h horizontal steps and t peaks (113 cases). With both ends above the axis (b) fails in the cases where a summand with n_ν = −1 occurs. *(Precision from stress round 26b, 24 Dec 2026: read as "fails only in such cases". Up to ν ≤ 4, L ≤ 14 it fails in 4 of 368 such pairs, all with a summand n_ν = −1; 166 cases with a non-zero summand n_ν = −1 still agree.)*

*Remark.* (b) for h summed is what their first step uses (moving a path M steps to the left multiplies the weight by q^{−MN₁}); (a) is plausible from the form of m_ν = L − 2(N₁ + … + N_ν) − …, since a path has as many NE as SE steps up to the difference of the end heights, and N₁ + … + N_ν should be the number of NE steps. I have not proved either; a proof would go through Bressoud's bijection (*In the land of OZ*, not read).

**Paths in a strip.** A Bressoud path without horizontal steps is a path with steps ±1 and heights in [0, ν], that is, in a strip of ν + 1 = k heights. Let D_{M,L}(a, b; q) be the sum of q^{w(p)} over these paths from (M, a) to (L, b). The three steps of Berkovich and Paule apply to them word for word, because a path without horizontal steps is cut at x = 0 into two such paths, and a peak at x = 0 has weight 0:

  D_{−M,L−M}(a, b; q) = Σ_{h=0}^{ν} D_{0,M}(h, a; 1/q)·D_{0,L−M}(h, b; q),  and the sum over the paths from (0, a) to (L, b) of q^{w(p)−M·(number of peaks)} is D_{−M,L−M}(a, b; q).

**Observation M113 (verified; checks 11, 12).** (a) For k = 2, 3, 4, ν = k − 1, L ≤ 7 and 0 ≤ h, a ≤ ν (232 cases): D_{0,L}(h, a; 1/Q) = Q^{−(L²−(a−h)²)/4}·X_L(a + 1, h + 1). (b) For k = 2, 3, 4, all ℓ and s, κ ≤ 6 (k = 4: ≤ 4; 345 cases, 169 non-zero), with c = s + κ:

  (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(c−ℓ+1)/2}·Σ_{h=0}^{ν} D_{0,κ}(h, 0; Q)·D_{0,s}(h, ℓ − 1; 1/Q).

*Where they come from.* (a) is the formula of Andrews, Baxter and Forrester (their Theorem 2.3.1, read) in the weight of the peaks; in the repository it is Lemma P120 of v146 after an exchange of weights. *Corrected 23 Dec 2026 (after the answer to reading request L1, `docs/literature-requests.md`, from the page images):* Lemma 2.1 of Foda and Welsh exchanges turning against straight vertices only (the two weights add up to L(L+1)/4); the passage to the weight of the peaks needs in addition one summation by parts, which is written out and checked there as line (B): w(p) = (L² + r − ρ)/4 − S(g)/2. Line (A) there, w(p) = N·n(g) − W(g)/2 − (N + 1 − ℓ)/4, turns Theorem 143 (a) of v146 into part (b). With (A) and (B) this section is a complete proof of M29 (a), but it starts from Theorem 143 (a): it is the argument of v146 in the language of Berkovich and Paule, not a second, independent proof (that would need Observation M112 from Bressoud's bijection). (b) is Lemma P368, Observation M112 for s = ν, h = 0 (the paths from (0, 0) to (c, ℓ − 1)), and the displayed identity with q = 1/Q, M = κ, L = c.

**The exponent comes out.** By (a) at Q and at 1/Q, D_{0,κ}(h, 0; Q) = Q^{(κ²−h²)/4}·X̃_κ(1, h + 1) and D_{0,s}(h, ℓ − 1; 1/Q) = Q^{−(s²−(ℓ−1−h)²)/4}·X_s(ℓ, h + 1). With ρ = h + 1 the exponents in (b) add up to

  s(s + 1)/2 − (s + κ − ℓ + 1)/2 + (κ² − h²)/4 − (s² − (ℓ − 1 − h)²)/4 = (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4 = E₁,

and D_{0,κ}(h, 0) vanishes unless h ≡ κ mod 2, which is the condition ρ ≡ κ + 1. So (a) and (b) together are Observation M29 (a) of v143.

*Remarks.*

1. **What this settles.** The collapse is: the terms of the rule are sums over paths in a strip (Bressoud's paths with m_ν = 0); a linear term in the exponent is a shift of the path; a shifted path is cut at 0; the left piece is read at 1/q. The first sentence is ours in this form (Theorem 143 (a) of v146, which is in Foda and Welsh in other variables); the other three are Berkovich and Paule, 2001; the evaluation of the pieces is Andrews, Baxter and Forrester, 1984. The proof of v146 (a contraction of the path for each index of summation, and the cut at the step s) is this argument.
2. **What is left of the question of novelty.** Only whether someone wrote down M29 or Corollary 138 as formulas. For the paper it does not matter: they are to be stated as consequences of the three sources.
3. **A shorter Section 5 for the all-k paper.** Present the collapse in this order: (i) the tuples of H_n are paths in a strip (our bijection, or Bressoud's with m_ν = 0, cited); (ii) shift, cut, reflect, citing Berkovich and Paule; (iii) the formula of Andrews, Baxter and Forrester. That is about two pages instead of the route through v143 and v146.
4. **Not done:** the same for the series of F₃ (b = 1) and Observation M29 (b); proofs of Observation M112.

## 4. Scripts

`psi_star/v271/check_v271.py` (own code from the definitions; 12 checks, all pass, a few seconds; log `run_log_check.txt`): 1 the dictionary term by term (431 tuples, k = 2, 3, 4, both b, n ≤ 3); 2 Lemma P367 (174 cases); 3 Corollary 138 (148 cases); 4 a control; 5 Warnaar's Theorem 6 as read (145 cases); 6, 7 (3.9) and (3.19) of Berkovich and Paule as read (200 and 604 cases); 8 Lemma P368 (345 cases); 9 (4.6) of the second paper of Berkovich and Paule as read (613 cases). 10 Observation M112 (216 and 113 cases); 11, 12 Observation M113 (232 and 345 cases).
