# Mock theta search: addendum v196 (the window sums of the rule are q-hypergeometric series: one lemma and a variable x; a second proof of Observation M12 in five lines; σ and the unimodal series Σ qⁿ⁺¹(q)ₙ² as double sums; a single-index series for the double sum of k = 1; the rule of v101 for the second family F₂(k, ℓ), F₄(k, ℓ) of Bringmann, Lovejoy and Rolen gives the negative cone sums for k ≤ 4, with lattice values explicit in σ\*(Q²) and σ(−Q))

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v195.md`. Task: the other first-order cases of v195 §7 Remark 3, and the rule of v101 for F₂, F₄ (v101 §6 item 3).

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v196/check_v196.py`, own code from the text and from v101 §1 for the rule; nothing from `rule2.py`; exact series with python-flint; 80 seconds). The proofs were read: Lemma P208 (both sides of (i) reduced to the same single sum; the exchange in (ii)), Theorem 206 (a)–(c) with the two forms of σ, Lemma P209 and Corollary 57 (a)–(c). No gap. Numerically: Lemma P208 (i) for k ≤ 8 below Q³⁰⁰; Theorem 206 (a) and (b) at the 63 integers −31 ≤ x ≤ 31 below Q⁶⁰, which fixes every coefficient as a polynomial in x; Theorem 206 (c) in both forms below Q³⁰⁰; Lemma P209 (i) for −13 ≤ j ≤ 2, (ii) for −6 ≤ i ≤ 2 against A_i of v195 in base Q², (iii) (orders 2κ + 1, κ ≤ 6); Corollary 57 (a) for 𝒜₀, 𝒜₋₁ and all 𝒜_{−2κ}, 𝒜_{−2κ−1}, κ ≤ 6, against the definition; (b) in the tails form and as Ramanujan's identity; (c) against the cone sum below Q²⁰⁰. Observation M78: all twenty identities, with the rule of v101 §1 and V_j from the definition (not from Corollary 57), below Q²⁹⁵ (k = 1), Q¹⁴⁵ (k = 2), Q⁷⁵ (k = 3), Q⁴⁵ (k = 4), with 14 to 145 non-zero coefficients in each; three more values of n_{k−1} change nothing (k = 2, 3). All agree. A slip of my own: in the first run the case k = 1 of the rule went through the general formula for c_i, which gives c = −1 for F₄, and the only term was dropped; §4 sets c = m = 0 for k = 1, and with that it passes.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 206, Corollary 57, Lemmas P208–P209, and Observation M78. **Extensions:** Theorem 206 (a)–(b) verified **symbolically in `ℤ[x][[Q]]`** across all 74 powers of `x` below `Q^{75}`; Lemma P208 (i) (`k ≤ 12`, `Q^{300}`) and (ii) (adversarial sequence `c_m`, `Q^{180}`); Lemma P209 (i)–(iii) (`−20 ≤ j ≤ 4`, with (iii) attaining exact order `2κ + 1` for `1 ≤ κ ≤ 8`, sharper by 1 than `O(Q^{2κ})`); Corollary 57 (a)–(c) (`Q^{300}`); and **Observation M78 extended directly from `v101` tuples and `V_j` definitions to `k = 5`** (30 identities for `k = 1..5`, plus wrong-sign control).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **classical**, **literature**.

Notation of v195 and v101. Q is the variable; identities are in ℤ[[Q]], ℚ[[Q]] or, with a variable x, in ℤ[x][[Q]]. (y)_n = (y; Q)_n; [n; k] the Gaussian binomial coefficient in base Q. σ\*(Q) = −2Σ_{n≥0} Q^{n+1}(Q²; Q²)_n, C(Q) = −σ\*(Q)/2. σ(Q) := 1 + Σ_{n≥0} (−1)ⁿQ^{n+1}(Q)_n (classical: this is Σ Q^{n(n+1)/2}/(−Q)_n; a proof is in §2). h_n(x) = Σ_{k=0}^{n} [n; k]x^k, the Rogers–Szegő polynomial. 𝔇(Q²) = Σ Q^{2n}/(1 − Q^{2n}). Ω′(K) = Σ_{a=1}^{K} Q^{a(K+1−a)}, oriented for K < 0 (v195). 𝔐 = Σ_{a,b≥1} Q^{ab}(Q^{a+b})∞ and P₁ as in v92, v85. New here:

    𝒜_j = Σ_{N≥0} (Q^{2N+2}; Q²)∞·Ω′(2N + j),        V_j = ½·Q^{−j}·𝒜_j        (j ∈ ℤ).

For coprime p > p′ ≥ 1 and integers α, β, as in `docs/blr-components-theorems-v1.md` §0.2:

    𝒩⁻_{(α,β)} = Σ w·(−1)^{ν+n′}·Q^{(pY² − p′X² + p′α² − pβ²)/(8pp′)},   X = 2p·n′ + α,  Y = 2p′·ν + β,  (ν, n′) ∈ ℤ²,  |X| ≤ |Y|,

with w = 1 for |X| < |Y| and w = ½ for |X| = |Y|. Here always (p, p′) = (2k + 2, 2k + 1); the first family of v85 to v151 has (2k + 3, 2k + 1). F₂(k, ℓ; q) = Σ_{n≥0} (q²; q²)_n(−1)ⁿH_n(k, ℓ; 0; q) (Abel sum) and F₄(k, ℓ; q) = 2·Σ_{n≥1} (q²; q²)_{n−1}(−q)ⁿH_n(k, ℓ; 1; q), with H_n as in v101 §1; this F₄ is the definition that fits (1.6) and Proposition 3.2 of the paper, found by the second instance (`psi_star/literature/README.md`; the printed definition has a misprint).

---

## 0. Summary

1. **Lemma P208 (proved; §1).** For every k ≥ 0: Σ_{N>k} Q^{(k+1)N}(Q^{N+1})∞ = Q^{k(k+1)}·Σ_{n≥k} Q^{n+1}(Q)_n[n; k]. Hence for every sequence c₁, c₂, … (of numbers, or of Laurent monomials in Q and x for which both sides converge)

       Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} c_m·Q^{mN} = Σ_{n≥0} Q^{n+1}(Q)_n·Σ_{k=0}^{n} c_{k+1}·Q^{k(k+1)}·[n; k].

   The left side is the shape of every regularised sum of the rule of v101: a tail (Q^{N+1})∞ times one half of a window.
2. **Theorem 206 (proved; §2).**

       (a)   Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} x^{m−1}Q^{m(2N+1−m)/2} = Σ_{n≥0} Q^{n+1}·(Q)_n·(−xQ)_n,
       (b)   Σ_{N≥1} (Q^{N+1})∞·Σ_{a=1}^{N} x^{a−1}Q^{a(N+1−a)} = Σ_{n≥0} Q^{n+1}·(Q)_n·h_n(x),
       (c)   σ(Q) = Σ_{N≥0} (Q^{2N+2}; Q²)∞·w_N,   w₀ = 1,  w_N = (−1)^{N−1}Q^{N²}·Σ_{|j|<N} (−1)ʲQ^{−j²};   equivalently 𝒜₋₁ = −σ(−Q).

   (a) at x = 1 is Observation M12 of v101 (Theorem 205 (b) of v195), with a proof of five lines. (a) at x = −1: the same double sum with alternating signs is Σ Q^{n+1}(Q)_n², the series U(−1; Q) of the unimodal rank. (b) at x = 1: 𝔐 = Σ_{n≥0} Q^{n+1}(Q)_n·Σ_k [n; k].
3. **Corollary 57 (§3).** (a) (**proved**) All lattice values with j ≤ 0: 𝒜₀ = −σ\*(Q²), 𝒜₋₁ = −σ(−Q), and for κ ≥ 1

       𝒜_{−2κ} = −2·(−Q²; Q²)_{κ−1}·σ\*(Q²) − 2·Σ_{i=1}^{κ} (−Q^{2i}; Q²)_{κ−i},
       𝒜_{−2κ−1} = −(−Q; Q²)_κ·σ(−Q) − 2·Σ_{i=1}^{κ} (−Q^{2i+1}; Q²)_{κ−i}.

   (b) (**proved**; in the literature) Ramanujan's identity Σ_{n≥0} [(−Q)∞ − 1/(Q; Q²)_{n+1}] = (−Q)∞·(−½ + 𝔇(Q²)) + ½σ(Q), from (c) and the limit of Lemma P209. (c) (**proved, given Theorem 103 of v96**) P₁ = −½·Σ_{n≥0} Q^{n+1}(Q)_n·Σ_{k=0}^{n} [n; k].
4. **Lemma P209 (proved; §3).** 𝒜_j = (1 + Q^{−j−2})·𝒜_{j+2} − 2 for every integer j; 𝒜_{2i} is A_i of v195 in base Q²; 𝒜_{−2κ−1} = −2κ − 1 + 2𝔇(Q²) + O(Q^{2κ}).
5. **Observation M78 (verified here for k ≤ 4; proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151, for every k in v200, Corollary 63 there; §4).** For k = 1, 2, 3, 4, every 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ, with the cone sums of (p, p′) = (2k + 2, 2k + 1):

       rule(F₂(k, ℓ)) = −½·𝒩⁻_{(2k,β)},        rule(F₄(k, ℓ)) = +𝒩⁻_{(0,β)},

   where the rule is that of v101 with the lattice values V_j in place of u_j (formulas in §4). Twenty identities; exact below Q³⁰⁰ (k = 1), Q²⁰⁰ (k = 2), Q⁹⁰ (k = 3), Q⁶⁰ (k = 4). By Corollary 57 (a) each left side is 𝔞·σ\*(Q²) + 𝔟·σ(−Q) + 𝔠 with explicit multiple sums 𝔞, 𝔟, 𝔠 of Gaussian binomials. For k = 1 the two identities say that the cone sums of (4, 3) are σ\*(Q²) and σ(−Q) (checked here; proved in v200, Corollary 62 there). Proved for every k in v200 (Corollary 63 there).
6. **Not done.** A proof of M78 for k ≥ 2 (for the first family this took v144 to v151; for this family v198 to v200 prove it for every k: Theorem 208 of v198, Theorem 209 of v199, Theorem 211 and Corollary 63 of v200). A direct proof of Theorem 103 (found in v201, Theorem 213 there, by another route): (b) gives the double sum 𝔐 a single-index form, and the cone sum has the form of Corollary 24 of v148; the identity between the two is still Theorem 103.

What this changes. The regularised double sums of the rule are ordinary q-hypergeometric series; for σ\* this makes M12 a short computation and puts a variable into it. The second family of Bringmann, Lovejoy and Rolen behaves under the rule exactly as the first (observation), and there the lattice values are classical functions.

---

## 1. The lemma

**Lemma P208 (proved).** (i) For every integer k ≥ 0,

    Σ_{N>k} Q^{(k+1)N}·(Q^{N+1})∞ = Q^{k(k+1)}·Σ_{n≥k} Q^{n+1}·(Q)_n·[n; k].

(ii) If c₁, c₂, … are such that the terms c_mQ^{mN}, m ≤ N, have orders in Q tending to infinity with N, uniformly in m, then

    Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} c_m·Q^{mN} = Σ_{n≥0} Q^{n+1}·(Q)_n·Σ_{k=0}^{n} c_{k+1}·Q^{k(k+1)}·[n; k].

*Proof.* (i) Both sides equal Q^{(k+1)²}·Σ_{l≥0} (−1)^lQ^{l(l+1)/2+(k+1)l}/((Q)_l(1 − Q^{k+l+1})).

Left: by Euler, (Q^{N+1})∞ = Σ_l (−1)^lQ^{l(l+1)/2+Nl}/(Q)_l, and Σ_{N>k} Q^{N(k+1+l)} = Q^{(k+1)(k+1+l)}/(1 − Q^{k+1+l}).

Right: with n = k + i, (Q)_n = (Q)_k(Q^{k+1})_i and (Q^{k+1})_i = Σ_l (−1)^lQ^{l(l−1)/2+(k+1)l}[i; l] (the q-binomial theorem). Since [k + i; i][i; l] = [k + l; l][k + i; i − l] and Σ_{i′≥0} Q^{i′}[k + l + i′; i′] = 1/(Q)_{k+l+1},

    Σ_{i≥0} Qⁱ[k + i; i](Q^{k+1})_i = Σ_l (−1)^lQ^{l(l+1)/2+(k+1)l}·[k + l; l]/(Q)_{k+l+1} = (1/(Q)_k)·Σ_l (−1)^lQ^{l(l+1)/2+(k+1)l}/((Q)_l(1 − Q^{k+l+1})).

Multiply by Q^{k(k+1)}·Q^{k+1}·(Q)_k.

(ii) Exchange the sums on the left (m = k + 1, N > k), apply (i), and exchange again. ∎

## 2. Three applications

**Theorem 206 (proved).** (a), (b), (c) of §0.

*Proof.* (a) m(2N + 1 − m)/2 = mN − m(m − 1)/2. Lemma P208 (ii) with c_m = x^{m−1}Q^{−m(m−1)/2}: c_{k+1}Q^{k(k+1)} = x^kQ^{k(k+1)/2}, and Σ_k x^kQ^{k(k+1)/2}[n; k] = (−xQ)_n.

(b) a(N + 1 − a) = aN − a(a − 1). With c_a = x^{a−1}Q^{−a(a−1)}: c_{k+1}Q^{k(k+1)} = x^k, and Σ_k x^k[n; k] = h_n(x).

(c) Work in base p = Q². For N ≥ 1 the window is symmetric under a → 2N − a, so Ω′(2N − 1) = Σ_{a=1}^{2N−1} Q^{a(2N−a)} = 2·Σ_{a=1}^{N} Q^{−a²}p^{aN} − Q^{N²}; and Ω′(−1) = −1. Lemma P208 (ii) in base p with c_a = Q^{−a²}: c_{k+1}p^{k(k+1)} = Q^{k²−1}, and Σ_k Q^{k²}[n; k]_p = (−Q; Q²)_n. So

    𝒜₋₁ = −Σ_{N≥0} Q^{N²}(Q^{2N+2}; Q²)∞ + 2·Σ_{n≥0} Q^{2n+1}(Q²; Q²)_n(−Q; Q²)_n.

By Euler the first sum is (Q²; Q²)∞(−Q; Q²)∞. Replace Q by −Q: (Q²; Q²)_n(Q; Q²)_n = (Q)_{2n} and (Q²; Q²)∞(Q; Q²)∞ = (Q)∞, so −𝒜₋₁(−Q) = (Q)∞ + 2·Σ_{n≥0} Q^{2n+1}(Q)_{2n}. On the other hand Σ_{n≥0} Q^{n+1}(Q)_n = 1 − (Q)∞ (the sum telescopes), so σ(Q) = 1 + Σ_{n even} − Σ_{n odd} = 1 + 2Σ_{n even} Q^{n+1}(Q)_n − (1 − (Q)∞). Hence −𝒜₋₁(−Q) = σ(Q). The first form of (c) is this with (−1)^{a(2N−a)} = (−1)^a and a = N − j. ∎

*The two forms of σ (classical; proof for completeness).* Let S(z) = Σ_{n≥0} (−1)ⁿz^{n+1}(Q)_n. From (Q)_{n+1} = (Q)_n(1 − Q^{n+1}): (1 + z)S(z) = z + z·S(zQ). With a_j = Π_{m=1}^{j} (1 + Q^{−m}) = Q^{−j(j+1)/2}(−Q)_j and t_j = S(Q^{j+1})/a_j this is t_j = t_{j−1} − 1/a_j, and t_j → 0. So S(Q) = Σ_{l≥1} Q^{l(l+1)/2}/(−Q)_l.

*Remarks.* 1. **M12 again.** (a) at x = 1 is Theorem 205 (b) of v195. The proof here does not use the lattice, the limit or Lemmas P205, P206. What v195 has in addition is the form (a) there, the sum of tails; together the two proofs give Corollary 55 (a) of v195, the identity of the literature, a second time.

2. **x = −1.** Σ_{N≥1} (Q^{N+1})∞·Σ_{m=1}^{N} (−1)^{m−1}Q^{m(2N+1−m)/2} = Σ_{n≥0} Q^{n+1}(Q)_n². The left side is the rule of v101 applied to Σ_n (1/Q; 1/Q)_n, the series of Kontsevich and Zagier at 1/Q, with the first half of the window (the window is antisymmetric here, so the full window gives 0). The right side is U(−1; Q), which Bryson, Ono, Pitman and Rhoades identify with that series at roots of unity (literature, from memory). So the rule gives the known answer in a case that is not a Maass form.

3. **x = 0** is Σ_{N≥1} Q^N(Q^{N+1})∞ = 1 − (Q)∞ on both sides. **x = −1/Q** in (a): the right side is Q.

4. **(b) and Theorem 103.** With the weight x^{a−1} the double sum of k = 1 is Σ Q^{n+1}(Q)_n h_n(x), and h_n(x)/(Q)_n has the generating function 1/((y)∞(xy)∞), the same Rogers–Szegő (q-Hermite) polynomials that carry the lattice values on the cone side (Theorem 144 of v149). The cone side with the weight x^{a−1} is not the same function of x: the coefficient of x⁰ is the partial theta series Σ_{n≥1} Q^{n/2}θ_n = −Q² − Q⁴ − … against −Σ Q^{n+1}(Q)_n = (Q)∞ − 1 = −Q − Q² + …. So (b) does not prove Theorem 103 term by term.

## 3. The lattice values at all integers

For F₂ and F₄ the series at 1/Q are Σ_n Q^{jn}·Q^{−n(n+1)}(Q²; Q²)_n with every integer j: in base Q² the lattice of v195 and the lattice half way between. After Euler's expansion of (Q²; Q²)_n the exponent is (n + 1)(2N + j − n) − j, the window is 0 ≤ n ≤ 2N + j − 1, and one half of it, times Q^{−j}, is V_j as defined above.

**Lemma P209 (proved).** (i) 𝒜_j = (1 + Q^{−j−2})·𝒜_{j+2} − 2 for every integer j. (ii) 𝒜_{2i}(Q) = A_i(Q²) with A_i of v195. (iii) 𝒜_{−2κ−1} = −2κ − 1 + 2𝔇(Q²) + O(Q^{2κ}) for κ ≥ 1.

*Proof.* (i) Ω′(K + 2) = Q^{K+2}(Ω′(K) + 2) (Lemma P207 (i) of v195). So 𝒜_{j+2} = Q^{j+2}·Σ_N Q^{2N}(Q^{2N+2}; Q²)∞·(Ω′(2N + j) + 2), and Q^{2N}(Q^{2N+2}; Q²)∞ = (Q^{2N+2}; Q²)∞ − (Q^{2N}; Q²)∞; summation by parts as in Lemma P203 of v195 gives Q^{j+2}(2 + 𝒜_j − 𝒜_{j+2}). (ii) Ω′(2M) = Σ_{m=1}^{2M} Q^{m(2M+1−m)} is Ω(M) of v195 with Q² for Q. (iii) As Lemma P204 of v195. For N ≥ κ the terms are (Q^{2N+2}; Q²)∞Ω′(2M − 1) with M = N − κ; the term M = 0 is −(Q^{2κ+2}; Q²)∞ = −1 + O(Q^{2κ+2}). For N = κ − r, 1 ≤ r ≤ κ: Ω′(−2r − 1) = −2 − Ω′(2r − 1) (Lemma P207 (i) of v195). The sums Σ_{M≥1} Ω′(2M − 1) cancel, and −2Σ_{N<κ} (Q^{2N+2}; Q²)∞ = −2κ + 2𝔇(Q²) + O(Q^{2κ+2}); the error of the cancellation is O(Q^{2κ}). ∎

**Corollary 57.** (a), (b), (c) of §0.

*Proof.* (a) 𝒜₀ = A₀(Q²) = 2C(Q²) by Theorem 205 of v195; 𝒜₋₁ by Theorem 206 (c). Lemma P209 (i) at j = −2κ and at j = −2κ − 1: 𝒜_{−2κ} = (1 + Q^{2κ−2})𝒜_{2−2κ} − 2 and 𝒜_{−2κ−1} = (1 + Q^{2κ−1})𝒜_{1−2κ} − 2. With Π_κ = Π_{i=1}^{κ} (1 + Q^{2i−2}) = 2(−Q²; Q²)_{κ−1}, resp. Π_κ = (−Q; Q²)_κ: 𝒜/Π_κ decreases by 2/Π_κ at each step, and Π_κ/Π_i = (−Q^{2i}; Q²)_{κ−i}, resp. (−Q^{2i+1}; Q²)_{κ−i}.

(b) By (a), 𝒜₋₁ = 𝒜_{−2κ−1}/(−Q; Q²)_κ + 2Σ_{i=1}^{κ} 1/(−Q; Q²)_i. With Lemma P209 (iii) and κ → ∞, as in the proof of Theorem 205 (a) of v195:

    (−Q; Q²)∞·𝒜₋₁ = 2𝔇(Q²) − 1 + 2·Σ_{i≥1} [(−Q^{2i+1}; Q²)∞ − 1].

With 𝒜₋₁ = −σ(−Q), then Q → −Q, 1/(Q; Q²)∞ = (−Q)∞ and (Q^{2i+1}; Q²)∞/(Q; Q²)∞ = 1/(Q; Q²)_i: σ(Q) = (−Q)∞(1 − 2𝔇(Q²)) + 2·Σ_{i≥1} [(−Q)∞ − 1/(Q; Q²)_i]. (c) Theorem 206 (b) at x = 1 and P₁ = −𝔐/2. ∎

*Remarks.* 1. (b) is one of the two identities of Ramanujan that Andrews proved in 1986 (Lost Notebook V; quoted from memory, and checked here in that form). In v195 the limit along the lattice gave the identity of the literature for σ\*; here the lattice half way between gives the one for σ. In both cases the proof is: the regularised sum is a q-hypergeometric series by Lemma P208, and a sum of tails by the recurrence and the limit.

2. **z = −Q^j.** With the sign (−1)ⁿ and the first half of the window: at j = −1 the value is σ(Q) (this is (c)); at j = 0 it is 2U(−1; Q²) (Theorem 206 (a), x = −1, base Q²); at j = −2 it is 2, because the recurrence has the factor 1 − Q⁰ there. So the even chain with the sign is not fixed by its values at j < 0; it is not needed for F₂, F₄.

## 4. The rule for the second family

At q = 1/Q: (−1)ⁿ(q²; q²)_n = Q^{−n(n+1)}(Q²; Q²)_n and 2(−q)ⁿ(q²; q²)_{n−1} = −2·Q^{−n²}(Q²; Q²)_{n−1}. The other factors are those of v101 §1. So the rule is the one of v101 with

    Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}(Q²; Q²)_n := V_j,        Σ_{n≥1} Q^{jn}·Q^{−n²}(Q²; Q²)_{n−1} := Q^{j−1}·V_{j−1}:

    rule(F₂(k, ℓ)) = Σ_{0≤n₁≤…≤n_{k−1}} Q^{e₀}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j}·V_{j−c},
    rule(F₄(k, ℓ)) = −2·Σ Q^{e₀′}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2+(1−m)j+j−c−1}·V_{j−c−1},

with m = n_{k−1}, c = c_{k−1}, c_i = Σ_{r≤i} (2n_r + χ_r) − b·i (b = 0 for F₂, b = 1 for F₄; χ_r = 1 for r < ℓ and 0 otherwise; tuples with some c_i < 0 are left out), and e₀, e₀′ as in v101 §1. For k = 1: rule(F₂(1, 1)) = V₀ = −σ\*(Q²)/2 and rule(F₄(1, 1)) = −2Q⁻¹V₋₁ = −𝒜₋₁ = σ(−Q).

**Observation M78 (verified here for k ≤ 4; proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151, for every k in v200, Corollary 63 there).** For k = 1, 2, 3, 4, 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ, with (p, p′) = (2k + 2, 2k + 1):

    rule(F₂(k, ℓ)) = −½·𝒩⁻_{(2k,β)},        rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)}.

*What is known.* For k = 1: 2F₂(1, 1; q) = σ(q²) and F₄(1, 1; q) = −σ\*(−q) (the paper, (1.5), (1.6)), and the two identities say 𝒩⁻_{(2,1)} = σ\*(Q²) and 𝒩⁻_{(0,1)} = σ(−Q) for (p, p′) = (4, 3): the counterpart for the form 4Y² − 3X² of the theorem of Andrews, Dyson, Hickerson and Cohen for σ and σ\* (checked below Q³⁰⁰; proved in v200, Corollary 62 there; a change of coordinates from their form is not a single linear map, v199 §5). For k ≥ 2 the cone sums are the formula of the first family with p = 2k + 2 in place of 2k + 3; the pairs (α, β) = (2k, β) and (0, β) are the vectors a = (α/(2p), β/(2p′)) of the proof of Theorem 1.1 of the paper for F₂ and F₄ (checked by the second instance, `check_blr_full.py` part (e)). That 𝒩⁻ is the negative half of their Maass form is, for the first family, Lemma P74 of v95; for the second family it is Lemma P225 and Corollary 67 of v204 (there the quadratic form is twice that of the cone sums, so the halves are 𝒩^±(q²)).

*What it says.* By Corollary 57 (a) the lattice values are V_{−2κ} = −Q^{2κ}[(−Q²; Q²)_{κ−1}σ\*(Q²) + Σ_i (−Q^{2i}; Q²)_{κ−i}] and V_{−2κ−1} = −½Q^{2κ+1}[(−Q; Q²)_κσ(−Q) + 2Σ_i (−Q^{2i+1}; Q²)_{κ−i}]. So for k ≥ 2 the negative coefficients of the second family are, as an observation, multiple sums of Gaussian binomials times Ramanujan's two functions: 𝔞·σ\*(Q²) + 𝔟·σ(−Q) + 𝔠. For k = 2, ℓ = 1 (c = 2m): j − c even gives σ\*(Q²), odd gives σ(−Q), and both occur.

## 5. Numerics

`psi_star/v196/rule2.py`, about 20 seconds; exact integer and rational series.

| | statement | result |
|---|---|---|
| 0a | Lemma P208 (i), k ≤ 8 | exact below Q³⁰⁰ |
| 0b | Theorem 206 (a) at x = 1, −1, 2, −3 | exact below Q³⁰⁰ |
| 0c | Theorem 206 (b) at x = 1, −1, 2 | exact below Q¹²⁰ |
| 0d | 𝔐 = −2P₁ against the cone sum (Theorem 103) | exact below Q³⁰⁰ |
| 0e | σ(Q) = (Q)∞ + 2Σ Q^{2n+1}(Q)_{2n} | exact |
| 1, 4 | Lemma P209 (i) for −13 ≤ j ≤ 4 from the definition; (iii): orders 2κ + 1 for κ ≤ 6 | exact |
| 2, 3, 3′ | 𝒜₀ = −σ\*(Q²); Theorem 206 (c) in both forms | exact below Q³⁰⁰ |
| 5, 6 | Corollary 57 (b): the tails form, and Ramanujan's identity as quoted | exact |
| 6′ | the chain z = −Q^j at j = 0, −1, −2 | 2U(−1; Q²), σ(Q), 2 |
| 7 | Corollary 57 (a): values from the recurrence against the double sums, −13 ≤ j ≤ 0 | exact below Q²⁰⁰ |
| 8 | Observation M78: 20 identities | below Q³⁰⁰, Q²⁰⁰, Q⁹⁰, Q⁶⁰ for k = 1, 2, 3, 4; between 16 and 148 coefficients not zero in each |

In check 8 the lattice values come from Corollary 57 (a), the sums over n₁, …, n_{k−1} are cut where the lowest exponent passes the bound, and the script asserts that no tuple at the cut contributes.

## 6. Remarks

1. **Order of discovery.** The rule for F₄ needed the lattice half way between; its value at j = −1 came out as −σ(−Q) numerically; the alternating variant at j = 0 came out as 2U(−1; Q²); the two sums differ by a sign (−1)^{m−1}, a variable x in its place was tried, and the identity held for every x tested. Lemma P208 is the coefficient of x^k.
2. **Class.** Lemma P208 and Theorem 206 are identities of formal power series (class A in the sense of `lean/PLAN.md`); in (ii) of the lemma the exchange of sums needs the growth of the orders.
3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the rule for F₄ with the sign (−1)^{n−1} in the window (from Σ (q²; q²)_{n−1}qⁿ without the factor 2(−q)ⁿ) | k = 2, 3: series with growing coefficients (−½, −5/2, −4, −9, …), no cone sum | F₄ has (−q)ⁿ; with it no sign is left |
| the full window for a sum with alternating signs (z = −Q^{2i}) | the window is antisymmetric, the sum is 0; the three-term check of the recurrence fails for the other choice of half at negative windows | "one half of the window" means the first half; for symmetric windows it is the same |
| 𝒜₋₁ = −σ(−Q) by the step of Lemma P206 of v195, with S(z) = Σ (−1)ⁿz^{n+1}(Q)_n | S has one lattice in base Q; Euler's coefficients of base Q² times the factors a_{2k} are (−1)^kQ^{−k²}(−Q)_{2k}/(Q²; Q²)_k, not terms of a product | replaced by Lemma P208, which needs no partner series |
| Theorem 103 from Theorem 206 (b), coefficient by coefficient in x | coefficient of x⁰: −Q² − Q⁴ − … on the cone side, −Q − Q² + … on the other | the two sides agree at x = 1 only (as for the weight x^{a−b} in v195) |

## 7. Open

1. The check by the second instance.
2. A proof of Observation M78 for k ≥ 2 (proved for every k in v198 to v200: Corollary 63 of v200); the step "𝒩⁻ is the negative half" for the second family.
3. Theorem 103 directly: now the identity Σ_{a,b≥0} Q^{ab+n/2}θ_n = −Σ_{n≥0} Q^{n+1}(Q)_n h_n(1) (n = a + b + 1 on the left; Corollary 24 of v148 and Theorem 206 (b)).
4. Lemma P208 for the lattice values of k = 1 with j ≠ 0, and for the sums of the rule for k ≥ 2 (Corollary 27 of v151): whether they become single q-hypergeometric multiple sums. (Done in v197: yes for j ≥ 0, Theorem 207 there, with P₃ = ½ − ½Σ Q^{n+1}(Q)_n G_{n+1}; no for j < 0 and for the rule sums with a common window.)
5. Whether Theorem 206 (a), (b) are in the literature. Not searched.

## Scripts

`psi_star/v196/rule2.py` with `run_log.txt` (34 checks, about 20 seconds; exact arithmetic, no libraries); `psi_star/v196/README.md`.
