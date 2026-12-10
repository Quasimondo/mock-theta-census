# Mock theta search: addendum v206 (the companions of σ in ℚ(√2) and ℚ(√3): the rule of v101, applied to the series of Corson, Favero, Liesinger and Zubairy and to Lovejoy's series, gives their known companions; a one-parameter identity joins σ\* with them; for Lovejoy's series of ℚ(√3) the series at 1/q converges and is the negative cone sum, verified)

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v205.md`. Task: open item 4 of v195 ("the other first-order cases": the companions of σ in ℚ(√2) and ℚ(√3)).

**Independent check** (Claude Opus, 10 Dec 2026, `psi_star/v206/check_v206.py`, own code (python-flint, exact rationals); nothing from `quad.py`; 50 seconds). The proofs of Lemmas P227, P228, Theorem 216, Lemma P229, Lemma P230 and Corollary 69 were read; no gap. Tested below Q¹⁵⁰ (Lemma P230 below Q¹³⁸): **Lemma P227** for 1 ≤ l ≤ 12 with T₀ = −σ\*/2, and the recurrence (1 − Q^{2l})Φ_l = Φ_{l−1} − Q^l of the proof; **Theorem 216**, both forms of Φ(a), R(a) and the sum-of-tails form, at a = 0, 2, 1/3, −5/2, −7, −1, −Q, Q³ − 2; **Lemma P228** at the same a; **Lemma P229**; the oriented Ω(M) for M < 0 through Ω(M + 1) = Q^{M+1}(Ω(M) + 2), then **Lemma P230** (I), (II) for −8 ≤ j ≤ 8; **Corollary 69** (A₀, B₀, B₁, A₁) and the two sums of tails of item 5; the identities used from the literature: LL(q) = L(−q), Lovejoy's (2.11) and (2.16), W₁ = 𝒩⁺ and W₂ = 𝒩⁻ for 2r₁² − r₂²; **Observation M83**: the summand of M₃ at q = 1/Q (n ≤ 6, symbolic), N₃ = ½𝒩⁻ with weight ½ on the edge, M₃ = ½𝒩⁺. No slips.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 7 results read line by line and tested independently from definitions). `Lemma P227` extended to `1 ≤ l ≤ 20` below `Q²⁵⁰`; **`Lemma P228` and `Theorem 216` verified symbolically in `ℚ[a][[Q]]` through `a²⁰` below `Q⁸⁰`** (+ 6 specializations below `Q²⁰⁰`); `Lemma P229` & `Corollary 69` extended to `Q³⁰⁰`; `Lemma P230` extended to `−14 ≤ j ≤ 14` below `Q¹⁸⁰`; `Observation M83` extended to `Q⁴⁰⁰` (symbolic `q → 1/Q` to `n ≤ 10`).

Labels: **proved** (a complete argument is written here), **verified**, **literature** (read through a summarising page reader, not the PDF by eye: Lovejoy, *Overpartitions and real quadratic fields*, author's copy; Krauel, Rolen and Woodbury, arXiv:1512.04452v1, for the series of Corson, Favero, Liesinger and Zubairy and of Li, Ngo and Rhoades), **from memory**.

Notation. Q is the variable; identities are in ℤ[[Q]] or ℚ[[Q]]; (x)_n = (x; Q)_n unless a base is written; p = Q². From v195: Ω(M) = Σ_{m=1}^{2M} Q^{m(2M+1−m)/2} (oriented for M < 0), S_N = Σ_{d=1}^{N} Q^{(N+1−d)(2d−1)}, so Ω(N) = 2S_N for N ≥ 0 and S_{N+1} = Q^{N+1}(S_N + 1) (Lemma P202 there); σ\*(Q) = −2Σ_{n≥0} Q^{n+1}(Q²; Q²)_n. New here, for a formal parameter a:

    T_l = Σ_{N≥1} (Q^{N+1})∞·Q^{Nl}·S_N   (l ≥ 0),
    Φ(a) = Σ_{N≥1} ((Q^{N+1})∞/(aQ^N)∞)·S_N = ((Q)∞/(a)∞)·Σ_{c,d≥1} Q^{c(2d−1)}·(a)_{c+d−1}/(Q)_{c+d−1},
    R(a) = Σ_{n≥0} Q^{n+1}·(Q²; Q²)_n/(aQ; Q²)_{n+1}.

**The series of the literature.** In ℚ(√2):

    W₁(q) = Σ_{n≥0} (q)_n(−1)ⁿq^{n(n+1)/2}/(−q)_n,        W₂(q) = Σ_{n≥1} (−1; q²)_n(−q)ⁿ/(q; q²)_n        (Corson, Favero, Liesinger, Zubairy),
    LL(q) = Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2}/(−q)_n   (Lovejoy, (1.8)),        L(q) = Σ_{n≥1} (q²; q²)_{n−1}qⁿ/(−q²; q²)_n   (Li, Ngo, Rhoades),

and in ℚ(√3): M₃(q) = Σ_{n≥1} (q²; q²)_{n−1}(−1)ⁿq^{n²+n}/(−q)_{2n} (Lovejoy, (1.9)). W₁ and W₂ are the two halves of one Maass form, as σ and σ\* are, and L and LL are related by q ↦ 1/q (literature, as quoted by Krauel, Rolen and Woodbury). LL = Σ_{n≥1} Σ_{−n<j≤n} (−1)^{n+j+1}q^{2n²−j²} and M₃ = Σ_{n≥1} Σ_{−n<j≤n} (−1)^{n+j+1}q^{3n²−j²} (Lovejoy, (2.11), (2.16)).

**The lattice of ℚ(√2).** With τ_N = (Q^{N+1})∞/(−Q^{N+1})∞ and w_N = ((Q)∞/(−Q)∞)·(−1)_N/(Q)_N (so w₀ = τ₀, and w_N = 2τ_N/(1 + Q^N) for N ≥ 1):

    A_j = Σ_{N≥0} w_N·Ω(N + j),        B_j = Σ_{N≥0} τ_N·Ω(N + j)        (j ∈ ℤ).

---

## 0. Summary

1. **Theorem 216 (proved; §1).** As power series in a over ℚ[[Q]], and for every a in ℚ[[Q]]:

       Φ(a) = R(a) = −σ\*(Q)/(2·(a; Q²)∞) − Σ_{i≥0} a·Q^{2i+1}/((1 − aQ^{2i+1})·(a; Q²)_{i+1}).

   So ((Q)∞/(a)∞)·Σ_{c,d≥1} Q^{c(2d−1)}(a)_{c+d−1}/(Q)_{c+d−1} = Σ_{n≥0} Q^{n+1}(Q²; Q²)_n/(aQ; Q²)_{n+1}. At a = 0 this is Theorem 205 (b) of v195 (Observation M12 of v101), the double sum for σ\*. The proof adds to it one recurrence (Lemma P227: (1 + Q^l)T_l = T_{l−1} − Q^l(Q)_{l−1}) and a q-difference equation in a (Lemma P228: (1 − a)R(a) = R(aQ²) − aQ/(1 − aQ)).
2. **Lemma P229 (proved; §2).** W₂(Q) = −2R(−1). L(Q) = R(−Q) by definition.
3. **Lemma P230 (proved; §3).** B_j + B_{j+1} = A_j and A_{j+1} = Q^{j+1}(2 + B_j − B_{j+1}) for every integer j: the relations of the formal sums of W₁ and LL at 1/Q. Two values fix the whole lattice.
4. **Corollary 69 (proved; §3).** A₀ = −2W₂(Q) and B₀ = 2L(Q). In the language of v101: the rule (read the series at q = 1/Q, expand, keep half of the window of each inner sum) gives

       rule(W₁) = −W₂(Q),        rule(LL) = −L(Q).

   So in ℚ(√2) the rule reproduces the companions that the literature found by other means, and the two companions are the two starting values of one lattice. With W₁ = 𝒩⁺ and W₂ = 𝒩⁻ for the form 2r₁² − r₂² (verified below q¹⁶⁰; §3 Remark 2): rule(W₁) = −𝒩⁻, the pattern of the first family of Bringmann, Lovejoy and Rolen. L(Q) = LL(−Q) (verified; §3 Remark 3).
5. **Two sums of tails (proved; §1).** From item 1 at a = −Q and a = −1:

       L(Q)·(−Q; Q²)∞ = −σ\*(Q)/2 + Σ_{i≥0} Q^{2i+2}·(−Q^{2i+3}; Q²)∞/(1 + Q^{2i+2}),
       W₂(Q)·(−Q²; Q²)∞ = σ\*(Q)/2 − Σ_{i≥0} Q^{2i+1}·(−Q^{2i+2}; Q²)∞/(1 + Q^{2i+1}).

   They join series of ℚ(√2) with σ\* of ℚ(√6).
6. **Observation M83 (verified here below Q¹⁶⁰; proved in v207, Theorem 217 there; §4).** In ℚ(√3) no rule is needed: read at q = 1/Q term by term, Lovejoy's series M₃ is −N₃(Q) with N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}, a convergent series, and N₃ = ½𝒩⁻ for the form 3n² − j² (the cone |j| > 3|n| with weight ½ on its edge), while M₃ = ½𝒩⁺. Proved in v207.

---

## 1. Theorem 216

**Lemma P227 (proved).** For l ≥ 1: (1 + Q^l)·T_l = T_{l−1} − Q^l·(Q)_{l−1}. T₀ = −σ\*(Q)/2.

*Proof.* T₀ is Theorem 205 (b) of v195. (Q^{N+1})∞(1 − Q^N) = (Q^N)∞, so

    T_{l−1} − T_l − Q^lT_l = Σ_{N≥1} (Q^{N+1})∞·Q^{N(l−1)}(1 − Q^N − Q^{N+l})·S_N = Σ_{N≥1} (Q^N)∞Q^{N(l−1)}S_N − Σ_{N≥1} (Q^{N+1})∞Q^{Nl+l}S_N.

In the first sum put N = M + 1 and S_{M+1} = Q^{M+1}(S_M + 1): it is Σ_{M≥0} (Q^{M+1})∞Q^{(M+1)l}(S_M + 1). The part with S_M is the second sum (S₀ = 0). What is left is Q^l·Σ_{M≥0} Q^{Ml}(Q^{M+1})∞ = Q^l·(Q)∞·Σ_M Q^{Ml}/(Q)_M = Q^l·(Q)∞/(Q^l)∞ = Q^l·(Q)_{l−1}. ∎

**Lemma P228 (proved).** (1 − a)·R(a) = R(aQ²) − aQ/(1 − aQ).

*Proof.* Let ρ̂_n = (Q²; Q²)_n/(aQ; Q²)_{n+2} and X = Σ_n Q^{n+1}ρ̂_n, Y = Σ_n Q^{3n+4}ρ̂_n. Since (aQ³; Q²)_{n+1} = (aQ; Q²)_{n+2}/(1 − aQ): R(aQ²) = (1 − aQ)X. Since (aQ; Q²)_{n+2} = (aQ; Q²)_{n+1}(1 − aQ^{2n+3}): R(a) = X − aY. The terms of R(a) with index n + 1 are Q^{n+2}(1 − Q^{2n+2})ρ̂_n, so R(a) − Q/(1 − aQ) = QX − Y. Eliminate Y: R(a) = X − a(QX − R(a) + Q/(1 − aQ)), that is (1 − a)R(a) = (1 − aQ)X − aQ/(1 − aQ). ∎

**Theorem 216 (proved).** Φ(a) = R(a) = −σ\*(Q)/(2(a; Q²)∞) − Σ_{i≥0} aQ^{2i+1}/((1 − aQ^{2i+1})(a; Q²)_{i+1}), as power series in a over ℚ[[Q]] and for every a in ℚ[[Q]] (for the last form: a such that (a; Q²)∞ is invertible).

*Proof.* 1/(aQ^N)∞ = Σ_l a^lQ^{Nl}/(Q)_l (Euler), and the family over (N, l) has orders at least Nl + N, so Φ(a) = Σ_l Φ_l a^l with Φ_l = T_l/(Q)_l. By Lemma P227, (1 − Q^{2l})Φ_l = (1 + Q^l)T_l/(Q)_{l−1} = Φ_{l−1} − Q^l for l ≥ 1. Write R(a) = Σ_l ρ_l a^l; Lemma P228 and aQ/(1 − aQ) = Σ_{l≥1} Q^la^l give ρ_l − ρ_{l−1} = Q^{2l}ρ_l − Q^l, the same recurrence. And ρ₀ = R(0) = Σ Q^{n+1}(Q²; Q²)_n = T₀ = Φ₀. So Φ = R. Φ_l has order at least l + 1, so both sides converge for every a in ℚ[[Q]], and they are the values of the two series defined in the notation (the same summable families).

For the third form iterate Lemma P228: R(a) = R(aQ^{2I})/(a; Q²)_I − Σ_{i<I} aQ^{2i+1}/((1 − aQ^{2i+1})(a; Q²)_{i+1}), and R(aQ^{2I}) → R(0) = −σ\*(Q)/2. ∎

*The two sums of tails.* a = −Q: (−Q; Q²)_{i+1}·(−Q^{2i+3}; Q²)∞ = (−Q; Q²)∞. a = −1: (−1; Q²)_{i+1} = 2(−Q²; Q²)_i and (−1; Q²)∞ = 2(−Q²; Q²)∞; with W₂(Q) = −2R(−1) (Lemma P229) this is item 5 of §0.

*Remarks.*

1. **What the parameter is.** (Q^{N+1})∞/(aQ^N)∞ = ((Q)∞/(a)∞)·(a)_N/(Q)_N, and Σ_N (a)_N Q^{(n+1)N}/(Q)_N = (aQ^{n+1})∞/(Q^{n+1})∞. So (1 − a)Φ(a) is the rule of v101 applied to the divergent series Σ_n Q^{−n(n+1)/2}(Q)_n/(aQ)_n, which is Σ_n a^{−n}q^{n(n+1)/2}(q)_n/(q/a; q)_n read at q = 1/Q. a = −1 is W₁. At a = 0 the summand is Q^{−n(n+1)/2}(Q)_n, the lattice of σ of v195 at j = 0, with the value A₀/2 = −σ\*(Q)/2 there.
2. **Whether the theorem is known.** Not searched. At a = 0 the sum-of-tails form is in the literature (v195, Corollary 55). The two identities of item 5 have the shape of the sums of tails of Andrews, Jiménez-Urroz and Ono (from memory); I have not looked for them.
3. **A second parameter.** N₃ of §4 is Σ_n Q^{n+1}(Q²; Q²)_n/((aQ; Q²)_{n+1}(bQ; Q²)_{n+1}) at (a, b) = (−1, −Q), and R(a) is b = 0. So one family of single series contains the companions of ℚ(√6) (a = b = 0), of ℚ(√2) (b = 0, a = −1 or −Q) and of ℚ(√3). A double sum for b ≠ 0 was not looked for.

---

## 2. Lemma P229

**Lemma P229 (proved).** Σ_{n≥1} (−1; Q²)_n(−Q)ⁿ/(Q; Q²)_n = −2·Σ_{n≥0} Q^{n+1}(Q²; Q²)_n/(−Q; Q²)_{n+1}. That is, W₂(Q) = −2R(−1).

*Proof.* As for the two forms of σ in v196 §2. Let c_n = (−1; p)_n/(Q; p)_n and V°(z) = Σ_{n≥1} c_n zⁿ. From c_n(1 − Q^{2n−1}) = c_{n−1}(1 + Q^{2n−2}), summed over n ≥ 1 against zⁿ:

    (1 − z)·V°(z) = (Q⁻¹ + z)·V°(pz) + 2z.

At z_i = −Q^{2i+1}: (1 + Q^{2i+1})·V°(z_i) = Q⁻¹(1 − Q^{2i+2})·V°(z_{i+1}) − 2Q^{2i+1}. With π_i = Q^{−i}(p; p)_i/(−Q; p)_i this is π_iV°(z_i) = π_{i+1}V°(z_{i+1}) − 2Q^{i+1}(p; p)_i/(−Q; p)_{i+1}. V°(z_i) has order at least 2i + 1, so π_iV°(z_i) → 0, and V°(z₀) = −2Σ_i Q^{i+1}(p; p)_i/(−Q; p)_{i+1}. V°(−Q) is W₂(Q). ∎

---

## 3. The lattice, and Corollary 69

*Where the lattice comes from.* At q = 1/Q the summand of W₁ is Q^{−n(n+1)/2}·t_n with t_n = (Q)_n/(−Q)_n, and the summand of LL is −Q^{−n(n−1)/2}·(Q)_{n−1}/(−Q)_n. With a variable: s_j = Σ_{n≥0} Q^{jn−n(n+1)/2}t_n and s′_j = Σ_{n≥1} Q^{jn−n(n−1)/2}(Q)_{n−1}/(−Q)_n (formal). From (Q)_n = (Q)_{n−1}(1 − Qⁿ) and (−Q)_n = (−Q)_{n−1}(1 + Qⁿ):

    s′_j + s′_{j+1} = Q^j·s_j,        s′_{j−1} − s′_j = s_j − 1.

By the q-binomial series, t_n = ((Q)∞/(−Q)∞)·Σ_N (−1)_N Q^{(n+1)N}/(Q)_N and (Q)_{n−1}/(−Q)_n = ((Q)∞/(−Q)∞)·Σ_N (−Q)_N Q^{nN}/(Q)_N. The exponents of the inner sums over n are (n + 1)(2(N + j) − n)/2 − j and n(2(N + j) + 1 − n)/2, with the window Ω(N + j) of v195 in both cases. The rule of v101 keeps half of the window: s_j ↦ ½Q^{−j}A_j and s′_j ↦ ½B_j. Only the definitions of A_j and B_j are used below.

**Lemma P230 (proved).** For every integer j: (I) B_j + B_{j+1} = A_j; (II) A_{j+1} = Q^{j+1}·(2 + B_j − B_{j+1}).

*Proof.* τ_{N−1} = τ_N(1 − Q^N)/(1 + Q^N). (I) w_N − τ_N = τ_N(1 − Q^N)/(1 + Q^N) = τ_{N−1} for N ≥ 1, and w₀ = τ₀. So A_j − B_j = Σ_{N≥1} τ_{N−1}Ω(N + j) = B_{j+1}. (II) Q^N w_N = 2Q^Nτ_N/(1 + Q^N) = τ_N − τ_{N−1} for N ≥ 1. With Ω(M + 1) = Q^{M+1}(Ω(M) + 2) and X_N = Ω(N + j) + 2:

    A_{j+1} = Q^{j+1}·Σ_{N≥0} Q^N w_N X_N = Q^{j+1}·(τ₀X₀ + Σ_{N≥1} (τ_N − τ_{N−1})X_N),

and summation by parts as in Lemma P203 of v195 (τ_N → 1, X_N → 2) gives Q^{j+1}·(2 + Σ_N τ_N(X_N − X_{N+1})) = Q^{j+1}(2 + B_j − B_{j+1}). ∎

These are the two relations of the formal sums. Eliminating A: B_{j−1} = (1 + Q^{−j})B_j + Q^{−j}B_{j+1} − 2, a relation with three terms, so the lattice has two free constants.

**Corollary 69 (proved).** A₀ = −2W₂(Q) and B₀ = 2L(Q). Hence rule(W₁) = ½A₀ = −W₂(Q) and rule(LL) = −½B₀ = −L(Q), and every lattice value is a combination of W₂(Q), L(Q) and 1 with Laurent polynomials in Q as coefficients; for example B₁ = −2W₂ − 2L and A₁ = Q(2 + 2W₂ + 4L).

*Proof.* B₀ = 2Σ_{N≥1} τ_N S_N = 2Φ(−Q) = 2R(−Q) = 2L(Q) (Theorem 216; R(−Q) = Σ_n Q^{n+1}(Q²; Q²)_n/(−Q²; Q²)_{n+1} is L(Q)). For N ≥ 1, w_N = (Q^{N+1})∞(−1)_N/(−Q)∞ = 2(Q^{N+1})∞/(−Q^N)∞, so A₀ = 2Σ_{N≥1} w_N S_N = 4Φ(−1) = 4R(−1) = −2W₂(Q) (Theorem 216 and Lemma P229). The rest is Lemma P230. ∎

*Remarks.*

1. **What is from the literature and what is not.** That W₂ and L are the companions of W₁ and LL is from the literature. What is shown here is that the rule of v101, which was made for the series of Bringmann, Lovejoy and Rolen where no companion was known, gives exactly these companions in a second field; and that W₂ and L are neighbours on one lattice with a three-term relation, as the two double sums of the first family are (v102, Theorem 103 of v96).
2. **The cone sums (verified below q¹⁶⁰).** With the data of Krauel, Rolen and Woodbury for W₁ (A = diag(4, −2), a = (1/4, 0); the Hecke-type identities themselves are presumably in the paper of Corson, Favero, Liesinger and Zubairy, which was not read): W₁(q) = Σ_{|4n+1| > 4|ν|} (−1)^{n+ν}q^{2n²+n−ν²} and W₂(Q) = Σ_{|4n+1| < 2|ν|} (−1)^{n+ν}Q^{ν²−2n²−n}. So rule(W₁) = −𝒩⁻ while W₁ = 𝒩⁺.
3. **LL and L.** LL(q) = L(−q) (verified below q¹⁶⁰; in the literature as L(q⁻¹) = LL(q), in the reading of the page reader). So rule(LL)(Q) = −LL(−Q): the form of LL is its own companion up to the sign of the variable, in accordance with Lovejoy's remark that ℤ[√2] has a unit of norm −1.
4. **Second order.** v195 expected these cases to be of first order. They are not: the relation has three terms. What makes the proof short all the same is the parameter a: in a the relation is of first order (Lemma P228), and a = −1, −Q are two points of it.

---

## 4. ℚ(√3): Observation M83

At q = 1/Q: (q²; q²)_{n−1} = (−1)^{n−1}Q^{−n(n−1)}(Q²; Q²)_{n−1}, (−q)_{2n} = Q^{−n(2n+1)}(−Q)_{2n} and (−1)ⁿq^{n²+n} = (−1)ⁿQ^{−n²−n}. So the summand of M₃ becomes −Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}: the series at 1/Q converges, as for σ.

**Observation M83 (verified here below Q¹⁶⁰; proved in v207, Theorem 217 there).** With N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n} = Q − Q⁴ − Q⁶ + Q⁹ + 2Q¹³ − Q¹⁶ − …:

    N₃(Q) = ½·[ Σ_{|j| > 3|n|} + ½·Σ_{|j| = 3|n|, n ≠ 0} ] (−1)^{n+j+1}·Q^{j²−3n²}        ((n, j) ∈ ℤ²).

*What it says.* By Lovejoy's (2.16), M₃(q) = ½·[Σ_{|j| < |n|} + ½Σ_{|j| = |n|, n ≠ 0}] (−1)^{n+j+1}q^{3n²−j²} (the edge j = n carries −q^{2n²}). The two cones are those of Zwegers' function for the form 3n² − j², by the computation of Lemma P79 (i) of v99 with (p, p′) = (3, 1) (the positive cone |r₁| > |r₂|, the negative cone |3r₁| < |r₂|, weight ½ on the edges). So (M₃, M₃ at 1/q) = (½𝒩⁺, −½𝒩⁻), the pattern of σ and σ\*, and Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n} is a q-hypergeometric series for the other half of Lovejoy's form of ℚ(√3). Whether this companion is in the literature was not searched (Lovejoy's paper does not discuss q ↦ 1/q, in the reading of the page reader; Lovejoy and Osburn, *Real quadratic double sums*, have double sums for ℚ(√3)). The proof is in v207: Bailey's lemma in base Q² with the Bailey pair of the seventh order mock theta function ℱ₀.

---

## 5. Numerics

`psi_star/v206/quad.py`, 9 checks, 4 seconds; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P227, 1 ≤ l ≤ 10; T₀ = −σ\*/2 | exact below Q¹⁶⁰ |
| 2 | Theorem 216, three forms, a = 0, 2, 1/3, −5/2, −7 | exact fractions below Q⁴⁰ |
| 3 | Theorem 216, three forms, a = −1 and a = −Q | exact below Q¹⁶⁰ |
| 4 | Lemma P229 | exact below Q¹⁶⁰ |
| 5 | Lemma P230, −6 ≤ j ≤ 6 | exact below Q¹⁵⁰ |
| 6 | Corollary 69 | exact below Q¹⁶⁰ |
| 7 | LL(q) = L(−q); Lovejoy's (2.11); W₁ = 𝒩⁺, W₂ = 𝒩⁻ | exact below q¹⁶⁰ |
| 8 | Lovejoy's (2.16); Observation M83 | exact below Q¹⁶⁰ |

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| a proof of A₀ = −2W₂, B₀ = 2L through the lattice in j alone (the route of v195: recurrence and size at large κ) | the relation in j has three terms; the size at j → −∞ gives one linear condition (the two limits are tied by relation (I)), and B_j → 0 at j → +∞ a second one, B₀ = Σ_{i≥0} (−1)ⁱA_i; to use them the companions would be needed in closed form along the whole lattice, which I did not find | the lattice in j is of second order; the proof goes through the parameter a instead |
| Heine's transformations on Σ_{N≥m} Q^{mN}(−Q)_N/(Q)_N | they return the same Lambert-type double sum Σ_{m≥1,i≥0} (−1)ⁱ(−1)_iQ^{m(m+1)/2+(m+1)i}/((Q)_i(1 − Q^{m+i})) | no single series this way |
| the lattice values as values of the companion series with a variable, W₂(z) at z = −Q^{2i+1} | W₂(z) has a first-order equation in z ↦ Q²z, so its lattice contains W₂ alone; A₁ and B₁ contain both W₂ and L | the lattice in j is not the lattice of one companion |
| check 5 of the script in the first run | failed for j < 0 in the top coefficients | the lattice sums were cut at N < Q-order, which loses the terms with N + j small; the comparison is now below Q¹⁵⁰ |

---

## 6. Open

1. The check by the second instance.
2. A proof of Observation M83 (done in v207), and a search of the literature for N₃ and for Theorem 216 (both not searched).
3. The second parameter (Remark 3 of §1): a double sum whose single series is Σ Q^{n+1}(Q²; Q²)_n/((aQ; Q²)_{n+1}(bQ; Q²)_{n+1}).
4. Families: Lovejoy's Bailey pairs (*Bailey pairs and indefinite quadratic forms*, Theorems 1.2 to 1.5) give multisums for other fields, as the pairs of Bringmann, Lovejoy and Rolen do for ℚ(√((2k+1)(2k+3))). Whether the rule with the lattice of §3 gives their negative halves was not looked at.
5. The series f₅ to f₈ of Bringmann and Kane (ℚ(√2), ℚ(√3)), whose companions are known (Li, Ngo, Rhoades): not treated.

## Scripts

`psi_star/v206/quad.py` with `run_log.txt` (9 checks, 4 seconds); `psi_star/v206/README.md`.
