# Mock theta search: addendum v158 (three loose ends closed: the expansion of the reciprocal of a theta function proved as a formal identity, so the Hecke-type formula for the kernel coefficients no longer rests on a quoted formula; the series S of v154 as a sum of simple fractions, by a telescoping sum; and the kernel for k = 2 and k = 3 in closed form by the Jacobi triple product, which is Observation M36 (b))

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v157.md`. Task: the statements of v154, v156 and v157 that were quoted from memory or verified only.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v157/check_v157_158.py`, one script for v157 and v158, own code from the texts; nothing from `closed.py`). **Lemma P153** (i) for |m| ≤ 30 and (ii) coefficient by coefficient for |N| ≤ 12, below Q¹²⁰, with Jacobi's series against (Q)∞³. **Lemma P154** (i) exactly in rational arithmetic at Q = 1/3, 2/7, −3/5 for i ≤ 6, i ≤ n < i + 12; (ii) with (iii): σ_i from its definition equals (−1)ⁱQ^{−3i(i+1)/2}(𝒫_i/(Q)∞ − 1) for i ≤ 7, below Q¹²⁰; (iv) is v154 §6 Remark 4, checked pointwise in my check of v154. **Theorem 152**: the closed forms for k = 2 and k = 3 equal the kernel computed from its definition Σ_κ Y_κ(1, ρ)H_κ/(Q)_κ (every ρ, |d| ≤ 8, 43 cases, below Q¹⁴); χ₊, χ₋ and (−Q; Q)∞ are, normalised, characters of M(3, 4) in the form of Rocha-Caridi (below Q¹⁵). Corollary 31 then follows from Theorem 151 (ii), checked for k ≤ 7 with the kernel of Lemma P152. The proofs were read: P153 (i) in the three ranges of m, (ii) by the relation T_cQ^c = −Q⁻¹T_{c+1} and Σ_c T_cQ^{−c} = 0, and the count of M + 1 pairs for p₀; P154 (i) (the two coefficients of X), the induction in (iii), the partial fractions of (iv) (simple poles, both sides vanishing at 0 and ∞); Theorem 152 for k = 2 (only the term j = 0 of N at z^{ρ−1}, then the pentagonal number theorem) and for k = 3 (the triple product with q = s and the parities of c(c+1)/2). No gap. A slip of my own: my first Rocha-Caridi numerators paired r and s with the wrong one of p, p′.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 4 results read line by line and tested independently from definitions). `Lemma P153` ((i) `|m| ≤ 40`; (ii) `[w^N](Θ″·R) = (Q)∞³ δ_{N,0}` extended to `|N| ≤ 16` below **`Q²²⁰`**); **`Lemma P154`** ((i) **proved symbolically for ALL `(i, n)` in SymPy** via `(Q, X, I)`; (ii), (iii) extended to `i ≤ 9` below **`Q²²⁰`**; (iv) raw `S` vs simple fractions exact in `s` for `|N| ≤ 10`); `Theorem 152` (`k = 2, 3` closed forms below `Q⁸⁴` & Rocha-Caridi Ising `M(3, 4)` extended to **`Q¹⁵⁰`**); **`Corollary 31` verified directly for ALL 4 rows of `k = 3`** (including middle rows `r = 2, 3`, `a` and `b`, below `Q⁴⁰`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v154, v156, v157: s = Q^{1/2}; Θ″(z) = Σ_c (−1)^c Q^{c(c+1)/2}z^{2c}; N(z) = z⁻¹(ϑ_ρ(z) − ϑ_ρ(1/z)); 𝒳_{1,ρ} = Σ_d ξ_d z^d with Θ″·𝒳_{1,ρ} = N; the rings 𝓛, 𝒢 and (L1) of v156; h(m) of v157; S(z) = Σ_n (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}) and 𝒫_i = Σ_{|m|≤i} (−1)^m Q^{m(3m−1)/2} of v154. New here:

- w = z², and r_m for m ∈ ℤ: r_{−m} = h(m) for m ≥ 0 and r_m = h(−m) for m ≥ 1; R = Σ_m r_m w^m. So r_{−m} = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+nm} (m ≥ 0) and r_m = −Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+nm} (m ≥ 1).
- σ_i = Σ_{n≥i} t_i(n) with t_i(n) = (Q)_n·Q^{n+1}/((Q)_{n−i}(Q)_{n+i+1}), and w_i = (−1)ⁱQ^{i(i+1)/2}·σ_i.
- ϑ_±(z) = Σ_m (±1)^m Q^{m²/2}z^{2m}; χ₊ = ½((−s; Q)∞ + (s; Q)∞) and χ₋ = ((−s; Q)∞ − (s; Q)∞)/(2s), power series in Q with constant term 1.

---

## 0. Summary

1. **Lemma P153 (proved, given Jacobi's identity for (Q)∞³; §1).** Θ″·R = (Q)∞³ as formal series. This is the expansion (C) of v157 §3 in the form used there, so Lemma P152 of v157 (the kernel coefficients as double sums of Hecke type) now rests on results of the project and on Jacobi's identity.
2. **Lemma P154 (proved; §2).** The coefficient of z^N in S is s^{|N|}·Σ_{i≥0} w_i·Q^{i|N|} with w_i = Q^{−i(i+1)}·(𝒫_i/(Q)∞ − 1); that is, S(z) = Σ_i w_i·(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)). This is v154 §6 Remark 4, which was a derivation with Heine's transformation quoted from memory; the proof here is a telescoping sum.
3. **Theorem 152 (proved, given Lemma P135 of v151; for k = 2 also Theorem 150 of v156; §3).** The first row of the kernel in closed form:

       k = 2:   𝒳_{1,ρ}(z) = (1/(Q)∞)·Σ_n Q^{n²+(ρ−1)n}·z^{ρ−1+2n}   (ρ = 1, 2);
       k = 3:   𝒳_{1,1} = ((−s; Q)∞·ϑ₊ + (s; Q)∞·ϑ₋)/(2(Q)∞),   𝒳_{1,3} = ((−s; Q)∞·ϑ₊ − (s; Q)∞·ϑ₋)/(2s·(Q)∞),
                𝒳_{1,2} = ((−Q; Q)∞/(Q)∞)·Σ_m Q^{m(m+1)/2}·z^{2m+1}.

   So for k = 3 the coefficients are Q^{d²/8}χ₊/(Q)∞, Q^{(d²+4)/8}χ₋/(Q)∞ (ρ = 1; d ≡ 0, 2 mod 4), Q^{(d²−1)/8}(−Q; Q)∞/(Q)∞ (ρ = 2), Q^{d²/8}χ₋/(Q)∞, Q^{(d²−4)/8}χ₊/(Q)∞ (ρ = 3). χ₊, χ₋, (−Q; Q)∞ are the characters χ_{1,1}, χ_{1,3}, χ_{1,2} of the Ising model without their powers of Q (classical; verified below Q⁸⁰), so this is Observation M36 (b) of v151.
4. **Corollary 31 (proved, given Theorem 151 of v157 and Theorem 152; §3).** The homogeneous parts of k = 2 are single theta series over (Q)∞ (Theorems 112, 115 again), and those of k = 3, for all four rows, are the three Ising characters times theta series over (Q)∞.

What did not work is in §5.

---

## 1. The reciprocal of the theta function

**Lemma P153 (proved, given Jacobi's identity).** (i) For every integer m: Q^m·r_m + Q·r_{m−1} = Q^m.

(ii) For every integer N the coefficient of w^N in Θ″·R, that is Σ_c (−1)^c Q^{c(c+1)/2}·r_{N−c}, is (Q)∞³ for N = 0 and 0 otherwise.

*Proof.* (i) For m = −μ ≤ 0 the claim is h(μ) + Q^{μ+1}h(μ + 1) = 1, and Q^{μ+1}h(μ+1) = Σ_{n≥0} (−1)ⁿQ^{n(n+1)/2+(n+1)(μ+1)} = −Σ_{n′≥1} (−1)^{n′}Q^{n′(n′+1)/2+n′μ} = 1 − h(μ) (n′ = n + 1). For m = 1: r₁ = −Σ_{n≥1} (−1)ⁿQ^{n(n+1)/2} = 1 − r₀. For m ≥ 2: −Q·r_{m−1} = Q·Σ_{n≥1} (−1)ⁿQ^{n(n−1)/2+n(m−1)}; the term n = 1 is −Q^m, and the term n + 1 is −(−1)ⁿQ^{n(n−1)/2+(n+1)m}, the n-th term of Q^m·r_m.

(ii) All sums converge, since the orders of the r_m are ≥ 0 and the coefficients of Θ″ are Gaussian. Write T_c = (−1)^c Q^{c(c+1)/2} and p_N = Σ_c T_c·r_{N−c}. Then T_c·Q^c = −Q⁻¹·T_{c+1}, and by (i)

    Q^N·p_N = Σ_c (T_cQ^c)·(Q^{N−c}r_{N−c}) = −Q⁻¹·Σ_c T_{c+1}·(Q^{N−c} − Q·r_{N−c−1}) = −Q^N·Σ_c T_c·Q^{−c} + p_N.

Σ_c T_cQ^{−c} = Σ_c (−1)^c Q^{c(c−1)/2} = 0 (the terms c and 1 − c cancel). So (Q^N − 1)·p_N = 0, and p_N = 0 for N ≠ 0. For N = 0, with r_{−c} = h(c) for every c:

    p₀ = Σ_{c,n≥0} (−1)^{c+n}Q^{c(c+1)/2+n(n+1)/2+nc} − Σ_{c′,n≥1} (−1)^{c′+n}Q^{c′(c′−1)/2+n(n−1)/2+nc′}.

In the second sum put c′ = c + 1, n → n + 1: its exponent is c(c+1)/2 + n(n+1)/2 + nc + c + n + 1. Since c(c+1)/2 + n(n+1)/2 + nc = M(M+1)/2 with M = c + n, and there are M + 1 pairs with c + n = M,

    p₀ = Σ_{M≥0} (M + 1)(−1)^M Q^{M(M+1)/2}(1 − Q^{M+1}) = Σ_{M≥0} (−1)^M (2M + 1)·Q^{M(M+1)/2} = (Q)∞³

by Jacobi's identity (classical). ∎

With R(z) = Σ_m r_m z^{2m} this is Θ″·R = (Q)∞³, the form of (C) used in the proof of Lemma P152 of v157.

---

## 2. S as a sum of simple fractions

**Lemma P154 (proved).** (i) For i ≥ 0 and n ≥ i, with G_i(n) = (Q)_n·Q^{i+1}(1 + Q^{i+1})/((Q)_{n−i−1}(Q)_{n+i+1}) (G_i(i) = 0):

    t_i(n) + Q^{3i+3}·t_{i+1}(n) = G_i(n + 1) − G_i(n).

(ii) σ_i + Q^{3i+3}·σ_{i+1} = Q^{i+1}(1 + Q^{i+1})/(Q)∞, and σ₀ = 1/(Q)∞ − 1.

(iii) σ_i = (−1)ⁱQ^{−3i(i+1)/2}·(𝒫_i/(Q)∞ − 1), so w_i = Q^{−i(i+1)}·(𝒫_i/(Q)∞ − 1).

(iv) For every integer N the coefficient of z^N in S(z) is s^{|N|}·Σ_{i≥0} w_i·Q^{i|N|}.

*Proof.* (i) Both sides have the factor (Q)_n/((Q)_{n−i}(Q)_{n+i+2}). With X = Qⁿ the left side is this factor times XQ·((1 − XQ^{i+2}) + Q^{3i+3}(1 − XQ^{−i})) = XQ·(1 + Q^{3i+3} − X(Q^{i+2} + Q^{2i+3})), and the right side is the factor times γ·((1 − XQ) − (1 − XQ^{−i})(1 − XQ^{i+2})) with γ = Q^{i+1}(1 + Q^{i+1}), that is γ·X·(Q^{−i} + Q^{i+2} − Q − XQ²). The coefficients agree: γ·(Q^{−i} + Q^{i+2} − Q) = Q + Q^{3i+4} and γ·Q² = Q·(Q^{i+2} + Q^{2i+3}).

(ii) Sum (i) over n ≥ i (t_{i+1}(i) = 0): the left side is σ_i + Q^{3i+3}σ_{i+1}, the right side is lim_n G_i(n) = Q^{i+1}(1 + Q^{i+1})/(Q)∞. σ₀ = Σ_n Q^{n+1}/(Q)_{n+1} = 1/(Q)∞ − 1 (Euler).

(iii) By induction: 𝒫₀ = 1, and from (ii) σ_{i+1} = Q^{−3i−3}·(Q^{i+1}(1 + Q^{i+1})/(Q)∞ − σ_i) = (−1)^{i+1}Q^{−3(i+1)(i+2)/2}·( 𝒫_i/(Q)∞ − 1 + (−1)^{i+1}Q^{(i+1)(3i+2)/2}(1 + Q^{i+1})/(Q)∞ ), and 𝒫_{i+1} − 𝒫_i = (−1)^{i+1}(Q^{(i+1)(3i+2)/2} + Q^{(i+1)(3i+4)/2}).

(iv) For c_j = sQʲ, 0 ≤ j ≤ n, as rational functions of z:

    1/Π_j (1 − c_jz)(1 − c_j/z) = Σ_{i=0}^{n} A_{n,i}·( 1/(1 − c_iz) + 1/(1 − c_i/z) − 1 ),   A_{n,i} = (−1)ⁱQ^{i(i+1)/2}/((Q)_{n−i}(Q)_{n+i+1}).

(The poles z = 1/c_i and z = c_i are simple, A_{n,i} = 1/(Π_{j≠i} (1 − Q^{j−i})·Π_j (1 − Q^{i+j+1})) is the value of (1 − c_iz) times the left side at z = 1/c_i, the same at z = c_i by the symmetry, and both sides vanish at z = 0 and z = ∞; so the difference has no poles and vanishes at 0 and ∞, hence is 0.) Expanded in powers of s, 1/(1 − cz) + 1/(1 − c/z) − 1 = Σ_N c^{|N|}z^N. So the coefficient of z^N in S is s^{|N|}·Σ_n (Q)_nQ^{n+1}·Σ_{i≤n} A_{n,i}Q^{i|N|} = s^{|N|}·Σ_i (−1)ⁱQ^{i(i+1)/2}σ_i·Q^{i|N|}; the double sum converges absolutely (the order of a term is ≥ n + 1 + i(i+1)/2). ∎

---

## 3. The kernel for k = 2 and k = 3

**Theorem 152 (proved, given Lemma P135 of v151; for k = 2 also Theorem 150 of v156).** The formulas of §0 item 3.

*Proof.* k = 2. By Corollary 30 of v156 with 2(k − 1) = 2 and the parity, 𝒳_{1,ρ} = ξ_{ρ−1}·Σ_n Q^{n²+(ρ−1)n}z^{ρ−1+2n}. Compare the coefficients of z^{ρ−1} in Θ″·𝒳_{1,ρ} = N. On the right it is 1 (the term j = 0; the second family would need 6j = 2ρ). On the left it is ξ_{ρ−1}·Σ_c (−1)^c Q^{c(c+1)/2}·Q^{c²−(ρ−1)c}, and Σ_c (−1)^c Q^{c(3c+1)/2−(ρ−1)c} = (Q)∞ for ρ = 1 and for ρ = 2 (Euler's pentagonal number theorem, classical). So ξ_{ρ−1} = 1/(Q)∞.

k = 3. Let 𝒳° be the right side of the formula in question. It is a Gaussian series with coefficients in ℤ((s)) (for ρ = 1, 3: ϑ₋ is ϑ₊ with −s in place of s, so the two terms are g(s) ± g(−s) with g = (−s; Q)∞ϑ₊). By (L1) of v156 it is enough to show Θ″·𝒳° = N. The Jacobi triple product (classical) is used in the form Σ_c (−1)^c q^{c(c+1)/2}x^c = (q; q)∞(qx; q)∞(1/x; q)∞, with x = w = z².

ρ = 1, 3. ϑ₋ = (Q)∞(sw; Q)∞(s/w; Q)∞ and Θ″ = (Q)∞(Qw; Q)∞(1/w; Q)∞, so Θ″·ϑ₋ = (Q)∞²·(sw; s)∞(1/w; s)∞ = ((Q)∞²/(s; s)∞)·Σ_c (−1)^c s^{c(c+1)/2}w^c (the triple product with q = s), and (s; s)∞ = (s; Q)∞(Q)∞. Hence (s; Q)∞·Θ″ϑ₋/(Q)∞ = Σ_c (−1)^c s^{c(c+1)/2}w^c, and with −s in place of s: (−s; Q)∞·Θ″ϑ₊/(Q)∞ = Σ_c (−1)^c (−s)^{c(c+1)/2}w^c. So

    Θ″·𝒳°_{1,1} = Σ_{c: c(c+1)/2 even} (−1)^c s^{c(c+1)/2}w^c,        Θ″·𝒳°_{1,3} = −s⁻¹·Σ_{c: c(c+1)/2 odd} (−1)^c s^{c(c+1)/2}w^c.

c(c+1)/2 is even for c = 4j (the term Q^{4j²+j}z^{8j}) and for c = 4j − 1 (the term −Q^{4j²−j}z^{8j−2}); this is N for k = 3, ρ = 1, namely Σ_j Q^{4j²−j}(z^{−8j} − z^{8j−2}). It is odd for c = 4j + 1 (the term Q^{4j²+3j}z^{8j+2}) and for c = 4j + 2 (the term −Q^{4j²+5j+1}z^{8j+4}); this is N for ρ = 3, Σ_j Q^{4j²−3j}(z^{2−8j} − z^{8j−4}), after j → −j in the first sum and j → j + 1 in the second.

ρ = 2. Σ_m Q^{m(m+1)/2}w^m = (Q)∞(−Qw; Q)∞(−1/w; Q)∞, so Θ″ times it is (Q)∞²(Q²w²; Q²)∞(1/w²; Q²)∞ = ((Q)∞²/(Q²; Q²)∞)·Σ_c (−1)^c Q^{c(c+1)}w^{2c}, and (−Q; Q)∞(Q)∞ = (Q²; Q²)∞. Hence Θ″·𝒳°_{1,2} = Σ_c (−1)^c Q^{c²+c}z^{4c+1}, which is N for ρ = 2, Σ_j Q^{4j²−2j}(z^{1−8j} − z^{8j−3}) (c = −2j and c = 2j − 1).

The coefficients: ϑ_± has the coefficient (±1)^m Q^{m²/2} = (±1)^m Q^{d²/8} at z^d, d = 2m, so the coefficient of 𝒳_{1,1} is Q^{d²/8}·χ₊/(Q)∞ for even m and Q^{d²/8}·s·χ₋/(Q)∞ for odd m, and that of 𝒳_{1,3} is Q^{d²/8}·χ₋/(Q)∞ for even m and Q^{d²/8}·s⁻¹χ₊/(Q)∞ for odd m; for ρ = 2, m(m + 1)/2 = (d² − 1)/8 with d = 2m + 1. ∎

*Remarks.* 1. The identities N = Θ″·𝒳° for k = 2 are, read as product identities, forms of the quintuple product identity (from memory, not compared with a source); here they come out of Theorem 150 and the pentagonal number theorem. 2. χ₊ + s·χ₋ = (−s; Q)∞ = Π_{n≥0} (1 + Q^{n+1/2}) is the classical product for the sum of the two Ising characters with integer and half-integer weight, and (−Q; Q)∞ that for the third; in the script χ₊, χ₋, (−Q; Q)∞ are compared with the characters of M(3, 4) in the form of Rocha-Caridi below Q⁸⁰.

**Corollary 31 (proved, given Theorem 151 of v157 and Theorem 152).** (a) k = 2: 𝔑_{r,ρ}[a] = 𝔞_{r,ρ−1}/(Q)∞ and 𝔑_{r,ρ}[b] = 𝔟_{r,ρ−1}/(Q)∞ with the sums of single theta series 𝔞, 𝔟 of Theorem 151 (ii).

(b) k = 3: for every r ≥ 1, 𝔑_{r,ρ}[a] = Σ_{d₀=0}^{3} ξ_{d₀}·𝔞_{r,d₀} with ξ₀ = χ₊/(Q)∞, ξ₂ = Q·χ₋/(Q)∞ for ρ = 1; ξ₁ = (−Q; Q)∞/(Q)∞, ξ₃ = Q·ξ₁ for ρ = 2; ξ₀ = χ₋/(Q)∞, ξ₂ = χ₊/(Q)∞ for ρ = 3 (the other ξ_{d₀} vanish); the same for b. This covers the rows 2 and 3 of k = 3, which Theorem 130 of v135 does not.

*Proof.* Theorem 151 (ii) with the values of Theorem 152 (for ρ = 1: ξ₂ = Q^{4/8}·s·χ₋/(Q)∞). ∎

---

## 4. Numerics

`psi_star/v158/closed.py` (python-flint, exact; 8 seconds; `python3 closed.py 200`, 13 seconds, `run_log_200.txt`).

| Part | What | Range (second run) |
| --- | --- | --- |
| 1 | Lemma P153 (i); (ii) coefficient by coefficient; Jacobi's series | \|m\| ≤ 30 below Q⁸⁸ (Q¹⁶⁸); \|N\| ≤ 12 below Q¹²⁰ (Q²⁰⁰) |
| 2 | Lemma P154 (i) as rational functions; (iii) from the definition of σ_i; the partial fractions of (iv) | i ≤ 6, i ≤ n < i + 12; i ≤ 7 below Q¹²⁰ (Q²⁰⁰); n ≤ 4, N ≤ 5 below Q⁴⁰ |
| 3 | Theorem 152: the closed forms against the kernel computed by the division of v156; Θ″ times the closed form against N; the products against the characters of M(3, 4) | \|d\| ≤ 12 below Q⁷⁸; \|d\| ≤ 10 below Q⁵⁰; below Q⁸⁰ |

Lemma P154 (iv) itself was checked in v154 (part 8 of `moments.py`: the coefficients of S built from the definition, N ≤ 8).

---

## 5. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | For Lemma P153: the relation Q^m r_m = −Q·r_{m−1}, read off from the functional equation R(Qw) = −Qw·R(w) of the function. | For m ≥ 2 the two sides differ by Q^m. | The formal series R(Qw), obtained term by term, expands the term n = 0 in the other annulus; the correct relation has the right side Q^m, the coefficients of the two-sided geometric series Σ_m Q^m w^m. In the proof this extra term drops out because Σ_c T_cQ^{−c} = 0. |
   | (ii) | For Lemma P154: a proof of σ_i = Q^{i+1}·Σ_m (Q^{i+1}; Q)_m Q^{(i+1)m}/(Q)∞ (the step for which v154 quoted Heine's transformation) by expanding both sides with Euler's formulas. | The two sides become two different single sums, Σ_j (−1)ʲQ^{j(j+3)/2+2ij}(Q)_i/(Q)_{i+j+1} and Σ_l Q^{(i+1)l}/((Q)_l(1 − Q^{i+1+l})); their equality is Heine's transformation again. | The recurrence in i is proved directly instead, by the telescoping identity (i) of the lemma. |

2. **What is still quoted.** Jacobi's triple product and its consequences (Euler's pentagonal number theorem, Jacobi's identity for (Q)∞³), Euler's two formulas for 1/(x; Q)∞ and (x; Q)∞, the q-binomial theorem. Each is classical; none is proved inside the project.

---

## 6. Open

1. A check of this addendum by the second instance.
2. For k ≥ 4 the kernel has no product form of this kind that is known here; Lemma P152 of v157 gives its coefficients. Observation M38 of v157 (why (Q)∞² suffices for the homogeneous parts) is untouched.
3. No search of the literature was made; everything in this addendum is, from memory, classical in content (the reciprocal of a theta function, string functions of level 1 and 2). What it adds is that the statements used by the project are now proved for the formal series the project works with.

## Scripts

`psi_star/v158/closed.py` with `run_log.txt` and `run_log_200.txt`; `psi_star/v158/README.md`.
