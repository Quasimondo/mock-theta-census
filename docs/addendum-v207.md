# Mock theta search: addendum v207 (Observation M83 of v206 is proved: the series at 1/q of Lovejoy's series of ℚ(√3) is the negative cone sum; the proof is Bailey's lemma with the Bailey pair of the seventh order mock theta function ℱ₀, and that pair is proved here from two telescoping identities)

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v206.md`. Task: a proof of Observation M83 of v206.

**Independent check** (Claude Opus, 10 Dec 2026, `psi_star/v207/check_v207.py`, own code (python-flint, exact integer polynomials and series); nothing from `sqrt3.py`; 3 seconds). The proofs of Lemma P231 (the shift of the index and the recurrences (G1)–(G3) in (A), the telescoping P_{j−1} = −R_j in (B), the induction for (D)), Lemma P232 (the inversion and V_n = W_n − x^{2n−1}W_{n−1}), Lemma P233 (the q-Gauss sums in (i), (iii) and the divisor count in (ii)), Theorem 217 (the bijection (a, b) ↦ ((3a + b)/2, (a + b)/2)) and Corollary 70 were read; no gap. Tested: **Lemma P231** (A), (B), (C) as polynomial identities for n ≤ 30 and (D) for n ≤ 31; **Lemma P232**, the closed forms of α_n of §0 against 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)x^{2n−2}U_{n−1} (n ≤ 30), and the Bailey pair from its definition, (x)_n/(x)_{2n} = Σ_r α_r/((x)_{n−r}(x)_{n+r}) for n ≤ 24 below x²⁰⁰ (not through the inversion formula); **Lemma P233** (i), (ii), and (iii) for this pair, below Q²⁰⁰; **Theorem 217**, N₃ against both forms, below Q²⁰⁰. **Corollary 70**: the reading of M₃ at q = 1/Q and M₃ = ½𝒩⁺ with Lovejoy's (2.16) are in my check of v206 (part 7). My slip: a sign written (−1)^{n+j+1} with negative exponents became a float in Python; replaced by a parity test.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently from definitions). `Lemma P231` exact polynomials extended to `n ≤ 45`/`46`; `Lemma P232` direct Bailey pair definition (no inversion) extended to `n ≤ 32` below `x³⁵⁰`; `Lemma P233` to `Q⁴⁰⁰` (+ adversarial synthetic Bailey pair to `Q²⁶⁰`); `Theorem 217` & `Corollary 70` below **`Q⁵⁰⁰`**, plus exact bijection check on all 10,000 pairs `1 ≤ a ≤ 200`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **literature** (read through a summarising page reader, not the PDF by eye: Andrews, *The fifth and seventh order mock theta functions*, Trans. Amer. Math. Soc. 293 (1986), where the extraction of the formulas was partly garbled; Bringmann and Kane, arXiv:0812.4397; Lovejoy, *Overpartitions and real quadratic fields*), **from memory**.

Notation. Q is the variable and p = Q², as in v206; N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q; Q)_{2n}, M₃(q) = Σ_{n≥1} (q²; q²)_{n−1}(−1)ⁿq^{n²+n}/(−q)_{2n} (Lovejoy). In §1 and §2, x is a formal variable, (a)_n = (a; x)_n, [N; M] is the Gaussian binomial in x (0 unless 0 ≤ M ≤ N), C(m, 2) = m(m − 1)/2, and

    U_n = Σ_{j=1}^{n} (−1)^{n−j}·x^{C(n−j,2)}·[n + j − 1; 2j − 1]·(x)_{j−1},        W_n = Σ_{j=0}^{n} (−1)^{n−j}·x^{C(n−j,2)}·[n + j; 2j]·(x)_j

(U₀ = 0, U₁ = 1, W₀ = 1). A Bailey pair relative to 1 (in base x) is a pair of sequences with β_n = Σ_{r=0}^{n} α_r/((x)_{n−r}(x)_{n+r}). Λ = Σ_{m≥1} (−1)^{m+1}Q^m/(1 − Q^m).

---

## 0. Summary

1. **Theorem 217 (proved; Observation M83 of v206; §4).**

       N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} − Σ_{a≥1} Σ_{|b| ≤ a−2, b ≡ a (2)} (−1)^a·Q^{(3a²−b²)/2}
             = ½·[ Σ_{|j| > 3|n|} + ½·Σ_{|j| = 3|n|, n ≠ 0} ] (−1)^{n+j+1}·Q^{j²−3n²}.

2. **Corollary 70 (proved, given Lovejoy's identity (2.16); §4).** M₃(q) = ½𝒩⁺(q) and, term by term, M₃ at q = 1/Q is −N₃(Q) = −½𝒩⁻(Q), for the two cones of the form 3n² − j². So Lovejoy's series of ℚ(√3) and Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n} are the two halves of one indefinite theta function, as σ and σ\* are.
3. **Lemma P232 (proved; it uses the inversion of Bailey pairs, which is classical; in the literature: Andrews 1986, Lemma 12; §2).** β_n = (x)_n/(x)_{2n} = 1/(x^{n+1})_n and

       α_{2k} = x^{3k²+k}·Σ_{|j|≤k} x^{−j²} − x^{3k²−k}·Σ_{|j|≤k−1} x^{−j²},        α_{2k+1} = −x^{3k²+4k+1}·Σ_{j=−k−1}^{k} x^{−j²−j} + x^{3k²+2k}·Σ_{j=−k}^{k−1} x^{−j²−j}

   are a Bailey pair relative to 1. This is the pair behind the seventh order mock theta function ℱ₀(q) = Σ q^{n²}/(q^{n+1})_n.
4. **Lemma P231 (proved; §1).** (A) W_n + xⁿU_n + x^{2n−2}U_{n−1} = 0 and (B) xⁿW_n + x^{2n}U_n + U_{n+1} = 2(−1)ⁿx^{n(n+1)/2}. Hence U_{n+1} − x^{3n−2}U_{n−1} = 2(−1)ⁿx^{n(n+1)/2}, and U_{2n} = −2x^{3n²−2n}Σ_{j=0}^{n−1} x^{−j²−j}, U_{2n+1} = x^{3n²+n}Σ_{|j|≤n} x^{−j²}. Each of (A), (B) is one use of the recurrences of the Gaussian binomials and one shift of the index.
5. **Lemma P233 (proved; §3).** For a Bailey pair relative to 1 in base Q² with α₀ = β₀ = 1: Σ_{n≥1} (Q; Q²)_n(Q²; Q²)_{n−1}Qⁿβ_n = Λ + Σ_{n≥1} Qⁿα_n/(1 − Q^{2n}). And Λ + 2Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ_{m≥1} (−1)^{m+1}Q^{m²}.

---

## 1. Lemma P231

The recurrences of the Gaussian binomials: (G1) [N; M] = [N − 1; M] + x^{N−M}[N − 1; M − 1]; (G2) [N; M] = x^M[N − 1; M] + [N − 1; M − 1]; and (G3) (1 − x^N)[N − 1; M − 1] = (1 − x^M)[N; M].

**Lemma P231 (proved).** (A) W_n + xⁿU_n + x^{2n−2}U_{n−1} = 0 for n ≥ 1. (B) xⁿW_n + x^{2n}U_n + U_{n+1} = 2(−1)ⁿx^{n(n+1)/2} for n ≥ 0. (C) U_{n+1} − x^{3n−2}U_{n−1} = 2(−1)ⁿx^{n(n+1)/2} for n ≥ 1. (D) For n ≥ 0: U_{2n} = −2x^{3n²−2n}·Σ_{j=0}^{n−1} x^{−j²−j} and U_{2n+1} = x^{3n²+n}·Σ_{|j|≤n} x^{−j²}.

*Proof.* Fix n and put ε_j = (−1)^{n−j}x^{C(n−j,2)}, so that ε_{j+1} = −x^{−(n−j−1)}ε_j. Shifting the index of summation by one in the definition of U:

    U_{n+1} = Σ_{j≥0} ε_j·[n + j + 1; 2j + 1]·(x)_j,    U_n = −Σ_{j≥0} ε_j·x^{−(n−j−1)}·[n + j; 2j + 1]·(x)_j,    U_{n−1} = Σ_{j≥0} ε_j·x^{−(2n−2j−3)}·[n + j − 1; 2j + 1]·(x)_j.

(A) The left side is Σ_j ε_j(x)_j·{[n + j; 2j] − x^{j+1}[n + j; 2j + 1] + x^{2j+1}[n + j − 1; 2j + 1]}. By (G2) for [n + j; 2j + 1] and (G1) for [n + j; 2j] the bracket is

    (1 − x^{j+1})·([n + j − 1; 2j] + x^{2j+1}[n + j − 1; 2j + 1]) + x^{n−j}[n + j − 1; 2j − 1] = (1 − x^{j+1})·[n + j; 2j + 1] + x^{n−j}[n + j − 1; 2j − 1]

((G2) again). So the left side is Σ_j ε_j(x)_{j+1}[n + j; 2j + 1] + Σ_j ε_j x^{n−j}(x)_j[n + j − 1; 2j − 1]. In the second sum the term j = 0 vanishes, and with j = i + 1 and ε_{i+1}x^{n−i−1} = −ε_i it is −Σ_i ε_i(x)_{i+1}[n + i; 2i + 1].

(B) The left side is Σ_j ε_j(x)_j·{xⁿ[n + j; 2j] − x^{n+j+1}[n + j; 2j + 1] + [n + j + 1; 2j + 1]}, and by (G1) for the last binomial the bracket is (1 − x^{n+j+1})[n + j; 2j + 1] + x^{n−j}(1 + x^j)[n + j; 2j]. Put P_j = ε_j(x)_j(1 − x^{n+j+1})[n + j; 2j + 1] and R_j = ε_j(x)_j x^{n−j}(1 + x^j)[n + j; 2j]. For j ≥ 1, by ε_{j−1} = −x^{n−j}ε_j, (G3) and (x)_{j−1}(1 − x^{2j}) = (x)_j(1 + x^j):

    P_{j−1} = −x^{n−j}ε_j·(x)_{j−1}·(1 − x^{2j})·[n + j; 2j] = −R_j.

P_n = 0, so Σ_{j≥0} (P_j + R_j) = R₀ = 2xⁿε₀ = 2(−1)ⁿx^{C(n,2)+n}.

(C) is (B) minus xⁿ times (A). (D) By induction from U₀ = 0, U₁ = 1 with (C): x^{6n−2}·x^{3(n−1)²+(n−1)} = x^{3n²+n} and 2x^{n(2n+1)} = x^{3n²+n}·2x^{−n²} for the odd case; x^{6n+1}·x^{3n²−2n} = x^{3(n+1)²−2(n+1)} and 2x^{(2n+1)(n+1)} = 2x^{3(n+1)²−2(n+1)}·x^{−n²−n} for the even case. ∎

---

## 2. Lemma P232: the Bailey pair

**The inversion (classical; Andrews).** β_n = Σ_{r=0}^{n} α_r/((x)_{n−r}(x)_{n+r}) for all n if and only if α₀ = β₀ and, for n ≥ 1, α_n = (1 − x^{2n})·Σ_{j=0}^{n} (−1)^{n−j}x^{C(n−j,2)}·(x)_{n+j−1}·β_j/(x)_{n−j}.

**Lemma P232 (proved; it uses the inversion of Bailey pairs, which is classical).** Let β_n = (x)_n/(x)_{2n}, α₀ = 1 and

    α_n = 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)·x^{2n−2}·U_{n−1}        (n ≥ 1).

Then (α_n, β_n) is a Bailey pair relative to 1. With Lemma P231 (D) the α_n are those of §0 item 3.

*Proof.* For β_j = (x)_j/(x)_{2j} the j-th term of the inversion is (−1)^{n−j}x^{C(n−j,2)}(x)_j times (1 − x^{2n})·[n + j; 2j]/(1 − x^{n+j}), and

    (1 − x^{2n})/(1 − x^{n+j}) = 1 + x^{n+j}(1 − x^{n−j})/(1 − x^{n+j}),        (1 − x^{n−j})[n + j; 2j]/(1 − x^{n+j}) = [n + j − 1; 2j].

So the inversion gives V_n = W_n + Σ_j (−1)^{n−j}x^{C(n−j,2)+n+j}[n + j − 1; 2j](x)_j, and since C(n − j, 2) + n + j = C(n − 1 − j, 2) + 2n − 1, the second sum is −x^{2n−1}W_{n−1}:

    V_n = W_n − x^{2n−1}·W_{n−1}        (n ≥ 1).

By (A), W_n = −xⁿU_n − x^{2n−2}U_{n−1} for n ≥ 1, and W₀ = 1. For n ≥ 2: V_n = −xⁿU_n − (1 − xⁿ)x^{2n−2}U_{n−1} + x^{4n−5}U_{n−2}, and (C) at n − 1, times −xⁿ, is −xⁿU_n + x^{4n−5}U_{n−2} = 2(−1)ⁿx^{n(n+1)/2}. For n = 1: V₁ = W₁ − x = −2x. So V_n = α_n.

The explicit forms: for n = 2k, x^{4k−2}U_{2k−1} = x^{3k²−k}S_{k−1} with S_k = Σ_{|j|≤k} x^{−j²}, and 2x^{k(2k+1)} = x^{3k²+k}(S_k − S_{k−1}); for n = 2k + 1, −x^{4k}U_{2k} = x^{3k²+2k}T_{k−1} with T_k = Σ_{j=−k−1}^{k} x^{−j²−j}, and 2x^{(2k+1)(k+1)} = x^{3k²+4k+1}(T_k − T_{k−1}). ∎

*Remark (literature).* In Andrews' paper the pair is Lemma 12 (the case of ℱ₀), with α_n in the form 2(−1)ⁿq^{n(n+1)/2} − (1 − qⁿ)q^{2n−2}U_{n−1} and with the same recurrence (C) for U_n; his proof also goes through relations between three polynomials U, V, W. I could read the statements only through a page reader in which the definitions were garbled, so the proof above was written independently; whether (A) and (B) are his two relations I cannot say. The pair of the function ℱ₁, β_n = 1/(xⁿ)_n with α_n = (1 − x^{2n})U_n, is the one used by Bringmann and Kane for their series f₈.

---

## 3. Lemma P233

**Lemma P233 (proved).** (i) Σ_{n≥1} (Q; p)_n·Qⁿ/((p; p)_n(1 − pⁿ)) = Λ. (ii) Λ + 2·Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ_{m≥1} (−1)^{m+1}Q^{m²}. (iii) Let (α_n, β_n) be a Bailey pair relative to 1 in base p whose members are power series in Q, with α₀ = β₀ = 1 and ord α_n → ∞. Then

    Σ_{n≥1} (Q; p)_n·(p; p)_{n−1}·Qⁿ·β_n = Λ + Σ_{n≥1} Qⁿ·α_n/(1 − Q^{2n}).

*Proof.* The q-Gauss sum in base p (classical): Σ_i (a; p)_i(b; p)_i(c/ab)ⁱ/((p; p)_i(c; p)_i) = (c/a; p)∞(c/b; p)∞/((c; p)∞(c/ab; p)∞).

(i) With a = Q, b = ρ, c = p: F(ρ) := Σ_{n≥0} (Q; p)_n(ρ; p)_n(Q/ρ)ⁿ/(p; p)_n² = (Q; p)∞(p/ρ; p)∞/((p; p)∞(Q/ρ; p)∞). Both sides are power series in Q whose coefficients are Laurent polynomials in ρ, and F(1) = 1. Coefficient by coefficient, (F(ρ) − 1)/(1 − ρ) at ρ = 1 is, on the left, Σ_{n≥1} (Q; p)_n(p; p)_{n−1}Qⁿ/(p; p)_n², which is the left side of (i); on the right it is −F′(1) = −Σ_{i≥0} [p^{i+1}/(1 − p^{i+1}) − Qp^i/(1 − Qp^i)] = Σ_{i≥0} [Q^{2i+1}/(1 − Q^{2i+1}) − Q^{2i+2}/(1 − Q^{2i+2})] = Λ.

(ii) The coefficient of Q^N in Λ is the number of odd divisors of N minus the number of even ones. Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ (−1)^d Q^{de} over the pairs d < e of the same parity. Take N = de. If N is odd, Λ has the coefficient τ(N), every pair has the sign −1, and twice their sum is −(τ(N) − [N is a square]). If N = 2u with u odd, Λ has the coefficient 0 and there are no pairs. If N = 2^s u with s ≥ 2 and u odd, Λ has (1 − s)τ(u), and the pairs are d = 2d′, e = 2e′ with d′e′ = N/4, d′ < e′, with the sign +1; twice their number is τ(N/4) − [N/4 is a square] = (s − 1)τ(u) − [N is a square]. So the sum is Σ_m (−1)^{m+1}Q^{m²}.

(iii) Insert β_n = Σ_r α_r/((p; p)_{n−r}(p; p)_{n+r}); the family over (n, r) has orders at least n + ord α_r, so the sums can be exchanged. The term r = 0 is (i). For r ≥ 1, with n = r + i,

    Σ_{n≥r} (Q; p)_n(p; p)_{n−1}Qⁿ/((p; p)_{n−r}(p; p)_{n+r}) = ((Q; p)_r(p; p)_{r−1}Q^r/(p; p)_{2r})·Σ_{i≥0} (Qp^r; p)_i(p^r; p)_iQⁱ/((p; p)_i(p^{2r+1}; p)_i),

and the last sum is a q-Gauss sum with a = Qp^r, b = p^r, c = p^{2r+1}, c/ab = Q: it is (Qp^r; p)∞(p^{r+1}; p)∞/((p^{2r+1}; p)∞(Q; p)∞) = (p^{r+1}; p)_r/(Q; p)_r. The product is Q^r/(1 − p^r). ∎

(iii) is the case ρ₁ = Q, ρ₂ → 1 of Bailey's lemma in base Q², written out so that only the q-Gauss sum is used.

---

## 4. Theorem 217

**Theorem 217 (proved).**

    N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} − Σ_{a≥1} Σ_{|b| ≤ a−2, b ≡ a (2)} (−1)^a·Q^{(3a²−b²)/2} = ½·[ Σ_{|j| > 3|n|} + ½·Σ_{|j| = 3|n|, n ≠ 0} ] (−1)^{n+j+1}·Q^{j²−3n²}.

*Proof.* Take the pair of Lemma P232 in base p. (Q; p)_n(p; p)_n = (Q; Q)_{2n} and (p; p)_{2n} = (Q; Q)_{2n}(−Q; Q)_{2n}, so (Q; p)_n(p; p)_{n−1}·β_n = (p; p)_{n−1}/(−Q; Q)_{2n}, and the left side of Lemma P233 (iii) is N₃(Q). ord α_n → ∞ by the explicit forms. On the right, α_n = 2(−1)ⁿQ^{n(n+1)} − (1 − Q^{2n})Q^{4n−4}U_{n−1}(p), so

    N₃(Q) = Λ + 2·Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) − Σ_{n≥2} Q^{5n−4}·U_{n−1}(Q²) = Σ_{m≥1} (−1)^{m+1}Q^{m²} − Σ_{n≥2} Q^{5n−4}·U_{n−1}(Q²)

by Lemma P233 (ii). By Lemma P231 (D): Q^{10k−4}U_{2k−1}(Q²) = Q^{6k²}·Σ_{|j|≤k−1} Q^{−2j²} and Q^{10k+1}U_{2k}(Q²) = −Q^{6k²+6k+1}·Σ_{j=−k}^{k−1} Q^{−2j²−2j}. With (a, b) = (2k, 2j), respectively (2k + 1, 2j + 1), both exponents are (3a² − b²)/2, the range is |b| ≤ a − 2 with b ≡ a (2), and the sign is (−1)^a. This is the first form.

For the second form, the pairs (a, b) and (a, −b) give the same term. The map (a, b) ↦ (c, n) = ((3a + b)/2, (a + b)/2) is a bijection from {a ≥ 1, −(a − 2) ≤ b ≤ 0, b ≡ a (2)} to {n ≥ 1, c ≥ 3n}, with inverse (a, b) = (c − n, 3n − c) (the condition |b| ≤ a − 2 is n ≥ 1), with b = 0 if and only if c = 3n, with c² − 3n² = (3a² − b²)/2 (multiplication of b + a√3 by (1 + √3)/2, of norm −1/2), and with (−1)^a = (−1)^{c+n}. So

    Σ_{a,b} (−1)^a Q^{(3a²−b²)/2} = Σ_{n≥1} [ Q^{6n²} + 2·Σ_{c>3n} (−1)^{c+n}Q^{c²−3n²} ].

In the cone sum of the statement the terms with n = 0 are Σ_{j≥1} (−1)^{j+1}Q^{j²}; the four points (±n, ±j) with n ≥ 1, j > 3n give together −2(−1)^{n+j}Q^{j²−3n²}; and the four points on the edge give −Q^{6n²}. ∎

**Corollary 70 (proved, given Lovejoy's identity (2.16), M₃(q) = Σ_{n≥1} Σ_{−n<j≤n} (−1)^{n+j+1}q^{3n²−j²}; literature, verified below q¹⁶⁰ in v206).** M₃(q) = ½·[Σ_{|j|<|n|} + ½Σ_{|j|=|n|, n≠0}] (−1)^{n+j+1}q^{3n²−j²}, and the series obtained from M₃ by q = 1/Q term by term is −N₃(Q) = −½·[Σ_{|j|>3|n|} + ½Σ_{|j|=3|n|, n≠0}] (−1)^{n+j+1}Q^{j²−3n²}.

*Proof.* The first statement is (2.16) with the edge j = n written with weight ½ (v206 §4). The second is Theorem 217 and the computation at the head of v206 §4. ∎

*Remarks.*

1. **The two halves use two different Bailey pairs.** Lovejoy obtains M₃ from a pair with β_n = 1/(−q)_{2n} in base q² (its β has the form 1/((bq)_n(cq)_n) of the pair of Andrews and Hickerson that Bringmann and Kane quote as their Theorem 3.4, with b = −1/q, c = −1; I did not compare the α). The other half N₃ comes from the pair of ℱ₀. The series at 1/q of a Bailey sum is in general outside the range where Bailey's lemma with the dual pair converges; the paper of Bringmann, Lovejoy and Rolen reports that no suitable pairs were found for the negative side of its families. Here a second pair exists.
2. **f₈ and N₃.** The series f₈ of Bringmann and Kane is Σ_{n≥1} (q²; q²)_{n−1}qⁿ/(−q)_{2n−1}, the companion of their f₇; N₃ has (−q)_{2n} in the denominator and is the companion of Lovejoy's M₃. f₈ comes from the pair of ℱ₁ and N₃ from the pair of ℱ₀, by the same case of Bailey's lemma.
3. **Whether Theorem 217 is in the literature.** Not searched. Given Andrews' pair it is a few lines, so it may well be known; the places to look are Lovejoy and Osburn, *Real quadratic double sums* (arXiv:1502.01109), Li, Ngo and Rhoades (arXiv:1311.3043), and Bringmann and Nazaroglu (arXiv:2205.02643).
4. **The rule.** For this series the rule of v101 is not needed, since the series at 1/q converges. The method of v206 (a lattice and a parameter) and the method here (a Bailey pair) are different; a common statement for the two-parameter family of v206 §1 Remark 3 is not known to me.

---

## 5. Numerics

`psi_star/v207/sqrt3.py`, 7 checks, under a second; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P231 (A), (B) as polynomial identities | n ≤ 30 |
| 2 | Lemma P231 (D), n ≤ 31; V_n = W_n − x^{2n−1}W_{n−1}, with V_n computed from the inversion formula | n ≤ 30 |
| 3 | Lemma P232: α_n = V_n; the pair itself, as Σ_r α_r[2n; n − r] = (x)_n | n ≤ 30 |
| 4, 5 | Lemma P233 (i), (ii) | exact below Q²⁰⁰ |
| 6 | N₃ = Λ + Σ Qⁿα_n(Q²)/(1 − Q^{2n}) | exact below Q²⁰⁰ |
| 7 | Theorem 217, both forms | exact below Q²⁰⁰ |

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| Bailey pairs relative to a negative a in base Q (a = −Q² with β_n = 1/(−Q)_{2n+2}; a = −1 with β_n = 1/(−Q)_{2n}), which is where N₃ sits as a Bailey sum in base Q | the α_n from the inversion are rational functions with denominators (Q − 1)ⁿ and no pattern | the right base is Q² with a = 1 |
| Lovejoy's pair for M₃, and its dual pair under q ↦ 1/q, in Bailey's lemma | the summand of N₃ has one Pochhammer symbol and the weight Qⁿ; the lemma would need (ρ₂)_n(1/ρ₂)ⁿ = 1 | N₃ is not a Bailey sum of that pair |
| the relation (a − b)(R(a, b) − r₀) = R(a, bp) − R(ap, b) for the two-parameter series of v206, r₀ = Q/((1 − aQ)(1 − bQ)) | it is true (by partial fractions), but it has three terms on a lattice of two dimensions; no line of the lattice is known on the cone side | not a route to the cone sum; recorded because the relation itself may be useful |
| the pair of the general theorem of Andrews and Hickerson (β_n = 1/((bq)_n(cq)_n)) | β_n = (x)_n/(x)_{2n} = 1/((x; x²)_n(−x; x)_n) has three factors in base x | not a case of it |
| the first version of the script | the check of the pair as rational functions in sympy did not finish in two minutes | rewritten with exact polynomials (Σ_r α_r[2n; n − r] = (x)_n); now under a second up to n = 30 |

---

## 6. Open

1. The check by the second instance.
2. A search of the literature for Theorem 217 (Remark 3).
3. The same for the other series of this kind: with the pair of ℱ₂ (relative to x, β_n = 1/(x^{n+1})_{n+1}) the same case of Bailey's lemma should give a third series. Tried in v208: it does not (the pair is relative to x, and the series that comes out is not lacunary); with one parameter at infinity the three pairs give three series for the ideals of ℚ(√5).
4. From v206: the second parameter; Lovejoy's multisums for other fields.

## Scripts

`psi_star/v207/sqrt3.py` with `run_log.txt` (7 checks, under a second); `psi_star/v207/README.md`.
