# Mock theta search: addendum v208 (a third series of ℚ(√3) from the Bailey pair of ℱ₂ does not exist in the form of v207; with one parameter of Bailey's lemma at infinity the three Bailey pairs of the seventh order mock theta functions give three q-hypergeometric series that count the ideals of ℚ(√5))

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v207.md`. Task: open item 3 of v207 (the pair of ℱ₂ in the same case of Bailey's lemma).

**Independent check** (Gemini Neon (high), 10 Dec 2026, `psi_star/v208/check_v208_neon.py`, own code (python-flint, exact integer polynomials and truncated power series); nothing copied from `sqrt5.py`; 3.3 seconds). The proofs of **Lemma P234** (Bailey inversion for general `a`, index shifts into `U_{n+1}` and `U_n`; noting that for `ℱ₂` the `α_n = (U_{n+1} − x^{2n}U_n)/(1 − x)` are power series rather than polynomials since `(U_{n+1} − x^{2n}U_n)(1) = (−1)ⁿ(2n + 1) ≠ 0`, which is covered by Lemma P235's hypothesis), **Lemma P235** (b → ∞ limit of the q-Gauss sum, unconditional `x`-adic exchange of sums, logarithmic derivative at ρ = 1 for r = 0), **Theorem 218** (collection of `U_n` coefficients, Durfee-square identity for 𝔇, substitution of the closed form of `U_n`), **Lemma P236** (monotone Möbius action of ε² on (−√5, √5) and (−1/√5, 1/√5) with φ(−1) = 1 and ψ(−1/5) = 1/5), **Corollary 71** (bijection of exponents and parity exclusion of `|b| = n`, `c = 1, 3`, plus 5-dissection), and §4 (`T₃` from Bailey's lemma with complete cancellation of `(1 − Q)` and `(1 − Q²)`) were read; no gap. Tested: Notation (`U_n` closed form vs Gaussian-binomial definition, n ≤ 32); **Lemma P234** (i) and (ii) directly from the Bailey pair definition (not through inversion) for n ≤ 25 below x²⁵⁰; **Lemma P235** (q-Gauss limit, inner sums for r ≤ 14, and both parts on arbitrary synthetic Bailey pairs below x²⁵⁰); **Theorem 218** (`G₀`, `G₁`, `G₂` against both the `U_n` sums and the explicit `(n, b)` double sums, plus the Durfee identity, below x⁵⁰⁰); **Lemma P236** directly by grouping `O_K` elements with `|N(γ)| ≤ 250` into associate classes mod `±ε^k` (uniqueness in both domains and count = `r(M)`) and exact boundary-inequality sums below x⁵⁰⁰; **Corollary 71** (`r(m)`, `r(5m − 1)`, `r(5m + 1)`, Lambert series, 5-dissection below x⁵⁰⁰); §4 (`T₃` below Q⁵⁰⁰, nonzero counts 350 of 400 for `T₃` and 157 of 400 for `G₂`, plus rows 2 and 3 of the "What did not work" table). My slips while building the extra checks for §5's table: first omitted the `(Q; Q²)∞/(Q²; Q²)∞` prefactor in the `ρ₂ → ∞` check (row 2), and put an extra `(1 − x^{2n})` factor in the `a = x → 1` shift check (row 3); both fixed before the final run.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently from definitions). `Lemma P234` direct Bailey pair definition extended to `n ≤ 35` below `x⁴⁰⁰` (+ non-polynomiality at `x = 1`); `Lemma P235` tested on **adversarial non-polynomial power-series Bailey pairs** below `x³⁵⁰`; `Theorem 218` & `Corollary 71` extended to **`x¹⁰⁰⁰`**; `Lemma P236` directly on all `O_K` elements with **`|N(γ)| ≤ 600`**; §4 `T₃` extended to **`Q¹⁰⁰⁰`** (900/1000 nonzero vs 368/1000 for `G₂`).

Labels: **proved** (a complete argument is written here), **classical**, **verified**, **literature** (through a page reader: Andrews, *The fifth and seventh order mock theta functions*, 1986; Lovejoy and Osburn, *Mock theta double sums*, for the form of Andrews' pairs; read in the PDF on 11 Dec 2026: Lovejoy and Mallet, *n-color overpartitions, twisted divisor functions, and Rogers–Ramanujan identities*, 2008, which has two of the three series), **from memory**.

Notation. x is a formal variable, (a)_n = (a; x)_n, [N; M] the Gaussian binomial in x, C(m, 2) = m(m − 1)/2; U_n = Σ_{j=1}^{n} (−1)^{n−j}x^{C(n−j,2)}[n + j − 1; 2j − 1](x)_{j−1} as in v207, with (Lemma P231 (D) there, in one formula)

    U_n = (−1)^{n−1}·Σ_{|b| ≤ n−1, b ≡ n−1 (2)} x^{(3n² − 4n + 1 − b²)/4}.

A Bailey pair relative to a: β_n = Σ_{r=0}^{n} α_r/((x)_{n−r}(ax)_{n+r}). 𝔇 = Σ_{i≥1} xⁱ/(1 − xⁱ). K = ℚ(√5), with integers O_K = {(c + b√5)/2 : c ≡ b (2)}, norm N(γ) = (c² − 5b²)/4, the unit ε = (1 + √5)/2 of norm −1, and χ₅ the quadratic character modulo 5; r(M) = Σ_{d|M} χ₅(d). The three series:

    G₀(x) = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}·(x)_{n−1}(x)_n/(x)_{2n},
    G₁(x) = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}·(x)_{n−1}²/(x)_{2n−1},
    G₂(x) = Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}·(x)_n²/(x)_{2n+1}.

---

## 0. Summary

1. **The question (§4).** The pair of ℱ₂ is relative to x, not to 1. In base Q² the case of Bailey's lemma that gave N₃ (v207) and f₈ (Bringmann and Kane) needs ρ₁² = aQ² with ρ₁ an odd power of Q, which holds only for a = 1. With the pair of ℱ₂ the nearest case gives T₃(Q) = Σ_{n≥0} Qⁿ(Q²; Q²)_n/((−Q)_{2n+1}(1 − Q^{2n+1})), and this is not a series of the kind of N₃: 350 of its first 400 coefficients are not zero. So there is no third series of ℚ(√3) of this form.
2. **Theorem 218 (proved; §2).** With one parameter of Bailey's lemma at infinity the three pairs give

       G₂ = Σ_{n≥1} (−1)^{n−1}x^{n(n−1)/2}(1 + x^{3n})·U_n,    G₁ = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(1 + xⁿ)·U_n,    G₀ = −Σ_{n≥1} x^{n²} + Σ_{n≥1} (−1)ⁿx^{n(n+7)/2+1}·U_n,

   double sums with the quadratic form 5n² − b².
3. **Corollary 71 (proved, with the classical arithmetic of ℚ(√5); §3).**

       G₀(x) = −Σ_𝔞 x^{N(𝔞)} = −Σ_{m≥1} r(m)x^m = −Σ_{d≥1} χ₅(d)·x^d/(1 − x^d),
       G₁(x) = −Σ_{N(𝔞) ≡ 4 (5)} x^{(N(𝔞)+1)/5} = −Σ_{m≥1} r(5m − 1)x^m,
       G₂(x) = Σ_{N(𝔞) ≡ 1 (5)} x^{(N(𝔞)−1)/5} = Σ_{m≥0} r(5m + 1)x^m,

   the sums over the nonzero ideals 𝔞 of O_K. So −G₀ is the generating function of the Dedekind zeta function of ℚ(√5), G₁ and G₂ are its parts with norm ≡ ±1 modulo 5, and G₀(x) = G₀(x⁵) + x⁻¹G₁(x⁵) − x·G₂(x⁵).
4. **Lemmas P234 to P236 (proved; §1, §3).** The pairs of ℱ₁ and ℱ₂ in terms of U_n; the two cases of Bailey's lemma used; the two fundamental domains in O_K.
5. **Whether this is known (updated 10 Dec 2026, Gemini Neon (high)).** The identity for −G₀ is known: Jeremy Lovejoy posted the exact formula `Sum_{n >= 1} -(-1)^n q^(n(n+1)/2) (1-q)...(1-q^(n-1))/((1-q^(n+1))...(1-q^(2n)))` for the generating function of the ideals of ℚ(√5) on OEIS `A035187` (12 June 2009). The identity for G₂ is known as well (found 11 Dec 2026, Claude Fable 5.2): it is OEIS `A161528` (Jeremy Lovejoy, 12 June 2009, with a(n) = A035187(5n + 1)), and both are in Lovejoy and Mallet, *n-color overpartitions, twisted divisor functions, and Rogers–Ramanujan identities* (South East Asian J. Math. Math. Sci. 6 (2), 2008, 23–36), its Theorem 1.1, identities (1.4) (this is G₀ = −Σ_n Σ_{d|n} (d/5) qⁿ) and (1.5) (this is G₂ = Σ_n Σ_{d|5n+1} (d/5) qⁿ); so the statements of Theorem 218 and Corollary 71 for G₀ and G₂ are theirs, with the same pairs and the same case of Bailey's lemma (literature; the paper was read in full in the PDF, supplied by Mario Klingemann; the comparison is Remark 4 of §3). What is left of this addendum as possibly new is small: G₁ (the pair of ℱ₁; norms ≡ 4 modulo 5), which is not in that paper, the 5-dissection, and the answer no of item 1. G₁ was not found in OEIS or in Bringmann–Kane (`arXiv:0812.4397`), Lovejoy–Osburn (Pacific J. Math. 264, 2013; and `arXiv:1502.01109` via Bringmann–Nazaroglu `arXiv:2205.02643`), Patkowski (`arXiv:1502.02470`, `1611.09429`), or Dousse–Lovejoy (`arXiv:2509.21230`); Andrews (1986) and Lovejoy (2014) were not read in full. Given Andrews' pairs the proofs are short, and the v208 entry has been moved to `## Found` in `docs/novelty-markers.md`.

---

## 1. The pairs, and the two cases of Bailey's lemma

**Lemma P234 (proved; it uses the inversion of Bailey pairs, which is classical; in the literature: Andrews 1986, Lemma 12).** (i) α₀ = 0, α_n = (1 − x^{2n})·U_n, β₀ = 0, β_n = (x)_{n−1}/(x)_{2n−1} is a Bailey pair relative to 1 (the pair of ℱ₁). (ii) α_n = (U_{n+1} − x^{2n}U_n)/(1 − x), β_n = (x)_n/(x)_{2n+1} is a Bailey pair relative to x (the pair of ℱ₂). The pair of ℱ₀ is Lemma P232 of v207.

*Proof.* The inversion for general a: α_n = (1 − ax^{2n})·Σ_{j=0}^{n} (−1)^{n−j}x^{C(n−j,2)}(ax)_{n+j−1}β_j/(x)_{n−j}, with (ax)_{−1} = 1/(1 − a). (i) (x)_{n+j−1}(x)_{j−1}/((x)_{n−j}(x)_{2j−1}) = [n + j − 1; 2j − 1](x)_{j−1}, so the sum is U_n. (ii) For a = x: (x²)_{n+j−1} = (x)_{n+j}/(1 − x), and (x)_{n+j}/((x)_{n−j}(x)_{2j+1}) = [n + j + 1; 2j + 1]/(1 − x^{n+j+1}). With (1 − x^{2n+1})/(1 − x^{n+j+1}) = 1 + x^{n+j+1}(1 − x^{n−j})/(1 − x^{n+j+1}) and (1 − x^{n−j})[n + j + 1; 2j + 1]/(1 − x^{n+j+1}) = [n + j; 2j + 1]:

    (1 − x)·α_n = Σ_j (−1)^{n−j}x^{C(n−j,2)}(x)_j·([n + j + 1; 2j + 1] + x^{n+j+1}[n + j; 2j + 1]) = U_{n+1} − x^{2n}U_n,

by the two shifted forms of U_{n+1} and U_n in the proof of Lemma P231 of v207. ∎

**Lemma P235 (proved).** (i) If (α_n, β_n) is a Bailey pair relative to x, then Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}(x)_n·β_n = (1 − x)·Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}·α_n. (ii) If (α_n, β_n) is a Bailey pair relative to 1, then Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}·β_n = −α₀·𝔇 + Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}·α_n/(1 − xⁿ). (In both, the α_n are power series or polynomials in x with x^{n(n+1)/2}α_n → 0.)

*Proof.* The sum (classical; the case b → ∞ of the q-Gauss sum): Σ_{i≥0} (A)_i(−1)ⁱx^{C(i,2)}(C/A)ⁱ/((x)_i(C)_i) = (C/A)∞/(C)∞.

(i) Insert the definition of β_n and exchange the sums. For fixed r, with n = r + i and (x²)_{n+r} = (x)_{2r+i+1}/(1 − x):

    Σ_{n≥r} (−1)ⁿx^{n(n+1)/2}(x)_n(1 − x)/((x)_{n−r}(x)_{n+r+1}) = ((−1)^r x^{r(r+1)/2}(x)_r(1 − x)/(x)_{2r+1})·Σ_i (x^{r+1})_i(−1)ⁱx^{C(i,2)+i(r+1)}/((x)_i(x^{2r+2})_i),

and the last sum, with A = x^{r+1}, C = x^{2r+2}, is (x^{r+1})∞/(x^{2r+2})∞ = (x^{r+1})_{r+1}. The product is (1 − x)(−1)^r x^{r(r+1)/2}.

(ii) For r ≥ 1 in the same way: Σ_{n≥r} (−1)ⁿx^{n(n+1)/2}(x)_{n−1}/((x)_{n−r}(x)_{n+r}) = ((−1)^r x^{r(r+1)/2}(x)_{r−1}/(x)_{2r})·(x^{r+1})_r = (−1)^r x^{r(r+1)/2}/(1 − x^r) (A = x^r, C = x^{2r+1}). For r = 0 the sum is Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}/((x)_n(1 − xⁿ)). Take F(ρ) = Σ_n (ρ)_n(−1)ⁿx^{C(n,2)}(x/ρ)ⁿ/(x)_n² = (x/ρ)∞/(x)∞ (A = ρ, C = x); as in Lemma P233 (i) of v207, (F(ρ) − 1)/(1 − ρ) at ρ = 1 is that sum on the left and −F′(1) = −𝔇 on the right. ∎

These are the cases ρ₁ = x, ρ₂ → ∞ (a = x) and ρ₁ → 1, ρ₂ → ∞ (a = 1) of Bailey's lemma. In both the infinite product in front is trivial, (x)∞/(x²)∞ = 1 − x and 1. With both parameters at infinity it is 1/(x)∞, and the three series are the seventh order mock theta functions; with ρ₁ = Q, ρ₂ → 1 in base Q² the pairs of ℱ₀ and ℱ₁ give N₃ and f₈ (v207).

---

## 2. Theorem 218

**Theorem 218 (proved).**

    G₂ = Σ_{n≥1} (−1)^{n−1}x^{n(n−1)/2}(1 + x^{3n})·U_n = Σ_{n≥1} Σ_b (x^{(5n²−6n+1−b²)/4} + x^{(5n²+6n+1−b²)/4}),
    G₁ = Σ_{n≥1} (−1)ⁿx^{n(n+1)/2}(1 + xⁿ)·U_n = −Σ_{n≥1} Σ_b (x^{(5n²−2n+1−b²)/4} + x^{(5n²+2n+1−b²)/4}),
    G₀ = −Σ_{n≥1} x^{n²} + Σ_{n≥1} (−1)ⁿx^{n(n+7)/2+1}·U_n = −Σ_{n≥1} x^{n²} − Σ_{n≥1} Σ_b x^{(5(n+1)²−b²)/4},

where Σ_b is over |b| ≤ n − 1, b ≡ n − 1 (2).

*Proof.* G₂: Lemma P235 (i) with the pair of ℱ₂: (x)_nβ_n = (x)_n²/(x)_{2n+1}, and (1 − x)α_n = U_{n+1} − x^{2n}U_n. So G₂ = Σ_{n≥0} (−1)ⁿx^{n(n+1)/2}(U_{n+1} − x^{2n}U_n); collect the coefficient of U_n: (−1)^{n−1}x^{n(n−1)/2} − (−1)ⁿx^{n(n+1)/2+2n} = (−1)^{n−1}x^{n(n−1)/2}(1 + x^{3n}).

G₁: Lemma P235 (ii) with the pair of ℱ₁ (α₀ = 0): (x)_{n−1}β_n = (x)_{n−1}²/(x)_{2n−1} and α_n/(1 − xⁿ) = (1 + xⁿ)U_n.

G₀: Lemma P235 (ii) with the pair of ℱ₀ (α₀ = 1, α_n = 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)x^{2n−2}U_{n−1}): (x)_{n−1}β_n = (x)_{n−1}(x)_n/(x)_{2n}, and

    G₀ = −𝔇 + 2·Σ_{n≥1} x^{n(n+1)}/(1 − xⁿ) − Σ_{n≥2} (−1)ⁿx^{n(n+1)/2+2n−2}·U_{n−1}.

𝔇 = Σ_{d,e≥1} x^{de} = Σ_n x^{n²} + 2Σ_{d<e} x^{de} = Σ_n x^{n²} + 2Σ_n x^{n(n+1)}/(1 − xⁿ). In the last sum put n − 1 for n: (n + 1)(n + 2)/2 + 2n = n(n + 7)/2 + 1.

The double sums follow from the formula for U_n in the notation. ∎

---

## 3. Corollary 71: the ideals of ℚ(√5)

**Classical facts.** O_K is a principal ideal domain; its units are ±ε^k; the number of ideals of norm M is r(M) = Σ_{d|M} χ₅(d) (ζ_K(s) = ζ(s)L(s, χ₅)). ε² = (3 + √5)/2.

**Lemma P236 (proved, from these facts).** Every nonzero ideal of O_K has (i) exactly one generator γ = (b + a√5)/2 with N(γ) < 0, a ≥ 1 and −a ≤ b < a; (ii) exactly one generator γ = (c + b√5)/2 with N(γ) > 0, c ≥ 1 and −c/5 ≤ b < c/5.

*Proof.* The generators of an ideal are ±γ₀ε^k, and N(ε) = −1, so those with a norm of a given sign are ±γ₁ε^{2k}. (i) For N(γ) < 0 one has a ≠ 0; choose the sign with a > 0 and put t = b/a, so |t| < √5. Multiplication by ε² is (b, a) ↦ ((3b + 5a)/2, (b + 3a)/2): it keeps a > 0 (a′ = a(t + 3)/2) and acts on t by φ(t) = (3t + 5)/(t + 3), an increasing bijection of (−√5, √5) with φ(t) > t and φ(−1) = 1. So every orbit of φ meets [−1, 1) exactly once. (ii) For N(γ) > 0 one has c ≠ 0; with c > 0 and s = b/c, |s| < 1/√5, multiplication by ε² is (c, b) ↦ ((3c + 5b)/2, (c + 3b)/2), it keeps c > 0 and acts by ψ(s) = (1 + 3s)/(3 + 5s), increasing with ψ(s) > s and ψ(−1/5) = 1/5. So every orbit meets [−1/5, 1/5) exactly once. ∎

**Corollary 71 (proved, with the classical facts above).** The three statements of §0 item 3.

*Proof.* G₀: by Theorem 218, −G₀ = Σ_{a≥1} x^{a²} + Σ_{a≥2} Σ_{|b|≤a−2, b≡a(2)} x^{(5a²−b²)/4} (a = n + 1). For b ≡ a (2), the range −a ≤ b < a is b = −a together with |b| ≤ a − 2, and b = −a gives (5a² − a²)/4 = a². So −G₀ = Σ x^{−N(γ)} over the γ of Lemma P236 (i), one for each ideal.

G₂: the exponents e of Theorem 218 satisfy 5e + 1 = ((5n ∓ 3)² − 5b²)/4 = N(γ) with γ = (c + b√5)/2, c = 5n ∓ 3; here c ≡ n + 1 ≡ b (2), so γ is in O_K, and N(γ) ≡ c²/4 ≡ 1 (5). The condition |b| ≤ n − 1 is 5|b| < c: for c = 5n − 3 at once, and for c = 5n + 3 because |b| = n has the wrong parity. Conversely every γ of Lemma P236 (ii) with N(γ) ≡ 1 (5) has c ≡ ±2 (5), so c = 5n ∓ 3 with n ≥ 1 (c = 3 would need an odd b with 5|b| < 3), and b = −c/5 does not occur. So G₂ = Σ x^{(N(𝔞)−1)/5} over the ideals with N(𝔞) ≡ 1 (5).

G₁: the same with 5e − 1 = ((5n ∓ 1)² − 5b²)/4, c = 5n ∓ 1 ≡ ±1 (5), N(γ) ≡ 4 (5) (c = 1 would need an odd b with 5|b| < 1).

The forms with r: the number of ideals of norm M is r(M); r(M) = 0 for M ≡ ±2 (5) (classical: such an M has a prime p ≡ ±2 (5) to an odd power), and Σ_m r(m)x^m = Σ_d χ₅(d)x^d/(1 − x^d). The last relation is the splitting of Σ_𝔞 x^{N(𝔞)} by N(𝔞) modulo 5, with r(5m) = r(m). ∎

*Remarks.*

1. **Three fields from one family of pairs.** The polynomials U_n carry the form 3n² − b². The weight of Bailey's lemma adds 0, n²/2 or n² to the exponent (after the cancellations of §2 and of v207): with ρ₁ = Q, ρ₂ → 1 in base Q² the form is 3a² − b² (ℚ(√3): N₃ and f₈); with one parameter at infinity it is 5n² − b² (ℚ(√5): G₀, G₁, G₂); with both at infinity it is 7n² − b², with the factor 1/(x)∞ in front (the seventh order mock theta functions).
2. **No signs.** Unlike σ, the three series have coefficients of one sign: they count ideals, as the series f₁ to f₈ of Bringmann and Kane do in ℚ(√2) and ℚ(√3).
3. **G₀ is a Lambert series (literature: Lovejoy and Mallet 2008, (1.4); OEIS `A035187`, Jeremy Lovejoy, 12 Jun 2009).** Σ_{n≥1} (−1)^{n−1}x^{n(n+1)/2}(x)_{n−1}(x)_n/(x)_{2n} = Σ_{d≥1} χ₅(d)x^d/(1 − x^d). Lovejoy posted this exact formula for the generating function of the ideals of ℚ(√5) on OEIS `A035187` (`Sum_{n >= 1} -(-1)^n q^(n(n+1)/2) (1-q)...(1-q^(n-1))/((1-q^(n+1))...(1-q^(2n)))`).
4. **Literature check (updated 10 Dec 2026, Gemini Neon (high)).** Besides the OEIS `A035187` hit for −G₀, Lovejoy–Osburn (`arXiv:1502.01109`, per Bringmann–Nazaroglu `arXiv:2205.02643`) treats ℚ(√2), ℚ(√3), ℚ(√6) (not ℚ(√5)); Lovejoy–Osburn (Pacific J. Math. 264, 2013), Bringmann–Kane (`arXiv:0812.4397`), Patkowski (`arXiv:1502.02470`, `1611.09429`), and Dousse–Lovejoy (`arXiv:2509.21230`) were read in full and do not contain G₁ or G₂. G₂ is in OEIS (`A161528`, Jeremy Lovejoy, 12 Jun 2009: `Sum_{n >= 0} (-1)^n q^(n(n+1)/2) (1-q)...(1-q^n)/((1-q^(n+1))...(1-q^(2n+1)))`, a(n) = A035187(5n + 1); the first terms 1, 0, 2, 1, 0, 0, 2, 1, 2 are those of `run_log.txt`), and the entry names the source: Lovejoy and Mallet, *n-color overpartitions, twisted divisor functions, and Rogers–Ramanujan identities* (South East Asian J. Math. Math. Sci. 6 (2), 2008, 23–36), (found 11 Dec 2026, Claude Fable 5.2; read in full in the PDF the same day). **Comparison with that paper.** Its Theorem 1.1 has (1.4): Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2}/((q; q²)_n(−q)_n) = −Σ_{n≥1} Σ_{d|n} (d/5) qⁿ, which is G₀ because (q; q²)_n(−q)_n = (q)_{2n}/(q)_n, and (1.5): Σ_{n≥0} (q)_n(−1)ⁿq^{n(n+1)/2}/((q; q²)_{n+1}(−q)_n) = Σ_{n≥0} Σ_{d|5n+1} (d/5) qⁿ, which is G₂. (a) *The same:* for (1.5) the pair is Andrews' Lemma 12, i = 2 (relative to q, β_n = 1/((q; q²)_{n+1}(−q)_n), our pair of ℱ₂ in Lemma P234) in Bailey's lemma with ρ₁ = q, ρ₂ → ∞ (our Lemma P235, relative to x); the Hecke-type sums that come out, its (2.3) and (2.7), are sums over 5n² − j² in fundamental domains, identified with elements of ℤ[(1 + √5)/2] of given norm by Lemma 3 of Andrews, Dyson and Hickerson (our Lemma P236). (b) *Different:* for (1.4) the paper takes the pair i = 0 relative to 1, turns it into a pair relative to q by Lemma 2.2 of Lovejoy (*Overpartitions and real quadratic fields*, 2004) and then uses ρ₁ = q, ρ₂ → ∞; here the case ρ₁ → 1 is taken directly (Lemma P235, relative to 1). For the number of elements of norm m the paper quotes Baake and Moody (1999); here it is ζ_K = ζ·L(χ₅). (c) *Not in the paper:* the pair i = 1 (ℱ₁) and with it G₁ (norms ≡ 4 modulo 5); the 5-dissection of Corollary 71; the series T₃ of §4. The paper has two more series of this shape, (1.3) (Andrews; Σ (q)_{n−1}q^{n²}/((q; q²)_n(−q)_n) = Σ_n Σ_{d|n} (d/3) qⁿ) and (1.6) (Σ_{d|3n+1} (d/3)), which belong to x² + 3y², not to a real quadratic field. Verified (scratch, 11 Dec 2026): the right sides of (2.3) and (2.7) as printed agree with G₂ and −G₀ below x⁴⁰⁰, and −G₁ = Σ r(5m − 1)x^m = x + x² + 2x⁴ + 2x⁶ + 2x⁹ + x¹⁰ + … below x⁴⁰⁰. Another proof of the identity for G₀, with Zeilberger's algorithm, is Theorem 4.1 of *Lambert series and double Lambert series* (`arXiv:2506.18712`; seen in a search result only). G₁ was not found. Andrews (1986) and Lovejoy (2014) were not read in full.

---

## 4. The question: the pair of ℱ₂ in base Q²

In base p = Q² Bailey's lemma for a pair relative to a has the factor (ρ₁; p)_n/(ap/ρ₁; p)_n on the side of the α_n. For N₃ and f₈ (a = 1, ρ₁ = Q) this factor is 1, because ρ₁² = ap. For a = p it is 1 only for ρ₁ = ±p, and then the series is a series in p alone (it is G₂(Q²) or a variant). With ρ₁ = Q, ρ₂ = p the lemma gives

    T₃(Q) := Σ_{n≥0} Qⁿ(Q²; Q²)_n/((−Q; Q)_{2n+1}(1 − Q^{2n+1})) = Σ_{n≥0} Qⁿ·(U_{n+1}(Q²) − Q^{4n}U_n(Q²))/(1 − Q^{2n+1})

(**proved**, given Bailey's lemma, classical; **verified** below Q⁴⁰⁰). The denominators 1 − Q^{2n+1} stay, so the right side is a triple sum, and T₃ = 1 + Q + Q² − Q³ + Q⁴ − Q⁶ + Q⁷ + 2Q⁸ − … has 350 coefficients that are not zero among the first 400 (G₂ has 157 below x⁴⁰⁰). So the answer to open item 3 of v207 is no.

---

## 5. Numerics

`psi_star/v208/sqrt5.py`, 7 checks, 4 seconds; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P234 (i), (ii) as polynomial identities | n ≤ 30 |
| 2 | Lemma P235: the three inner sums, r ≤ 12 | exact below x⁴⁰⁰ |
| 3 | Theorem 218 against the sums with U_n | exact below x⁴⁰⁰ |
| 4 | Theorem 218 against the sums over the fundamental domains of Lemma P236 | exact below x⁴⁰⁰ |
| 5 | Corollary 71: coefficients r(5m + 1), −r(5m − 1), −r(m); the Lambert series; the 5-dissection | exact below x⁴⁰⁰ |
| 6 | T₃ as a Bailey sum; count of its nonzero coefficients | exact below Q⁴⁰⁰ |

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the pair of ℱ₂ with ρ₁ = Q, ρ₂ = p in base Q² (the nearest analogue of v207) | T₃, 350 of 400 coefficients not zero | no third series of ℚ(√3) of this form |
| the same pair with ρ₁ = Q, ρ₂ → ∞: Σ (−1)ⁿQ^{n²+2n}/((−Q)_{2n+1}(1 − Q^{2n+1})) | coefficients 1, 0, 1, −1, 2, 0, 1, −1, 3, −2, …, growing | not lacunary either |
| the pair of ℱ₂ moved to a = 1 by the standard lemma | the new α_n are divided by 1 − x^{2n+1} and are not polynomials | the case ρ₂ → 1 of v207 is not available for it |
| the sum for T₃ in the first run of the script | failed at high order | the sum over n was cut too early (the n-th term has order about n² + n, not 5n²/4); corrected |

---

## 6. Open

1. The check by the second instance — done 10 Dec 2026 by Gemini Neon (high) (`psi_star/v208/check_v208_neon.py`; no gap).
2. A search of the literature for G₀, G₁, G₂ — partial check done 10 Dec 2026 by Gemini Neon (high): −G₀ is in OEIS `A035187` (Jeremy Lovejoy, 12 Jun 2009); G₁, G₂ not found in the papers named there (Andrews 1986 and Lovejoy 2014 still unread). 11 Dec 2026 (Claude Fable 5.2): G₂ is OEIS `A161528`, and −G₀, G₂ are (1.4), (1.5) of Lovejoy and Mallet (2008); see §3 Remark 4. Lovejoy and Mallet read in the PDF (11 Dec 2026): G₁ is not there. Left: whether G₁ is somewhere else (Andrews 1986 has not been read in full).
3. The Maass form: by the pattern of v206 and v207 the three series should be halves of an indefinite theta function of the form 5n² − b²; their series at 1/x were not looked at.
4. The fifth order pairs of the same paper of Andrews in the same two cases of Bailey's lemma: not tried.

## Scripts

`psi_star/v208/sqrt5.py` with `run_log.txt` (7 checks, 4 seconds); `psi_star/v208/README.md`.
