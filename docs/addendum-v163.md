# Mock theta search: addendum v163 (the other classes without saddle volume: the class (1, 1, 2) is an eta quotient times the function σ of Andrews, Dyson and Hickerson plus a sum over the partial sums of Σ(−1)^k(q)_k; the class (1, −1, 2) is a Lambert-type series, for e = 0 the modular form (1 + θ₄²)/2, times a false theta function of Rogers plus a remainder; the fourth class is a sum over the z-family at its classical points)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v162.md`. Task: open item 3 of v161 and the diagnostic proposed in v162, Remark 6: for the other classes without saddle volume, does the recurrence close after finitely many steps?

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v163/check_v163_164.py`, one script for v163 and v164, own code; nothing from `classes_ab.py`; exact series below q²³⁰). **Lemma P158** (i) for r ≤ 10, (ii) for −6 ≤ k ≤ 10 as Laurent series, (iii) Rogers' series; the formula σ = 1 + Σ(−1)ⁿq^{n+1}(q)_n (whose terms decay only linearly: my first version summed too few, like the slip recorded in `classes_ab.py`). **Theorem 154**, both formulas for d259, d287, d316 and the first for d346, d376, d404, against the double sums; **Theorem 155** for d61, d81, d101 and C₀ = (1 + θ₄²)/2; the ids and the canonical census coefficients checked. Remark 2: all six members of the fourth class equal the sum over the z-family, F(1) = ψ₁, qF(q) = ψ₀. Remark 6 (i): no relation of degree ≤ 8 with f₀, f₁, σ, π, 1 for any of the twelve (rank 54 of 54 on 260 coefficients). The proofs were read (the recurrence for τ_r; Euler's formula with z = −q^{1+e/2}; α_n and ρ̃_n; the symmetrisation for C₀). No gap. **Proof read by ChatGPT (7 Dec 2026, passed on by Mario Klingemann):** Lemma P158 (i) and Theorem 154 (the index r + n, the sign, (−q)_n(q)_n = (q²; q²)_n, Euler's product, the three cases e = 0, 2, 4): no error found. Theorem 155 was not read. Its remarks are in §4, Remark 5.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P158** (i)–(iii) (with ADH `σ` identity), **Theorem 154** (all 6 class-B members), and **Theorem 155** (`d61, d81, d101` and `C₀ = (1 + θ₄²)/2`) verified as exact `flint.fmpz_series` to `q³⁵⁰` (Remark 2 `z`-family identity for all 6 class-C members to `q²⁰⁰`), plus independence rank `54/54` mod `2⁶¹ − 1` for all 12 members of classes A and B.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (exactly, to the stated order), **from memory**, **interpretation**.

Notation of v161: 𝔉(d, e) of a class, Φ_{c,s}(e), Lemma P156. Here

    class B = (1, 1, 2; +, +):    𝔉_B(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}/((−q)_m(−q)_n)                 (d odd, e even),
    class A = (1, −1, 2; −, +):   𝔉_A(d, e) = Σ_{m,n≥0} (−1)^m q^{(m²−2mn+2n²+dm+en)/2}/((−q)_m(−q)_n),

    σ = Σ_{m≥0} q^{m(m+1)/2}/(−q)_m = 1 + q − q² + 2q³ − 2q⁴ + q⁵ + q⁷ − 2q⁸ + …,        π = Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q)_m,
    Q_j = Σ_{k=0}^{j−1} (−1)^k (q; q)_k.

σ is, from memory, the function σ(q) of Andrews, Dyson and Hickerson, whose coefficients are those of a Maass form (Cohen). The census functions are d259, d287, d316 = 𝔉_B(1, e) and d346, d376, d404 = 𝔉_B(3, e), e = 0, 2, 4; d61, d81, d101 = 𝔉_A(1, e) and d124, d147, d170 = 𝔉_A(3, e).

---

## 0. Summary

1. **Lemma P158 (proved; §1).** (i) σ_r := Φ_{1,+}(2r − 1) = (−1)^{r−1}·(σ − 2Q_{r−1})/(q; q)_{r−1} for r ≥ 1. (ii) π_k := Φ_{1,−}(2k − 1), k ∈ ℤ, satisfies π_{k−1} = 2 − (1 + q^{k−1})·π_k. (iii) (Rogers; verified) π = Σ_{k≥0} q^{k(3k+1)/2}(1 − q^{2k+1}), a false theta function.
2. **Theorem 154 (class B; proved; §2).** For d = 2r − 1:

       𝔉_B(d, e) = Σ_{n≥0} (−1)^{r+n−1} q^{n²+en/2}·(σ − 2Q_{r+n−1})/((−q)_n (q)_{r+n−1}),

   and for d = 1

       𝔉_B(1, e) = (q^{1+e/2}; q²)∞·σ − 2·Σ_{n≥1} (−1)^n q^{n²+en/2}·Q_n/(q²; q²)_n.

   So d259 = (q; q²)∞·σ + …, d287 = (q²; q²)∞·σ + …, d316 = (q; q²)∞·σ/(1 − q) + …: an eta quotient times σ (for e = 4 divided by 1 − q), plus a sum that contains the partial sums Q_n.
3. **Theorem 155 (class A; proved; the value of C₀ classical; §3).** 𝔉_A(1, e) = C_e·π + Σ_{n≥1} q^{n(n+1+e)/2}·ρ̃_n/(−q)_n with

       C_e = 1 + 2·Σ_{n≥1} (−1)^n q^{n(n+1+e)/2}/(1 + q^n),      C₀ = (1 + θ₄(q)²)/2,

   and polynomials ρ̃_n (ρ̃₀ = 0, ρ̃_n = 2q^{n(n−1)/2} − (1 + q^{n−1})·ρ̃_{n−1}).
4. **The diagnostic (§4).** In both classes the sum over one index is a single sum with a recurrence of first order, so it closes at once, and the coefficient of the special function is a product or a Lambert-type series, not a cone sum. With v161 and v162 the four classes without saddle volume are: a theta function times the third-order f (d1151), a cone sum times f (d1243), an eta quotient times σ (class B), a Lambert-type series times a false theta function (class A), and sums over the fifth-order ψ₀, ψ₁ (the fourth class, §4), each plus a remainder.

---

## 1. The single sums

**Lemma P158.** The statements of §0 item 1.

*Proof.* (i) The relation for single sums of Lemma P156 with c = 1, s = +1, e = 2r − 1 is σ_r + σ_{r+1} = 2 + q^r·σ_{r+1}, that is (1 − q^r)·σ_{r+1} = 2 − σ_r. Put τ_r = (q)_{r−1}·σ_r. Then τ_{r+1} = 2(q)_{r−1} − τ_r and τ₁ = σ, and (−1)^{r−1}(σ − 2Q_{r−1}) satisfies the same recurrence, because Q_r = Q_{r−1} + (−1)^{r−1}(q)_{r−1}.

(ii) The same relation with s = −1, e = 2k − 3: π_{k−1} + π_k = 2 − q^{k−1}·π_k. It holds for every integer k as an identity of Laurent series, since the proof of Lemma P156 is formal.

(iii) Classical (Rogers; from memory). Verified to q²⁰⁰. ∎

By (i), σ − 2Q_r = (−1)^r·(q)_r·σ_{r+1}, and σ_{r+1} = 1 + O(q^{r+1}). So the partial sums of Σ (−1)^k(q)_k approach σ/2 ∓ (q)∞/2 alternately: σ is twice the mean of the two limits, Q_r + Q_{r+1} → σ. Since (q)_k − (q)_{k+1} = q^{k+1}(q)_k, the sum Σ_{k≤K} (−1)^k q^{k+1}(q)_k is Q_{K+1} + Q_{K+2} − 1, so this is the formula σ = 1 + Σ_{n≥0} (−1)^n q^{n+1}(q)_n of Andrews, Dyson and Hickerson (from memory; verified to q²⁰⁰), which here follows from (i).

---

## 2. Class B

**Theorem 154.** The statements of §0 item 2.

*Proof.* Sum over m first: the exponent is (m² + (d + 2n)m)/2 + n² + en/2, so the sum over m is Φ_{1,+}(d + 2n) = σ_{r+n}. With Lemma P158 (i) this is the first formula. For r = 1, (−q)_n(q)_n = (q²; q²)_n, and Σ_n (−1)^n q^{n²+en/2}/(q²; q²)_n = (q^{1+e/2}; q²)∞ by Euler's formula Σ zⁿq^{n²−n}/(q²; q²)_n = (−z; q²)∞ with z = −q^{1+e/2}. The term n = 0 of the second sum vanishes, Q₀ = 0. ∎

Verified exactly to q²⁰⁰ (`psi_star/v163/classes_ab.py`, part 2): the first formula for the six census members, the second for e = 0, 2, 4.

---

## 3. Class A

**Theorem 155.** The statements of §0 item 3.

*Proof.* Sum over m first: the exponent is (m² + (d − 2n)m)/2 + n² + en/2, so the sum over m is Φ_{1,−}(d − 2n) = π_{r−n} for d = 2r − 1. For r = 1 write π_{1−n} = α_n·π + ρ_n. By Lemma P158 (ii), α_{n+1} = −(1 + q^{−n})·α_n and ρ_{n+1} = 2 − (1 + q^{−n})·ρ_n, with α₀ = 1, ρ₀ = 0. So α_n = (−1)^n·2·q^{−n(n−1)/2}·(−q)_{n−1} for n ≥ 1, and ρ̃_n = q^{n(n−1)/2}ρ_n is a polynomial with the recurrence stated. Then q^{n²+en/2}·α_n/(−q)_n = 2(−1)^n q^{n(n+1+e)/2}/(1 + q^n), which gives C_e, and q^{n²+en/2}·ρ_n/(−q)_n = q^{n(n+1+e)/2}·ρ̃_n/(−q)_n.

C₀: the terms with n and −n of Σ_{n∈ℤ} (−1)^n q^{n(n+1)/2}/(1 + q^n) are equal and the term n = 0 is ½, so C₀ = ½ + Σ_{n∈ℤ} (−1)^n q^{n(n+1)/2}/(1 + q^n), and the bilateral sum is (q)∞²/(2(−q)∞²) = θ₄²/2 (classical; from memory, the case z = −1 of Σ (−1)^n q^{n(n+1)/2}/(1 − zq^n) = (q)∞²/((z)∞(q/z)∞)). ∎

Verified exactly to q²⁰⁰ (part 3): the formula for e = 0, 2, 4, and C₀ = (1 + θ₄²)/2.

For e = 2, 4 the series C_e is a Lambert-type series with another power of q in the numerator; it was not identified.

---

## 4. Remarks

1. **The diagnostic of v162, Remark 6.** For d1151 the diagonal sums close after two steps and give θ₄. For d1243 they need an infinite iteration and give a cone sum. In the classes A and B the natural step is not a diagonal: the form is (m ± n)² + n², the sum over m is a single sum Φ_{1,±} with a shifted linear term, and its recurrence has order 1 (Lemma P158). So it closes at once. The price is on the other side: what is left over are the partial sums Q_n in class B and the polynomials ρ̃_n in class A.

2. **The fourth class** (1, 1, 2; +, +; (−q)_m, 1/(−q)_n). By the same rearrangement (proved; it is a reordering of the sum)

       𝔉_C(d, e) = Σ_{n≥0} q^{n²+en/2}/(−q)_n · F(q^{n+(d−1)/2}; q),      F(z; q) = Σ_m z^m q^{m(m+1)/2}(−q; q)_m,

   and F is the z-family of this project, at the points z = q^k, where F(1; q) = ψ₁ and q·F(q; q) = ψ₀ are Ramanujan's fifth-order functions. F(z) has a recurrence of order 2 in z → qz, so all F(q^k) are combinations of ψ₀, ψ₁ and 1, and the class is a sum of such combinations with the weights of f₀, f₁. The combinations were not written out.

3. **σ.** Class B contains σ with an eta quotient as coefficient, as d1151 contains f with θ₄. σ is the q-series whose coefficients belong to a Maass form, the subject of the first part of this project; here it comes out of the census of double sums by a test on saddle points. The exponent 1/60 that the census finds for the class at q = −1 is not explained here.

5. **Remarks of ChatGPT's reading (7 Dec), checked.** (a) For e = 4 the factor (q³; q²)∞ = (q; q²)∞/(1 − q) is not an eta quotient; the wording of §0 is corrected. (b) The first formula of Theorem 154 for r = 1 reads 𝔉_B(1, e) = Σ_n w_n·(σ − 2Q_n) with w_n = (−1)^n q^{n²+en/2}/(q²; q²)_n: a weighted sum of the deviations of the partial sums from σ/2, with the eta product as the total weight. (c) At q = −1, Q₀ = 0, Q₁ = 1, Q_n = −1 for n ≥ 2: correct ((q)_k vanishes there for k ≥ 2), and (q; q²)∞ = 1/(−q; q)∞ is singular there; so the bounded parts and the exponent 1/60 of the census at q = −1 come from a cancellation between the two terms of the product form. It proposes this cancellation as the next target. (d) Leads from the literature named there, not read here: J. Lovejoy, *Quantum q-series identities* (2024; sums of tails for σ); J. Lovejoy, R. Osburn, *Real quadratic double sums* (2015); K. Bringmann, C. Nazaroglu, *Quantum modular forms from real-quadratic double sums* (2023); S. Zwegers, *Mock Maass theta functions* (in `docs/library.md`). According to the note, none of them contains the identity of Theorem 154; this was not checked here. (e) A caution from the note: an eta quotient times σ is not itself a Maass form; its coefficients are convolutions.

6. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | The classes A and B have no saddle point at all with xy ≠ 0 (class B: x² = 0; class A: x = 1 + x). Guess: their members are combinations of the single sums f₀, f₁, σ (or π) and 1 with polynomial coefficients. | No relation with polynomial coefficients of degree ≤ 8 for any of the twelve census functions (260 coefficients). | "No saddle point" does not mean rank 0. The members are infinite combinations: the sums of §2 and §3 over n. |

---

## 5. Open

1. A check of this addendum by the second instance.
2. The remainders: Σ (−1)^n q^{n²+en/2}Q_n/(q²; q²)_n in class B and Σ q^{n(n+1+e)/2}ρ̃_n/(−q)_n in class A. Are they of a known kind (sums of tails, as for d1151)? Another form of both classes, without these remainders, is in v166: class A is a convergent sum over the shifted fifth-order functions Φ(e + 2j) with the weights (−q)_{j−1} (Theorem 157), and class B has the corresponding expansion at q = −1 (Theorem 158).
3. C_e for e = 2, 4, and the members with d = 3.
4. The fourth class in terms of ψ₀, ψ₁ (Remark 2).
5. Why the census finds the exponent 1/60 at q = −1 for the classes A and B: for d259 see v164 (Observation M42): near q = −1 it is, numerically, (3 + √5) times the fifth-order f₀, after a complete cancellation of the two terms of the product form.
6. No search of the literature was made; in particular for double sums that contain σ.

## Scripts

`psi_star/v163/classes_ab.py` with `run_log.txt`; `psi_star/v163/README.md`.
