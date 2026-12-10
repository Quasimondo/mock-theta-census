# Mock theta search: addendum v194 (identity (VII) of v8 proved: 𝒥(r) + 𝒦(r) = ψ(r)·(r²; r⁴)∞·𝒪(r), with 𝒪 the series of the odd-even partitions; the proof is Euler's expansion of the product and a shift of the theta series, and gives the same for a general variable z)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v193.md`. Task: the oldest identity of the project that was exact numerically and had no proof, (VII) of v8, listed as open in every summary since.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v194/check_v194.py`, own code from the text and the definitions of v8; nothing from `seven.py`; 20 seconds; 6 checks). **Theorem 204**: (VII) as an identity of integer power series in r up to r¹⁵⁰⁰ (𝒥, 𝒦 from their definitions in v8, ψ(r)(r²; r⁴)_∞𝒪(r) from the product and the series), and the two halves of the bilateral sum Σ_{m∈ℤ} r^mQ^{m²}/(−Q; Q)_m at a complex r. **Lemma P201** at three complex pairs (z, Q), with z far from 1 and Q in different directions (relative differences below 2·10⁻⁴⁰); the convention 1/(−Q; Q)_m for negative m; 1/(−Q; Q)_∞ = (Q; Q²)_∞ and Euler's expansion for m = −3, …, 3; ϑ(r) = ψ(r), ϑ(rQ) = ψ(r)/r. The proof was read: the exponent m² + mk + k(k + 1)/2 = m²/2 + (m + k)²/2 + k/2 (absolute convergence, so the exchange is allowed), the shift ϑ(xQ^{2j}) = Q^{−j²}x^{−j}ϑ(x) and the two exponents j² + j and (j + 1)², the triangular numbers m(2m + 1) and (2m + 1)(m + 1). No gap found. No slips of my own.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (`Lemma P201` and `Theorem 204` read line by line and tested independently from definitions). `Lemma P201` verified **symbolically in `ℤ[z^{±1}][[Q]]`** across 17 powers of `z` below `Q⁵⁰` + 4 complex pairs (rel. err `6.16e-56`); `Theorem 204` (Identity (VII): `𝒥 + 𝒦 = ψ·(r²; r⁴)∞·𝒪`) verified identically in `ℤ[[r]]` below **`r³⁰⁰⁰`**.

Labels: **proved** (a complete argument is written here), **classical**.

Notation of v8. |r| < 1, Q = r². 𝒥(r) = Σ_{m≥0} r^{2m²+m}/(−r²; r²)_m and 𝒦(r) = 2·Σ_{n≥0} r^{(n+1)²}(−r²; r²)_n, the duals of F₀\*, F₁\* (v8, v9). ψ(r) = Σ_{n≥0} r^{n(n+1)/2}. 𝒪(r) = Σ_{m≥0} r^{m(m+1)/2}/(r²; r²)_m = Σ OE(n)rⁿ, the series of the odd-even partitions (v42, v43, v189). For every integer m, 1/(−Q; Q)_m := (−Q^{m+1}; Q)_∞/(−Q; Q)_∞, which for m = −n − 1 < 0 is Π_{j=0}^{n}(1 + Q^{−j}) = 2·Q^{−n(n+1)/2}·(−Q; Q)_n.

---

## 0. Summary

1. **Theorem 204 (identity (VII); proved; §1).** 𝒥(r) + 𝒦(r) = ψ(r)·(r²; r⁴)_∞·𝒪(r). The third factor, written in v8 as Σ r^{m(m+1)/2}/(r²; r²)_m, is the generating function of the odd-even partitions.
2. **Lemma P201 (the same with a variable; proved; §1).** For z ≠ 0 and |Q| < 1, with ϑ(x) = Σ_{m∈ℤ} Q^{m²}x^m:

       Σ_{m∈ℤ} z^m·Q^{m²}/(−Q; Q)_m = (Q; Q²)_∞·[ϑ(z)·Σ_{j≥0} Q^{j²+j}z^{−j}/(Q; Q)_{2j} + ϑ(zQ)·Σ_{j≥0} Q^{(j+1)²}z^{−j}/(Q; Q)_{2j+1}].

   (VII) is the case z = r = Q^{1/2}, where ϑ(r) = ψ(r) and ϑ(rQ) = ψ(r)/r.
3. **What it says.** The two-sided sum whose halves are 𝒥 and 𝒦 is a quotient of eta functions, ψ(r)(r²; r⁴)_∞ = (r²; r²)_∞(r²; r⁴)_∞/(r; r²)_∞, times the series 𝒪, whose coefficients are known to every order at q = ±1 (v189, v190). So the duals of the sign-twisted functions F₀\*, F₁\* and the odd-even partitions are tied by an exact identity.

---

## 1. The proof

**Lemma P201 (proved).** The statement of §0 item 2.

*Proof.* By Euler (**classical**), (−x; Q)_∞ = Σ_{k≥0} Q^{k(k−1)/2}x^k/(Q; Q)_k for every x. With x = Q^{m+1} and 1/(−Q; Q)_∞ = (Q; Q²)_∞ (**classical**):

    1/(−Q; Q)_m = (Q; Q²)_∞·Σ_{k≥0} Q^{k(k+1)/2+mk}/(Q; Q)_k        for every integer m.

So the left side is (Q; Q²)_∞·Σ_{m∈ℤ} Σ_{k≥0} z^m·Q^{m²+mk+k(k+1)/2}/(Q; Q)_k. The exponent is m²/2 + (m + k)²/2 + k/2, so the double series converges absolutely for every z ≠ 0, and the sums may be exchanged: the inner sum over m is ϑ(zQ^k). Replacing m by m − j in ϑ gives ϑ(xQ^{2j}) = Q^{−j²}x^{−j}·ϑ(x). For k = 2j this is ϑ(zQ^{2j}) = Q^{−j²}z^{−j}ϑ(z), with the factor Q^{j(2j+1)−j²} = Q^{j²+j}; for k = 2j + 1 it is ϑ(zQ·Q^{2j}) = Q^{−j²}(zQ)^{−j}ϑ(zQ), with the factor Q^{(2j+1)(j+1)−j²−j} = Q^{(j+1)²}. ∎

**Theorem 204 (proved).** The statement of §0 item 1.

*Proof.* *The two-sided sum.* For m ≥ 0 the term r^{2m²+m}/(−Q; Q)_m is that of 𝒥. For m = −n − 1 < 0: r^{2m²+m} = r^{(n+1)(2n+1)} and 1/(−Q; Q)_m = 2r^{−n(n+1)}(−Q; Q)_n, so the term is 2r^{(n+1)²}(−r²; r²)_n, that of 𝒦. So 𝒥 + 𝒦 = Σ_{m∈ℤ} r^m·Q^{m²}/(−Q; Q)_m, the left side of Lemma P201 at z = r. (In v8 it is written Σ_{n∈ℤ} r^{n²}(−1; r²)_n, with n = −m.)

*The theta series.* ϑ(r) = Σ_m r^{2m²+m}, and m(2m + 1) runs once through the triangular numbers: T_{2m} for m ≥ 0 and T_{2n−1} for m = −n < 0. So ϑ(r) = ψ(r). ϑ(rQ) = Σ_m r^{2m²+3m} = r^{−1}·Σ_m r^{(2m+1)(m+1)}, and (2m + 1)(m + 1) is T_{2m+1} for m ≥ 0 and T_{2n} for m = −n − 1; so ϑ(rQ) = ψ(r)/r.

*The two series.* At z = r: Q^{j²+j}r^{−j} = r^{2j²+j} = r^{k(k+1)/2} with k = 2j, and Q^{(j+1)²}r^{−j}·r^{−1} = r^{2j²+3j+1} = r^{k(k+1)/2} with k = 2j + 1. So the bracket of Lemma P201 is ψ(r)·Σ_{k≥0} r^{k(k+1)/2}/(Q; Q)_k = ψ(r)·𝒪(r). ∎

*Check* (`seven.py`): (VII) as an identity of integer power series up to r¹²⁰⁰ (the earlier checks went to r³²⁹); Lemma P201 at three pairs of complex (z, Q) to 10⁻³⁹.

**Remarks.** 1. The proof uses nothing beyond Euler's two expansions. It was not found in v8 because the right side was then read as "a product times a Nahm-type sum" and looked for through the bilateral summation formulas, which do not apply: the exponent Q^{m²} is twice that of Ramanujan's ₁ψ₁. The step used here, expanding the product in the summand and then summing a full theta series, is the one behind the integral of Lemma P184 of v189.
2. Lemma P201 is of the same shape as the single-sum formula of Theorem 32 of v42 (a sum of two terms, each a theta series times a series over even or odd indices); the two were not compared.
3. This is an identity of formal power series in r (class A in the sense of `lean/PLAN.md`).

**Open.** The check by the second instance. Whether Lemma P201 gives the duals of the whole family F(z) of v18 in the same way (for which z the left side is a dual sum of the project). Identities for the twist T₀\* (v9), which were not looked at here.

## Scripts

`psi_star/v194/seven.py` with `run_log.txt` (3 checks, 1 second; mpmath for the second part); `psi_star/v194/README.md`.
