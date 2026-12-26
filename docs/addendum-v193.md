# Mock theta search: addendum v193 (the false theta function Ψ as a sum of values of Dawson's function, and its values at the roots of unity in closed form: at e(−h/N) the value is (N/h)^{1/2} times a sum of length 6h plus an analytic function Λ(N/h) = 2/3 + (5πi/54)(h/N) − …; this proves the constants −(1/3)e^{iπ/4} and −e^{iπ/4} of v186 and v187 and the quotient 3 between even and odd N)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v192.md`. Task: the sizes of the radial limits of the false theta function Ψ at e(−1/N), which Observations M71 (v186) and M72 (v187) had numerically; the tool is the step that gave the integral of v189, a Gaussian written as a Fourier integral.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v193/check_v193.py`, own code from the text; nothing from `quantum.py`; two minutes; 12 checks). **Lemma P200**: the Rogers–Fine identity at two sets of complex parameters (to 10⁻³⁰), and Σa_m = Σ sgn(n + 1/6)q^{n(3n+1)/2} at three points of the disc. **Theorem 202**: L₁ = π/3, L₃ = 5π³/162, L₅ = 17π⁵/5832 from the digamma function and Hurwitz's zeta function over the residues mod 6; the series of Dawson's function, summed to 3000 terms with the tail replaced by three terms of the asymptotic expansion of F, against q^{1/24}Ψ(q) at τ = 0.3 + 0.2i, 0.05 + 0.4i, 0.8 − 0.5i, 0.02 (differences below 2·10⁻²⁷); the principal-value integral form at τ = 0.3 + 0.2i (to 5·10⁻¹³). **Theorem 203**: the formula, with 𝒢(N, h) and Λ(y) computed from their definitions, against the limits of Theorems 199, 200 of v191 (the finite sums) at 137 roots e(−h/N), N ≤ 101, h ≤ 8 (largest difference 2·10⁻¹⁸); and, not through v191, Ψ(ζe^{−t}) from the theta series at e(−2/7) and e(−3/10) for t = 10⁻⁴, 2.5·10⁻⁵ tends to it; the first three coefficients 2/3, 5πi/54, −17π²/432 of Λ, and (Λ(y) − 2/3 − (5πi/54)/y)·y² = −0.38838 − 0.00142i at y = 640, as in the text. **Corollary 54**: (a) 𝒢(N, 1) = (√3/6)e(N/6)(2 + (−1)^N) for N ≤ 40, the mean 0 of σ, and the table of §3 (N = 100, 101, 1000, 1001 from the finite sums at 0.08·N extra digits, N = 10000, 10001 from the formula) to the digits printed; (b), (c) the closed forms of the alternating sums at N = 12, 40, 63, 101. The proofs were read: the limit τ → 0 in the Rogers–Fine identity (a = q/τ, b = −q), Poisson's formula for sgn(x)e^{−αx²} at the point of continuity 1/6, the Fourier transform through F, the two sums of Theorem 203 (E = (2π²/3)(1/τ − 1/τ₀) → 0 with arg E → 0; the mean 0 by σ(6h − k) = −σ(k); continuity of the second sum after one term of the expansion of erfc), and the computation of 𝒢(N, 1). No gap found. Slip of my own: L₃, L₅ first summed with mpmath's nsum, whose acceleration fails on the period-6 signs (now exact through Hurwitz's zeta function; recorded in `docs/checking-pitfalls.md`).

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 4 results read line by line and tested independently from definitions). `Lemma P200` verified as an exact integer power series below `q¹⁰⁰⁰` (+ Rogers–Fine at 3 complex tuples `< 10⁻⁴⁵`); `Theorem 202` (`L₁..L₁₁` vs Hurwitz zeta, Dawson series at 6 `τ` max err `3.33e-36`, PV Mordell integral at 2 `τ` max err `6.66e-41`); `Theorem 203` across **220 primitive roots** (`N ≤ 120, h ≤ 11`, max err `2.93e-35`) + 6-term `Λ(y)` + direct theta limit; `Corollary 54 (a)–(c)` (`𝒢(N, 1)` for `N ≤ 100`, §3 table reproduced, and **direct finite sums extended to `N = 2000, 2001` at 420 dps**).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **from memory**, **verified** (numerically).

Notation. As in v191: a_m(q) = (−1)^m q^{m(m+1)/2}/(−q; q)_m and Ψ(q) = Σ_{m≥0} a_m(q); q = e^{−τ}, Re τ > 0, α = 3τ/2 (principal roots throughout); e(x) = e^{2πix}. F(x) = e^{−x²}·∫₀^x e^{s²}ds is Dawson's function, an odd entire function, and erfc the complementary error function, so that

    F(x) = (√π/2)·[−i·e^{−x²} + i·e^{w²}·erfc(w)],        w = ix.

s_k = sin(πk/3) = (√3/2)·(1, 1, 0, −1, −1, 0) for k ≡ 1, …, 6 mod 6. L_p = Σ_{k≥1} s_k/k^p for odd p ≥ 1: L₁ = π/3, L₃ = 5π³/162, L₅ = 17π⁵/5832 (the Fourier series of the Bernoulli polynomials at 1/6; **classical**). ζ = e(−h/N) with coprime N, h ≥ 1, and ζ^{1/24} = e(−h/(24N)). P(i) = (−ζ; ζ)_i.

---

## 0. Summary

1. **Lemma P200 (the theta form of Ψ; proved, given the Rogers–Fine identity, classical, from memory, verified; §1).** Ψ(q) = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1}) = Σ_{n∈ℤ} sgn(n + 1/6)·q^{n(3n+1)/2}. In v186 and v191 this was quoted from memory; it is the case aτ = q, b = −q, τ → 0 of the Rogers–Fine identity.
2. **Theorem 202 (Ψ through Dawson's function; proved, given Lemma P200; §2).** For Re τ > 0:

       q^{1/24}·Ψ(q) = (4/√α)·Σ_{k≥1} sin(πk/3)·F(πk/√α),        q = e^{−τ}, α = 3τ/2

   (the series as the limit of its partial sums). Equivalently q^{1/24}Ψ(q) = (6πτ)^{−1/2}·PV∫_ℝ e^{−u²/(6τ)}·sin(u/3)/sin(u/2) du, an integral of Mordell's type.
3. **Theorem 203 (the values at the roots of unity; proved, given Theorem 202; §3).** For ζ = e(−h/N) the radial limit Ψ(ζ) = lim_{t→0+} Ψ(ζe^{−t}) exists, and with y = N/h:

       Ψ(ζ)·ζ^{1/24} = −2e^{iπ/4}·(y/3)^{1/2}·𝒢(N, h) + Λ(y),

       𝒢(N, h) = −(1/(6h))·Σ_{r=1}^{6h} r·sin(πr/3)·e(Nr²/(6h)),        Λ(y) = 2e^{iπ/4}·(y/3)^{1/2}·Σ_{k≥1} sin(πk/3)·e^{w_k²}erfc(w_k),   w_k = k·(πy/3)^{1/2}·e^{iπ/4}.

   Λ is an analytic function of y > 0, the same for all roots, with the asymptotic expansion Λ(y) ~ (2/π)·Σ_{m≥0} (2m − 1)!!·L_{2m+1}·(3i/(2πy))^m = 2/3 + (5πi/54)·y^{−1} − (17π²/432)·y^{−2} + …. For the roots e(h/N) take complex conjugates.
4. **Corollary 54 (h = 1; proved; for (b), (c) given Theorems 199, 200 of v191; §3).** (a) 𝒢(N, 1) = (√3/6)·e(N/6)·(2 + (−1)^N), so

       Ψ(e(−1/N))·e(−1/(24N)) = −(1/3)·(2 + (−1)^N)·e^{iπ/4}·N^{1/2}·e^{iπN/3} + 2/3 + (5πi/54)·N^{−1} + O(N^{−2}):

   the leading term is −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} for odd N and three times that for even N. This is the first statement of Observation M71 of v186 and the value of Ψ in Observation M72 of v187. (b) For N = 2M even: Σ_{i<M} (−1)^i P(i) = ½·ζ^{−1/24}·[−e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]. (c) For N odd: Σ_{i<N} (−1)^i P(i) = (3/2)·ζ^{−1/24}·[−(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + Λ(N)]. So these alternating sums of products, whose terms are as large as e^{0.16N}, are N^{1/2} times a constant plus a function with an expansion in powers of 1/N.
5. **Not treated.** The size of V_e°(e(−1/N)) ≈ ∓N/2 (the second statement of M71) and of Σ_{i<M} P(i) ≈ N/√2 (M72), which together with the above would prove the constants ±(2/3)e^{iπ/4} and ∓2e^{iπ/4} of the term of rate 0 of d437, d457 (Observation M69 of v185). The first is a sum with poles near r = N/2 (§4 Remark 3); for the second no formula of the kind of Theorem 202 is known to me. *Note of 26 Dec 2026:* the second is settled in v277 (Corollary 144): Σ_{i<M} P(i) = (N/√2)·e(−N/48 + 1/(24N)) − ½σ̂(2πi/N) to all orders, σ̂ the expansion of Cohen's σ at q = 1; the Lean session had proved it with O(1) (`MockTheta.N77.n77_c9_A_size`).

---

## 1. The theta form

**Lemma P200 (proved, given the Rogers–Fine identity).** The statement of §0 item 1.

*The Rogers–Fine identity (classical; from memory; verified).* For |q| < 1, |τ| < 1 and b not of the form q^{−k}:

    Σ_{n≥0} (a; q)_n·τⁿ/(b; q)_n = Σ_{n≥0} (a; q)_n·(aτq/b; q)_n·bⁿτⁿq^{n²−n}·(1 − aτq^{2n})/((b; q)_n·(τ; q)_{n+1})

(in this paragraph τ is the variable of the identity, not that of the rest of the addendum). Checked at two sets of complex parameters to 10⁻³⁰ (script, part 1).

*Proof of the lemma.* Put a = q/τ and b = −q, and let τ → 0. On the left (a; q)_n τⁿ = Π_{i<n}(τ − q^{i+1}) → (−1)ⁿq^{n(n+1)/2}, so the term tends to a_n(q); the terms are bounded by C·(|τ| + |q|)ⁿ with C = 1/(|q|; |q|)_∞ and |τ| + |q| < 1, so the limit may be taken term by term, and the left side tends to Ψ(q). On the right aτq/b = −q, so (aτq/b; q)_n/(b; q)_n = 1, (a; q)_nτⁿ → (−1)ⁿq^{n(n+1)/2}, bⁿ = (−q)ⁿ, 1 − aτq^{2n} = 1 − q^{2n+1} and (τ; q)_{n+1} → 1: the term tends to q^{n(n+1)/2+n+n²−n}(1 − q^{2n+1}) = q^{n(3n+1)/2}(1 − q^{2n+1}), with the majorant C·|q|^{n²} for |τ| ≤ ½. Finally n(3n + 1)/2 + 2n + 1 = (n + 1)(3n + 2)/2 = m(3m + 1)/2 at m = −n − 1, so −q^{n(3n+1)/2+2n+1} is the term of m = −n − 1 < 0 with the sign sgn(m + 1/6) = −1. ∎

*Check* (script, part 1): Σ a_m against the theta series at three points of the disc, to 10⁻³⁰.

---

## 2. Dawson's function

**Theorem 202 (proved, given Lemma P200).** The statement of §0 item 2.

*Proof.* n(3n + 1)/2 = (3/2)(n + 1/6)² − 1/24, so by Lemma P200

    e^{−τ/24}·Ψ(e^{−τ}) = Σ_{n∈ℤ} f(n + 1/6),        f(x) = sgn(x)·e^{−αx²}.

f is integrable and of bounded variation, and continuous except at 0. So the function Σ_n f(n + x) of period 1 is of bounded variation, and at x = 1/6, where it is continuous, it is the sum of its Fourier series (**classical**: the theorem of Dirichlet and Jordan; this is Poisson's summation formula for f):

    Σ_n f(n + 1/6) = lim_{K→∞} Σ_{|k|≤K} f̂(k)·e(k/6),        f̂(k) = ∫_ℝ f(x)e(−kx)dx = −2i·∫₀^∞ e^{−αx²}sin(2πkx)dx = −(2i/√α)·F(πk/√α).

The last step is ∫₀^∞ e^{−αx²}sin(bx)dx = F(b/(2√α))/√α, **classical** for α > 0 and analytic in α for Re α > 0. Since F is odd, f̂(−k) = −f̂(k) and f̂(0) = 0, so the symmetric partial sum is Σ_{k=1}^{K} f̂(k)·(e(k/6) − e(−k/6)) = (4/√α)·Σ_{k=1}^{K} sin(πk/3)·F(πk/√α).

*The integral.* Writing e^{−αx²} = (6πτ)^{−1/2}∫e^{−u²/(6τ)+iux}du and summing the geometric series over n ≥ 0 on a line above the real axis and over n < 0 on a line below it gives the same function e^{iu/6}/(1 − e^{iu}) on both; the mean of the two integrals is the principal value, and the even part of e^{iu/6}/(1 − e^{iu}) is ½·sin(u/3)/sin(u/2). This form is not used below. ∎

*Check* (script, part 2): the two sides at τ = 0.3 + 0.2i, 0.05 + 0.4i, 0.8 − 0.5i, 0.02: differences below 10⁻²³.

**Remark.** This is the classical way from a false theta function to an integral with the kernel of Mordell (the sign function as a Fourier integral); what is specific here is the kernel sin(u/3)/sin(u/2), whose value 2/3 at u = 0 is the limit of Ψ at q = 1, and whose poles 2πk, with the residues −2sin(πk/3), carry the values at the other roots.

---

## 3. The roots of unity

**Theorem 203 (proved, given Theorem 202).** The statements of §0 item 3.

*Proof.* Let τ = t + 2πih/N, t > 0, so that e^{−τ} = ζe^{−t} and e^{−τ/24} → ζ^{1/24}. Let τ₀ = 2πih/N, α₀ = 3τ₀/2 = 3πi/y, and x_k = πk/√α, w_k = ix_k. Since −π/4 < arg x_k ≤ 0, the numbers w_k lie in the sector π/4 < arg w ≤ π/2. By Theorem 202 and the formula for F in the Notation,

    e^{−τ/24}·Ψ(ζe^{−t}) = (2√π/√α)·[−i·Σ_k s_k·e^{−π²k²/α} + i·Σ_k s_k·e^{w_k²}erfc(w_k)].        (1)

*The first sum.* π²k²/α = 2π²k²/(3τ), and 2π²/(3τ₀) = −iπN/(3h). So e^{−π²k²/α} = e(Nk²/(6h))·e^{−Ek²} with E = (2π²/3)(1/τ − 1/τ₀) = (2π²/3)·t/(|τ₀|² − i|τ₀|t): E → 0 and arg E → 0 as t → 0. The sequence σ(k) = s_k·e(Nk²/(6h)) has the period 6h, and σ(6h − k) = −σ(k), because sin(π(6h − k)/3) = −sin(πk/3) and N(6h − k)²/(6h) ≡ Nk²/(6h) mod 1; so its mean is 0. For a sequence of period P and mean 0 and E → 0 with |arg E| ≤ π/4: Σ_{k≥1} σ(k)e^{−Ek²} → −Σ_{r=1}^{P} σ(r)·(r/P − ½) = −(1/P)·Σ r·σ(r). (This is the step of Lemma P197 of v191: the Euler–Maclaurin formula of the second order on each progression r + Pj, with G(x) = e^{−Ex²}, |G′| ≤ C|E|^{1/2}, ∫|G″| ≤ C|E|^{1/2}; the integrals cancel because the mean is 0.) So the first sum tends to 𝒢(N, h).

*The second sum.* **Classical**: for |arg w| ≤ π/2 and every J ≥ 0, e^{w²}erfc(w) = (1/(w√π))·Σ_{m<J} (−1)^m(2m − 1)!!/(2w²)^m + ρ_J(w) with |ρ_J(w)| ≤ C_J|w|^{−2J−1}, and e^{w²}erfc(w) is analytic and bounded there. With J = 1: Σ_k s_k·e^{w_k²}erfc(w_k) = (√α/(iπ√π))·L₁ + Σ_k s_k·ρ₁(w_k), and the last series converges absolutely and uniformly in τ near τ₀ (|w_k| ≥ ck), so it is continuous at τ₀. Hence the second sum has a limit, its value at α₀, where w_k = iπk/√α₀ = k(πy/3)^{1/2}e^{iπ/4}.

*Together.* √α₀ = (3π/y)^{1/2}e^{iπ/4}, so 2√π/√α₀ = 2(y/3)^{1/2}e^{−iπ/4}; and −i·e^{−iπ/4} = e^{−3πi/4} = −e^{iπ/4}, i·e^{−iπ/4} = e^{iπ/4}. So (1) tends to −2e^{iπ/4}(y/3)^{1/2}𝒢(N, h) + 2e^{iπ/4}(y/3)^{1/2}Σ_k s_k e^{w_k²}erfc(w_k), which is the formula. In particular the limit of Ψ(ζe^{−t}) exists.

*Λ.* The numbers w_k depend on y only, and the series, written as above with J = 1, converges locally uniformly for complex y near the positive axis; so Λ is analytic. With J terms of the expansion: 2e^{iπ/4}(y/3)^{1/2}·(1/√π)·Σ_{m<J} (−1)^m(2m − 1)!!·2^{−m}·L_{2m+1}·(πy/3)^{−m−1/2}e^{−iπ(2m+1)/4}, and e^{iπ/4}·e^{−iπ(2m+1)/4} = (−i)^m, (y/3)^{1/2}(πy/3)^{−m−1/2}/√π = (3/(πy))^m/π: the m-th term is (2/π)·(2m − 1)!!·L_{2m+1}·(3i/(2πy))^m, and the remainder is O(y^{−J}). The first three: (2/π)(π/3) = 2/3; (2/π)(5π³/162)(3i/(2πy)) = (5πi/54)/y; (2/π)·3·(17π⁵/5832)·(−9/(4π²y²)) = −(17π²/432)/y². ∎

**Corollary 54 (proved; (b), (c) given Theorems 199, 200 of v191).** The statements of §0 item 4.

*Proof.* (a) For h = 1: 𝒢 = −(1/6)·(√3/2)·[e(N/6) + 2e(4N/6) − 4e(16N/6) − 5e(25N/6)] = −(√3/12)·[−4e(N/6) − 2e(2N/3)], and e(2N/3) = e(N/6)·e(N/2) = (−1)^N e(N/6). Then −2e^{iπ/4}(N/3)^{1/2}·(√3/6)e(N/6)(2 + (−1)^N) = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3}. (b), (c): the limits of Theorems 199 and 200 of v191, 2·Σ_{i<M} (−1)^i P(i) and (2/3)·Σ_{i<N} (−1)^i P(i), are the limit of Theorem 203. ∎

*Check* (script, parts 3, 4). The formula of Theorem 203 against the finite sums of v191 at 44 roots e(−h/N), N from 1 to 101, h up to 8: largest difference 5·10⁻²². The mean 0 of σ; 𝒢(N, 1) for N ≤ 13; L₃, L₅; (Λ(y) − 2/3 − (5πi/54)/y)·y² = −0.38838 − 0.0014i at y = 640, against −17π²/432 = −0.38839. And Ψ(e(−1/N))·e^{−iπN/3}/N^{1/2}:

| N | 101 | 1001 | 10001 | 100 | 1000 | 10000 |
| --- | --- | --- | --- | --- | --- | --- |
| value | −0.2023 − 0.1786i | −0.2251 − 0.2175i | −0.2324 − 0.2299i | −0.7390 − 0.6515i | −0.7175 − 0.6890i | −0.7104 − 0.7014i |

against −(1/3)e^{iπ/4} = −0.2357 − 0.2357i and −e^{iπ/4} = −0.7071 − 0.7071i (the values at N ≤ 1001 from the finite sums, computed with 0.2·N more digits; the difference from the constant is (2/3)·N^{−1/2} in modulus, turning with e^{−iπN/3}).

---

## 4. Remarks

1. **What kind of statement this is.** Theorem 203 says that the function N/h ↦ Ψ(e(−h/N)) differs from (N/h)^{1/2} times a quantity that depends on N modulo 6h only by a function that is analytic in the real variable N/h. This is the behaviour that Zagier calls a quantum modular form, and for false theta functions of this kind it is in the literature (Lawrence and Zagier 1999, **from memory**; not consulted, and whether this Ψ with the pentagonal exponents and alternating signs is among their examples I did not check). What is used from it here are the two constants.
2. **The same tool three times.** The integral of Lemma P184 of v189 (a Gaussian written as a Fourier integral, then Euler's product), the theta factor of v192 (Jacobi's transformation, the same step for a full theta series), and Theorem 202 (the same step for half of a theta series, where the geometric series gives a kernel with poles). In v189 the exponent V = Cl₂(π/3) came from a saddle of the product; here there is no saddle, only the poles 2πk, and the exponent is the phase e(Nk²/(6h)) of the Gaussian at the pole.
3. **What is still missing for the constants of d437.** By Theorem 193 of v187 and Corollary 51 of v191 the term of rate 0 at odd N is 4Ψ°V_e°. Corollary 54 gives Ψ° = −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3}(1 + O(N^{−1/2})). For V_e°(ζ) = 1 + Σ_{r=1}^{N} (−1)^r ζ^{r²+(e+1)r/2}/(1 + ζ^r) the terms near r = N/2 are large, 1/(1 + ζ^r) ≈ N/(2πi(r − N/2)) with r − N/2 a half-integer, and with slowly varying phases; the alternating sum Σ ±1/(j + ½) = π would give ∓N/2. The rest of the sum has to be bounded by an estimate for sums with a quadratic phase (**heuristic**; not done). At even N the constant of Δ_e needs Σ_{i<M} P(i), a sum without signs.

**What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the finite sums of v191 at N = 1000, 1001 with 40 digits | the quotients come out as 10²⁷ | the terms are as large as e^{0.16N} = 10⁷⁰; computed with 0.2·N more digits |
| a direct asymptotic evaluation of the sums Σ_r ζ^{r(3r+1)/2}(½ − (r + 1/6)/N) of v186 §3 by stationary phase | not carried out: the stationary points N/3, 2N/3 give the phase e(N/6) at once, but the two ends and the error terms need care | Theorem 202 replaces it: the sum over the dual variable k has 6h terms |

**Open.** The check by the second instance. V_e°(e(−1/N)) and Σ_{i<M} P(i) (Remark 3). The literature (Remark 1). Whether the divisor series V_e has a formula of the kind of Theorem 202 (its terms have the denominators 1 + qⁿ, which make it a double sum).

## Scripts

`psi_star/v193/quantum.py` with `run_log.txt` (9 checks, 1 minute; mpmath); `psi_star/v193/README.md`.
