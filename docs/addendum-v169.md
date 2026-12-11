# Mock theta search: addendum v169 (the limits Λ_e(ζ) of v168 form an eigenvector, for the eigenvalue 1/φ, of a 2×2 monodromy matrix over ℤ[ζ] with determinant −1 and trace −1: so for 5 ∤ N neither f₀ nor f₁ drops out and f₁/f₀ tends to a number of ℚ(ζ, √5); and the fourth class without saddle volume, (1, 1, 2) with (−q)_m in the numerator: at roots of even order it is a convergent sum over the fifth-order family, and at q = 1 it is 2φ/√5 times ψ₁ or ψ₀/q, which proves its census exponent 1/240)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v168.md`. Task: open items 2 and 4 of v168 (the pattern of the zeros of Λ₀, Λ₂; the fourth class).

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v169/check_v169.py`, own code from the text; nothing from `schur_c.py`; 41 seconds). **Lemma P163** (c): det 𝑴 = −1 and trace 𝑴 = −1 exactly in ℚ(ζ_N) (ζ = x^h modulo the cyclotomic polynomial) at all 173 roots; 𝑴v = v/φ numerically with v from the definition of Λ_e. **Observation M46** (b) at the 36 roots with 5 | N. **Corollary 36**: the identity as series for the six census members (ids checked); at ζ = −1 the table of §3 to the printed digits from the double sums, extrapolated to Λ_e(−1) within 2·10⁻⁶; at ζ = i the constant for d262 from the double sum (mpmath). **Theorem 163**: the table of §4 from the double sums at q = e^{−t}, the six ratios extrapolated to 2φ/√5 within 10⁻⁶, Li₂(−1/φ) = −π²/15 + ½log²φ, max k = π²/60. The proofs were read: P163 (a) to (c) (the Vandermonde argument for v ≠ 0; det S_k = −ζ^{−(k+1)}); Theorem 162 (i) to (iii) (the conjugate recurrence for c_j and c_{j+N} = −φc_j); Corollary 36 (the error bound t^{−1/2}·t^{ν(J)}·t^{−2}); Theorem 163 (the bounds for b_m, k″ ≤ −1, the inner sums ≤ 5 and → 1/(1 − y/2)). No gap. **Schur's theorem, compared (open item 2).** As quoted by Bowman and Mc Laughlin (arXiv:math/0107043, (1.1); Schur's paper itself was not read): for K(x) = 1 + x/(1 + x²/(1 + ⋯)) and x a primitive m-th root of unity, K(x) diverges for 5 | m, and for 5 ∤ m it converges to K(x) = λ·x^{(1−λσm)/5}·K(λ), λ = (m/5), σ the least positive residue of m mod 5, K(1) = φ, K(−1) = 1/φ. With u_k = −1/r_k the recurrence of Remark 1 of §2 becomes u_k = 1 + ζ^{k+1}/u_{k+1}, the recurrence of the tails of K at ζ. The tails of a convergent continued fraction converge, and here they have period N; the vector of tails is therefore a fixed point of the Möbius map of 𝑴⁻¹, and the continued fraction converges to its attracting fixed point, which is the eigenvector of 𝑴⁻¹ for the eigenvalue of larger modulus (φ against 1/φ), that is the eigenvector v of 𝑴 for 1/φ. So **ρ(ζ) = −1/K(ζ)**, and Schur's formula gives ρ = −λ·ζ^{−(1−λσN)/5}·φ^{−λ}: |ρ| = φ^{−(N/5)}, and since λ ≡ N² mod 5 the exponent (1 − λσN)/5 is an integer, so ρ·φ^{(N/5)} is an N-th root of unity. This is Observation M46 (a), proved given Schur's theorem (the argument is sketched here, not written out as a lemma). Checked numerically at all 137 roots with 5 ∤ N: ρ = −1/K(ζ) with K from Schur's formula, and the continued fraction evaluated directly (depth 4000) equals Schur's value; also Theorem 162 (iii) through the eigenvector of 𝑴(ζ̄) for −φ. M46 (b) (which of Λ₀, Λ₂ vanishes for 5 | N) is not given by this; Schur's divergence for 5 | N fits, and Bowman and Mc Laughlin show that K converges in the general sense there. Slips of my own: the sums for Theorem 163 were first cut at m ≈ √(120/t), too early, since (−q)_m grows like e^{π²/(12t)} at q = e^{−t} (the ratios at t = 0.0025 were off by 4·10⁻⁵).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P163**, **Theorem 162**, and **Observation M46** verified **exact in `ℚ(ζ_N)` extended to all 263 primitive even roots `N ≤ 50`** (`207` non-5 roots with `|ρ| = φ^{−(N/5)}`, `ρ·σ(ρ̄) = −1`; `56` div-5 roots diagonal by `h mod 5`); **Corollary 36** verified to `q²⁵⁰` and at `ζ = −1` (`< 10⁻⁵`); **Theorem 163** verified for all 6 class-C members at `q = e^{−t}` (max err `1.09·10⁻⁶`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically or by exact computation in finitely many cases, no proof), **classical** (from memory, not looked up).

Notation of v166 to v168: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2); ζ a primitive root of unity of even order N = 2M, written ζ = e(h/N); Λ_e(ζ) = Σ_{c<N} ζ^{c²+ec/2}x^{2c+e/2}/(−ζx; ζ)_c with x = φ^{−1/N}; E = Σ_b T_{Nb}(0); ν(J); φ = (1 + √5)/2. Here also

- λ_k = Λ_{2k}(ζ) for k ≥ 0; the step matrices S_k = [[0, 1], [ζ^{−(k+1)}, ζ^{−(k+1)}]] and the monodromy 𝑴(ζ) = S_{N−1}⋯S₁S₀, a matrix over ℤ[ζ];
- the fourth class 𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}·(−q)_m/(−q)_n, d odd, e even; in the census d262, d290, d319 = 𝔉_C(1, e) and d349, d379, d407 = 𝔉_C(3, e) for e = 0, 2, 4;
- ψ_d = Σ_{m≥0} q^{m(m+d)/2}(−q)_m; ψ₁ is the fifth-order mock theta function ψ₁(q), and ψ₃ = ψ₀(q)/q.

---

## 0. Summary

1. **Lemma P163 (proved, given Corollary 35 of v168; §1).** (a) Λ_{e+2N} = Λ_e/φ. (b) 𝑴(ζ)·v = v/φ for v = (Λ₀, Λ₂)ᵀ, and v ≠ 0. (c) det 𝑴(ζ) = −1; so the eigenvalues are 1/φ and −φ, and the trace is −1.
2. **Theorem 162 (proved, given Lemma P163 and Theorem 161 of v168; §1).** Let 5 ∤ N. (i) Λ₀(ζ) ≠ 0 and Λ₂(ζ) ≠ 0. So at q = ζe^{−t} both |f₀| and |f₁| are at least c·t·e^{π²/(15N²t)}, and f₁/f₀ → ρ(ζ) = Λ₂/Λ₀ ≠ 0. (ii) ρ(ζ) = (1/φ − 𝑴₁₁)/𝑴₁₂, a number of ℚ(ζ, √5). (iii) ρ(ζ)·σ(ρ(ζ)‾) = −1, where the bar is complex conjugation and σ changes the sign of √5.
3. **Observation M46 (verified here by exact computation for all 173 primitive roots of even order N ≤ 40; proved, given Theorem 164 of v170, which is this statement; §2).** (a) For 5 ∤ N: |ρ(ζ)| = φ^{−(N/5)} with the Legendre symbol (N/5), and ρ(ζ)·φ^{(N/5)} is an N-th root of unity. (b) For 5 | N: 𝑴(ζ) is triangular; Λ₂ = 0 for h ≡ ±1 mod 5 and Λ₀ = 0 for h ≡ ±2 mod 5. This is the pattern of Schur's theorem on the Rogers–Ramanujan continued fraction at roots of unity (**classical**, from memory).
4. **Corollary 36 (proved, given Lemma P162 and Theorem 161 of v168; §3).** 𝔉_C(d, e) = Σ_m q^{m(m+d)/2}(−q)_m·Φ(e + 2m). For odd d ≥ 1, even e ≥ 0, at q = ζe^{−t}: the sum cut after m < J has the error O(t^{ν(J)−5/2}·e^{π²/(15N²t)}), and

       𝔉_C(d, e)/E → Σ_{m=0}^{M−1} ζ^{m(m+d)/2}·(−ζ; ζ)_m·Λ_{e+2m}(ζ).

   At q = −1: 𝔉_C(d, e)/f₀ → 1, −φ, 1/φ for e = 0, 2, 4.
5. **Theorem 163 (proved; §4).** At q = e^{−t}, t → 0, for odd d ≥ 1 and even e ≥ 0: c·e^{π²/(60t)} ≤ ψ_d ≤ (C/t)·e^{π²/(60t)}, and 𝔉_C(d, e)/ψ_d → 2φ/√5 = 1.44721. So t·log 𝔉_C(d, e) → π²/60, which is the census exponent 1/240 of the six functions at q = 1.

With this, three of the four classes without saddle volume (v160) are reduced, at the roots where they grow, to the fifth-order functions with proved leading constants. The class of d1151 is treated in v171.

---

## 1. The monodromy

**Lemma P163 (proved, given Corollary 35 of v168).** The statements of §0 item 1.

*Proof.* (a) In the sum for Λ_{e+2N} the exponent of ζ grows by Nc and that of x by N, and x^N = 1/φ.

(b) By Corollary 35, λ_k + λ_{k+1} = ζ^{1+k}λ_{k+2} for k ≥ 0, that is (λ_{k+1}, λ_{k+2})ᵀ = S_k(λ_k, λ_{k+1})ᵀ. So (λ_N, λ_{N+1})ᵀ = 𝑴·(λ₀, λ₁)ᵀ, and by (a) this is v/φ. If v = 0 then λ_k = 0 for all k ≥ 0. But λ_k = x^k·Σ_{c<N} ζ^{kc}·w_c with w_c = ζ^{c²}x^{2c}/(−ζx; ζ)_c, and the vanishing of these sums for k = 0, …, N − 1 forces w_c = 0 for all c, while w₀ = 1.

(c) det S_k = −ζ^{−(k+1)}, so det 𝑴 = (−1)^N ζ^{−N(N+1)/2} = (ζ^M)^{−(N+1)} = −1. ∎

**Theorem 162 (proved, given Lemma P163 and Theorem 161 of v168).** The statement of §0 item 2.

*Proof.* (i) √5 is not in ℚ(ζ) when 5 ∤ N (**classical**: 5 is unramified in ℚ(ζ_N) and ramified in ℚ(√5)). If Λ₂ = 0, then Λ₀ ≠ 0 and the first row of 𝑴v = v/φ gives 𝑴₁₁ = 1/φ, a number of ℚ(ζ). If Λ₀ = 0, the second row gives 𝑴₂₂ = 1/φ. The rest is Theorem 161: f₀/E → Λ₀ and f₁/E → Λ₂ with |E| ≥ c·t·e^{π²/(15N²t)}.

(ii) The first row of 𝑴v = v/φ; 𝑴₁₂ ≠ 0 since otherwise 𝑴₁₁ = 1/φ.

(iii) Extend λ_k to all integers by the recurrence. Then λ_{k+N} = λ_k/φ for all k, since both sides solve the recurrence, whose coefficients have period N, and agree at k = 0, 1. Put c_j = (−1)^{j−1}ζ^{j(j−1)/2}·λ_{1−j}. From λ_{−1−j} = ζ^{−j}λ_{1−j} − λ_{−j}:

    c_{j+2} = (−1)^{j+1}ζ^{(j+1)(j+2)/2}·(ζ^{−j}λ_{1−j} − λ_{−j}) = ζ^{j+1}·(c_j + c_{j+1}),

which is the recurrence for the root ζ̄ = ζ^{−1}. And c_{j+N} = (−1)^N ζ^{jN+N(N−1)/2}·φ·c_j = −φ·c_j, since ζ^{N(N−1)/2} = (ζ^M)^{N−1} = −1. So (c₀, c₁) = (−Λ₂(ζ), Λ₀(ζ)) is an eigenvector of 𝑴(ζ̄) for the eigenvalue −φ. The eigenvector of 𝑴(ζ̄) for 1/φ is (Λ₀(ζ̄), Λ₂(ζ̄)), the complex conjugate of v, with the ratio ρ(ζ)‾ = (1/φ − 𝑴₁₁(ζ̄))/𝑴₁₂(ζ̄). Applying σ, which fixes the entries of 𝑴(ζ̄), gives the ratio of the eigenvector for −φ: σ(ρ(ζ)‾) = c₁/c₀ = −1/ρ(ζ). ∎

*Remark.* (iii) is consistent with ρ = φ^s·(root of unity) only for odd s. It does not give |ρ|; that is Observation M46.

---

## 2. The pattern

**Observation M46 (verified here by exact computation; proved, given Theorem 164 of v170, which is this statement).** The statement of §0 item 3.

`psi_star/v169/schur_c.py`, part 1, computes 𝑴(ζ) in ℚ(ζ_N) (polynomials modulo the cyclotomic polynomial, python-flint) for N = 2, 4, …, 40 and all h prime to N, 173 roots:

- det 𝑴 = −1 and trace 𝑴 = −1 (as proved);
- for 5 ∤ N (137 roots): 𝑴₁₂ ≠ 0, 𝑴₂₁ ≠ 0; (1/φ − 𝑴₁₁)·(1/φ − 𝑴₁₁)‾ = φ^{−2(N/5)}·𝑴₁₂·𝑴₁₂‾ exactly, which is |ρ| = φ^{−(N/5)}; the relation (iii) exactly; and in floats ρ·φ^{(N/5)} = e(a) with N·a an integer (to 4·10⁻¹⁵);
- for 5 | N (36 roots): 𝑴 has entries in ℚ(ζ), is triangular, and its diagonal entries are roots of X² + X − 1; the entry 1/φ stands in the first place and 𝑴₂₁ = 0 for h ≡ ±1 mod 5 (so Λ₂ = 0), in the second place with 𝑴₁₂ = 0 for h ≡ ±2 mod 5 (so Λ₀ = 0).

| ζ | (N/5) | ρ(ζ) = Λ₂/Λ₀ |
| --- | --- | --- |
| −1 | −1 | φ·e(1/2) = −φ |
| i | 1 | e(1/4)/φ |
| e(1/6) | 1 | e(−1/3)/φ |
| e(1/8), e(3/8) | −1 | φ·e(3/8), φ·e(1/8) |
| e(1/12), e(5/12) | −1 | φ·e(−5/12), φ·e(−1/12) |
| e(1/14), e(3/14), e(5/14) | 1 | e(2/7)/φ, e(−1/7)/φ, e(3/7)/φ |

*Remarks.* 1. The ratios r_k = λ_{k+1}/λ_k satisfy 1 + r_k = ζ^{1+k}·r_k·r_{k+1}, the recurrence of the tails of the Rogers–Ramanujan continued fraction at q = ζ. Schur (1917) evaluated that continued fraction at roots of unity: it converges exactly for 5 ∤ N, to a root of unity times φ^{±1} with the sign given by (N/5) (**classical**, from memory; not looked up, and the exact form of his statement was not compared). (a) and (b) are what one expects from it. A proof from the series is in v170: Schur's polynomial identities (Lemma P88 of v107) give the matrix of the continued fraction at ζ, and Theorem 164 there has ρ(ζ) in closed form; Schur's theorem at the roots of even order follows (Corollary 37 of v170).

2. With Theorem 161 of v168, (b) says: at a root of order divisible by 5, f₁ drops to a lower order for h ≡ ±1 mod 5, and f₀ for h ≡ ±2 mod 5 (exact for N ≤ 40).

---

## 3. The fourth class at roots of even order

**Corollary 36 (proved, given Lemma P162 and Theorem 161 of v168).** The statement of §0 item 4.

*Proof.* The double series converges absolutely, and the sum over n is Σ_n q^{n²+(e/2+m)n}/(−q)_n = Φ(e + 2m). At q = ζe^{−t}: |q^{m(m+d)/2}| = e^{−m(m+d)t/2}, whose sum over m is at most C·t^{−1/2}; |(−q)_m| ≤ C₀·|(−q)_J| ≤ C·t^{ν(J)} for m ≥ J (Lemma P162 (b)); and |Φ(e + 2m)| ≤ Σ_n |T_n(0)| ≤ (C/t²)·e^{π²/(15N²t)} (Lemma P162 (d)). This is the error bound. For the limit take J = 5N: the tail divided by E is O(t^{3/2}) by Theorem 161 (i); the terms with M ≤ m < J have (−q)_m = O(t) and Φ(e + 2m)/E bounded; for m < M, q^{m(m+d)/2}(−q)_m·Φ(e + 2m)/E → ζ^{m(m+d)/2}(−ζ; ζ)_m·Λ_{e+2m}. At ζ = −1 only m = 0 is left, and Λ_e/Λ₀ = λ(e) of Corollary 34 of v167. ∎

Numerics (`schur_c.py`, part 3; 𝔉_C/E, with Φ(e) from its recurrence downwards, checked against the series):

| function | ζ = −1: t = 0.004 | 0.002 | 0.001 | extrapolated | constant | divided by Λ₀ |
| --- | --- | --- | --- | --- | --- | --- |
| d262 = 𝔉_C(1, 0) | −1.8926 | −1.8913 | −1.8907 | −1.8901 | −1.8901 | 1 |
| d290 = 𝔉_C(1, 2) | 3.0499 | 3.0540 | 3.0561 | 3.0582 | 3.0582 | −φ |
| d319 = 𝔉_C(1, 4) | −1.1768 | −1.1725 | −1.1703 | −1.1681 | −1.1681 | 1/φ |
| d349 = 𝔉_C(3, 0) | −1.8687 | −1.8792 | −1.8846 | −1.8901 | −1.8901 | 1 |
| d379 = 𝔉_C(3, 2) | 3.0409 | 3.0494 | 3.0537 | 3.0582 | 3.0582 | −φ |
| d407 = 𝔉_C(3, 4) | −1.1620 | −1.1650 | −1.1665 | −1.1681 | −1.1681 | 1/φ |

At ζ = i and ζ = e(1/6) (t down to 0.0005 and 0.00025) the six functions agree with their constants to 6·10⁻⁶ and 8·10⁻⁶ (relative, after two Richardson steps). The six constants are not 0 at any primitive root of even order N ≤ 20 (smallest modulus 1.17, at ζ = −1).

*Remark.* The census did not probe these six functions at q = −1. There they grow like e^{π²/(60t)}, as at q = 1 (§4); in the normalisation of the census this is the exponent 1/60 at q = −1 and 1/240 at q = 1. Theorem 171 of v174 is this corollary for every a, every b ≥ −1, every d and a sign on m; it covers the seven classes (a, b, 2; −, +; (−q), 1/(−q)) of the census (66 functions), with the same limits 1, −φ, 1/φ at q = −1.

---

## 4. The fourth class at q = 1

**Theorem 163 (proved).** The statement of §0 item 5.

*Proof.* Let q = e^{−t}; all terms are positive. Put b_m = q^{m(m+d)/2}(−q)_m, g(s) = log(1 + e^{−s}), k(u) = −u²/2 + ∫₀^u g, u₁ = log φ.

*The terms of ψ_d.* log(−q)_m = Σ_{j=1}^{m} g(jt) lies between (1/t)∫₀^{mt} g − log 2 and (1/t)∫₀^{mt} g, because g is decreasing and ∫₀^t g ≤ t·log 2. So ½·e^{k(mt)/t − dmt/2} ≤ b_m ≤ e^{k(mt)/t − dmt/2}. k′(u) = −u + log(1 + e^{−u}) vanishes where y = e^{−u} solves y² + y = 1, at u₁; k″ = −1 − e^{−u}/(1 + e^{−u}) ≤ −1; and ∫₀^u g = Li₂(−e^{−u}) + π²/12, so with Li₂(−1/φ) = −π²/15 + ½·log²φ (**classical**; checked numerically) k(u₁) = π²/60. Hence b_m ≤ e^{π²/(60t)}·e^{−(mt−u₁)²/(2t)}, the terms with |mt − u₁| > ε add up to at most (4/ε)·e^{(π²/60 − ε²/2)/t}, and a term with |mt − u₁| ≤ t is at least c·e^{π²/(60t)}. This gives the bounds for ψ_d.

*The inner sums.* Φ(e + 2m) = Σ_n c_n(t)·y^n with y = e^{−mt} and c_n(t) = q^{n²+en/2}/(−q)_n. Here 0 < c_n(t) ≤ 1, c_n(t) → 2^{−n} as t → 0, c_n(t) ≤ a^{−n} for n ≤ 1/t with a = 1 + 1/e, and c_n(t) ≤ e^{−n} for n > 1/t. So Φ(e + 2m) ≤ 5 for all m, and for y ≤ y₀ < 1 the sum tends to 1/(1 − y/2) uniformly in y (cut at n₀: the two tails are at most 2y₀^{n₀}/(1 − y₀), and the first n₀ terms converge).

*Together.* Let ε < u₁ and y₀ = e^ε/φ. For |mt − u₁| ≤ ε, Φ(e + 2m) is within η of 1/(1 − y/2) with |log(yφ)| ≤ ε; the other m contribute at most 5·(4/ε)·e^{(π²/60 − ε²/2)/t} to 𝔉_C = Σ_m b_m·Φ(e + 2m), which is exponentially smaller than ψ_d. So all limit points of 𝔉_C/ψ_d lie within η + O(ε) of 1/(1 − 1/(2φ)) = 2φ/(2φ − 1) = 2φ/√5. ∎

Numerics (`schur_c.py`, part 4):

| t | t·log ψ₁ | t·log ψ₃ | 𝔉_C(1, 0)/ψ₁ | 𝔉_C(1, 2)/ψ₁ | 𝔉_C(1, 4)/ψ₁ | 𝔉_C(3, 0)/ψ₃ | 𝔉_C(3, 2)/ψ₃ | 𝔉_C(3, 4)/ψ₃ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0.02 | 0.2119 | 0.2026 | 1.44659 | 1.43403 | 1.42192 | 1.45593 | 1.44303 | 1.43060 |
| 0.01 | 0.1916 | 0.1869 | 1.44691 | 1.44053 | 1.43428 | 1.45159 | 1.44513 | 1.43878 |
| 0.005 | 0.1798 | 0.1774 | 1.44706 | 1.44385 | 1.44067 | 1.44940 | 1.44617 | 1.44297 |
| 0.0025 | 0.1730 | 0.1718 | 1.44714 | 1.44553 | 1.44392 | 1.44831 | 1.44669 | 1.44508 |
| extrapolated | π²/60 = 0.1645 | | 1.44721 | 1.44720 | 1.44717 | 1.44721 | 1.44721 | 1.44720 |

log b_m − (k(mt)/t − dmt/2) lies in [−0.34, 0] for all m (the bound is [−log 2, 0]).

*Remarks.* 1. The corrections are linear in t (the table): this is the "inexact law" by which the census put the class under "R type" at q = 1.

2. At q = 1 the growth comes from the sum over m (the weights (−q)_m, largest where q^m = 1/φ), and the fifth-order sum over n is a bounded factor. At q = −1 it is the other way round: the weights (−q)_m are small and the sum over n is f₀ or f₁.

3. **What did not work:** nothing was tried that failed in the mathematics. In the script, the first version evaluated the exact matrices at the wrong embedding (ζ_N ↦ e(h/N) for elements that already contain ζ = ζ_N^h); the check of the eigenvector failed and showed it. The exact tests do not depend on the embedding. For 5 | N the first version tested 𝑴₁₁ = 1/φ in ℚ(ζ_N)[s]/(s² − 5), which is not a field there; it is now done in ℚ(ζ_N) with X² + X − 1 and a numerical choice of the root.

---

## 5. Open

1. A check of this addendum by the second instance.
2. Observation M46 is proved in v170 (Theorem 164), with ρ(ζ) in closed form: −φ·ζ^{(N−2)/10}, −ζ^{−(N+1)/5}/φ, −ζ^{(N−1)/5}/φ, −φ·ζ^{−(N+2)/10} for N ≡ 2, 4, 6, 8 mod 10.
3. The class of d1151 at the roots of even order is done in v171 (Theorem 165: the terms have the maximum e^{π²/(6N²t)} at q^m = q^n = 2^{−1/N}; at q = −1 the residue count gives 1 − (ε_d + ε_e)r − ε_dε_e r² with r = 1 + √2, which is 0 for d1243 = 𝔉(2, 2); numerically d1243 ≈ (t/4)·d1151 there).
4. The fourth class at the roots of odd order N > 1 is done in v172 (Theorem 166: the exponent 1/240 at every root of odd order, with explicit constants).
5. The size of f₀ or f₁ at a root with 5 | N where it drops out.

## Scripts

`psi_star/v169/schur_c.py` with `run_log.txt` (30 seconds; python-flint, mpmath; reads `census2/`, writes nothing); `psi_star/v169/README.md`.
