# Mock theta search: addendum v221 (the odd-even partitions: the terms of the sixth roots of unity in p(n): the formula S₆(n) and the series C⁽⁶⁾(n), proved up to the arc at q = −1 on the circle of the radius √V/(6√n); the bounds for P at this level; what the cut at q = −1 would need)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v220.md`. Task: the true size of the error of Theorem 233 of v220, as far as it is cheap: the term of the sixth roots, the bounds on the rest of the circle, and a test of what the arc at q = −1 would need.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v221/check_v221.py`, own code (mpmath, numpy, python-flint); nothing from the scripts of v221; the d^±_j of the sixth roots from my recipe (R_{N′}) of the check of v216, the β_j from my check of v214; 2 minutes). The proofs of **Lemmas P277 to P280**, **Theorem 234**, **Corollary 87** and **Corollary 88** were read; no gap (Corollary 87 is Lemma P279 (a) with Theorem 229 of v216 and Lemma P280; Corollary 88 is the bookkeeping of Theorem 234, and its statement (ii) is proved in v225). Tested: **Lemma P277** at the eight roots of the text with σ up to 70 (at most 0.26·log(2/t)) and Lemma P274 of v220 at the roots 1/6 to 1/9, 1, 1/3 (at most 1.05·log(2/t)); **Lemma P278** on grids of the integral forms with the derivative bounds of the proof for the cells: E⁺ ≤ 0.0175 < 0.02, E⁻ ≤ 0.0265 < 0.0275 for 20 ≤ σ ≤ 70 (largest value 0.02534 at σ = 20), E⁻ ≤ 0.1308 < 0.135 for √15 ≤ σ ≤ 70 (largest value 0.1266 at σ = √15); 17.94; **Lemma P279**: t·log|P| at −1 for σ = 20 to 70 and at e^{iπ/3} as in the text, near 1, near e^{iπ/5} and e^{iπ/7} below the bounds (π²/20)/k² of the proof (my largest value near e^{iπ/7} is 0.0090 at σ = ±3, the text quotes 0.0078 at its points), t·log|v₁| near 1 and e^{4πi/3}; the scan of the arc at t = 0.004 (0.0288 at θ = π − 20t); **Lemma P280** (the residues mod 3, â₀ = −i/√3, the transformation at two τ, the mean 0 at the third roots); **Observation M87** (a): the forms d⁺_j = e^{iπ/4}(−i)^{j−1}r⁺_j, d⁻_j = e^{iπ/4}(−i)^j r⁻_j with real r, the values r⁻₁ to r⁻₃, r⁺₂, r⁺₃ and the quotients; **Theorem 234** and (b) against exact p(n): the table at n = 400, 401, 1600, 6400, 6401, C⁽⁶⁾₁ = S₆, and after C⁽⁶⁾_{J₆} the rest stable for J₆ ≥ 4; (c) R_Σ at n = 6400, Σ = 40 by my own quadrature: 0.478676, and R − C⁽⁶⁾_J = −1.6·10⁻³, −6.2·10⁻⁵, −4.9·10⁻⁶, −2.9·10⁻⁶ for J = 1, 2, 3, 6, as in the table; the exponents of the proof (0.055693 = 0.988·V/18, 0.0482, 0.0423, 0.0428 and the crude constants); **Observation M88**: 0.3953 at σ = 2.49, the zero 17.94, the boundary minima 0.4029 and 0.4111 for the left sides −1.44 and −1.45 (ball arithmetic), and 0.3795. As in v220, the largest value of E⁺ is 0.01358 at σ = 18.2, not 0.0133 at σ = 16.04; the bound 0.02 holds.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script: ball arithmetic at grid points and proved Lipschitz bounds), **proved, given …**, **classical**, **verified** (numerical agreement, with the precision stated), **heuristic**, **interpretation**.

Notation. As in v218 to v220: 𝒪, θ₄, V = Cl₂(π/3), τ = t(1 + iσ), τ₁ = 1 + iσ, m = (1 + σ²)^{1/2}, λ = √15, C_J(n) (the series at q = −1 cut after J terms), J = ⌊√n/2⌋; v₁, P = Σ p(n)qⁿ and the identity θ₄·𝒪 = v₁(−q) − 2P (L1) as in v220; E⁺(Y; σ), E⁻(Y; σ) as in v220; 𝔅_j(A, n) = (A/n)^{(2j+1)/4}·I_{−j−1/2}(2√(An)). In this addendum the circle is |q| = e^{−t} with

    t = t₆(n) = √V/(6√n),        x = x(n) = √(Vn)/3 = 2nt,        so e^{nt} = e^{V/(36t)} and e^{x} = e^{V/(18t)}.

ζ = e^{iπ/3}; d⁺_j, d⁻_j are the coefficients of Theorem 229 of v216 (the expansion of 𝒪 at ζ; d⁺₀ = 0, d⁺₁ = e^{iπ/4}·3^{1/12}, d⁻₀ = e^{iπ/4}·3^{−1/12}). Two new quantities:

    S₆(n) = 3^{−7/12}·n^{−1/2}·e^{x}·cos(x + πn/3 + π/4),
    C⁽⁶⁾_J(n) = 2·(π/3)^{1/2}·Re{−i·ζ^{−n}·Σ_{j<J} [d⁻_j·𝔅_j(−iV/18, n) + d⁺_j·𝔅_j(iV/18, n)]},

and for 20 ≤ Σ ≤ 70 the integral over the arc at q = −1,

    𝔄_Σ(n) = (1/2π)·∫_{|θ−π| ≤ Σt} θ₄(q)·𝒪(q)·e^{nt−inθ} dθ,        q = e^{−t+iθ}.

C denotes constants that may change from line to line.

*Where the proposals came from.* The formula S₆(n), the radius √V/(6√n), an inequality of the kind of Lemma P278 (c) and the rectangle with the left side at −1.45 of §6 were proposed by ChatGPT in a conversation that Mario Klingemann relayed (12 Dec 2026). Here they are derived again, tested, and corrected where the tests failed (§7, the table of what did not work).

---

## 0. Summary

1. **Theorem 234 (the coefficients of P up to the arc at q = −1; proved (computer-assisted), given Theorem 229 of v216, (L1), Lemma P265 of v217, Lemma P274 of v220 and Lemmas P277 to P280; §4).** For every fixed J ≥ 1 and 20 ≤ Σ ≤ 70: −2·p(n) = 𝔄_Σ(n) + C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}·e^{√(Vn)/3}). For J = 1: −2·p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}·e^{√(Vn)/3}).
2. **Corollary 87 (P at the sixth roots; proved, given the same; §5).** For q = ζ·e^{−τ}, |σ| ≤ √15: |2P(q) + θ₄(q)·𝒪(q)| ≤ C·t^{−C}·e^{0.0023/t}; so −2P has the expansion of θ₄·𝒪 there, (π/τ)^{1/2}·(−i/√3)·e^{∓iV/(18τ)}·Σ_j d^∓_jτ^j, to every order.
3. **Corollary 88 (what is left; proved, given Theorem 234; §5).** The statement −2·p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}) is equivalent to 𝔄_Σ(n) = C_J(n) + O(n^{−1}e^{√(Vn)/3}), a statement about θ₄·𝒪 on the arc |θ − π| ≤ Σt alone. This is not proved here: v218 gives it with the error O(e^{0.4999√n}) only. (Proved in v225, Theorem 236: 𝔄_Σ(n) = C_J(n) + O(e^{0.988√(Vn)/3}); so both statements hold, Corollary 91 there.)
4. **Lemma P277 (the partial products of v₁ at every root of unity; proved; §1)**: the formula of Lemma P274 (b) of v220 for every root of unity ζ. **Lemma P278 (three inequalities; proved (computer-assisted); §2)**: E⁺ ≤ 0.02 for |σ| ≤ 70; E⁻ ≤ 0.0275 for 20 ≤ |σ| ≤ 70; E⁻ ≤ 0.135 for √15 ≤ |σ| ≤ 70. **Lemma P279 (P and v₁ on the circle at the level of the sixth roots; §2)**: |P(q)| ≤ exp(0.0275/t + …) outside the sector of the width 20 at q = −1 and the sectors of the width √15 at e^{±iπ/3} (the threshold is V/36 = 0.02819); |v₁| ≤ C·t^{−C}e^{0.02/t} near q = 1 and ≤ C·t^{−C}e^{0.0023/t} near the third roots. **Lemma P280 (θ₄ at the sixth roots; proved; §3)**: θ₄(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3 + O(e^{−π²/(144t)})) for |σ| ≤ √15.
5. **Observation M87 (the series of the sixth roots; verified; §6).** For 14 values of n from 400 to 6402: (−2p(n) − C_J(n))·√n·e^{−x} differs from S₆(n)·√n·e^{−x} by at most 0.041 (at n = 401), and by at most 0.0024 for n ≥ 3600 (the amplitude is 3^{−7/12} = 0.527; at n = 6400: 0.478674 against 0.480317), and −2p(n) − C_J(n) − C⁽⁶⁾_{J₆}(n) is between −0.032 and 0.023 times e^{√(Vn)/5}, the same for J₆ = 4, …, 10. So numerically the next terms are those of the tenth roots, and the arc at q = −1 gives C_J(n) far below e^{√(Vn)/3}.
6. **Observation M88 (what the cut at q = −1 needs at this radius; verified numerically, not certified; the conclusions are heuristic; §6).** The gain of Lemma P270 of v218 would have to exceed V·(σ/(2m) − m/36), which is 0.3953 at σ = 2.49 and positive up to σ = 17.94; v218 has the radius 0.385, the gain 0.334 at most and the range 0.4 ≤ σ ≤ 8. Moving the left side of G_i from −1.42 to −1.44 raises the smallest |f| on the boundary from 0.3866 to 0.4029; at −1.45 it is 0.4111, but then the second factor of the Laplace form is analytic only for |s| < 0.3795.
7. **What is not proved here.** The statement of Corollary 88 (the arc at q = −1 at the level of the sixth roots), and so the true size of the error of Theorem 233 (both in v225). Theorem 229 of v216, on which Theorem 234 rests, was checked by the second instance on 14 Dec 2026.

---

## 1. The partial products of v₁

**Lemma P277 (proved).** Let ζ be a root of unity, ν the order of ζ², ε′ = (−1)^ν, and σ_max > 0. There is a constant C such that for q = ζe^{−τ}, τ = t(1 + iσ), 0 < t ≤ ½, |σ| ≤ σ_max and every integer M ≥ 0:

    |−Σ_{k=1}^{M} log|1 + q^{2k}| − Re{[Li₂(ε′) − Li₂(ε′·e^{−2νMτ})]/(2ν²τ)}| ≤ C·log(2/t).

For ζ = 1 this is Lemma P274 (b) of v220. For ζ = e^{iπh/k} with coprime h, k: ν = k, and ε′ = 1 exactly when k is even, that is when the order of ζ is divisible by 4.

*Proof.* As for Lemma P274 of v220. The sum is Re Σ_{j≥1} ((−1)^j/j)·q^{2j}(1 − q^{2jM})/(1 − q^{2j}). *The terms with ν | j,* j = νl: q^{2j} = e^{−2νlτ} and (−1)^j = ε′^l, so the term is (ε′^l/(νl))·(1 − e^{−2νlMτ})/(e^{y} − 1) with y = 2νlτ. The part 1/y of 1/(e^y − 1) sums to [Li₂(ε′) − Li₂(ε′e^{−2νMτ})]/(2ν²τ). The rest 1/(e^y − 1) − 1/y is bounded for |y| ≤ 1, and for |y| ≥ 1 at most C·e^{−Re y} + 1/|y| (when Im y is within 1 of some 2πk, k ≠ 0, then Re y ≥ (2π − 1)/σ_max, and otherwise |e^y − 1| ≥ c); so Σ_l (1/(νl))·|…| ≤ C·log(2/t). *The terms with ν ∤ j:* q^{2j} = ζ^{2j}e^{−2jτ} with ζ^{2j} ≠ 1 a ν-th root of unity, so |1 − q^{2j}| ≥ c as in v220, the terms are at most (C/j)e^{−2jt}, and their sum is at most C·log(2/t). ∎

*Check* (script, part A). For the eight roots e^{iπh/k}, h/k = 0, 1, 1/2, 1/3, 2/3, 1/4, 2/5, 1/6, t = 0.004 and 0.001, σ = 0, 3, −12, 70 and Mt = 0.05, 0.3, 1, 3: the left side is at most 0.26·log(2/t). Lemma P274 (a) of v220 at the roots with h/k = 1/6, 1/7, 2/7, 1/8, 1/9, 1, 1/3 and σ up to 70: at most 1.05·log(2/t).

---

## 2. The inequalities and the bounds on the circle

**Lemma P278 (proved (computer-assisted): part B of the script).** For all Y ≥ 0:

(a) E⁺(Y; σ) ≤ 0.02 for |σ| ≤ 70;

(b) E⁻(Y; σ) ≤ 0.0275 for 20 ≤ |σ| ≤ 70;

(c) E⁻(Y; σ) ≤ 0.135 for √15 ≤ |σ| ≤ 70.

*Proof.* As for Lemma P275 of v220, with the same bounds for the derivatives: |∂E^±/∂Y| ≤ Y/4 + ½·max(log 2, −log(1 − e^{−Y})) and |∂E^±/∂σ| ≤ Y/2. For Y ≤ 0.003: E^± ≤ ½∫₀^Y −log(1 − e^{−x})dx ≤ ½·Y(1 + log(1/Y) + Y) ≤ 0.0103. For Y ≥ 2.62: E^± ≤ −Y²/8 + π²/12 < 0. In between, the script evaluates E^± in ball arithmetic at the corners of the cells [σ_j, σ_j + 0.02] × [Y_k, 1.015·Y_k] (σ_j = 0.02·j < 70, Y_k = 0.003·1.015^k) and adds the two bounds for the variation in the cell. The largest results: for E⁺ 0.0191 (the largest value itself is 0.0133, at σ = 16.04, Y = 0.261); for E⁻ and σ ≥ 20: 0.0271 (value 0.0253 at σ = 20, Y = 0.0555); for E⁻ and σ ≥ 3.86: 0.1329 (value 0.1270 at σ = 3.86, Y = 0.269). √15 = 3.873 > 3.86, and both functions are even in σ. ∎

The largest value of E⁻(·; σ) is close to Vσ/(2(1 + σ²)) for large σ (0.02534 against 0.02531 at σ = 20), and this equals V/36 at σ = 17.94; so a sector of a width below 18 at q = −1 is not possible at this level, and 20 leaves room for the cells.

**Lemma P279 (proved, given Lemmas P277, P278, Lemma P274 of v220 and Lemma P265 of v217).** There are t₀, C such that for 0 < t ≤ t₀:

(a) for q = ξ·e^{−τ} with |σ| ≤ 70, where ξ = 1 or ξ is a primitive third root of unity: |v₁(q)| ≤ C·t^{−C}·e^{0.02/(ν²t)}, with ν = 1 for ξ = 1 and ν = 3 for the third roots (0.02/9 < 0.0023);

(b) for q = e^{−t+iθ} with |θ − π| ≥ 20t and |θ ∓ π/3| ≥ √15·t (modulo 2π): |P(q)| ≤ exp(0.0275/t + C·t^{−1/2}log(1/t)).

*Proof.* (a) |v₁(q)| ≤ Σ_m e^{−tm(m+1)/2}·Π_{k≤m}|1 + q^{2k}|^{−1}. For ξ = 1 and for ξ = e^{2πih/3}, written as e^{iπ·2h/3}: ν = 1 or 3 is odd, ε′ = −1, and by Lemma P277 the m-th term is at most (2/t)^C·exp(E⁺(Y; σ)/(ν²t)) with Y = 2νmt (−tm²/2 = −Y²/(8ν²t), and Re[·/(2ν²τ)] = Re[·/τ₁]/(2ν²t)). Lemma P278 (a) and the sum over m as in Lemma P276 (a) of v220.

(b) As in the proof of Lemma P276 (b) of v220: |P(q)| ≤ Σ_{m≥1} e^{−2tm²}e^{L_{2m}}, L_M = −Σ_{k<M} log|1 + q^{2k+1}|; N = ⌊t^{−1/2}⌋, h/k with 1 ≤ k ≤ N, (h, k) = 1, |θ/π − h/k| ≤ 1/(kN); ζ′ = e^{iπh/k}, q = ζ′e^{−τ}, σ = (πh/k − θ)/t.

*The crude bound* (the majorant of Lemma P265 of v217): the exponent is at most π²/(6k²(1 + σ²)^{1/2}) in units of 1/t. This is at most 0.01645 if k ≥ 10, and at most 0.0235 if |σ| ≥ 70.

*The sharp bound,* k ≤ 9 and |σ| ≤ 70 (finitely many ζ′; Lemma P274 (a) of v220 with σ_max = 70): the m-th term is at most (2/t)^C·exp(E^ε(kX; σ)/(k²t)), X = 4mt, ε = (−1)^{h+k}. If ε = −1: at most 0.02/k² (Lemma P278 (a)). If ε = 1, then h and k are odd. k = 1: ζ′ = −1 and |σ| ≥ 20 by the assumption, so at most 0.0275 (Lemma P278 (b)). k = 3: ζ′ = e^{±iπ/3} and |σ| ≥ √15 by the assumption, so at most 0.135/9 = 0.015 (Lemma P278 (c)). k = 5, 7, 9: at most (π²/20)/25 = 0.01974 (Lemma P275 (c) of v220). ∎

*Check* (script, part D). At t = 0.002: t·log|P(ζ′e^{−τ})| is 0.0277, 0.0189, 0.0116, 0.0087 at ζ′ = −1, σ = 20, 30, 50, 70; at most 0.0017 near 1; at e^{iπ/3}: 0.0325 and 0.0212 at σ = −1 and 1 (inside the sector: V/36 = 0.0282 plus the powers of t; at σ = 1 the leading coefficient d⁺₀ vanishes), 0.0078, 0.0011, −0.0004 at σ = 3.873, 8, 20; at most 0.0140 near e^{iπ/5} and 0.0078 near e^{iπ/7}. t·log|v₁| is at most 0.0073 near 1 and at most 0.0017 near e^{4πi/3} (σ ≤ 70). A scan of the arc 0 ≤ θ ≤ π − 20t outside the sector at e^{iπ/3}, t = 0.004, steps of 0.0005: the largest t·log|P| is 0.0288, at the end θ = π − 20t (the bound is 0.0275 plus the term C·t^{1/2}log(1/t), which is not small at this t).

---

## 3. θ₄ at the sixth roots

**Lemma P280 (proved; the transformation is classical).** For Re τ > 0:

    θ₄(ζ·e^{−τ}) = (π/τ)^{1/2}·Σ_{j∈ℤ} â_j·e^{−π²j²/(9τ)},        â_j = ⅓·Σ_{r=0}^{2} a_r·e^{2πijr/3},    a₀ = 1, a₁ = a₂ = e^{4πi/3};

â₀ = −i/√3 and |â_j| ≤ 1. So for |σ| ≤ √15 and 0 < t ≤ t₀: θ₄(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3 + η), |η| ≤ 3·e^{−π²/(144t)}. At the third roots of unity the mean value is 0 (the six numbers (−1)^kω^{k²}, k modulo 6, sum to 0), so θ₄ is exponentially small there.

*Proof.* (−1)^kζ^{k²} depends on k modulo 3 only ((−1)^{k+3}ζ^{(k+3)²} = (−1)^kζ^{k²}·(−ζ^{6k+9}) and ζ⁶ = 1, ζ⁹ = −1), with the values a_r. Σ_m e^{−τ(3m+r)²} = ⅓(π/τ)^{1/2}Σ_j e^{2πijr/3}e^{−π²j²/(9τ)} (Poisson summation). â₀ = (1 + 2e^{4πi/3})/3 = −i/√3. For |σ| ≤ √15: Re(1/τ) = 1/(t(1 + σ²)) ≥ 1/(16t). ∎

---

## 4. The theorem

**Theorem 234 (proved (computer-assisted), given Theorem 229 of v216, (L1), Lemma P265 of v217, Lemma P274 of v220 and Lemmas P277 to P280).** Let t = √V/(6√n) and 20 ≤ Σ ≤ 70. For every fixed J ≥ 1, as n → ∞:

    −2·p(n) = 𝔄_Σ(n) + C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}·e^{√(Vn)/3}).

In particular (J = 1): −2·p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}·e^{√(Vn)/3}).

*Proof.* Cauchy's formula on |q| = e^{−t}: −2p(n) = (1/2π)∫ (−2P)(q)e^{nt−inθ}dθ. Exponents are in units of 1/t; the level e^{x} is V/18 = 0.056386, and e^{nt} is V/36 = 0.028193.

*1. Outside the three sectors* (|θ − π| ≥ Σt, |θ ∓ π/3| ≥ √15·t): Lemma P279 (b) gives the exponent V/36 + 0.0275 = 0.055693 < V/18. The contribution is O(e^{0.988·x}).

*2. The arc at q = −1.* There −2P = θ₄·𝒪 − v₁(−q) and −q = e^{−τ} with |σ| ≤ 70, so |v₁(−q)| ≤ C·t^{−C}e^{0.02/t} (Lemma P279 (a)): exponent V/36 + 0.02 = 0.0482. The integral of θ₄·𝒪 is 𝔄_Σ(n).

*3. The sector at ζ.* Put q = ζe^{−τ}, τ = t − i(θ − π/3), so σ = (π/3 − θ)/t runs through [−λ, λ] and the contribution is

    I_ζ = ζ^{−n}·(1/2πi)·∫_{t−iλt}^{t+iλt} (−2P)(ζe^{−τ})·e^{nτ} dτ.

−2P = θ₄·𝒪 − v₁(−q), and −q = −ζ·e^{−τ} with the primitive third root −ζ = e^{4πi/3}: |v₁(−q)| ≤ C·t^{−C}e^{0.02/(9t)} (Lemma P279 (a)), exponent V/36 + 0.0023. Let B = −iV/18. By Theorem 229 of v216 and Lemma P280, for −λ ≤ σ ≤ 0:

    θ₄·𝒪 = (π/τ)^{1/2}·(−i/√3 + η)·[e^{B/τ}·(Σ_{j<J} d⁻_jτ^j + ε) + 𝔈],        |ε| ≤ C|τ|^J,  |𝔈| ≤ C·t^{−C}e^{V/(72t)},

and for 0 ≤ σ ≤ λ the same with e^{−B/τ} and d⁺_j. Here |e^{B/τ}| = e^{−Vσ/(18t(1+σ²))}, which is at most e^{V/(36t)} (at σ = −1) and at most 1 for σ ≥ 0; |e^{−B/τ}| is the same with −σ.

- *The terms with 𝔈:* exponent V/36 + V/72 = 0.0423. *The terms with η:* |η|·|𝒪| ≤ C·t^{−C}e^{(V/36 − π²/144)/t}, exponent V/18 − π²/144 < 0.
- *The terms with ε:* since |σ|/(1 + σ²) = ½ − (1 − |σ|)²/(2(1 + σ²)) ≤ ½ − (1 − |σ|)²/32 on the sector, ∫ |e^{±B/τ}| dσ over the half sector is at most C·t^{1/2}e^{V/(36t)}; with |τ|^{J−1/2} ≤ C·t^{J−1/2}, dτ = it·dσ and e^{nt} the contribution is at most C·t^{J+1}e^{V/(18t)} = O(n^{−(J+1)/2}e^{x}).
- *The main terms.* Let ℋ be the path from −∞ − iλt along the horizontal ray to t − iλt, then the vertical segment to t + iλt, then the horizontal ray to −∞ + iλt. For every complex A (**classical**: Schläfli's integral; expand e^{A/τ} and use Hankel's formula for 1/Γ): (1/2πi)∫_ℋ τ^{j−1/2}e^{A/τ+nτ}dτ = 𝔅_j(A, n). For A = B: on the lower ray Re(B/τ) = Vλt/(18|τ|²) ≤ V/(18λt), on the upper ray Re(B/τ) ≤ 0, and on the upper half of the segment |e^{B/τ}| ≤ 1; |e^{nτ}| = e^{n·Re τ}, and ∫_{−∞}^{t}|τ|^{j−1/2}e^{ns}ds ≤ C·t^{−C}e^{nt}. So the integral of τ^{j−1/2}e^{B/τ+nτ} over the lower half of the segment is 𝔅_j(B, n) + O(t^{−C}e^{(V/36 + V/(18λ))/t}), exponent 0.0428. The same for A = −B and the upper half.

Together: I_ζ = ζ^{−n}·(−i/√3)·√π·Σ_{j<J}[d⁻_j𝔅_j(B, n) + d⁺_j𝔅_j(−B, n)] + O(n^{−(J+1)/2}e^{x}).

*4. The sector at ζ̄.* P has real coefficients, so its contribution is the complex conjugate of I_ζ; the sum is C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}e^{x}).

*5. J = 1.* d⁺₀ = 0 (Corollary 79 of v216), and 𝔅₀(B, n) = (πn)^{−1/2}cosh(2√(Bn)) with 2√(Bn) = x(1 − i). So C⁽⁶⁾₁(n) = 2·Re{−i·3^{−1/2}·e^{iπ/4}3^{−1/12}·ζ^{−n}·n^{−1/2}·cosh(x(1 − i))} = 3^{−7/12}n^{−1/2}e^{x}·Re{e^{−iπ/4}e^{−iπn/3}e^{−ix}} + O(n^{−1/2}e^{−x}) = S₆(n) + O(n^{−1/2}e^{−x}). ∎

The error terms of the steps 1 to 3 other than the last one are exponentially smaller than e^{x}, but with small rates: the largest is e^{0.988x}, from the edge of the sector at q = −1 with Σ = 20. For the numerical test Σ = 40 and 60 are used (§6).

---

## 5. Consequences

**Corollary 87 (P at the sixth roots; proved, given Theorem 229 of v216, (L1) and Lemmas P279 (a), P280).** For q = ζ·e^{−τ} with |σ| ≤ √15, 0 < t ≤ t₀:

(a) |2P(q) + θ₄(q)·𝒪(q)| = |v₁(−q)| ≤ C·t^{−C}·e^{0.0023/t};

(b) for every J ≥ 1: −2P(ζe^{−τ}) = (π/τ)^{1/2}·(−i/√3)·e^{−iV/(18τ)}·(Σ_{j<J} d⁻_jτ^j + O(|τ|^J)) + O(t^{−C}e^{V/(72t)}) for −λ ≤ σ ≤ 0, and the same with e^{iV/(18τ)} and d⁺_j for 0 ≤ σ ≤ λ (d⁺₀ = 0).

*Proof.* (a) Lemma P279 (a) for −q = e^{4πi/3}e^{−τ}. (b) Theorem 229 of v216, Lemma P280 and (a); 0.0023 < V/72 = 0.0141. ∎

**Corollary 88 (what is left; proved, given Theorem 234).** Let 20 ≤ Σ ≤ 70 and J = ⌊√n/2⌋. The two statements

(i) −2·p(n) = C_J(n) + S₆(n) + O(n^{−1}·e^{√(Vn)/3}),

(ii) 𝔄_Σ(n) = C_J(n) + O(n^{−1}·e^{√(Vn)/3})

are equivalent, and (ii) for one Σ in the range is (ii) for all (the arcs between differ by O(e^{0.988x}), step 1 of the proof of Theorem 234). The same holds with o(n^{−1/2}e^{√(Vn)/3}) in both. By (L1), (i) is c(n) − (−1)ⁿV₁(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}).

(ii) is a statement about θ₄·𝒪 on the arc |θ − π| ≤ Σt of the circle of the radius e^{−t}, t = √V/(6√n), alone: that the cut series at q = −1 gives this arc with an error below the level of the sixth roots. It is **not proved** in this addendum (v225 proves it: Theorem 236 there, with the contour, the rectangle of v222 and two cuts); Theorem 231 of v218 treats the arc at q = −1 on the circle with t = √V/(4√n), with the error O(n^{−1}e^{(√V/2)√n}). What a proof of (ii) by the method of v218 would need is in Observation M88.

---

## 6. Numerics

**Observation M87 (the series of the sixth roots; verified).**

(a) The coefficients d^±_j to j = 10 (the recipe of v216): d⁺_j = e^{iπ/4}(−i)^{j−1}r⁺_j and d⁻_j = e^{iπ/4}(−i)^j r⁻_j with real r^±_j; r⁻₁ = 0.109758466521, r⁻₂ = −0.720031173678, r⁻₃ = 8.24889797483, r⁺₂ = 11.5731812761, r⁺₃ = 203.852931583. The quotients |d_j/d_{j−1}|/j at j = 4, 6, 8, 10: 5.17, 6.22, 6.82, 7.20 for d⁻ and 6.63, 7.39, 7.76, 7.98 for d⁺ (9/V = 8.87).

(b) With the exact p(n) (the power series to q⁶⁵⁰⁰) and J = ⌊√n/2⌋, x = √(Vn)/3:

| n | (−2p − C_J)·√n·e^{−x} | S₆·√n·e^{−x} | (−2p − C_J − S₆)·n·e^{−x} | (−2p − C_J − C⁽⁶⁾_{J₆})·e^{−3x/5}, J₆ = 1, 2, 3, 4, 10 |
|---|---|---|---|---|
| 400 | 0.336299 | 0.337341 | −0.021 | −0.0008, 0.0036, 0.0038, 0.0038, 0.0038 |
| 401 | 0.477783 | 0.518358 | −0.813 | −0.0298, −0.0294, −0.0297, −0.0298, −0.0298 |
| 900 | −0.066409 | −0.071297 | 0.147 | 0.0092, 0.0153, 0.0159, 0.0160, 0.0160 |
| 1600 | 0.470265 | 0.476031 | −0.231 | −0.0311, −0.0110, −0.0103, −0.0103, −0.0103 |
| 1601 | 0.433470 | 0.432245 | 0.049 | 0.0066, 0.0159, 0.0156, 0.0155, 0.0155 |
| 1602 | −0.040607 | −0.046931 | 0.253 | 0.0342, 0.0234, 0.0224, 0.0223, 0.0223 |
| 1603 | −0.480809 | −0.478835 | −0.079 | −0.0107, −0.0308, −0.0316, −0.0316, −0.0316 |
| 1604 | −0.429212 | −0.428421 | −0.032 | −0.0043, −0.0138, −0.0135, −0.0134, −0.0134 |
| 1605 | 0.053793 | 0.053528 | 0.011 | 0.0014, 0.0120, 0.0131, 0.0132, 0.0132 |
| 3600 | −0.258167 | −0.258987 | 0.049 | 0.0432, 0.0150, 0.0110, 0.0107, 0.0106 |
| 3601 | −0.524469 | −0.526828 | 0.142 | 0.125, −0.0086, −0.0133, −0.0134, −0.0134 |
| 6400 | 0.478674 | 0.480317 | −0.131 | −0.954, −0.0370, −0.0038, −0.0026, −0.0026 |
| 6401 | 0.049695 | 0.051594 | −0.152 | −1.10, −0.0124, 0.0047, 0.0043, 0.0042 |
| 6402 | −0.429168 | −0.428910 | −0.021 | −0.150, 0.0271, 0.0109, 0.0094, 0.0093 |

e^{3x/5} = e^{√(Vn)/5} is the size of the terms of the tenth roots of unity (the next roots at which P is large: the orders 2 modulo 4). After the series of the sixth roots the rest is of this size and no longer changes with J₆ from 4 to 10.

(c) The circle outside the sector at q = −1, computed directly: R_Σ(n) = (1/2π)∫_{|θ−π| ≥ Σt} (−2P)e^{nt−inθ}dθ by Gauss–Legendre quadrature in double precision (so −2p(n) = R_Σ(n) + the arc of −2P). By the proof of Theorem 234, R_Σ(n) = C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}e^{x}). In units of e^{x}/√n:

| n | Σ | R_Σ | R_Σ − C⁽⁶⁾_J, J = 1, 2, 3, 6 |
|---|---|---|---|
| 1600 | 20 | 0.460852 | −1.5·10⁻², −1.1·10⁻², −1.1·10⁻², −1.1·10⁻² |
| 1600 | 40 | 0.470309 | −5.7·10⁻³, −2.0·10⁻³, −1.9·10⁻³, −1.9·10⁻³ |
| 1600 | 60 | 0.469568 | −6.5·10⁻³, −2.7·10⁻³, −2.6·10⁻³, −2.6·10⁻³ |
| 6400 | 20 | 0.484086 | 3.8·10⁻³, 5.3·10⁻³, 5.4·10⁻³, 5.4·10⁻³ |
| 6400 | 40 | 0.478676 | −1.6·10⁻³, −6.2·10⁻⁵, −4.9·10⁻⁶, −2.9·10⁻⁶ |
| 6400 | 60 | 0.478673 | −1.6·10⁻³, −6.5·10⁻⁵, −7.7·10⁻⁶, −5.8·10⁻⁶ |
| 6401 | 20 | 0.044368 | −7.2·10⁻³, −5.3·10⁻³, −5.3·10⁻³, −5.3·10⁻³ |
| 6401 | 40 | 0.049693 | −1.9·10⁻³, −2.3·10⁻⁵, 5.9·10⁻⁶, 5.2·10⁻⁶ |
| 6401 | 60 | 0.049697 | −1.9·10⁻³, −2.0·10⁻⁵, 9.2·10⁻⁶, 8.4·10⁻⁶ |

With Σ = 40 and 60 the differences fall with J as the theorem says, down to the size of the tenth roots (5·10⁻⁶ at n = 6400). With Σ = 20 the edge of the sector is visible at these n: its relative size is e^{−0.0029/t} times powers of t, and t = 0.0021 at n = 6400. Theorem 234 with Σ = 20 is an asymptotic statement that these n do not show.

**Observation M88 (what the cut at q = −1 needs at this radius; the numbers verified, not certified; the conclusions heuristic).** Notation of v218: f = A₁ − Φ_i, û = u + π/2, G_i = [−1.42, 0.55] × [−1.1, 1.0], γ the gain of Lemma P270 of v218, R the radius of the disc on which 𝔟_i is analytic.

(a) *The gain.* In Lemma P271 (b) of v218 the remainder is C·t^{−C}|e^{A₁/τ}|e^{−γ/|τ|}, and |e^{A₁/τ}| = e^{Vσ/(2tm²)}. With e^{nt} = e^{V/(36t)} the exponent Vσ/(2m²) − γ/m + V/36 has to be below V/18, that is

    γ > V·(σ/(2m) − m/36).

The right side is largest at σ = 2.494, where it is 0.3953, and positive up to σ = 17.94. v218 has γ ≤ 0.334, R = 0.385, and the range 0.4 ≤ σ ≤ 8. The form of Lemma P250 of v212 (gain 0.157 in ϰ) suffices up to σ = 0.373 only, below the left end 0.4 of v218.

(b) *The boundary of larger rectangles* (smallest |f| on each side, 1500 points a side; the winding number of f along the boundary is 2 in every case):

| rectangle | left | bottom | right | top | π × distance to the branch point û = 0 |
|---|---|---|---|---|---|
| [−1.42, 0.55] × [−1.1, 1.0] (v212, v218) | 0.3866 | 0.4286 | 0.4655 | 0.4807 | 0.4737 |
| [−1.43, 0.55] × [−1.1, 1.0] | 0.3948 | 0.4286 | 0.4655 | 0.4807 | 0.4423 |
| [−1.44, 0.55] × [−1.1, 1.0] | 0.4029 | 0.4286 | 0.4655 | 0.4807 | 0.4109 |
| [−1.45, 0.55] × [−1.1, 1.0] | 0.4111 | 0.4286 | 0.4655 | 0.4807 | 0.3795 |
| [−1.48, 0.55] × [−1.1, 1.0] | 0.4354 | 0.4286 | 0.4655 | 0.4807 | 0.2852 |
| [−1.48, 0.55] × [−1.2, 1.0] | 0.4354 | 0.5017 | 0.4655 | 0.4807 | 0.2852 |
| [−1.52, 0.55] × [−1.4, 1.0] | 0.4675 | 0.6621 | 0.4655 | 0.4807 | 0.1596 |

The last column: the singularities in s of the second factor E_i(û, s) of the Laplace form are the points πn(û − 2πk) (Lemma P268 of v218), and Lemma P248 (c) of v212 uses E_i on the product Ḡ_i × {|s| ≤ 0.4}, which needs π × (the distance of G_i to û = 0) > 0.4.

(c) *Two ways* (heuristic). With the left side at −1.44 the lemmas of v212 keep their form: boundary 0.4029, the product domain up to 0.4109, needed 0.3953, so the margins are 0.0076 and 0.0156; the constants that use the distance 0.1507 of G_i to the branch point (in v212, and in step 5 of the proof of Lemma P270 of v218) change. Or the product domain is replaced by the condition |s| < π|û| at each point: in the convolution that defines 𝔟_i(ξ) the point u has |f(u)| = ϑ|ξ| and s = (1 − ϑ)ξ, so only |s| ≤ R − |f(u)| occurs. On grids of the last three kinds of rectangles the smallest value of π|û| − (R − |f(u)|) over the points with |f(u)| ≤ R is 0.519 (R = 0.40, left side −1.44), 0.436 (R = 0.43, −1.48, bottom −1.2) and 0.358 (R = 0.46, −1.52, bottom −1.4) *(stress test 24 Dec 2026, round 25a: on a finer grid the last two are 0.433 and 0.355; grid values, an upper bound of the minimum; the conclusion is unchanged)*. So a radius up to about 0.46 seems reachable, at the price of restating Lemma P246 (a) of v211, Lemma P248 (c) of v212 and Lemma P269 (a) of v218. (Done in v222 in the second way: the radius 0.48 with the rectangle [−1.54, 0.75] × [−1.4, 1.2], certified; Theorem 235 there.)

(d) *What else a proof of (ii) of Corollary 88 by the method of v218 would need* (heuristic list): the Laplace form in the direction of τ (Lemma P270) for about 0.37 ≤ σ ≤ 18 in the place of 0.4 ≤ σ ≤ 8 (the sector lemmas of v217 hold for every fixed Λ, Lemma P267 there, so they need nothing); a new contour, because the points of the contour of v218 have |f| = 0.3752, 0.375 and ≥ 0.3738, below the gain 0.3953 (the inequalities (e1) to (e3) of Lemma P269 fail at σ = 2.5); a sharper form of Lemma P266 of v217 for the side where the exponential is small (bound 0.035, needed below V/36 = 0.0282; the largest value on the grid of v217 was 0.0263; done in v223, Lemma P283: 0.0265). And the cut cannot be made with one number of terms for the whole arc (v223, Observation M89): two cuts are needed. (All of this is carried out in v225.)

| quantity | value | where |
|---|---|---|
| Lemma P277: largest deviation / log(2/t) | 0.26; Lemma P274 (a) of v220 at k ≤ 9, σ ≤ 70: 1.05 | part A |
| largest cell bound for E⁺, \|σ\| ≤ 70 | 0.0191 (at the cell σ = 16.04, Y = 0.261, where the value is 0.0133; the largest value of E⁺ is 0.01358, at σ ≈ 18.3, Y ≈ 0.227, found by the check and by stress test 25a; corrected 24 Dec 2026) | part B |
| largest cell bound for E⁻, 20 ≤ \|σ\| ≤ 70 | 0.0271 (largest value 0.0253 at σ = 20, Y = 0.0555) | part B |
| largest cell bound for E⁻, 3.86 ≤ \|σ\| ≤ 70 | 0.1329 (largest value in the range √15 ≤ \|σ\| ≤ 70: 0.12662, at σ = √15; corrected 24 Dec 2026 after stress test 25a, the printed 0.1270 at σ = 3.86 lies just outside the range) | part B |
| \|C⁽⁶⁾₁(n) − S₆(n)\|·√n·e^{x}, n < 400 | at most 0.527 | part C |
| the bounds of Lemma P279 (b), units 1/t | 0.0235, 0.01645 (crude); 0.02, 0.0275, 0.015, 0.01974 (sharp); V/36 = 0.028193 | part E |
| exponents of Theorem 234 | 0.055693 (outside), 0.0482 (v₁ at −1), 0.0304 (v₁ at ζ), 0.0423 (𝔈), 0.0428 (the rays of ℋ); V/18 = 0.056386 | part E |

---

## 7. Remarks

1. **What is new and what is not.** Prior work, found on 12 Dec 2026 (v224 §3): Kalita, Kundu, Storzer and Wang (arXiv:2607.01210, Theorem 4.2) have the leading behaviour of P at the roots of unity of the orders 2 modulo 4, so at the sixth roots, on rays, with constants given by sums with Dedekind sums, and they name the sixth roots as the largest contribution after q = −1 (size e^{√(Vn)/3}); Corollary 87 at the first order is theirs. They do not state the term S₆(n) or a series. The term S₆(n) is the leading term of the series of the sixth roots, which v219 (remark 3) and v220 (open item 2) named and did not evaluate; its constants are those of Theorem 229 of v216 and of v48 §4. New here: the proof that this series is the contribution of the circle outside the arc at q = −1 (Theorem 234), the bounds at the level V/36 (Lemma P279), and the numbers of Observation M87, which show the rest at the size of the tenth roots.

2. **How thin the margins are.** The bound for P outside the sectors is 0.0275 against the threshold 0.02819; with Σ = 20 the error e^{0.988x} is exponentially small only for n far beyond the tested range. A wider sector at q = −1 makes this better (0.0189 at σ = 30, 0.0087 at σ = 70 by the numbers of §2), but then the open statement (ii) concerns a longer arc.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the circle of v218 to v220, t = √V/(4√n), for the level of the sixth roots | there e^{nt} = e^{V/(16t)} and e^{√(Vn)/3} = e^{V/(12t)}, so P would have to be below e^{V/(48t)} = e^{0.0211/t} outside the sector at −1; the measured sizes are 0.0277 at σ = 20 and 0.0189 at σ = 30, so the sector would have to reach about σ = 27; and the saddles of the sixth roots are not on that circle | the radius √V/(6√n): threshold V/36, sector from 18 on |
| Lemma P276 of v220 at the new radius, unchanged | its bounds 0.03 (E⁺), 0.0457 and 0.0336 (crude, k = 6 and 7), 0.0548 (crude, k = 1, σ ≥ 30) are above V/36 = 0.0282 | E⁺ ≤ 0.02 certified anew (the cells gave 0.0191 already in v220); the sharp bound for k ≤ 9 and \|σ\| ≤ 70 |
| a sector of the width 18 at q = −1 | max_Y E⁻ is 0.02815 at σ = 18 and 0.02739 at σ = 18.5; V/36 = 0.02819 | no room for the cells; 20 is used |
| the test of Theorem 234 with Σ = 20 at n ≤ 6401 | R₂₀ − C⁽⁶⁾ is 5·10⁻³ in units of e^{x}/√n, with Σ = 40: 3·10⁻⁶ | the edge of the sector has the relative size e^{−0.0029/t}; the test is made with Σ = 40, 60 |
| the left side of G_i at −1.45, with Lemma P248 (c) of v212 as it stands | boundary 0.4111, but π × 0.1208 = 0.3795 < 0.3953: the product domain Ḡ_i × {\|s\| ≤ 0.4} is lost | −1.44 fits narrowly, or the condition at each point (Observation M88 (c)) |
| the contour of Lemma P270 of v218 with the gain 0.3953 | (e1) asks Re(e^{−iφ}f(x_♭)) ≥ γ + 0.016, and \|f(x_♭)\| = 0.3752 | the contour has to be drawn again further out |

4. **For the second instance.** Lemma P280 (the residues of (−1)^kζ^{k²} modulo 3 and the constant −i/√3). In Theorem 234: the sign and the side of the two exponentials (d⁻ with e^{−iV/(18τ)} for σ ≤ 0, that is θ ≥ π/3); the completion of the half segments to the path ℋ; that the conjugate sector gives the conjugate. The case list of Lemma P279 (b). An own computation of S₆ against p(n). Theorem 229 of v216 itself is not yet checked.

---

## 8. Open

1. **The arc at q = −1 at the level of the sixth roots**: statement (ii) of Corollary 88. With it, −2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}).
2. **The certified radius**: one of the two ways of Observation M88 (c), as a first step towards 1 (done in v222: 0.48).
3. **The terms of the tenth roots** in p(n) (the size of the rest in Observation M87), and those of the eighth roots in V₁(n).
4. **A check of v216 and v218** by the second instance.

---

## Scripts

`psi_star/v221/sixth.py` with `run_log.txt` (11 checks, 90 seconds; python-flint, numpy, mpmath), `psi_star/v221/README.md`.
