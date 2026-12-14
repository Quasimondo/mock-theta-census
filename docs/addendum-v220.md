# Mock theta search: addendum v220 (Conjecture 2 of the note on the odd-even partitions, with the series cut: −2p(n) = C_J(n) + O(e^{0.4999√n}) and c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n}); the proof bounds the series P and v₁ on the circle by their partial products)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v219.md`. Task: one of the two equivalent statements of Corollary 84 of v219.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v220/check_v220.py`, own code (mpmath, numpy); nothing from the scripts of v220; 150 seconds). The proofs of **Lemmas P274, P275, P276**, **Theorem 233** and **Corollaries 85, 86** were read; no gap. Tested: the identity **(L1)** with P from its definition, exact to q³⁰⁰⁰; **Lemma P274** (a) at the 20 roots e^{iπh/k}, k ≤ 5 (the left side at most 0.235·log(2/t)), (b) at most 0.173·log(2/t), and ν = k, ε = (−1)^{h+k}; **Lemma P275** (c) (the maximum π²/20 at Y = 2 log φ, Li₂(φ^{−2})), the two forms of E^± at three points, and (a), (b) on grids of the integral forms with the derivative bounds of the proof for the cells: E⁺ ≤ 0.0175 < 0.03 and E⁻ ≤ 0.0525 < 0.058 for 10 ≤ σ ≤ 30 (largest value 0.0505 at σ = 10, as in the text); **Lemma P276**: t·log|P| at ζ = −1, σ = 10 to 30 as in the text (0.0534 to 0.0189), near ±i, at e^{iπ/3}, and t·log|v₁| near 1 (0.0014 to 0.0020); the scan of 0 ≤ θ ≤ π − 10t at t = 0.004 (largest t·log|P| = 0.0550 at the end); **Corollary 86** (a): t·log(2|P|) ≤ 0.004 near ±i; the exponents of Theorem 233 (V/16 + 0.058 = 0.12143 < x\*, the crude constants 0.0457, 0.0548); **Theorem 233** and **Corollary 85** against the exact numbers of my check of v219: −2p − C_J and (−1)ⁿV₁ − C⁽⁴⁾_{J₄} are of the size e^{√(Vn)/3} or less at n = 1600 to 6401. One number of the text differs: the largest value of E⁺ is 0.01358 at σ = 18.24, Y = 0.228 (mpmath, both forms), not 0.0133 at σ = 15.84, Y = 0.265 (a smaller local maximum, 0.01324); the bound 0.03 holds with room.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script: ball arithmetic at grid points and proved Lipschitz bounds), **proved, given …**, **classical**, **literature**, **verified**.

Notation. As in v218, v219: 𝒪, θ₄, c(n), V = Cl₂(π/3), τ = t(1 + iσ), τ₁ = 1 + iσ, C_J(n) (the series at q = −1 cut after J terms), C⁽⁴⁾_J(n) (the series of the fourth roots), J = ⌊√n/2⌋, J₄ = ⌊√n/8⌋. Ramanujan's two identities ((1.10), (1.11) of Andrews; **literature**, quoted in v46, verified as power series to q⁶⁵⁰⁰ in v219):

    v₁(q) = Σ_{m≥0} q^{m(m+1)/2}/(−q²; q²)_m = Σ V₁(n)qⁿ,    P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m} = Σ p(n)qⁿ,    θ₄(q)·𝒪(q) = v₁(−q) − 2P(q).        (L1)

S(t, β) is the majorant of Lemma P186 of v189. Two functions of Y ≥ 0 and σ:

    E⁺(Y; σ) = −Y²/8 − ½·Re[(Li₂(−e^{−Yτ₁}) + π²/12)/τ₁] = −Y²/8 − ½∫₀^Y log|1 + e^{−xτ₁}|dx,
    E⁻(Y; σ) = −Y²/8 + ½·Re[(π²/6 − Li₂(e^{−Yτ₁}))/τ₁] = −Y²/8 − ½∫₀^Y log|1 − e^{−xτ₁}|dx

(the two forms agree because d/dx Li₂(∓e^{−xτ₁}) = τ₁·log(1 ± e^{−xτ₁})); both are even in σ. C denotes constants that may change from line to line.

---

## 0. Summary

1. **Theorem 233 (the coefficients of P; proved (computer-assisted), given (L1), the proof of Theorem 231 of v218 and Lemma P276; §3).** With J = ⌊√n/2⌋: −2·p(n) = C_J(n) + O(e^{0.4999·√n}).
2. **Corollary 85 (Conjecture 2 with the series cut; proved, given Theorem 233, (L1) and Theorem 232 of v219; §4).** (a) c(n) = C_J(n) + (−1)ⁿV₁(n) + O(e^{0.4999√n}). (b) (−1)ⁿV₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n}). Here 0.4999 < √V/2 = 0.50372, the exponent of V₁(n). These are the two statements of Conjecture 2 of the note, with the divergent series C(n) cut after ⌊√n/2⌋ terms; (b) is a series for V₁(n) of which Theorem 1.3 of Folsom, Males, Rolen and Storzer gives the first term.
3. **The idea.** The denominators of P are products of the factors 1 + q^{odd}, which are small only near the roots of unity of the orders 2, 6, 10, …; those of v₁ are products of 1 + q^{even}, small only near the orders divisible by 4. So near q = ±i the series P is bounded term by term, and near q = 1 the series v₁ is. By (L1), −2P = θ₄·𝒪 − v₁(−q): near q = −1 the function v₁(−q) is negligible and θ₄·𝒪 is known (v218); everywhere else P itself is small. No expansion of P or v₁ is needed.
4. **Lemma P274 (the partial products near a root of unity; proved; §1)**: −Σ_{k<M} log|1 + q^{2k+1}| = Re[(Li₂(ε) − Li₂(εe^{−2νMτ}))/(2ν²τ)] + O(log(1/t)) for q = ζe^{−τ}, uniformly in M. **Lemma P275 (two inequalities; proved (computer-assisted); §2)**: E⁺ ≤ 0.03 for |σ| ≤ 30, E⁻ ≤ 0.058 for 10 ≤ |σ| ≤ 30, and E⁻ ≤ π²/20 always. **Lemma P276 (P and v₁ on the circle; §2)**: |v₁(e^{−τ})| ≤ C·t^{−C}e^{0.03/t} for |σ| ≤ 30, and |P(q)| ≤ exp(0.058/t + …) outside the sector of the width 10 at q = −1.
5. **Corollary 86 (v₁ and θ₄·𝒪 near q = ±i; proved, given Lemma P276 and (L1); §4).** For q = ±i·e^{−τ}, |σ| ≤ 30: |v₁(−q) − θ₄(q)𝒪(q)| ≤ C·t^{−C}e^{0.0075/t}, while both functions have the size e^{Vσ/(8t(1+σ²))}. So the expansion of v₁ at ±i (Theorem 1.2 of Folsom, Males, Rolen and Storzer) is that of θ₄·𝒪 (v215, v219), to every order and with the bounds of Lemma P273 of v219.
6. **Numerics (§5).** At t = 0.002: t·log|P| is 0.0534 at the edge of the sector at −1 (bound 0.058), 0.0000 near ±i, at most 0.021 near the sixth roots; t·log|v₁| ≤ 0.002 near q = 1. For the coefficients see v219, part D: at n = 6400, −2p − C_J = 0.006·e^{√(Vn)/3}.
7. **Prior work (found on 12 Dec 2026; read in full; v224 §3).** The leading term of p(n) is Theorem B of Kalita, Kundu, Storzer and Wang (arXiv:2607.01210, July 2026) for their series v₄ = 1 − P; they also have the leading behaviour of P at every root of unity on rays (bounded at the orders not 2 modulo 4; compare Lemma P276). Theorem 233 adds every order, the cut series, bounds on the whole circle and the error exponent 0.4999 < √V/2; its leading term is not new.
8. **What is not proved.** The true size of the error (numerically e^{√(Vn)/3} for p(n), the sixth roots; v221 gives the term S₆(n) and proves it up to the arc at q = −1, Theorem 234 there); Conjecture 3 of the note; and everything here rests on v218, which is not yet checked.

---

## 1. The partial products

**Lemma P274 (proved).** Let ζ be a root of unity, ν the order of ζ², ε = (−1)^ν·ζ^ν (it is 1 or −1), and σ_max > 0. There is a constant C such that for q = ζe^{−τ}, τ = t(1 + iσ), 0 < t ≤ ½, |σ| ≤ σ_max and every integer M ≥ 0:

(a) |−Σ_{k=0}^{M−1} log|1 + q^{2k+1}| − Re{[Li₂(ε) − Li₂(ε·e^{−2νMτ})]/(2ν²τ)}| ≤ C·log(2/t);

(b) if ζ = 1: |−Σ_{k=1}^{M} log|1 + q^{2k}| − Re{[−π²/12 − Li₂(−e^{−2Mτ})]/(2τ)}| ≤ C·log(2/t).

For ζ = e^{iπh/k} with coprime h, k: ν = k and ε = (−1)^{h+k}; ε = 1 exactly when h and k are odd, that is when the order of ζ is 2 modulo 4.

*Proof.* (a) −log|1 + w| = Re Σ_{j≥1} (−1)^jw^j/j for |w| < 1, so the sum is Re Σ_j ((−1)^j/j)·q^j(1 − q^{2jM})/(1 − q^{2j}) (absolutely convergent). *The terms with ν | j,* j = νl: q^{2j} = e^{−2νlτ} and (−1)^jq^j = ε^l e^{−νlτ}, so the term is (ε^l/(νl))(1 − e^{−2νlMτ})/(2 sinh(νlτ)). Write 1/(2 sinh(y/2)) = 1/y + ρ(y), y = 2νlτ. The part with 1/y sums to [Li₂(ε) − Li₂(εe^{−2νMτ})]/(2ν²τ). ρ is analytic near 0 with |ρ(y)| ≤ |y| for |y| ≤ 1; its poles are the points 2πik, k ≠ 0, and |sinh(y/2)| ≥ sinh(Re y/2); when Im(y/2) = νltσ is within 1 of some πk, k ≠ 0, then Re(y/2) ≥ (π − 1)/σ_max, and otherwise |sinh(y/2)| ≥ c for |y| ≥ 1; so |ρ(y)| ≤ C·min(|y|, 1), and |ρ(y)| ≤ Ce^{−Re y/2} + 1/|y| for |y| ≥ 1. Hence Σ_l (2/(νl))|ρ(2νlτ)| ≤ C. *The terms with ν ∤ j:* q^{2j} = ζ^{2j}e^{−2jτ} with ζ^{2j} ≠ 1, a ν-th root of unity. If 2jt|σ| ≤ π/ν, the argument of q^{2j} is at least π/ν away from 2πℤ and |1 − q^{2j}| ≥ sin(π/ν) (or ≥ 1); otherwise 2jt > π/(νσ_max) and |1 − q^{2j}| ≥ 1 − e^{−π/(νσ_max)}. So these terms are at most (C/j)e^{−jt}, and their sum is at most C·log(2/t).

(b) The sum is Re Σ_j ((−1)^j/j)(1 − e^{−2jMτ})/(e^{2jτ} − 1), and 1/(e^y − 1) − 1/y is bounded on the sector by the same argument, with the decay e^{−Re y} + 1/|y| for |y| ≥ 1; Σ_j (1/j)·C over j ≤ 1/t is C·log(2/t). ∎

*Check* (script, part A). For the eight roots ζ = e^{iπh/k} with k ≤ 5, t = 0.004 and 0.001, σ = 0, 3, −12, 30 and Mt = 0.05, 0.3, 1, 3: the left side of (a) is at most 0.24·log(2/t); that of (b) at most 0.18·log(2/t).

---

## 2. The two inequalities and the bounds on the circle

**Lemma P275 ((a), (b) proved (computer-assisted): part B of the script; (c) proved).** For all Y ≥ 0:

(a) E⁺(Y; σ) ≤ 0.03 for |σ| ≤ 30;

(b) E⁻(Y; σ) ≤ 0.058 for 10 ≤ |σ| ≤ 30;

(c) E⁻(Y; σ) ≤ π²/20 for all σ.

*Proof.* (c) |1 − e^{−xτ₁}| ≥ 1 − e^{−x}, so E⁻(Y; σ) ≤ E⁻(Y; 0) = −Y²/8 + ½(π²/6 − Li₂(e^{−Y})) =: e(Y). e is concave, and e′(Y) = −Y/4 − ½log(1 − e^{−Y}) vanishes where (1 − y)² = y for y = e^{−Y}, that is y = φ^{−2} with the golden ratio φ; Li₂(φ^{−2}) = π²/15 − log²φ (**classical**) gives e = −log²φ/2 + ½(π²/10 + log²φ) = π²/20.

(a), (b) By the integral forms, |∂E^±/∂Y| ≤ Y/4 + ½·max(log 2, −log(1 − e^{−Y})) (because 1 − e^{−Y} ≤ |1 ± e^{−Yτ₁}| ≤ 2) and |∂E^±/∂σ| ≤ ½∫₀^Y x·e^{−x}/(1 − e^{−x})dx ≤ Y/2. For Y ≤ 0.01: E^± ≤ ½∫₀^Y −log(1 − e^{−x})dx ≤ 0.0281. For Y ≥ 2.62: E^± ≤ −Y²/8 + π²/12 < 0. In between, the script evaluates E^± in ball arithmetic at the corners of the cells [σ_j, σ_j + 0.02] × [Y_k, 1.015·Y_k] (σ_j = 0.02·j < 30, Y_k = 0.01·1.015^k) and adds the two bounds for the variation in the cell: for E⁺ the largest result is 0.0191 (the largest value itself is 0.0133, at σ = 15.84, Y = 0.265); for E⁻ and σ ≥ 10 it is 0.0534 (value 0.0504 at σ = 10, Y = 0.108). Both functions are even in σ. ∎

For large |σ|, max_Y E⁻ is close to Vσ/(2(1 + σ²)), the exponent of the true size of θ₄·𝒪 near q = −1: far from the real axis the largest term of P decides.

**Lemma P276 (proved, given Lemmas P274, P275 and Lemma P265 of v217).** There are t₀, C such that for 0 < t ≤ t₀:

(a) for q = e^{−τ} with |σ| ≤ 30: |v₁(q)| ≤ C·t^{−C}·e^{0.03/t};

(b) for q = e^{−t+iθ} with |θ − π| ≥ 10t (modulo 2π): |P(q)| ≤ exp(0.058/t + C·t^{−1/2}log(1/t)).

*Proof.* (a) |v₁(q)| ≤ Σ_m e^{−tm(m+1)/2}·Π_{k≤m} |1 + q^{2k}|^{−1}. By Lemma P274 (b) the m-th term is at most (2/t)^C·exp(E⁺(X; σ)/t) with X = 2mt (−tm²/2 = −X²/(8t), and Re[·/(2τ)] = Re[·/τ₁]/(2t)). By Lemma P275 (a) each term is at most (2/t)^Ce^{0.03/t}; for X ≥ 3, E⁺ ≤ −X²/8 + π²/12 < −0.3, and there are at most 2/t terms with X < 3.

(b) |P(q)| ≤ Σ_{m≥1} e^{−2tm²}·e^{L_{2m}}, L_M = −Σ_{k<M} log|1 + q^{2k+1}|. Let N = ⌊t^{−1/2}⌋ and h/k with 1 ≤ k ≤ N, (h, k) = 1, |θ/π − h/k| ≤ 1/(kN); ζ = e^{iπh/k}, q = ζe^{−τ}, σ = (πh/k − θ)/t.

*The crude bound.* |L_M| ≤ Σ_j (2/j)e^{−jt}/|1 − q^{2j}| ≤ 2S(t, 2θ) ≤ π²/(3k²·2t(1 + σ²)^{1/2}) + C·t^{−1/2}log(1/t) (Lemma P265 of v217 with β = 2θ). So the exponent is at most π²/(6k²(1 + σ²)^{1/2}) in units of 1/t: at most 0.0457 if k ≥ 6, and at most 0.0548 if |σ| ≥ 30.

*The sharp bound,* k ≤ 5 and |σ| ≤ 30 (finitely many ζ; Lemma P274 (a) with σ_max = 30, ν = k): with X = 4mt, −2tm² = −X²/(8t), and e^{−2tm²+L_{2m}} ≤ (2/t)^C·exp(E^ε(kX; σ)/(k²t)), where E^ε is E⁺ for ε = −1 and E⁻ for ε = 1. If ε = −1: at most 0.03/k² (Lemma P275 (a)). If ε = 1 then k is odd: for k = 3, 5 at most (π²/20)/9 = 0.0548 (Lemma P275 (c)); for k = 1, ζ = −1 and |σ| ≥ 10 by the assumption, so at most 0.058 (Lemma P275 (b)). The sum over m as in (a). ∎

*Check* (script, part C). At t = 0.002: t·log|P(ζe^{−τ})| is 0.0534, 0.0449, 0.0364, 0.0277, 0.0189 at ζ = −1, σ = 10, 12, 15, 20, 30; between −0.003 and 0.0001 near ζ = 1; 0.0000 to 0.0001 near ζ = i; 0.0048, 0.0212, 0.0090 at the sixth root e^{iπ/3}, σ = 0, 1, 3.5. t·log|v₁(e^{−τ})| is 0.0014 to 0.0020 for σ ≤ 30. A scan of the arc 0 ≤ θ ≤ π − 10t at t = 0.004 in steps of 0.0005: the largest t·log|P| is 0.0550, at the end θ = π − 10t.

---

## 3. The theorem

**Theorem 233 (proved, given (L1), Theorem 231 of v218 with its proof, and Lemma P276).** With J = J(n) = ⌊√n/2⌋, as n → ∞:

    −2·p(n) = C_J(n) + O(e^{0.4999·√n}).

*Proof.* Cauchy's formula for −2P on the circle |q| = e^{−t}, t = √V/(4√n), with the exponents x of v218 (bounds C·t^{−C}e^{x/t} for an integrand including e^{nt} = e^{V/(16t)}; x\* = V/16 + 4V/65 = 0.125892, and C·t^{−C}e^{x\*/t} = O(e^{0.4999√n})).

*The arc |θ − π| ≤ 10t.* There −2P = θ₄·𝒪 − v₁(−q) by (L1). The integral of θ₄·𝒪 over this arc is treated in the proof of Theorem 231 of v218 (the sector at q = −1, with 10 in the place of Λ; the arc 8 ≤ σ ≤ 10 is bounded as the arc 8 ≤ σ ≤ Λ there): it is C_J(n) + O(t^{−C}e^{x\*/t}). And −q = e^{−τ} with |σ| ≤ 10, so |v₁(−q)| ≤ C·t^{−C}e^{0.03/t} (Lemma P276 (a)): x = V/16 + 0.03.

*The rest of the circle.* Lemma P276 (b): x = V/16 + 0.058 = 0.12143 < x\*. ∎

---

## 4. Consequences

**Corollary 85 (Conjecture 2 of the note, with the series cut; proved, given Theorem 233 and (L1); (b) also given Theorem 232 of v219).** With J = ⌊√n/2⌋ and J₄ = ⌊√n/8⌋:

(a) c(n) = C_J(n) + (−1)ⁿ·V₁(n) + O(e^{0.4999·√n});

(b) (−1)ⁿ·V₁(n) = C⁽⁴⁾_{J₄}(n) + O(e^{0.4999·√n}).

*Proof.* (a) c(n) = (−1)ⁿV₁(n) − 2p(n). (b) Corollary 84 of v219. ∎

The note states Conjecture 2 as c(n) = C(n) + (−1)ⁿV₁(n) + O(e^{c′√n}) with a c′ < √V/2, and −2p(n) = C(n) + O(e^{c′√n}), for the formal series C(n). (a) and Theorem 233 are these statements with C(n) cut after ⌊√n/2⌋ terms and c′ = 0.4999 (√V/2 = 0.50372). (a) does not use the analysis at q = ±i of v215 and v219; (b) does. In (b), the first term of C⁽⁴⁾ is the main term of Theorem 1.3 of Folsom, Males, Rolen and Storzer (Corollary 83 of v219); the terms of V₁(n) from the roots of the order 8 are far below the error.

**Corollary 86 (v₁ and θ₄·𝒪 near q = ±i, P and θ₄·𝒪 near q = −1; proved, given Lemma P276 and (L1)).** For 0 < t ≤ t₀:

(a) for q = ±i·e^{−τ}, |σ| ≤ 30: |v₁(−q) − θ₄(q)𝒪(q)| = 2|P(q)| ≤ C·t^{−C}·e^{0.0075/t};

(b) for q = −e^{−τ}, |σ| ≤ 30: |2P(q) + θ₄(q)𝒪(q)| = |v₁(e^{−τ})| ≤ C·t^{−C}·e^{0.03/t}.

*Proof.* (a) The sharp bound in the proof of Lemma P276 (b) with k = 2, ε = −1: 0.03/4. (b) Lemma P276 (a). ∎

So at q = ±i the expansion of v₁(−q) in powers of τ is that of θ₄·𝒪: at q = i it is (π/τ)^{1/2}·½(1 − i) times e^{iV/(8τ)}Σ_j d⁺_jτ^j for σ ≥ 0 and e^{−iV/(8τ)}Σ_j d⁻_jτ^j for σ ≤ 0 (Theorem 227 of v215), with the remainder bounds of Lemma P273 of v219. And at q = −1 the series P has the expansion of −½θ₄·𝒪.

---

## 5. Numerics and remarks

| quantity | value | where |
|---|---|---|
| Lemma P274: largest deviation / log(2/t) | 0.235 (a), 0.173 (b) | part A |
| largest cell bound for E⁺, \|σ\| ≤ 30 | 0.0191 (at the cell σ = 15.84, Y = 0.265, where the value is 0.0133; the largest value of E⁺ is 0.01358, at σ = 18.24, Y = 0.228, as the second instance found) | part B |
| largest cell bound for E⁻, 10 ≤ \|σ\| ≤ 30 | 0.0534 (largest value 0.0504 at σ = 10, Y = 0.108) | part B |
| max E⁻(Y; 0) | 0.493480220054 = π²/20 at Y = 2 log φ | part B |
| t·log\|P\| at t = 0.002, ζ = −1, σ = 10, 12, 15, 20, 30 | 0.0534, 0.0449, 0.0364, 0.0277, 0.0189 (Vσ/(2(1 + σ²)) = 0.0502, 0.0420, 0.0337, 0.0253, 0.0169) | part C |
| the same near i (σ = 0, 3, 8) and near e^{iπ/3} (σ = 0, 1, 3.5) | 0.0000, 0.0000, 0.0001; 0.0048, 0.0212, 0.0090 | part C |
| t·log\|v₁(e^{−τ})\|, σ = 0, 5, 10, 30 | 0.0014, 0.0014, 0.0014, 0.0020 | part C |
| scan of P on 0 ≤ θ ≤ π − 10t, t = 0.004 | largest 0.0550 at θ = π − 10t; 4V/65 = 0.06246 | part C |
| (−2p(n) − C_J(n))·e^{−√(Vn)/3}, n = 1600, 3600, 6400 | 0.0118, −0.0043, 0.00598 | v219, part D |
| ((−1)ⁿV₁(n) − C⁽⁴⁾_{J₄}(n))·e^{−√(Vn)/3}, the same n | −1.2·10⁻⁴, −1.2·10⁻⁴, −8.3·10⁻⁶ | v219, part D |

1. **Why this was overlooked.** v192, v218 and v219 name "the series P at q = ±i" as the missing input, as if an expansion of P there were needed. It is not: P has no small denominators at ±i, and a bound is all the circle method needs. In the conversation before this addendum I had said that v₁ at q = i has the same product as 𝒪 at q = −1; that was wrong (the base is q² = −Q, and Σ x^m/(−b; b)_m is not a product), and the route through v₁ was abandoned for the one through P.

2. **What limits the error.** As in v219: the arc 8 ≤ σ ≤ 10 at q = −1 and the cut there (x\*). The bound for P outside is 0.058 against 4V/65 = 0.0625. Numerically the error of Theorem 233 is of the size e^{√(Vn)/3}, the sixth roots (proved in v225, Corollary 91: −2p(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})); to prove that, one needs a better arc at q = −1 and, at the sixth roots, the expansions of v216 in the place of the bound π²/180 (the second is done in v221 on the circle of the radius √V/(6√n); the first is Corollary 88 and Observation M88 there, done in v225).

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| v₁ at q = i by the integral of v189 | (−q²; q²)_m = (Q; −Q)_m at q = ie^{−τ}; the generating series Σ x^m/(−b; b)_m is 1/(x; b)_∞ times 1 + 2Σ_k (−1)^k((b^{k+1}x; b)_∞ − 1), not a product | no Laplace form for v₁ as for 𝒪; not needed |
| the majorant 2S(t, 2θ) alone for P | near q = −1 at the distance σt it gives π²/(6(1 + σ²)^{1/2}), which is below 4V/65 only for \|σ\| ≥ 26 | the partial products near the roots with k ≤ 5 are needed (Lemma P274); with them the bound holds from \|σ\| = 8.1 on |
| the sector of the width 8 at q = −1 | max_Y E⁻ = 0.0629 at σ = 8, above 4V/65 = 0.0625 | the sector 10 is used; the arc 8 ≤ σ ≤ 10 is covered by v218 |

4. **For the second instance.** The identity (L1) and the definition of P (the product has 2m factors 1 + q^{2k+1}, k < 2m); Lemma P274 (the uniformity in M and σ); the bounds for the derivatives of E^± in Lemma P275; the case list of Lemma P276 (b), in particular that ε = 1 forces k odd; that the proof of Theorem 231 of v218 for the sector at −1 does not use the rest of the circle.

---

## 6. Open

1. **A check of v218.** Theorem 233 and Corollary 85 depend on Theorem 231 of v218 (the cut at q = −1), which is new and unchecked.
2. **The true error**: the terms of the sixth roots in p(n) (v221: the series C⁽⁶⁾ and its leading term S₆(n), proved up to the arc at q = −1) and of the eighth roots in V₁(n).
3. **Conjecture 3 of the note, and Conjecture 1 with every c > √V/2.**

---

## Scripts

`psi_star/v220/pbound.py` with `run_log.txt` (7 checks, 19 seconds; python-flint, numpy, mpmath), `psi_star/v220/README.md`.
