# Mock theta search: addendum v192 (the tetrahedron volume as the growth rate of an integer sequence, proved: the coefficients c(n) = Σ_j (−1)^j·OE(n − j²) of θ₄(q)·𝒪(q) are (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Vn)}·[cos(√(Vn) + π/4) + O(n^{−1/2})], V = Cl₂(π/3), with an expansion to every order and no integral left in the statement; this is the first half of Conjecture 2 of the note, and the second half, on the coefficients of Ramanujan's P(q), follows from it with two results of the literature)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v191.md`. Task: Conjecture 2 of `docs/odd-even-partitions-note-v4.md` (v47), with the tools of v189 and v190. In Conjecture 1 the parity term stands below a main term, and what is proved is relative to an arc integral. In Conjecture 2 the factor θ₄ removes the main term.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v192/check_v192.py`, own code from the text; nothing from `theta.py` or `v190/recipe.py` (the b_j from my own implementation of the recipe in `psi_star/v190/check_v190.py`); 41 seconds; 14 checks). The integers: c(n), V₁(n) and p(n) for n ≤ 6401 from their series; c begins 1, −1, −2, 2, −2, 4, −3, 5, −5, 3; (L1) c(n) = (−1)ⁿV₁(n) − 2p(n) holds for every n ≤ 6401; (L2) as seen, |V₁(n)| < e^{0.52√n} for 400 ≤ n ≤ 6401 and log|V₁(n)|/√n = 0.397, 0.424, 0.450 at n = 1600, 3200, 6400. **Lemma P198**: Jacobi's transformation for θ₃, θ₄ at three τ to 100 digits, and the two bounds. **Lemma P199**: (a), (c) the series, I_{−j−1/2} and cosh forms and the relation with K_{j+1/2}; (b) at n = 100 the segment differs from 𝔅^{½}_j by 2.8·10⁻⁴, 1.1·10⁻⁵, 8.8·10⁻⁸ times e^{√(Vn)} (j = 0, 2, 5), as in the text. **Theorem 201**: the arc at q = 1, t·log|θ₄𝒪| ≤ −0.038 at the points computed (σ from −3 to λ, t = 0.04, 0.02); the bounds 0.482 (1 ≤ |s| ≤ 2) and 0.305 (2 ≤ |s| ≤ λ) taken from the proof of Lemma P187 (d), on a grid (largest values 0.457 and 0.244), and the exponents 0.9053, 0.798, 0.75, 0.7422 in units of √(Vn); against the integers, the column for J = 1 and all quotients for J = 1 to 10 at n = 100 … 6401 are those of the table of §2, to the digits printed. **Corollary 52**: max log|c(n)|/√n over 6000 ≤ n ≤ 6401 is 0.949 (below √V by the factor n^{−1/2}); (−1)ⁿc(n) changes its sign 11 times between n = 2000 and 6401, where the frequency √V/(2π) in √n predicts 11.3. **Corollary 53**: (c − C₁₄)/((−1)ⁿV₁) = 0.99898, 0.99832, 1.00007, 1.00053, 1.00681 and (−2p − C₁₄)/amp = 1.3·10⁻¹², 1.2·10⁻¹², −2.3·10⁻¹⁷, −2.4·10⁻²¹, 2.5·10⁻²¹ at n = 1600, 1601, 3200, 6400, 6401, as in the text. The proofs were read: the three pieces of the arc at q = 1 (the factor e^{−π²/(4t(1+σ²))} of θ₄ against e^{A₀/(t(1+σ²))}, e^{0.482/t} and e^{0.305/t}), the arc at q = −1 with θ₃ = (π/τ)^{1/2}(1 + ϑ) and the error O(t^{J+1}e^{V/(2t)}), the contour of Lemma P199 (b) off the cut of τ^{j−1/2}, and the case J = 1 (m!Γ(m + ½) = (2m)!√π/4^m, 2√(A₁n) = (1 + i)√(Vn)). No gap found. Corollary 53 rests on (L1) and (L2) of the literature, as labelled; (L1) is verified here for n ≤ 6401, (L2) only seen numerically. No slips of my own.

**Stress test (round 17)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v17_neon.md`, script `psi_star/v192/stress_v17_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 201, Corollaries 52–53, and Lemmas P198–P199. Certified Arb-ball audit found two harmless wrong-way printed intermediate roundings in Theorem 201 (both tightened conservatively in place 10 Dec 2026; the true unrounded bound `(V/4 + 0.151)·2/V = 0.797554…√(Vn) < 0.798·√(Vn)` already held strictly). Lemma P198 holds right at `y = Re(1/τ) = 1` (`|ϑ|/e^{−π²} = |θ₄|/scale = 2.000000 ≤ 3`). Exact integers `OE(n), c(n), V₁(n), p(n)` and `(L1)` verified identically to `n = 10 001` (`(L2)`: `max log|V₁(n)|/√n = 0.4583 < 0.52`); Theorem 201 and Corollary 53 hold at `n = 10 000, 10 001` and the adversarial near-zero `n = 9496` (`|cos(√(Vn) + π/4)| = 2.04·10⁻³`), with `−2p(n)` matching `C₂₀` to `2.4·10⁻²⁸` and `(c − C₂₀)/((−1)ⁿV₁) = 1.000002` at `n = 10 000`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **literature** (a published result, quoted), **verified** (numerically).

Notation. As in v189 and v190: 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m = Σ_n OE(n)qⁿ; q = e^{−τ}, τ = t(1 + iσ); g_c(τ), with g₁(τ) = 𝒪(e^{−τ}) and 𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ); V = Cl₂(π/3) = 1.0149416064, √V = 1.0074431; λ = √15; t_n = (V/(4n))^{1/2}; A₀ = π²/20, A₁ = iV/2; b_j the coefficients of Lemma P192 of v190 (b₀ = 1, b₁ = −(17√3/216)i, …; equal to the β_j of v45 for j ≤ 20). θ₃(q) = Σ_{k∈ℤ} q^{k²}, θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²} = θ₃(−q). New here:

    θ₄(q)·𝒪(q) = Σ_n c(n)qⁿ,   c(n) = Σ_{j∈ℤ} (−1)^j·OE(n − j²);        𝔅^{½}_j(A, n) = Σ_{m≥0} A^m·n^{m−j−1/2}/(m!·Γ(m − j + ½)) = (A/n)^{(2j+1)/4}·I_{−j−1/2}(2√(An))

(1/Γ at a pole is 0; the series is entire in A). v₁(q) = Σ_m q^{m(m+1)/2}/(−q²; q²)_m = Σ V₁(n)qⁿ and P(q) = Σ_{m≥1} (−1)^{m−1}q^{2m²}/(−q; q²)_{2m} = Σ p(n)qⁿ, as in v46, v47 and in Andrews [A]. C, c′ denote constants; those in O(·) may depend on J.

---

## 0. Summary

1. **Theorem 201 (the coefficients of θ₄·𝒪; proved, given Lemmas P186, P187, P189 of v189 and Lemma P192 of v190; §2).** For every J ≥ 1, as n → ∞,

       c(n) = (−1)ⁿ·√π·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} b_j·𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}·e^{√(Vn)}).

   For J = 1, since 𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn):

       c(n) = (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Vn)}·[cos(√(Vn) + π/4) + O(n^{−1/2})].

   The terms are those of the series C(n) of Conjecture 2 of the note (there with I_{k+1/2} in the place of I_{−k−1/2}, which differ by a relative O(e^{−2√(Vn)})).
2. **Corollary 52 (proved; §3).** (a) limsup_{n→∞} log|c(n)|/√n = √V = (Cl₂(π/3))^{1/2}: the square root of the volume of the regular ideal tetrahedron is the exponential rate of growth of the integer sequence c(n). (b) (−1)ⁿc(n) changes its sign infinitely often, with the frequency √V/(2π) in √n.
3. **Corollary 53 (the coefficients of P; proved, given Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P and the theorem of Folsom, Males, Rolen and Storzer on V₁(n), both literature; §3).** For every J: −2·p(n) = (−1)ⁿ·√π·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} b_j·𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}·e^{√(Vn)}). This is the second half of Conjecture 2 to every fixed order.
4. **The tools.** Lemma P198 (classical): θ₃ and θ₄ near q = 1 in the sector. Lemma P199 (proved): the integrals of e^{A/τ+nτ}τ^{j−1/2} are the terms 𝔅^{½}_j, which are elementary functions. From v189: the integral of Lemma P184 behind Lemmas P186, P189; from v190: the expansion of g_i in the sector.
5. **What is proved and what is not.** Proved: the first statement of Conjecture 2 in the form c(n) = C_J(n) + O(n^{−(J+1)/2}e^{√(Vn)}) for every J, and with it the second, given the two results of the literature. Not proved: the form of Conjecture 2 with the remainder (−1)ⁿV₁(n) + O(e^{c′√n}), c′ < √V/2, after the whole series C(n): that needs the series cut at its smallest term with a bound, the same obstacle as in v190 §5 Remark 3, here for the series at q = −1. (v218, Theorem 231: with the series cut after ⌊√n/2⌋ terms, c(n) = C_J(n) + F₄(n) + O(n^{−1}e^{(√V/2)√n}), F₄ the explicit term of the fourth roots; an error below that size: v219, Theorem 232, with the series of the fourth roots cut as well, O(e^{0.4999√n}); and by Corollary 84 there the statement with V₁ is equivalent to −2p(n) = C_J(n) + O(e^{c′√n}), which is proved in v220 (Theorem 233).)

---

## 1. Two lemmas

**Lemma P198 (classical).** For Re τ > 0, with the principal root:

    θ₃(e^{−τ}) = (π/τ)^{1/2}·Σ_{k∈ℤ} e^{−π²k²/τ},        θ₄(e^{−τ}) = (π/τ)^{1/2}·Σ_{k∈ℤ} e^{−π²(k+½)²/τ}.

Hence, with y = Re(1/τ) ≥ 1: θ₃(e^{−τ}) = (π/τ)^{1/2}·(1 + ϑ) with |ϑ| ≤ 3e^{−π²y}, and |θ₄(e^{−τ})| ≤ 3·|π/τ|^{1/2}·e^{−π²y/4}. For τ = t(1 + iσ): y = 1/(t(1 + σ²)).

*Proof.* Poisson's summation formula for the Gaussian e^{−τx²} and for e^{−τx²+πix} (Jacobi's transformation). The bounds: Σ_{k≥1} 2e^{−π²k²y} ≤ 3e^{−π²y} and Σ_k e^{−π²(k+½)²y} ≤ 3e^{−π²y/4} for y ≥ 1. ∎

**Lemma P199 (proved).** Let j ≥ 0.

(a) For every complex A and n ≥ 1, (1/2πi)·∫_H e^{A/τ+nτ}·τ^{j−1/2} dτ = 𝔅^{½}_j(A, n), for every contour H from −∞ to −∞ once around 0 in the positive sense that does not cross the negative real axis and on which the integral converges absolutely; τ^{j−1/2} is the principal branch.

(b) Let t = t_n and Γ⁺ the segment from t to t(1 + iλ). Then (1/2πi)·∫_{Γ⁺} e^{A₁/τ+nτ}·τ^{j−1/2} dτ = 𝔅^{½}_j(A₁, n) + O(e^{0.7422·√(Vn)}).

(c) 𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn). For every j, 𝔅^{½}_j(A, n) − (A/n)^{(2j+1)/4}·I_{j+1/2}(2√(An)) = (2/π)(−1)^j·(A/n)^{(2j+1)/4}·K_{j+1/2}(2√(An)), which at A = A₁ is O(e^{−√(Vn)}) for fixed j.

*Proof.* (a) Hankel's formula (1/2πi)∫_H e^{nτ}τ^{−s}dτ = n^{s−1}/Γ(s) for all real s (**classical**), applied to the terms of e^{A/τ} = Σ_m A^mτ^{−m}/m! with s = m − j + ½. The series of I_{−ν}(x) is Σ_m (x/2)^{2m−ν}/(m!Γ(m − ν + 1)); with ν = j + ½ and x = 2√(An) this gives the second form. (b) As Lemma P194 (b) of v190: the completion of Γ⁺ by the ray Im τ = −t, the segment from t − it to t, and the ray Im τ = λt does not cross the negative real axis; on it |τ| ≥ t, so |τ^{j−1/2}| ≤ t^{−1/2}|τ|^j, and the bounds there give O(t^{−1/2}e^{0.74206·√(Vn)}). (c) I_{−1/2}(x) = (2/(πx))^{1/2}cosh x and I_{−ν} − I_ν = (2/π)sin(νπ)K_ν (**classical**), with K_ν(x) = O(|x|^{−1/2}e^{−Re x}) and Re 2√(A₁n) = √(Vn). ∎

By (c) every term of Theorem 201 is an elementary function of √n: I_{−j−1/2}(x) is e^{x} and e^{−x} times polynomials in 1/x, divided by √x.

*Check* (script, part 3): the series against the Bessel function at j = 0, 1, 4; (c) for j = 0; at n = 100 the integral over Γ⁺ differs from 𝔅^{½}_j by 2.8·10⁻⁴, 1.1·10⁻⁵, 8.8·10⁻⁸ times e^{√(Vn)} for j = 0, 2, 5, against the bound e^{(0.7421−1)√(Vn)} = 0.074.

---

## 2. The coefficients of θ₄·𝒪

**Theorem 201 (proved, given Lemmas P186, P187, P189 of v189 and Lemma P192 of v190).** The statements of §0 item 1.

*Proof.* Let t = t_n, so nt = V/(4t) = √(Vn)/2. By Cauchy's formula on |q| = e^{−t}, c(n) = (1/2π)∫_{−π}^{π} θ₄(q)𝒪(q)·e^{n(t−iθ)}dθ, q = e^{−t+iθ}. The circle is cut as in v189: the arcs |θ| ≤ λt and |θ − π| ≤ λt, and the rest.

*The rest of the circle.* |θ₄(q)| ≤ θ₃(e^{−t}) ≤ 1 + (π/t)^{1/2}, and by Lemma P186 (c) of v189 |𝒪(q)| ≤ 2t^{−1/2}exp(π²/(48t) + Ct^{−1/2}log(1/t)). So this part is O(e^{0.912√n}) = O(e^{0.9053·√(Vn)}), as in Theorem 195.

*The arc at q = 1.* Here q = e^{−τ}, τ = t(1 + iσ), |σ| ≤ λ, and the integrand is θ₄(e^{−τ})·g₁(τ)·e^{nτ}. By Lemma P198, |θ₄(e^{−τ})| ≤ Ct^{−1/2}·exp(−π²/(4t(1 + σ²))).
- |σ| ≤ 1: |g₁(τ)| ≤ C·exp(A₀/(t(1 + σ²))) (Lemma P189 (c)), and A₀ = π²/20 < π²/4, so |θ₄g₁| ≤ Ct^{−1/2}.
- 1 ≤ |σ| ≤ 2: the proof of Lemma P187 (d) of v189 gives (Re Φ₁(u) − s·Im Φ₁(u))/(1 + s²) ≤ 0.482 for real u and 1 ≤ |s| ≤ 2, and ≤ 0.305 for 2 ≤ |s| ≤ λ (and −u²/4 for |u| ≥ 2π); with the bound (★) in the proof of Lemma P189 this is |g₁(τ)| ≤ Ct^{−C}e^{0.482/t}, resp. Ct^{−C}e^{0.305/t}. For |σ| ≤ 2: 1/(1 + σ²) ≥ 1/5 and π²/20 = 0.4935 > 0.482, so |θ₄g₁| ≤ Ct^{−C}.
- 2 ≤ |σ| ≤ λ: 1/(1 + σ²) ≥ 1/16, π²/64 = 0.1542, so |θ₄g₁| ≤ Ct^{−C}e^{(0.305−0.154)/t} = Ct^{−C}e^{0.151/t}.

With |e^{nτ}| = e^{nt} = e^{V/(4t)} ≤ e^{0.2538/t} and V/4 + 0.151 = 0.404735… < 0.4048 (rounded conservatively 10 Dec 2026), the arc at q = 1 contributes O(t^{−C}e^{0.4048/t}) = O(t^{−C}e^{0.798·√(Vn)}) (since 2·0.4048/V = 0.79768… < 0.798). The main term of OE(n) is gone: θ₄ is of the size e^{−π²/(4t)} where 𝒪 is of the size e^{π²/(20t)}.

*The arc at q = −1.* Here q = −e^{−τ}, θ₄(q) = θ₃(e^{−τ}), and as in the proof of Theorem 195 this part is (−1)ⁿ·Re[(1 + i)·𝒥_θ] with 𝒥_θ = (1/2πi)∫ θ₃(e^{−τ})·g_i(τ)·e^{nτ}dτ over the segment from t(1 − iλ) to t(1 + iλ) (θ₃(e^{−τ̄}) is the conjugate of θ₃(e^{−τ}), so the term with g_{−i} is again the conjugate of the term with g_i). For σ ≤ 0: |θ₃| ≤ Ct^{−1/2} and |g_i| ≤ Ct^{−C}e^{V/(8t)} (Lemma P189 (b)): O(t^{−C}e^{0.75·√(Vn)}). For σ ≥ 0, on Γ⁺: θ₃(e^{−τ}) = (π/τ)^{1/2}(1 + ϑ), |ϑ| ≤ 3e^{−π²/(16t)} (Lemma P198, y ≥ 1/(16t)), and by Lemma P192 (a) of v190

    θ₃(e^{−τ})·g_i(τ)·e^{nτ} = √π·(2/√3)^{1/2}·e^{A₁/τ+nτ}·τ^{−1/2}·(Σ_{j<J} b_jτ^j + ε)·(1 + ϑ),        |ε| ≤ C·t^J.

As in v189, |e^{A₁/τ+nτ}| ≤ e^{V/(2t)}·e^{−(V/(64t))(1−σ)²}. The term with ε contributes at most C·t^{J−1/2}·t·e^{V/(2t)}·∫e^{−(V/(64t))(1−σ)²}dσ = O(t^{J+1}e^{V/(2t)}) = O(n^{−(J+1)/2}e^{√(Vn)}); the terms with ϑ are smaller than e^{V/(2t)} by e^{−π²/(16t)}; and the others are given by Lemma P199 (b). All exponentially smaller terms (0.9053, 0.798, 0.75, 0.7422 in units of √(Vn)) are absorbed. This is the first statement.

*J = 1.* By Lemma P199 (c): √π·(2/√3)^{1/2}·Re[(1 + i)·cosh(√(Vn)(1 + i))]/√(πn) = (2/√3)^{1/2}·n^{−1/2}·(½e^{√(Vn)}·Re[(1 + i)e^{i√(Vn)}] + O(e^{−√(Vn)})), and Re[(1 + i)e^{ix}] = √2·cos(x + π/4), (2/√3)^{1/2}/√2 = 3^{−1/4}. ∎

*Check* (script, parts 1, 2, 4). The integers c(n) for n ≤ 6401 from OE(n) (c = 1, −1, −2, 2, −2, 4, −3, 5, −5, 3, …). On the arc at q = 1, t·log|θ₄𝒪| is negative at all points computed (between −1.9 and −0.04 for σ from 0 to 3.87, t = 0.04, 0.02). With amp = 3^{−1/4}n^{−1/2}e^{√(Vn)} and C_J the sum of the first J terms:

| n | c(n) | (c(n)/((−1)ⁿamp) − cos(√(Vn) + π/4))·√n | (c(n) − C_J(n))/(amp·\|b_J\|·(V/(2n))^{J/2}), J = 1, 2, … |
| --- | --- | --- | --- |
| 100 | −240 | 0.022 | 0.23 |
| 101 | 174 | −0.069 | 0.71 |
| 400 | −10487763 | 0.026 | 0.27, 0.79, 0.30 |
| 401 | 11221324 | 0.023 | −0.24, −0.71, 0.63 |
| 1600 | −5.8584161271·10¹⁵ | −0.083 | −0.86, −0.25, 0.47, 0.87 |
| 1601 | 5.9119895987·10¹⁵ | −0.084 | 0.86, 0.26, −0.46, −0.89 |
| 6400 | 9.1227547583·10³² | 0.045 | 0.47, −0.29, −0.86, −0.93, −0.49, 0.19, 0.72, 0.83, 0.52, −0.04 |
| 6401 | −9.1974445886·10³² | 0.046 | −0.47, 0.28, 0.86, 0.93, 0.50, −0.18, −0.71, −0.84, −0.53, 0.01 |

The last column is bounded by 1 up to 1 + O(n^{−1/2}) if the theorem holds with the next term as the error: ten orders at n = 6400. Here nothing is subtracted and nothing stands in for an integral: the left side is an integer.

---

## 3. Consequences

**Corollary 52 (proved).** The statements of §0 item 2.

*Proof.* Let x_n = √(Vn) + π/4. Then x_{n+1} − x_n → 0 and x_n → ∞, so for every interval of length 1 far enough out some x_n lies in it; in particular there are infinitely many n with cos x_n ≥ ½ and infinitely many with cos x_n ≤ −½. By Theorem 201 with J = 1, log|c(n)|/√n ≤ √V + o(1) for all n and ≥ √V − o(1) for these n; and (−1)ⁿc(n) is positive for the first kind and negative for the second, for large n. The sign of cos x_n changes when √(Vn) grows by π. ∎

**Corollary 53 (proved, given two results of the literature).** The statement of §0 item 3. The two results:

- (L1) θ₄(q)·𝒪(q) = v₁(−q) − 2P(q), that is c(n) = (−1)ⁿV₁(n) − 2p(n): the sum of the identities (1.10) and (1.11) of Andrews [A], which are Ramanujan's (**literature**; quoted in v46; here verified for n ≤ 6401).
- (L2) |V₁(n)| ≤ C·e^{c′√n} with a c′ < √V: from Theorem 1.3 of Folsom, Males, Rolen and Storzer [FMRS], which gives the main term of V₁(n), of the size e^{(√V/2)·√n} (**literature**; read for v47; here |V₁(n)| < e^{0.52√n} for 400 ≤ n ≤ 6401, with log|V₁(n)|/√n = 0.397, 0.424, 0.450 at n = 1600, 3200, 6400, against √V/2 = 0.5037).

*Proof.* −2p(n) = c(n) − (−1)ⁿV₁(n) by (L1), and the last term is absorbed by (L2). ∎

*Check* (script, part 4): with 14 terms of the series, (c(n) − C₁₄(n))/((−1)ⁿV₁(n)) = 0.99898, 0.99832, 1.00007, 1.00053, 1.0068 at n = 1600, 1601, 3200, 6400, 6401: what is left of c(n) after the tetrahedron series is V₁(n), as Conjecture 2 says. And (−2p(n) − C₁₄(n))/amp = 1.3·10⁻¹², −2.3·10⁻¹⁷, −2.4·10⁻²¹ at n = 1600, 3200, 6400, where |V₁(n)|/amp is 1.3·10⁻⁹, 3.4·10⁻¹³, 4.6·10⁻¹⁸: the coefficients of P follow the series far below V₁ (at n = 6400 down to the 15th term of the series).

**Remarks.** 1. *Why this is cleaner than Theorem 195.* In OE(n) the parity term is the second term, below e^{π√(n/5)}, and Theorem 195 can state it only next to the integral M*(n). Multiplying 𝒪 by θ₄ replaces the factor e^{π²/(20τ)} at q = 1 by e^{(π²/20−π²/4)/τ}, which is small, and multiplies the function at q = −1 by θ₃ ≈ (π/τ)^{1/2}. So the term with the tetrahedron volume leads, and the order of the Bessel functions drops from j + 1 to j + ½.
2. *The two functions of Andrews.* c(n) and −2p(n) have the same expansion to every order. Their difference is (−1)ⁿV₁(n), the sequence of [FMRS], whose rate √V/2 is that of the roots of unity of order 4 (v47, v48).
3. *What Conjecture 2 says beyond this.* That after the whole series C(n) the remainder of c(n) is (−1)ⁿV₁(n) up to terms below e^{(√V/2)√n}, and that of −2p(n) is below that. The numbers above agree with it. A proof needs the series at q = −1 cut near its smallest term with an explicit bound (its coefficients grow like j!/V^j; the needed rate is V/4 against the true V, a wider margin than at q = 1, but the same difficulty with the dependence of the amplitude on τ, v190 §5 Remark 3 (3): the saddle w₀ = e^{iπ/3} lies on the unit circle, where the expansion of the amplitude in τ is only asymptotic).

**What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the bound of Lemma P189 (d) of v189, e^{0.483/t}, for g₁ on all of 1 ≤ \|σ\| ≤ λ in the arc at q = 1 | with θ₄ at σ = λ: 0.483 − 0.154 + 0.254 = 0.583 > 0.5075 | not enough; the finer bounds inside the proof of Lemma P187 (d) (0.482 up to \|σ\| = 2, 0.305 beyond) are |
| the test of the orders J ≥ 2 at n = 100 | the quotient for J = 2 is 13 | n too small: V₁(100) is not small against the second term |
| the check of Lemma P198 for θ₄ at t = 0.02 with 30 digits | fails: θ₄ is e^{−123} there, a sum of terms of the size 1 | the check is made at t = 0.5, 0.25 with 120 digits; the lemma is an exact classical identity |

**Open.** The check by the second instance. Conjecture 2 with the remainder V₁ (Remark 3). The same for other products of 𝒪 with theta functions, and whether c(n) or p(n) has a combinatorial meaning in which the cosine can be seen (in [A], −p(n) is a difference of two counts of partitions). The literature: whether the growth of p(n) is known.

**References.** [A] G. E. Andrews, Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions, Adv. Math. 53 (1984), 55–74. [FMRS] A. Folsom, J. Males, L. Rolen, M. Storzer, Oscillating asymptotics and conjectures of Andrews, arXiv:2305.16654v5. Both as in `docs/odd-even-partitions-note-v4.md` and `docs/library.md`.

## Scripts

`psi_star/v192/theta.py` with `run_log.txt` (10 checks, 10 seconds; mpmath; imports `../v190/recipe.py`); `psi_star/v192/README.md`.
