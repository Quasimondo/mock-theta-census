# Mock theta search: addendum v189 (a proof of the parity term of the odd-even partitions: OE(n) is the integral over a short arc at q = 1 plus (−1)ⁿ·C₀·n^{−3/4}·e^{√(Vn)}·cos(√(Vn) + 3π/8), V = Cl₂(π/3), with an error bound; the tool is an integral of Mordell's type for 𝒪 in which the rest of the circle is bounded by a plain majorant)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v188.md`. Task: a proof of the term that changes sign with the parity of n in the number OE(n) of odd-even partitions (v43 to v49; Conjecture 1 of `docs/odd-even-partitions-note-v4.md`), which so far rested on a formal expansion without error bounds.

**Independent check** (Claude Opus, 8 Dec 2026, `psi_star/v189/check_v189.py`, own code from the text; nothing from `wobble.py`; mpmath, numpy; 9 minutes; 35 checks). **Theorem 195** and **Theorem 196** against exact OE(n) (an integer power series to n = 6000, and a direct count of the partitions for n ≤ 30): the arc integrals M*(n), W*(n) by Gauss–Legendre quadrature at 50 digits, n = 100, 101, 400, 401, 900, 901, 1600, 1601, 2500, 2501. The remainder OE − M* − (−1)ⁿW* is below e^{0.912√n} throughout (−1.2·10¹², 1.4·10¹² at n = 2500, 2501, to 2 per cent of the quadrature, against 6·10¹⁹; about e^{0.51√n}, as the text says); W*(n) = C₀n^{−3/4}e^{√(Vn)}[cos(√(Vn) + 3π/8) + r] with |r|√n ≤ 0.26; M*(n) = e^{π√(n/5)}/(2√5·n^{3/4})(1 + r) with r√n = −0.3061 from n = 900 on. All entries of the table of §7 are reproduced. Remark 1: M*(900) with λ′ = 5 differs by 3.7·10³. **Corollary 49**: Σ(−1)ⁿOE(n)e^{−nt} − 2·3^{−1/4}cos(V/(2t) + π/4) from the integers at t = 0.04, 0.03 and from the series at t = 0.02, 0.01, 0.005 is below 0.2·t (at t = 0.04, 0.02, 0.01, 0.005 the values of the text), and the sum without signs at t = 0.04. **Lemma P184** (the integral against the series, four values of c, four τ, to 10⁻²⁰) and the splitting of 𝒪(−e^{−τ}) into g_{±i}. **Lemma P185** (a) as an identity, (b) with R from its series and from the product, |R| ≤ 0.82 for |z| = e^{−t/2} and |R|·|1 − z|/|τ| ≤ 0.51 for |z| = 1 in the sector, t = 0.05 … 0.01. **Lemma P186**: (a), (b) for the majorant S on a grid of β with Dirichlet's k, t = 0.02, 0.005, 0.002 (the remainder after the main term, in units of t^{−1/2}log(1/t), is at most 0.13 and decreases); (c): max of t·log|𝒪(q)| on the circle outside the two arcs is 0.12 at t = 0.02 … 0.005, below π²/48 = 0.206. **Lemma P187**: the values and derivatives at the two saddles (Li₂(1/φ) = π²/10 − L² to 25 digits) and (a)–(d) on grids (the largest left sides 0.008 for (b) and 0.457 for (d), as in the text); the numbers in the proofs of (b) and (d). **Lemma P188** is classical and was read. **Lemma P189**: (a) |ε|/t ≤ 0.65 for 0 ≤ σ ≤ λ, t down to 0.005, and at σ = 0 the first correction −0.1363i·τ = −(17√3/216)i·τ of v45; (b) t·log|g_i| ≤ −0.12 for σ < 0 (the bound V/8 holds with room); (c) |ε|/t ≤ 0.075; (d) t·log|g₁| ≤ 0.25. The proofs were read line by line; the constants recomputed: 0.91192, 0.75, C₀ = (V/(6π²))^{1/4}, the phase 3π/8 from (1 + i)(1 − i)^{−1/2}, h(1), h′(1), h″(1), 1/(2√5), and the exponents of the proof of Theorem 196. One difference: n·t₁ + 0.483/t₁ is 1.39004·√n, printed 1.3901; it changes nothing (the bound needs it below π/√5 = 1.4050). No gap found. Not checked: §8 remark 2 (all orders), which is not claimed. Slips of my own: (1j)**n as a Python complex inside an mpmath sum, so g_i(0.005) came out as 10²⁷ at every precision; the principal logarithm of the whole product in R; a sum of the integers OE(n) cut at n = 2501 used at t = 0.01; and 40 panels of 24 points in the quadrature, which moved M*(1600) by 7·10⁶, 1 per cent of the remainder (now 80 × 32, compared with 120 × 40). All four are recorded in `docs/checking-pitfalls.md`.

**Stress test (round 17)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v17_neon.md`, script `psi_star/v192/stress_v17_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 195, Theorem 196, Corollary 49, and Lemmas P184–P189. Certified Arb-ball audit of all constants found two harmless wrong-way printed roundings in Lemma P187 (c) and Theorem 196 (both tightened conservatively in place 10 Dec 2026). Lemma P184 holds to `3.6·10⁻²⁴` strictly outside `𝒮` (`σ = 5`); Lemma P186 holds at the exact arc edges, `q = i`, Dirichlet edge, roots of orders 3, 5, 6, 8, and `π/φ`; Theorems 195 and 196 hold by independent quadrature (`|ΔM*|, |ΔW*| < 3.5·10⁻²¹`) right at the adversarial near-zero `n = 2528` (`|cos(√(Vn) + 3π/8)| = 4.73·10⁻³`, `r_W√n = −0.1203`).

Labels: **proved** (a complete argument is written here), **classical**, **verified** (numerically), **interpretation**, **from memory**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m = Σ_{n≥0} OE(n)qⁿ, where OE(n) is the number of partitions of n whose parts alternate in parity, the smallest part odd (Andrews 1984; v42, v43). q = e^{−τ} with Re τ > 0, Q = q² = e^{−2τ}, τ = t − iθ = t(1 + iσ), t > 0. For |c| = 1,

    g_c(τ) = Σ_{n≥0} cⁿ·e^{−τn(n+1)/2}/(Q; Q)_n,        Φ_c(u) = −u²/2 + ½·Li₂(c·e^{iu}).

So g₁(τ) = 𝒪(e^{−τ}), and because (−1)^{n(n+1)/2} = ½(1+i)iⁿ + ½(1−i)(−i)ⁿ,

    𝒪(−e^{−τ}) = ½(1 + i)·g_i(τ) + ½(1 − i)·g_{−i}(τ),        g_{−i}(τ) = conj(g_i(τ̄)).

V = Cl₂(π/3) = 1.0149416064, the maximum of the Clausen function; λ = √15; 𝒮 = {t(1 + iσ): t > 0, |σ| ≤ λ}; C₀ = (V/(6π²))^{1/4} = 0.3618241205; t_n = (V/(4n))^{1/2}; φ = (1 + √5)/2 and L = log φ. C, c denote positive constants that depend on nothing (λ is fixed); their values change from line to line. "t ≤ t₀" means: for all sufficiently small t.

---

## 0. Summary

1. **Theorem 195 (the parity term; proved; §6).** For n → ∞,

       OE(n) = M*(n) + (−1)ⁿ·C₀·n^{−3/4}·e^{√(Vn)}·[cos(√(Vn) + 3π/8) + O(n^{−1/2})],

   where M*(n) = (1/2π)·∫_{|θ| ≤ λt_n} 𝒪(e^{−t_n+iθ})·e^{n(t_n − iθ)} dθ is the part of Cauchy's integral over the arc of the circle |q| = e^{−t_n} within the angle λt_n = 1.95·n^{−1/2} of q = 1. More precisely OE(n) = M*(n) + (−1)ⁿW*(n) + O(e^{0.912√n}), with W*(n) the same integral over the arc at q = −1, and W*(n) is the term displayed; √V = 1.00744.
2. **Theorem 196 (the arc at q = 1; proved; §7).** M*(n) = e^{π√(n/5)}/(2√5·n^{3/4})·(1 + O(n^{−1/2})). With Theorem 195 this is a proof of Jang's theorem OE(n) ~ e^{π√(n/5)}/(2√5·n^{3/4}), and M*(n) = OE(n)·(1 + O(e^{−0.39√n})).
3. **Corollary 49 (the alternating sum; proved; §5).** As t → 0+: Σ_n (−1)ⁿ OE(n) e^{−nt} = 2·3^{−1/4}·cos(V/(2t) + π/4) + O(t). The sum without the sign is (2/√5)^{1/2}·e^{π²/(20t)}·(1 + O(t)).
4. **The tools.** Lemma P184 (proved): g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du, an exact formula in the whole disc. Lemma P185 (proved): the product, with remainder bounds in the sector 𝒮. Lemma P186 (proved): on |q| = e^{−t}, outside the angle λt of q = ±1, |𝒪(q)| ≤ 2t^{−1/2}·exp(π²/(48t) + Ct^{−1/2}log(1/t)), and π²/48 = 0.2056 < V/4 = 0.2537. Lemma P187 (proved): elementary inequalities for Φ_i and Φ₁. Lemma P188 (classical, with proof): Laplace's method with a complex parameter. Lemma P189 (proved): g_i(τ) = e^{iV/(2τ)}·((2/√3)^{1/2} + O(t)) for 0 ≤ σ ≤ λ, |g_i(τ)| ≤ Ct^{−C}e^{V/(8t)} for −λ ≤ σ ≤ 0, and g₁(τ) = e^{π²/(20τ)}·((2/√5)^{1/2} + O(t)) for |σ| ≤ 1, |g₁(τ)| ≤ Ct^{−C}e^{0.483/t} for 1 ≤ |σ| ≤ λ.
5. **What is proved and what is not.** Proved: the parity term with its exponent, power, constant and phase, relative to the arc integral M*(n), with a relative error O(n^{−1/2}) in the amplitude; and the leading terms of the two expansions of v45 at q = 1 and q = −1, in a sector. Not proved: that M*(n) may be replaced by the Bessel series M(n) of the note, cut at its smallest term, with an error below the parity term (Conjecture 1 as it is stated there); the terms of the other roots of unity (v48). The further terms β₁, β₂, … of W are in v190: an expansion to every order (Theorem 197 there), with the first 21 coefficients equal to those of v45.

---

## 1. The integral

**Lemma P184 (proved).** For Re τ > 0 and |c| = 1,

    g_c(τ) = (2πτ)^{−1/2}·∫_ℝ e^{−u²/(2τ)} / (c·e^{−τ/2+iu}; Q)_∞ du        (principal value of the root).

*Proof.* cⁿe^{−τn(n+1)/2} = e^{−τn²/2}·zⁿ with z = c·e^{−τ/2}, and e^{−τn²/2} = (2πτ)^{−1/2}∫_ℝ e^{−u²/(2τ)+inu}du, the Fourier transform of a Gaussian with Re(1/τ) > 0. So the n-th term of g_c is (2πτ)^{−1/2}∫ e^{−u²/(2τ)}(z e^{iu})ⁿ/(Q; Q)_n du. Sum and integral may be exchanged, because |z e^{iu}| = e^{−t/2} < 1, |(Q; Q)_n| ≥ (|Q|; |Q|)_∞ > 0 and ∫|e^{−u²/(2τ)}|du < ∞. By Euler, Σ_n wⁿ/(Q; Q)_n = 1/(w; Q)_∞ for |w| < 1. ∎

**Remark.** With ũ = u + iτ/2 the same formula reads g_c(τ) = (2πτ)^{−1/2}e^{τ/8}·∫_{ℝ+iτ/2} e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; Q)_∞ dũ (expand (ũ − iτ/2)²). The line ℝ + iτ/2 is horizontal, at the height t/2.

---

## 2. The product

**Lemma P185 (proved).** Let r(y) = 1/(1 − e^{−y}) − 1/y − ½.

(a) For |Q| < 1 and |z| < 1: log(1/(z; Q)_∞) = Σ_{m≥1} z^m/(m(1 − Q^m)). Hence, for |z| = e^{−t/2} and Q = e^{−2t+iβ} with β real,

    log|1/(z; Q)_∞| ≤ S(t, β) := Σ_{m≥1} e^{−mt/2}/(m·|1 − e^{−2mt+imβ}|).

(b) For τ ∈ 𝒮, Q = e^{−2τ} and |z| ≤ 1, z ≠ 1: log(1/(z; Q)_∞) = Li₂(z)/(2τ) − ½·log(1 − z) + R(z, τ), with R(z, τ) = Σ_{m≥1} z^m·r(2mτ)/m, and

    |R(z, τ)| ≤ C for |z| ≤ e^{−t/2},        |R(z, τ)| ≤ C·|τ|/|1 − z| for |z| ≤ 1, z ≠ 1.

*Proof.* (a) −log(1 − zQ^j) = Σ_m z^mQ^{jm}/m, and the double series converges absolutely; sum over j. (b) For |z| < 1 insert 1/(1 − e^{−2mτ}) = 1/(2mτ) + ½ + r(2mτ) in (a). The function r is analytic in the closed sector |arg y| ≤ arctan λ (the poles of 1/(1 − e^{−y}) other than 0 are on the imaginary axis, and the one at 0 is removed), r(y) = y/12 + O(y³) at 0, and r(y) = ½ − 1/y + O(e^{−Re y}) at infinity in the sector. So |r(y)| ≤ C·min(|y|, 1), and ρ(y) = r(y)/y satisfies |ρ′(y)| ≤ C·min(|y|, |y|^{−2}). First bound: Σ_m |z|^m|r(2mτ)|/m ≤ C·Σ_{m≤1/|τ|} 2|τ| + C·Σ_{m>1/|τ|} e^{−mt/2}/m ≤ 2C + C(1 + ∫_{1/|τ|}^∞ e^{−xt/2}dx/x), and the integral is bounded because t/|τ| ≥ (1+λ²)^{−1/2} = 1/4. Second bound: a_m = r(2mτ)/m = 2τ·ρ(2mτ), so Σ_m |a_m − a_{m+1}| ≤ 4|τ|²·∫_0^∞ |ρ′(2τx)|dx = 2|τ|·∫_0^∞ |ρ′(e^{i·arg τ}s)|ds ≤ C|τ|, and a_m → 0. With Z_m = z + … + z^m, |Z_m| ≤ 2/|1 − z|, summation by parts gives the convergence of the series for |z| ≤ 1, z ≠ 1, uniformly on compact sets, and |R| ≤ 2·Σ|a_m − a_{m+1}|/|1 − z|. Both sides of the formula are then continuous on |z| ≤ 1, z ≠ 1 (the zeros of (z; Q)_∞ are 1 and the points Q^{−j} outside the unit disc), so it holds there. ∎

---

## 3. The circle away from q = ±1

**Lemma P186 (proved).** Let 0 < t ≤ 1/4, N = ⌊t^{−1/2}⌋, β real, and let h, k be coprime integers with 1 ≤ k ≤ N and |β/(2π) − h/k| ≤ 1/(kN) (they exist by Dirichlet's theorem).

(a) If k ≥ 2: S(t, β) ≤ π²/(12k²t) + C·t^{−1/2}·log(1/t).

(b) If k = 1: S(t, β) ≤ π²/(6·|2t − iβ₀|) + C·t^{−1/2}·log(1/t), with β₀ = β − 2πh.

(c) For q = e^{−t+iθ} with λt ≤ |θ| ≤ π − λt: |𝒪(q)| ≤ 2t^{−1/2}·exp(π²/(48t) + C·t^{−1/2}·log(1/t)).

*Proof.* Put α = β/(2π) and Q = e^{−2t+iβ}. For every m: |1 − Q^m| ≥ 1 − e^{−2mt}, and 1/(1 − e^{−x}) ≤ 1/x + 1 for x > 0. Hence the terms with m > N/2 contribute at most Σ_{m>N/2} (1/(2m²t) + e^{−mt/2}/m) ≤ 2/(Nt) + log(4/t) ≤ 4t^{−1/2} + log(4/t), because Σ_{m>N/2} m^{−2} ≤ 4/N and N ≥ t^{−1/2}/2.

(a) Let m ≤ N/2. If k divides m, m = kj: the term is at most 1/(2k²j²t) + 1/(kj), and the sum over j is at most π²/(12k²t) + 1 + log N. If k does not divide m: ‖mα‖ ≥ ‖mh/k‖ − m|α − h/k| ≥ 1/k − 1/(2k) = 1/(2k), and |1 − Q^m|² = (1 − |Q|^m)² + 4|Q|^m sin²(πmα) gives |1 − Q^m| ≥ 4e^{−mt}‖mα‖ ≥ 1/k (as mt ≤ ½). These terms contribute at most k·Σ_{m≤N/2} 1/m ≤ N(1 + log N).

(b) Let m ≤ N/2 and y = 2t − iβ₀, so that Q^m = e^{−my} and |Im(my)| ≤ (N/2)(2π/N) = π. The function 1/(1 − e^{−w}) − 1/w is bounded on Re w ≥ 0, |Im w| ≤ π (it is continuous there and tends to 1 at infinity), so 1/|1 − Q^m| ≤ 1/(m|y|) + C, and these terms contribute at most π²/(6|y|) + C(1 + log N).

(c) By Lemma P184 with c = 1 and Lemma P185 (a), |𝒪(q)| ≤ (2π|τ|)^{−1/2}·e^{S(t, 2θ)}·∫_ℝ e^{−u²t/(2|τ|²)}du = (|τ|/t)^{1/2}·e^{S(t, 2θ)}, and |τ| ≤ (t² + π²)^{1/2} < 4. Take β = 2θ. If k ≥ 2, (a) gives S ≤ π²/(48t) + …. If k = 1, then |β₀| is twice the distance of θ from the multiples of π, at least 2λt, so |2t − iβ₀| ≥ 2t(1 + λ²)^{1/2} = 8t and (b) gives the same bound. ∎

**Remark.** λ = √15 is the value for which the two cases give the same constant π²/48. What the proof of Theorem 195 needs is a constant below V/4: the majorant S, which forgets all signs, is already small enough once the two arcs are removed, because the next largest contribution to S comes from the roots of order 4 of q (k = 2) and is a quarter of the one at k = 1. (v217: Lemma P265 has (b) for every k, and Theorem 230 there bounds 𝒪 by e^{π²/(180t)} outside sectors at ±1 and ±i; Lemma P266 there replaces the constant V/8 of Lemma P189 (b) by 0.035.)

---

## 4. The exponents

**Lemma P187 (proved).**

(a) For real u: Re Φ_i(u) ≤ −(3/8)(u + π/6)², with equality for −π/2 ≤ u ≤ 3π/2, and Im Φ_i(u) = ½·Cl₂(u + π/2), so |Im Φ_i(u)| ≤ V/2. Φ_i(−π/6) = iV/2, Φ_i′(−π/6) = 0, Φ_i″(−π/6) = −(√3/2)·e^{iπ/6}.

(b) For real u and 0 ≤ s ≤ λ: Re Φ_i(u) − s·Im Φ_i(u) ≤ (1 + s²)·V/8.

(c) For real v and |s| ≤ 1, with F = Re Φ₁(v + iL) − s·Im Φ₁(v + iL): F ≤ π²/20 − 0.14v² for |v| ≤ 1, F ≤ π²/20 − 0.24 for 1 ≤ |v| ≤ 3, F ≤ π²/20 − v²/4 for |v| ≥ 3. Φ₁(iL) = π²/20, Φ₁′(iL) = 0, Φ₁″(iL) = −(1 + φ/2).

(d) For real u and 1 ≤ |s| ≤ λ: Re Φ₁(u) − s·Im Φ₁(u) ≤ 0.483·(1 + s²). For |u| ≥ 2π and |s| ≤ λ the left side is at most −u²/4.

*Proof.* The classical Fourier series: for 0 ≤ x ≤ 2π, Re Li₂(e^{ix}) = π²/6 − x(2π − x)/4 and Im Li₂(e^{ix}) = Cl₂(x); Cl₂ is odd, 2π-periodic, Cl₂′(x) = −log(2 sin(x/2)) on (0, 2π), with the maximum V at π/3.

(a) Let x = u + π/2. For 0 ≤ x ≤ 2π: Re Φ_i = −(x − π/2)²/2 + π²/12 − x(2π − x)/8 = −(3/8)(x − π/3)². For u outside [−π/2, 3π/2] use Re Li₂ ≤ π²/6: Re Φ_i(u) + (3/8)(u + π/6)² ≤ −(1/8)(u + π/2)(u − 3π/2) ≤ 0. At u = −π/6: x = π/3, Li₂(e^{iπ/3}) = π²/36 + iV, so Φ_i = −π²/72 + π²/72 + iV/2. With w = i·e^{iu}: Φ_i′(u) = −u − (i/2)·log(1 − w) and Φ_i″(u) = −1 − w/(2(1 − w)); at w = e^{iπ/3}, 1 − w = e^{−iπ/3}, so Φ_i′ = π/6 − π/6 = 0 and Φ_i″ = −1 − ½e^{2πi/3} = −3/4 − i√3/4.

(b) If Cl₂(u + π/2) ≥ −V/2, the left side is at most sV/4 ≤ (1 + s²)V/8. Otherwise write u + π/2 = 2πj − y with 0 < y < π and Cl₂(y) > V/2. Since Cl₂(y) ≤ y(1 + log(π/(2y))) (from 2 sin(x/2) ≥ 2x/π), and this is below V/2 at y = 0.15 and increasing there, y > 0.15. Then |u + π/6| = |2πj − y − π/3| ≥ π/3 + 0.15, so Re Φ_i ≤ −(3/8)(1.197)² < −0.537, and the left side is at most −0.537 + sV/2 ≤ (1 + s²)·V/8, because (V/8)s² − (V/2)s + V/8 + 0.537 has the discriminant V²/4 − (V/2)(V/8 + 0.537) < 0.

(c) Let r = 1/φ, so that 1 − r = r² and (1 + r)/(1 − r) = φ³. Re Φ₁(v + iL) = −(v² − L²)/2 + ½Σ_k r^k cos(kv)/k² ≤ L²/2 + ½Li₂(r) − v²/2 − (r/2)(1 − cos v), and L²/2 + ½Li₂(1/φ) = π²/20 (**classical**: Li₂(1/φ) = π²/10 − L²). The derivative of Im Φ₁(v + iL) in v is −L − ½log|1 − re^{iv}| = −¼·log(1 + 2r(1 − cos v)/(1 − r)²), which lies between −(3/2)L and 0 and is at least −(φ³/4)v². So |Im Φ₁(v + iL)| ≤ min((φ³/12)|v|³, (3L/2)|v|), with φ³/12 < 0.354 and 3L/2 < 0.722. Hence F − π²/20 ≤ −v²/2 − 0.309(1 − cos v) + min(0.354|v|³, 0.722|v|). For |v| ≤ 1: 0.354|v|³ ≤ 0.354v² and 1 − cos v ≥ (11/24)v², total ≤ −(0.146 + 0.141)v². For 1 ≤ |v| ≤ 1.45 the function −v²/2 − 0.309(1 − cos v) + 0.354v³ is convex (its second derivative −1 − 0.309cos v + 2.124v is positive), with values below −0.288 and −0.2438 at the ends (rounded conservatively 10 Dec 2026). For |v| ≥ 1.45 the function −v²/2 − 0.309(1 − cos v) + 0.722v is decreasing, with the value −0.276 at 1.45, and it is at most −v²/4 for v ≥ 3. At ũ = iL: e^{iũ} = r, Φ₁′ = −iL − (i/2)log(1 − r) = 0, Φ₁″ = −1 − r/(2(1 − r)) = −1 − φ/2.

(d) By symmetry (Φ₁(−u) = conj Φ₁(u)) let s ≥ 1. For |u| ≤ 2π: Re Φ₁(u) = π²/12 − (π/4)|u| − (3/8)u², and −s·Im Φ₁(u) = −(s/2)Cl₂(u) is positive only for −π < u < 0 and for π < u < 2π. In the second case the left side is at most π²/12 − π²/4 − 3π²/8 + λV/2 < 0. For the other u in [−2π, 2π] it is at most π²/12 ≤ 0.483·(1 + s²). In the first case it is at most π²/12 + m(s), m(s) = max_{0<y<π} [(s/2)Cl₂(y) − (π/4)y]. Cl₂ is concave on (0, π), so the maximum is at the point y* with 2sin(y*/2) = e^{−π/(2s)}, and m(s) = (s/2)∫_0^{y*} log(sin(y*/2)/sin(x/2))dx ≤ (s/2)∫_0^{y*} log(y*/x)dx = (s/2)y* ≤ (π/6)·s·e^{−π/(2s)} (sin(x/2)/x decreases; arcsin x ≤ (π/3)x on [0, ½]). So the left side, divided by 1 + s², is at most π²/(12(1 + s²)) + (π/6)·(s/(1 + s²))·e^{−π/(2s)}: for 1 ≤ s ≤ 1.2 at most 0.41124 + 0.26180·0.27010 < 0.4820; for 1.2 ≤ s ≤ 2 at most 0.3371 + 0.5236·0.4919·0.4560 < 0.455; for 2 ≤ s ≤ λ at most 0.1645 + 0.5236·0.4·0.6666 < 0.305. For |u| ≥ 2π: Re Φ₁ ≤ −u²/2 + π²/12 and |s·Im Φ₁| ≤ λV/2 < 2, total ≤ −u²/4. ∎

*Check* (script, part 3): each inequality on grids; the largest value of the left side of (b), divided by 1 + s², is 0.008, and that of (d) is 0.457.

---

## 5. Laplace's method, and the functions in the sector

**Lemma P188 (classical; proof included).** Let Ψ and a be continuous on [−δ, δ] and analytic in a neighbourhood of 0, Ψ(0) = Ψ′(0) = 0, Ψ″(0) = −β ≠ 0. Let T be a set of complex τ ≠ 0 and κ > 0 such that Re(Ψ(v)/τ) ≤ −κv²/|τ| for real |v| ≤ δ and τ ∈ T. Let A(v, τ) be continuous in v with |A(v, τ) − a(v)| ≤ K|τ|. Then, for τ ∈ T, τ → 0,

    ∫_{−δ}^{δ} A(v, τ)·e^{Ψ(v)/τ} dv = (2πτ/β)^{1/2}·(a(0) + O(|τ|)),

the root being the one with positive real part; the constant in O depends on δ, κ, K and on bounds for Ψ and a.

*Proof.* Letting v → 0 in the hypothesis: Re(β/τ) ≥ 2κ/|τ|, so |arg(τ/β)| < π/2 and |e^{−βv²/(2τ)}| ≤ e^{−κv²/|τ|}. The part A − a contributes at most K|τ|∫e^{−κv²/|τ|}dv = O(|τ|^{3/2}). Let ϱ = |τ|^{2/5}. For ϱ ≤ |v| ≤ δ the integrand is O(e^{−κ|τ|^{−1/5}}). For |v| ≤ ϱ: Ψ(v) = −βv²/2 + γv³ + O(v⁴), |γv³/τ| ≤ C|τ|^{1/5}, so e^{Ψ/τ} = e^{−βv²/(2τ)}(1 + γv³/τ + O(v⁴/|τ| + v⁶/|τ|²)), and a(v) = a(0) + a′(0)v + O(v²). The terms a′(0)v and a(0)γv³/τ are odd and integrate to 0 against the even function e^{−βv²/(2τ)}; the others give O(|τ|^{3/2}); and ∫_{−ϱ}^{ϱ}e^{−βv²/(2τ)}dv = (2πτ/β)^{1/2} + O(e^{−κ|τ|^{−1/5}}). ∎

**Lemma P189 (proved).** There are t₀, C such that for τ = t(1 + iσ) with 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: g_i(τ) = e^{iV/(2τ)}·((2/√3)^{1/2} + ε), |ε| ≤ Ct; here |e^{iV/(2τ)}| = exp(σV/(2t(1 + σ²)));

(b) for −λ ≤ σ ≤ 0: |g_i(τ)| ≤ C·t^{−C}·e^{V/(8t)};

(c) for |σ| ≤ 1: g₁(τ) = e^{π²/(20τ)}·((2/√5)^{1/2} + ε), |ε| ≤ Ct;

(d) for 1 ≤ |σ| ≤ λ: |g₁(τ)| ≤ C·t^{−C}·e^{0.483/t}.

*Proof.* *A general bound.* In Lemma P184 let z = c·e^{−τ/2+iu} = e^{−t/2}·c·e^{iu′}, u′ = u − tσ/2. By Lemma P185 (b) the integrand is exp((−u²/2 + ½Li₂(z))/τ)·(1 − z)^{−1/2}·e^{R}, with |1 − z|^{−1/2} ≤ 2t^{−1/2} and |e^R| ≤ C. Further |Li₂(z) − Li₂(c·e^{iu′})| ≤ Σ_k (1 − e^{−kt/2})/k² ≤ t(1 + log(1/t)), and −u²/2 = −u′²/2 − u′tσ/2 − t²σ²/8, with |tσ/τ| ≤ λ. Since |τ| ≥ t, this gives

    |g_c(τ)| ≤ C·t^{−C}·∫_ℝ exp(Re(Φ_c(u′)/τ) + λ|u′|) du′,        Re(Φ_c/τ) = (Re Φ_c + σ·Im Φ_c)/(t(1 + σ²)).        (★)

(b) follows from (★), Lemma P187 (b) with s = −σ for |u′| ≤ 8, and Lemma P187 (a) for |u′| ≥ 8, where Re Φ_i − s·Im Φ_i ≤ −(3/8)(u′ + π/6)² + λV/2 ≤ −u′²/8. (d) follows in the same way from Lemma P187 (d).

(a) Use the form of the remark of §1: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}·∫_ℓ A(ũ, τ)·e^{Φ_i(ũ)/τ}dũ, ℓ = ℝ + iτ/2, A = e^{iũ/2}·(1 − w)^{−1/2}·e^{R(w, τ)}, w = i·e^{iũ} (Lemma P185 (b); on ℓ, |w| = e^{−t/2}). The integrand is analytic in ũ where |w| ≤ 1, w ≠ 1. With δ = ½, replace the part of ℓ over |Re ũ + π/6| ≤ δ by the two vertical segments down to the real axis and the real interval I = [−π/6 − δ, −π/6 + δ]. On I and on the segments, |w| ≤ 1 and arg w ∈ [π/3 − δ, π/3 + δ], so |1 − w| ≥ ½ and, by Lemma P185 (b), A = a(ũ)(1 + O(|τ|)) with a(ũ) = e^{iũ/2}(1 − i·e^{iũ})^{−1/2}.

On I, by Lemma P187 (a) and σ ≥ 0: Re((Φ_i(v) − iV/2)/τ) = (Re Φ_i(v) + σ(Im Φ_i(v) − V/2))/(t(1 + σ²)) ≤ −(3/8)(v + π/6)²/(16t). Lemma P188 applies with Ψ(v) = Φ_i(−π/6 + v) − iV/2, β = (√3/2)e^{iπ/6}, κ = 3/128·(|τ|/t) ≥ 3/128, and gives ∫_I = e^{iV/(2τ)}·(2πτ/β)^{1/2}·(a(−π/6) + O(t)).

On the two segments, |Φ_i(ũ) − Φ_i(Re ũ)| ≤ Ct, so the integrand is at most C·|e^{iV/(2τ)}|·e^{−3δ²/(128t)}, on a length t/2. On the rest of ℓ, the bound that led to (★), with Lemma P187 (a), gives at most C·t^{−C}·|e^{iV/(2τ)}|·exp(−(3/8)(u′ + π/6)²/(16t) + λ|u′|) with u′ = Re ũ, |u′ + π/6| ≥ δ, and the integral of this is O(t^{−C}e^{−c/t})·|e^{iV/(2τ)}|.

Finally a(−π/6) = e^{−iπ/12}·(e^{−iπ/3})^{−1/2} = e^{iπ/12}, and (2πτ)^{−1/2}(2πτ/β)^{1/2} = β^{−1/2} = (2/√3)^{1/2}e^{−iπ/12} (the arguments of τ and of τ/β are in (−π/2, π/2)), so the constant is (2/√3)^{1/2}, and e^{τ/8} = 1 + O(t).

(c) In the same form with w = e^{iũ}, move the whole line ℓ to ℝ + iL (the integrand is analytic for |w| < 1 and tends to 0 at both ends, uniformly in the strip). There |w| = 1/φ, |1 − w| ≥ 1 − 1/φ, A = a₁(ũ)(1 + O(|τ|)) with a₁ = e^{iũ/2}(1 − e^{iũ})^{−1/2} bounded. By Lemma P187 (c), with s = −σ: Re((Φ₁(v + iL) − π²/20)/τ) ≤ −0.14v²/(2t) for |v| ≤ 1, ≤ −0.12/t for 1 ≤ |v| ≤ 3 and ≤ −v²/(8t) beyond. Lemma P188 on |v| ≤ 0.2 (Φ₁(iL + v) is analytic for |v| < L), with β = 1 + φ/2, gives ∫ = e^{π²/(20τ)}(2πτ/β)^{1/2}(a₁(iL) + O(t)), the rest is smaller by e^{−c/t}, and a₁(iL)·β^{−1/2} = φ^{−1/2}·φ·(1 + φ/2)^{−1/2} = (2φ/(2 + φ))^{1/2} = (2/√5)^{1/2}. ∎

**Corollary 49 (proved).** As t → 0+: 𝒪(−e^{−t}) = Σ_n (−1)ⁿOE(n)e^{−nt} = 2·3^{−1/4}·cos(V/(2t) + π/4) + O(t), and 𝒪(e^{−t}) = (2/√5)^{1/2}·e^{π²/(20t)}·(1 + O(t)).

*Proof.* At σ = 0: 𝒪(−e^{−t}) = Re[(1 + i)·g_i(t)] = (2/√3)^{1/2}·Re[(1 + i)e^{iV/(2t)}] + O(t) by Lemma P189 (a), and (2/√3)^{1/2}·√2 = 2·3^{−1/4}. The second statement is Lemma P189 (c). ∎

These are the leading terms of the two expansions of v45, with error bounds, and in the sector (Lemma P189): at q = −1 the function is bounded and oscillates on the radius, and it is exponentially large on one side of the radius for each of its two parts.

*Check* (script, part 4): g_i(τ)e^{−iV/(2τ)}/(2/√3)^{1/2} − 1 = −0.136i·τ + … at σ = 0 (the β₁ = −(17√3/216)i of v45) and below 0.6|τ| for σ up to 3.8; |g_i| < e^{V/(8t)} for σ < 0; 𝒪(−e^{−t}) − 2·3^{−1/4}cos(V/(2t) + π/4) = 0.00629, 0.00350, 0.00197, 0.00102 at t = 0.04, 0.02, 0.01, 0.005 (the next term is of the modulus 0.207·t).

---

## 6. The parity term

**Theorem 195 (proved).** The statement of §0 item 1.

*Proof.* Let t = t_n, so that nt² = V/4 and nt = V/(4t) = √(Vn)/2. Cauchy's formula on |q| = e^{−t}: OE(n) = (1/2π)∫_{−π}^{π} 𝒪(e^{−t+iθ})e^{n(t−iθ)}dθ.

*The rest of the circle.* For λt ≤ |θ| ≤ π − λt, Lemma P186 (c): the integrand is at most 2t^{−1/2}·exp(nt + π²/(48t) + Ct^{−1/2}log(1/t)), and nt + π²/(48t) = (½ + π²/(24V))·√(Vn) = 0.91192·√n. So this part is O(e^{0.912√n}).

*The arc at q = −1.* Put θ = π + θ′, |θ′| ≤ λt, and τ = t − iθ′ = t(1 + iσ), σ = −θ′/t. Then e^{−t+iθ} = −e^{−τ} and e^{n(t−iθ)} = (−1)ⁿe^{nτ}, so this part is (−1)ⁿW*(n) with

    W*(n) = (t/2π)·∫_{−λ}^{λ} 𝒪(−e^{−τ})·e^{nτ} dσ = Re[(1 + i)·𝒥],        𝒥 = (t/2π)·∫_{−λ}^{λ} g_i(t(1 + iσ))·e^{nt(1+iσ)} dσ,

because the term with g_{−i}(τ) = conj(g_i(τ̄)) is the complex conjugate of the term with g_i after σ → −σ. For σ ≤ 0, Lemma P189 (b): the integrand is at most Ct^{−C}e^{nt + V/(8t)} = Ct^{−C}e^{0.75√(Vn)}. For σ ≥ 0, Lemma P189 (a):

    g_i(τ)·e^{nτ} = e^{(V/(4t))·h(σ)}·((2/√3)^{1/2} + ε),        h(σ) = 1 + iσ + 2/(σ − i),

since nτ = (V/(4t))(1 + iσ) and iV/(2τ) = (V/(4t))·2i/(1 + iσ). Here Re h(σ) = 2 − (1 − σ)²/(1 + σ²) ≤ 2 − (1 − σ)²/16, h(1) = 2 + 2i, h′(1) = i − 2/(1 − i)² = 0, h″(1) = 4/(1 − i)³ = −1 + i. Lemma P188, with the real parameter 4t/V in the place of τ, Ψ(v) = h(1 + v) − h(1), β = 1 − i, on |v| ≤ 1; outside, Re h ≤ 2 − 1/16; and the term with ε is at most Ct·e^{V/(2t)}·∫e^{−(V/(64t))(1−σ)²}dσ = O(t^{3/2})·e^{V/(2t)}. So

    𝒥 = (t/2π)·e^{(V/(2t))(1+i)}·(8πt/(V(1 − i)))^{1/2}·((2/√3)^{1/2} + O(t)).

With V/(2t) = √(Vn), t^{3/2} = V^{3/4}/(2^{3/2}n^{3/4}) and (1 − i)^{−1/2} = 2^{−1/4}e^{iπ/8}:

    (1 + i)·𝒥 = (2/√3)^{1/2}·(V/2)^{1/4}·(2π)^{−1/2}·n^{−3/4}·e^{√(Vn)}·e^{i(√(Vn) + 3π/8)}·(1 + O(n^{−1/2})),

and (2/√3)^{1/2}(V/2)^{1/4}(2π)^{−1/2} = (V/(6π²))^{1/4} = C₀. The real part is the term of the theorem; the part σ ≤ 0 and the rest of the circle are smaller by factors e^{−0.25√n} and e^{−0.095√n}.

*The arc at q = 1* is M*(n) by definition. ∎

**Remarks.** (1) *What M* is.* For any other λ′ ≥ λ (bounded) in the definition, M* changes by O(e^{0.912√n}), by Lemma P186 (c). By Proposition K′ of v49 (proved there, given Proposition J), 𝒪 = A(P)·J₀ + iP^{3/4}B(P)·J₂ with P = e^{−2π²/τ}; on the arc |P| ≤ e^{−2π²/(16t)}, so up to terms that are exponentially smaller than everything above, M* is the integral of the state integral J₀ over the arc. (2) *A statement without M*.* Corollary 49 does not involve M*: the alternating sum of the OE(n) with the weights e^{−nt} is bounded and oscillates with the frequency V/2 in 1/t, although the sum without signs is of the size e^{π²/(20t)}. (3) *The remainder.* In the script the remainder OE − M* − (−1)ⁿW* is 173, −297 at n = 400, 401 and 6.9·10⁸, −6.6·10⁸ at n = 1600, 1601, far below the bound e^{0.912√n} (8·10⁷, 7·10¹⁵) and of the size e^{0.51√n} of the terms of the roots of order 4 in v48.

---

## 7. The arc at q = 1

**Theorem 196 (proved).** M*(n) = e^{π√(n/5)}/(2√5·n^{3/4})·(1 + O(n^{−1/2})).

*Proof.* M*(n) = (1/2πi)∫_Γ g₁(τ)e^{nτ}dτ over the segment Γ from t_n(1 − iλ) to t_n(1 + iλ). Let t₁ = π/(20n)^{1/2}, so that nt₁ = π²/(20t₁) = (π/(2√5))√n, and t₁ > t_n. g₁ is analytic in Re τ > 0, so Γ may be replaced by the path from t_n(1 − iλ) along the ray σ = −λ to t₁(1 − iλ), then along Re τ = t₁ to t₁(1 + iλ), and back along the ray σ = λ.

On the two rays, Lemma P186 (c) applies with t = Re τ ∈ [t_n, t₁] and |θ| = λt: |g₁(τ)e^{nτ}| ≤ exp(n·Re τ + π²/(48·Re τ) + C n^{1/4}log n). The exponent is convex in Re τ; at t_n it is 0.912√n and at t₁ it is (0.7025 + 0.2927)√n < √n.

On Re τ = t₁ with 1 ≤ |σ| ≤ λ, Lemma P189 (d): |g₁(τ)e^{nτ}| ≤ Ct₁^{−C}·exp(nt₁ + 0.483/t₁) ≤ Ct₁^{−C}·e^{1.3901√n} (rounded conservatively 10 Dec 2026), and π/√5 = 1.4050.

On Re τ = t₁ with |σ| ≤ 1, Lemma P189 (c): g₁(τ)e^{nτ} = e^{(π²/(20t₁))·h₁(σ)}·((2/√5)^{1/2} + ε), h₁(σ) = 1 + iσ + 1/(1 + iσ), Re h₁ = 2 − σ²/(1 + σ²) ≤ 2 − σ²/2, h₁(0) = 2, h₁′(0) = 0, h₁″(0) = −2. Lemma P188 with the real parameter 20t₁/π², β = 2:

    M*(n) = (t₁/2π)·e^{π²/(10t₁)}·(2π·20t₁/(2π²))^{1/2}·((2/√5)^{1/2} + O(t₁)) + O(e^{1.391√n}).

With π²/(10t₁) = π√(n/5), t₁^{3/2} = π^{3/2}/(20n)^{3/4} and (2/√5)^{1/2}·20^{1/2}·π^{−1/2}·π^{3/2}/(2π·20^{3/4}) = (2/√5)^{1/2}/(2·20^{1/4}) = 1/(2√5), this is the statement. ∎

*Check* (script, part 5), M*(n) and W*(n) by numerical integration over the arcs, OE(n) exactly:

| n | OE(n) | M*(n) | W*(n) | OE − M* − (−1)ⁿW* | (W*/(C₀n^{−3/4}e^{√(Vn)}) − cos(√(Vn) + 3π/8))·√n | (M*·2√5·n^{3/4}e^{−π√(n/5)} − 1)·√n |
| --- | --- | --- | --- | --- | --- | --- |
| 100 | 8736 | 8661.544 | 75.873 | −1.42 | 0.253 | −0.3075 |
| 101 | 9136 | 9222.665 | 92.377 | 5.71 | 0.237 | −0.3075 |
| 400 | 3930015413 | 3931807069.2 | −1791828.8 | 173 | 0.0145 | −0.3062 |
| 401 | 4066601880 | 4064732918.8 | −1869257.8 | −297 | 0.0179 | −0.3062 |
| 900 | 2.71883337615·10¹⁵ | 2.71880407381·10¹⁵ | 2.930081·10¹⁰ | 1.53·10⁶ | −0.117 | −0.3062 |
| 901 | 2.78086992152·10¹⁵ | 2.78089969621·10¹⁵ | 2.977310·10¹⁰ | −1.58·10⁶ | −0.119 | −0.3062 |
| 1600 | 2.23750713046·10²¹ | 2.23750749357·10²¹ | −3.631124·10¹⁴ | 6.92·10⁸ | 0.166 | −0.3061 |
| 1601 | 2.27608253654·10²¹ | 2.27608217246·10²¹ | −3.640804·10¹⁴ | −6.63·10⁸ | 0.166 | −0.3061 |

---

## 8. Remarks, what did not work, open questions

1. **Why this route works.** The state integrals of v43 to v49 give 𝒪 near q = 1 and q = −1 exactly, but say nothing about the rest of the circle, and Jang's paper and the note name that as the obstacle. Lemma P184 holds in the whole disc, and in it the absolute value of the integrand is a Gaussian times |1/(z; Q)_∞|, an infinite product, for which the classical majorant by the roots of unity is available (Lemma P186). The majorant loses a constant factor in the exponent near q = ±1 (π²/12 against π²/20 and V/4), but away from the two arcs it is below V/4, and that is all that is needed. Near q = ±1 the same integral is a Laplace integral whose exponents are explicit (Lemma P187): on the real line, Re Φ_i is exactly −(3/8)(u + π/6)², and Im Φ_i is half the Clausen function, with its maximum V at the saddle.
2. **All orders.** Lemma P188 extends to every order (more terms of Ψ, a and of r in Lemma P185), and gives g_i(τ) = (2/√3)^{1/2}e^{iV/(2τ)}(1 + b₁τ + … + b_{J−1}τ^{J−1} + O(|τ|^J)) in the sector, and the same for g₁; then OE(n) − M*(n) and M*(n) have expansions in Bessel functions as in the note. This is written out and proved in v190 (Lemmas P190 to P194, Theorems 197, 198), where b_j = β_j and a_j = α_j are shown for j ≤ 20 by exact computation; for all j that is open. The expansion is of OE(n) − M*(n), not of the arc integral W*(n) itself, whose sharp ends are felt at the relative size e^{−0.26√n} (v190 §5 Remark 1).
3. **What Conjecture 1 of the note says beyond the theorem.** There M(n) is the Bessel series with the coefficients α_j, cut at its smallest term, and the claim is OE(n) = M(n) + (−1)ⁿW(n) + O(e^{c√n}) with c < √V. By Theorems 195 and 196 this is equivalent to M*(n) − M(n) = O(e^{c√n}): a statement about the series of the state integral J₀ alone (its smallest term should be of the relative size e^{−5.6√n}, by the Borel singularity −2π²/5 found numerically in v48), not about the circle. It needs a bound for the remainder of that series at its smallest term, which Lemma P188 does not give.
4. **What did not work.**

   | what was tried | outcome | what it means |
   | --- | --- | --- |
   | The majorant S of Lemma P185 (a) on the whole circle | near q = 1 it gives π²/(12t(1 + σ²)^{1/2}), above π²/(20t) for |σ| < 4/3; near q = −1 the same, above V/(4t) for |σ| < 3.1 | the two arcs need the integral itself (Lemma P189); the majorant is for the rest |
   | The bound (★) on the real line for g₁ at |σ| < 1 | sup = π²/12 + m(s), above π²/20·(1 + s²) for |s| < 0.9 | the line must be moved to Im ũ = log φ, through the saddle e^{iũ} = 1/φ (Lemma P187 (c)) |
   | Moving the line for g_i to the real axis everywhere | the point w = 1 of the product is on it | only the interval around the saddle is moved; the rest stays at the height t/2 |
   | A definition of the main term without an arc (to state the theorem as in the note) | needs the series of J₀ with a remainder bound | Theorem 195 is stated with M*; remark 3 |
   | In the script: the first values of OE(n) from memory, as a sequence of the OEIS | they were wrong | the script counts the partitions directly for n ≤ 30; no OEIS number is given |

5. **Open.** (a) A check by the second instance; a comparison with the method of Folsom, Males, Rolen and Storzer for v₁ (Watson's contour; `docs/odd-even-partitions-note-v4.md`), which was not consulted for this proof. (b) Remark 3: the remainder of the series of J₀, hence Conjecture 1 as stated. (c) Remark 2 is written out in v190; b_j = β_j for all j is open. (d) The roots of order 4, 3, 6, …: Lemma P186 (a) gives π²/(12k²t) on each Farey arc, so the same scheme with more arcs is possible; the arcs need the twisted integrals of Lemma P184 with c a root of unity and a Gauss sum in front. (e) The theta-weighted sums of v47 (Conjecture 2 of the note) and the function v₁. (f) The same integral for the other Nahm sums of the project with one factor (the rest of the circle is always bounded by the product), and whether a version in two variables exists for the 126 functions.

## Scripts

`psi_star/v189/wobble.py` with `run_log.txt` (20 checks, about 6 minutes; mpmath, numpy); `psi_star/v189/README.md`.
