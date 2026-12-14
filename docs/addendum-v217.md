# Mock theta search: addendum v217 (the odd-even partitions on the whole circle: the majorant of v189 near every root of unity; outside two sectors at q = ±1 and two at q = ±i, |𝒪(q)| ≤ exp(π²/(180t) + …); the same for θ₄·𝒪 outside one sector at q = −1 and two at ±i; a sharper bound on the side where the exponential is small; the lemmas at q = ±1 in a wider sector)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v216.md`. Task: the two items left open in v216 §8: the majorant of Lemma P186 of v189 away from the roots of the orders 3, 4, 6, and the lemmas at q = ±1 in a sector wide enough that the rest of the circle is below e^{Cl₂/(16t)}.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v217/check_v217.py`, own code (mpmath, numpy); nothing from `circle.py`; 27 seconds). The proofs of **Lemmas P265, P266, P267**, **Theorem 230** and **Corollary 81** were read; no gap. The points of §5 item 5: Lemma P265 in the case k | m (|Im(kjy)| ≤ π and the bounded function 1/(1 − e^{−w}) − 1/w); the four cases of Lemma P266; that the proofs of Lemmas P189 (a) and P192 (a) use the sector only through 1 + σ² and closed sub-sectors of the right half-plane; the cases k = 1, 2, 3, ≥ 4 of Theorem 230 (a). Tested: **Lemma P265**: (S − π²/(6k²|y|))/(t^{−1/2}log(1/t)) ≤ 0.12 for 750 (t, β) (random β and β near h/k, k ≤ 5, t = 0.01, 0.0025, 0.0009), and |1/(1 − e^{−w}) − 1/w| ≤ 0.97 on the strip; **Lemma P266**: the largest (Re Φ_i − s·Im Φ_i)/(1 + s²) on |u| ≤ 14, 0 ≤ s ≤ 60 is 0.0263, and all numbers of the four cases (the interval table, 0.749, 0.753, 9.39, the negative discriminant; the three bounds divided by 1 + s² at most 0.0294, 0.0278, 0.0032); **Lemma P267** (c) on a grid (|u| ≤ 30, |s| ≤ 60) and b(1), b(√15), b(15); (b): g_i in the wide sector, |g/lead − 1 − β₁τ|/|τ|² = 0.143, 0.145, 0.148 at σ = 6, 10, 14; **Theorem 230** (a): the largest t·log|𝒪(q)| outside the sectors at t = 0.01 is 0.0563 at θ = 2.096, next to 2π/3 (π²/180 = 0.0548), and 0.0206 near 2π/5; the constants of the cases; **Corollary 81**: max ((π/6)σ − π²/6)/(1 + σ²) = 0.0407 at σ = 6.44, the transformation of θ₄ at two τ, and the largest t·log|θ₄𝒪| outside the sectors at t = 0.01 is 0.049. One number of the table of §5 differs: t·log|g_i(τ)| at σ = −0.5, t = 0.002 is −0.203 (= σV/(2(1 + σ²))), not −0.157; the other five values of that row agree (the series needs about 200 digits there, because its terms reach e^{0.44/t}). This changes nothing in the proofs. My slip: my first evaluation of g_i at σ < 0 stopped the series relative to the sum, which is e^{−0.2/t} while the terms reach e^{0.44/t}, and gave values that depended on the precision.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m; θ₄(q) = Σ_{n∈ℤ} (−1)ⁿq^{n²}. Q = e^{−2τ}, τ = t(1 + iσ), t > 0; V = Cl₂(π/3) = 1.01494; λ = √15 and

    Λ = √224 = 14.967    (so that (1 + Λ²)^{1/2} = 15);        𝒮_Λ = {τ: |σ| ≤ Λ}.

g_c(τ) = Σ_m c^m·e^{−τm(m+1)/2}/(Q; Q)_m, Φ₁(u) = −u²/2 + Li₂(e^{iu})/2, Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2 and S(t, β) = Σ_{m≥1} e^{−mt/2}/(m·|1 − e^{−2mt+imβ}|) are as in v189; α_j, β_j are the coefficients of the note (v213). "The sector of the width μ at ζ" is the set of the q = ζ·e^{−τ} with |σ| ≤ μ, that is the arc |arg q − arg ζ| ≤ μt of the circle |q| = e^{−t}. C denotes constants that may change from line to line.

---

## 0. Summary

1. **Lemma P265 (the majorant near every root; proved; §1).** If h/k approximates β/(2π) as in Lemma P186 of v189, then S(t, β) ≤ π²/(6k²·|2t − iβ₀|) + C·t^{−1/2}·log(1/t), β₀ = β − 2πh/k, for every k (in v189: for k = 1). At the angular distance σt from a root ζ with ζ² = e^{2πih/k} this is π²/(12k²·t·(1 + σ²)^{1/2}).
2. **Theorem 230 (𝒪 on the circle; proved, given the lemmas here and v190, v215, v216; §4).** For q = e^{−t+iθ} outside the sectors of the width Λ at ±1 and of the width λ at ±i:

       |𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t)).

   π²/180 = 0.0548 is below V/16 = 0.0634, the size of the two exponentials at q = ±i (v215). The constant is attained at the roots of the order 3 (Theorem 228 of v216). Inside the four sectors the theorem lists what is proved.
3. **Corollary 81 (θ₄·𝒪 on the circle; proved, given Theorem 230; §4).** The same bound holds for θ₄(q)·𝒪(q) outside the sector of the width Λ at q = −1 and the two sectors at ±i: near q = 1 the factor θ₄ is small enough. This is the bound on the rest of the circle that Conjecture 2 of the note needs.
4. **Lemma P266 (the side where the exponential is small; proved; §2; with the constant 0.0265 in v223, Lemma P283).** Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.035·(1 + s²) for all real u and all s ≥ 0 (v189 has V/8 = 0.127 for s ≤ √15). So for σ ≤ 0: |g_i(τ)| ≤ C·t^{−C}·e^{0.035/t}, and the error terms e^{V/(32t)} of Theorem 227 (v215) and e^{V/(72t)} of Theorem 229 (v216) become e^{0.035/(4t)} and e^{0.035/(9t)}.
5. **Lemma P267 (the wider sector at q = ±1; proved, given the lemmas of v189 and v190; §3).** The product lemmas of v189, v190 hold in every sector 𝒮_Λ. At q = −1 the expansion of g_i to every order holds for 0 ≤ σ ≤ Λ. At q = 1: |g₁(τ)| ≤ C·t^{−C}·e^{b(σ)/t} with b(σ) = (π²/12 + (π/6)|σ|·e^{−π/(2|σ|)})/(1 + σ²) for |σ| ≤ Λ.
6. **What the numbers say beyond the proofs (verified; §5).** For 1 ≤ σ ≤ 15, t·log|g₁(τ)| is π²/(20(1 + σ²)) to three digits, far below b(σ): the expansion at q = 1 seems to hold in the whole wide sector, but the proof of v189 (a horizontal line through the saddle) does not give it for |σ| > 1. For σ < 0, |g_i(τ)| is of the size |e^{iV/(2τ)}|, exponentially small.
7. **Checks (`psi_star/v217/circle.py`, 13 seconds, 9 checks).**
8. **What is not done.** The expansion at q = 1 for 1 < |σ| ≤ Λ; anything about the coefficients. For Conjecture 2 the remaining input is the series at q = −1 cut with an error below e^{(√V/2)√n} in the wide sector (v215 §7, item 3; done in v218 up to that size: Theorem 231 there).

---

## 1. The majorant near every root

**Lemma P265 (proved).** Let 0 < t ≤ 1/4, N = ⌊t^{−1/2}⌋, β real, and let h, k be coprime integers with 1 ≤ k ≤ N and |β/(2π) − h/k| ≤ 1/(kN). Put β₀ = β − 2πh/k and y = 2t − iβ₀. Then

    S(t, β) ≤ π²/(6k²·|y|) + C·t^{−1/2}·log(1/t).

*Proof.* The proof of Lemma P186 (a), (b) of v189. With Q = e^{−2t+iβ}: the terms with m > N/2 contribute at most 4t^{−1/2} + log(4/t). Let m ≤ N/2. If k does not divide m: ‖mβ/(2π)‖ ≥ 1/k − m/(kN) ≥ 1/(2k), so |1 − Q^m| ≥ 1/k, and these terms contribute at most N(1 + log N). If m = kj: Q^m = e^{−2tm+imβ₀}·e^{2πijh} = e^{−kjy}, and |Im(kjy)| = m|β₀| ≤ (N/2)·2π/(kN) ≤ π. The function 1/(1 − e^{−w}) − 1/w is bounded on Re w ≥ 0, |Im w| ≤ π, so 1/|1 − Q^m| ≤ 1/(kj|y|) + C, and the terms contribute at most Σ_j [1/(k²j²|y|) + C/(kj)] ≤ π²/(6k²|y|) + C(1 + log N). ∎

Since |y| ≥ 2t this contains Lemma P186 (a). For q = ζ·e^{−τ}, where ζ = e^{iπh/k} (so ζ² = e^{2πih/k}) and β = 2·arg q: β₀ = −2tσ and |y| = 2t(1 + σ²)^{1/2}.

*Check* (script, part A). For 834 triples (t, β, h/k) with t = 0.01, 0.0025, 0.0009 (random β, and β near the fractions with k ≤ 5): (S − π²/(6k²|y|))/(t^{−1/2}log(1/t)) ≤ 0.13.

---

## 2. The side where the exponential is small

**Lemma P266 (proved).** For all real u and all s ≥ 0: Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.035·(1 + s²).

*Proof.* Im Φ_i(u) = ½·Cl₂(x′) with x′ = u + π/2, and Re Φ_i(u) ≤ −(3/8)(x′ − π/3)² ≤ 0, with equality for 0 ≤ x′ ≤ 2π (Lemma P187 (a) of v189). If Cl₂(x′) ≥ 0 the left side is at most 0. Otherwise x′ = 2πj − y with an integer j and 0 < y < π, and the left side is Re Φ_i(u) + (s/2)·Cl₂(y).

*j = 0.* Re Li₂(e^{ix′}) = π²/6 − y(2π − y)/4, so Re Φ_i(u) = −(y + π/2)²/2 + π²/12 − y(2π − y)/8 = −(3/8)y² − (3π/4)y − π²/24, and the left side is at most −π²/24 + max_{0<y<π} [(s/2)Cl₂(y) − (3π/4)y]. Cl₂ is concave on (0, π), so the maximum is at the point y\* with 2 sin(y\*/2) = e^{−3π/(2s)}, and it equals (s/2)∫_0^{y\*} log(sin(y\*/2)/sin(x/2))dx ≤ (s/2)∫_0^{y\*} log(y\*/x)dx = (s/2)·y\* ≤ (π/6)·s·e^{−3π/(2s)} (sin(x/2)/x decreases; arcsin x ≤ (π/3)x on [0, ½]). So it suffices that L(s)·s ≤ 0.035s² + 0.4462, where L(s) = (π/6)e^{−3π/(2s)} is increasing and 0.4462 < 0.035 + π²/24. For s ≤ 6.3: L(s) ≤ 0.5236·e^{−0.748} < 0.2479 and 0.035s² + 0.4462 ≥ 2(0.035·0.4462)^{1/2}·s > 0.2499·s. For s ≥ 6.3 it suffices that L(s) ≤ r(s) = 0.035s + 0.4462/s, which is increasing there; on [6.3, 7.5], [7.5, 9.5], [9.5, 12.5], [12.5, 15]: L at the right end is below 0.2794, 0.3189, 0.3592, 0.3825, and r at the left end is above 0.2913, 0.3219, 0.3794, 0.4731. For s ≥ 15: L(s) ≤ 0.5236 ≤ 0.035·15.

*j = 1.* Here x′ = 2π − y ∈ (π, 2π) and Re Φ_i(u) = −(3/8)(5π/3 − y)². (α) With Cl₂(y) ≤ V and 5π/3 − y ≥ 2π/3: the left side is at most sV/2 − π²/6. (β) Cl₂ is concave with Cl₂(π) = 0 and Cl₂′(π) = −log 2, so Cl₂(y) ≤ (π − y)·log 2; with z = π − y: the left side is at most −(3/8)(2π/3 + z)² + (s·log 2/2)·z ≤ −π²/6 + (s·log 2/2 − π/2)₊²/(3/2). For s ≤ 10, (β) gives at most −π²/6 for s ≤ π/log 2 = 4.53, and beyond at most its value 0.749 at s = 10, while 0.035(1 + s²) ≥ 0.753 for s ≥ 4.53. For s ≥ 10, (α): 0.035s² − (V/2)s + 0.035 + π²/6 ≥ 0 for s ≥ 9.39.

*j ≠ 0, 1.* Then |x′ − π/3| ≥ 7π/3, Re Φ_i(u) ≤ −(3/8)(7π/3)² < −20.1, and sV/2 − 20.1 ≤ 0.035(1 + s²) for all s (the discriminant is negative). ∎

*Check* (script, part B). On the grid |u| ≤ 14 (step 0.0005), 0 ≤ s ≤ 60 (step 0.05) the largest value of the left side divided by 1 + s² is 0.0263. The three bounds of the proof, divided by 1 + s², are at most 0.0294, 0.0278, 0.0032 on 0 < s ≤ 200.

The constant V/8 of Lemma P187 (b) of v189 came from the estimate −s·Im Φ_i ≤ sV/4 on the set Cl₂ ≥ −V/2; the proof above uses that Re Φ_i is negative where Cl₂ is.

---

## 3. The wider sector at q = ±1

**Lemma P267 (proved, given Lemmas P185, P187, P189 of v189, Lemmas P190, P191, P192 of v190 and Lemma P266).** Let Λ ≥ λ (any fixed number).

(a) Lemma P185 (b) of v189 and Lemma P191 of v190 hold for τ ∈ 𝒮_Λ, with constants that depend on Λ; hence so do Lemma P257 of v215 and Lemma P260 of v216.

(b) *q = −1.* For every J ≥ 1 there are t₀, C such that for 0 < t ≤ t₀: for 0 ≤ σ ≤ Λ: g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} β_j·τ^j + ε), |ε| ≤ C|τ|^J; for −Λ ≤ σ ≤ 0: |g_i(τ)| ≤ C·t^{−C}·e^{0.035/t}.

(c) *q = 1.* For all real u and s: Re Φ₁(u) − s·Im Φ₁(u) ≤ π²/12 + (π/6)·|s|·e^{−π/(2|s|)}. There are t₀, C such that for 0 < t ≤ t₀ and |σ| ≤ Λ:

    |g₁(τ)| ≤ C·t^{−C}·e^{b(σ)/t},        b(σ) = (π²/12 + (π/6)·|σ|·e^{−π/(2|σ|)})/(1 + σ²)    (b(0) = π²/12).

*Proof.* (a) The two proofs use of the sector 𝒮 only that it is a closed sector inside the right half-plane: the functions r, r_K and ρ₁ are analytic there with the stated bounds (their poles are on the imaginary axis), and t/|τ| ≥ (1 + λ²)^{−1/2}, Re y ≥ |y|·(1 + λ²)^{−1/2}; with Λ in the place of λ the constants change.

(b) The proofs of Lemma P189 (a) of v189 and Lemma P192 (a) of v190, with (a) and with 1 + σ² ≤ 1 + Λ² where 1 + σ² ≤ 16 was used: on the interval I, by Lemma P187 (a) and σ ≥ 0, Re((Φ_i(v) − iV/2)/τ) ≤ −(3/8)(v + π/6)²/((1 + Λ²)t), so Lemma P190 applies with κ = (3/8)/(1 + Λ²); the segments and the rest of the line get the same constant in their exponents. The bound for σ ≤ 0: (★) of v189, which holds with Λ in the place of λ by (a), with Re(Φ_i(u′)/τ) = (Re Φ_i − s·Im Φ_i)/(t(1 + s²)), s = −σ; by Lemma P266 this is at most 0.035/t, and for |u′| ≥ 8 + 2Λ, by Lemma P187 (a), Re Φ_i − s·Im Φ_i ≤ −(3/8)(u′ + π/6)² + ΛV/2 ≤ −u′²/8.

(c) By the symmetry Φ₁(−u) = conj Φ₁(u) let s ≥ 0. For |u| ≤ 2π: Re Φ₁(u) = π²/12 − (π/4)|u| − (3/8)u² ≤ π²/12, and −s·Im Φ₁(u) = −(s/2)Cl₂(u) is positive only for −π < u < 0 and for π < u < 2π. For −π < u < 0 the left side is at most π²/12 + max_{0<y<π} [(s/2)Cl₂(y) − (π/4)y] ≤ π²/12 + (π/6)·s·e^{−π/(2s)}, as in the proof of Lemma P187 (d) of v189 (and of Lemma P266 above). For π < u < 2π it is at most π²/12 − π²/4 − 3π²/8 + sV/2 < sV/2; for |u| ≥ 2π at most −u²/2 + π²/12 + sV/2 < sV/2; and sV/2 ≤ (π/6)s ≤ π²/12 + (π/6)·s·e^{−π/(2s)}, because V/2 < π/6 and e^{−x} ≥ 1 − x. For |u| ≥ 2π + 2Λ and s ≤ Λ the left side is at most −u²/4. The bound for g₁ follows from (★) of v189 (with (a)), where Re(Φ₁(u′)/τ) = (Re Φ₁ − s·Im Φ₁)/(t(1 + s²)), s = −σ. ∎

b decreases from 0.466 at σ = 1 to 0.136 at σ = √15 and 0.035 at σ = 15. For |σ| ≤ 1 Lemma P189 (c) of v189 gives the true size e^{π²/(20t(1+σ²))}; for |σ| > 1 the bound b is crude (§5).

---

## 4. The circle

**Theorem 230 (𝒪 on the circle; proved, given Lemmas P265, P266, P267, Corollary 80 of v216, Theorem 227 of v215 and Lemma P192 of v190).** There are t₀, C such that for 0 < t ≤ t₀ and q = e^{−t+iθ}:

(a) *The rest of the circle.* If θ has the distance at least Λt from 0 and from π, and at least λt from ±π/2 (modulo 2π), then

    |𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t)).

(b) *Near ±i.* For q = i·e^{−τ}, 0 ≤ σ ≤ λ: 𝒪(q) = e^{iV/(8τ)}·(Σ_{j<J} d⁺_jτ^j + O(|τ|^J)) + O(t^{−C}·e^{0.00875/t}), and the mirror statements of Theorem 227 of v215, with this error term.

(c) *Near −1.* For q = −e^{−τ}, 0 ≤ σ ≤ Λ: 𝒪(q) = ½(1 + i)·(2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + O(|τ|^J)) + O(t^{−C}·e^{0.035/t}); for −Λ ≤ σ ≤ 0 the complex conjugate statement (𝒪(−e^{−τ}) = conj 𝒪(−e^{−τ̄})).

(d) *Near 1.* For q = e^{−τ}: for |σ| ≤ 1, 𝒪(q) = (2/√5)^{1/2}·e^{π²/(20τ)}·(Σ_{j<J} α_jτ^j + O(|τ|^J)); for 1 ≤ |σ| ≤ Λ, |𝒪(q)| ≤ C·t^{−C}·e^{b(σ)/t}.

*Proof.* (a) Let N = ⌊t^{−1/2}⌋ and, by Dirichlet's theorem, h/k with 1 ≤ k ≤ N, (h, k) = 1 and |θ/π − h/k| ≤ 1/(kN). By the proof of Lemma P186 (c) of v189, |𝒪(q)| ≤ 2t^{−1/2}·e^{S(t, 2θ)} for every q on the circle, and Lemma P265 applies with β = 2θ, β₀ = 2(θ − πh/k), |y| = 2(t² + (θ − πh/k)²)^{1/2}. k = 1: πh is 0 or π modulo 2π, so |y| ≥ 2t(1 + Λ²)^{1/2} = 30t and S ≤ π²/(180t) + …. k = 2: πh/2 is ±π/2, |y| ≥ 2t(1 + λ²)^{1/2} = 8t, S ≤ π²/(192t) + …. k = 3: ζ = e^{iπh/3} is a root of the order 3 or 6. If |θ − πh/3| ≥ λt: S ≤ π²/(432t) + …. Otherwise q = ζ·e^{−τ} with |σ| ≤ λ, and Corollary 80 of v216 gives |𝒪(q)| ≤ C·t^{−C}·e^{π²/(180t)}. k ≥ 4: |y| ≥ 2t, S ≤ π²/(12k²t) + … ≤ π²/(192t) + ….

(b) The term 𝔈 of Theorem 227 of v215 comes from Lemma P259 (b) there, which bounds the exponent of (★₄) by Lemma P258 (b): Re Φ⁽⁴⁾ − s·Im Φ⁽⁴⁾ ≤ (1 + s²)·V/32. Since Φ⁽⁴⁾(u) = ¼Φ_i(2u), Lemma P266 gives 0.035(1 + s²)/4 instead. (The same in Lemma P263 (b) and Theorem 229 of v216, where Φ⁽³⁾_i(u) = Φ_i(3u)/9: 0.035/(9t) in the place of V/(72t).)

(c) 𝒪(−e^{−τ}) = ½(1 + i)·g_i(τ) + ½(1 − i)·g_{−i}(τ) and g_{−i}(τ) = conj g_i(τ̄) (v189); Lemma P267 (b) for both.

(d) Lemma P192 (b) of v190 with Theorem 226 of v213, and Lemma P267 (c). ∎

In (c) the first term is the larger one for 0.07 < σ < 14.4 (where σV/(2(1 + σ²)) > 0.035).

**Corollary 81 (θ₄·𝒪 on the circle; proved, given Theorem 230).** There are t₀, C such that for 0 < t ≤ t₀ and q = e^{−t+iθ}, θ at the distance at least Λt from π and at least λt from ±π/2:

    |θ₄(q)·𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t)).

*Proof.* |θ₄(q)| ≤ Σ_n e^{−tn²} ≤ C·t^{−1/2} for all q on the circle. So outside the sector of the width Λ at q = 1 the bound is Theorem 230 (a). Inside it, q = e^{−τ} with |σ| ≤ Λ, and θ₄(e^{−τ}) = (π/τ)^{1/2}·Σ_{n∈ℤ} e^{−π²(n+½)²/τ} (**classical**), so |θ₄(q)| ≤ C·|τ|^{−1/2}·e^{−π²/(4t(1+σ²))} (as Re(1/τ) = 1/(t(1 + σ²)) ≥ 1/(225t₀)). For |σ| ≤ 1, by Theorem 230 (d), |𝒪(q)| ≤ C·e^{π²/(20t(1+σ²))}, and the product is bounded by C·t^{−1/2}. For 1 ≤ |σ| ≤ Λ the exponent of the product, times t(1 + σ²), is at most π²/12 + (π/6)|σ| − π²/4 = (π/6)|σ| − π²/6, and ((π/6)σ − π²/6)/(1 + σ²) ≤ 0.041 for all σ (its maximum is at σ = 6.44). 0.041 < π²/180. ∎

So, for the coefficients c(n) of θ₄·𝒪 (Conjecture 2 of the note): on the circle of the radius e^{−t}, everything outside the wide sector at q = −1 and the two sectors at q = ±i contributes at most e^{nt + π²/(180t) + …}.

---

## 5. Numerics and remarks

| quantity | value | where |
|---|---|---|
| Lemma P265, 834 triples | excess ≤ 0.13·t^{−1/2}log(1/t) | part A |
| Lemma P266 on the grid | 0.0263 (bound 0.035) | part B |
| Lemma P267 (c) on the grid, \|s\| ≤ 60 | holds; quotient up to 1.0000 (at s → 0) | part C |
| g_i at σ = 6, 10, 14, t = 0.002: \|g/lead − 1 − β₁τ\|/\|τ\|² | 0.143, 0.145, 0.148 | part D |
| t·log\|g_i(τ)\| at σ = −0.5, −2, −5, −8, −11, −14 | −0.157, −0.203, −0.097, −0.062, −0.035, −0.014 | part D |
| t·log\|g₁(τ)\| at σ = 1, 2, 4, 8, 12, 15 | 0.247, 0.0986, 0.0289, 0.0075, 0.0033, 0.0021 | part D |
| b(σ) there | 0.466, 0.260, 0.132, 0.066, 0.044, 0.035 | part D |
| π²/(20(1 + σ²)) there | 0.2467, 0.0987, 0.0290, 0.0076, 0.0034, 0.0022 | part D |
| largest t·log\|𝒪(q)\| outside the sectors, t = 0.01, steps of 0.004 in θ | 0.0563 at θ = 2.096 (2π/3 = 2.094); π²/180 = 0.0548 | part E |
| the same near π/3, π/4, 2π/5 | 0.0036, −0.0007, 0.0206 | part E |

1. **What the numbers say beyond the proofs (verified).** (i) For σ < 0 the values of t·log|g_i(τ)| are σV/(2(1 + σ²)) (−0.203 at σ = −2): g_i is there of the size of its exponentially small exponential, far below the bound 0.035. (ii) For 1 ≤ σ ≤ 15 the values of t·log|g₁(τ)| are π²/(20(1 + σ²)) to three digits: the function has the size of the saddle point term in the whole wide sector. The proof of Lemma P189 (c) of v189 uses the horizontal line through the saddle, on which the exponent decreases only for |σ| ≤ 1; for larger |σ| the line would have to be turned (the direction of steepest descent is arg τ/2). (iii) At the roots of the order 5 the scan shows 0.0206, and π²/(20·25) = 0.0197: the exponent of v48 for odd N.

2. **Where the bound of Theorem 230 (a) is sharp.** At the roots of the order 3 (Theorem 228 of v216). The contribution of the edge of the sectors at ±1 has the same constant only because of the choice of Λ; by item 1 (ii) the truth there is π²/(20·225t).

3. **What is closed, and what is left.** Closed: the majorant for all k (v216 §8, item 2 (i)); a bound for 𝒪 and for θ₄·𝒪 on the rest of the circle below e^{V/(16t)}; the lemmas at q = −1 in the wide sector, and a bound at q = 1 there (item 2 (ii)). Left: (i) for Conjecture 2, the series at q = −1 cut with an error below e^{(√V/2)√n} (done in v218, Lemmas P270, P271 and Theorem 231, with an error of that size), now on the arc 0 ≤ |σ| ≤ Λ (the expansion term e^{σV/(2t(1+σ²))} is above e^{V/(16t)} for 0.13 < σ < 7.9); (ii) for the terms of the fourth roots in OE(n) itself, also the two main series at that accuracy and the true size of 𝒪 near q = 1 for 1 < |σ| ≤ Λ; (iii) the series P of Conjecture 2 at q = ±i.

4. **What needed care.**

| what | test and outcome | what it means |
|---|---|---|
| the constant in Lemma P266 | 0.03 would be true (the bound of the proof is 0.0294 at its maximum) but leaves no room for a short proof; 0.035 does | the constant is not optimal; the grid gives 0.0263 |
| the case π < x′ < 2π of Lemma P266 | the bound sV/2 − π²/6 alone gives 0.038 at s = 6.6 | a second bound from the concavity of Cl₂ at π is used for s ≤ 10 |
| the bound b(σ) at q = 1 | it is 4 to 16 times the true exponent for 4 ≤ σ ≤ 15 | enough for θ₄·𝒪 (Corollary 81), not for 𝒪 itself near q = 1 at the level V/16 (it is below V/16 only for \|σ\| > 8.3) |

5. **For the second instance.** Lemma P265 (the case k | m); the four cases of Lemma P266; that nothing else in the proofs of Lemmas P189 (a) and P192 (a) depends on λ; the cases of Theorem 230 (a).

---

## Scripts

`psi_star/v217/circle.py` with `run_log.txt` (9 checks, 13 seconds; mpmath, numpy); `psi_star/v217/README.md`.
