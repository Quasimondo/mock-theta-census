# Mock theta search: addendum v222 (the odd-even partitions: the Borel transform 𝔟_i of the series at q = −1 is analytic on the disc of the radius 0.48, so |β_j| ≤ K·j!·0.48^{−j}; a larger rectangle and a condition at each point in the place of the product domain)

Session of 12 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v221.md`. Task: the certified radius, the first of the things that the arc at q = −1 needs at the level of the sixth roots (Observation M88 of v221).

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v222/check_v222.py`, own code (python-flint ball arithmetic, mpmath); nothing from the script of v222; the β_j from my check of v214; 8 seconds). The proofs of **Lemmas P281, P282** and **Theorem 235** were read; no gap. The new point, that in the integral defining 𝔟_i only the pairs with |s| ≤ |ξ| − |f(u)| occur, so that the condition π|û| + |f(u)| ≥ 0.5 replaces the product domain of v212, is correct as written; the compact set K and the margin 0.5 − ρ′ are enough. Tested: **Lemma P281** in ball arithmetic: the minima of |f| on the four sides of G′ (0.6621, 0.6496, 0.6984 and 0.4833 on the left side; certified bound 0.4827 ≥ 0.482, 48 900 points), the winding number [2.0000000 ± 3·10⁻¹²], the bounds 0.0169 ≤ |1 − e^{iû}| ≤ 4.79 and |f′| ≤ 4.656 < 4.66, and (c): min π|û| + |f| = 0.6801 near the branch point (at u = −1.540 − 0.006i), certified 0.667; f″(x₀); **Theorem 235** (a): |β_j|·0.48^j/j! at j = 0, 10, 20, 40, 60 and |β_j/β_{j−1}|/j at 20, 40, 60 as in the table; the term of the cut in Theorem 231 at σ = 8: 0.1221 with R = 0.385 and 0.0943 with R = 0.48, and the constants 3.3, 1.8.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script: ball arithmetic at grid points and proved Lipschitz bounds), **proved, given …**, **verified** (numerical), **heuristic**.

Notation. As in v211, v212, v218: V = Cl₂(π/3), A₁ = iV/2, Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2, f = A₁ − Φ_i (f_i in v212), û = u + π/2 (so i·e^{iu} = e^{iû}; the branch point is û = 0), x₀ = −π/6 the saddle; G_i = [−1.42, 0.55] × [−1.1, 1.0]; 𝗌 the coordinate with 𝗌²/2 = f and u(𝗌) its inverse; A_i(u) = e^{iu/2}(1 − e^{iû})^{−1/2}, a_i(𝗌) = A_i(u(𝗌))·u′(𝗌); ρ̂ and E the functions of Lemmas P238, P239 of v210 on Ω = {(û, s): û ∉ 2πℤ, |s| < π·dist(û, 2πℤ)}, E_i(u, s) = E(û, s);

    ẽ_i(r, s) = [a_i(𝗌)E_i(u(𝗌), s) + a_i(−𝗌)E_i(u(−𝗌), s)]/√2  (𝗌 = (2r)^{1/2}),        𝔟_i(ξ) = ã_i(ξ) + ξ·∫₀¹ ϑ^{−1/2}·ẽ_i(ϑξ, (1 − ϑ)ξ) dϑ

(v211 §3); β_j the coefficients of the series at q = −1 (the note; b_j = β_j by Theorem 226 of v213); g_i(τ), τ = t(1 + iσ), ϰ = Re(1/τ), γ = γ(σ) as in v218. The new rectangle is

    G′ = [−1.54, 0.75] × [−1.4, 1.2]        (in u; it contains G_i).

---

## 0. Summary

1. **Theorem 235 (the radius 0.48; proved (computer-assisted), given Lemma P282, Lemma P247 (a) of v211 and Theorem 226 of v213; (b) given Lemma P270 of v218, (c) given Lemma P250 of v212; §3).** (a) |β_j| ≤ K·j!·0.48^{−j} for all j (0.385 in v218, 0.28 in v212). (b), (c) The remainder bounds of Lemma P271 (b) of v218 and of Lemma P250 (c) of v212 hold with 0.48 in the place of R = 0.385 and of ρ_i = 0.28. *(Stress test 24a, 24 Dec 2026: the nearest singularity of 𝔟_i is at ξ = iV, |ξ| = V = 1.01494 (Domb–Sykes 1.01492 with exponent −½; Padé poles agree), so the radius 0.48 is set by the certified rectangle, not by 𝔟_i; nothing inside it.)*
2. **Lemma P281 (the rectangle G′; proved (computer-assisted); §1).** |f| ≥ 0.482 on the boundary of G′ and the winding number of f along it is 2; so the inverse u(𝗌) exists on |𝗌|²/2 < 0.482 with values in G′. And π·|û| + |f(u)| ≥ 0.5 for every u in G′.
3. **Lemma P282 (𝔟_i on the larger disc; proved, given Lemma P281 and Lemmas P238, P239 of v210; §2).** 𝔟_i is analytic and bounded on |ξ| ≤ 0.48.
4. **What changed in the method.** v212 used the second factor E_i on the product Ḡ_i × {|s| ≤ 0.4}, which ties the left side of the rectangle to the distance 0.4/π from the branch point. In the integral that defines 𝔟_i(ξ) the point u = u(±(2ϑξ)^{1/2}) has |f(u)| = ϑ|ξ| and the second variable is s = (1 − ϑ)ξ, so only |s| ≤ |ξ| − |f(u)| occurs; the condition π|û| + |f(u)| ≥ 0.5 keeps these pairs in a compact subset of Ω. This is the form that Lemma P240 (c) of v210 has at q = 1. With it the left side can be moved to −1.54 (0.031 from the branch point).
5. **For the arc at q = −1 at the level of the sixth roots** (Corollary 88 of v221): the gain needed there, 0.3953, is now below the radius. Still needed, and not done here: the Laplace form in the direction of τ with that gain and a new contour, for about 0.37 ≤ σ ≤ 18 (done in v225, Lemma P286, for 0.35 ≤ σ ≤ 20); a sharper form of Lemma P266 of v217 (done in v223, Lemma P283); and the cut needs two numbers of terms (v223, Observation M89; v225, Theorem 236).
6. **Numerics (§4).** |β_j|·0.48^j/j! is largest at j = 0 (value 1) and falls to 8·10⁻²³ at j = 60; the quotients |β_j/β_{j−1}|/j rise to 0.969 at j = 60 (1/V = 0.985). Rectangles of this kind reach about 0.50 on the boundary (left side −1.565); |f| = 0.653 at the branch point.

---

## 1. The rectangle

**Lemma P281 (proved (computer-assisted): part A of the script).**

(a) f is analytic on a neighbourhood of Ḡ′, |f′| ≤ 6 there, |f| ≥ ρ′ := 0.482 on the boundary of G′, the winding number of f along the boundary is 2, and x₀ is the only zero of f in G′, a double zero.

(b) There is an analytic 𝗌 on G′ with 𝗌²/2 = f, 𝗌(x₀) = 0, 𝗌′(x₀) = (√3/2)^{1/2}e^{iπ/12}; it maps a subdomain of G′ one-to-one onto the disc |𝗌| < (2ρ′)^{1/2}; the inverse u(𝗌) is analytic there with values in G′, and it continues the inverse of Lemma P248 of v212.

(c) For every u ∈ Ḡ′ the nearest point of 2πℤ to û is 0, |û| ≥ 0.0307, and

    π·|û| + |f(u)| ≥ 0.5.

*Proof.* (a) On Ḡ′: 0.0307 < Re û ≤ 2.3208 and −1.4 ≤ Im û ≤ 1.2, so Li₂(e^{iû}) is analytic (its cut is Re û ∈ 2πℤ, Im û ≤ 0). As in Lemma P248 (a) of v212: f′ = u + (i/2)log(1 − e^{iû}), 1 − e^{iû} = −2i·sin(û/2)·e^{iû/2}, |sin(û/2)|² = sin²(Re û/2) + sinh²(Im û/2) ∈ [sin²(0.0154), sin²(1.1604) + sinh²(0.7)], |e^{iû/2}| ∈ [e^{−0.6}, e^{0.7}], so 0.0169 ≤ |1 − e^{iû}| ≤ 4.80; the imaginary part of the logarithm lies in (−π, 1.17). Hence |log(1 − e^{iû})| ≤ (4.08² + π²)^{1/2} < 5.15 and |f′| ≤ (1.54² + 1.4²)^{1/2} + 2.58 < 4.66 (part B). Part A1: at the 48 900 points of spacing 2·10⁻⁴ on the boundary the smallest value of |f| is 0.4833 (on the left side; 0.6621, 0.6496, 0.6984 on the bottom, right and top side), so |f| ≥ 0.4833 − 6·10⁻⁴ on the boundary; consecutive values differ by at most 0.0004, so the sum of the arguments of their quotients is the change of the argument, and the winding number is 2 (enclosure [2.0000000 ± 3·10⁻¹²]). f(x₀) = f′(x₀) = 0 ≠ f″(x₀) (v189, Lemma P187 (a)), and f has two zeros in G′ with multiplicity.

(b) As Lemma P248 (b) of v212 and Lemma P240 (b) of v210: f/(u − x₀)² has no zero on the simply connected G′, 𝗌 = (u − x₀)(2f/(u − x₀)²)^{1/2}, and by the argument principle 𝗌 takes every value of the disc exactly once in G′, because |𝗌| ≥ (2ρ′)^{1/2} on the boundary. Near 𝗌 = 0 both inverses are the local inverse of 𝗌, so they agree on the smaller disc.

(c) Re û ≥ π/2 − 1.54 > 0.0307, and |û| ≤ (2.3208² + 1.4²)^{1/2} < 2.72 < π. If |û| ≥ 0.16, then π|û| ≥ 0.5026. The part of Ḡ′ with |û| ≤ 0.16 lies in −1.54 ≤ Re u ≤ −1.40, |Im u| ≤ 0.162; part A2 evaluates π|û| + |f(u)| at the 11 410 points of a grid of the step 0.002 there: the smallest value is 0.6801; the function has the Lipschitz constant π + 6, and every point is within 0.002/√2 of a grid point, so the function is at least 0.6801 − 0.0129 = 0.667 on this part. ∎

---

## 2. 𝔟_i on the disc of the radius 0.48

**Lemma P282 (proved, given Lemma P281 and Lemmas P238 (b), P239 (a) of v210).** With the inverse u(𝗌) of Lemma P281 (b), the function 𝔟_i is analytic on |ξ| < 0.482 and bounded on |ξ| ≤ R := 0.48. On |ξ| ≤ 0.28 it is the function 𝔟_i of Lemma P250 of v212.

*Proof.* Let K = {(û, s): u ∈ Ḡ′, |s| ≤ π|û| − 0.02}. K is compact, and K ⊂ Ω because the nearest point of 2πℤ to û is 0 (Lemma P281 (c)). ρ̂ is analytic on Ω and bounded on K (Lemma P238 (b) of v210); K contains with (û, s) the segment from (û, 0) to (û, s), so E is analytic on a neighbourhood of K and bounded on K (Lemma P239 (a) of v210).

Let |ξ| ≤ R and 0 ≤ ϑ ≤ 1, 𝗌 = ±(2ϑξ)^{1/2}. Then |𝗌|²/2 = ϑ|ξ| < ρ′, so u = u(𝗌) ∈ G′ is defined and |f(u)| = ϑ|ξ|. The second argument s = (1 − ϑ)ξ has |s| = |ξ| − |f(u)| ≤ R − |f(u)| ≤ π|û| − (0.5 − R) by Lemma P281 (c). So (û, s) ∈ K. a_i is analytic on |𝗌|²/2 < ρ′ (1 − e^{iû} has no zero on G′) and bounded on |𝗌|²/2 ≤ R. ã_i and ẽ_i are even in 𝗌, hence analytic functions of r = 𝗌²/2. So the integrand ϑ^{−1/2}ẽ_i(ϑξ, (1 − ϑ)ξ) is analytic in ξ for |ξ| < 0.482 (the same argument with a radius between R and ρ′ and the margin 0.5 − ρ′ > 0 in K), bounded for |ξ| ≤ R uniformly in ϑ, and ϑ^{−1/2} is integrable. The last sentence: Lemma P281 (b), and the definition is the same. ∎

---

## 3. The theorem

**Theorem 235 (proved (computer-assisted), given Lemma P282, Lemma P247 (a) of v211 and Theorem 226 of v213; (b) given Lemma P270 of v218; (c) given Lemma P250 of v212).** Let R = 0.48.

(a) There is K with |β_j| ≤ K·j!·R^{−j} for all j ≥ 0.

(b) For 0 < t ≤ t₀, 0.4 ≤ σ ≤ 8 and every J ≥ 1:

    |g_i(τ) − (2/√3)^{1/2}·e^{A₁/τ}·Σ_{j<J} β_jτ^j| ≤ C·t^{−C}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J),        𝔐_J = max{Γ(j + ½)·(|τ|/R)^j: min(J, 0.9γ/|τ|) ≤ j ≤ J}.

(c) For 0 < t ≤ t₀, 0 ≤ σ ≤ √15 and every J ≥ 1 the bound of Lemma P250 (c) of v212 holds with 𝔐_J(ϰ) the largest value of Γ(j + ½)(Rϰ)^{−j} for j between min(J, 0.18ϰ) and J (σ₁ = 0.2 and κ₀ = 0.157 as there).

*Proof.* (a) As Lemma P271 (a) of v218: 𝔟_i = Σ_j 𝔟_{i,j}ξ^j is analytic and bounded on |ξ| ≤ R (Lemma P282), so |𝔟_{i,j}| ≤ K_bR^{−j}; (2/√3)^{1/2}Σ_j b_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j as formal series (Lemma P247 (a) of v211), b_j = β_j (Theorem 226 of v213), and the factor e^{τ/8} as in Lemma P243 (a) of v210.

(b), (c) The proofs of Lemma P271 (b) of v218 and of Lemma P250 (c) of v212 (both that of Lemma P243 (b) of v210) use of 𝔟_i only the Laplace forms of Lemma P270 of v218 and of Lemma P250 (b) of v212, which are unchanged, and the Taylor expansion of 𝔟_i with the bound |𝔟_{i,j}| ≤ K_bR^{−j} on the range of the integration, |ξ| ≤ γ ≤ 0.334 or 0 ≤ ξ ≤ σ₁ = 0.2, both inside the disc; the constants 1/(1 − γ/R) ≤ 3.3 and 1/(1 − σ₁/R) ≤ 1.8 are bounded. ∎

In Theorem 231 of v218 this lowers the exponent of the term of the cut (j = J, the largest value at σ = 8) from 0.1221 to 0.0943, in units of 1/t with t = √V/(4√n). The bound of that theorem does not change: it comes from the arc 8 ≤ σ ≤ √224 (0.12589).

---

## 4. Numerics and remarks

| quantity | value | where |
|---|---|---|
| smallest \|f\| on the sides of G′ (left, bottom, right, top) | 0.4833, 0.6621, 0.6496, 0.6984; certified bound 0.4827 | part A1 |
| winding number of f along the boundary of G′ | [2.0000000 ± 3·10⁻¹²] | part A1 |
| smallest π\|û\| + \|f(u)\| on the grid near the branch point | 0.6801 (at u = −1.540 − 0.006i); certified bound 0.667 | part A2 |
| the bound for \|f′\| on G′ | 4.66 | part B |
| \|β_j\|·0.48^j/j!, j = 0, 10, 20, 40, 60 | 1, 8.8·10⁻⁶, 2.5·10⁻⁹, 3.9·10⁻¹⁶, 8.1·10⁻²³ | part C |
| \|β_j/β_{j−1}\|/j, j = 20, 40, 60 | 0.9364, 0.9607, 0.9689 (1/V = 0.9853) | part C |
| the term of the cut in Theorem 231 of v218 | 0.1221 with R = 0.385, 0.0943 with R = 0.48 | part C |

Other rectangles (smallest |f| on the left, bottom, right and top side; 600 points a side, **verified**, not certified; the winding number is 2 in each case):

| rectangle | left | bottom | right | top |
|---|---|---|---|---|
| G_i = [−1.42, 0.55] × [−1.1, 1.0] | 0.3866 | 0.4286 | 0.4655 | 0.4807 |
| [−1.52, 0.55] × [−1.4, 1.0] | 0.4675 | 0.6621 | 0.4655 | 0.4807 |
| G′ = [−1.54, 0.75] × [−1.4, 1.2] | 0.4833 | 0.6621 | 0.6496 | 0.6984 |
| [−1.55, 0.85] × [−1.5, 1.3] | 0.4912 | 0.7491 | 0.7527 | 0.8226 |
| [−1.56, 1.20] × [−1.7, 1.7] | 0.4990 | 0.9365 | 1.1710 | 1.4212 |
| [−1.565, 1.20] × [−1.7, 1.7] | 0.5030 | 0.9365 | 1.1710 | 1.4212 |

1. **The limit of the method** (heuristic). The left side cannot pass Re û = 0: below the branch point that line is the cut of Li₂. On lines just to the right of it the smallest |f| is about 0.50, so rectangles give a radius of at most about 0.50; |f| = 0.6532 at the branch point itself. The numerical rate of the β_j is V = 1.015 (v214; the quotients above), so the singularity of 𝔟_i nearest to 0 is not reached by any argument of this kind: the disc on which the coordinate 𝗌 has an inverse is smaller than the disc on which 𝔟_i is analytic.

2. **What the larger disc is for.** The Laplace form in the direction of τ (Lemma P270 of v218) integrates 𝔟_i along a ray to the distance γ, and for the level of the sixth roots γ has to exceed V(σ/(2m) − m/36), at most 0.3953 (Observation M88 of v221). With R = 0.48 there is room for γ up to 0.40 or 0.41 and for the factor 0.9(1 + log(R/(0.9γ))) > 1 of the estimates. (For the term of the cut R = 0.48 is not enough with one number of terms: v223, Observation M89.) Lemma P281 (c) is stated for all of G′ so that it serves there too: on a ray, the pairs are (u(±(2ξ)^{1/2}), s) with |ξ| + |s| ≤ γ, again |s| ≤ γ − |f(u)|.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the product domain Ḡ × {\|s\| ≤ 0.4} of Lemma P248 (c) of v212 with a left side beyond −1.44 | v221, Observation M88: at −1.45 the boundary has 0.4111 but π × (the distance to the branch point) = 0.3795 | the condition at each point (Lemma P281 (c)) |
| a lower bound for π\|û\| alone on G′ | π·0.0307 = 0.097, far below R | the sum π\|û\| + \|f(u)\| is bounded below; near the branch point \|f\| is large (0.48 to 0.65) |

4. **For the second instance.** That the winding number is certified (the largest step between neighbours against the smallest value); the bound for |f′| on G′; that in Lemma P282 the pairs (û, s) are exactly those with |s| = |ξ| − |f(u)|; that the proofs of Lemma P271 (b) of v218 and Lemma P250 (c) of v212 use nothing else of the radius.

---

## 5. Open

1. **The arc at q = −1 at the level of the sixth roots** (statement (ii) of Corollary 88 of v221). After this addendum it needs: the Laplace form in the direction of τ with the gain V(σ/(2m) − m/36) plus a margin, on about 0.37 ≤ σ ≤ 18, with a new contour (the points of the contour of v218 have |f| ≤ 0.3752); Lemma P266 of v217 with a constant below V/36 = 0.0282 (done in v223: 0.0265); the circle method with two cuts (v223, Observation M89). (Done in v225: Theorem 236.)
2. **The true radius.** Numerically V = 1.015; proved 0.48.
3. **The same at q = 1** (the coefficients α_j): v210 has the rate 0.26 there, the numerical rate is 2π²/5.

---

## Scripts

`psi_star/v222/radius.py` with `run_log.txt` (6 checks, 10 seconds; python-flint, mpmath, numpy), `psi_star/v222/README.md`.
