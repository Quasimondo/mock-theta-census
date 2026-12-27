# Mock theta search: addendum v229 (the odd-even partitions: remainders with factorials for the dual factor law at q = −1, uniformly up to the imaginary axis: K₊ + i·K₋ has the Laplace form of v218 and v225 along one fixed ray, with the same Borel function 𝔟_i; hence |K₊ − series cut at J| ≤ C·J²·Γ(J + ½)·(|τ|/0.362)^J for all J, and the dual factor law holds with an exponentially small error e^{−0.362/|τ|} when the series is cut near J = 0.35/|τ|)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v228.md`. Task: the factorial bounds for the remainders in Theorem 238 of v228 (v228 §8 item 2), by reusing the last steps of v218 and v225 with the fixed ray of v228.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v229/check_v229.py` with my enclosures `cert_v229.py` (python-flint) and the series of my check of v227; the β_j from my own `recipe_ball` of v214, and from them the 𝔟_{i,j} by the identity of Lemma P247 (a) of v211; nothing from `factorial.py`). All proofs were read line by line, with the points listed in §5 remark 5; no gap. **Lemma P296**: (b) P̂₊ = 1.929986432176 + 0.374690687491i and P̂₋ = 0.151106926803 − 0.168042783355i, each proved by the interval Newton operator to be the only solution in a ball of the radius 10⁻³⁵, the rays at the distances 1.6528 and 0.2027 from e^{iψ₀}ℝ; (c) my own enclosures for both rays and both directions: g′ ≥ 0.05 on [0, 0.15], g > 0.01·r on [0.15, 6] (469 boxes on Γ₋ at φ = ψ₀, the thin place), g′(6) = 2.59, 4.61, 1.04, 2.03, the bound 0.1727 for g″, the reduction to two directions; the smallest g/r on Γ₋ at φ = ψ₀ is 0.0395 at r = 0.9, as in the remark; (a) the lifts followed by continuation from x₀ end at P_± and stay at the distance ≥ 0.20 from e^{iψ₀}ℝ and ≥ 4.18 from 2π + e^{iψ₀}ℝ inside G″ (400 points; the lemma's 0.004 and 0.17 come from the statement (K) of v225, which I checked earlier). **Lemma P297** at five rows of the table of §5: |ε| = 0.231, 0.0786, 0.0831, 0.0066, 8.95·10⁻⁵, as there, and |ε|·e^{γ₀𝗄}/|τ| = 2.55 to 2.82; the 𝔟_{i,j} satisfy max |𝔟_{i,j}|·0.48^j = 1.52 and |𝔟_{i,59}|^{−1/59} = 1.066 (radius about 1.05). **Theorem 239** at the same rows: max_J |𝔯_J|/(e^{−γ₀𝗄} + J·𝔐_J) ≤ 0.072 for J ≤ 59; at |τ| = 0.05 the remainder at J₀ = 6 is 3.95·10⁻⁷ and the smallest is 7.3·10⁻¹⁰ at J = 21, as in the remark after Corollary 94; the constants 0.3621, −0.4609, 0.9285 and 1/(1 − γ₀/R) = 5.33 ≤ 5.4. **Corollary 94** (b) at |τ| = 0.1, |p| = ½, J₀ = 3: the error for 𝒪(−q) is 0.017 times e^{−γ₀𝗄}. My slip: the first run of the interval Newton step used V at 25 digits for a ball of the radius 10⁻³⁵ and failed; with V at the working precision it succeeds.

Labels: **proved**, **proved (computer-assisted)**, **proved, given …**, **classical**, **numerical**, **derivation**, **heuristic**.

Notation. As in v227, v228 (G(±i; q), K₊, K₋, e₁, o₁, e₂, o₂, 𝒪(−p), A₃(p), q = e^{−τ}, τ = |τ|e^{iφ}, p = e^{−π²/τ}, Q = e^{−2τ}, V = Cl₂(π/3), β_j; û = u + π/2, z = e^{iû}, 𝔐, c₀ = (2πτ)^{−1/2}e^{τ/8}, Φ, the line 𝔏 of v228) and as in v225 (f = iV/2 − Φ, the saddle x₀ = −π/6, that is û = π/3; the rectangle G″ = [−1.54, 0.75] × [−1.2, 1.2] in u; the coordinate 𝗌 with 𝗌²/2 = f and its inverse u(𝗌) on |𝗌|²/2 < ρ′ = 0.482; u_±(Ξ) = u(±(2Ξ)^{1/2}); a_i(𝗌) = e^{iu/2}(1 − e^{iû})^{−1/2}u′(𝗌); 𝔟_i the function of v211, analytic on |ξ| < ρ′ and bounded on |ξ| ≤ R = 0.48, 𝔟_i = Σ𝔟_{i,j}ξ^j). New here:

    ψ₀ = arctan(5/2) = 68.1986°,    γ₀ = 0.39,    v₀ = γ₀·e^{iψ₀},    P_± = u_±(v₀)  (the ends of the two lifts of the segment [0, v₀]),
    Γ₊ = {P₊ + r·e^{iψ₀}: r ≥ 0},    Γ₋ = {P₋ − r·e^{iψ₀}: r ≥ 0},    ℭ = Γ₋ (towards P₋), u₋([v₀, 0]), u₊([0, v₀]), Γ₊,
    𝒰₀ = {τ: ψ₀ ≤ arg τ < π/2, 0 < |τ| ≤ 1/2},    𝗄 = cos(φ − ψ₀)/|τ|    (on 𝒰₀: 0.9285/|τ| ≤ 𝗄 ≤ 1/|τ|),

S^{ψ₀} the strip between the lines e^{iψ₀}ℝ and 2π + e^{iψ₀}ℝ of the û-plane, 𝔅_{ψ₀} the function of Lemma P292 of v228 with θ = ψ₀. C denotes absolute constants; in particular they do not depend on J.

---

## 0. Summary

1. **Lemma P297 (the Laplace form along a fixed ray; proved (computer-assisted), given Lemma P296, Lemmas P292, P293 and Theorem 238 (a) of v228, Lemmas P281, P282 of v222 and the definition of 𝔟_i in v211; §2).** For τ ∈ 𝒰₀:

       K₊ + i·K₋ = c₀·e^{iV/(2τ)}·[∫₀^{v₀} e^{−ξ/τ}·ξ^{−1/2}·𝔟_i(ξ) dξ + ε],    |ε| ≤ C·|τ|·e^{−γ₀𝗄}.

   This is the Laplace form of g_i of Lemma P270 of v218 and Lemma P286 of v225, with the same function 𝔟_i, but along the fixed ray of the direction ψ₀ and with constants that do not depend on the distance of τ from the imaginary axis. The contour is fixed: the two lifts of [0, v₀], which v225 had already certified to lie inside the region of the product formula, and two straight rays parallel to the strip, on which the phase is certified for the two directions φ = ψ₀ and φ = π/2 (Lemma P296; 648 intervals in ball arithmetic).
2. **Theorem 239 (remainders with factorials; proved, given Lemma P297, Theorem 237 of v227, Lemma P247 (a) of v211 and Theorem 226 of v213; §3).** For τ ∈ 𝒰₀ and every J ≥ 1, with 𝔯_J = K₊/((2/√3)^{1/2}e^{iV/(2τ)}) − Σ_{j<J} β_jτ^j:

       (a)  |𝔯_J| ≤ C·(e^{−γ₀𝗄} + J·𝔐_J(𝗄)),    𝔐_J(𝗄) = max{Γ(j + ½)·(R𝗄)^{−j}: min(J, 0.9γ₀𝗄) ≤ j ≤ J};
       (b)  |𝔯_J| ≤ C·J²·Γ(J + ½)·(γ₀𝗄)^{−J} ≤ C·J²·Γ(J + ½)·(|τ|/0.362)^J; *(Stress test 24a, 24 Dec 2026: (b) holds with C ≤ 0.086 for J ≤ 90 at 60 points up to arg τ = 89°; the error at the cut is much smaller than e^{−0.362/|τ|} (5·10⁻¹⁷ against 1.4·10⁻⁸ at |τ| = 0.02), the optimal error being about e^{−V/|τ|}: 0.362 is a valid rate from R = 0.48 and γ₀, not the true one.)*
       (c)  for |τ| ≤ 0.3 and J₀ = ⌊0.9γ₀𝗄⌋:  |𝔯_{J₀}| ≤ C·e^{−γ₀𝗄} ≤ C·e^{−0.362/|τ|}.

   The same holds for K₊ + i·K₋.
3. **Corollary 94 (the dual factor law with an exponentially small error; proved, given Theorem 239 and Corollary 93 of v228; §4).** For τ ∈ 𝒰₀, |τ| ≤ 0.3, J₀ = ⌊0.9γ₀𝗄⌋ (about 0.33/|τ| to 0.35/|τ| terms):

       𝒪(−q) = ½(1 + i)·𝒪(−p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J₀} β_jτ^j + ε) + ½(1 − i)·A₃(p)·K₋,    |ε| ≤ C·e^{−0.39𝗄} ≤ C·e^{−0.362/|τ|},

   and G(i; q), G(−i; q) with e₁(p), −o₁(p) and the terms −o₂(p)K₋, e₂(p)K₋. This is Observation M93 of v226 with a proved exponentially small error, uniformly in p. The observed error is that of the smallest term, about e^{−V/|τ|} (V = 1.015); the proved rate 0.362 is limited by the radius 0.482 of the disc in which the coordinate 𝗌 is certified (v222), not by the method.
4. **What was reused, and what was computed.** Reused without change: the certificate (K) of v225 for the lifts (at σ = 2.5), the function 𝔟_i and its disc (v211, v222), the step from the Laplace form to the factorials (Lemma P243 of v210, as in Lemmas P271, P287), the identity between the 𝔟_{i,j} and the β_j (v211, v213), the product formula with a turned ray and the starting contour (v228). New computation: enclosures of the two points P_±, and four certificates in one variable on the two rays.
5. **Not proved.** The exact Borel sums (Observations M94, M95): the form of item 1 is cut at |ξ| = 0.39 and has the error e^{−0.39𝗄}, which is larger than the difference i·K₋ between the two lateral sums; it holds for K₊ and for K₊ + i·K₋ alike and cannot tell them apart. The directions arg τ < ψ₀ (there Lemma P287 of v225 gives the bounds for g_i with constants that depend on the bound for σ).

---

## 1. The fixed contour

**Lemma P296 (the lifts and the two rays; proved (computer-assisted): part A of `factorial.py`; (a) given Lemma P285 of v225).**

(a) The lifts u_+([0, v₀]) and u_−([0, v₀]) lie in G″ ∩ S^{ψ₀}; each of their points has the distance at least ℓ₀ = 0.004 from the line e^{iψ₀}ℝ and at least 0.17 from 2π + e^{iψ₀}ℝ. Except for x₀, u_+([0, v₀]) lies in Im u > 0 and u_−([0, v₀]) in Im u < 0.

(b) P̂₊ = 1.929986432176 + 0.374690687491·i and P̂₋ = 0.151106926803 − 0.168042783355·i (to 12 digits; enclosures of the radius 10⁻⁴⁰ in the script). The rays Γ_± lie in S^{ψ₀}, at the distances 1.6528 (Γ₊) and 0.2027 (Γ₋) from e^{iψ₀}ℝ and more than 4 from 2π + e^{iψ₀}ℝ.

(c) For u = P₊ + re^{iψ₀} and for u = P₋ − re^{iψ₀}, r ≥ 0, and ψ₀ ≤ φ ≤ π/2:

    Re[e^{−iφ}·(f(u) − v₀)] ≥ 0.01·r,    that is    Re(e^{−iφ}f(u)) ≥ γ₀·cos(φ − ψ₀) + 0.01·r.

Here f is continued along the rays as in Lemma P292 (b) of v228 (Γ₊ lies in Im û > 0, Γ₋ in Im û < 0).

*Proof.* (a) |v₀| = 0.39 < ρ′, so the lifts lie in G″ (Lemma P285 (a) of v225). γ₀ ≤ γ(2.5) = 0.39715, the number γ(σ) of v225 at σ = 2.5 = tan ψ₀. For a point u of a lift with Im û > 0: f(u) = re^{iψ₀} with 0 < r ≤ γ₀, which lies in the set Y⁽¹⁾_{ψ₀} of v225 (argument ψ₀, Re(e^{−iψ₀}Ξ) = r ≤ γ(2.5)); by the statement (K) of Lemma P285 (d) of v225 (at σ = 2.5) the distance ℓ_{ψ₀}(u) from the line e^{iψ₀}ℝ is more than ℓ₀. For Im û ≤ 0 it is at least 0.0101 (Lemma P285 (f); 0.0102 before the correction of 25 Dec 2026). On G″ the distance from 2π + e^{iψ₀}ℝ is at least 0.17 (Lemma P285 (f)). By fact (i) of v225 the real points of G″ other than x₀ have 0 < arg f < 51° < ψ₀, so the lifts meet the real axis only at x₀; they leave x₀ in the directions ±e^{i(ψ₀/2−π/12)} (𝗌′(x₀) = (√3/2)^{1/2}e^{iπ/12}), the lift u_+ upwards.

(b) The equation f(u) = v₀ has exactly two solutions in G″, u(±(2v₀)^{1/2}) (Lemma P285 (a) of v225). The script finds by Newton's method two points and shows with the interval Newton operator N(B) = m − (f(m) − v₀)/f′(B) ⊂ B that each ball B of the radius 10⁻⁴⁰ around them contains exactly one solution; both balls lie in G″, one in Im u > 0 and one in Im u < 0. By (a) they are P₊ and P₋. The distances are those of P_± (the rays are parallel to the lines).

(c) *Reduction to two directions.* The left side is cos φ·Re(f(u) − v₀) + sin φ·Im(f(u) − v₀); as in Lemma P293 of v228, for ψ₀ ≤ φ ≤ π/2 it is a combination of its values at φ = ψ₀ and φ = π/2 with non-negative coefficients of sum ≥ 1. *The two directions, on each ray* (g(r) the left side; g(0) = 0): the script shows with rigorous enclosures (i) g′ ≥ 0.05 on [0, 0.15]; (ii) g(r) > 0.01·r on [0.15, 6], with f enclosed from the dilogarithm in balls; (iii) g′(6) ≥ 0.01 (the values are between 1.04 and 4.61). (iv) For r ≥ 6: |Im û| ≥ 5.738 ≥ 4 on both rays (corrected 24 Dec 2026 from 5.74; the value is 5.7389, stress test 24a; only ≥ 4 is used), and as in Lemma P293 (iv), with α = 2ψ₀ − φ ∈ [46.4°, 68.2°]: g″ = ¾cos α + [cos α·sinh Y − sin α·sin X]/(4(cosh Y − cos X)) ≥ cos ψ₀·(¾ − ¼coth 2) − 1/(4(cosh 4 − 1)) = 0.173 > 0. So g ≥ 0.05·r on [0, 0.15], g ≥ 0.01·r on [0.15, 6], and for r ≥ 6, by convexity, g(r) ≥ g(6) + 0.01·(r − 6) ≥ 0.01·r. ∎

*Remark.* The thin place is Γ₋ at φ = ψ₀: there g′ falls to −0.002 near r = 0.48 and g(r)/r to 0.0395 near r = 0.9 (numerical); 428 of the 648 intervals of the certificate are spent there. At φ = π/2 the smallest g/r on Γ₋ is 0.31, and on Γ₊ g′ ≥ 0.6 throughout.

## 2. The Laplace form

**Lemma P297 (proved (computer-assisted), given Lemma P296; Lemma P292, Lemma P293 and Theorem 238 (a) of v228; Lemma P281 (c) and Lemma P282 of v222; the definition of 𝔟_i in v211; the Phragmén–Lindelöf theorem is classical).** For τ ∈ 𝒰₀:

    K₊ + i·K₋ = c₀·e^{iV/(2τ)}·[∫₀^{v₀} e^{−ξ/τ}·ξ^{−1/2}·𝔟_i(ξ) dξ + ε],    |ε| ≤ C·|τ|·e^{−γ₀𝗄}.

*Proof.* *1. The integrand on ℭ.* ψ₀ ≤ φ, so Lemma P292 of v228 applies with θ = ψ₀: on S^{ψ₀}, 𝔐 = e^{iu/2}(1 − z)^{−1/2}·𝔅_{ψ₀}(û)·e^{Φ(u)/τ}, 𝔅_{ψ₀}(û) = 1 + ∫₀^{∞e^{iψ₀}} e^{−s/τ}E(û, s)ds. By Lemma P296 (a), (b) every point of ℭ has the distance at least ℓ₀ from the two lines, so the line û + e^{iψ₀}ℝ has the distance ≥ ℓ₀ from 2πℤ, and by Lemma P292 (c) (a = 𝗄 ≥ 1.857): |E(û, re^{iψ₀})| ≤ c·e^{2(cr)^{1/2}}, |𝔅_{ψ₀}| ≤ C, and |e^{iu/2}(1 − z)^{−1/2}| ≤ C (Lemma P289 (c) of v227), with constants that depend on ℓ₀ only. |e^{Φ/τ}| = |e^{iV/(2τ)}|·e^{−Re(e^{−iφ}f(u))/|τ|}.

*2. From 𝔏 to ℭ.* By Theorem 238 (a) of v228, K₊ + i·K₋ = c₀∫_𝔏 𝔐. The curves 𝔏 and ℭ both pass through x₀. On 𝔏, |𝔐| ≤ C_τ·e^{−0.05·min(λ², |λ|)/|τ|} (Lemma P293 of v228); on Γ_±, |𝔐| ≤ C_τ·e^{−0.01r/|τ|} by step 1 and Lemma P296 (c); the lifts are compact. The part of the plane between the upper half of 𝔏 and u_+([0, v₀]) ∪ Γ₊ lies in Im û ≥ 0, the part between the lower half of 𝔏 and u_−([0, v₀]) ∪ Γ₋ in Re û ≤ π/3 + 1; 𝔐 has no poles there (its poles have Re û ≥ 2π and Im û ≤ 0, Lemma P289 (a) of v227). Each of the two parts lies in a sector of an opening below π/2 (between the directions π/12 and ψ₀ from a suitable vertex), and |𝔐(u)| ≤ C_τe^{C_τ|u|²} there (proof of Lemma P291 of v227). The function (u − x₀ + 1)²·𝔐(u) is bounded on the boundary of each part, so by the Phragmén–Lindelöf theorem for a domain contained in a sector it is bounded on the part, and Cauchy's theorem gives ∫_𝔏 𝔐 = ∫_ℭ 𝔐.

*3. The rays.* By step 1 and Lemma P296 (c): |∫_{Γ_±} 𝔐| ≤ C·|e^{iV/(2τ)}|·e^{−γ₀𝗄}·∫₀^∞ e^{−0.01r/|τ|}dr = 100·C·|τ|·|e^{iV/(2τ)}|·e^{−γ₀𝗄}.

*4. The lifts.* On them 𝗌 = ±(2ξ)^{1/2}, ξ = re^{iψ₀}, 0 ≤ r ≤ γ₀, Φ = iV/2 − ξ, and as in step 6 of the proof of Lemma P286 of v225 (the computation of Lemma P246 of v211), with ã_i(ξ) = [a_i(𝗌) + a_i(−𝗌)]/√2 and ẽ_i(ξ, s) = [a_i(𝗌)E(û(𝗌), s) + a_i(−𝗌)E(û(−𝗌), s)]/√2:

    ∫_{lifts} 𝔐 du = e^{iV/(2τ)}·[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}ã_i(ξ)dξ + ∫₀^{v₀}∫₀^{∞e^{iψ₀}} e^{−(ξ+s)/τ}ξ^{−1/2}ẽ_i(ξ, s) ds dξ],

where both variables run on the ray of the direction ψ₀, so |e^{−(ξ+s)/τ}| = e^{−(|ξ|+|s|)𝗄}. In the part with |ξ| + |s| ≤ γ₀ the pairs (û, s) have u = u_±(ξ), |f(u)| = |ξ| and |s| ≤ γ₀ − |f(u)| ≤ π|û| − (0.5 − γ₀) (Lemma P281 (c) of v222), so they lie in the compact set K of the proof of Lemma P282 of v222, where E is the analytic function used in the definition of 𝔟_i; with η = ξ + s, this part and the term with ã_i are ∫₀^{v₀} e^{−η/τ}η^{−1/2}𝔟_i(η)dη, because η^{−1/2}𝔟_i(η) = η^{−1/2}ã_i(η) + ∫₀^{η} ξ^{−1/2}ẽ_i(ξ, η − ξ)dξ along the segment (the definition of v211 with ξ = ϑη). The part with |ξ| + |s| > γ₀ is at most C∫₀^{γ₀} r^{−1/2}∫_{γ₀−r}^∞ e^{−(r+r′)𝗄}e^{r′+c}dr′dr = C·e^{c}·e^{−γ₀(𝗄−1)}·(𝗄 − 1)^{−1}·∫₀^{γ₀} r^{−1/2}e^{−r}dr ≤ C·e^{−γ₀𝗄}/(𝗄 − 1) ≤ C·|τ|·e^{−γ₀𝗄} (a_i is bounded on |𝗌|²/2 ≤ 0.39; 2(cr′)^{1/2} ≤ r′ + c; 𝗄 ≥ 1.857, so 𝗄 − 1 ≥ 0.46·𝗄 ≥ 0.42/|τ|).

Steps 2 to 4, divided by |e^{iV/(2τ)}|, give ε. ∎

*Remark.* The same formula holds for K₊ (the difference i·K₋ is at most C·|e^{iV/(2τ)}|·e^{−V sin φ/|τ|}, and V·sin φ ≥ 0.94 > γ₀), and, with the ray of the direction φ and constants that depend on the bound for σ, for g_i (Lemma P286 of v225). The truncated integral does not distinguish these functions; an exact statement needs the integral to infinity.

## 3. The remainders

**Theorem 239 (remainders with factorials, uniformly up to the imaginary axis; proved, given Lemma P297; Theorem 237 (b) of v227; Lemma P282 of v222; Lemma P247 (a) of v211 with Theorem 226 of v213; the proof of Lemma P243 (b) of v210).** Let τ ∈ 𝒰₀, J ≥ 1, 𝔯_J = K₊/((2/√3)^{1/2}e^{iV/(2τ)}) − Σ_{j<J} β_jτ^j, and 𝔯′_J the same with K₊ + i·K₋.

(a) |𝔯_J|, |𝔯′_J| ≤ C·(e^{−γ₀𝗄} + J·𝔐_J(𝗄)), 𝔐_J(𝗄) = max{Γ(j + ½)·(R𝗄)^{−j}: j real, min(J, 0.9γ₀𝗄) ≤ j ≤ J}, R = 0.48.

(b) |𝔯_J|, |𝔯′_J| ≤ C·J²·Γ(J + ½)·(γ₀𝗄)^{−J} ≤ C·J²·Γ(J + ½)·(|τ|/(γ₀ sin ψ₀))^J, γ₀·sin ψ₀ = 0.3621.

(c) For |τ| ≤ 0.3 and J₀ = ⌊0.9γ₀𝗄⌋ ≥ 1: |𝔯_{J₀}|, |𝔯′_{J₀}| ≤ C·e^{−γ₀𝗄} ≤ C·e^{−0.3621/|τ|}.

*Proof.* (a) The proof of Lemma P243 (b) of v210 on the ray of the direction ψ₀, as in Lemma P287 (b) of v225, with 𝗄 in the place of 1/|τ|. With |𝔟_{i,j}| ≤ K_bR^{−j} (Lemma P282 of v222):

    D_J := ∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ − Σ_{j<J} 𝔟_{i,j}Γ(j + ½)τ^{j+1/2} = ∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}(𝔟_i − Σ_{j<J} 𝔟_{i,j}ξ^j)dξ − Σ_{j<J} 𝔟_{i,j}∫_{v₀}^{∞e^{iψ₀}} e^{−ξ/τ}ξ^{j−1/2}dξ

(∫₀^{∞e^{iψ₀}} e^{−ξ/τ}ξ^{j−1/2}dξ = Γ(j + ½)τ^{j+1/2}, since Re(e^{iψ₀}/τ) > 0), and on the ray |e^{−ξ/τ}| = e^{−|ξ|𝗄}. *First term:* |𝔟_i(ξ) − Σ_{j<J} 𝔟_{i,j}ξ^j| ≤ K_b(|ξ|/R)^J/(1 − γ₀/R) ≤ 5.4·K_b(|ξ|/R)^J, so it is at most 5.4·K_bR^{−J}Γ(J + ½)𝗄^{−J−1/2}. *Second term:* always ∫_{γ₀}^∞ e^{−r𝗄}r^{j−1/2}dr ≤ Γ(j + ½)𝗄^{−j−1/2}; if j − ½ ≤ 0.9γ₀𝗄, then r^{j−1/2} ≤ γ₀^{j−1/2}e^{(j−1/2)(r−γ₀)/γ₀} for r ≥ γ₀ and the integral is at most 10γ₀^{j−1/2}e^{−γ₀𝗄}/𝗄; with Σ_j (γ₀/R)^j = 5.4 these terms contribute at most 54K_bγ₀^{−1/2}e^{−γ₀𝗄}/𝗄. The other terms have 0.9γ₀𝗄 < j < J and contribute at most K_b𝗄^{−1/2}·J·𝔐_J. So |D_J| ≤ C·(𝗄^{−1}e^{−γ₀𝗄} + 𝗄^{−1/2}·J·𝔐_J). As formal series (2/√3)^{1/2}Σ_j β_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j (Lemma P247 (a) of v211, Theorem 226 of v213), and the difference between e^{τ/8}Σ_{j<J} c_jτ^j (c_j = (2π)^{−1/2}𝔟_{i,j}Γ(j + ½)) and (2/√3)^{1/2}Σ_{j<J} β_jτ^j is at most C·J!·(|τ|/R)^J ≤ C·J·Γ(J + ½)(R𝗄)^{−J} (proof of Lemma P243 (b); |τ| ≤ 1/𝗄). With Lemma P297:

    K₊ + i·K₋ = e^{iV/(2τ)}·[(2/√3)^{1/2}Σ_{j<J} β_jτ^j + O(J·𝔐_J)] + (2πτ)^{−1/2}e^{τ/8}e^{iV/(2τ)}·(D_J + ε),

and |τ|^{−1/2}𝗄^{−1/2} ≤ 1.04, |τ|^{−1/2}𝗄^{−1} ≤ 1.08·|τ|^{1/2}, |τ|^{−1/2}|ε| ≤ C·|τ|^{1/2}·e^{−γ₀𝗄}. This gives (a) for 𝔯′_J. For 𝔯_J: |K₋/e^{iV/(2τ)}| ≤ C·e^{−V sin φ/|τ|} ≤ C·e^{−0.94/|τ|} ≤ C·e^{−γ₀𝗄} (Theorem 237 (b); sin φ ≥ sin ψ₀ = 0.9285).

(b) sup_x e^{−x}x^J = (J/e)^J ≤ Γ(J + 1) ≤ (J + 1)^{1/2}Γ(J + ½), so e^{−γ₀𝗄} ≤ 2J·Γ(J + ½)(γ₀𝗄)^{−J}. The function j ↦ Γ(j + ½)(R𝗄)^{−j} is log-convex, so its maximum on the interval of 𝔐_J is at an end point: at j = J it is Γ(J + ½)(R𝗄)^{−J} ≤ Γ(J + ½)(γ₀𝗄)^{−J}; at j = 0.9γ₀𝗄 (if this is below J) it is at most C·(j + 1)^{1/2}·(j/(eR𝗄))^j = C(j + 1)^{1/2}e^{−0.461𝗄} ≤ C·e^{−γ₀𝗄} (0.9γ₀·(log(0.9γ₀/R) − 1) = −0.4609). So 𝔐_J ≤ C·J·Γ(J + ½)(γ₀𝗄)^{−J}, and (a) gives (b); 𝗄 ≥ sin ψ₀/|τ|.

(c) For J₀ ≤ 0.9γ₀𝗄 the interval of 𝔐_{J₀} is the point j = J₀, and with J₀ > 0.9γ₀𝗄 − 1: Γ(J₀ + ½)(R𝗄)^{−J₀} ≤ C·J₀^{1/2}·(J₀/(eR𝗄))^{J₀} ≤ C·J₀^{1/2}·e^{−1.313·J₀} ≤ C·𝗄^{1/2}·e^{−0.461𝗄}; so J₀·𝔐_{J₀} ≤ C·𝗄^{3/2}e^{−0.461𝗄} ≤ C·e^{−γ₀𝗄}. J₀ ≥ 1 for |τ| ≤ 0.3 (0.9γ₀𝗄 ≥ 0.351·0.9285/0.3 = 1.09). ∎

## 4. The dual factor law with an exponentially small error

**Corollary 94 (proved, given Theorem 239, Corollary 93 of v228 and Theorem 237 of v227).** Let τ ∈ 𝒰₀.

(a) For every J ≥ 1 the formulas of Corollary 93 (a) of v228 hold with 𝔰_J = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + 𝔯_J) and |𝔯_J| ≤ C·J²·Γ(J + ½)·(|τ|/0.3621)^J, C independent of J, τ and p.

(b) For |τ| ≤ 0.3 and J₀ = ⌊0.9γ₀𝗄⌋:

    G(i; q) = e₁(p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J₀} β_jτ^j + ε) − o₂(p)·K₋,    G(−i; q) = −o₁(p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J₀} β_jτ^j + ε) + e₂(p)·K₋,
    𝒪(−q) = ½(1 + i)·𝒪(−p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J₀} β_jτ^j + ε) + ½(1 − i)·A₃(p)·K₋,    |ε| ≤ C·e^{−γ₀𝗄} ≤ C·e^{−0.3621/|τ|}.

(c) (horocycles) For |p| ≤ p₀ < 1: |𝒪(−e^{−τ})·e^{−iV/(2τ)} − ½(1 + i)(2/√3)^{1/2}·𝒪(−p)·Σ_{j<J₀} β_jτ^j| ≤ C(p₀)·e^{−0.3621/|τ|}, and the same for G(i; q), G(−i; q) with e₁(p), −o₁(p).

*Proof.* (a), (b): Corollary 93 (a) is an exact identity with 𝔰_J = K₊; insert Theorem 239 (b), (c). (c): the series in p are bounded on |p| ≤ p₀, and |K₋·e^{−iV/(2τ)}| ≤ C·e^{−0.94/|τ|}. ∎

*Remark.* Observation M93 of v226 says that the series cut at its smallest term (J* ≈ V/|τ| terms) gives G(i; q)/e₁(p) up to about the size of that term, e^{−V/|τ|}. (b) proves the same structure with fewer terms (about a third) and the rate 0.36 in place of V = 1.015. The numbers agree with this: at |τ| = 0.05 the remainder at J₀ = 6 is 4·10⁻⁷ (the bound e^{−γ₀𝗄} is 7·10⁻⁴), and the smallest remainder is 7·10⁻¹⁰ at J = 21 (e^{−V/|τ|} = 1.5·10⁻⁹).

## 5. Numerics and remarks

`psi_star/v229/factorial.py`, 10 checks, 2 minutes. Part A is the certificate of Lemma P296 (b), (c); part B is numerical.

*The contour ℭ and the Laplace form* (B2, B3; the integral over ℭ in double precision from the product form of 𝔐, Gauss–Legendre on the lifts and on the rays; K_± from the series in balls; 𝔟_i by its series to ξ⁸⁰ from the exact β_j):

| \|τ\| | φ | \|p\| | 𝗄 | ∫_ℭ/(K₊ + iK₋) − 1 | rays/lifts | e^{−γ₀𝗄} | \|ε\| | \|ε\|·e^{γ₀𝗄} |
|---|---|---|---|---|---|---|---|---|
| 0.30 | 70° | 1.3·10⁻⁵ | 3.33 | 6·10⁻¹² | 0.208 | 0.273 | 0.231 | 0.85 |
| 0.20 | 80° | 1.9·10⁻⁴ | 4.89 | 7·10⁻¹² | 0.081 | 0.148 | 0.079 | 0.53 |
| 0.20 | 87.33° | 0.10 | 4.72 | 7·10⁻¹² | 0.085 | 0.158 | 0.083 | 0.53 |
| 0.10 | 88.66° | 0.10 | 9.37 | 1·10⁻¹¹ | 9.2·10⁻³ | 0.026 | 6.6·10⁻³ | 0.26 |
| 0.05 | 89.33° | 0.10 | 18.65 | 2·10⁻¹¹ | 1.8·10⁻⁴ | 6.9·10⁻⁴ | 9.0·10⁻⁵ | 0.13 |
| 0.30 | 89° | 0.56 | 3.12 | 6·10⁻¹² | 0.207 | 0.297 | 0.233 | 0.79 |
| 0.10 | 89.60° | 0.50 | 9.31 | 1·10⁻¹¹ | 9.4·10⁻³ | 0.027 | 6.8·10⁻³ | 0.26 |
| 0.05 | 89.80° | 0.50 | 18.60 | 1·10⁻¹¹ | 1.8·10⁻⁴ | 7.1·10⁻⁴ | 9.2·10⁻⁵ | 0.13 |

The last column is 2.6 to 2.8 times |τ|, as the lemma says (|ε| ≤ C|τ|e^{−γ₀𝗄}); it does not depend on p.

*Theorem 239* (B4): at the same 8 points the quotient |𝔯_J|/(e^{−γ₀𝗄} + J·𝔐_J) is at most 0.072 for all 1 ≤ J ≤ 60 (largest at J = 1). The coefficients 𝔟_{i,j} computed from the β_j satisfy |𝔟_{i,j}|·0.48^j ≤ 1.52, and 4.6·10⁻²⁸ at j = 80: their radius of convergence is about 1.05, near V, far more than the certified 0.482.

*Remarks.*

1. **Why the old steps carried over.** The proofs of v218 and v225 have three layers: (i) a product formula that makes the integrand an amplitude times e^{Φ/τ} near a ray; (ii) a contour made of the lifts of a short segment plus far parts on which the phase has dropped by γ; (iii) the passage from the truncated Laplace integral to the series with factorial remainders. Layer (iii) never used the direction of the ray. In layer (ii) v225 needed a family of contours, one for each direction of τ, because the ray followed τ. With the ray fixed (v228), one contour serves all τ of 𝒰₀, its lifts are those of v225 at the single value σ = 2.5, and the far parts are two straight rays whose certificate is needed for two directions of τ only, because the condition is linear in (cos φ, sin φ).

2. **The rate.** The exponent is γ₀·cos(φ − ψ₀): the length of the certified segment times the cosine of the angle between ray and τ. γ₀ < ρ′ = 0.482 is forced by the disc in which the coordinate 𝗌 is certified one-to-one (Lemma P281 of v222); ψ₀ = 68.2° was chosen where γ(σ) of v225 is largest, and it keeps the cosine above 0.9285 on 𝒰₀. A larger certified domain for 𝗌 would raise the rate towards V; the numbers say that 𝔟_i is analytic up to about |ξ| = V.

3. **Other directions (exploration, not certified).** The same construction with ψ = 45° (γ = 0.3) covers 45° ≤ φ < 90° with the rate 0.3·cos(φ − 45°) ≥ 0.21; there the smallest g/r on the lower ray is 0.08. With ψ = 19.3° (γ = 0.138): rate ≥ 0.046. With ψ = 78.7° (γ = 0.35) the margin on the lower ray is 0.02.

4. **What did not work / was changed.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the claim g ≥ 0.02·r on the rays | on Γ₋ at φ = ψ₀ the smallest g/r is 0.0395 (r = 0.9) | true but with half the margin; the lemma claims 0.01·r |
| g′ > 0 on Γ₋ | false: g′ = −0.002 near r = 0.48 at φ = ψ₀ | the certificate encloses g itself on [0.15, 6] |
| the rays in the first version of the script, to r = 14 with 9600 nodes each | 514 seconds, most of it in the products at t = 2·10⁻⁴ | the rays are cut where the integrand is below e^{−38}; 2 minutes |
| ψ = 78.7° (σ = 5) for a larger cosine | margin 0.02 on the lower ray, γ = 0.35 | ψ₀ = 68.2° is better in both respects |
| an exact statement from the truncated form | the error e^{−0.39𝗄} exceeds \|K₋/K₊\| ≈ e^{−V sin φ/\|τ\|} | K₊ and K₊ + i·K₋ have the same form; the Borel sums need the integral to infinity |

5. **For the second instance.** Lemma P296 (a): that the statement (K) of v225 at σ = 2.5 gives the distance of the lifts (the set Y⁽¹⁾ and the value γ(2.5)); (b): that the two solutions are P_±; (c): an own enclosure on Γ₋ at φ = ψ₀ between r = 0.3 and 1.5, and the formula for g″. Lemma P297: step 2 (no poles between 𝔏 and ℭ; Phragmén–Lindelöf for a domain in a sector); step 4 (the set K of v222 with γ₀ = 0.39; the identity for η^{−1/2}𝔟_i). Theorem 239: that no constant depends on J; the factor |τ| in ε; (b) and (c). An own computation of some rows of the table.

---

## 6. Open

1. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemmas P412–P414, Theorems 338–339, Corollary 159.)* **The exact Borel sums** (Observations M94, M95): proved without tracing steepest-descent lifts to infinity, via analytic continuation of $I_\pm(\tau)$ to $\mathbb{C} \setminus i\mathbb{R}_{\le 0}$ across overlapping tilted strips, uniform Gevrey-1 Laplace bounds on certified patches, and Nevanlinna–Sokal (giving $K_- = \mathfrak{S}_-^{B,\psi}$ on $(2^\circ, 178^\circ)$, $K_+ = \mathfrak{S}_+^{B,\psi}$ on $(\arctan(V/\pi^2), \frac{\pi}{2})$, $K_+ + i K_- = \mathfrak{S}_+^{B,\psi}$ on $(\frac{\pi}{2}, 145.5^\circ)$, exact Stokes multiplier $+i$, and $R_{\mathrm{conv}}(B_+) \le V$).
2. **A larger certified disc for 𝗌**, which would raise the rate 0.362 (remark 2; `v290` Theorem 339 (3) proves the matching upper bound $R_{\mathrm{conv}}(B_+) \le V$).
3. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon: Lemma P413 & Theorems 338–339.)* **The directions below ψ₀** uniformly (remark 3), and K₋ beyond its leading term: uniform Gevrey-1 bounds now hold on $[-88^\circ, 268^\circ]$ for $K_-$ (with coefficients $\overline{\beta_j}$) and on every compact subinterval of $(0^\circ, 235.5^\circ]$ for $K_+ + i K_-$ and of $(-84.13^\circ, 180^\circ)$ for $K_+$.
4. **The counts**, the other roots of unity: as in v228 §8. **The literature:** searched on 14 Dec 2026 (v228 §8 item 6; `docs/novelty-markers.md`). For item 1 the method of Fantini–Wheeler (arXiv:2410.20973), which proves the corresponding statement for integer parameters by following the steepest descent curves on a Riemann surface of the dilogarithm and replacing their pieces by contours of state integrals, is the first thing to try; it gives remainders with factorials in a sector of opening larger than π, which Theorem 239 does not.

---

## Scripts

`psi_star/v229/factorial.py` with `run_log.txt` (Lemma P296 (b), (c) in ball arithmetic; the numerical checks of §5; 10 checks, 2 minutes; python-flint, numpy, scipy, mpmath; imports the engine of `psi_star/v214/large_orders.py`), `psi_star/v229/README.md`.
