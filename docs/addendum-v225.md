# Mock theta search: addendum v225 (the odd-even partitions: the arc at q = −1 at the level of the sixth roots of unity; so −2·p(n) is the cut series at q = −1 plus S₆(n), with the error O(n^{−1}e^{√(Vn)/3}); for this, the Laplace form of g_i in the direction of τ for 0.35 ≤ σ ≤ 20 with a new contour, and the circle method with two cuts)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v224.md`. Task: statement (ii) of Corollary 88 of v221, the one piece that was left for the coefficients p(n) at the level e^{√(Vn)/3}.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v225/check_v225.py`, own code (python-flint ball arithmetic for (a) to (c), numpy in double precision for the grid of (K), mpmath); nothing from the scripts of v225 or from the script relayed from ChatGPT; the β_j from my check of v214; 77 seconds). The proofs of **Lemmas P285, P286, P287**, **Theorem 236** and **Corollary 91** were read; no gap. The points named for me in the handoff: in P285 (d) the Lipschitz constants of D (1 in Ξ; |Ξ| + 0.51 in σ, with |dγ/dσ| between −0.027 and 0.418 on a fine grid), the filter |f(u_j)| > 0.46 + 4.66h/√2 (the sets lie in |Ξ| ≤ 0.459) and the filter for ℓ (1-Lipschitz in u, |∂ℓ/∂φ| ≤ 2.62), and the coverage of the part Im û ≥ 0 of G″ by the nodes; P286 step 5 in the case arg w < φ (the lift leaves x⁻ downwards by conformality and cannot return to the real axis) and step 6 (|s| ≤ π|û| − (0.5 − γ) with 0.5 − γ ≥ 0.10, inside the set K of v222); P287 (c); and the two groups of terms in Theorem 236 (j < J₁ on 0 ≤ σ ≤ 20, J₁ ≤ j < J₂ on 0 ≤ σ ≤ 5.5, each with its own remainder bound and its own completed contour). Tested: **Lemma P285** (a) in ball arithmetic: the side minima 0.5017, 0.6496, 0.6984, 0.4833 of G″, certified 0.4827, winding number [2.0000000 ± 3·10⁻¹²]; (b) f(x_♭) = 0.335878 + 0.341419i (|f| = 0.47894) and p; (c) on Γ_R |f| ≥ 0.4694 and 59.92° ≤ arg f ≤ 65.68° with the local Lipschitz bound, |δ| ≤ 0.0789 beyond r = 16; (d) the statement (K) on my own grid of 688 746 nodes and 9826 values of σ: 383 279 candidates, 41 535 764 pairs, smallest D = 0.0408, smallest D minus the allowances 0.0335 at σ = 0.35, û = 0.455 + 0.152i, no pairs beyond σ = 1.966, all as in the text (f by a series for Li₂ in double precision, which agrees with mpmath to 2·10⁻¹⁶); (e) the seven margins 0.0321, 0.0655, 0.0630, 0.0951, 0.0075, 0.2120, 0.3090 with the allowances of the proof; (f) max γ = 0.397152 at σ = 2.517, max m·need = 0.395264 at the root of σ(1 + σ²) = 18, and the bounds 0.4525, 0.4590, 0.1763, 0.0102; **Theorem 236**: every exponent of the proof (my values are at or up to 10⁻⁴ below those of the table, e.g. 0.03471 against 0.03481 for the factor ϑ), the largest V/18 − δ₀ = 0.055686, the margins of the cuts 0.0150, 0.0159, 0.0150 and the constants 1.16, 0.557, 0.767, 0.7742, 0.0166, 0.169; **Lemma P286**: the Laplace integral along the ray up to γ(σ) (Borel sum from 61 coefficients) equals g_i(2πτ)^{1/2}e^{−τ/8−A₁/τ} up to 0.13 to 0.17 times e^{−γ/|τ|} at σ = 0.35, 1, 2.5, 5.5, 10, |τ| = 0.05; **Lemma P287** (c) for n = 400, 1600, j = 2, 10, 25; **Corollary 91** against exact p(n): the table of §6 at eight n ((−2p − C_J − S₆)·n·e^{−x} and (C_{J′} − C_J)e^{−x}), 3^{−7/12} = 0.52684, and the remark on I_{j+1/2} (7·10⁻³⁸ at n = 6400). Not tested: the polygon of Lemma P286 by continuation of the inverse (part C3 of the text). My slip: my first grid for (K) evaluated f with mpmath at each node, which would have taken 20 minutes; replaced by a series for Li₂(e^w) in double precision, checked against mpmath.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script: ball arithmetic at grid points and proved Lipschitz constants), **proved, given …**, **classical**, **literature**, **verified**, **heuristic**.

Notation. As in v218, v221, v222, v223. V = Cl₂(π/3) = 1.01494, A₁ = iV/2; τ = t(1 + iσ) = |τ|e^{iφ}, m = (1 + σ²)^{1/2}, ϰ = Re(1/τ) = 1/(tm²); g_i(τ) = Σ_m i^m e^{−τm(m+1)/2}/(Q; Q)_m, Q = e^{−2τ}; Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2, f = A₁ − Φ_i, û = u + π/2 (the branch point is û = 0), x₀ = −π/6 the saddle. G′ = [−1.54, 0.75] × [−1.4, 1.2] (v222), ρ′ = 0.482, R = 0.48; 𝗌 the coordinate with 𝗌²/2 = f on G′ and u(𝗌) its inverse on |𝗌|²/2 < ρ′ (Lemma P281 of v222); for |Ξ| < ρ′, off the negative axis, u_±(Ξ) = u(±(2Ξ)^{1/2}) with the principal root; a "lift" of a set of the Ξ-plane is its image under u_+ or u_−. 𝔟_i is the function of v211, analytic on |ξ| < ρ′ and bounded on |ξ| ≤ R (Lemma P282 of v222); ρ̂, E, D_φ, 𝔅_φ, z̃_k as in Lemma P268 of v218. β_j are the coefficients of the series at q = −1, 𝔅_j(A, n) = (A/n)^{(2j+1)/4}·I_{−j−1/2}(2√(An)), and

    C_J(n) = (−1)ⁿ·√π·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} β_j·𝔅_j(A₁, n)],        S₆(n) = 3^{−7/12}·n^{−1/2}·e^{x}·cos(x + πn/3 + π/4).

The circle is that of v221: t = √V/(6√n), x = √(Vn)/3 = V/(18t), e^{nt} = e^{V/(36t)}; 𝔄_Σ(n) = (1/2π)∫_{|θ−π| ≤ Σt} θ₄(q)𝒪(q)e^{nt−inθ}dθ for 20 ≤ Σ ≤ 70. An "exponent y" means a bound C·t^{−C}·e^{y/t}; the level e^{x} is the exponent V/18 = 0.056386, and e^{nt} is V/36 = 0.028193. New here:

    G″ = [−1.54, 0.75] × [−1.2, 1.2]  (in u),        a(σ) = Vσ/(2m²)  (so |e^{A₁/τ}| = e^{a(σ)/t}),        need(σ) = a(σ) − V/36,
    γ(σ) = m·(max(0, need(σ)) + δ₀),    δ₀ = 0.0007        (0.35 ≤ σ ≤ 20;  γ < 0.3975),
    ℓ_φ(u) = Re û·sin φ − Im û·cos φ = −Im(û·e^{−iφ}),    ℓ₀ = 0.004,
    κ₁ = 0.05,  κ₂ = 0.13,  κ_J = √V/12 = 0.08395,  σ_c = 5.5,        J₁ = ⌊κ₁/t⌋,  J₂ = ⌊κ₂/t⌋        (⌊√n/2⌋ = ⌊κ_J/t⌋).

γ is what the circle method needs: a(σ) − γ/m + V/36 ≤ V/18 − δ₀. C denotes constants that may change from line to line.

*Where the contour came from.* A contour of the kind of v218 moved outwards (the chord and the ray at the distance 0.45, the left end depending on σ, a small extra gain) was proposed by ChatGPT in a conversation that Mario Klingemann relayed (13 Dec 2026), with a script for the range σ ≤ √15 in the rectangle [−1.52, 0.55] × [−1.2, 1.0], which ran here without change (12 checks). Its range was too short (remark 3 of §7), and it used a fixed cone for the statement (K). Here the construction is made in the rectangle of v222 with the radius 0.48, for σ up to 20, with a statement (K) that depends on σ, and all proofs are written anew.

---

## 0. Summary

1. **Theorem 236 (the arc at q = −1 at the level of the sixth roots; proved (computer-assisted), given Lemmas P285 to P287, Theorem 235 of v222 with Lemma P250 of v212, Corollary 89 of v223, Lemma P267 of v217 and Lemmas P198, P199 of v192; §4).** For 20 ≤ Σ ≤ 70 and every J = J(n) with ⌊√n/2⌋ ≤ J ≤ 0.77·√n:

       𝔄_Σ(n) = C_J(n) + O(e^{0.988·√(Vn)/3}).

   This is statement (ii) of Corollary 88 of v221, with an exponentially smaller error.
2. **Corollary 91 (the coefficients of P to the level of the sixth roots; proved, given Theorem 236 and Theorem 234 of v221, which rests on Theorem 229 of v216; §5).** With J = ⌊√n/2⌋: (a) for every fixed J′ ≥ 1: −2·p(n) = C_J(n) + C⁽⁶⁾_{J′}(n) + O(n^{−(J′+1)/2}·e^{√(Vn)/3}); (b) −2·p(n) = C_J(n) + S₆(n) + O(n^{−1}·e^{√(Vn)/3}), and the same for c(n) − (−1)ⁿV₁(n); (c) the error of the cut series is of the exact size n^{−1/2}e^{√(Vn)/3}: limsup |−2p(n) − C_J(n)|·√n·e^{−√(Vn)/3} = 3^{−7/12} = 0.5268. (Theorem 233 of v220 had O(e^{0.4999√n}); √V/3 = 0.3358.)
3. **Lemma P285 (the geometry; proved (computer-assisted); §1).** |f| ≥ 0.482 on the boundary of G″ (so the lifts lie in G″); the point x_♭ = −1.47 with |f| ≤ 0.479; the point p with f(p) = 0.47·e^{iπ/3} and the ray from it, on which |f| ≥ 0.468 and 59.7° ≤ arg f ≤ 66.0°; the statement (K): a point u of G″ above the real axis with ℓ_φ(u) ≤ ℓ₀ has f(u) outside the two sets Y_φ; seven inequalities in σ.
4. **Lemma P286 (the Laplace form in the direction of τ; proved (computer-assisted), given Lemma P285, Lemma P268 of v218, Lemmas P281, P282 of v222, Lemmas P184, P185 of v189 with Lemma P267 (a) of v217; §2).** For 0.35 ≤ σ ≤ 20: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}·[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ + O(t^{−C}e^{−γ/|τ|})]. (Lemma P270 of v218 had 0.4 ≤ σ ≤ 8 and γ ≤ 0.334; here γ reaches 0.3972.)
5. **Lemma P287 (the remainder with factorials; the single terms; proved, given Lemma P286 and Theorem 235 (a) of v222; §3).** (b) For 0.35 ≤ σ ≤ 20 the remainder after J terms is at most C·t^{−C}|e^{A₁/τ}|(e^{−γ/|τ|} + J·max Γ(j + ½)(|τ|/R)^j). (c) |β_j·𝔅_j(A₁, n)| ≤ C·j^{C}·[(j·r/(eR))^j·r^{1/2}·exp(((V/(2r))² + (nr)²)^{1/2}) + (j²/(e²Rn))^j] for every r > 0.
6. **What changed against v218.** The rectangle and the radius of v222; the chord and the ray at the distance 0.47 instead of 0.375; the left end x_♭ at x̂ = 0.10 instead of 0.19; the statement (K) with the half-plane ℓ_φ ≤ ℓ₀ instead of a fixed cone of 20°, which gives the range from σ = 0.35 on; two numbers of terms, J₂ for σ ≤ 5.5 and J₁ beyond, with the terms between on a contour that turns at σ = 5.5 (the plan of Observation M89 of v223, with other constants).
7. **A correction to v223.** Observation M89 (c) there said that the terms of the series between the cuts 0.07/t and 0.15/t are far below the level, from the exponent "V/12 + …". The size of the leading exponential is e^{√(Vn)} = e^{V/(6t)}, not e^{V/(12t)}; with Lemma P287 (c) the terms with j ≥ 0.0728/t are below the level, those at 0.07/t are not bounded below it. So the final series is cut at ⌊√n/2⌋ = 0.084/t or later, as stated in Theorem 236; v223 is corrected.
8. **Numerics (§6).** The smallest certified margins of Lemma P285: 0.0335 for (K), 0.0075 for the inequality (e5); the exponents of Theorem 236 are at most V/18 − 0.0007. (−2p(n) − C_J(n) − S₆(n))·n·e^{−x} lies between −0.82 and 0.26 for ten values of n from 400 to 6402; C_J with J = ⌊√n/2⌋ and with ⌊0.77√n⌋ differ by 3·10⁻¹⁹·e^{x} at n = 6400.
9. **What is not proved, and what this rests on.** Theorem 229 of v216 (the sixth roots; used through Theorem 234), Lemma P268 of v218 (the dual factor) and v219 to v224; all of these have been checked by the second instance (14 Dec 2026; the notes at the top of those addenda). The rate of the β_j is 0.48 here against the numerical 1.015; the constants δ₀ and 0.988 are those of the proof, the true error of Theorem 236 is far smaller (v221, Observation M87: the size of the tenth roots).

---

## 1. The geometry

Let θ\* be the argument of Ξ\* below (|θ\* − π/3| < 10⁻⁹), and for φ = arctan σ:

    Y⁽¹⁾_φ = {Ξ ≠ 0: φ ≤ arg Ξ ≤ 90°, Re(e^{−iφ}Ξ) ≤ γ(σ)},        Y⁽²⁾_φ = {Ξ ≠ 0: θ\* ≤ arg Ξ ≤ φ, Re(e^{−iφ}Ξ) ≤ γ(σ)}  (empty for φ < θ\*).

**Lemma P285 (proved (computer-assisted): part A of the script).**

(a) |f| ≥ ρ′ = 0.482 on the boundary of G″, and the winding number of f along it is 2. Hence u(𝗌) ∈ G″ for |𝗌|²/2 < ρ′: all lifts lie in G″.

(b) x_♭ := −1.47 (x̂_♭ = 0.1008) has Re f(x_♭) > 0, Im f(x_♭) > 0 and |f(x_♭)| ≤ 0.4790. The point p := 0.475371213849 + 0.347123554234·i lies in G″, Ξ\* := f(p) = ρ\*e^{iθ\*} with |ρ\* − 0.47| < 10⁻⁹ and |θ\* − π/3| < 10⁻⁹; Im p > 0.3 and Re p̂ > π/3.

(c) On the ray Γ_R = {p + re^{iπ/6}: r ≥ 0}: |f| ≥ 0.468 and 59.7° ≤ arg f ≤ 66.0°; for r ≥ 16, f = (r²/2)e^{iπ/3}(1 + δ) with |δ| ≤ 0.08.

(d) (K) For 0.35 ≤ σ ≤ 20 and every u in the closed G″ with Im û ≥ 0 and ℓ_φ(u) ≤ ℓ₀: f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ.

(e) For 0.35 ≤ σ ≤ 20: (e1) Re(e^{−iφ}f(x_♭)) ≥ γ + 0.03; (e2) ρ\*cos(θ\* − φ) ≥ γ + 0.06; (e3) 0.468·min(cos(59.7° − φ), cos(66.0° − φ)) ≥ γ + 0.06; (e4) (π²/3)cos φ ≥ γ + 0.09; (e5) Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.007 for real x with x̂_♭ ≤ x̂ ≤ π/3; (e6) 0.411·cos φ + (V/2)·sin φ ≥ γ + 0.2; (e7) 6.5·cos φ ≥ γ + 0.3.

(f) γ < 0.3975; the sets Y⁽¹⁾_φ, Y⁽²⁾_φ lie in |Ξ| ≤ 0.46; on G″ and for σ ≥ 0.35, Im((û − 2π)e^{−iφ}) ≥ 0.17; ℓ_φ(u) ≥ 0.0101 for u ∈ G″ with Im û ≤ 0. *(Corrected 25 Dec 2026 by Claude Opus 5.5, after the Lean formalisation (commit 882422e) proved 0.0101: the text had 0.0102, but 0.0307·sin(arctan 0.35) = 0.010142. Only ℓ_φ > ℓ₀ = 0.004 is used, so nothing downstream changes.)*

*Proof.* |f′| ≤ 4.66 on Ḡ′ ⊃ Ḡ″ (Lemma P281 (a) of v222); the script uses 6 on the boundary and 4.66 on the grids.

(a) Part A1: at the 46 900 points of spacing 2·10⁻⁴ on the boundary the smallest values of |f| are 0.5017 (bottom), 0.6496, 0.6984, 0.4833 (left), so |f| ≥ 0.4833 − 6·10⁻⁴ > 0.482; neighbours differ by at most 0.0004, so the sum of the arguments of their quotients is the change of the argument: the winding number is 2 (enclosure [2.0000000 ± 3·10⁻¹²]). 𝗌 is analytic on G′ ⊃ G″ and |𝗌|²/2 = |f| ≥ ρ′ on the boundary of G″, so by the argument principle 𝗌 takes every value of the disc |𝗌|²/2 < ρ′ exactly once in G″; it takes it exactly once in G′ (Lemma P281 (b) of v222), so the point u(𝗌) of G′ is that point of G″.

(b) Ball arithmetic at the two points (parts A2, A3); p was found by Newton's method and rounded, and Ξ\* is defined as f(p).

(c) Part A4, as in Lemma P269 (c) of v218: on Γ_R, Im û ≥ Im p > 0.3, so |f′(u)| = |u + (i/2)log(1 − e^{iû})| ≤ |u| + ½|log(1 − e^{−0.3})| ≤ |u| + 0.676; the values at the 16 001 points r = k·10⁻³ ≤ 16 with this Lipschitz bound give |f| ≥ 0.46873 and 59.758° ≤ arg f ≤ 65.751°. For r ≥ 16: f = A₁ + u²/2 − Li₂(e^{iû})/2, u² = r²e^{iπ/3} + 2pre^{iπ/6} + p², and |Li₂(e^{iû})| ≤ 1.1·e^{−Im û} ≤ 1.1·e^{−8} there; so |δ| ≤ 2|p|/r + (|p|² + V + 0.001)/r² ≤ 0.0789.

(d) *The sets are bounded.* For need(σ) ≥ 0: γ/sin φ = γm/σ = V/2 − (V/36 − δ₀)(σ + 1/σ) ≤ V/2 − 2(V/36 − δ₀) = 0.4525, and for need(σ) < 0 (σ > 17.94): γm/σ = δ₀m²/σ ≤ 0.015. A point of Y⁽¹⁾_φ has |Ξ|cos(arg Ξ − φ) ≤ γ with 0 ≤ arg Ξ − φ ≤ 90° − φ, so |Ξ| ≤ γ/sin φ ≤ 0.4525. A point of Y⁽²⁾_φ has 0 ≤ φ − arg Ξ ≤ φ − θ\* < 30° + 10⁻⁸, so |Ξ| ≤ 0.3975/cos(30° + 10⁻⁸) ≤ 0.4590. *The function D.* For Ξ ≠ 0 let S₁(φ) be the closed sector φ ≤ arg ≤ 90° and S₂(φ) the closed sector min(θ\*, φ) ≤ arg ≤ φ, and

    D(Ξ, σ) = min_{i=1,2} max(Re(e^{−iφ}Ξ) − γ(σ), dist(Ξ, S_i(φ))).

If Ξ ∈ Y⁽ⁱ⁾_φ, both entries of the i-th maximum are ≤ 0; so D > 0 implies Ξ ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ (for φ < θ\*, S₂ is a ray inside S₁, and the second maximum is not smaller than the first). D is 1-Lipschitz in Ξ. In σ, at fixed Ξ: Re(e^{−iφ}Ξ) and the two distances change by at most |Ξ|·|Δφ| (a side of a sector turns by at most |Δφ|), |Δφ| ≤ |Δσ|, and |dγ/dσ| ≤ 0.51 (for need > 0, dγ/dσ = V(1/(2m³) − σ/(36m)) + δ₀σ/m ∈ [−0.03, 0.43]; otherwise δ₀σ/m). So |D(Ξ, σ) − D(Ξ, σ′)| ≤ (|Ξ| + 0.51)|σ − σ′|. *The grid.* Part A5 takes the 688 746 nodes û = (π/2 − 1.54 + 0.002a) + 0.002b·i (0 ≤ a ≤ 1145, 0 ≤ b ≤ 600), which lie in the closed G″ and whose cells cover its part Im û ≥ 0, and the 9 826 values σ_k = 0.35 + 0.002k ≤ 20. Let u, σ be as in (K), u_j a node with |u − u_j| ≤ h/√2 (h = 0.002), and |σ − σ_k| ≤ 0.001. If |f(u_j)| > 0.46 + 4.66h/√2, then |f(u)| > 0.46 and f(u) is in neither set. Otherwise u_j is one of the 383 279 "candidates", and ℓ_{φ_k}(u_j) ≤ ℓ₀ + h/√2 + 2.62·0.001 (ℓ is 1-Lipschitz in u, and |∂ℓ/∂φ| ≤ |û| ≤ 2.62 on G″); for all such pairs (41.5 million) the script finds

    D(f(u_j), σ_k) − 4.66h/√2 − (|f(u_j)| + 4.66h/√2 + 0.51)·0.001 ≥ 0.0335,

so D(f(u), σ) > 0. (The smallest D is 0.0408, at σ = 0.35; for σ_k > 1.966 there are no such pairs.)

(e) Part A6: the left sides minus γ at σ = 0.35 + k·10⁻³, with the lower ends of the balls for f(x_♭), ρ\*, and for f(x) at the points x̂ = x̂_♭ + k·2·10⁻⁴ and π/3. The derivatives in σ of the seven differences are below 1, 1, 1, 2, 2.3, 1.2, 3.1 in absolute value (dφ/dσ = 1/m² ≤ 1, |d cos φ/dσ| = σ/m³ ≤ 0.385, |dγ/dσ| ≤ 0.43, |f(x)| ≤ |f(x_♭)| on [x_♭, x₀]), and the derivative of (e5) in x is at most 4.66 + π; with these allowances the smallest values are 0.0321, 0.0655, 0.0630, 0.0951, 0.0075, 0.2120, 0.3090.

(f) The largest value of γ on the grid of the step 0.001 is 0.397152 (at σ = 2.517), and |dγ/dσ| ≤ 0.43, so γ ≤ 0.39737; the largest value of m·need(σ) is 0.395264, at the root σ = 2.4937 of σ(1 + σ²) = 18. On G″: Re û ≤ π/2 + 0.75 and Im û ≥ −1.2, so Im((û − 2π)e^{−iφ}) = Im û·cos φ + (2π − Re û)·sin φ ≥ −1.2·cos φ + 3.962·sin φ, which increases with φ and is 0.1763 at σ = 0.35. If Im û ≤ 0: ℓ_φ(u) ≥ Re û·sin φ ≥ 0.0307·sin(arctan 0.35) = 0.01014 ≥ 0.0101. ∎

**Elementary facts (proved).** (i) For real x with −π/2 < x < x₀: f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂)), both parts are positive and increase as x decreases, and 30° ≤ arg f(x) < 51°; for real x > x₀ in G″: 0 < arg f(x) ≤ 30°. (Lemma P245 (b) of v211 and the proof of fact (i) of v218: (V − Cl₂(π/3 − δ))/δ² = ∫₀¹(1 − v)·½cot((π/3 − δv)/2)dv increases with δ, from √3/4 at δ = 0 to V/(π/3)² = 0.9255 at δ = π/3; tan arg f = (4/3) times this, between 1/√3 and 1.234 = tan 50.98°.) (ii) For x < x₀ the derivative of f(x) in the direction of decreasing x is (3/4)|x − x₀| + (i/2)|log(2 sin(x̂/2))|, in the open first quadrant. (iii) For y > 0: Re(e^{−iθ\*}f(x₀ + iy)) < 0 (fact (iii) of v218; its proof holds for all y > 0). (iv) For real x ≤ −π/2: Re f(x) ≥ (3/8)(x̂ − π/3)² (Lemma P187 (a) of v189) and Im f(x) = (V − Cl₂(x̂))/2 ≥ 0; so Re f ≥ 0.411 and Im f ≥ V/2 for −3π/2 ≤ x ≤ −π/2 (Cl₂(x̂) ≤ 0 there), and Re f ≥ 6.5 for x ≤ −3π/2. With (e1), (e6), (e7) and the monotony of (i): for all real x ≤ x_♭ and 0.35 ≤ σ ≤ 20, Re(e^{−iφ}f(x)) ≥ γ.

---

## 2. The Laplace form in the direction of τ

**Lemma P286 (proved (computer-assisted), given Lemma P285, Lemma P268 of v218, Lemmas P281 (c), P282 of v222, Lemma P184 of v189, Lemma P185 of v189 with Lemma P267 (a) of v217, and the definition of 𝔟_i in v211).** There are t₀, C such that for 0 < t ≤ t₀ and 0.35 ≤ σ ≤ 20, with γ = γ(σ):

    g_i(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₁/τ}·[∫₀^{γe^{iφ}} e^{−ξ/τ}·ξ^{−1/2}·𝔟_i(ξ) dξ + ε],        |ε| ≤ C·t^{−C}·e^{−γ/|τ|}.

*Proof.* The proof of Lemma P270 of v218, with the contour, the rectangle and the statement (K) of Lemma P285; it is written out, because every step uses the new constants. φ runs through [19.29°, 87.14°]. Write g(u) = Re(e^{−iφ}f(u)), so that |e^{Φ_i(u)/τ}| = |e^{A₁/τ}|·e^{−g(u)/|τ|}.

*1. The curve.* Let Λ_R = u_+([0, Ξ\*]), the lift of the chord (|Ξ\*| = 0.47 < ρ′). By fact (i) no real point of G″ other than x₀ has f on the ray of the argument θ\*, so Λ_R ∖ {x₀} lies in one open half-plane; 𝗌′(x₀) = (√3/2)^{1/2}e^{iπ/12}, so Λ_R leaves x₀ in the direction θ\*/2 − 15° = 15°: it is the upper half-plane. In the same way u_−([0, Ξ\*]) ∖ {x₀} lies in the lower one. 𝗌 takes each value of the disc once, so p is u_+(Ξ\*) or u_−(Ξ\*), and since Im p > 0, p is the end point of Λ_R. By fact (iii), Λ_R does not meet the segment from x₀ to x₀ + 1.2i, which separates the upper part of G″; so Re û ≥ π/3 on Λ_R. Let

    ℭ = (−∞, x₀] ∪ Λ_R ∪ Γ_R,        ℭ_t = ℭ + it/2.

In Lemma P184 of v189 (c = i, u′ = u + iτ/2): g_i(τ) = (2πτ)^{−1/2}e^{τ/8}∫ 𝔦(u′)du′ over the line Im u′ = t/2, 𝔦 = e^{−u′²/(2τ)}e^{iu′/2}/(e^{iû′}; Q)_∞. 𝔦 is analytic for Im u′ > 0, and for fixed τ it is O(e^{−c|u′|²}) in the sector 0 ≤ arg u′ ≤ 31° (there |arg(u′²/τ)| ≤ max(φ, 62° − φ) ≤ 87.2°, and the product is bounded for |z| ≤ e^{−t/2}); so the line may be replaced by ℭ_t.

*2. The integrand on ℭ_t.* By Lemma P185 (b) of v189 in the sector |σ| ≤ 20 (Lemma P267 (a) of v217): for |z| ≤ 1, z ≠ 1 (z = e^{iû′}), 𝔦(u′) = e^{Φ_i(u′)/τ}·e^{iu′/2}(1 − z)^{−1/2}·e^{R(z,τ)}, with |R| ≤ C for |z| ≤ e^{−t/2} and |R| ≤ C|τ|/|1 − z| for |z| ≤ 1. As for the bound (★★) of v218: for u′ = u + it/2 with u ∈ ℭ,

    |𝔦(u′)| ≤ C·t^{−C}·e^{−Im u/2}·|e^{A₁/τ}|·e^{−g(u)/|τ| + C|Re u|}        (★★)

(on Λ_R ∪ Γ_R, |1 − z| is bounded below and |Φ_i(u + it/2) − Φ_i(u)| ≤ Ct(1 + |u|); on the real part the estimate of v189).

*3. The far parts.* g increases with x₀ − x on (−π/2, x₀) (fact (i), and 0 < φ < π/2), g(x₀) = 0 < γ, and g(x_♭) > γ by (e1); let x⁻ = x⁻(σ) be the point of (x_♭, x₀) with g(x⁻) = γ. Let Ξ⁺ = (γ/cos(θ\* − φ))·e^{iθ\*}, the point of the line Re(e^{−iφ}Ξ) = γ on the chord (|Ξ⁺| ≤ ρ\* − 0.06 by (e2)), and P⁺ = u_+(Ξ⁺) ∈ Λ_R. On ℭ to the left of x⁻: g ≥ γ (monotony and fact (iv)), and g ≥ c·x² for x → −∞. On Λ_R between P⁺ and p: g = |f|cos(θ\* − φ) ≥ γ. On Γ_R: g ≥ 0.468·min(cos(59.7° − φ), cos(66° − φ)) ≥ γ by (c) and (e3), and g ≥ c·r² for r ≥ 16 (cos(60° − φ) ≥ 0.75 > 0.08). With (★★) these parts of ∫_{ℭ_t} 𝔦 are at most C·t^{−C}·|e^{A₁/τ}|·e^{−γ/|τ|}.

*4. The near part and the model.* Let N = [x⁻, x₀] ∪ Λ_R[x₀, P⁺] and 𝔐(u) = e^{Φ_i(u)/τ}·e^{iu/2}(1 − e^{iû})^{−1/2}·𝔅_φ(û). By Lemma P268 (b) of v218, 𝔐 is analytic on the convex set G″ ∩ {û ∈ D_φ}, and 𝔦 = 𝔐/Π_{k≤0}(1 − z̃_k) for Im û > 0 there. The points of N have ℓ_φ ≥ ℓ₀ (step 5) and lie in G″, so by Lemma P285 (f) the points of N + it/2 lie in D_φ for small t. There |z̃₀| = exp(−π·Re(û′e^{−iφ})/|τ|) with Re(û′e^{−iφ}) ≥ Re(ûe^{−iφ}) > 0, and |z̃_k| ≤ |z̃₀|e^{−2π²|k|cos φ/|τ|}; so |𝔦 − 𝔐| = |𝔦|·|1 − Π(1 − z̃_k)| ≤ C|𝔦||z̃₀|, and by (★★) this is at most C·t^{−C}|e^{A₁/τ}|·exp(−[g(u) + π·Re(ûe^{−iφ})]/|τ|). On [x⁻, x₀]: g(x) + π·x̂·cos φ ≥ γ by (e5). On Λ_R: g ≥ 0, Re û ≥ π/3, Im û ≥ 0, so π·Re(ûe^{−iφ}) ≥ (π²/3)cos φ ≥ γ by (e4). So ∫_{N+it/2} 𝔦 = ∫_{N+it/2} 𝔐 + O(t^{−C}|e^{A₁/τ}|e^{−γ/|τ|}).

*5. The polygon.* Let v = γe^{iφ}, w = f(x⁻). |w| ≤ |f(x_♭)| ≤ 0.479, |Ξ⁺| ≤ 0.47 and |v| = γ are below ρ′, so the segments between these points lie in the disc |Ξ| < ρ′, in the closed first quadrant, and their lifts are defined and lie in G″ (Lemma P285 (a)). Let 𝔓 be the path: from x⁻ + it/2 to x⁻; u_−([w, v]); u_−([v, 0]); u_+([0, v]); u_+([v, Ξ⁺]); from P⁺ to P⁺ + it/2 (x⁻ = u_−(w), because 𝗌(x) = −(2f(x))^{1/2} for real x < x₀). The segments [w, v] and [v, Ξ⁺] lie on the line Re(e^{−iφ}Ξ) = γ. Claim: every point u of 𝔓 and of N has ℓ_φ(u) ≥ ℓ₀. If Im û ≤ 0, this is Lemma P285 (f). Let Im û > 0. If f(u) ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ, then ℓ_φ(u) > ℓ₀ by (K). Now f(u) is in one of the two sets on: the two lifts of [0, v] (argument φ, Re(e^{−iφ}Ξ) ≤ γ); Λ_R[x₀, P⁺] and u_+([v, Ξ⁺]) (arguments between φ and θ\*, Re(e^{−iφ}Ξ) ≤ γ: in Y⁽¹⁾_φ if φ ≤ θ\*, in Y⁽²⁾_φ otherwise); and u_−([w, v]) if arg w ≥ φ (arguments between φ and arg w < 51°). If arg w < φ, the lift u_−([w, v]) lies in Im u ≤ 0: v − w = λ·ie^{iφ} with λ > 0, so the segment leaves w in the direction φ + 90°, to the left of the curve x ↦ f(x) traversed with decreasing x, whose direction at w lies in (0°, 90°) by fact (ii); f is conformal at x⁻, so the lift leaves x⁻ into the lower half-plane; and it cannot return to the real axis, because [w, v] meets the image of the real points left of x₀ only at w (g(x) = γ only at x⁻; the real points of G″ have x > −π/2), and u_− takes no real values to the right of x₀. The two vertical pieces and N + it/2 change ℓ_φ by O(t).

So N + it/2 and 𝔓 lie in the convex set G″ ∩ {û ∈ D_φ}, where 𝔐 is analytic, with the same end points: ∫_{N+it/2} 𝔐 = ∫_𝔓 𝔐. On 𝔓, by Lemma P268 (c) of v218 with ℓ = ℓ₀/2 (the distance of the line û + e^{iφ}ℝ from 0 is ℓ_φ(u), from 2π at least 0.17, from the other points of 2πℤ more): |𝔅_φ| ≤ C and |E(û, re^{iφ})| ≤ c·e^{2(cr)^{1/2}}.

*6. The pieces of 𝔓.* On the two lifted segments of the line Re(e^{−iφ}Ξ) = γ and on the two vertical pieces: |𝔐| ≤ C|e^{A₁/τ}|e^{−γ/|τ|}. On the lifts of [0, v]: 𝗌 = ±(2ξ)^{1/2}, ξ = re^{iφ}, 0 ≤ r ≤ γ, and as in the proofs of Lemma P246 of v211 and Lemma P270 of v218, with a_i(𝗌) = e^{iu/2}(1 − e^{iû})^{−1/2}u′(𝗌):

    ∫ 𝔐 du = e^{A₁/τ}·[∫₀^{v} e^{−ξ/τ}ξ^{−1/2}ã_i(ξ)dξ + ∫₀^{v}∫₀^{∞e^{iφ}} e^{−(ξ+s)/τ}ξ^{−1/2}ẽ_i(ξ, s) ds dξ],

where both variables run on the ray of the direction φ, so |e^{−(ξ+s)/τ}| = e^{−(|ξ|+|s|)/|τ|}. In the part with |ξ| + |s| ≤ γ the pairs (û, s) have u = u_±(ξ), |f(u)| = |ξ| and |s| ≤ γ − |f(u)| ≤ π|û| − (0.5 − γ) (Lemma P281 (c) of v222), so they lie in the compact set K of the proof of Lemma P282 of v222, where E is the analytic function used in the definition of 𝔟_i; this part, with ã_i, is ∫₀^{v} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ (the definition of 𝔟_i, for an argument on the ray). The part with |ξ| + |s| > γ is at most C∫₀^γ r^{−1/2}∫_{γ−r}^∞ e^{−(r+r′)/|τ|}e^{r′+c}dr′dr ≤ C·e^{−γ/|τ|} (a_i is bounded on |𝗌|²/2 ≤ 0.3975).

Steps 3 to 6, divided by |e^{A₁/τ}|, give ε. ∎

---

## 3. The remainder with factorials, and the single terms

**Lemma P287 (proved, given Lemma P286, Lemma P282 and Theorem 235 (a) of v222, Lemma P247 (a) of v211, Theorem 226 of v213, Lemma P199 (a) of v192).**

(a) |β_j| ≤ K·j!·R^{−j} for all j ≥ 0, R = 0.48 (Theorem 235 (a) of v222).

(b) For 0 < t ≤ t₀, 0.35 ≤ σ ≤ 20 and every J ≥ 1:

    |g_i(τ) − (2/√3)^{1/2}·e^{A₁/τ}·Σ_{j<J} β_jτ^j| ≤ C·t^{−C}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J),        𝔐_J = max{Γ(j + ½)·(|τ|/R)^j: min(J, 0.9γ/|τ|) ≤ j ≤ J}.

(c) For all j ≥ 0, n ≥ 1 and r > 0:

    |β_j·𝔅_j(A₁, n)| ≤ K·j!·R^{−j}·[r^{j+1/2}·exp(((V/(2r))² + (nr)²)^{1/2}) + Γ(j + ½)·n^{−j−1/2}].

*Proof.* (b) The proof of Lemma P243 (b) of v210 on the ray of the direction φ, as in Lemma P271 (b) of v218. With 𝔟_i = Σ_j 𝔟_{i,j}ξ^j, |𝔟_{i,j}| ≤ K_bR^{−j} (Lemma P282 of v222), v = γe^{iφ}:

    D_J := ∫₀^{v} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ − Σ_{j<J} 𝔟_{i,j}Γ(j + ½)τ^{j+1/2} = ∫₀^{v} e^{−ξ/τ}ξ^{−1/2}(𝔟_i − Σ_{j<J} 𝔟_{i,j}ξ^j)dξ − Σ_{j<J} 𝔟_{i,j}∫_{v}^{∞e^{iφ}} e^{−ξ/τ}ξ^{j−1/2}dξ,

and on the ray |e^{−ξ/τ}| = e^{−|ξ|/|τ|}. *First term:* |𝔟_i(ξ) − Σ_{j<J} 𝔟_{i,j}ξ^j| ≤ K_b(|ξ|/R)^J/(1 − γ/R) ≤ 6K_b(|ξ|/R)^J (γ/R ≤ 0.828), so it is at most 6K_bR^{−J}Γ(J + ½)|τ|^{J+1/2}. *Second term:* always ∫_γ^∞ e^{−r/|τ|}r^{j−1/2}dr ≤ Γ(j + ½)|τ|^{j+1/2}; if j − ½ ≤ 0.9γ/|τ|, then r^{j−1/2} ≤ γ^{j−1/2}e^{(j−1/2)(r−γ)/γ} for r ≥ γ, and the integral is at most 10γ^{j−1/2}|τ|e^{−γ/|τ|}; these terms contribute at most 60K_bγ^{−1/2}|τ|e^{−γ/|τ|}, and γ ≥ δ₀. The other terms have 0.9γ/|τ| < j < J and contribute at most K_b|τ|^{1/2}·J·𝔐_J. With Lemma P286, with (2/√3)^{1/2}Σ_j β_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j as formal series (Lemma P247 (a) of v211, Theorem 226 of v213) and the estimate of the factor e^{τ/8} in the proof of Lemma P243 (b) of v210 (at most C·J·𝔐_J, the value j = J), this is (b).

(c) (a), and Lemma P199 (a) of v192 with the contour: the lower edge of the negative axis from −∞ to −r, the circle |τ| = r, the upper edge back (a limit of admissible contours; the integrals converge absolutely). On the circle |τ^{j−1/2}| = r^{j−1/2}, and Re(A₁/τ + nτ) = (V/(2r))sin θ + nr·cos θ ≤ ((V/(2r))² + (nr)²)^{1/2} for τ = re^{iθ}; the length is 2πr. On the edges τ is real, A₁/τ is imaginary, |e^{nτ}| = e^{−n|τ|}, and ∫_r^∞ y^{j−1/2}e^{−ny}dy ≤ Γ(j + ½)n^{−j−1/2}; the two edges give at most (1/π) times this. ∎

In (c), with j = κ/t, r = ct, n = V/(36t²), the first term has the exponent T_c(κ) = κ(log(κc/R) − 1) + ((V/(2c))² + (Vc/36)²)^{1/2}, which is convex in κ; the second is at most C·j·(j²/(e²Rn))^j, and j²/n ≤ 36κ²/V.

---

## 4. The arc at q = −1

**Theorem 236 (proved (computer-assisted), given Lemmas P286, P287, Theorem 235 (c) of v222 with Lemma P250 of v212, Corollary 89 (a) of v223, Lemma P267 (b) of v217, Lemmas P198, P199 of v192).** Let t = √V/(6√n), 20 ≤ Σ ≤ 70, and J = J(n) with ⌊√n/2⌋ ≤ J ≤ 0.77·√n. Then, as n → ∞,

    𝔄_Σ(n) = C_J(n) + O(e^{0.988·√(Vn)/3}).

*Proof.* The exponents below are evaluated in part B of the script; all are at most V/18 − δ₀ = 0.055686, and e^{(V/18−δ₀)/t} = e^{0.98759·x}.

*0. The form of the integral.* q = −e^{−τ}, τ = t − i(θ − π), σ = (π − θ)/t, q^{−n} = (−1)ⁿe^{nτ}, θ₄(−e^{−τ}) = θ₃(e^{−τ}): 𝔄_Σ(n) = (−1)ⁿ(1/2πi)∫_{|σ|≤Σ} θ₃(e^{−τ})𝒪(−e^{−τ})e^{nτ}dτ. As in Theorem 231 of v218, 𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)·conj g_i(τ̄), the second term gives the complex conjugate of the first, and 𝔄_Σ(n) = (−1)ⁿ·2·Re 𝔍, 𝔍 = (1/2πi)∫_{−Σ≤σ≤Σ} θ₃(e^{−τ})·½(1 + i)·g_i(τ)e^{nτ}dτ. θ₃(e^{−τ}) = (π/τ)^{1/2}(1 + ϑ), |ϑ| ≤ 3e^{−π²ϰ} (Lemma P198 of v192).

*1. The parts without an expansion.* −Σ ≤ σ ≤ 0: |g_i| ≤ C·t^{−C}e^{0.0265/t} (Corollary 89 (a) of v223): exponent V/36 + 0.0265 = 0.05469. 20 ≤ σ ≤ Σ: |g_i| ≤ C|e^{A₁/τ}| (Lemma P267 (b) of v217 with J = 1 and Λ = 70), and a decreases for σ ≥ 1: exponent V/36 + a(20) = 0.05350. The factor ϑ on 0 ≤ σ ≤ Σ, with |g_i| ≤ C|e^{A₁/τ}|: exponent V/36 + max(0, (Vσ/2 − π²)/m²) ≤ 0.03481.

*2. The remainders.* Let S_J(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j, and G_κ(σ) = κ(1 − log(κm/R)), so that Γ(J + ½)(|τ|/R)^J ≤ C·J^{1/2}(J·tm/(eR))^J ≤ C·t^{−C}e^{−G_κ(σ)/t} for J = ⌊κ/t⌋ and κm/(eR) < 1.
- 0 ≤ σ ≤ 0.35, J₂ terms, Theorem 235 (c) of v222 (Lemma P250 (c) of v212 with R = 0.48, σ₁ = 0.2, κ₀ = 0.15709): |g_i − S_{J₂}| ≤ C·t^{−C}|e^{A₁/τ}|(e^{−κ₀ϰ} + J₂·𝔐_{J₂}(ϰ)). The first term: exponent V/36 + a(σ) − κ₀/m² ≤ 0.04658. In 𝔐_{J₂}(ϰ) only j = J₂ occurs, because 0.18ϰ = 0.18/(tm²) ≥ κ₂/t for m² ≤ 1.1225; Γ(J₂ + ½)(Rϰ)^{−J₂} gives the exponent V/36 + a(σ) − κ₂(1 − log(κ₂m²/R)) < 0.
- 0.35 ≤ σ ≤ σ_c, J₂ terms, Lemma P287 (b). The term e^{−γ/|τ|}: exponent V/36 + a(σ) − γ/m ≤ V/18 − δ₀ (with equality where need ≥ 0). The term with 𝔐_J: the maximum is at an end (logarithmic convexity in j). At j = 0.9γ/|τ|: Γ(j + ½)(|τ|/R)^j ≤ C·t^{−C}exp(−(γ/|τ|)·0.9(1 + log(R/(0.9γ)))) ≤ C·t^{−C}e^{−γ/|τ|}, because 0.9(1 + log(R/(0.9γ))) ≥ 1.16 for γ ≤ 0.3975. At j = J₂: exponent V/36 + a(σ) − G_{κ₂}(σ) ≤ 0.04153 (κ₂m/(eR) ≤ 0.557).
- σ_c ≤ σ ≤ 20, J₁ terms, Lemma P287 (b): the same with G_{κ₁}: exponent ≤ 0.04057 (κ₁m/(eR) ≤ 0.767).

*3. The main terms.* What remains of the part 0 ≤ σ ≤ 20 is ½(1 + i)√π(2/√3)^{1/2} times

    Σ_{j<J₁} β_j·(1/2πi)∫_{0≤σ≤20} e^{A₁/τ+nτ}τ^{j−1/2}dτ + Σ_{J₁≤j<J₂} β_j·(1/2πi)∫_{0≤σ≤σ_c} e^{A₁/τ+nτ}τ^{j−1/2}dτ.

Complete the segment from t to t(1 + iσ_e) (σ_e = 20 in the first sum, σ_e = σ_c in the second; m_e = m(σ_e), r_e = t·m_e) to a contour of Lemma P199 (a) of v192: before it, the ray Im τ = −t from −∞ − it to −it and the arc |τ| = t from −it to t; after it, the arc |τ| = r_e from t(1 + iσ_e) to ir_e and the ray Im τ = r_e from ir_e to −∞ + ir_e. Re(A₁/τ) = V·Im τ/(2|τ|²).
- *The lower ray and the small arc:* Re(A₁/τ) ≤ 0. On the arc Re(nτ) ≤ nt and Σ_j |β_j|t^j ≤ C. On the ray ∫ e^{nx}(|x| + t)^{j}dx ≤ e^{nt}·j!/n^{j+1}, and |β_j|·j!/n^{j} ≤ C·j·(j²/(e²Rn))^j ≤ C·j·0.169^j for j ≤ κ₂/t. Exponent V/36.
- *The upper arc:* for τ = r_ee^{iθ}, Re(A₁/τ + nτ) = (V/(2m_e)·sin θ + (V/36)m_e·cos θ)/t, with the derivative (V/(2m_e)·cos θ − (V/36)m_e·sin θ)/t, which is negative at θ = φ_e (V/(2m_e²) < Vσ_e/36, because σ_em_e² > 18) and decreases; so the largest value is at the first point, (V/36 + a(σ_e))/t. For j < J₁, r_e = r₁: Σ_j |β_j|r₁^j ≤ C·J^{3/2}, because j·r₁/(eR) ≤ κ₁m(20)/(eR) = 0.767; exponent V/36 + a(20) = 0.05350. For J₁ ≤ j < J₂: |β_j|r_c^j ≤ C·j^{1/2}(j·tm_c/(eR))^j = C·j^{1/2}e^{−G_κ(σ_c)/t} with κ = jt ∈ [κ₁ − t, κ₂]; G_κ is concave in κ, so the exponent is at most V/36 + a(σ_c) − min(G_{κ₁}(σ_c), G_{κ₂}(σ_c)) = 0.04143 (up to O(t)).
- *The upper ray:* τ = x + ir_e, x ≤ 0: Re(A₁/τ) ≤ V/(2r_e) and |τ|^je^{nx} = e^{ψ(x)}, ψ(x) = (j/2)log(x² + r_e²) + nx, ψ′(x) = jx/(x² + r_e²) + n ≥ n − j/(2r_e) ≥ c/t² (V/36 − κ₁/(2m(20)) > 0 and V/36 − κ₂/(2m_c) = 0.0166 > 0); so ∫ |τ|^je^{nx}dx ≤ C·t²·r_e^j. Exponents V/(2m(20)) = 0.02534, and V/(2m_c) − G_κ(σ_c) ≤ 0.0147.

By Lemma P199 (a) the integrals over the completed contours are 𝔅_j(A₁, n). So

    𝔍 = ½(1 + i)√π(2/√3)^{1/2}·Σ_{j<J₂} β_j·𝔅_j(A₁, n) + O(t^{−C}e^{(V/18−δ₀)/t}),        𝔄_Σ(n) = C_{J₂}(n) + O(e^{0.988·x}).

*4. Other cuts.* For ⌊√n/2⌋ ≤ J ≤ 0.77√n: 0.77·√n ≤ κ₂/t − 1 for large n (κ₂·6/√V = 0.7742), so J ≤ j < J₂ has κ_J − t ≤ jt ≤ κ₂. By Lemma P287 (c) with r = 3.3·t: the first term has the exponent T_{3.3}(jt) ≤ max(T_{3.3}(κ_J − t), T_{3.3}(κ₂)) ≤ 0.04969 (convexity), the second is bounded. So C_{J₂}(n) − C_J(n) = O(t^{−C}e^{0.0497/t}) = O(e^{0.89·x}). ∎

*Remark (the form with I_{j+1/2}; proved).* The note writes C(n) with I_{j+1/2}. As in the remark after Theorem 231 of v218: by Lemma P199 (c) of v192 the two forms of the j-th term differ by (2/π)|β_j||A₁/n|^{(2j+1)/4}|K_{j+1/2}(y)|, y = 2√(A₁n), |y| = √(2V)·√n = 1.4248√n, Re y = √(Vn). K_{j+1/2}(y) = (π/(2y))^{1/2}e^{−y}Σ_{k≤j} (j + k)!/(k!(j − k)!(2y)^k), and (j + k)!/(j − k)! ≤ (2j)^{2k}, so |K_{j+1/2}(y)| ≤ C|y|^{−1/2}e^{−Re y + 2j²/|y|}; for j ≤ 0.77√n the exponent is at most (−1.0074 + 0.8323)√n ≤ −0.17√n. And |β_j||A₁/n|^{j/2} ≤ K·j!·(V/(2n))^{j/2}R^{−j} ≤ C·j^{1/2}·(j·(V/2)^{1/2}/(eR√n))^j ≤ C·j^{1/2}·0.4204^j. So the two forms of C_J(n) differ by O(e^{−0.17√n}) for every J ≤ 0.77√n, and Theorem 236 and Corollary 91 hold with either.

---

## 5. Consequences

**Corollary 91 (proved, given Theorem 236, Theorem 234 of v221 (which rests on Theorem 229 of v216) and, for the second form in (b), the identity (L1)).** Let J = ⌊√n/2⌋ (or any J(n) as in Theorem 236), x = √(Vn)/3.

(a) For every fixed J′ ≥ 1: −2·p(n) = C_J(n) + C⁽⁶⁾_{J′}(n) + O(n^{−(J′+1)/2}·e^{x}).

(b) −2·p(n) = C_J(n) + S₆(n) + O(n^{−1}·e^{x}), and c(n) − (−1)ⁿV₁(n) = C_J(n) + S₆(n) + O(n^{−1}·e^{x}).

(c) limsup_{n→∞} |−2·p(n) − C_J(n)|·√n·e^{−x} = 3^{−7/12} = 0.5268.

*Proof.* (a), (b): Theorem 234 of v221 with Σ = 20, and Theorem 236; c(n) = (−1)ⁿV₁(n) − 2p(n) (Ramanujan's identity (L1), **literature**). (c) |S₆(n)|√n·e^{−x} = 3^{−7/12}|cos(x + πn/3 + π/4)| ≤ 3^{−7/12}; along n ≡ 0 modulo 6 the phase is x(n) + π/4 up to multiples of 2π, x(n + 6) − x(n) → 0 and x → ∞, so the cosine comes arbitrarily close to ±1. ∎

In the notation of Kalita, Kundu, Storzer and Wang (arXiv:2607.01210; v224 §3), V₄(n) = −p(n) for n ≥ 1, so (b) reads 2·V₄(n) = C_J(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3}): the complete series at q = −1, cut, and then the first term of the sixth roots, which they name as the next contribution and do not evaluate.

What this says about the conjectures of the note: for c(n) the statement with V₁ is (b); the terms of the fourth roots in c(n) are those of (−1)ⁿV₁(n) (v219, v220), and below them the next terms of c(n) − (−1)ⁿV₁(n) are those of the sixth roots, with the leading term S₆(n) proved.

---

## 6. Numerics

| quantity | value | where |
|---|---|---|
| smallest \|f\| on the sides of G″ (bottom, right, top, left) | 0.5017, 0.6496, 0.6984, 0.4833; certified bound 0.4827 | A1 |
| f(x_♭), x_♭ = −1.47 | 0.335878 + 0.341419·i (modulus 0.47894, argument 45.47°) | A2 |
| p; arg p̂ | 0.475371213849 + 0.347123554234·i; 9.63° | A3 |
| Γ_R, r ≤ 16 | \|f\| ≥ 0.46873, arg f ∈ [59.758°, 65.751°]; \|δ\| ≤ 0.0789 beyond | A4 |
| (K): nodes, candidates, pairs with σ | 688 746, 383 279, 41.5 million | A5 |
| (K): smallest D; smallest D minus the allowances | 0.0408; 0.0335 (at σ = 0.35, û = 0.455 + 0.152·i); smallest D at σ = 0.5, 1: 0.0698, 0.1618; no pairs for σ > 1.966 | A5 |
| (e1) to (e7): certified margins | 0.0321, 0.0655, 0.0630, 0.0951, 0.0075, 0.2120, 0.3090 (smallest at σ = 3.59, 2.96, 2.98, 10.97, 7.93, 3.74, 20) | A6 |
| largest γ | 0.397152 at σ = 2.517 | A6 |
| the sets Y: bounds for \|Ξ\| | 0.4525, 0.4590 | A7 |
| exponents of Theorem 236 | 0.05469 (σ ≤ 0), 0.05350 (σ ≥ 20, and the upper arc), 0.04658 (σ ≤ 0.35), 0.05569 (the Laplace term), 0.04153, 0.04057 (the cuts), 0.04143 (the turn), 0.03481 (ϑ), 0.02534 (upper rays), 0.04969 (the terms between the cuts); V/18 = 0.056386 | B |
| margins of the cuts, G_κ − need | 0.0150 (κ₂, σ ≤ 5.5), 0.0159 (κ₁, σ ≥ 5.5), 0.0150 (the turn) | B |
| remainder of the series at \|τ\| = 0.05, σ = 0.35, 1, 2.5, 5.5, 10, 20 | smallest over J (at J = 21): 1.1·10⁻¹⁰ to 6.4·10⁻¹⁰; e^{−γ/\|τ\|} = 0.063, 0.0017, 0.00036, 0.0010, 0.010, 0.76 | C1 |
| the polygon of Lemma P286, computed by continuation of the inverse, σ = 0.35, 0.5, 1, 1.5, 2.5, 4, 5.5, 8, 12, 20 | all points in G″; smallest ℓ_φ on the lifts 0.0975 (σ = 0.35; ℓ₀ = 0.004); x⁻ between −1.4424 (σ = 4) and −0.757 (σ = 20); arg w < φ from σ = 1 on, and then u_−([w, v]) lies below the real axis; the chord ends at p | C3 |

With the exact p(n) (the power series to q⁶⁵⁰⁰), J = ⌊√n/2⌋, J′ = ⌊0.77√n⌋, x = √(Vn)/3 (part C2):

| n | J, J′ | (−2p − C_J − S₆)·n·e^{−x} | (C_{J′} − C_J)·e^{−x} | largest term between, times e^{−x} |
|---|---|---|---|---|
| 400 | 10, 15 | −0.0208 | −2.1·10⁻⁷ | 3.4·10⁻⁷ |
| 401 | 10, 15 | −0.813 | 2.4·10⁻⁷ | 3.6·10⁻⁷ |
| 1600 | 20, 30 | −0.231 | −1.1·10⁻¹⁰ | 8.9·10⁻¹¹ |
| 1601 | 20, 30 | 0.049 | 1.1·10⁻¹⁰ | 9.0·10⁻¹¹ |
| 1602 | 20, 30 | 0.253 | −1.1·10⁻¹⁰ | 9.1·10⁻¹¹ |
| 3600 | 30, 46 | 0.0492 | −1.5·10⁻¹⁴ | 1.0·10⁻¹⁴ |
| 3601 | 30, 46 | 0.142 | 1.4·10⁻¹⁴ | 1.0·10⁻¹⁴ |
| 6400 | 40, 61 | −0.131 | −3.5·10⁻¹⁹ | 2.6·10⁻¹⁹ |
| 6401 | 40, 61 | −0.152 | 3.3·10⁻¹⁹ | 2.6·10⁻¹⁹ |
| 6402 | 40, 61 | −0.0207 | −3.1·10⁻¹⁹ | 2.6·10⁻¹⁹ |

The third column is bounded, as Corollary 91 (b) says (its values are those of v221, Observation M87). The true terms between the cuts are far smaller than the bound of Lemma P287 (c) with R = 0.48, because the numerical rate of the β_j is 1.015.

---

## 7. Remarks

1. **Where the margins are small.** The inequality (e5) (the dual factor on the real segment, 0.0075 certified, at σ = 7.9); the constant δ₀ = 0.0007, chosen equal to the margin of Theorem 234 of v221 outside the sectors (0.0275 against V/36); the junction at σ = 0.35 with the real-ray form of v212 (0.0098). None of them is at a limit of the method: (e5) and (K) leave room for a larger δ₀, and the error 0.988·x is not the true one.

2. **Why the statement (K) depends on σ here.** v218 excluded the cone Im û ≥ tan 20°·Re û, which forces φ > 20° (σ ≥ 0.4), and on a cone the smallest distance occurs for large φ far from the line that matters. What step 5 needs is only that the points of the paths stay on one side of the line û ∈ e^{iφ}ℝ; with the half-plane ℓ_φ ≤ ℓ₀ the smallest D is 0.0408, at the lower end σ = 0.35, and it grows with σ (0.0698 at σ = 0.5, 0.1618 at σ = 1); for σ > 1.966 no candidate is left: every point of G″ above the real axis with ℓ_φ ≤ ℓ₀ has |f| > 0.46, outside the sets Y.

3. **What did not work, or was corrected.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the proposal as relayed: the contour only for σ ≤ √15, "because E⁻ ≤ 0.135 gives V/36 + 0.135/9 < V/18 beyond" | the division by 9 belongs to the sixth roots (k = 3 in Lemma P279 (b) of v221); at q = −1 the exponent at σ = √15 is V/36 + a(√15) = 0.151 against V/18 = 0.056 | the expansion is needed up to σ = 17.94 (a(σ) = V/36); here to 20 |
| the script of the proposal with the range extended to σ = 18 | all its checks pass (its (K), cone 18°: 0.0056; its five inequalities: 0.106, 0.047, 0.028, 0.102, 0.0019) | the contour works on the whole range; but its (e5) was tested for x̂ ≥ 0.19 only, while its left end goes down to x̂ = 0.12 |
| the junction of the proposal at σ = 0.3725 | κ₀ − m²·need = 0.0002 there | the range starts at 0.35 (margin 0.0098), which the cone of 18° does not allow (arctan 0.35 = 19.3°): the statement (K) with ℓ_φ |
| the rectangle G′ of v222 for the paths | Im((û − 2π)e^{−iφ}) ≥ −1.4·cos φ + 3.96·sin φ is negative for σ < 0.354: the lower part of G′ is not in D_φ | G″ with the bottom at −1.2 (\|f\| ≥ 0.5017 there), which contains all lifts |
| the cuts of Observation M89 of v223 (κ₁ = 0.07, κ₂ = 0.15, turn at σ = 5) | margins 0.0013 (the end) and 0.0107; κ₁m(20)/(eR) = 1.07 > 1 at σ = 20 | κ₁ = 0.05, κ₂ = 0.13, σ_c = 5.5: margins 0.0150, 0.0159, 0.0150 |
| the final series cut at J₁ = ⌊0.05/t⌋ or at ⌊0.07/t⌋ | the best bound of Lemma P287 (c) for a term at κ = 0.07 is 0.0583 > V/18; it falls below V/18 from κ = 0.0728 on | the statement is for cuts from ⌊√n/2⌋ = ⌊0.084/t⌋ on (0.0497); v223 had the exponent "V/12 + …" in this place, wrong by the factor 2 in the leading exponential |
| the upper ray for the terms between the cuts with (\|x\| + r)^j ≤ r^je^{j\|x\|/r}, as in v218 | it needs n > J₂/r_c; with κ₂ = 0.15, σ_c = 5 this reads 0.0282 > 0.0294, false | the bound ψ′(x) ≥ n − j/(2r) (with the final constants the first would do as well: 0.0282 > 0.0233) |

4. **For the second instance.** Lemma P285 (d): the Lipschitz constants of D, the filter |f| > 0.46 and the bound of the sets Y; that the nodes cover the part Im û ≥ 0 of G″. Lemma P286, step 5: the claim for u_−([w, v]) when arg w < φ, and that the pairs (û, s) of step 6 lie in the set K of v222. Lemma P287 (c): the contour along the two edges of the cut. Theorem 236: the three ranges of σ and which number of terms is used where; the two completed contours; that the sum of the two groups is Σ_{j<J₂}. An own computation of the last table, and of the polygon (part C3 follows the lifts numerically; the proof does not use it). The dependence on Theorem 229 of v216 and on Lemma P268 of v218 (both checked on 14 Dec 2026).

---

## 8. Open

1. **The checks** by the second instance of v216, v218 and v219 to v225; Corollary 91 rests on all of them.
2. **The next terms of p(n):** the series of the sixth roots to every fixed order is Corollary 91 (a); a cut of that series with an exponentially small error, and the terms of the tenth roots (numerically the next size, e^{√(Vn)/5}; v221, Observation M87), are not done.
3. **The true radius.** Proved 0.48, numerically 1.015; with a radius above 0.586 one cut would suffice (v223).
4. **The same for 𝒪 itself at q = 1** (the first conjecture of the note): not started at this level.

---

## Scripts

`psi_star/v225/arc.py` with `run_log.txt` (11 checks, 45 seconds; python-flint, numpy, mpmath; it imports the engine of `psi_star/v214/large_orders.py` for the β_j), `psi_star/v225/README.md`.
