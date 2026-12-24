# Mock theta search: addendum v218 (the odd-even partitions: the series at q = −1 cut at ⌊√n/2⌋ terms gives the coefficients c(n) of θ₄·𝒪 down to the terms of the fourth roots of unity, whose leading term F₄(n) is proved; for this, a Laplace form of g_i in the direction of τ for 0.4 ≤ σ ≤ 8, and the dual factor of the infinite product)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v217.md`. Task: the item left open there for Conjecture 2 of the note: the series at q = −1 cut with an error below e^{(√V/2)√n}, on the whole arc where its exponential is above that size.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v218/check_v218.py`, own code (mpmath, numpy, python-flint ball arithmetic); nothing from the scripts of v218; the β_j from my ball recipe of `psi_star/v214/check_v214.py`; 5 minutes). The proofs of **Lemmas P268 to P271**, **Theorem 231** and **Corollary 82** were read; no gap. In particular: the residues and the set K in P268 (a); that the formula of P268 (b) extends from Im û > 0 to the convex set D_φ; the curve ℭ and why Λ_R ends at p; the polygon 𝔓 and the bound ℓ ≥ 0.004 from (K); the cases of the circle in Theorem 231 and the completion of the segment to the contour of Lemma P199 of v192. Tested: **Lemma P268** (a) for n = 1, 2 (the rotated integral plus the residues), and (b) at four points of D_φ, three of them with Im û < 0 (|z̃₀| up to 0.12), with the integral along the ray computed from ρ̂: the logarithms of the two sides agree to 6·10⁻¹⁶; **Lemma P269** on my own grids in ball arithmetic: (a) min |f| = 0.3866 on the boundary of G_i (spacing 2·10⁻⁴), (b) f(x_♭) and p, (c) on Γ_R |f| ≥ 0.3744 and 59.91° ≤ arg f ≤ 66.45° with the local Lipschitz bound of the proof, and |δ| ≤ 0.0748 for r ≥ 14, (d) the statement (K) on 72 588 points of Z and 1066 values of φ: smallest D = 0.0522 against the allowance 0.0197, (e) the five inequalities with the margins of the text (0.0171, 0.0418, 0.0336, 0.3881, 0.1988) and max γ = 0.3330 at σ = 1.834, and the elementary facts (i), (iii), (iv) on grids; **Lemma P270**: g_i(2πτ)^{1/2}e^{−τ/8−A₁/τ} minus the Laplace integral along the ray of the direction of τ up to γ (Borel sum from 61 coefficients β_j) is 0.13 to 0.43 times e^{−γ/|τ|} at σ = 0.5, 1, 2, 4, 8 and |τ| = 0.07, 0.05; **Lemma P271** (a): |β_j|·0.385^j/j! ≤ 1 for j ≤ 60; all exponents and constants of the proof of Theorem 231; **Theorem 231** against exact c(n): the values of the table at n = 1600, 6400, 6401, |c − C_J − F₄|·n·e^{−√(Vn)/2} ≤ 0.29 for 11 n from 400 to 6403, and −0.1769 at n = 6400 for J = 20 to 60; **Corollary 82**: (a₊ + a₋)/√2 = 1.1333; the remark on I_{j+1/2} (the two forms differ by 4·10⁻²⁰ at n = 1600). My slips: the boundary grid first had the spacing 4·10⁻⁴, whose Lipschitz margin leaves 0.3854 < 0.3855; and on Γ_R I first used one global Lipschitz constant instead of the local bound |u| + 0.676 of the proof.

Labels: **proved** (a complete argument is written here), **proved (computer-assisted)** (the argument uses inequalities certified by the script: ball arithmetic at grid points and proved Lipschitz constants), **proved, given …**, **classical**, **literature**, **verified**.

Notation. 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m, θ₄(q) = Σ_k (−1)^k q^{k²}, c(n) the coefficients of θ₄·𝒪 (c(n) = Σ_j (−1)^j OE(n − j²)). V = Cl₂(π/3) = 1.01494, √V = 1.00744, A₁ = iV/2. τ = t(1 + iσ) = |τ|e^{iφ}, m = (1 + σ²)^{1/2}, ϰ = Re(1/τ) = 1/(tm²), Q = e^{−2τ}. g_i(τ) = Σ_m i^m e^{−τm(m+1)/2}/(Q; Q)_m, Φ_i(u) = −u²/2 + Li₂(i·e^{iu})/2, x₀ = −π/6, f = A₁ − Φ_i (f_i in v212). û = u + π/2, so that i·e^{iu} = e^{iû}; the branch point is û = 0. G_i = [−1.42, 0.55] × [−1.1, 1.0] (in u), 𝗌 and u(𝗌) the coordinate with f = 𝗌²/2 and its inverse (Lemma P248 of v212); for Ξ in the disc of that lemma, cut along the negative axis, u_±(Ξ) = u(±(2Ξ)^{1/2}) with the principal root. A "lift" of a set of the Ξ-plane is its image under u_+ or u_−. ρ̂, E are the functions of Lemmas P238, P239 of v210 (written here with û, z = e^{iû}); 𝔟_i is the function of Lemma P246 of v211. β_j are the coefficients of the note (v213), 𝔅^{½}_j(A, n) = (A/n)^{(2j+1)/4}·I_{−j−1/2}(2√(An)) (v192). The function

    γ(σ) = max(0, Vσ/(2m) − Vm/16) + 0.02        (0.4 ≤ σ ≤ 8;  γ ≤ 0.334)

is what the circle method needs: Vσ/(2m²) − γ/m ≤ V/16 − 0.02/m. R = 0.385. C denotes constants that may change from line to line.

---

## 0. Summary

1. **Theorem 231 (the coefficients of θ₄·𝒪 down to the fourth roots of unity; proved (computer-assisted), given the lemmas here and v189 to v217; §5).** With J = J(n) = ⌊√n/2⌋, as n → ∞:

       c(n) = (−1)ⁿ·√π·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} β_j·𝔅^{½}_j(A₁, n)] + F₄(n) + O(n^{−1}·e^{(√V/2)·√n}),

       F₄(n) = e^{√(Vn)/2}/√(2n) · [a₊·cos(√(Vn)/2 + π/4 − πn/2) + a₋·cos(√(Vn)/2 + π/4 + πn/2)],    a_± = (3(2 ± √3))^{−1/4}.

   The first term is the series C(n) of Conjecture 2 of the note, cut after ⌊√n/2⌋ terms (of the size e^{√(Vn)}); F₄ is the contribution of q = ±i, of the size n^{−1/2}e^{(√V/2)√n}, with the constants of Corollary 77 of v215. For even n it is (−1)^{n/2}(a₊ + a₋)·cos(√(Vn)/2 + π/4)·e^{√(Vn)/2}/√(2n), for odd n it is (−1)^{(n−1)/2}(a₊ − a₋)·sin(√(Vn)/2 + π/4)·e^{√(Vn)/2}/√(2n).
2. **Corollary 82 (§6).** (a) (proved, given Theorem 231) c(n) = C_{J(n)}(n) + O(n^{−1/2}e^{(√V/2)√n}), and the exponent cannot be lowered: limsup |c(n) − C_{J(n)}(n)|·√n·e^{−(√V/2)√n} = (a₊ + a₋)/√2 = 1.1333. (b) (proved, given Theorem 231 and Ramanujan's identity) −2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{(√V/2)√n}).
3. **Lemma P268 (the dual factor; proved; §1).** If the Laplace integral of Lemma P238 of v210 is taken along the ray of the direction of τ, the product changes by the factor Π_{k≤0}(1 − e^{−π(û−2πk)/τ}): on the strip between the lines through û = 0 and û = 2π of that direction, Π_{k≤0}(1 − z̃_k)/(e^{iû}; Q)_∞ = (1 − z)^{−1/2}e^{Li₂(z)/(2τ)}·[1 + ∫₀^{∞e^{iφ}} e^{−s/τ}E(û, s)ds], and this function is analytic there, below the real axis too (the zeros of the dual factor cancel the poles of the product).
4. **Lemma P269 (the geometry; proved (computer-assisted); §2).** |f| ≥ 0.3855 on the boundary of G_i (so 𝔟_i is analytic on |ξ| ≤ 0.385); a point p with f(p) = 0.375·e^{iπ/3} and a ray from it on which |f| ≥ 0.37 and 55° ≤ arg f ≤ 68°; a statement K that keeps the paths away from the line where the rotated integral is singular; five inequalities in σ.
5. **Lemma P270 (the Laplace form in the direction of τ; proved (computer-assisted), given Lemmas P268, P269 and v189, v210 to v212; §3).** For 0.4 ≤ σ ≤ 8: g_i(τ) = (2πτ)^{−1/2}e^{τ/8}e^{A₁/τ}·[∫₀^{γe^{iφ}} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ + O(t^{−C}e^{−γ/|τ|})]. The gain is in |τ|, not in ϰ = cos φ/|τ| as in v211 and v212.
6. **Lemma P271 (the bound with factorials in every direction; §4).** |β_j| ≤ K·j!·0.385^{−j} (0.28 in v212), and for 0.4 ≤ σ ≤ 8 the remainder after J terms is at most C·t^{−C}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·max Γ(j + ½)(|τ|/0.385)^j).
7. **Numerics (§7).** Lemma P268 at three points to 10⁻¹⁰; at n = 6400: (c(n) − C₄₀(n))·√n·e^{−√(Vn)/2} = −1.10241 and F₄ gives −1.1002; the difference times √n stays below 0.35 for the n tested, and does not depend on the cut between 20 and 60 terms.
8. **What is not proved.** The form of Conjecture 2 with an error exponentially below e^{(√V/2)√n} (it needs the series of the fourth roots cut as well: v219, Theorem 232; and for p(n) the series P at q = ±i). Other cuts than ⌊√n/2⌋. The rate of the coefficients (0.385 against the numerical 1.015).

---

## 1. The dual factor

**Lemma P268 (proved, given Lemmas P238, P239 of v210).** Let τ = |τ|e^{iφ} with 0 < φ < π/2, z = e^{iû}, z̃_k = e^{−π(û−2πk)/τ}.

(a) Let Im û > 0 and arg(û − 2πk) ≠ φ for all k ∈ ℤ, and K = {k: 0 < arg(û − 2πk) < φ}. Then |z̃_k| < 1 for k ∈ K and

    ∫₀^∞ e^{−s/τ}ρ̂(z, s)ds = ∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂(z, s)ds − Σ_{k∈K} log(1 − z̃_k).

(b) Let D_φ = {û: 0 < Re û < 2π, Im(û·e^{−iφ}) < 0 < Im((û − 2π)·e^{−iφ})}, the part of the strip between the lines L₀ = e^{iφ}ℝ and L₁ = 2π + e^{iφ}ℝ. The function 𝔅_φ(û) = 1 + ∫₀^{∞e^{iφ}} e^{−s/τ}E(û, s)ds is analytic on D_φ, and for û ∈ D_φ, with the principal branches,

    Π_{k≤0}(1 − z̃_k)/(z; Q)_∞ = (1 − z)^{−1/2}·e^{Li₂(z)/(2τ)}·𝔅_φ(û).

(c) If the line û + e^{iφ}ℝ has the distance at least ℓ > 0 from 2πℤ, then |ρ̂(z, re^{iφ})| ≤ c_ℓ and |E(û, re^{iφ})| ≤ c_ℓ·e^{2(c_ℓ r)^{1/2}} for all r ≥ 0, with c_ℓ depending on ℓ only; and |𝔅_φ(û)| ≤ C_ℓ for |τ| ≤ 1.

*Proof.* (a) ρ̂(z, s) = Σ_{n≥1} (π²n²)^{−1}F_n(s), F_n(s) = ½[y(e^{i(û+s/(πn))}) + y(e^{i(û−s/(πn))})], y(w) = w/(1 − w) (v210). F_n is meromorphic in s. The first term has no pole with Im s ≥ 0, since |e^{i(û+s/(πn))}| ≤ e^{−Im û} < 1 there. The second has simple poles at s_{n,k} = πn(û − 2πk), where 1 − e^{i(û−s/(πn))} = (i/(πn))(s − s_{n,k}) + …, so the residue of y is −iπn. The poles in the sector 0 < arg s < φ are those with k ∈ K. On the arcs |s| = r, 0 ≤ arg s ≤ φ, |e^{−s/τ}| ≤ e^{−r·cos φ/|τ|}, and F_n is bounded on arcs whose radii stay away from the |s_{n,k}| (these are separated: |û − 2πk| grows by about 2π per step). Cauchy's theorem for the sector gives ∫₀^∞ e^{−s/τ}F_n ds − ∫₀^{∞e^{iφ}} e^{−s/τ}F_n ds = 2πi·Σ_{k∈K} ½(−iπn)e^{−s_{n,k}/τ} = π²n·Σ_{k∈K} z̃_k^n. Here |z̃_k| = exp(−π|û − 2πk|·cos(arg(û − 2πk) − φ)/|τ|) < 1, and the |z̃_k|, k ∈ K, decrease geometrically. On the ray, the points û ± re^{iφ}/(πn) lie on the line û + e^{iφ}ℝ, which avoids 2πℤ, so |F_n| ≤ C uniformly in n and r (see (c)), and the sum over n with the weights (π²n²)^{−1} may be taken under the integral; Σ_n z̃_k^n/n = −log(1 − z̃_k).

(b) By (c) the integral converges locally uniformly on D_φ (the line û + e^{iφ}ℝ meets no point of 2πℤ for û ∈ D_φ), so 𝔅_φ is analytic there; E along the ray is the convolution exponential of ρ̂ along the ray, so 𝔅_φ = exp(∫₀^{∞e^{iφ}} e^{−s/τ}ρ̂ ds) as in Lemma P239 (b) of v210 (with r ↦ e^{iφ}ρ̂(z, e^{iφ}r) and the real parameter 1/|τ|). For û ∈ D_φ with Im û > 0: arg û ∈ (0, φ), hence arg(û − 2πk) ∈ (0, φ) for all k ≤ 0, and arg(û − 2πk) ∈ (φ, π) for k ≥ 1; so K = {k ≤ 0}, and (a) with Lemma P238 (a) of v210 gives the formula. Its right side is analytic on D_φ (Li₂(e^{iû}) and (1 − e^{iû})^{−1/2} are analytic for 0 < Re û < 2π: 1 − e^{iû} = −2i·sin(û/2)e^{iû/2} is never a negative number there), the left side is meromorphic, and D_φ is convex; so the formula holds on D_φ.

(c) For ζ = ξ + iη with dist(ζ, 2πℤ) ≥ ℓ: |1 − e^{iζ}|² = (1 − e^{−η})² + 4e^{−η}sin²(ξ/2); if |η| ≥ ℓ/2 the first term is at least (1 − e^{−ℓ/2})², otherwise dist(ξ, 2πℤ) ≥ ℓ/2 and the second is at least 4e^{−ℓ/2}sin²(ℓ/4) (for ℓ ≤ 2π). So |y(e^{iζ})| ≤ 1 + 1/|1 − e^{iζ}| ≤ C_ℓ, |ρ̂| ≤ C_ℓ/6 =: c_ℓ, and the bound for E is Lemma P239 (a) of v210. With 2(c_ℓ r)^{1/2} ≤ r/2 + 2c_ℓ and |e^{−s/τ}| = e^{−r/|τ|} on the ray (τ = |τ|e^{iφ}): |𝔅_φ| ≤ 1 + c_ℓe^{2c_ℓ}/(1/|τ| − ½) ≤ 1 + 2c_ℓe^{2c_ℓ} =: C_ℓ for |τ| ≤ 1. ∎ *(Corrected 24 Dec 2026: the proof had 2(c_ℓr)^{1/2} ≤ r + c_ℓ, which gives 1 + c_ℓe^{c_ℓ}/(1/|τ| − 1), not bounded as |τ| → 1, while the statement claims a bound for all |τ| ≤ 1. Found by the Lean formalisation, `n48_fP268_c`.)*

*Remarks.* 1. The poles of 1/(z; Q)_∞ are the points û = −2jτi (j ≥ 0) and their translates by 2π; they lie in D_φ for small j, on the half-line from 0 perpendicular to L₀, and z̃₀ = 1 exactly there. 2. The real ray of v210 to v212 and the ray of the direction φ differ by the dual factor, which on the real axis is 1 − O(e^{−π·x̂·ϰ}); this is why the proofs of v211, v212 could ignore it only with gains measured in ϰ. 3. **Literature (S. Garoufalidis, R. Kashaev, *Resurgence of Faddeev's quantum dilogarithm*, arXiv:2008.12465v2; read in full on 14 Dec 2026 from the PDF Mario uploaded; the comparison is in `psi_star/literature/triage-2026-12-14.md`, the dictionary is verified numerically by `psi_star/v228/gk_compare.py`).** **The quotient of part (b) is Faddeev's function**: with β² = iπ/τ and x = β·(i(û − π) + τ)/(2π), formula (53) of the paper gives Φ_β(x) = (z̃₀; p²)_∞/(z; Q)_∞ exactly (derivation; verified to 10⁻¹⁵). Theorem 1.3 of the paper, read at b = 1/β (b² = −iτ/π, whose real part is Im τ/π > 0; the theorem is stated for b² > 0 and continues analytically), is log Φ = Li₂(ze^τ)/(2τ) + ∫₀^{∞e^{iπ/2}} e^{−s/τ}ρ̂⁻(ze^τ, s)ds, with ρ̂⁻ as in v210, Remark 3 to Lemma P238: the formula of part (b) for the ray of direction π/2 with the base point ze^τ in place of z (verified to 10⁻¹⁵); the two forms differ by the explicit factor (1 − z)^{1/2}·exp[(Li₂(ze^τ) − Li₂(z))/(2τ)]. The paper also states that the Laplace integral is the same for all rays in one cone between neighbouring lines of poles (our rays of direction θ lie in the cone of its Theorem 1.3), and computes the jump across a line as the logarithm of one factor of the dual product, which is part (a). **So parts (a) and (b) are known (Theorem 1.3 and the formulas (22), (23) of the paper), up to the base point; they were found here without the paper.** With the base point z, and for real û, part (b) is formula (3.10) of Theorem 3.8 of M. Aljanabi, K. Mondal, *Quantum modularity and resurgence of the q-Pochhammer symbol*, arXiv:2611.36965v1 (27 Nov 2026; read in full on 14 Dec 2026 from the PDF Mario uploaded), at r₂ = 0: the Borel–Laplace sum along their direction π (ours π/2) is log(z; Q)_∞ − log(z̃₀; p²)_∞ (verified to 10⁻¹⁴, part D of `psi_star/v228/gk_compare.py`); their Remark 3.9 turns the ray through a half-plane of directions, which for real û crosses no pole. Complex û, which the lines of descent need, is the case of Garoufalidis–Kashaev. Part (c) on the tilted line is not in the paper as stated: its Theorem 1.2 bounds the Borel transform on a strip around the central ray only (direction π/2 here, the vertical strip in û), with the constant max{2, π²/(3·sin(|Im z| + δ))} and remainders L·M^{2N}·(2N)!·Re τ·|τ|^{2N}; the proof is of the same kind.

*Check* (script, part A). The rotation for one n (n = 1, 2) at τ = 0.5e^{iπ/4}, û = 1 + 0.3i: both sides agree to 10⁻²⁶. The formula of (b) at û = 0.747 − 0.2i (τ = 0.25e^{iπ/3}, |z̃₀| = 0.081), û = 1.3 − 0.15i (τ = 0.3e^{2πi/5}) and û = 1 + 0.3i: the quotient of the two sides is 1 to 6·10⁻¹¹, 2·10⁻¹¹, 2·10⁻¹⁰.

---

## 2. The geometry

Let Y⁽¹⁾_φ = {Ξ ≠ 0: φ ≤ arg Ξ ≤ 90°, Re(e^{−iφ}Ξ) ≤ γ(σ)} and, for φ > θ\*, Y⁽²⁾_φ = {Ξ ≠ 0: θ\* ≤ arg Ξ ≤ φ, Re(e^{−iφ}Ξ) ≤ γ(σ)} (φ = arctan σ; θ\* below), and Z = {u ∈ Ḡ_i: Im û ≥ tan 20°·Re û}.

**Lemma P269 (proved (computer-assisted): part B of the script).**

(a) |f| ≥ 0.3855 on the boundary of G_i, and the winding number of f along it is 2. Hence Lemma P248 of v212 holds with ρ_G = 0.3855, and 𝔟_i is analytic and bounded on |ξ| ≤ R = 0.385.

(b) x_♭ := −π/2 + 0.19 has |f(x_♭)| ≤ 0.3752. The point p := 0.369790446711 + 0.304340200999·i lies in G_i, Ξ\* := f(p) = ρ\*e^{iθ\*} with |ρ\* − 0.375| < 10⁻⁹ and |θ\* − π/3| < 10⁻⁹; Re p̂ > π/3 and arg p̂ = 8.91°.

(c) On the ray Γ_R = {p + re^{iπ/6}: r ≥ 0}: |f| ≥ 0.37 and 55° ≤ arg f ≤ 68°; for r ≥ 14, f = (r²/2)e^{iπ/3}(1 + δ) with |δ| ≤ 0.075.

(d) (K) For u ∈ Z and 0.4 ≤ σ ≤ 8: f(u) ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ.

(e) For 0.4 ≤ σ ≤ 8: (e1) Re(e^{−iφ}f(x_♭)) ≥ γ + 0.016; (e2) ρ\*cos(θ\* − φ) ≥ γ + 0.04; (e3) 0.37·min(cos(55° − φ), cos(68° − φ)) ≥ γ + 0.03; (e4) (π²/3)cos φ ≥ γ + 0.38; (e5) Re(e^{−iφ}f(x)) + π·x̂·cos φ ≥ γ + 0.18 for real x with 0.19 ≤ x̂ ≤ π/3.

*Proof.* (a) The computation C1 of v212 (40 700 points of spacing 2·10⁻⁴, |f′| ≤ 6): the smallest value is 0.3866, so |f| ≥ 0.3860. In Lemma P246 (a) of v211, for |ξ| ≤ 0.385 the points u(±(2ϑξ)^{1/2}) lie in G_i and |(1 − ϑ)ξ| ≤ 0.4, where E_i is analytic and bounded (Lemma P248 (c) of v212). (b) Ball arithmetic at the two points; p was found by Newton's method and then rounded, and Ξ\* is defined as f(p). (c) At the 14 001 points r = k·10⁻³ ≤ 14; on Γ_R, Im û ≥ 0.30, so |f′(u)| = |u + (i/2)log(1 − e^{iû})| ≤ |u| + ½|log(1 − e^{−0.3})| ≤ |u| + 0.676; the values with this Lipschitz bound give |f| ≥ 0.3738 and 59.72° ≤ arg f ≤ 66.52°. For r ≥ 14: f = A₁ + u²/2 − Li₂(e^{iû})/2, u² = r²e^{iπ/3} + 2pre^{iπ/6} + p², |Li₂(e^{iû})| ≤ 1.1·e^{−Im û}; so |δ| ≤ 2|p|/r + (|p|² + V + 0.01)/r² ≤ 0.075. (d) Put D(Ξ, φ) = min over the two sets of max(Re(e^{−iφ}Ξ) − γ, d(Ξ, sector)), where d is the distance from the sector of the set. D > 0 implies Ξ ∉ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ; D is 1-Lipschitz in Ξ and (|Ξ| + 4.3)-Lipschitz in φ (|dγ/dφ| ≤ 4.3 for φ ≤ arctan 8). The script evaluates D(f(u), φ) at the 73 140 points of a grid of spacing 0.004 that covers Z and the 1 067 values φ = arctan 0.4 + k·10⁻³: the values exceed the sum of the two Lipschitz allowances (6·0.004/√2 = 0.0170 in u, at most 0.0027 in φ) by more than 0.01; the smallest value is 0.0502. (e) Grids of spacing 10⁻⁴ in σ (all the functions have derivatives below 1 in σ) and 0.0025 in x̂ (derivative at most 6 + π); the smallest values are 0.0171, 0.0418, 0.0336, 0.3881, 0.1988. ∎

**Elementary facts (proved).** (i) For real x ∈ G_i: f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂)) (Lemma P245 (b) of v211). For x < x₀: 30° ≤ arg f(x) < 45°; for x > x₀: 0 < arg f(x) ≤ 30°. (Proof: (V − Cl₂(π/3 − δ))/δ² = ∫₀¹ (1 − v)·½cot((π/3 − δv)/2)dv increases with δ, from √3/4, and at δ = π/3 − 0.1507 it is below 0.73 because Cl₂(0.1507) ≥ 0.1507·(1 − log 0.1507) > 0.43; so tan arg f = (4/3)·(…) ∈ [1/√3, 0.98). For x > x₀ the same integral with cot((π/3 + δv)/2) ≤ √3. *(0.1508 corrected to 0.1507, 24 Dec 2026, see v212 Lemma P248 (c); the integral is 0.7203 there.)*) (ii) For x < x₀ the derivative of f(x) in the direction of decreasing x is (3/4)|x − x₀| + (i/2)|log(2 sin(x̂/2))|, in the open first quadrant. (iii) For 0 < y ≤ 1: Re(e^{−iθ\*}f(x₀ + iy)) < 0. (Proof: f″(u) = 1 + ½w/(1 − w), w = e^{iû}; at u = x₀ + iy, w = ae^{iπ/3} with a = e^{−y}, and Re(e^{−iπ/3}f″) = ½ + ½a(1 − a/2)/(1 − a + a²) ≥ ½; h(y) = Re(e^{−iθ\*}f(x₀ + iy)) has h(0) = h′(0) = 0 and h″ = −Re(e^{−iθ\*}f″) ≤ −0.49.) (iv) For real x ≤ x_♭ and 0.4 ≤ σ ≤ 8: Re(e^{−iφ}f(x)) ≥ γ + 0.016. (Proof: on (−π/2, x_♭] both parts of f(x) increase as x decreases, and (e1). For x ≤ −π/2: Re f(x) ≥ (3/8)(π/3)² = 0.411 and Im f(x) ≥ 0 by Lemma P187 (a) of v189; for −3π/2 ≤ x ≤ −π/2, Cl₂(x̂) ≤ 0, so Im f ≥ V/2 and Re(e^{−iφ}f) ≥ 0.653·cos(φ − 51°) ≥ 0.55; for x ≤ −3π/2, Re f ≥ 6.5 and 6.5·cos φ ≥ 0.8.)

---

## 3. The Laplace form in the direction of τ

**Lemma P270 (proved (computer-assisted), given Lemmas P268, P269, Lemma P185 of v189 with Lemma P267 (a) of v217, Lemma P184 of v189, and Lemmas P246 of v211, P248 of v212).** There are t₀, C such that for 0 < t ≤ t₀ and 0.4 ≤ σ ≤ 8, with γ = γ(σ):

    g_i(τ) = (2πτ)^{−1/2}·e^{τ/8}·e^{A₁/τ}·[∫₀^{γe^{iφ}} e^{−ξ/τ}·ξ^{−1/2}·𝔟_i(ξ) dξ + ε],        |ε| ≤ C·t^{−C}·e^{−γ/|τ|}.

*Proof.* Write g(u) = Re(e^{−iφ}f(u)), so that |e^{Φ_i(u)/τ}| = |e^{A₁/τ}|·e^{−g(u)/|τ|}.

*1. The curve.* Let Λ_R = u_+([0, Ξ\*]) (the chord from 0 to Ξ\*; |Ξ\*| < 0.3855). By the elementary fact (i) no real point of G_i other than x₀ has f on the ray of the argument θ\*, so Λ_R ∖ {x₀} lies in one open half-plane; it leaves x₀ in the direction 15°, so it is the upper one. In the same way u_−([0, Ξ\*]) ∖ {x₀} lies in the lower half-plane, so the point p (which is u_+(Ξ\*) or u_−(Ξ\*) by Lemma P248 (b) of v212, and has Im p > 0) is the end point of Λ_R. By (iii), Λ_R does not meet the segment from x₀ to x₀ + i, which separates the upper part of G_i; so Re û ≥ π/3 on Λ_R. Let

    ℭ = (−∞, x₀] ∪ Λ_R ∪ Γ_R,

a curve from −∞ to ∞ that does not depend on τ, and ℭ_t = ℭ + it/2. In Lemma P184 of v189 (c = i, u′ = u + iτ/2), g_i(τ) = (2πτ)^{−1/2}e^{τ/8}∫ 𝔦(u′)du′ over the line Im u′ = t/2, 𝔦 = e^{−u′²/(2τ)}e^{iu′/2}/(e^{iû′}; Q)_∞ (v211). 𝔦 is analytic for Im u′ > 0, and for fixed τ it is O(e^{−c|u′|²}) in the sector 0 ≤ arg u′ ≤ 31° (there Re(u′²/τ) ≥ |u′|²cos 83°/|τ|, and the product is bounded for |z| ≤ e^{−t/2}); so the line may be replaced by ℭ_t.

*2. The integrand on ℭ_t.* By Lemma P185 (b) of v189 (in the sector 𝒮_Λ, Lemma P267 (a) of v217): for |z| ≤ 1, z ≠ 1, 𝔦(u′) = e^{Φ_i(u′)/τ}·e^{iu′/2}(1 − z)^{−1/2}·e^{R(z,τ)}, with |R| ≤ C for |z| ≤ e^{−t/2} and |R| ≤ C|τ|/|1 − z| for |z| ≤ 1. As for the bound (★) of v189: for u′ = u + it/2 with u ∈ ℭ,

    |𝔦(u′)| ≤ C·t^{−C}·e^{−Im u/2}·|e^{A₁/τ}|·e^{−g(u)/|τ| + C|Re u|}        (★★)

(on Λ_R ∪ Γ_R, |1 − z| is bounded below and |Φ_i(u + it/2) − Φ_i(u)| ≤ Ct(1 + |u|); on the real part the estimate of v189).

*3. The far parts.* Let x⁻ = x⁻(σ) be the real point of [x_♭, x₀) with g(x⁻) = γ; it exists and is unique because g increases with x₀ − x on (−π/2, x₀) (both parts of f do, and 0 < φ < π/2) and g(x_♭) > γ by (e1). Let Ξ⁺ = (γ/cos(θ\* − φ))·e^{iθ\*}, the point of the chord [0, Ξ\*] with Re(e^{−iφ}Ξ⁺) = γ (it lies on the chord by (e2)), and P⁺ = u_+(Ξ⁺) ∈ Λ_R. On ℭ to the left of x⁻: g ≥ γ (fact (iv) and the monotonicity). On Λ_R between P⁺ and p: g = |f|cos(θ\* − φ) ≥ γ. On Γ_R: g ≥ 0.37·min(cos(55° − φ), cos(68° − φ)) ≥ γ by (c) and (e3), and g ≥ c·r² for r ≥ 14. With (★★) these parts of ∫_{ℭ_t} 𝔦 are at most C·t^{−C}·|e^{A₁/τ}|·e^{−γ/|τ|}.

*4. The near part and the model.* Let N = [x⁻, x₀] ∪ Λ_R[x₀, P⁺] and 𝔐(u) = e^{Φ_i(u)/τ}·e^{iu/2}(1 − e^{iû})^{−1/2}·𝔅_φ(û). By Lemma P268 (b), 𝔐 is analytic on the convex set G_i ∩ {û ∈ D_φ}, and 𝔦 = 𝔐/Π_{k≤0}(1 − z̃_k) for Im û > 0 there. On N + it/2: 0 < arg û′ < 20° ≤ φ − 1.8° (on the real part Re û ≥ 0.19 and t is small; on Λ_R by 5. below), so û′ ∈ D_φ, and |z̃₀| = exp(−π·Re(û′e^{−iφ})/|τ|) with Re(û′e^{−iφ}) ≥ Re(ûe^{−iφ}) ≥ 0.19·cos 83° > 0, |z̃_k| ≤ |z̃₀|e^{−2π²|k|cos φ/|τ|}. So |𝔦 − 𝔐| = |𝔦|·|1 − Π(1 − z̃_k)| ≤ C|𝔦||z̃₀|, and by (★★) this is at most C·t^{−C}|e^{A₁/τ}|·exp(−[g(u) + π·Re(ûe^{−iφ})]/|τ|). On [x⁻, x₀]: g(x) + π·x̂·cos φ ≥ γ by (e5). On Λ_R: g ≥ 0 and π·Re(ûe^{−iφ}) ≥ π·(π/3)·cos φ ≥ γ by (e4). So ∫_{N+it/2} 𝔦 = ∫_{N+it/2} 𝔐 + O(t^{−C}|e^{A₁/τ}|e^{−γ/|τ|}).

*5. The polygon.* Let v = γe^{iφ}, w = f(x⁻). Both |w| ≤ |f(x_♭)| ≤ 0.3752 and |Ξ⁺| ≤ ρ\* are below 0.3855, and so is |v|. Let 𝔓 be the path: from x⁻ + it/2 to x⁻; u_−([w, v]); u_−([v, 0]); u_+([0, v]); u_+([v, Ξ⁺]); from P⁺ to P⁺ + it/2. The segments [w, v] and [v, Ξ⁺] lie on the line Re(e^{−iφ}Ξ) = γ. We show that every point u of 𝔓 and of N has ℓ(u) := −Im(ûe^{−iφ}) = Re û·sin φ − Im û·cos φ ≥ ℓ₀ := 0.004, and Re û ≥ 0.15 (the points lie in G_i). If Im û ≤ 0, then ℓ ≥ 0.15·sin φ ≥ 0.05. Let Im û > 0. If f(u) ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ, then u ∉ Z by (K), so arg û < 20° and ℓ = |û|sin(φ − arg û) ≥ 0.15·sin 1.8°. Now f(u) ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ on: the two lifts of [0, v] (argument φ, Re(e^{−iφ}Ξ) ≤ γ); Λ_R[x₀, P⁺] and u_+([v, Ξ⁺]) (arguments between φ and θ\*, Re(e^{−iφ}Ξ) ≤ γ); and u_−([w, v]) if arg w ≥ φ (arguments between φ and arg w < 45°). If arg w < φ, the lift u_−([w, v]) lies in Im u ≤ 0: v − w = λ·ie^{iφ} with λ > 0, so the segment leaves w in the direction φ + 90°, to the left of the curve x ↦ f(x) traversed with decreasing x, whose direction at w lies in (0°, 90°) by (ii); f is conformal, so the lift leaves x⁻ into the lower half-plane; and it cannot return to the real axis, because [w, v] meets the image of the left real axis only at w (g(x) = γ only at x⁻), and u_− takes no real values to the right of x₀. The points of N + it/2 and the two vertical pieces change ℓ by O(t).

So N + it/2 and 𝔓 lie in the convex set G_i ∩ D_φ, where 𝔐 is analytic, and ∫_{N+it/2} 𝔐 = ∫_𝔓 𝔐. On 𝔓, by Lemma P268 (c) with ℓ = ℓ₀/2 (the distance from 2π + e^{iφ}ℝ is at least 0.4 on G_i): |𝔅_φ| ≤ C and |E(û, re^{iφ})| ≤ c·e^{2(cr)^{1/2}}.

*6. The pieces of 𝔓.* On the two lifted segments of the line Re(e^{−iφ}Ξ) = γ and on the two vertical pieces: |𝔐| ≤ C|e^{A₁/τ}|e^{−γ/|τ|}. On the lifts of [0, v]: 𝗌 = ±(2ξ)^{1/2}, ξ = re^{iφ}, 0 ≤ r ≤ γ, and as in the proofs of Lemma P242 of v210 and P246 of v211, with a_i(𝗌) = e^{iu/2}(1 − e^{iû})^{−1/2}u′(𝗌):

    ∫ 𝔐 du = e^{A₁/τ}·[∫₀^{v} e^{−ξ/τ}ξ^{−1/2}ã_i(ξ)dξ + ∫₀^{v}∫₀^{∞e^{iφ}} e^{−(ξ+s)/τ}ξ^{−1/2}ẽ_i(ξ, s) ds dξ],

where both variables run on the ray of the direction φ, so |e^{−(ξ+s)/τ}| = e^{−(|ξ|+|s|)/|τ|}. The part of the double integral with |ξ| + |s| ≤ γ, with ã_i, is ∫₀^{v} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ)dξ (the definition of 𝔟_i in v211, for an argument on the ray; there |s| ≤ γ < 0.4, where E is the analytic function of Lemma P248 (c) of v212). The part with |ξ| + |s| > γ is at most C∫₀^γ r^{−1/2}∫_{γ−r}^∞ e^{−(r+r′)/|τ|}e^{r′+c}dr′dr ≤ C·e^{−γ/|τ|}.

Steps 3 to 6, divided by |e^{A₁/τ}|, give ε. ∎

*Remarks.* 1. In v211 and v212 the same integral was taken along the real ξ; then the end point has the gain σ₁·ϰ = σ₁·cos φ/|τ| only, and the pieces of the real axis the gain (3/8)δ²·ϰ. For the circle method at the height of the fourth roots a gain κ₀ϰ would have to satisfy κ₀ ≥ Vσ/2 − (V/16)(1 + σ²), which is 0.95 at σ = 4; the point u = −π/2 limits that method to 0.65. 2. The left end x⁻ depends on σ, and the lift from it runs below the real axis for larger σ, where the product has poles; only the model 𝔐 is moved there (as in v211), and Lemma P268 says that 𝔐 is the product times the dual factor.

---

## 4. The bound with factorials

**Lemma P271 (proved, given Lemma P270, Lemma P247 (a) of v211 and Theorem 226 of v213).**

(a) |β_j| ≤ K·j!·R^{−j} for all j ≥ 0, R = 0.385.

(b) For 0 < t ≤ t₀, 0.4 ≤ σ ≤ 8 and every J ≥ 1:

    |g_i(τ) − (2/√3)^{1/2}·e^{A₁/τ}·Σ_{j<J} β_jτ^j| ≤ C·t^{−C}·|e^{A₁/τ}|·(e^{−γ/|τ|} + J·𝔐_J),        𝔐_J = max{Γ(j + ½)·(|τ|/R)^j: min(J, 0.9γ/|τ|) ≤ j ≤ J}.

*Proof.* (a) 𝔟_i = Σ_j 𝔟_{i,j}ξ^j is analytic and bounded on |ξ| ≤ R (Lemma P269 (a)), so |𝔟_{i,j}| ≤ K_bR^{−j}; (2/√3)^{1/2}Σ_j b_jτ^j = (2π)^{−1/2}e^{τ/8}Σ_j 𝔟_{i,j}Γ(j + ½)τ^j as formal series (Lemma P247 (a) of v211), and b_j = β_j (Theorem 226 of v213); the factor e^{τ/8} as in Lemma P243 (a) of v210. (b) The proof of Lemma P243 (b) of v210 on the ray: ∫₀^{v} e^{−ξ/τ}ξ^{j−1/2}dξ = Γ(j + ½)τ^{j+1/2} − ∫_{v}^{∞e^{iφ}} e^{−ξ/τ}ξ^{j−1/2}dξ, and on the ray |e^{−ξ/τ}| = e^{−|ξ|/|τ|}. So the estimates there hold with 1/|τ| in the place of ϰ, γ in the place of σ₁ and R in the place of ρ; the constants 1/(1 − γ/R) ≤ 7.6 and γ^{−1/2} ≤ 7.1 are bounded. ∎

---

## 5. The coefficients of θ₄·𝒪

**Theorem 231 (proved, given Lemma P271, Lemma P250 of v212, Lemma P267 and Corollary 81 of v217, Theorem 227 of v215 with Lemma P266 of v217, and Lemmas P198, P199 of v192).** The statement of §0, item 1.

*Proof.* Let t = t_n = √V/(4√n), so that nt = V/(16t) = √(Vn)/4 and e^{V/(8t)} = e^{(√V/2)√n}. J = ⌊κ_J/t⌋ with κ_J = √V/8 = 0.12593. An exponent x means a bound C·t^{−C}·e^{x/t} for an integrand including |e^{nτ}|; the limit is V/8 = 0.12687. By Cauchy's formula on |q| = e^{−t}, c(n) is the sum of the integrals over the sector of the width Λ = √224 at q = −1, the two sectors of the width λ = √15 at q = ±i, and the rest.

*The rest.* Corollary 81 of v217: x = V/16 + π²/180 = 0.11827.

*The sector at q = −1.* q = −e^{−τ}, |σ| ≤ Λ, and the part is (−1)ⁿ(1/2πi)∫ θ₃(e^{−τ})𝒪(−e^{−τ})e^{nτ}dτ. As in v192, 𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)·conj g_i(τ̄), and the second term gives the complex conjugate of the first; so the part is (−1)ⁿ·2·Re of 𝔍 := (1/2πi)∫_{−Λ ≤ σ ≤ Λ} θ₃(e^{−τ})·½(1 + i)·g_i(τ)e^{nτ}dτ. |e^{A₁/τ}| = e^{a(σ)/t} with a(σ) = Vσ/(2(1 + σ²)); θ₃(e^{−τ}) = (π/τ)^{1/2}(1 + ϑ), |ϑ| ≤ 3e^{−π²ϰ} (Lemma P198 of v192).
- −Λ ≤ σ ≤ 0: |g_i| ≤ C·t^{−C}e^{0.035/t} (Lemma P267 (b) of v217): x = V/16 + 0.035 = 0.09843.
- 8 ≤ σ ≤ Λ: |g_i| ≤ C|e^{A₁/τ}| (Lemma P267 (b)), and a decreases: x = V/16 + a(8) = 0.12589.
- 0 ≤ σ ≤ 8: let S(τ) = (2/√3)^{1/2}e^{A₁/τ}Σ_{j<J} β_jτ^j. Here |τ| ≤ √65·t and J|τ|/(eR) ≤ κ_J√65/(eR) = 0.9701 < 1, so by Lemma P271 (a) Σ_{j<J} |β_j||τ|^j ≤ C·J^{3/2}.
  - 0.4 ≤ σ ≤ 8, Lemma P271 (b). The term e^{−γ/|τ|}: x = V/16 + a(σ) − γ/m ≤ V/8 − 0.02/m ≤ 0.12445. The term with 𝔐_J: the maximum is at an end (logarithmic convexity in j). At j = 0.9γ/|τ|: Γ(j + ½)(|τ|/R)^j ≤ C·exp(−(γ/|τ|)·0.9(1 + ln(R/(0.9γ)))) ≤ C·e^{−γ/|τ|}, because 0.9(1 + ln(R/(0.9γ))) ≥ 1.12 for γ ≤ 0.334. At j = J: at most C·(J|τ|/(eR))^J ≤ C·(κ_Jm/(eR))^{κ_J/t−1}: x = V/16 + a(σ) + κ_J(ln(κ_Jm/R) − 1) ≤ 0.12217 (part D; the largest value is at σ = 8).
  - 0 ≤ σ ≤ 0.4, Lemma P250 of v212 (the bound of Lemma P247 (b) of v211 with ρ_i = 0.28, σ₁ = 0.2, κ₀ = 0.157): the term e^{−κ₀ϰ}: x = V/16 + a(σ) − κ₀/(1 + σ²) ≤ 0.10318; the term with 𝔐_J(ϰ): 0.9σ₁ϰ ≥ J for σ ≤ 0.4, so only j = J occurs: x = V/16 + a(σ) + κ_J(ln(κ_J(1 + σ²)/ρ_i) − 1) ≤ 0.03066.
  - The factor ϑ, with |g_i| ≤ C|e^{A₁/τ}|: x ≤ V/16 + max (a(σ) − π²/(1 + σ²)) < V/16.
  - What remains is (1/2πi)∫_{0≤σ≤8} (π/τ)^{1/2}·½(1 + i)·S(τ)e^{nτ}dτ = ½(1 + i)√π(2/√3)^{1/2}Σ_{j<J} β_j·(1/2πi)∫ e^{A₁/τ+nτ}τ^{j−1/2}dτ. Complete the segment to a contour H of Lemma P199 (a) of v192: before it, the ray Im τ = −t from −∞ − it to −it and the arc |τ| = t from −it to t; after it, the arc |τ| = r₁ := √65·t from t(1 + 8i) to ir₁ and the ray Im τ = r₁ from ir₁ to −∞ + ir₁. On the lower ray and arc: Re(A₁/τ) = V·Im τ/(2|τ|²) ≤ 0; on the arc |τ| = t and Re(nτ) ≤ nt; on the ray ∫ e^{nx}(|x| + t)^{j}dx ≤ e^{nt}·j!/n^{j+1}, and |β_j|·j!/n^{j} ≤ K(j²/(e²Rn))^j·C ≤ C. So x = V/16. On the upper arc |τ| = r₁, and n·r₁cos θ + V·sin θ/(2r₁) decreases in θ from its value at t(1 + 8i) (its derivative is −0.507/t + 0.008/t there, and more negative beyond): x = V/16 + a(8) = 0.12589, with Σ|β_j|r₁^j ≤ CJ^{3/2}. On the upper ray: Re(A₁/τ) ≤ V/(2r₁) = 0.063/t, Re(nτ) = nx ≤ 0, and (|x| + r₁)^j ≤ r₁^je^{j|x|/r₁} with n − J/r₁ ≥ 0.047/t²: x ≤ 0.063. By Lemma P199 (a) the integral over H is 𝔅^{½}_j(A₁, n).

  So 𝔍 = ½(1 + i)√π(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(A₁, n) + O(t^{−C}e^{0.12589/t}), and (−1)ⁿ·2·Re 𝔍 is the first term of the theorem.

*The sector at q = i.* q = ie^{−τ}, |σ| ≤ λ; the part is i^{−n}(1/2πi)∫ θ₄(ie^{−τ})𝒪(ie^{−τ})e^{nτ}dτ. Since i^{k²} is 1 for even k and i for odd k, θ₄(ie^{−τ}) = (1 + i)θ₃(e^{−4τ}) − iθ₃(e^{−τ}) = (π/τ)^{1/2}·(½(1 − i) + ϑ₄) with |ϑ₄| ≤ C·e^{−π²ϰ/4} (Lemma P198). For 0 ≤ σ ≤ λ: 𝒪(ie^{−τ}) = e^{iV/(8τ)}(d⁺₀ + ε₁) + 𝔈, |ε₁| ≤ C|τ|, |𝔈| ≤ C·t^{−C}e^{0.035/(4t)} (Theorem 227 of v215, Theorem 230 (b) of v217), d⁺₀ = i·a₊; for −λ ≤ σ ≤ 0 the same with e^{−iV/(8τ)} and d⁻₀ = a₋.
- 𝔈: x = V/16 + 0.00875. ϑ₄: x ≤ V/16 + max (Vσ/8 − π²/4)/(1 + σ²) < V/16.
- ε₁: |e^{iV/(8τ)+nτ}| = exp((V/(16t))·(1 + σ)²/(1 + σ²)) ≤ exp(V/(8t) − (V/(256t))(1 − σ)²) for 0 ≤ σ ≤ λ, so ∫ |τ|^{−1/2}·C|τ|·|e^{iV/(8τ)+nτ}|·t dσ ≤ C·t^{3/2}·t^{1/2}·e^{V/(8t)} = O(n^{−1}e^{(√V/2)√n}). The same for σ ≤ 0.
- The main term, 0 ≤ σ ≤ λ: ½(1 − i)√π·d⁺₀·(1/2πi)∫ e^{iV/(8τ)+nτ}τ^{−1/2}dτ over the segment from t to t(1 + iλ). Complete it as in Lemma P199 (b) of v192 by the ray Im τ = −t, the segment from t − it to t, and the ray Im τ = λt. Below, Re(iV/(8τ)) ≤ 0: x = V/16. On the upper ray Re(iV/(8τ)) ≤ V/(8λt) and Re(nτ) ≤ nt: x ≤ V/16 + V/(8λ) = 0.09619. So the integral is 𝔅^{½}_0(iV/8, n) up to these. For −λ ≤ σ ≤ 0 in the same way 𝔅^{½}_0(−iV/8, n) with d⁻₀.

So the sector at i gives i^{−n}·½(1 − i)·√π·[d⁺₀𝔅^{½}_0(iV/8, n) + d⁻₀𝔅^{½}_0(−iV/8, n)] + O(n^{−1}e^{(√V/2)√n}). The sector at −i gives the complex conjugate (θ₄·𝒪 has real coefficients). With 𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn) (Lemma P199 (c)) and 2√(±iVn/8) = (1 ± i)·w, w = √(Vn)/2, the sum of the two is

    Re{i^{−n}(1 − i)[i·a₊·cosh((1 + i)w) + a₋·cosh((1 − i)w)]}/√n = e^{w}/(2√n)·Re{√2·e^{−iπ/4−iπn/2}[i·a₊e^{iw} + a₋e^{−iw}]} + O(e^{−w}),

and the real part is √2·[a₊cos(w + π/4 − πn/2) + a₋cos(w + π/4 + πn/2)]: this is F₄(n).

All exponents are at most 0.12589 < V/8 = 0.12687 (part D of the script), so all other terms are O(e^{(√V/2 − 0.003)√n}). ∎

*Remark (the form with I_{j+1/2}).* The note writes C(n) with I_{k+1/2}. For j < J(n) the difference is (2/π)|A₁/n|^{(2j+1)/4}|K_{j+1/2}(2√(A₁n))|, and K_{j+1/2}(x) = (π/(2x))^{1/2}e^{−x}Σ_{k≤j} (j + k)!/(k!(j − k)!(2x)^k) has absolute value at most C|x|^{−1/2}e^{−Re x + 2j²/|x|}; with |x| = 1.4247√n, Re x = √(Vn) and j ≤ √n/2 the exponent is at most −0.65√n, and |β_j||A₁/n|^{j/2} ≤ C. So both forms of the cut series differ by O(e^{−0.6√n}) (**proved**).

---

## 6. Consequences

**Corollary 82 (proved, given Theorem 231; (b) also given the identity (L1) of v192).**

(a) c(n) = C_{J(n)}(n) + O(n^{−1/2}·e^{(√V/2)√n}), where C_J is the series C(n) of Conjecture 2 of the note cut after J terms, J(n) = ⌊√n/2⌋; and limsup_{n→∞} |c(n) − C_{J(n)}(n)|·√n·e^{−(√V/2)√n} = (a₊ + a₋)/√2 = 1.1333.

(b) With V₁(n) the coefficients of v₁ and p(n) those of P (Ramanujan's identity θ₄·𝒪 = v₁(−q) − 2P, **literature**): −2·p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}·e^{(√V/2)√n}).

*Proof.* (a) |F₄(n)| ≤ (a₊ + a₋)e^{w}/√(2n). For even n the bracket is (−1)^{n/2}(a₊ + a₋)cos(w + π/4), and w(n + 2) − w(n) → 0 while w → ∞, so cos(w + π/4) comes arbitrarily close to ±1 along even n. For odd n the amplitude is |a₊ − a₋| < a₊ + a₋. (b) c(n) = (−1)ⁿV₁(n) − 2p(n). ∎

What this says about Conjecture 2: the first statement there, c(n) = C(n) + (−1)ⁿV₁(n) + O(e^{c′√n}) with c′ < √V/2, is now known in the weaker form c(n) = C_{J(n)}(n) + F₄(n) + O(n^{−1}e^{(√V/2)√n}); by the theorem of Folsom, Males, Rolen and Storzer on V₁(n) (**literature**; compared in v219, Corollary 83: (−1)ⁿ times its main term is F₄(n) identically) and by the numbers of v192, F₄(n) is the main term of (−1)ⁿV₁(n). An error below e^{(√V/2)√n} needs the two series at q = ±i cut in the same way, and for p(n) the series P at q = ±i.

---

## 7. Numerics and remarks

| quantity | value | where |
|---|---|---|
| Lemma P268 (b), three points | quotient − 1: 6·10⁻¹¹, 2·10⁻¹¹, 2·10⁻¹⁰ | part A |
| min \|f\| on the boundary of G_i | 0.3866 (certified: ≥ 0.3860) | B1 |
| f(x_♭) | 0.275545 + 0.254654·i (modulus 0.37520, argument 42.74°) | B2 |
| Γ_R, r ≤ 14 | \|f\| ≥ 0.3738, arg f ∈ [59.72°, 66.52°] | B3 |
| K: smallest lower bound of the distance, needed | 0.0502, 0.0192 | B4 |
| the five inequalities (e) | margins 0.0171, 0.0418, 0.0336, 0.3881, 0.1988 | B5 |
| largest γ | 0.3330 at σ = 1.834 | B5 |
| \|g_ie^{−A₁/τ}(2/√3)^{−1/2} − Σ_{j<J} β_jτ^j\| at \|τ\| = 0.07, σ = 0.5, 1, 2, 4, 8 | between 0.99 and 2.1 times the next term for J = 4, 8, 12 | part C |
| n = 1600, J = 20: (c − C_J)·√n·e^{−√(Vn)/2}, F₄ in the same unit | −0.555167, −0.557131 | part C |
| n = 6400, J = 40 | −1.10241, −1.1002 | part C |
| n = 6401, J = 40 | 0.087932, 0.0875707 | part C |
| largest \|c − C_J − F₄\|·n·e^{−√(Vn)/2}, 14 values of n from 400 to 6403 | 0.346 | part C |
| n = 6400, the same for J = 20, 30, 40, 50, 60 | −0.1769 each | part C |
| the exponents of Theorem 231 | largest 0.12589, limit 0.12687 | part D |

1. **Where the margin is small.** The arc 8 ≤ σ ≤ √224 at q = −1, where only the size of the leading exponential is used: V/16 + a(8) = 0.12589 against V/8 = 0.12687. The cut cannot be used beyond σ = 8 with J = ⌊√n/2⌋ (κ_J·m/(eR) = 0.970 at σ = 8), and the expansion is not needed beyond 7.87, where a(σ) = V/16.

2. **The next term at q = ±i (verified).** (c(n) − C_J(n) − F₄(n))·n·e^{−√(Vn)/2} is −0.1769 at n = 6400 for every cut between 20 and 60: it is the term with d^±_1 of Theorem 227 of v215 and the next term of 𝔅; not evaluated.

3. **What did not work, or was not enough.**

| what was tried | test and outcome | what it means |
|---|---|---|
| Lemma P250 of v212 (the integral along the real ξ) for all σ | its gain κ₀ϰ would have to be at least Vσ/2 − (V/16)(1 + σ²), which is 0.95 at σ = 4; κ₀ = 0.157 there, and the method is limited to 0.65 | it serves for σ ≤ 0.46 only; the ray had to be turned (Lemma P270) |
| the real axis as the path on the right of the saddle | there arg f ≈ 22° to 25°, so a point with Re(e^{−iφ}f) = γ has \|f\| up to 0.463 (at φ = 70°), outside the disc 0.386 | the path on the right leaves the saddle on the chord of the argument 60° and continues on Γ_R, in the upper half-plane, where the product is exact |
| Phragmén–Lindelöf between the rays σ = 0 and σ = Λ for the difference of g_i and its truncated Borel sum | the interpolated indicator is −κ₀·sin(φ_max − φ)/sin φ_max, weaker than −κ₀cos φ | no gain from function theory alone |
| a sector as the superset of the Ξ-values in (K) | the line arg û = 21.8° passes through û = 0.2e^{21.8°i}, where f = 0.38·e^{30.5°i} | the sets Y_φ with the half-plane Re(e^{−iφ}Ξ) ≤ γ are needed, and the left end must lie on that line (x⁻ depends on σ) |
| a fixed real left end x_♭ | then the segment from f(x_♭) to v is not on the line, and the bound for (K) is lost | as above |

4. **For the second instance.** Lemma P268 (a): the residues and their sign; (b): that the dual factor cancels the poles. Lemma P270, step 5 (the case arg w < φ), and that nothing but the paths has to lie in D_φ. The completion of the contour in Theorem 231 (the lower ray, where J/t > n). The formula for θ₄(ie^{−τ}) and the constant ½(1 − i). An own computation of F₄ against c(n).

---

## 8. Open

1. **The error below e^{(√V/2)√n}** in Conjecture 2: Theorem 227 of v215 gives every fixed number of terms at q = ±i; a cut with a bound needs the lemmas of §1 to §4 for the four functions G_c of v215 (done in v219, Theorem 232, with the simpler lemmas of v212 at half the scale: c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})). For p(n): the series P at q = ±i (v220: a bound for P there suffices, and the series gives it term by term; Theorem 233).
2. **Other cuts.** The numbers do not depend on J between 20 and 60 at n = 6400; the proof uses J = ⌊√n/2⌋.
3. **The first conjecture of the note with every c > √V/2**: the same lemmas for 𝒪 itself need, at q = 1, the expansion of g₁ for 1 < |σ| ≤ 8 (v217, §5) and the two cuts in every direction there.
4. **The rate.** R = 0.385 is the radius of the disc of Lemma P248; the numerical rate is V = 1.015 (v214). (v221, Observation M88: numerically, rectangles with the left side at −1.44 to −1.52 have 0.40 to 0.46 on the boundary; the product domain of Lemma P248 (c) of v212 limits the left side to −1.44 unless it is replaced by a condition at each point. Not certified there; v222 certifies the radius 0.48 with the rectangle [−1.54, 0.75] × [−1.4, 1.2] and the condition at each point, Theorem 235.)

---

## Scripts

`psi_star/v218/cut.py` with `run_log.txt` (11 checks, 26 seconds; python-flint, numpy, mpmath; it imports the engine of `psi_star/v214/large_orders.py` for the β_j), `psi_star/v218/README.md`.
