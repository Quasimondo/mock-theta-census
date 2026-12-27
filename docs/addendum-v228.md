# Mock theta search: addendum v228 (the odd-even partitions: the dual factor law at q = −1 proved on the leading exponential: K₊ + i·K₋ is the integral of the Borel-summed integrand over one fixed line through the saddle û = π/3, for every direction of τ from π/12 to π/2; so K₊ has the full series Σβ_jτ^j uniformly up to the imaginary axis, and 𝒪(−q) = ½(1 + i)·𝒪(−p)·(2/√3)^{1/2}e^{iV/(2τ)}(Σβ_jτ^j + O(|τ|^J)) + ½(1 − i)·A₃(p)·K₋; numerically K₊ and K₊ + i·K₋ are the two lateral Borel sums of the series)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v227.md`. Task: the half of Observation M94 of v226 that v227 left open, the dominant combination K₊ (v227 §8 item 1), by the route named there: the poles of its integrand as residues plus an integral over a line.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v228/check_v228.py` with my certificate `cert_v228.py` (python-flint) and the integrands of my check of v227 (`psi_star/v227/num_part.py`); the β_j from my own `recipe_ball` of v214; nothing from `dominant.py`, `lateral.py` or `large_orders.py`). All proofs were read line by line, with the points listed in §7 remark 5; no gap. **Lemma P293**, my own certificate: the reduction to φ = π/12, π/2 (a, b ≥ 0, a + b ≥ 1 at 49 directions); for both directions (i) h″ ≥ 0.1 on |λ| ≤ ½ (one box each), (ii) h itself enclosed from the dilogarithm, with the continuation below the axis, ≥ 0.05·min(λ², |λ|) on ½ ≤ |λ| ≤ 13 (33 + 339 and 29 + 49 boxes), (iii) by convexity h′(13) ≥ h(13) − h(12) = 11.56, 6.10 and −h′(−13) ≥ 5.53, 2.99, (iv) h″ ≥ 0 enclosed on 12 ≤ |λ| ≤ 60 and the lower bound 0.454, 0.217 at |Y| = 3.106; the smallest quotient at φ = 15° is 0.0737 at λ = −1.91, as in remark 1. The saddle π/3, β = (√3/2)e^{iπ/3}, 𝔞(0) = e^{iπ/12} and γ′₀ = (2/√3)^{1/2} (10⁻²⁶). **Lemma P292** and **Lemma P294**, **Theorem 238** (a): the integral over 𝔏 equals K₊ + i·K₋ from the series at five rows of the first table of §7 (|p| up to 0.563) to ≤ 1.2·10⁻¹⁹, and 𝔅_θ := 𝔐/(e^{iu/2}(1 − z)^{−1/2}e^{Φ/τ}) on 𝔏 satisfies max |𝔅_θ − 1|/|τ| = 0.60 to 0.69. Theorem 238 (b), (c): d₁ … d₄ at the nine points of the second table agree with it to the digits printed (for example 0.186, 0.26, 0.669, 2.3 at |τ| = 0.2, |p| = 0.5). **Lemma P295** is classical; its proof was read. **Corollary 93**: (a) the exact relations (4.6·10⁻⁴¹); (b) four rows of the table B5 reproduced (8.45·10⁻³, 2.78·10⁻³, 5.71·10⁻³ at |τ| = 0.2, |p| = 0.1, and so on); (d) the maximum 0.0065189 at σ = 38.92, and the sums 1.379·|p| for o₁ and 1.045 for e₂ at |p| = ½ (the text's bounds 1.38, 1.39 hold). **Observation M95** at |τ| = 0.2, arg τ = 85° by my own Padé–Borel sums from β_j, j < 60 (rays 125°, 135°, 145°, spread 4·10⁻¹¹): (𝔖^{B,135°}₊ − K₊)/K₋ = i to 1.3·10⁻⁸, and the sum along 45° is K₊ (1.3·10⁻⁹ relative to K₋); with 60 coefficients my sums are less accurate than those of the text with 110. No slips of mine in the mathematics; in the script a sum of two Python numbers turned into a complex number and broke a comparison (fixed).

Labels: **proved** (a complete argument is written here or in the addendum named), **proved (computer-assisted)** (the proof uses a computation in ball arithmetic, named), **proved, given …**, **classical**, **numerical**, **derivation**, **heuristic**, **interpretation**.

Notation. As in v227: G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m, q = e^{−τ}, g_{±i}(τ) = G(±i; e^{−τ}), 𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q); τ = |τ|e^{iφ} = t(1 + iσ), Q = e^{−2τ}, p = e^{−π²/τ}; V = Cl₂(π/3); β_j the coefficients of the series at q = −1; e₁, o₁ (e₂, o₂) the parts with even and odd n of G(i; p) (of G(ip; p)), e₁e₂ − o₁o₂ = 1, 𝒪(−p) = e₁ + i·o₁, A₃(p) = e₂ − i·o₂;

    K₊ = e₂(p)·G(i; q) + o₂(p)·G(−i; q),        K₋ = o₁(p)·G(i; q) + e₁(p)·G(−i; q);

û = u + π/2, z = e^{iû}, z̃_k = e^{−π(û−2πk)/τ}, c₀ = (2πτ)^{−1/2}e^{τ/8}, 𝔦(u) = e^{−u²/(2τ)}e^{iu/2}/(z; Q)_∞, 𝔐 = 𝔦·(z̃₀; p²)_∞, H the line Im u = t/2; ρ̂ and E the functions of Lemmas P238, P239 of v210; 𝒰 = {τ: π/12 ≤ arg τ < π/2, 0 < |τ| ≤ 1/2}. New here:

    θ = π/12 (fixed),    𝔏: û = π/3 + λ·e^{iθ}, λ ∈ ℝ (in the direction of increasing λ),    Φ(u) = −u²/2 + Li₂(e^{iû})/2 (continued),
    S^θ the open strip between the lines e^{iθ}ℝ and 2π + e^{iθ}ℝ of the û-plane;  𝔏 ⊂ S^θ, at the distance ℓ = (π/3)·sin θ = 0.271 from 0.

C denotes absolute constants, C_J constants that depend on J only.

---

## 0. Summary

1. **Theorem 238 (the dominant combination; proved (computer-assisted), given Lemmas P238, P239 of v210, Lemma P184 of v189, Theorem 237 of v227; the identification of the coefficients also given Lemma P267 (b) of v217; §5).** For τ ∈ 𝒰:

       (a)  K₊ + i·K₋ = c₀·∫_𝔏 𝔐(u) du,    and on 𝔏:  𝔐(u) = e^{iu/2}·(1 − z)^{−1/2}·𝔅_θ(û)·e^{Φ(u)/τ},    |𝔅_θ − 1| ≤ C|τ|;
       (b)  K₊ + i·K₋ = (2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε),    |ε| ≤ C_J·|τ|^J,    for every J ≥ 1;
       (c)  K₊ = (2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′),    |ε′| ≤ C_J·|τ|^J.

   The constants do not depend on the distance of τ from the imaginary axis, hence not on p. The line 𝔏 does not depend on τ; it is a line of descent for the phase Φ/τ for every π/12 ≤ φ ≤ π/2 (Lemma P293: two certificates in one variable, ball arithmetic). 𝔅_θ is the Borel sum of the q-Pochhammer correction along the ray of the direction θ, not of the direction of τ as in v218 and v227; that is what makes the product formula hold on a line that is a line of descent at the saddle π/3.
2. **Corollary 93 (the dual factor law at q = −1; proved, given Theorem 238 and Theorem 237; §6).** For τ ∈ 𝒰 and every J ≥ 1, with one and the same ε′:

       G(i; q) = e₁(p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′) − o₂(p)·K₋,
       G(−i; q) = −o₁(p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′) + e₂(p)·K₋,
       𝒪(−q) = ½(1 + i)·𝒪(−p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′) + ½(1 − i)·A₃(p)·K₋,

   |ε′| ≤ C_J|τ|^J, K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + O(|τ|)). (Also: |G(−i; e^{−τ})| ≤ C·e^{0.00652/t} on 𝒰 with |p| ≤ ½, the true order of the small half.) So when τ → 0 with |p| ≤ p₀ < 1 (on horocycles at q = −1), 𝒪(−q)·e^{−iV/(2τ)} − ½(1 + i)(2/√3)^{1/2}·𝒪(−p)·Σ_{j<J} β_jτ^j = O(|τ|^J): **the expansion of 𝒪 at q = −1 is multiplied by 𝒪(−p), the function itself at the dual nome**, to all orders in τ and in p. This is the statement of v48 §7 (measured in round 5 of the stress test), Observation M93 of v226 in the sense of asymptotic series, and the answer to question 3 of the note at q = −1 for the leading exponential. The second exponential carries A₃(p), to the leading order in τ. Below the real axis the roles are exchanged (complex conjugation).
3. **Observation M95 (the two lateral Borel sums; numerical: `lateral.py`, 6 points; §7).** The Borel transform of the series S₊ is singular at ξ = iV. Its Borel sum along rays below that direction is K₊ (v226). Along rays above it (125°, 135°, 145°) the sum is K₊ + i·K₋, the integral of Theorem 238: at |τ| = 0.15 to 0.3, arg τ = 80° to 87°, |p| up to 0.18, the quotient (sum − K₊)/K₋ is i to 10⁻¹² … 10⁻¹⁷. So the Stokes multiplier of S₊ is i, and the jump is i times the function K₋ that v227 treats.
4. **What is proved of Observations M93, M94 now, and what is not.** Proved: K₊ and K₊ + i·K₋ have the series S₊ and K₋ has the leading term of S₋ as asymptotic expansions, uniformly in p; hence the dual factor law. Not proved: that K₊ (or K₊ + i·K₋) is exactly a Borel sum of S₊ (M94, M95); the further coefficients of K₋. Bounds C_J ≤ C·J²·Γ(J + ½)·0.362^{−J} and an error e^{−0.362/|τ|} near the imaginary axis are proved in v229; the accuracy "up to the smallest term" of M93 would need the radius V in place of 0.362.
5. **How the obstacle of v227 went away.** v227 (§7 remark 2) found that the integrand of K₊ has poles at the spacing 2|τ| next to its saddle, and that the direction of τ is not a direction of descent there. Both belong to two choices that were not forced: (i) K₊ + i·K₋ = c₀∫𝔐 has no such poles (they are the zeros of 1 − z̃₀), and it differs from K₊ by the recessive function, which is known; (ii) the line and the Borel ray need not have the direction of τ. No residues were needed.

---

## 1. The dual factor with a ray in another direction

**Lemma P292 (proved, given Lemmas P238, P239 of v210; the proof is that of Lemma P268 of v218 and Lemma P289 of v227 with the ray turned).** Let τ = |τ|e^{iφ}, 0 < θ ≤ φ < π/2 (in this lemma θ is any such number), a = cos(φ − θ)/|τ|.

(a) Let Im û > 0, arg(û − 2πk) ≠ θ for all k ∈ ℤ, K_θ = {k: 0 < arg(û − 2πk) < θ}. Then |z̃_k| < 1 for k ∈ K_θ and

    ∫₀^∞ e^{−s/τ}ρ̂(z, s)ds = ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂(z, s)ds − Σ_{k∈K_θ} log(1 − z̃_k).

(b) The function 𝔅_θ(û) = 1 + ∫₀^{∞e^{iθ}} e^{−s/τ}E(û, s)ds is analytic on S^θ. With the analytic continuations of Li₂(e^{iû}) and (1 − e^{iû})^{−1/2} from the real interval (0, 2π) to S^θ (for Im û ≥ 0 the principal values; for Im û < 0: Li₂(e^{iû}) = −Li₂(e^{−iû}) − π²/6 + (û − π)²/2, (1 − z)^{−1/2} = e^{−i(û−π)/2}(1 − e^{−iû})^{−1/2}):

    (z̃₀; p²)_∞/(z; Q)_∞ = (1 − z)^{−1/2}·e^{Li₂(z)/(2τ)}·𝔅_θ(û),    so    𝔐(u) = e^{iu/2}·(1 − z)^{−1/2}·𝔅_θ(û)·e^{Φ(u)/τ}        (û ∈ S^θ).

(c) If the line û + e^{iθ}ℝ has the distance at least ℓ > 0 from 2πℤ, then |E(û, re^{iθ})| ≤ c_ℓ·e^{2(c_ℓr)^{1/2}} for r ≥ 0 (c_ℓ as in Lemma P268 (c)), and |𝔅_θ(û) − 1| ≤ (2c_ℓ/a)·e^{2c_ℓ/a}.

(d) Let E(û, s) = Σ_{k≥0} E_k(û)s^k be the expansion at s = 0; the E_k are analytic for |û − π/3| < 0.54. For û on the line π/3 + e^{iθ}ℝ with |û − π/3| ≤ 1/2, a ≥ a₀ > 0 and every K ≥ 1:

    𝔅_θ(û) = 1 + Σ_{k=1}^{K−1} (k − 1)!·E_{k−1}(û)·τ^k + R_K,    |R_K| ≤ C(K, a₀, θ)·a^{−K}.

*Proof.* (a) As Lemma P268 (a), with the sector 0 ≤ arg s ≤ θ. The poles of F_n in the sector are s_{n,k} = πn(û − 2πk), k ∈ K_θ, with the same residues. On the arcs, arg s − φ ∈ [−φ, θ − φ] ⊂ [−φ, 0], so |e^{−s/τ}| ≤ e^{−r·cos φ/|τ|}. For k ∈ K_θ: arg(û − 2πk) ∈ (0, θ) ⊂ (0, φ], so |arg(û − 2πk) − φ| < π/2 and |z̃_k| = exp(−π|û − 2πk|·cos(arg(û − 2πk) − φ)/|τ|) < 1. On the ray, the points û ± re^{iθ}/(πn) lie on the line û + e^{iθ}ℝ, which avoids 2πℤ; so the F_n are bounded uniformly in n and r, and the sum over n may be taken under the integral.

(c) The bound for ρ̂ and E on the ray is that of Lemma P268 (c) (its proof uses only that the points û ± re^{iθ}/(πn) keep the distance ℓ from 2πℤ). |e^{−s/τ}| = e^{−ar} on the ray, and 2(c_ℓr)^{1/2} ≤ ar/2 + 2c_ℓ/a, so |𝔅_θ − 1| ≤ c_ℓe^{2c_ℓ/a}∫₀^∞ e^{−ar/2}dr.

(b) For û ∈ S^θ the line û + e^{iθ}ℝ has a positive distance from 2πℤ, locally uniformly, so by (c) the integral converges locally uniformly and 𝔅_θ is analytic. The function r ↦ ρ_θ(r) = e^{iθ}ρ̂(z, re^{iθ}) is bounded on r ≥ 0, ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ ds is its Laplace transform at ξ = e^{iθ}/τ, Re ξ = a > 0, and its k-fold convolution is e^{iθ}ρ̂^{∗k}(û, re^{iθ}) (the convolution of v210 along the segment). As in Lemma P239 (b) of v210, exp(∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ds) = 𝔅_θ(û). For û ∈ S^θ with 0 < Re û < 2π and Im û > 0: arg(û − 2πk) ∈ (0, θ) for k ≤ 0 and ∈ (θ, π) for k ≥ 1, so K_θ = {k ≤ 0}; (a) and Lemma P238 (a) give the formula there, with Π_{k≤0}(1 − z̃_k) = (z̃₀; p²)_∞. Both sides are analytic on S^θ: the left side is meromorphic with poles only at 2πk − 2jτ·i, k ≥ 1, j ≥ 0 (Lemma P289 (a) of v227), which lie on or to the right of the line 2π + e^{iθ}ℝ (their directions from 2πk are −i·e^{iφ} and 0, and −π/2 < φ − π/2 ≤ 0 < θ); the right side because S^θ is simply connected and contains no point of 2πℤ. The formulas for the continuations are those of Lemma P289 (b).

(d) E is analytic on Ω ⊃ {|û − π/3| ≤ 1/2, |s| ≤ 1.5} (dist(û, 2πℤ) ≥ π/3 − ½ > 0.54 and 1.5 < 0.54π) and bounded there (Lemmas P238 (b), P239 (a)). By Cauchy's estimates |E(û, s) − Σ_{k<K−1} E_k(û)s^k| ≤ C_K|s|^{K−1} for |s| ≤ 1, and for s = re^{iθ}, r ≥ 1, the same difference is at most c_ℓe^{2(c_ℓr)^{1/2}} + C_Kr^{K−2} by (c). So it is ≤ C_K·r^{K−1}·e^{2(c_ℓr)^{1/2}} on the whole ray. ∫₀^{∞e^{iθ}} e^{−s/τ}s^k ds = k!·τ^{k+1} (Re(e^{iθ}/τ) > 0), and the remainder is at most C_K∫₀^∞ r^{K−1}e^{−ar/2+2c_ℓ/a}dr = C_K·e^{2c_ℓ/a}·(K − 1)!·(2/a)^K. ∎

*Remark.* For θ = φ this is Lemma P268 (b), (c) with Lemma P289 (b). The functions 𝔅_θ for different θ are one analytic function on the union of the strips S^θ, 0 < θ ≤ φ (the quotient of 𝔐 by the other factors); what depends on θ is the region where it is known to be close to 1. **Literature (S. Garoufalidis, R. Kashaev, *Resurgence of Faddeev's quantum dilogarithm*, arXiv:2008.12465v2; read in full on 14 Dec 2026 from the PDF Mario uploaded; the comparison is in `psi_star/literature/triage-2026-12-14.md`, the dictionary is verified numerically by `psi_star/v228/gk_compare.py`).** Parts (a) and (b) are known: the quotient (z̃₀; p²)_∞/(z; Q)_∞ is Faddeev's function Φ_β(x) with β² = iπ/τ, x = β·(i(û − π) + τ)/(2π), and (b) is Theorem 1.3 of the paper at b² = −iτ/π, with its remark that the ray may be turned inside one cone between lines of poles, up to the base point (ze^τ there, z here; see Remark 3 to Lemma P268 of v218; the directions π/2, π/4, π/12 are verified against each other and against the paper's form to 10⁻¹⁴). They were found here without the paper. With the base point z and real û, (b) is formula (3.10) of Theorem 3.8 of M. Aljanabi, K. Mondal, *Quantum modularity and resurgence of the q-Pochhammer symbol*, arXiv:2611.36965v1 (27 Nov 2026; read in full on 14 Dec 2026 from the PDF Mario uploaded) at r₂ = 0, with its Remark 3.9 for the direction of the ray (Remark 3 to Lemma P268 of v218). Parts (c), (d) on tilted lines, uniform along the line, are not in the paper as stated (its Theorem 1.2 is for the central ray); the proofs are of the same kind. **A consequence for §4: 𝔐(u) = e^{−u²/(2τ)}·e^{iu/2}·Φ_β(x(u)), so K₊ + i·K₋ = c₀∫𝔐 is an integral of a Gaussian against one Faddeev function, a state integral** of the pair (2, 1) of v214 §5 (the Gaussian is e^{−2πix²} times an exponential of a linear function of x) (Proposition J of v43 has state integrals of this kind on contours of another direction; the two were not compared).

## 2. The line of descent

At û = π/3 (u_s = −π/6): Φ′ = −u − (i/2)·log(1 − e^{iû}) = 0, Φ(u_s) = −π²/72 + (π²/36 + iV)/2 = iV/2, Φ″(u_s) = −½ − ½·(1 − e^{iπ/3})^{−1} = −¾ − (√3/4)·i. Put

    𝔣(λ) = Φ(u_s) − Φ(u_s + λe^{iθ}),    h_φ(λ) = Re[e^{−iφ}𝔣(λ)] = cos φ·Re 𝔣(λ) + sin φ·Im 𝔣(λ),    so that  |e^{Φ(u)/τ}| = e^{V sin φ/(2|τ|)}·e^{−h_φ(λ)/|τ|}  on 𝔏.

𝔣 does not depend on τ.

**Lemma P293 (𝔏 is a line of descent; proved (computer-assisted): part A of `dominant.py`).** For π/12 ≤ φ ≤ π/2 and all real λ:  h_φ(λ) ≥ 0.05·min(λ², |λ|).

*Proof.* *Reduction to two directions.* For φ between φ_a = π/12 and φ_b = π/2, (cos φ, sin φ) = a·(cos φ_a, sin φ_a) + b·(cos φ_b, sin φ_b) with a = sin(φ_b − φ)/sin(φ_b − φ_a) ≥ 0, b = sin(φ − φ_a)/sin(φ_b − φ_a) ≥ 0 and a + b = cos(φ − ½(φ_a + φ_b))/cos(½(φ_b − φ_a)) ≥ 1. So h_φ = a·h_{φ_a} + b·h_{φ_b}, and the claim for φ_a and φ_b gives it for φ.

*The two directions.* With α = 2θ − φ, Y = λ·sin θ, X = π/3 + λ·cos θ, as in Lemma P290 (a) of v227:

    h_φ″(λ) = −Re[e^{i(2θ−φ)}Φ″] = ¾cos α + [cos α·sinh Y − sin α·sin X] / (4·(cosh Y − cos X)).

For φ = π/12 (α = π/12) and φ = π/2 (α = −π/3) the script shows, with rigorous enclosures on intervals that are bisected until the bound holds:

- (i) h_φ″ ≥ 0.1 on |λ| ≤ 1/2 (20 intervals each; the enclosures are ≥ 0.30, 0.61). With h_φ(0) = h_φ′(0) = 0: h_φ ≥ 0.05·λ² there.
- (ii) h_φ(λ) ≥ 0.05·min(λ², |λ|) on 1/2 ≤ |λ| ≤ 13; here h_φ itself is enclosed, from the dilogarithm in ball arithmetic and the continuation of Lemma P292 (b) for λ < 0 (402 and 122 intervals, the smallest 0.0078).
- (iii) h_φ′(13) ≥ 0.05 and −h_φ′(−13) ≥ 0.05 (the values are 12.0, 5.8 and 6.4, 3.1), from h_φ′ = Re[e^{i(θ−φ)}·(u + (i/2)·log(1 − e^{iû}))].
- (iv) h_φ″ ≥ 0 for |λ| ≥ 12: there |Y| ≥ 12·sin(π/12) = 3.106; for Y > 0 the term with sinh Y is ≥ 0, for Y < 0 it is ≥ −¼cos α·coth(|Y|/2); the term with sin X is ≥ −|sin α|/(4(cosh Y − 1)); so h_φ″ ≥ cos α·(¾ − ¼coth(|Y|/2)) − |sin α|/(4(cosh Y − 1)), which increases with |Y| and is 0.454 and 0.217 at |Y| = 3.106.

For |λ| ≥ 13: h_φ is convex on [12, ∞) and on (−∞, −12], so h_φ(λ) ≥ h_φ(±13) + 0.05·(|λ| − 13) ≥ 0.65 + 0.05·(|λ| − 13) = 0.05·|λ|, by (ii) at |λ| = 13 and (iii). ∎

*Remarks.* 1. h_φ″ is not positive on the whole line: near λ = −(π/3)·cos θ the line passes the branch point û = 0 at the distance 0.271, and h_φ″ falls to about −1.1 (φ = 15°) and −0.8 (φ = 90°). The smallest values of h_φ(λ)/min(λ², |λ|) are 0.074 at φ = 15° (λ = −1.9), 0.20 at 30°, 0.41 at 60°, 0.33 at 90° (numerical, part B2). 2. The margin at φ = 15° is small for a reason: on the lower left 𝔏 passes below the point û = −π/3, where the continued Φ has the value −iV/2 of the second saddle, so that h_φ = V·sin φ = 0.26 at that point; on the line nearby it is smaller (0.14 at λ = −1.9). This is where the term i·K₋ of K₊ + i·K₋ sits. 3. For φ → π/2 the line stays a line of Gaussian descent (h_φ″ → cos α ≥ ½ for λ → +∞ and → ½cos α for λ → −∞), unlike the line of v227.

## 3. The contour

**Lemma P294 (from H to 𝔏; proved, given Lemmas P292, P293 and the proof of Lemma P291 of v227).** For τ ∈ 𝒰, 𝔐 is integrable on 𝔏 and ∫_H 𝔐 du = ∫_𝔏 𝔐 du.

*Proof.* As Lemma P291, with P the crossing point of H and 𝔏, Σ₁ = {P + re^{iϑ}: r ≥ 0, 0 ≤ ϑ ≤ θ}, Σ₂ = {P − re^{iϑ}: r ≥ 0, 0 ≤ ϑ ≤ θ}. The poles of 𝔐 have Re û ≥ 2π and Im û ≤ 0; Σ₁ lies in Im û ≥ t/2 and Σ₂ in Re û ≤ Re P̂ = π/3 + (t/2)·cot θ < 2 (t ≤ ½), so both are free of poles, with the distance > 1 in the case of Σ₂. *Σ₁:* 1/|(z; Q)_∞| and |e^{iu/2}| are bounded; Re(e^{iϑ}/τ) > 0 for 0 ≤ ϑ ≤ θ, so |z̃₀| ≤ |z̃₀(P)| and (z̃₀; p²)_∞ is bounded; Re(e^{2iϑ}/τ) = cos(2ϑ − φ)/|τ| ≥ min(cos φ, cos(φ − π/6))/|τ| > 0 gives the Gaussian decay. *Σ₂:* on the lower half of 𝔏, |𝔐| ≤ C_τe^{−0.05·min(λ², |λ|)/|τ|} by Lemma P292 (b), (c) and Lemma P293 (the amplitude is bounded as in Lemma P289 (c)); on the left half of H, 𝔐 = 𝔑·z̃₀ and the bound in the proof of Lemma P291 for 𝔑 was obtained after discarding the bounded factor 1/|z̃₀|, so |𝔐| ≤ C_τ·exp(−x²cos φ/(4|τ|) + C_τ|x|); the order is at most 2 as there (the bound for 1/(z; Q)_∞ outside discs and the maximum principle in the discs, none of which contains a pole if it meets Σ₂); Phragmén–Lindelöf in the sector of the opening θ = π/12. ∎

## 4. Laplace's method to all orders

**Lemma P295 (classical; proof included).** Let 𝔣, a₀, …, a_{K−1} be analytic on a disc |λ| ≤ δ₁, 𝔣(0) = 𝔣′(0) = 0, 𝔣″(0) = β ≠ 0. There are δ* ∈ (0, δ₁] and numbers γ₀ = a₀(0), γ₁, …, γ_{K−1}, depending on 𝔣 and the a_k only, with the following property. Let 0 < δ ≤ δ*, κ > 0, C₀ > 0, let T be a set of τ with 0 < |τ| ≤ 1 and Re(𝔣(λ)/τ) ≥ κλ²/|τ| for real |λ| ≤ δ, and let 𝒜(λ, τ) be continuous in λ ∈ [−δ, δ] with |𝒜(λ, τ) − Σ_{k<K} a_k(λ)τ^k| ≤ C₀|τ|^K. Then for τ ∈ T

    ∫_{−δ}^{δ} 𝒜(λ, τ)·e^{−𝔣(λ)/τ} dλ = (2πτ/β)^{1/2}·(Σ_{j<K} γ_jτ^j + r),    |r| ≤ C|τ|^K,

with the root of positive real part and C depending on 𝔣, a_k, δ, κ, C₀, K.

*Proof.* Letting λ → 0: Re(β/τ) ≥ 2κ/|τ|. The function 𝗌(λ) = λ·(2𝔣(λ)/λ²)^{1/2} (the root with the value β^{1/2} at 0, a fixed choice) is analytic near 0 with 𝗌′(0) = β^{1/2} ≠ 0 and 𝗌² = 2𝔣; choose δ* so that 𝗌 is injective on |λ| ≤ δ* and its inverse λ(𝗌) is analytic on a disc |𝗌| ≤ ϱ that contains 𝗌({|λ| ≤ δ*}). The part 𝒜 − Σa_kτ^k contributes at most C₀|τ|^K∫e^{−κλ²/|τ|}dλ ≤ C|τ|^{K+1/2}. For each k, with b_k(𝗌) = a_k(λ(𝗌))·λ′(𝗌) and the curve γ = 𝗌([−δ, δ]):

    ∫_{−δ}^{δ} a_k·e^{−𝔣/τ}dλ = ∫_γ b_k(𝗌)·e^{−𝗌²/(2τ)}d𝗌,    b_k(𝗌) = Σ_{m<2M} b_{k,m}𝗌^m + 𝗌^{2M}·r_k(𝗌),    |r_k| ≤ C on |𝗌| ≤ ϱ.

On γ, |e^{−𝗌²/(2τ)}| = e^{−Re(𝔣/τ)} ≤ e^{−κλ²/|τ|}, |𝗌| ≤ C|λ|, |d𝗌| ≤ C·dλ, so the remainder contributes at most C∫|λ|^{2M}e^{−κλ²/|τ|}dλ ≤ C|τ|^{M+1/2}. For a monomial, complete γ by the two rays {r·𝗌(±δ): r ≥ 1}. On them Re(r²𝗌(±δ)²/(2τ)) = r²·Re(𝔣(±δ)/τ) ≥ r²κδ²/|τ|, so the rays contribute at most C·e^{−κδ²/|τ|}. The directions ω with Re(e^{2iω}/τ) > 0 form two opposite open sectors of the opening π/2; for 0 < λ ≤ δ the point 𝗌(λ) stays in one of them (Re(𝗌(λ)²/τ) > 0), the one that contains the direction of β^{1/2} (the limit λ → 0), and 𝗌(−λ) in the opposite one. The integrand 𝗌^m e^{−𝗌²/(2τ)} is entire and decays in closed subsectors of these sectors, so the integral over the completed contour equals the integral over the line β^{1/2}ℝ: 0 for odd m, and for m = 2n

    β^{n+1/2}·∫_ℝ x^{2n}e^{−βx²/(2τ)}dx = (2πτ/β)^{1/2}·β^{1/2}·(2n − 1)!!·τ^n.

With M = K: ∫_{−δ}^{δ} a_k e^{−𝔣/τ}dλ = (2πτ/β)^{1/2}·(Σ_{n<K} β^{1/2}b_{k,2n}(2n − 1)!!·τ^n + O(|τ|^K)). Summing over k with the factors τ^k gives the claim with γ_j = Σ_{k+n=j} β^{1/2}·b_{k,2n}·(2n − 1)!!; b_{0,0} = a₀(0)·λ′(0) = a₀(0)·β^{−1/2}. ∎

## 5. The theorem

**Theorem 238 (the dominant combination at q = −1; proved (computer-assisted), given Lemmas P292 to P295, Lemma P288 of v227 and Theorem 237 of v227; the coefficients in (b), (c) also given Lemma P267 (b) of v217).** For τ ∈ 𝒰:

(a) K₊ + i·K₋ = c₀·∫_𝔏 𝔐 du = c₀·e^{iV/(2τ)}·e^{iθ}·∫_ℝ 𝔞(λ)·𝔅_θ(û(λ))·e^{−𝔣(λ)/τ}dλ, with 𝔞 = e^{iu/2}(1 − z)^{−1/2} on 𝔏, |𝔞| ≤ C and |𝔅_θ − 1| ≤ C|τ| on 𝔏.

(b) For every J ≥ 1: K₊ + i·K₋ = (2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε), |ε| ≤ C_J|τ|^J.

(c) For every J ≥ 1: K₊ = (2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′), |ε′| ≤ C_J|τ|^J.

(d) (the lower directions) For −π/2 < arg τ ≤ −π/12, |τ| ≤ ½: J₋₁(τ) := e₂(p)·G(−i; q) − o₂(p)·G(i; q) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(Σ_{j<J} conj(β_j)·τ^j + O(|τ|^J)).

*Proof.* (a) Lemma P288 (b) of v227, Lemma P294, Lemma P292 (b). On 𝒰, a = cos(φ − θ)/|τ| ≥ cos(5π/12)/|τ| = 0.2588/|τ| ≥ 0.5176 and ℓ = 0.271, so Lemma P292 (c) gives |𝔅_θ − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a} ≤ C|τ|; the bound for 𝔞 is that of Lemma P289 (c) of v227 (it uses only the distance ℓ of the line from 2πℤ).

(b) *Existence of an expansion.* Fix J and δ = δ* of Lemma P295 for the function 𝔣 of §2 and the functions a_k below (δ ≤ ½). By Lemma P293 the part |λ| ≥ δ of the integral in (a) is at most C·∫_{|λ|≥δ} e^{−0.05·min(λ², |λ|)/|τ|}dλ ≤ C_J|τ|^{J+1}. On |λ| ≤ δ, Lemma P292 (d) with a₀ = 0.5176: 𝔅_θ(û(λ)) = Σ_{k<J} B_k(λ)τ^k + O(|τ|^J), B₀ = 1, B_k = (k − 1)!·E_{k−1}(û(λ)), uniformly on 𝒰, and the B_k are analytic for complex |λ| ≤ ½. Lemma P295 with a_k = 𝔞·B_k, 𝒜 = 𝔞·𝔅_θ, T = 𝒰, κ = 0.05 (Lemma P293; λ² ≤ |λ| for |λ| ≤ δ), β = 𝔣″(0) = −Φ″(u_s)e^{2iθ} = (√3/2)·e^{iπ/3}:

    ∫_{−δ}^{δ} 𝔞𝔅_θe^{−𝔣/τ}dλ = (2πτ/β)^{1/2}·(Σ_{j<J} γ_jτ^j + O(|τ|^J)),    γ₀ = 𝔞(0) = e^{−iπ/12}·(1 − e^{iπ/3})^{−1/2} = e^{iπ/12}.

arg(τ/β) = φ − π/3 ∈ [−π/4, π/6], so (2πτ/β)^{1/2} = (2πτ)^{1/2}·β^{−1/2} with principal roots, β^{−1/2} = (2/√3)^{1/2}e^{−iπ/6}. With c₀ = (2πτ)^{−1/2}e^{τ/8} and e^{τ/8} = Σ(τ/8)^k/k!:

    K₊ + i·K₋ = e^{iV/(2τ)}·(Σ_{j<J} γ′_jτ^j + O(|τ|^J)) on 𝒰,    γ′₀ = e^{iθ}·β^{−1/2}·γ₀ = (2/√3)^{1/2},

with numbers γ′_j that do not depend on τ, and with a constant C_J in the O that does not depend on τ ∈ 𝒰.

*The coefficients.* On the ray arg τ = π/6 (σ = 3^{−1/2}, m² = 4/3): K₊ + i·K₋ = g_i + (e₂ − 1)·g_i + o₂·g_{−i} + i·K₋. By Lemma P267 (b) of v217 (with Λ = 1), g_i = e^{iV/(2τ)}(2/√3)^{1/2}(Σ_{j<J} β_jτ^j + O(|τ|^J)) and |g_{−i}(τ)| = |g_i(τ̄)| ≤ C·t^{−C}·e^{0.035/t}; |p| = e^{−3π²/(4t)}, |e₂ − 1| ≤ C|p|⁵, |o₂| ≤ C|p|²; |K₋| ≤ C (Theorem 237 (b)); and |e^{iV/(2τ)}| ≥ 1. So K₊ + i·K₋ = e^{iV/(2τ)}((2/√3)^{1/2}Σ_{j<J} β_jτ^j + O(|τ|^J)) on this ray, and an asymptotic expansion in powers of τ along a ray is unique: γ′_j = (2/√3)^{1/2}β_j.

(c) |K₋/e^{iV/(2τ)}| ≤ C·e^{−V sin φ/|τ|} ≤ C·e^{−V sin(π/12)/|τ|} ≤ C_J|τ|^J (Theorem 237 (b)).

(d) conj K₊(τ̄) = e₂(p)·G(−i; q) − o₂(p)·G(i; q) (e₂ has real, o₂ imaginary coefficients; G(i; e^{−τ̄}) = conj G(−i; e^{−τ})). ∎

## 6. The dual factor law

**Corollary 93 (proved, given Theorem 238, Theorem 237 of v227 and Theorem 31 of v41).** Let τ ∈ 𝒰, J ≥ 1, and ε′ = ε′(τ, J) as in Theorem 238 (c), |ε′| ≤ C_J|τ|^J; 𝔰_J = (2/√3)^{1/2}·e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + ε′) = K₊.

(a) G(i; q) = e₁(p)·𝔰_J − o₂(p)·K₋,    G(−i; q) = −o₁(p)·𝔰_J + e₂(p)·K₋,    𝒪(−q) = ½(1 + i)·𝒪(−p)·𝔰_J + ½(1 − i)·A₃(p)·K₋,
with K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + θ₋), |θ₋| ≤ C|τ|. None of the constants depends on p.

(b) (horocycles) For 0 < p₀ < 1 and τ ∈ 𝒰 with |p| ≤ p₀:

    |𝒪(−e^{−τ})·e^{−iV/(2τ)} − ½(1 + i)·(2/√3)^{1/2}·𝒪(−p)·Σ_{j<J} β_jτ^j| ≤ C(J, p₀)·|τ|^J,

and the same for G(i; q) with e₁(p) and for G(−i; q) with −o₁(p) in place of ½(1 + i)·𝒪(−p).

(c) (the lower directions) For −π/2 < arg τ ≤ −π/12, |τ| ≤ ½: 𝒪(−q) = ½(1 − i)·𝒪(−p)·(2/√3)^{1/2}e^{−iV/(2τ)}(Σ_{j<J} conj(β_j)τ^j + O(|τ|^J)) + ½(1 + i)·A₃(p)·J₁, J₁ = (2/√3)^{1/2}e^{iV/(2τ)}(1 + O(|τ|)).

(d) (the size of the small half) For τ = t(1 + iσ) ∈ 𝒰 with |p| ≤ ½ (that is σ ≥ tan(π/12), |τ| ≤ ½ and (1 + σ²)·t ≤ π²/log 2): |G(−i; e^{−τ})| ≤ C·(|p|·e^{V sin φ/(2|τ|)} + e^{−V sin φ/(2|τ|)}) ≤ C·e^{0.00652/t}. Equivalently |g_i(τ)| ≤ C·e^{0.00652/t} for σ ≤ −tan(π/12) in the same range.

*Proof.* (a) is Corollary 92 (a) of v227 with K₊ = 𝔰_J and Theorem 237 (c). (b) |𝒪(−p)|, |A₃(p)|, |e₁|, |o₁|, |o₂|, |e₂| are bounded on |p| ≤ p₀, and |K₋·e^{−iV/(2τ)}| ≤ C·e^{−V sin(π/12)/|τ|}. (c) 𝒪, 𝒪(−p) and A₃ have real coefficients; conjugate (a) at τ̄; Theorem 237 (d). (d) By (a) with J = 1: |G(−i; q)| ≤ |o₁(p)|·|K₊| + |e₂(p)|·|K₋|, |o₁(p)| ≤ 1.38·|p| and |e₂(p)| ≤ 1.39 for |p| ≤ ½, |K_±| ≤ C·e^{±V sin φ/(2|τ|)}. And |p|·e^{V sin φ/(2|τ|)} = exp((Vσ/2 − π²)/((1 + σ²)t)); the function (Vσ/2 − π²)/(1 + σ²) has its maximum 0.006519 at σ = 38.92. ∎

*Remarks.* 1. For 0 ≤ arg τ ≤ π/12, G(i; q) = (2/√3)^{1/2}e^{iV/(2τ)}(Σ_{j<J} β_jτ^j + O(|τ|^J)) is Lemma P267 (b) of v217, and there e₁(p) − 1 is below every power of τ (|p| ≤ e^{−9/|τ|}); so the statement (b) for G(i; q), with the factor e₁(p), holds for 0 ≤ arg τ < π/2. For 𝒪(−q) it does not hold near the real axis as stated, because there the two exponentials have the same size; (a) is the complete statement. What Corollary 93 adds is the range where p is not small.

2. What "the dual factor is 𝒪 itself" means, proved: when q → −1 along a horocycle, so that the dual nome p stays at a fixed size, the normalised function 𝒪(−q)·e^{−iV/(2τ)}/(½(1 + i)(2/√3)^{1/2}Σβ_jτ^j) tends to 𝒪(−p): the same power series, evaluated at −p = −e^{−π²/τ}.

3. In the formula for G(−i; q) the two terms compete: −o₁(p)𝔰_J has the size |p|·e^{V sin φ/(2|τ|)} and e₂(p)K₋ the size e^{−V sin φ/(2|τ|)}; they are equal on the line σ = π²/V of Corollary 92 (c), (d). Part (d) is the uniform statement that v227 (§6 remark 2, §8 item 4) left as a heuristic: on its small side g_i is at most C·e^{0.0066/t}, against the bound e^{0.035/t} of Lemma P267 (b) of v217, on the range tan(π/12) ≤ |σ| ≤ 3.7·t^{−1/2}; for |σ| < tan(π/12) the older bound stays.

## 7. Numerics, the lateral sums, remarks

`psi_star/v228/dominant.py` (12 checks, 25 seconds): part A is the certificate of Lemma P293, part B numerical. `psi_star/v228/lateral.py` (1 check, 3 minutes): Observation M95.

*The integral over 𝔏 against the series* (B3; trapezoidal rule from the product form of 𝔐, double precision; the series in balls):

| \|τ\| | φ | \|p\| | (K₊ + iK₋)·e^{−iV/(2τ)} from the series | integral/(K₊ + iK₋) − 1 | integral/K₊ − 1 | max \|𝔅_θ − 1\|/\|τ\| on 𝔏 |
|---|---|---|---|---|---|---|
| 0.25 | 15° | 2.8·10⁻¹⁷ | 0.82197 − 0.30677i | 7.7·10⁻¹⁶ | 0.34 | 0.605 |
| 0.15 | 30° | 1.8·10⁻²⁵ | 1.06754 + 0.01122i | 4.2·10⁻¹⁶ | 0.033 | 0.650 |
| 0.20 | 60° | 1.9·10⁻¹¹ | 1.10827 − 0.03326i | 7.9·10⁻¹⁶ | 0.012 | 0.662 |
| 0.35 | 70° | 6.5·10⁻⁵ | 1.18118 − 0.00732i | 2.9·10⁻¹⁶ | 0.060 | 0.649 |
| 0.10 | 85° | 1.8·10⁻⁴ | 1.09111 − 0.00168i | 1.2·10⁻¹⁵ | 4.0·10⁻⁵ | 0.702 |
| 0.20 | 87.33° | 0.100 | 1.11539 + 0.00073i | 5.2·10⁻¹⁵ | 5.9·10⁻³ | 0.719 |
| 0.30 | 89° | 0.563 | 1.14150 + 0.01638i | 1.8·10⁻¹⁴ | 0.031 | 0.734 |
| 0.50 | 89° | 0.709 | 1.17458 + 0.06632i | 2.0·10⁻¹⁴ | 0.11 | 0.715 |

The sixth column is |K₋/K₊|: the integral is K₊ + i·K₋ and not K₊.

*Theorem 238 (c)* (B4; r₊ = K₊/((2/√3)^{1/2}e^{iV/(2τ)}), d_J = |r₊ − Σ_{j<J} β_jτ^j|/|τ|^J; |β₁|, …, |β₄| = 0.136, 0.139, 0.290, 0.869):

| \|τ\| | φ | \|p\| | d₁ | d₂ | d₃ | d₄ |
|---|---|---|---|---|---|---|
| 0.2, 0.1, 0.05 | 60° | 10⁻¹¹ to 10⁻⁴³ | 0.161, 0.150, 0.143 | 0.187, 0.168, 0.153 | 0.414, 0.379, 0.333 | 1.26, 1.22, 1.04 |
| 0.2, 0.1, 0.05 | 87.33°, 88.66°, 89.33° | 0.1 | 0.185, 0.155, 0.144 | 0.254, 0.184, 0.156 | 0.644, 0.453, 0.345 | 2.19, 1.64, 1.10 |
| 0.2, 0.1, 0.05 | 89.20°, 89.60°, 89.80° | 0.5 | 0.187, 0.155, 0.144 | 0.260, 0.184, 0.156 | 0.670, 0.455, 0.345 | 2.30, 1.65, 1.10 |
| 0.2, 0.1 | 89.5°, 89.8° | 0.65, 0.71 | 0.187, 0.155 | 0.261, 0.184 | 0.674, 0.455 | 2.32, 1.66 |

d_J tends to |β_J| at the same rate on the ray and on the horocycles; at |τ| = 0.05 the rows for |p| = 0.1 and 0.5 agree to four digits.

*Corollary 93* (B5; F = 𝒪(−q)/(½(1 + i)(2/√3)^{1/2}e^{iV/(2τ)}Σ_{j<5} β_jτ^j)):

| \|τ\| | \|p\| | \|𝒪(−p) − 1\| | \|F − 𝒪(−p)\| | \|G(i; q)/(…) − e₁(p)\| | \|G(−i; q)/(…) + o₁(p)\| |
|---|---|---|---|---|---|
| 0.2 | 0.1 | 0.099 | 8.5·10⁻³ | 2.8·10⁻³ | 5.7·10⁻³ |
| 0.1 | 0.1 | 0.098 | 9.0·10⁻⁵ | 7.8·10⁻⁵ | 3.1·10⁻⁵ |
| 0.05 | 0.1 | 0.101 | 1.6·10⁻⁶ | 1.5·10⁻⁶ | 1.5·10⁻⁷ |
| 0.2 | 0.5 | 0.449 | 7.6·10⁻³ | 2.5·10⁻³ | 5.1·10⁻³ |
| 0.1 | 0.5 | 0.341 | 8.9·10⁻⁵ | 7.5·10⁻⁵ | 1.5·10⁻⁵ |
| 0.05 | 0.5 | 0.611 | 2.1·10⁻⁶ | 1.4·10⁻⁶ | 7.9·10⁻⁷ |
| 0.2 | 0.65 | 0.583 | 7.3·10⁻³ | 2.4·10⁻³ | 5.2·10⁻³ |
| 0.1 | 0.71 | 0.443 | 7.9·10⁻⁵ | 6.5·10⁻⁵ | 1.5·10⁻⁵ |

The fourth column falls like |β₅|·|τ|⁵ and e^{−V sin φ/|τ|} while 𝒪(−p) is far from 1.

**Observation M95 (the two lateral Borel sums of S₊; numerical: `lateral.py`).** Let 𝔖^{B,ψ}₊(τ) = (2/√3)^{1/2}e^{iV/(2τ)}·τ^{−1}∫₀^{∞e^{iψ}} e^{−ξ/τ}B₊(ξ)dξ, B₊(ξ) = Σβ_jξ^j/j! continued (Padé approximants [40/40], [50/50], [55/55] from the exact β_j, j ≤ 110, as in v226). For ψ = 125°, 135°, 145°:

| \|τ\| | arg τ | \|p\| | \|K₋/K₊\| | spread of the sums | \|𝔖^{B,135°}₊/(K₊ + iK₋) − 1\| | (𝔖^{B,135°}₊ − K₊)/K₋ | \|(𝔖^{B,45°}₊ − K₊)/K₋\| |
|---|---|---|---|---|---|---|---|
| 0.15 | 80° | 1.1·10⁻⁵ | 1.2·10⁻³ | 1.9·10⁻¹⁷ | 8.3·10⁻²⁰ | i − 3·10⁻¹⁷ | 8·10⁻²¹ |
| 0.20 | 80° | 1.9·10⁻⁴ | 6.4·10⁻³ | 5.3·10⁻¹⁵ | 7.4·10⁻¹⁷ | i − 1·10⁻¹⁴ | 7·10⁻¹⁸ |
| 0.20 | 85° | 0.014 | 6.0·10⁻³ | 8.5·10⁻¹⁶ | 1.0·10⁻¹⁷ | i − 6·10⁻¹⁶ | 4·10⁻¹⁷ |
| 0.20 | 87° | 0.076 | 5.9·10⁻³ | 4.2·10⁻¹⁶ | 4.7·10⁻¹⁸ | i + 2·10⁻¹⁶ | 9·10⁻¹⁷ |
| 0.30 | 85° | 0.057 | 0.032 | 1.3·10⁻¹² | 5.8·10⁻¹⁴ | i + 2·10⁻¹² | 1·10⁻¹³ |
| 0.30 | 87° | 0.179 | 0.031 | 7.2·10⁻¹³ | 3.3·10⁻¹⁴ | i + 1·10⁻¹² | 2·10⁻¹³ |

So, numerically: the sum of S₊ along rays on the far side of the singular direction is K₊ + i·K₋, the function that Theorem 238 represents by one line integral; the sum on the near side is K₊ (v226, and the last column); the difference is i·K₋ with K₋ the Borel sum of S₋ (v226). In the language of resurgence: the Stokes multiplier of S₊ across arg ξ = π/2 is i.

*Remarks.*

1. **Why the direction of the ray matters (the point that v227 missed).** The product formula of Lemma P268 turns the integrand into a slowly varying amplitude times e^{Φ/τ} on a strip whose direction is that of the Borel ray. With the ray in the direction of τ the strip is steep near the imaginary axis, and no line in it is a line of descent at û = π/3 (v227 §7 remark 2 (ii), (iii)). The ray may be turned down to any θ ∈ (0, φ] at the cost of the factor cos(φ − θ) in the rate of the Laplace integral, with the same dual product (z̃₀; p²)_∞, because K_θ = {k ≤ 0} on the middle strip for every θ. At û = π/3 the directions of descent are φ/2 − π/3 < ϑ < φ/2 + π/6, and π/12 lies in this interval for all 0 < φ ≤ π/2. One fixed line makes the phase function independent of τ, so the certificate needs two directions only and Laplace's method applies with fixed functions.

2. **K₊ alone.** Its integrand 𝔐/(1 − z̃₀) keeps the poles −2jτ·i. The exact identity K₊ = c₀∫_𝔏 𝔐 du − i·K₋ takes the place of the plan "residues plus a line" of v227 §8: no residues are summed.

3. **The same idea for K₋** would give its expansion to all orders by Lemma P295 if a fixed line through û = 5π/3 served all directions. The mirror image of 𝔏 has the direction π − θ = 165°; a Borel ray there needs cos(φ − 165°) > 0, that is φ > 75°, and Lemma P292 does not cover θ > φ. The line of v227 turns with φ. Other fixed lines through 5π/3 were not examined.

4. **What did not work / was not needed.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the poles −2jτ·i of the integrand of K₊ as residues plus a line in the strip of the direction of τ (the plan of v227 §8) | not carried out: the residues are not small one by one (\|z̃₀\| = \|p\|^{1/3} at the saddle), and the line of the direction φ is not a line of descent for φ > π/3 | replaced by K₊ + i·K₋, which has no such poles, on a line of another direction |
| the line through π/3 in the direction φ/2 − π/12 (steepest at the saddle) | for φ = π/12 the direction is −π/24 < 0; a Borel ray needs 0 < θ | a fixed direction π/12 instead |
| steeper lines, θ = 30° to 50° | smallest h/min(λ², \|λ\|) on the line: 0.07 at (φ, θ) = (45°, 40°), −0.06 at (45°, 50°), −0.07 at (15°, 30°) (exploration, grid) | the lower left part of a steep line runs into the region of the second saddle; small θ is better |
| θ = 5°, 10° | 0.12, 0.10 at φ = 15° (against 0.074 for 15°), 0.28 at φ = 90° for 10° | would also do; π/12 keeps ℓ = 0.271 as in v227 |
| h″ > 0 on the whole line, as in v227 | false: −1.1 near the branch point | the certificate encloses h itself between \|λ\| = ½ and 13 |
| the first tolerance for d_J in the script (1.6·\|β_J\| + 0.05) | d₄ = 2.2 at \|τ\| = 0.2 | d_J → \|β_J\| only as τ → 0; tolerance 3·\|β_J\| |

5. **For the second instance.** Lemma P292: that Lemma P268 (a) to (c) hold with the ray of the direction θ ≤ φ (the arcs, the set K_θ, |z̃_k| < 1, the convolution along the ray with the complex parameter e^{iθ}/τ); (d). Lemma P293: the reduction to two directions (a + b ≥ 1); own enclosures of h_φ on ½ ≤ |λ| ≤ 13 for φ = π/12, where the margin is 0.024·min(λ², |λ|) at λ = −1.9; (iv). Lemma P294: the changes against Lemma P291. Lemma P295: the choice of the root and of the sector; that the γ_j do not depend on τ. Theorem 238 (b): the identification on the ray arg τ = π/6, and that the constant of the remainder is uniform on 𝒰. An own computation of some rows of the tables, and of one row of Observation M95 by another method of summation.

---

## 8. Open

1. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemmas P412–P414, Theorems 338–339, Corollary 159.)* **Exact statements.** Proved via analytic continuation of $I_\pm$ to $\mathbb{C} \setminus i\mathbb{R}_{\le 0}$, uniform Gevrey-1 Laplace bounds on certified tilted-line patches, and Nevanlinna–Sokal: $K_- = \mathfrak{S}_-^{B,\psi}$ for $\psi \in (2^\circ, 178^\circ)$, $K_+ = \mathfrak{S}_+^{B,\psi}$ for all $\psi \in (\arctan(V/\pi^2), \frac{\pi}{2})$, $K_+ + i K_- = \mathfrak{S}_+^{B,\psi}$ for all $\psi \in (\frac{\pi}{2}, 145.5^\circ)$, and exact Stokes multiplier $+i$ across $\arg\xi = +\frac{\pi}{2}$.
2. **Factorial bounds** C_J ≤ C·J!·R^{−J} in Theorem 238, which would give Observation M93 with the accuracy of the smallest term. Done in v229 for arctan(5/2) ≤ arg τ < π/2 with R = 0.362 (Theorem 239: C_J ≤ C·J²·Γ(J + ½)·0.362^{−J}; error e^{−0.362/|τ|} at about 0.35/|τ| terms); the accuracy of the smallest term would need R = V (`v290` Theorem 339 (3) proves $R_{\mathrm{conv}}(B_+) \le V$; the sharp lower bound $R = V$ remains open).
3. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon: Lemma P413 & Theorem 338.)* **K₋ to all orders** (remark 3), and the coefficients conj β_j: proved with uniform Gevrey-1 bounds on $[-88^\circ, 268^\circ]$.
4. **The counts.** The dual terms of Conjecture 3 of the note are the contributions of 𝒪(−p)·S₊ to OE(n); with Corollary 93 uniform up to the imaginary axis, the arc of the circle method near q = −1 can now be extended to all of |arg τ| < π/2 with the dual series kept. What this gives for OE(n), and what the terms with A₃(p) contribute, is not examined.
5. *(q = 1 case resolved in `docs/addendum-v291.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemmas P415–P416, Theorems 340–341, Corollary 160 — proving full non-real Borel summability, exact all-instanton Stokes jumps across both real half-axes, $R_{\mathrm{conv}}(B_1) = 2\pi^2/5$, Observation M86 for $\alpha_j$, and the exact Proposition K′ dual-factor law.)* **The other roots of unity** (N = 3, 4, 6, 8, …): the analogous statements with their matrices remain open.
6. **The literature (searched on 14 Dec 2026, after this addendum was written; abstracts and excerpts, see `docs/novelty-markers.md`, the entry on the odd-even partitions).** The mechanism is known: in the framework of holomorphic quantum modular forms (Garoufalidis–Zagier, arXiv:2111.06645; Garoufalidis–Wheeler, arXiv:2203.17029) a q-series is a series in the dual nome times a state integral that is holomorphic on the cut plane, and the law of Corollary 93 is what one gets when that integral has an asymptotic expansion there. The nearest theorem is Fantini–Wheeler (arXiv:2410.20973): Borel summability, and the sums as combinations of state integrals, for integer parameters A ≠ B; our integrals are their pair (2, 1) with half-integers (v214 §5), not covered as stated. The product formula of Lemmas P268, P289 and P292 (a), (b) is in Garoufalidis–Kashaev, arXiv:2008.12465 (read in full on 14 Dec 2026; the remark after Lemma P292): the quotient is Faddeev's function, and what is ours there is the form on tilted lines with uniform bounds. Nothing was found on the series 𝒪 at q = −1 in this framework, on the factor 𝒪(−p), or on bounds for this integral that are uniform up to the imaginary axis. So Corollary 93 is, as far as the search goes, a new case of a known mechanism, proved here by other means; and item 1 should first be tried by adapting the method of Fantini–Wheeler.

---

## Scripts

`psi_star/v228/dominant.py` with `run_log.txt` (Lemma P293 in ball arithmetic; the numerical checks of §7; 12 checks, 25 seconds; python-flint, numpy, scipy), `psi_star/v228/lateral.py` with `run_log_lateral.txt` (Observation M95; 1 check, 3 minutes; mpmath), `psi_star/v228/README.md`. Both import the engine of `psi_star/v214/large_orders.py` for the β_j.
