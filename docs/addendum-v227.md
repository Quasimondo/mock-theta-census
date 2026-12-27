# Mock theta search: addendum v227 (the odd-even partitions: the recessive combination at q = −1 proved: K₋ = o₁(p)·G(i; q) + e₁(p)·G(−i; q) is the integral of one function over one line through one saddle, it has the size and the leading term of the second saddle series, uniformly up to the imaginary axis; so G(−i; q) and 𝒪(−q) are series in the dual nome times G(i; q) up to exponentially small terms. The other half of Observation M94, K₊, stays open)

Session of 14 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v226.md`. Task: a proof of Observation M94 of v226 (K₊ and K₋ are the Borel sums of the two saddle series at q = −1). Result: not M94 as stated, but its recessive half to the leading order, with a bound that is uniform up to the imaginary axis; the consequences for G(±i; q) and 𝒪(−q); and the reason why the same argument does not reach K₊.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v227/check_v227.py` with my modules `cert_part.py` (python-flint) and `num_part.py` (mpmath); own code throughout: G(±i; q), e₁, o₁, e₂, o₂ from their series, the integrands 𝔦, 𝔐, 𝔑 from their products, quadrature on H and on ℒ′, the continued branches of Lemma P289 (b) typed in; nothing from `recessive.py` or `large_orders.py`). All proofs were read line by line, with the points listed in §7 remark 5; no gap. **Lemma P288**: (a) for n = 0, 1, 2, (b) the three integral forms and (c), at τ = 0.3e^{55°i}, to ≤ 2.5·10⁻²⁰. **Lemma P289**: with 𝔅 := 𝔑/(e^{iu/2}(1 − z)^{−1/2}e^{Ψ/τ}) on ℒ′ and the continued branches, 𝔅 has no jump where ℒ′ crosses the real axis (10⁻¹⁶ at the distance 10⁻¹⁵), and max |𝔅 − 1|/|τ| = 0.527, 0.167, 0.171, 0.19 at four rows of the first table of §7, as there. **Lemma P290**: (a) the formula for h″ agrees with the second derivative of h computed from Ψ (2.6·10⁻²⁶); (b) my own certificate: F > 0 on [π/12, π/2] × [−20, 20] in ball arithmetic, with the endpoints of the box in φ as balls (π/2 itself included) and cos φ, sin φ enclosed by their values at the ends; 186615 boxes evaluated, 93308 certified, 1.2 s (more boxes than the text's 3170 because I bisect less cleverly); (c) holds on a grid of 15 × 241 points, with equality approached (−10⁻²⁷), and η = 0.01104; (d) h ≥ 0.1·min(λ², |λ|) on 9 directions and |λ| ≤ 200, with the smallest quotient 1.895. **Lemma P291** and **Theorem 237** (a): the integral over ℒ′ equals K₋ from the series at |τ| = 0.25, 0.2, 0.35, 0.2 and φ = 15°, 60°, 70°, 87.3° (|p| up to 0.098) to ≤ 1.2·10⁻¹⁶ (quadrature at 20 digits, the series at up to 60 digits). Theorem 237 (c): Ψ′(u_s) = 0, Ψ(u_s) − π² = −iV/2, Ψ″(u_s) = −¾ + (√3/4)i, F₂ = (√3/2)e^{−iπ/6}, 𝔞_s = e^{5πi/12} and −i𝔞_sF₂^{−1/2} = (2/√3)^{1/2}; at seven rows of the second table |r − 1|/|τ| = 0.105 … 0.131 and |r − 1 − conj(β₁)τ|/|τ|² = 0.084 … 0.128, as there, also at |p| = 0.563. **Corollary 92**: (a) the exact relations at τ = 0.25e^{75°i} (4.6·10⁻⁴¹); the bounds for |p| ≤ ½: the sums are 0.1792, 0.6893 and 0.3362 (the text has 0.3807 for o₂; both are below 0.39, so the bound stands); (c) at σ = 5, t = 0.02, 0.01 and (d) at σ = 15, t = 0.004, 0.002: the relative errors 0.0127, 0.0066, 0.0114, 0.0042 are 0.12 to 0.19 times |τ|. Remark 3 of §7: K₊K″₋ − K₋K″₊ = −2 to 4·10⁻⁶⁰, with the two products −1.07 − 0.54i and 0.93 − 0.54i. My slips: a first quadrature over |λ| ≤ 30 at 60 digits took too long (the products need about 1600 factors at the far nodes); the integral needs only 20 digits and |λ| ≤ 16 (h/|τ| ≥ 57 there); and my first test of Corollary 92 (d) used t = 0.02, where |τ| = 0.3 at σ = 15 is too large to show the limit.

Labels: **proved** (a complete argument is written here or in the addendum named), **proved (computer-assisted)** (the proof uses a computation in ball arithmetic, named), **proved, given …**, **classical**, **numerical**, **derivation** (algebra or a formal computation from the statements named; not a proof), **heuristic**.

Notation. As in v226: G(s; q) = Σ_m s^m q^{m(m+1)/2}/(q²; q²)_m, q = e^{−τ}, g_{±i}(τ) = G(±i; e^{−τ}), 𝒪(−q) = ½(1 + i)·G(i; q) + ½(1 − i)·G(−i; q); τ = |τ|e^{iφ} = t(1 + iσ), m = (1 + σ²)^{1/2}, Q = e^{−2τ}; the dual nome p = e^{−π²/τ}; V = Cl₂(π/3) = 1.0149416, β_j the coefficients of the series at q = −1 (β₀ = 1, β₁ = −(17√3/216)·i). e₁, o₁ are the parts with even and odd n of G(i; p) = Σ_n iⁿp^{n(n+1)/2}/(p²; p²)_n, and e₂, o₂ those of G(ip; p) = Σ_n iⁿp^{n(n+3)/2}/(p²; p²)_n; e₁e₂ − o₁o₂ = 1 (Theorem 31 of v41); 𝒪(−p) = e₁ + i·o₁, A₃(p) = e₂ − i·o₂. The two combinations of v226:

    K₊(τ) = e₂(p)·G(i; q) + o₂(p)·G(−i; q),        K₋(τ) = o₁(p)·G(i; q) + e₁(p)·G(−i; q).

In the integrals u is the variable and û = u + π/2; z = e^{iû} = i·e^{iu}, z̃₀ = e^{−πû/τ}, z̃_k = e^{−π(û−2πk)/τ} = z̃₀·p^{−2k}; c₀ = (2πτ)^{−1/2}e^{τ/8} (principal root);

    𝔦(u) = e^{−u²/(2τ)}·e^{iu/2}/(z; Q)_∞,        𝔐(u) = 𝔦(u)·(z̃₀; p²)_∞,        𝔑(u) = 𝔐(u)/z̃₀(u).

H is the line Im u = t/2, from left to right. L_k = 2πk + e^{iφ}ℝ (in the û-plane), S_φ the open strip between L₀ and L₁, and ℒ′ the line û = 5π/3 + λ·e^{iφ}, λ ∈ ℝ, in the direction of increasing λ; it lies in S_φ, at the distance (π/3)·sin φ from L₁. 𝔅_φ is the function of Lemma P268 of v218 (ρ̂ and E those of Lemmas P238, P239 of v210). The region of the theorem is

    𝒰 = {τ: π/12 ≤ arg τ < π/2, 0 < |τ| ≤ 1/2}.

C denotes absolute constants (they do not depend on τ ∈ 𝒰) that may change from line to line.

---

## 0. Summary

1. **Theorem 237 (the recessive combination; proved (computer-assisted), given Lemma P268 of v218 and Lemma P184 of v189; §5).** For τ ∈ 𝒰:

       (a)  K₋(τ) = −i·p·c₀·∫_{ℒ′} 𝔑(u) du,    and on ℒ′:  𝔑(u) = e^{iu/2}·(1 − z)^{−1/2}·𝔅_φ(û)·e^{Ψ(u)/τ},    Ψ(u) = −u²/2 + Li₂(e^{iû})/2 + π·û  (continued along the strip);
       (b)  |K₋(τ)| ≤ C·e^{−V·sin φ/(2|τ|)}        (= C·|e^{−iV/(2τ)}|);
       (c)  K₋(τ) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(1 + θ),    |θ| ≤ C·|τ|.

   The function Ψ − π² has one saddle on ℒ′, at û = 5π/3, with the value −iV/2, and ℒ′ is a line of descent for every direction π/12 ≤ φ ≤ π/2 (Lemma P290; a certificate of 3170 boxes in ball arithmetic). The constants do not depend on how close τ is to the imaginary axis: the statement holds on horocycles (|p| fixed, τ → 0) and for |p| → 1. Near the imaginary axis K₋ is smaller than each of its two terms by about the factor e^{−V·sin φ/|τ|}/|p| (1.5·10⁻⁸ at |τ| = 0.05, |p| = 0.1).
2. **Corollary 92 (proved, given Theorem 237; (c), (d) also given Lemma P267 (b) of v217; §6).** Exactly, wherever e₁(p) ≠ 0 (for instance |p| ≤ 1/2):

       G(−i; q) = −(o₁(p)/e₁(p))·G(i; q) + K₋/e₁(p),        𝒪(−q) = ½(1 + i)·(𝒪(−p)/e₁(p))·G(i; q) + ½(1 − i)·K₋/e₁(p),

   so on 𝒰 the three functions G(i; q), G(−i; q), 𝒪(−q) are in the ratio e₁(p) : −o₁(p) : ½(1 + i)·𝒪(−p) up to the absolute error C·e^{−V·sin φ/(2|τ|)}/|e₁(p)|, and the error is (2/√3)^{1/2}e^{−iV/(2τ)}(1 + O(|τ|)) times an explicit series in p. This is Observation M93 of v226 in the form of ratios, with the dual series to all orders in p. For fixed σ: G(−i; e^{−τ}) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(1 + O(|τ|)) for tan(π/12) ≤ σ ≤ Λ₁ < π²/V = 9.724, and G(−i; e^{−τ}) = −i·p·(2/√3)^{1/2}·e^{iV/(2τ)}·(1 + O(|τ|)) for π²/V < Λ₂ ≤ σ ≤ Λ: the recessive function changes its leading term on the line σ = π²/V (arg τ = 84.13°), where the dual term overtakes the second saddle. So far only |g_i(τ)| ≤ C·t^{−C}·e^{0.035/t} was known on that side (Lemma P267 (b), mirrored).
3. **What is proved of Observation M94, and what is not.** M94 says K₋ = 𝔖^B₋ and K₊ = 𝔖^B₊ (Borel sums) in the upper directions. Proved here: K₋ has the exponential and the leading coefficient of S₋, uniformly in p. Not proved: the further coefficients of K₋ (they are conj β_j by a symmetry, a derivation; numerically β₁ is confirmed at 12 points, §7), that K₋ is the Borel sum exactly, and everything about K₊. With the exact relations of Corollary 92 the open part was one function: the behaviour of G(i; q) (equivalently K₊ = G(i; q)/e₁(p) + (o₂/e₁)·K₋) on horocycles. This is done in v228 (Theorem 238: K₊ has the series Σβ_jτ^j to all orders, uniformly up to the imaginary axis), which gives the dual factor law (Corollary 93).
4. **Why K₊ is harder (§7, remark 2; overcome in v228).** In the strip the integrand of K₊ is 𝔐/(1 − z̃₀). It has the poles û = −2jτ·i, at the spacing 2|τ|, on a line that passes the saddle û = π/3 at the distance (π/3)·cos φ; on a horocycle that is a fixed number of spacings, inside the region of the width |τ|^{1/2} that carries the integral. And the direction of τ is a direction of descent at û = π/3 only for φ < π/3. K₋ has neither problem: its saddle 5π/3 lies in the pole-free strip, away from all poles by (π/3)·sin φ. (v228 removes both problems for K₊ + i·K₋: no poles, and a line and a Borel ray in a direction other than that of τ.)
5. **Also proved on the way.** The integral forms of K₊, K₋ and K₊ + i·K₋ of v226 §4 remark 2 (Lemma P288; there a derivation). The product formula of Lemma P268 (b) of v218 on the whole strip S_φ, also below the real axis and outside 0 < Re û < 2π (Lemma P289).

---

## 1. The integral forms

**Lemma P288 (the integrals; proved, given Lemma P184 of v189).** Let Re τ > 0.

(a) For n ≥ 0 the function 𝔦·z̃₀ⁿ is integrable on H, and ∫_H 𝔦·z̃₀ⁿ du = (−i)ⁿ·p^{−n(n−1)/2}·c₀^{−1}·g_{i(−1)ⁿ}(τ).

(b) K₊ = c₀·∫_H 𝔦·(z̃₀p²; p²)_∞ du,    K₋ = c₀·∫_H 𝔦·i·z̃₀·(z̃₀p²; p²)_∞ du,    K₊ + i·K₋ = c₀·∫_H 𝔐 du.

(c) K₋ = −i·p·c₀·∫_H 𝔑 du.

*Proof.* (a) Lemma P184 with c = ±i: g_c(τ) = (2πτ)^{−1/2}∫_ℝ e^{−u²/(2τ)}/(c·e^{−τ/2+iu}; Q)_∞ du. Put u = v − iτ/2; v runs over ℝ + iτ/2, which is H (shifted along itself), and e^{−u²/(2τ)} = e^{−v²/(2τ)}e^{iv/2}e^{τ/8}. So g_c = c₀·∫_H e^{−v²/(2τ)}e^{iv/2}/(c·e^{iv}; Q)_∞ dv; write 𝔦_c for this integrand (𝔦 = 𝔦_i). It is integrable on H: |c·e^{iv}| = e^{−t/2} < 1 there, and Re(1/τ) > 0. Now 𝔦(u − nπ) = e^{−u²/(2τ)}·e^{nπu/τ}·e^{−n²π²/(2τ)}·e^{iu/2}·(−i)ⁿ/(i(−1)ⁿe^{iu}; Q)_∞ and z̃₀(u − nπ)ⁿ = e^{−nπu/τ}·e^{n²π²/τ}·e^{−nπ²/(2τ)}; the product is (−i)ⁿ·e^{(n²−n)π²/(2τ)}·𝔦_{i(−1)ⁿ}(u) = (−i)ⁿp^{−n(n−1)/2}𝔦_{i(−1)ⁿ}(u). The translation by nπ maps H to itself.

(b) Euler: (x; p²)_∞ = Σ_{n≥0} (−1)ⁿp^{n(n−1)}xⁿ/(p²; p²)_n for all x. With x = z̃₀p²: Σ_n (−1)ⁿp^{n(n+1)}z̃₀ⁿ/(p²; p²)_n. By (a) the integral over H of the n-th term times 𝔦 is (−1)ⁿp^{n(n+1)}(−i)ⁿp^{−n(n−1)/2}c₀^{−1}g_{i(−1)ⁿ}/(p²; p²)_n = iⁿp^{n(n+3)/2}c₀^{−1}g_{i(−1)ⁿ}/(p²; p²)_n, and the sum over n is c₀^{−1}(e₂·g_i + o₂·g_{−i}) = c₀^{−1}K₊. Sum and integral may be exchanged: ∫_H |𝔦·z̃₀ⁿ| = |p|^{−n(n−1)/2}∫_H |𝔦_{i(−1)ⁿ}| ≤ C_τ|p|^{−n(n−1)/2}, and Σ_n |p|^{n(n+1)−n(n−1)/2}/(|p|²; |p|²)_∞ < ∞. In the same way, with the factor i·z̃₀: the n-th term gives i·(−1)ⁿp^{n(n+1)}(−i)^{n+1}p^{−n(n+1)/2}c₀^{−1}g_{i(−1)^{n+1}}/(p²; p²)_n = iⁿp^{n(n+1)/2}c₀^{−1}g_{−i(−1)ⁿ}/(p²; p²)_n, with the sum c₀^{−1}(e₁·g_{−i} + o₁·g_i) = c₀^{−1}K₋. The third formula: (z̃₀; p²)_∞ = (1 − z̃₀)·(z̃₀p²; p²)_∞.

(c) 𝔦(v − 2π) = −e^{2πv/τ}·p²·𝔦(v), z̃₀(v − 2π) = z̃₀(v)·p^{−2}, so the integrand of K₋ at v − 2π is −e^{2πv/τ}p²·𝔦(v)·i·z̃₀(v)p^{−2}·(z̃₀(v); p²)_∞ = −i·e^{2πv/τ}z̃₀(v)·𝔐(v), and e^{2πv/τ}·z̃₀(v) = e^{πv/τ}e^{−π²/(2τ)} = p/z̃₀(v). ∎

## 2. The strip

**Lemma P289 (the product formula on the whole strip; proved, given Lemma P268 of v218).** Let 0 < φ < π/2.

(a) 𝔐 and 𝔑 are meromorphic in the plane, with simple poles exactly at û = 2πk − 2jτ·i, k ≥ 1, j ≥ 0. These points lie on L₁ or to the right of it; in particular 𝔐, 𝔑 are analytic on S_φ and to the left of it.

(b) 𝔅_φ is analytic on S_φ. The functions Li₂(e^{iû}) and (1 − e^{iû})^{−1/2} (principal branches for 0 < û < 2π) continue analytically to S_φ; with these continuations

    (z̃₀; p²)_∞/(z; Q)_∞ = (1 − z)^{−1/2}·e^{Li₂(z)/(2τ)}·𝔅_φ(û)        (û ∈ S_φ),

and therefore 𝔑(u) = e^{iu/2}·(1 − z)^{−1/2}·𝔅_φ(û)·e^{Ψ(u)/τ} on S_φ, Ψ(u) = −u²/2 + Li₂(e^{iû})/2 + πû. For Im û ≥ 0 the continuations are the principal values (|z| ≤ 1); for Im û < 0 they are Li₂(e^{iû}) = −Li₂(e^{−iû}) − π²/6 + (û − π)²/2 and (1 − z)^{−1/2} = e^{−i(û−π)/2}·(1 − e^{−iû})^{−1/2} with the principal values on the right. Ψ″(u) = −½ − ½·(1 − e^{iû})^{−1} is single-valued.

(c) For û ∈ ℒ′ and |τ| ≤ 1/2, with ℓ = (π/3)·sin φ: |𝔅_φ(û) − 1| ≤ C_ℓ·|τ|, and |e^{iu/2}·(1 − z)^{−1/2}| ≤ C_ℓ; C_ℓ depends on ℓ only and decreases in ℓ.

*Proof.* (a) 1/(z; Q)_∞ has simple poles at û = 2πk − 2jτ·i, k ∈ ℤ, j ≥ 0. (z̃₀; p²)_∞ = Π_{k≤0}(1 − z̃_k) is entire with simple zeros where π(û − 2πk)/τ ∈ 2πi·ℤ, k ≤ 0: at û = 2πk + 2nτ·i, k ≤ 0, n ∈ ℤ. So all poles with k ≤ 0 are cancelled and those with k ≥ 1 are not. The point 2πk − 2jτ·i has the signed distance 2π(k − 1)·sin φ + 2j|τ| ≥ 0 from L₁ (to the right, since −i·e^{iφ} = sin φ − i·cos φ). z̃₀ has no zeros.

(b) For û ∈ S_φ the line û + e^{iφ}ℝ has a positive distance from 2πℤ, locally uniformly; by Lemma P268 (c) the integral that defines 𝔅_φ converges locally uniformly, as in the proof of Lemma P268 (b), so 𝔅_φ is analytic on S_φ. The strip is simply connected and contains no point of 2πℤ, the zeros of 1 − e^{iû}; so (1 − e^{iû})^{−1/2} and Li₂(e^{iû}) (whose derivative is −i·log(1 − e^{iû})) continue analytically from D_φ = S_φ ∩ {0 < Re û < 2π} to S_φ. Both sides of the formula are then analytic on S_φ (the left side by (a)) and agree on D_φ (Lemma P268 (b)), hence on S_φ. The formulas for Im û < 0: the right sides are analytic for Im û < 0 (|e^{−iû}| < 1) and agree with the principal values for 0 < Re û < 2π, Im û < 0, by the inversion formula Li₂(z) + Li₂(1/z) = −π²/6 − ½log²(−z) with log(−z) = i(û − π), and by 1 − z = −z·(1 − 1/z), (−z)^{−1/2} = e^{−i(û−π)/2}. For Im û ≥ 0 in S_φ the principal values are analytic across the lines Re û ∈ 2πℤ because |z| < 1 there (or z ≠ 1 on the real axis inside the strip). d²/dû² Li₂(e^{iû}) = −z/(1 − z) gives Ψ″.

(c) The line ℒ′ has the distance ℓ from 2π and 5ℓ from 0, at least ℓ from 2πℤ. By Lemma P268 (c) and the last line of its proof, |𝔅_φ − 1| ≤ c_ℓe^{c_ℓ}·|τ|/(1 − |τ|). For dist(ζ, 2πℤ) ≥ ℓ: |1 − e^{iζ}| ≥ c′_ℓ := min(1 − e^{−ℓ/2}, 2e^{−ℓ/4}sin(ℓ/4)) (proof of Lemma P268 (c)). With y = Im û: |e^{iu/2}| = e^{−y/2}; for y ≥ 0, |1 − z| ≥ c′_ℓ; for y < 0, |1 − z| = e^{−y}·|1 − e^{−iû}| ≥ e^{|y|}c′_ℓ. In both cases |e^{iu/2}(1 − z)^{−1/2}| ≤ c′_ℓ^{−1/2}. ∎

## 3. The line of descent

At the real point û = 5π/3 (u_s = 7π/6): Ψ′ = −u − (i/2)·log(1 − e^{iû}) + π with log(1 − e^{iû}) = log(2 sin(û/2)) + i(û − π)/2, so Ψ′(u_s) = 0 (2 sin(5π/6) = 1 and −¾·(5π/3) + 5π/4 = 0); Li₂(e^{5πi/3}) = π²/36 − i·V gives Ψ(u_s) − π² = −49π²/72 + π²/72 − iV/2 + 5π²/3 − π² = −iV/2; and Ψ″(u_s) = −¾ + (√3/4)·i. For a direction φ put

    h(λ) = Re[e^{−iφ}·(Ψ(u_s) − Ψ(u_s + λe^{iφ}))],        so that  |p·e^{Ψ(u)/τ}| = e^{−V·sin φ/(2|τ|)}·e^{−h(λ)/|τ|}  on ℒ′.

**Lemma P290 (ℒ′ is a line of descent; proved (computer-assisted): part A of the script).** Let π/12 ≤ φ ≤ π/2, Y = λ·sin φ, X = 5π/3 + λ·cos φ.

(a) h(0) = h′(0) = 0 and

    h″(λ) = ½cos φ + ½Re[e^{iφ}/(1 − e^{iû})] = ¾cos φ + [cos φ·sinh Y − sin φ·sin X] / (4·(cosh Y − cos X)).

(b) h″(λ) ≥ 0.3·e^{−|λ|} for |λ| ≤ 20.

(c) h″(λ) ≥ −e^{−|Y|}/(2(1 − e^{−|Y|})²) whenever |Y| ≥ 0.7.

(d) h(λ) ≥ 0.1·min(λ², |λ|) for all real λ.

*Proof.* (a) h″ = −Re[e^{iφ}Ψ″] and Lemma P289 (b). With 1/(1 − e^{iû}) = ½ + (i/2)·cot(û/2) and cot(a + ib) = (sin 2a − i·sinh 2b)/(cosh 2b − cos 2a), 2a = X, 2b = Y: Re[e^{iφ}·i·cot(û/2)] = (cos φ·sinh Y − sin φ·sin X)/(cosh Y − cos X). The denominator is 2|sin(û/2)|² > 0 on ℒ′.

(b) After multiplication by 4(cosh Y − cos X) > 0 the claim is F(φ, λ) := cos φ·(2e^{Y} + e^{−Y}) − 3cos φ·cos X − sin φ·sin X − 1.2·e^{−|λ|}·(cosh Y − cos X) ≥ 0. The script encloses F on boxes that cover [π/12, π/2] × [−20, 20] and bisects a box until the lower bound is positive: 3170 boxes evaluated, 2865 certified, the smallest side 0.0102. (At φ = π/2, λ = 0 the quotient h″·e^{|λ|} has its smallest value √3/4 = 0.433.) On a box, cos φ and sin φ are enclosed by their values at the two ends (monotone on [0, π/2]), the term cos φ·(2e^Y + e^{−Y}) by the product of the two lower bounds, the rest by one evaluation in balls.

(c) For Y ≥ 0 the term with cos φ·sinh Y is ≥ 0 and −sin φ·sin X/(4(cosh Y − cos X)) ≥ −1/(4(cosh Y − 1)). For Y < 0: ¾cos φ + cos φ·sinh Y/(4(cosh Y − cos X)) ≥ cos φ·(¾ − ¼coth(|Y|/2)) ≥ 0 for |Y| ≥ log 2. And 1/(4(cosh Y − 1)) = e^{−|Y|}/(2(1 − e^{−|Y|})²).

(d) By symmetry of the argument let λ > 0 (for λ < 0 replace h″(s) by h″(−s)). For λ ≤ 20: h(λ) = ∫₀^λ (λ − s)h″(s)ds ≥ 0.3·(λ − 1 + e^{−λ}), and x − 1 + e^{−x} ≥ x²/3 on [0, 1] (the difference vanishes at 0, is 0.035 at 1, and its derivative 1 − e^{−x} − 2x/3 changes sign once, from + to −), ≥ x/3 for x ≥ 1 (true at 1; the derivative 1 − e^{−x} ≥ 1/3). For λ ≥ 20: |Y| ≥ 20·sin(π/12) = 5.18 ≥ 0.7, so by (c) ∫_{20}^∞ |min(h″, 0)| ≤ η := e^{−y}/(2 sin(π/12)·(1 − e^{−y})²) at y = 20·sin(π/12), η = 0.01104; h′(20) ≥ 0.3·(1 − e^{−20}), so h′(λ) ≥ 0.288 for λ ≥ 20, and h(λ) ≥ h(20) + 0.288·(λ − 20) ≥ 5.7 + 0.288·(λ − 20) ≥ 0.1·λ. ∎

*Remarks.* 1. At φ = π/2 the decay is only linear (h″ = (√3/4)·e^{−|λ|}·(1 + O(e^{−|λ|}))): the Gaussian of the integrand has turned into a pure oscillation, and what makes the integral converge is the factor e^{Ψ/τ} alone. For φ < π/2, h″ → cos φ for λ → +∞ and → ½cos φ for λ → −∞. 2. The bound π/12 is a choice. Near λ = −(5π/3)·cos φ the line ℒ′ passes the branch point û = 0 at the distance (5π/3)·sin φ, and h″ ≈ ¾cos φ − 3/(10π·sin φ) there; the smallest value of h″ is 0.153 at φ = 10°, 0.028 at 8°, −0.065 at 7°, −0.37 at 5° (numerical, not in the script). So h″ > 0 fails below about 7.7°. At φ = 5° still h(λ)/λ² ≥ 0.266 on |λ| ≤ 30 (numerical); the range could be extended downward with a statement about h instead of h″.

## 4. The contour

**Lemma P291 (from H to ℒ′; proved, given Lemmas P289, P290; the Phragmén–Lindelöf theorem is classical).** Let τ ∈ 𝒰. Then 𝔑 is integrable on ℒ′ and ∫_H 𝔑 du = ∫_{ℒ′} 𝔑 du.

*Proof.* Let P be the point where H and ℒ′ cross, Σ₁ = {P + r·e^{iθ}: r ≥ 0, 0 ≤ θ ≤ φ} the sector between the right half of H and the upper half of ℒ′, and Σ₂ = {P − r·e^{iθ}: r ≥ 0, 0 ≤ θ ≤ φ} the opposite one. 𝔑 is analytic on a neighbourhood of Σ₁ ∪ Σ₂: its poles (Lemma P289 (a)) have Im û ≤ 0 and lie on or to the right of L₁, at the distance at least (π/3)·sin φ from Σ₂, and Σ₁ lies in Im û ≥ t/2. It suffices to show |𝔑(u)| ≤ C_τ/(1 + |u|²) on Σ₁ ∪ Σ₂ (C_τ may depend on τ); Cauchy's theorem for the two truncated sectors then gives the claim, the arcs contributing O(1/R).

*Σ₁.* Here |z| ≤ e^{−t/2}, so 1/|(z; Q)_∞| ≤ 1/(e^{−t/2}; e^{−2t})_∞; |e^{iu/2}| ≤ 1; Re(û/τ) ≥ Re(P̂/τ), so |z̃₀| and |(z̃₀; p²)_∞| are bounded; 1/|z̃₀| ≤ e^{π|û|/|τ|}; and with u = u_P + re^{iθ}: Re(r²e^{2iθ}/τ) = r²cos(2θ − φ)/|τ| ≥ r²cos φ/|τ|, so |e^{−u²/(2τ)}| ≤ C_τ·exp(−r²cos φ/(2|τ|) + C_τr). The product is ≤ C_τ·exp(−r²cos φ/(2|τ|) + C_τr).

*Σ₂: the two boundary rays.* On the lower half of ℒ′, by Lemmas P289 (b), (c) and P290 (d), |𝔑| ≤ C_τ·e^{−0.1·min(λ², |λ|)/|τ|}; this also shows that 𝔑 is integrable on ℒ′. On the left half of H (û = x + it/2, x → −∞): 1/|(z; Q)_∞|, |e^{iu/2}| and 1/|z̃₀| = exp(π(x·cos φ + (t/2)·sin φ)/|τ|) are bounded, |e^{−u²/(2τ)}| ≤ C_τ·exp(−x²cos φ/(2|τ|) + C_τ|x|), and for X ≥ 1, 0 < r < 1, 𝖫 = log(1/r):

    (−X; r)_∞ ≤ 2·(−1; r)_∞·e^{𝖫/8}·exp((log X)²/(2𝖫) + (½ + log 2/𝖫)·log X)        (*)

(the factors with X·r^j < 1 give at most (−1; r)_∞; the others, j < N ≤ log X/𝖫 + 1, give at most 2^N·X^N·r^{N(N−1)/2} ≤ 2^N·exp(𝖫·(ν + ½)²/2), ν = log X/𝖫). With X = |z̃₀|, r = |p|², 𝖫 = 2π²cos φ/|τ|, log X = π|x|cos φ/|τ| + O(1): (log X)²/(2𝖫) = x²cos φ/(4|τ|) + O(|x|). So |𝔑| ≤ C_τ·exp(−x²cos φ/(4|τ|) + C_τ|x|) on this ray.

*Σ₂: the order.* Let 𝖦 = {2πk − 2jτ·i: k ∈ ℤ, j ≥ 0} and 0 < δ < min((π/6)·sin φ, |τ|/2, 1). *Claim: 1/|(z; Q)_∞| ≤ C_{τ,δ} at all û with dist(û, 𝖦) ≥ δ.* Let N ≥ 0 be the number of j ≥ 0 with |z·Q^j| ≥ 1. For j < N, |1 − zQ^j| ≥ |1 − (zQ^j)^{−1}|, and the moduli of (zQ^j)^{−1}, j = N − 1, N − 2, …, are ρ, ρ|Q|, ρ|Q|², … with ρ ≤ 1; the moduli of zQ^j, j = N, N + 1, …, are ρ′, ρ′|Q|, … with ρ′ < 1. So |(z; Q)_∞| ≥ |1 − (zQ^{N−1})^{−1}|·|1 − zQ^N|·(|Q|; |Q|)_∞² (the first factor is absent if N = 0). Now zQ^N = e^{iζ} with ζ = û + 2Nτ·i, and dist(ζ, 2πℤ) = dist(û, 2πℤ − 2Nτ·i) ≥ δ, so |1 − zQ^N| ≥ c′_δ as in Lemma P289 (c); likewise for the other factor, with N − 1 ≥ 0. This proves the claim. The other factors of 𝔑 are entire and at most C_τ·e^{C_τ|u|²} in modulus: e^{−u²/(2τ)}, e^{iu/2}, 1/z̃₀ plainly, and |(z̃₀; p²)_∞| ≤ (−|z̃₀|; |p|²)_∞ by (*) with log|z̃₀| ≤ π|û|/|τ|. So |𝔑(u)| ≤ C_τ·e^{C_τ|u|²} outside the discs of radius δ around the points of 𝖦. The discs are disjoint; a disc that meets Σ₂ has its centre within δ of Σ₂, so the centre is not a pole of 𝔑, 𝔑 is analytic on the closed disc, and by the maximum principle the same bound (with other constants) holds inside. Hence |𝔑(u)| ≤ C_τe^{C_τ|u|²} on Σ₂.

*Σ₂: conclusion.* f(u) = (u − u_P)²·𝔑(u) is analytic in the interior of Σ₂, continuous on Σ₂, bounded on its two boundary rays, and |f(u)| ≤ C_τe^{C_τ|u|²} ≤ C′_τ·e^{|u|^β} for any β with 2 < β < π/φ, in a sector of the opening φ < π/2; the Phragmén–Lindelöf theorem (for a sector of the opening π/α and growth e^{|u|^β}, β < α) gives that f is bounded on Σ₂. ∎

## 5. The theorem

**Theorem 237 (the recessive combination at q = −1; proved (computer-assisted), given Lemmas P288 to P291).** For τ ∈ 𝒰, with absolute constants:

(a) K₋(τ) = −i·p·c₀·∫_{ℒ′} 𝔑(u) du = −i·c₀·e^{−iV/(2τ)}·e^{iφ}·∫_ℝ 𝔞(λ)·𝔅_φ(û(λ))·e^{−𝔣(λ)/τ} dλ, where 𝔞 = e^{iu/2}(1 − z)^{−1/2} and 𝔣 = Ψ(u_s) − Ψ(u) on ℒ′, Re(𝔣/τ) = h(λ)/|τ|.

(b) |K₋(τ)| ≤ C·e^{−V·sin φ/(2|τ|)}.

(c) K₋(τ) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(1 + θ(τ)) with |θ(τ)| ≤ C·|τ|.

(d) (the lower directions) For −π/2 < arg τ ≤ −π/12, |τ| ≤ 1/2: J₁(τ) := e₁(p)·G(i; q) − o₁(p)·G(−i; q) = (2/√3)^{1/2}·e^{iV/(2τ)}·(1 + O(|τ|)).

*Proof.* (a) Lemma P288 (c), Lemma P291, Lemma P289 (b), and p·e^{Ψ(u_s)/τ} = e^{−iV/(2τ)} (§3).

(b) On 𝒰, ℓ = (π/3)·sin φ ≥ (π/3)·sin(π/12) = 0.271, so by Lemma P289 (c) |𝔞| ≤ C and |𝔅_φ| ≤ C on ℒ′. |c₀| ≤ (2π|τ|)^{−1/2}e^{1/16}. By Lemma P290 (d), ∫_ℝ e^{−h/|τ|}dλ ≤ 2∫₀^1 e^{−0.1λ²/|τ|}dλ + 2∫₁^∞ e^{−0.1λ/|τ|}dλ ≤ (10π|τ|)^{1/2} + 20|τ|.

(c) Let w = u − u_s = λe^{iφ}. On the disc |w| ≤ 1/2 (it lies in 4.7 < Re û < 5.8, at the distance > 0.5 from 2π) the fixed functions 𝔣 and 𝔞 are analytic and bounded; 𝔣(w) = ½F₂w² + ⅙F₃w³ + R₄(w), 𝔞(w) = 𝔞_s + 𝔞₁w + R_𝔞(w) with |R₄| ≤ C|w|⁴, |R_𝔞| ≤ C|w|² for |w| ≤ 1/4, F₂ = −Ψ″(u_s) = (√3/2)·e^{−iπ/6}, 𝔞_s = e^{7πi/12}·(1 − e^{−iπ/3})^{−1/2} = e^{5πi/12}. Re(F₂w²/(2τ)) = (√3/4)·cos(φ − π/6)·λ²/|τ| ≥ 𝗀·λ²/|τ| with 𝗀 = √3/8, since −π/12 ≤ φ − π/6 ≤ π/3. Fix δ ∈ (0, 1/4] so small that |⅙F₃w³ + R₄(w)| ≤ (𝗀/2)·λ² for |λ| ≤ δ. Split the integral of (a) at |λ| = δ.

*Outside:* by (b)'s bounds and Lemma P290 (d) the part |λ| ≥ δ is at most C·∫_{|λ|≥δ} e^{−0.1·min(λ², |λ|)/|τ|}dλ ≤ C·e^{−0.1δ²/|τ|} ≤ C|τ|^{3/2}.

*Inside:* e^{−𝔣/τ} = e^{−F₂w²/(2τ)}·(1 − F₃w³/(6τ) + ρ) with |ρ| ≤ C·(λ⁴/|τ| + λ⁶/|τ|²)·e^{𝗀λ²/(2|τ|)} (from |e^x − 1 − x| ≤ ½|x|²e^{|x|} with x = −(⅙F₃w³ + R₄)/τ). With 𝔅_φ = 1 + O(|τ|) (Lemma P289 (c)):

    𝔞·𝔅_φ·e^{−𝔣/τ} = e^{−F₂w²/(2τ)}·[𝔞_s + (𝔞₁w − 𝔞_sF₃w³/(6τ)) + ℛ],    |ℛ| ≤ C·(|τ| + λ² + λ⁴/|τ| + λ⁶/|τ|²)·e^{𝗀λ²/(2|τ|)}.

The middle term is odd in λ and e^{−F₂e^{2iφ}λ²/(2τ)} is even, so it integrates to 0 over [−δ, δ]. ∫ |e^{−F₂w²/(2τ)}|·|ℛ| dλ ≤ C∫ (|τ| + λ² + λ⁴/|τ| + λ⁶/|τ|²)·e^{−𝗀λ²/(2|τ|)}dλ ≤ C|τ|^{3/2}. And 𝔞_s·∫_{−δ}^{δ} e^{−F₂e^{iφ}λ²/(2|τ|)}dλ = 𝔞_s·(2π|τ|)^{1/2}·(F₂e^{iφ})^{−1/2} + O(e^{−𝗀δ²/|τ|}) (principal root; Re(F₂e^{iφ}) > 0).

*Together:* K₋·e^{iV/(2τ)} = −i·(2πτ)^{−1/2}e^{τ/8}·e^{iφ}·[𝔞_s(2π|τ|)^{1/2}e^{−iφ/2}F₂^{−1/2} + O(|τ|^{3/2})] = −i·𝔞_s·F₂^{−1/2}·e^{τ/8} + O(|τ|), and −i·e^{5πi/12}·(2/√3)^{1/2}e^{iπ/12} = (2/√3)^{1/2}.

(d) G(−i; e^{−τ}) = conj G(i; e^{−τ̄}), p(τ̄) = conj p(τ), e₁ has real and o₁ imaginary coefficients: conj K₋(τ̄) = −o₁(p)·G(−i; q) + e₁(p)·G(i; q) = J₁(τ). Apply (c) at τ̄. ∎

## 6. Consequences

**Corollary 92 (the three functions up to the recessive one; proved, given Theorem 237 and Theorem 31 of v41; (c), (d) also given Lemma P267 (b) of v217).**

(a) (exact; Re τ > 0, e₁(p) ≠ 0)

    G(−i; q) = −(o₁(p)/e₁(p))·G(i; q) + K₋/e₁(p),        𝒪(−q) = ½(1 + i)·(𝒪(−p)/e₁(p))·G(i; q) + ½(1 − i)·K₋/e₁(p),
    K₊ = G(i; q)/e₁(p) + (o₂(p)/e₁(p))·K₋,
    G(i; q) = e₁K₊ − o₂K₋,    G(−i; q) = −o₁K₊ + e₂K₋,    𝒪(−q) = ½(1 + i)·𝒪(−p)·K₊ + ½(1 − i)·A₃(p)·K₋    (the last three for all Re τ > 0).

For |p| ≤ 1/2: |e₁(p) − 1| ≤ 0.18, |o₁(p)| ≤ 0.69, |o₂(p)| ≤ 0.39.

(b) For τ ∈ 𝒰 with |p| ≤ 1/2:

    |G(−i; q) + (o₁(p)/e₁(p))·G(i; q)| ≤ C·e^{−V·sin φ/(2|τ|)},        |𝒪(−q) − ½(1 + i)·(𝒪(−p)/e₁(p))·G(i; q)| ≤ C·e^{−V·sin φ/(2|τ|)},
    |G(i; q) − e₁(p)·K₊| ≤ C·|p|²·e^{−V·sin φ/(2|τ|)},

and in each case the difference is K₋ times the series in p of (a), with K₋ = (2/√3)^{1/2}e^{−iV/(2τ)}(1 + O(|τ|)).

(c) Let tan(π/12) < Λ₁ < π²/V = 9.7243. There are t₀, C such that for 0 < t ≤ t₀ and tan(π/12) ≤ σ ≤ Λ₁: G(−i; e^{−τ}) = (2/√3)^{1/2}·e^{−iV/(2τ)}·(1 + ε), |ε| ≤ C|τ|. Equivalently, for −Λ₁ ≤ σ ≤ −tan(π/12): g_i(τ) = (2/√3)^{1/2}·e^{iV/(2τ)}·(1 + ε): the leading term of the expansion of g_i holds on the side where it is exponentially small.

(d) Let π²/V < Λ₂ < Λ. There are t₀, C such that for 0 < t ≤ t₀ and Λ₂ ≤ σ ≤ Λ: G(−i; e^{−τ}) = −i·p·(2/√3)^{1/2}·e^{iV/(2τ)}·(1 + ε), |ε| ≤ C|τ|.

*Proof.* (a) The first line is the definition of K₋ solved for G(−i; q), and 𝒪(−q) = ½(1 + i)g_i + ½(1 − i)g_{−i} = ½(1 + i)g_i·(1 + i·o₁/e₁) + ½(1 − i)K₋/e₁. K₊ = e₂g_i + o₂(K₋ − o₁g_i)/e₁ = g_i·(e₁e₂ − o₁o₂)/e₁ + (o₂/e₁)K₋. The matrix [[e₂, o₂], [o₁, e₁]] has the determinant 1 and the inverse [[e₁, −o₂], [−o₁, e₂]]; the formula for 𝒪(−q) follows as in v226 §3 (b). The bounds: |e₁ − 1| ≤ Σ_{n≥2 even} r^{n(n+1)/2}/(r²; r²)_n = 0.1792 at r = ½, and the sums for o₁, o₂ are 0.6893, 0.3362 (0.3807 is the sum over all n ≥ 1 for G(ip; p), a bound for both |o₂| and |e₂ − 1|).

(b) (a) with Theorem 237 (b), (c); |o₂(p)| ≤ C|p|².

(c) G(−i; q) = K₋/e₁ − (o₁/e₁)·g_i. Here |p| = e^{−π²/(m²t)} ≤ e^{−π²/((1+Λ₁²)t)}, e₁ = 1 + O(|p|³), |o₁/e₁| ≤ 2|p|, and |g_i| ≤ C·e^{Vσ/(2m²t)} (Lemma P267 (b) of v217 with J = 1). So |(o₁/e₁)g_i| ≤ C·e^{−Vσ/(2m²t)}·e^{−(π² − Vσ)/(m²t)}, and the last factor is at most e^{−(π² − VΛ₁)/((1+Λ₁²)t)} ≤ Ct. Theorem 237 (c) gives the rest (σ ≥ tan(π/12) is arg τ ≥ π/12, and |τ| ≤ ½ for small t). The statement for g_i is the complex conjugate.

(d) o₁/e₁ = i·p·(1 + O(|p|²)) and g_i = (2/√3)^{1/2}e^{iV/(2τ)}(1 + O(|τ|)) (Lemma P267 (b)); K₋/e₁ is smaller than p·g_i by the factor C·e^{−(Vσ − π²)/(m²t)} ≤ e^{−(VΛ₂ − π²)/((1+Λ²)t)} ≤ Ct. ∎

*Remarks.* 1. (b) is Observation M93 of v226 as a statement about ratios: G(−i; q)/G(i; q) = −o₁(p)/e₁(p) and 𝒪(−q)/G(i; q) = ½(1 + i)·𝒪(−p)/e₁(p), each up to C·e^{−V sin φ/(2|τ|)}/|G(i; q)|. Where |G(i; q)| ≥ c·e^{V sin φ/(2|τ|)} is known (fixed σ, Lemma P267 (b)), the relative error is e^{−V sin φ/|τ|}; on horocycles the size of G(i; q) is known only numerically. M93 itself contains more: that G(i; q) is e₁(p) times the series S₊, which is the open statement about K₊.

2. (c) and (d) describe the recessive function across the line σ = π²/V: its modulus is e^{−Vσ/(2m²t)} below and e^{(Vσ/2 − π²)/(m²t)} above. The exponent (Vσ/2 − π²)/(1 + σ²) is largest at σ = 38.92, where it is 0.00652. So the size of g_i on its small side is at most about e^{0.0066/t}, against the bound e^{0.035/t} of Lemma P267 (b) (heuristic as a uniform statement: (d) is proved for σ in a compact set only, because Lemma P267 is).

## 7. Numerics and remarks

`psi_star/v227/recessive.py`, 8 checks, 10 seconds. Part A is the certificate of Lemma P290 (b). Part B is numerical.

*The integral over ℒ′ against the series, and 𝔅_φ on the line* (B3; the integral by the trapezoidal rule from the product form of 𝔑, in double precision; K₋ from the series in balls; "max" over |λ| ≤ 14, which includes the part of ℒ′ below the real axis and the part with Re û < 0):

| \|τ\| | φ | \|p\| | K₋·e^{iV/(2τ)} from the series (→ (2/√3)^{1/2} = 1.07457) | integral/series − 1 | max \|𝔅_φ − 1\|/\|τ\| on ℒ′ |
|---|---|---|---|---|---|
| 0.25 | 15° | 2.8·10⁻¹⁷ | 1.06034 + 0.02962i | 1.0·10⁻¹⁵ | 0.527 |
| 0.15 | 30° | 1.8·10⁻²⁵ | 1.06270 + 0.01634i | 4.3·10⁻¹⁵ | 0.257 |
| 0.20 | 60° | 1.9·10⁻¹¹ | 1.05190 + 0.01112i | 1.6·10⁻¹⁵ | 0.167 |
| 0.35 | 70° | 6.5·10⁻⁵ | 1.03595 + 0.01133i | 1.3·10⁻¹⁵ | 0.172 |
| 0.10 | 85° | 1.8·10⁻⁴ | 1.06121 + 0.00108i | 4.9·10⁻¹⁵ | 0.187 |
| 0.20 | 87.3° | 0.098 | 1.04964 + 0.00102i | 6.2·10⁻¹⁵ | 0.190 |

*Theorem 237 (c)* (B4; r = K₋/((2/√3)^{1/2}e^{−iV/(2τ)}); conj β₁ = 0.136319·i):

| \|τ\| | φ | \|p\| | \|K₋/K₊\| | \|r − 1\|/\|τ\| | \|r − 1 − conj(β₁)τ\|/\|τ\|² |
|---|---|---|---|---|---|
| 0.4, 0.2, 0.1, 0.05 | 60° | 4·10⁻⁶ to 10⁻⁴³ | 0.10 to 2·10⁻⁸ | 0.105, 0.118, 0.126, 0.131 | 0.084, 0.103, 0.118, 0.128 |
| 0.3, 0.2, 0.1, 0.05 | 85.99°, 87.33°, 88.66°, 89.33° | 0.1 (a horocycle) | 0.031 to 1.5·10⁻⁹ | 0.109, 0.116, 0.125, 0.130 | 0.090, 0.101, 0.116, 0.126 |
| 0.3 | 89°, 89.5° | 0.563, 0.750 | 0.031 | 0.1093, 0.1093 | 0.0901, 0.0901 |
| 0.5 | 15°, 89° | 5·10⁻⁹, 0.709 | 0.58, 0.12 | 0.109, 0.099 | 0.089, 0.075 |

The second coefficient of K₋ is conj β₁ at all 12 points, also at |p| = 0.75. At |τ| = 0.3 the modulus of r is 0.96726, 0.96721, 0.96721 for φ = 85.99°, 89°, 89.5°, while |p| goes from 0.1 to 0.75: no dependence on p is visible, and K₋·e^{iV/(2τ)} does not notice the approach to the imaginary axis, as one expects of a function that continues analytically across it.

*Remarks.*

1. **What the proof uses of the structure.** Three things make K₋ easy. Its integrand in the strip S_φ is 𝔑 = 𝔐/z̃₀, the Borel-summed integrand of Lemma P268 times a pure exponential, with no poles on or left of ℒ′. Its saddle 5π/3 is the mirror image (û → 2π − conj û) of the saddle π/3 of g_i; at 5π/3 the direction of τ is a direction of descent for every 0 < φ ≤ π/2 (h″(0) = (√3/2)·cos(φ − π/6)). And far up and far down the factor e^{πû/τ} repairs the growth that 𝔐 alone has in the strip: at φ = π/2, Im Ψ = y·(3π/2 − Re û) for y → +∞ and y·(π − Re û/2) for y → −∞, both of the right sign for 3π/2 < Re û < 2π.

2. **Why the same argument does not give K₊.** (i) K₊ = c₀∫_H 𝔐/(1 − z̃₀) du (Lemma P288 (b)). In S_φ the factor 1/(1 − z̃₀) restores the poles û = −2jτ·i, j ≥ 0, on the half-line from 0 perpendicular to L₀. The line through the saddle π/3 parallel to L₀ crosses that half-line at the distance (π/3)·cos φ from the saddle, and the poles are 2|τ| apart: on a horocycle (cos φ = ϰ|τ|) a fixed number of pole spacings, while the saddle region has the width |τ|^{1/2}. The poles between the contour H and a line through π/3 contribute residues that are not small. (ii) At û = π/3, Φ″ = −¾ − (√3/4)·i, and the directions of descent are φ/2 − π/3 < θ < φ/2 + π/6; the direction φ is among them only for φ < π/3. (iii) For the integral without the poles, K₊ + i·K₋ = c₀∫𝔐: at φ = π/2, Im Φ = −(y/2)·Re û → +∞ for y → −∞ in the strip, so 𝔐 grows downward on every line of the strip; and v226 (part C of its script) had excluded K₊ + i·K₋ as the Borel sum. So near the imaginary axis K₊ is not the integral of a Borel-summed integrand over one line. What was missing is an asymptotic statement for the dominant function G(i; q) = e₁(p)·K₊ + O(|p|²e^{−V sin φ/(2|τ|)}) that is uniform on horocycles; the proofs of v189 to v225 have constants that depend on the bound for σ. v228 supplies it by treating K₊ + i·K₋ on a fixed line of the direction π/12, with the Borel ray in that direction: the restriction to lines "of the strip" in (ii), (iii) came from tying the ray to the direction of τ.

3. **A determinant that does not help.** With the pair G(±iq; q) = Σ (±i)^m q^{m(m+3)/2}/(q²; q²)_m put K″₊ = e₂(p)·G(iq; q) − o₂(p)·G(−iq; q), K″₋ = o₁(p)·G(iq; q) − e₁(p)·G(−iq; q). Then K₊·K″₋ − K₋·K″₊ = −(e₁e₂ − o₁o₂)·(G(i; q)G(−iq; q) + G(−i; q)G(iq; q)) = −2 (Theorem 31 of v41 in p and in q; derivation, checked to 10⁻¹²² at two points, B5). One might hope to get the dominant K₊ from the recessive K″₋. But both products are of the order 1 (−1.07 − 0.54i and 0.93 − 0.54i at τ = 0.2e^{60°i}), so the identity determines K₊ only together with K″₊.

4. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| a line of descent for K₊ in the strip, in the direction of τ | at û = π/3 the direction φ is a direction of descent only for φ < π/3; poles of 𝔐/(1 − z̃₀) at the distance (π/3)cos φ from the saddle, spacing 2\|τ\| | remark 2; K₊ is open near the imaginary axis |
| K₊ from the determinant with G(±iq; q) | K₊K″₋ = −1.07 − 0.54i, K₋K″₊ = 0.93 − 0.54i at τ = 0.2e^{60°i} (B5) | both products of the order 1; no information on K₊ alone |
| the decay of 𝔑 in the sector Σ₂ from the growth of (z̃₀; p²)_∞ and the Gaussian alone | the exponent is −(r²/(2\|τ\|))·[cos(2ψ − φ) − cos²(ψ − φ)/(2cos φ)], negative bracket at ψ = φ for φ > 45° | the decay of 1/(z; Q)_∞ is needed too (then the bracket is ½cos(2ψ − φ) > 0); the proof uses Phragmén–Lindelöf instead |
| h″ ≥ c·e^{−\|λ\|} for all λ by one estimate | for λ·cos φ > π/3 the oscillating term changes sign; two regimes | (b) is certified on \|λ\| ≤ 20 only; beyond, (c) and the integral η |
| the certificate with balls for cos φ on boxes that touch φ = π/2 | the enclosure of cos on such a box reaches below 0 by 2 per cent of its width; times e^{Y} ≈ 6·10⁸ this is −0.56; 3 million boxes without success | cos φ, sin φ enclosed by their values at the ends of the box: 3170 boxes |
| the product (z; Q)_∞ in balls by repeated multiplication with Q, for arg τ = 87° | the radius grows by 1.285 per factor (rotation of a rectangle), all digits lost after 1200 factors | B3 uses logarithms in double precision; the series for G in the script take e^{−2τm} afresh for every m |
| φ below about 7.7° | h″ < 0 near λ = −(5π/3)cos φ (−0.065 at 7°, −0.37 at 5°) | Lemma P290 (b) is false there; (d) may still hold (remark 2 of §3) |

5. **For the second instance.** Lemma P288: the signs and powers of p in the translation by nπ, and the exchange of sum and integral. Lemma P289 (b): the continuation to the part of S_φ with Re û < 0 or Re û > 2π, and that Lemma P268 (c) of v218 gives the analyticity of 𝔅_φ there (the third column of the first table is a numerical test of exactly this). Lemma P290: an own enclosure of F, in particular near φ = π/2, and the formula for h″; (c) and the constant η. Lemma P291: that no pole lies in Σ₂; the lower bound for |(z; Q)_∞| outside the discs; the use of Phragmén–Lindelöf (opening φ, order 2). Theorem 237 (c): the cancellation of the odd terms and the constant −i·𝔞_s·F₂^{−1/2}. Corollary 92 (c), (d): the dependence on Lemma P267 (b) of v217. An own computation of some rows of the two tables.

---

## 8. Open

1. **K₊** (done in v228, Theorem 238 and Corollary 93, by another route than the two named below), that is the dominant function on horocycles: G(i; q) = e₁(p)·(2/√3)^{1/2}e^{iV/(2τ)}·(Σ_{j<J} β_jτ^j + O(|τ|^J)) uniformly for |p| ≤ p₀ < 1. With Corollary 92 this would prove the dual factor law of v48 §7 (𝒪(−q) carries 𝒪(−p) on the leading exponential) and Observation M93. A possible route: the contour H with the poles −2jτ·i treated as a sum of residues plus an integral over a line of S_φ; or the state integral of Proposition J of v43, whose contour has the direction of b and not of τ.
2. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemma P413, Lemma P414, Theorem 338.)* **K₋ to all orders and as a Borel sum.** Proved on $[-88^\circ, 268^\circ]$ with exact coefficients $\overline{\beta_j}$ and uniform Gevrey-1 bounds, yielding $K_-(\tau) = \mathfrak{S}_-^{B,\psi}(\tau)$ on $D(\psi, \frac{1}{2})$ for all $\psi \in (2^\circ, 178^\circ)$.
3. *(Resolved in `docs/addendum-v290.md`, 27 Dec 2026, Gemini Neon, not yet checked by a second instance: Lemma P412 & Theorem 338.)* **The directions below π/12**, and the continuation of K₋·e^{iV/(2τ)} across the imaginary axis: both $K_-(\tau)$ and $K_+(\tau)$ continue holomorphically to the entire $360^\circ$ cut plane $\mathbb{C} \setminus i\mathbb{R}_{\le 0}$ ($-\frac{\pi}{2} < \arg\tau < \frac{3\pi}{2}$), with uniform Gevrey-1 expansion of $K_-$ down to $-88^\circ$ and up to $+268^\circ$.
4. **The true size of the small half** uniformly in σ (remark 2 of §6): e^{0.0066/t} in place of e^{0.035/t} would need Lemma P267 (b) with constants uniform in Λ, which is item 1 again. Done in v228 (Corollary 93 (d)), for tan(π/12) ≤ |σ| ≤ 3.7·t^{−1/2}.

---

## Scripts

`psi_star/v227/recessive.py` with `run_log.txt` (Lemma P290 (b) in ball arithmetic; the numerical checks of §7; 8 checks, 10 seconds; python-flint, numpy, scipy; imports the engine of `psi_star/v214/large_orders.py` for β₁), `psi_star/v227/README.md`.
