# Mock theta search: addendum v75 (the other halves: f₁\*, f₀\* and the bilateral sum on the other side of the real axis)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 4 of `addendum-v72.md` §6 (item 3 of `addendum-v74.md` §4): the other halves F̌(−1) = f₁\*, F̌(−1/q) = f₀\* and the bilateral sum below the axis. Result: above the axis the two halves of the pair u, v differ by an explicit homogeneous solution of the pair's law, 𝔣^{−2}·D₊, so the other halves satisfy the same law (Theorem 70), and f₁\*, f₀\* are given by the same kernel and state integrals as ψ₁\*, ψ₀\* with the other halves of the pair in place of the pair (Lemma P44). Below the axis the two halves therefore have the same continued law and the same set of solutions. With the canonical solution the bilateral sum is 0 there and f₁\*, f₀\* become 2Ψ₁ and 2Ψ₀/Q, power series in Q with integer coefficients; in general the bilateral sum is a modular function times the Nahm sums R₀(Q), R₁(Q) (Theorem 71). At z = 1 the same statement is the known f₀° = −2ψ₀°, f₁° = −2ψ₁° of v53. Scripts and output are in `psi_star/v75/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v75/check_v75.py`, own code from the text; nothing from `halves.py`; a spot check). Exact to r⁸⁰: ϑ = (r;r²)∞(r⁴;r⁴)∞ = (r²;r²)∞/(−r;r²)∞ (the Weber form of Lemma P43); Lemma P43, 𝒰(−1) = ϑ̂A₁ and r𝒰(−r²) = −ϑ̂A₂, with the bilateral sums and A₁, A₂ of v39 from their definitions; ǔ = u − 𝒰(−1) and v̌ = v − 𝒰(−r²) from the stated single sums. Exact to Q⁴⁰: U₊ = (−Q;Q)∞·(R₀(Q), −Q·R₁(Q)) (Theorem 71). From my v72 series: 2Ψ₀/Q = 1 + 6Q + 21Q² + 64Q³ + … with integer coefficients (to Q¹⁸). Not checked: Theorem 70 (the law), Lemma P44 and the identities (I), (II) in the form ℳ·𝔟(−p), Theorem 71 beyond the frame identity; the proofs not read.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): the first part of open item 3 of §5 (a proof of Proposition U among q-series) is done in `addendum-v76.md`.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): the two series of Theorem 71 (d) have closed forms in `addendum-v77.md` (Theorem 75 and its corollary): they are the Laurent coefficients at z⁰, z¹ of a theta quotient in z, and Lambert-type series in the Rogers–Ramanujan sums. The freedom E(Z) of Theorem 71 is the constant of that quotient.

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order, or numerics), **definition**.

Notation of v39–v41 and v72, v73. Above the axis: Im τ > 0, r = e^{πiτ}, r̃ = e^{−πi/τ}, a prime means "at −1/τ"; U(z) = Σ_{n≥0} zⁿr^{n(n+1)}(−r;r²)ₙ, u = U(−1), v = U(−r²), w = (u, v)ᵀ; the law w(r) = N(τ) + M(τ)·w(r̃) (v39 §1); G(x) = Σ x^mr^{m(m+1)/2}/(r²;r²)_m; A₁, B₁, A₂, A₃ with the signs ε, ε′ of period 4; D₊ = r^{−1/12}(r²;r²)∞·(A₁, −A₂/r)ᵀ (v39 §3); 𝔣(τ) = r^{−1/24}(−r;r²)∞. For the functions of the census: F(z) = Σ zⁿq^{n(n+1)/2}(−q;q)ₙ, F̌(v) = Σ vⁿq^{n²+n}/(−q;q)ₙ, so F(−1) = ψ₁\*, q·F(−q) = ψ₀\*, F̌(−1) = f₁\*, F̌(−1/q) = f₀\*; R₀ = Σ (−1)ⁿq^{n²}/(q;q)ₙ, R₁ = Σ (−1)ⁿq^{n²+n}/(q;q)ₙ. Below the axis: x, Q, P, 𝒩, ℳ, U_±, X, Y, κ_±, σ^h, Z as in v72; G = ½𝔱V₋ + ½WV₊, s^h as in v67. New here:

  𝒰(z) = Σ_{n∈ℤ} zⁿr^{n(n+1)}(−r;r²)ₙ  (the bilateral sum; (−r;r²)_{−m} = r^{m²}/(−r;r²)_m),  𝔟 = (𝒰(−1), 𝒰(−r²))ᵀ,
  ǔ = Σ_{k≥0} (−1)ᵏr^{2k²+3k+1}/(−r;r²)_{k+1},  v̌ = Σ_{k≥0} (−1)ᵏr^{2k²+k−1}/(−r;r²)_{k+1},  w̌ = (ǔ, v̌)ᵀ = w − 𝔟,
  ϑ(r) = Σ_{n≥0} ε′ₙr^{n(n+1)/2} = (r;r²)∞(r⁴;r⁴)∞,  ϑ̂ = ϑ/(−r;r²)∞.

(ǔ and v̌ are minus the sums over n < 0 of the two bilateral series: the other halves of the pair.)

---

## 0. Summary

1. **Lemma P43 (proved).** 𝔟 = ϑ̂·(A₁, −A₂/r)ᵀ = 𝔣(τ)^{−2}·D₊(τ). The bilateral sum of the pair is a theta quotient times the vector of Nahm-type sums that spans the homogeneous solutions of the pair's law.
2. **Theorem 70 (proved, given Theorem 26 through Proposition S of v39).** 𝔟 = M·𝔟′, hence w̌(r) = N(τ) + M(τ)·w̌(r̃): the other halves of the pair satisfy the law of the pair, with the same kernel integrals N. In the scalar form of v41: the rigid coefficient μ₋ is the same for both halves, and the free coefficients are μ₊ and μ₊ − 2ϑ̂; that is, minus a sum of tails, plus ϑ̂ for one half and minus ϑ̂ for the other.
3. **Lemma P44 (proved, given Theorem Z and (B3) of v12).** For Im x > 0 and a = ½, ½ + x:

     F(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·u(−p) + p·I(a/b)·v(−p)],
     −F̌(1/z)/(2z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·ǔ(−p) + p·I(a/b)·v̌(−p)].

   So (ψ₁\*, F(−q)) = 𝒩 + ℳ·w(−p), (½f₁\*, f₀\*/(2q)) = 𝒩 + ℳ·w̌(−p), and the identities (I), (II) of v2 are ℳ·𝔟(−p) = ½θ₄(q)·(R₁(q), −R₀(q)/q).
4. **Theorem 71 (below the axis; proved, given Theorems 20, 37, 38 and Proposition Q).** The continued law is one and the same for the two halves; its solutions are G₁ = ½𝔱V₋ + ½(W + E(Z)s^h)V₊ (Theorem 53), and

     𝒩 + ℳ·G₁(−P) = (X + E(Z)·σ^h(Q))·U₊(Q) + Y·U₋(Q).

   - The rigid component Y is common to both halves.
   - If the two halves are continued with E and Ě, the bilateral sum becomes (E − Ě)(Z)·σ^h(Q)·U₊(Q), and U₊ = (−Q;Q)∞·(R₀(Q), −Q·R₁(Q)): a modular function times the same two Nahm sums, at Q, with R₀ and R₁ exchanged.
   - With the canonical solution for both (Theorem 54; **definition** of the other side): the bilateral sum is 0, and

       f₁\* ↦ 2Ψ₁ = −5Q − 16Q² − 41Q³ − 82Q⁴ − 153Q⁵ − 260Q⁶ − …,  f₀\* ↦ 2Ψ₀/Q = 1 + 6Q + 21Q² + 64Q³ + 150Q⁴ + 326Q⁵ + ….

   So the series 2Ψ₁, 2Ψ₀ of v72, which have integer coefficients as far as computed while Ψ₁, Ψ₀ have half-integers, are the other sides of f₁\*, f₀\*.
5. **The same at z = 1 (v53; proved there).** ψ₀° = −½A(Q²), f₀° = A(Q²), ψ₁° = −½Q·B(Q²), f₁° = Q·B(Q²): the bilateral sums f₀ + 2ψ₀, f₁ + 2ψ₁ of the classical points are modular forms, and their other side is 0. Theorem 71 says the same for the sign twist, where the bilateral sum θ₄·R is not modular.
6. **What this does not give.** A function "f₁\* below the axis" that is independent of a choice: as for ψ₁\*, the other side is the set of solutions of a law, with one canonical member. And the termwise image at 1/q of the single sum for the other half is not a solution (§3, Remark 2).

---

## 1. The bilateral sum of the pair

**Lemma P43 (proved).** For |r| < 1: 𝒰(−1) = ϑ̂·A₁(r) and 𝒰(−r²) = −ϑ̂·A₂(r)/r. With Weber's functions, ϑ̂·r^{1/12}/(r²;r²)∞ = 𝔣₁𝔣₂/(√2·𝔣) = 𝔣^{−2}, so 𝔟 = 𝔣(τ)^{−2}·D₊(τ).

*Proof.* The argument of Theorem 31 of v41, for the bilateral series and for j → +∞.

*Step 1 (the equation).* For all n ∈ ℤ, (−r;r²)ₙ = (−r;r²)_{n−1}·(1 + r^{2n−1}). Splitting this factor in every term and shifting n gives 𝒰(z) = z·r²·𝒰(zr²) + z·r³·𝒰(zr⁴), without the constant 1 of the one-sided series. (The negative half converges for every z ≠ 0: its terms are z^{−m}r^{2m²−m}/(−r;r²)_m.) With 𝒰_j = 𝒰(−r^{2j}), j ∈ ℤ:

  𝒰_j + r^{2j+2}·𝒰_{j+1} + r^{2j+3}·𝒰_{j+2} = 0.

*Step 2 (the solutions).* By step 3 of the proof of Theorem 31, h_j = (−i)ʲr^{−j(j+1)/2}G(i·rʲ) and h̄_j = iʲr^{−j(j+1)/2}G(−i·rʲ) satisfy the same recurrence, and they are independent (their Casoratian does not vanish, Theorem 31 (b)). The recurrence determines a sequence on ℤ from two consecutive values, so 𝒰_j = α·h_j + β·h̄_j with constants α, β.

*Step 3 (the constants).* For j → +∞, r^{j(j+1)/2}h_j = (−i)ʲ(1 + o(1)) and r^{j(j+1)/2}h̄_j = iʲ(1 + o(1)), since G(±i·rʲ) → 1. In r^{j(j+1)/2}𝒰_j the terms with n ≥ 0 are O(|r|^{j(j+1)/2}). The term n = −m, m ≥ 1, is (−1)^m·r^{2k²−k}/(−r;r²)_m with k = m − j/2, because 2m² − m − 2jm + j(j+1)/2 = 2k² − k. By dominated convergence:

  j = 2J:  r^{j(j+1)/2}𝒰_j → (−1)^J·Σ_{k∈ℤ} (−1)ᵏr^{2k²−k}/(−r;r²)∞ = (−1)^J·ϑ̂,
  j = 2J + 1:  r^{j(j+1)/2}𝒰_j → (−1)^J·Σ_{l∈ℤ} (−1)ˡr^{2l²−3l+1}/(−r;r²)∞ = −(−1)^J·ϑ̂

(Σ_k (−1)ᵏr^{2k²−k} = (r;r⁴)∞(r³;r⁴)∞(r⁴;r⁴)∞ = ϑ by Jacobi's triple product; the second sum is −ϑ by l → 1 − l). A solution γh_j + δh̄_j with r^{j(j+1)/2}(γh_j + δh̄_j) → 0 has γ = δ = 0. So α + β = ϑ̂ and −i(α − β) = −ϑ̂: α = ½(1 − i)ϑ̂, β = ½(1 + i)ϑ̂.

*Step 4.* 𝒰₀ = ϑ̂·½[(1 − i)G(i) + (1 + i)G(−i)] = ϑ̂·A₁, because εₘ = Re((1 − i)iᵐ). And 𝒰₁ = r^{−1}[−i·α·G(ir) + i·β·G(−ir)] = −(ϑ̂/r)·½[(1 + i)G(ir) + (1 − i)G(−ir)] = −ϑ̂·A₂/r, because ε′ₘ = Re((1 + i)iᵐ) and A₂ = Σ ε′ₘr^m·r^{m(m+1)/2}/(r²;r²)_m.

*The Weber form.* (−r;r²)∞ = r^{1/24}𝔣, (r;r²)∞ = r^{1/24}𝔣₁, (r⁴;r⁴)∞/(r²;r²)∞ = (−r²;r²)∞ = r^{−1/12}𝔣₂/√2, and 𝔣𝔣₁𝔣₂ = √2. ∎

Check: both identities are exact as power series to r³⁰⁰ (§4 line a).

**Theorem 70 (proved, given Theorem 26).** For Im τ > 0: 𝔟(τ) = M(τ)·𝔟(−1/τ), and w̌(r) = N(τ) + M(τ)·w̌(r̃).

*Proof.* D₊ = M·D₊′ (Proposition S (ii) of v39, which rests on Theorem 26), and 𝔣(−1/τ) = 𝔣(τ) (classical). So 𝔟 = 𝔣^{−2}D₊ solves the homogeneous law. Subtract from w = N + M·w′. ∎

**Corollary (proved).** In the notation of Theorem 31 of v41, 2u = μ₊A₁ + μ₋B₁ and 2r·v = μ₋A₃ − μ₊A₂ with μ₊ = ϑ̂ − 𝒯₊, 𝒯₊ = Σ ε′ₙr^{n(n+1)/2}·(tail)ₙ (v41 §3). Then 2ǔ = μ̌₊A₁ + μ₋B₁ and 2r·v̌ = μ₋A₃ − μ̌₊A₂ with

  μ̌₊ = μ₊ − 2ϑ̂ = −ϑ̂ − 𝒯₊.

So the two halves have the same rigid coefficient μ₋, and their free coefficients are −𝒯₊ ± ϑ̂: the mean of the two halves has the free coefficient −𝒯₊, a sum of tails alone.

---

## 2. The other halves of ψ₁\*, ψ₀\* through the same integrals

**Lemma P44 (proved, given Theorem Z and (B3) of v12).** For Im x > 0 and a with T = p·e^{2πia/x} = 1, in particular a = ½ and a = ½ + x:

  −F̌(1/z)/(2z) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·ǔ(−p) + p·I(a/b)·v̌(−p) ].

*Proof.* (Z↓) of v18: F̌(1/z) = −2i·P·e^{πia}·[J(a/b) − I(a/b)𝒢₀(T) + I((a+1)/b)𝒢₁(T)]. By (B3) of v12, at T = 1: I(a/b)𝒢₀(1) − I((a+1)/b)𝒢₁(1) = I(a/b)·F_b(p) − I((a−1)/b)·F_a(p), with F_a = p·𝒢₁(1) = Σ p^{2k²+3k+1}/(p;p²)_{k+1} and F_b = 𝒢₀(1) + F_a. Term by term ǔ(−p) = −F_a(p) and v̌(−p) = −F_b(p)/p (for the second: p^{2k²+k−1}·[1/(p;p²)_k + p^{2k+1}/(p;p²)_{k+1}] = p^{2k²+k−1}/(p;p²)_{k+1}). Divide by −2z = −2e^{2πia}. ∎

With the strip form of Theorem Z for F and the normalisation of v72 (which is that of Theorem Z; above the axis P₀ = P):

  (ψ₁\*, F(−q)) = 𝒩 + ℳ·w(−p),  (½f₁\*, f₀\*/(2q)) = 𝒩 + ℳ·w̌(−p),  (ψ₁\* − ½f₁\*, F(−q) − f₀\*/(2q)) = ℳ·𝔟(−p) = ½θ₄(q)·(R₁(q), −R₀(q)/q),

the last by identities (I), (II) of v2. So above the axis the state integrals map the vector 𝔣^{−2}D₊ at the nome −p to a theta function times (R₁, −R₀/q) at q. (Checks: §4 line c.)

---

## 3. Below the axis

Im x < 0. The pair's law and its solutions below the axis are those of 11.5, 11.6 of the consolidated document (v57–v67), at the nome R = −P.

**Definition.** For a solution G₁ of the continued law of the pair, Ψ[G₁](x) = 𝒩(x) + ℳ(x)·G₁(−P). By Lemma P44 and Theorem 70, Ψ[G₁] is at the same time a candidate for the other side of (ψ₁\*, F(−q)) and of (½f₁\*, f₀\*/(2q)): above the axis the two vectors are 𝒩 + ℳ·w(−p) and 𝒩 + ℳ·w̌(−p), with two solutions w, w̌ of one law, and below the axis that law has the solutions G₁.

**Theorem 71 (proved, given Theorems 20, 37, 38 and Proposition Q).**

- (a) For G₁ = ½𝔱V₋ + ½(W + E(Z)·s^h)V₊, E entire: Ψ[G₁] = (X + E(Z)·σ^h(Q))·U₊(Q) + Y(Q)·U₋(Q). These are all the candidates.
- (b) The U₋-component of every candidate is Y = (−Q;Q)∞·(½ + Λ): it is common to the two halves.
- (c) The difference of two candidates is (E − Ě)(Z)·σ^h(Q)·U₊(Q), and U₊(Q) = (−Q;Q)∞·(R₀(Q), −Q·R₁(Q)) with the Nahm sums R₀, R₁ of the census at the nome Q.
- (d) Among the candidates, Ψ[G] = X·U₊ + Y·U₋ is the only one whose U₊-component is a power series in Q without constant term (Theorem 63 (c)), and G is the solution of slowest growth (Theorem 54). Taking it for both halves:

    (ψ₁\*, F(−q)) ↦ (Ψ₁, Ψ₀),  f₁\* ↦ 2Ψ₁,  f₀\* ↦ 2Ψ₀/Q,  bilateral sum ↦ 0.

*Proof.* (a) Theorem 53 of v67 gives the solutions; Theorem 67 of v73 gives Ψ[G]; ℳ·(½E(Z)s^h·V₊)(−P) = ½E(Z)s^h(−P)·κ₊U₊ by Theorem 64, and ½κ₊s^h(−P) = σ^h(Q) (Theorem 63 (c) of v72, by Lemma P28 of v67). (b), (c): from (a), Lemma P39 and Lemma P37 of v73 (ν₀ = R₀(Q), ν₁ = R₁(Q) by definition). (d) Theorem 63 (c) and Theorem 54; the factors: −F̌(1/z)/(2z) is ½f₁\* at z = −1 and f₀\*/(2q) at z = −q, and q = 1/Q. ∎

*Remarks.*

1. **Above and below.** Above the axis the bilateral vector is ½θ₄(q)·(R₁(q), −R₀(q)/q): one fixed theta function times Nahm sums. Below it is (E − Ě)(Z)·σ^h(Q)·(−Q;Q)∞·(R₀(Q), −Q·R₁(Q)), with σ^h(Q)(−Q;Q)∞ = −¼ψ(Q)[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)³∞: a form of weight ½ times an arbitrary entire function of the Hauptmodul Z, times the same Nahm sums with the two indices exchanged. No choice of E − Ě is "the continuation" of θ₄: θ₄ has the unit circle as natural boundary, and the law does not prefer one. The value 0 is the one that the canonical solution gives, and the one that holds at z = 1.
2. **The sum of tails alone is not a candidate (proved).** Lemma P36 of v72 obtained X·U₊ + Y·U₋ as the termwise image at 1/q of the single sum of Theorem 32, with the two divergent theta sums replaced by 𝔐 and ½. One may ask whether the other half is the same image without these two replacements, that is, ±(𝔰·U₊ − 𝔨·U₋), a sum of tails alone. It is not: the U₋-component would be ∓𝔨 = ±(−Q;Q)∞Λ, and by (b) it must be Y = (−Q;Q)∞(½ + Λ); Λ = O(Q²), so neither sign fits. The term ½(−Q;Q)∞ of the rigid component is forced by the law, for both halves.
3. **Integrality.** 2Y = (−Q;Q)∞(1 + 2Λ) has integer coefficients (Lemma P39; proved), and X has integer coefficients as far as computed (v72 §3). The series ψ₁\*, f₁\* have integer coefficients; below the axis f₁\* goes to the integer series 2Ψ₁ (as far as computed) and ψ₁\* to half of it.
4. **The classical points.** At z = 1, q (v52, v53): ψ₀ ↦ −½A(Q²), f₀ ↦ A(Q²), ψ₁ ↦ −½Q·B(Q²), f₁ ↦ Q·B(Q²), with the false theta functions A, B of the Poincaré sphere. There the bilateral sums are modular forms, the law has one solution, and "the other half goes to −2z times the first half" is a theorem without a choice. (d) is the same relation for the sign twist.

---

## 4. Numerics (`psi_star/v75/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | ϑ = (r;r²)∞(r⁴;r⁴)∞; Lemma P43, both components; identities (I), (II) in the form used in §2; exact power series | true to order 300 |
| b | above the axis, τ = 0.3 + 0.9i, −0.4 + 1.1i, 0.8 + 0.7i (20 digits; N, M by quadrature, `psi_star/v39/twist.py`): w = N + M·w′; w̌ = N + M·w̌′ (Theorem 70); 𝔟 = M·𝔟′; 𝔟 = 𝔣^{−2}D₊; 𝔣(−1/τ) = 𝔣(τ) | ≤ 5·10⁻¹⁹ |
| c | above the axis, x = 0.3 + 0.8i, −0.2 + i: (ψ₁\*, F(−q)) = 𝒩 + ℳ·w(−p); (½f₁\*, f₀\*/(2q)) = 𝒩 + ℳ·w̌(−p) (Lemma P44); ℳ·𝔟(−p) = ½θ₄(R₁, −R₀/q) | ≤ 3·10⁻¹⁹ |
| d | below the axis, x = 0.3 − 0.6i, −0.4 − 0.7i (22 digits): Theorem 71 (a) for E = 0, 1, Z; U₊ = (−Q;Q)∞(R₀(Q), −Q·R₁(Q)); Z = −2^{−12}Q^{−1}(−Q;Q)∞^{−24} | ≤ 2.7·10⁻²³ |

---

## 5. Open items

1. Whether another principle selects E − Ě: for instance a law in the other variable (a → a + 1, where K and Ǩ of v29 solve the same first-order equation), or the behaviour of the bilateral sum at the cusps of the theta group.
2. The other halves for general z: (Z↓) of v18 holds for every a, but for T ≠ 1 the dual series 𝒢₀(T), 𝒢₁(T) are not at a fixed point of the law.
3. Unchanged: a proof of Proposition U among q-series; the Borel structure of the series of W at R = −1; whether the series 2Ψ₁, 2Ψ₀/Q are in the literature.
4. An independent check.

## Scripts

`psi_star/v75/halves.py [a b c d] [order]` (a: 2 seconds at order 300; b–d: 45 seconds), `run_log.txt` (complete output), `README.md`. Uses `psi_star/v39/twist.py`, `psi_star/v38/other.py` and `psi_star/v72/cusp1.py`.
