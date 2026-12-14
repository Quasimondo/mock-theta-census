# Mock theta search: addendum v70 (the fifth-order laws that relate two different vectors: one free constant; φ₀, φ₁ at r = −1)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open items 2 and 3 of `addendum-v69.md` §4. Results: each of the two laws of Theorem 16 of v24 leaves exactly one free constant, with an explicit modular pair (Theorem 59), and one constant term fixes it (Theorem 60). The modular pair is the generator u of v69 (Corollary K). The functions φ₀(r), φ₁(r) stay bounded at r = −1, and this singles out the pair among all solutions of its own law (Theorem 61). Scripts and output are in `psi_star/v70/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v71/check_v70_71.py`, own code: Rogers–Ramanujan, η, E₂, the pair of Theorem 59, the series of Theorem 62 implemented from the text; nothing from `psi_star/v57`–`v71`; a spot check, 30 digits). Theorem 59: (H_F) for (A_h, B_h) and (H_Ψ) for (A_h, diag(1, −1)B_h) at τ = 0.3 + 0.8i, −1.2 + 0.7i, 2.1 + 1.1i (≤ 5·10⁻³⁰); the leading coefficients 3, 1 of A_h and 1, 2 of B_h. Theorem 61 numerically: φ₀(r) = 0.958, 0.990 and φ₁(r) = −0.915, −0.981 at r = −e^{−0.05}, −e^{−0.01}, tending to 1 and −1. Not checked: Theorem 60 and Corollary K beyond what the above implies; the proofs not read.

**Independent check, complete** (Claude Opus, 14 Dec 2026, `psi_star/v71/check_v70_full.py`, 30 digits, own code as in my spot check and in my check of v69; Ramanujan's fifth-order functions from their q-series, the Mordell integral of Theorem 17 of v24 by quadrature; nothing from `two_vector_laws.py`). This time the proofs of §1 and §2 were read line by line; no gap. **Lemma P31**: (a) and (c) at three τ (≤ 2·10⁻³⁰), the weight-2 law of ℰ under three elements of Γ₀(2), ℰ(τ₀) = 0 with ℰ′(τ₀) = 6.098 and h₁(τ₀) ≠ 0, and the leading terms of (b). **Lemma P32** for (A_h, B_h): the formulas for α_j, β_j rebuild A and B, the relations between α_j and β_j hold (≤ 7·10⁻²⁹), the leading coefficients of β₀, β₁ are b/12 and 5b, and α₁/h₁ = −20, α₀/(ℰh₁) = ⅔ are constant with c₁ = −30c₀, as in the proof of Theorem 59. **Theorem 60**: (F) and (Ψ) with the Mordell integrals at three τ, also with c·(A_h, B_h) added (c = 0.7 − 0.2i), all ≤ 3.4·10⁻³⁰; the leading coefficients 1, 1, 0, 1 and 2, 0, 1, −1. **Corollary K** (a) at three σ (≤ 3.8·10⁻³⁰); (b) follows from it and Theorem 60. **Lemma P33**: the turned integral equals α·L(r, α) at three α for both r (10⁻¹⁹ at α = 0.5 − 4i, where the original integral oscillates, otherwise ≤ 4·10⁻³¹), |α·L| ≤ C_r, and (α·L − C_r)/(π/3) = 0.254 and 0.001 at |α| ≈ 10⁴ for r = 1/5, 2/5, as in the table; the constant vector of Theorem 61 (b) is (1, −1) to 10⁻³⁰. No slips of mine in the mathematics.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **classical** (a textbook fact, quoted from memory and checked numerically here).

Notation of v24, v69. Im τ > 0, q = e^{2πiτ}, t = −2πiτ, σ = −1/τ, p = e^{πiσ}; q^a = e^{2πiaτ}, p^a = e^{πiaσ}; ps(x) a power series converging for |x| < 1. s_j = sin(jπ/5), K = (2/√5)·[s₂, −s₁; s₁, s₂] (a rotation), 𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂] = K·diag(1, −1). Ramanujan's fifth-order functions f₀, f₁, ψ₀, ψ₁, F₀, F₁, φ₀, φ₁ as in v24, and

  A^f = (q^{11/60}f₁(q), q^{−1/60}f₀(q))ᵀ,  B^F = (p^{−1/120}(F₀(p) − 1), p^{71/120}F₁(p))ᵀ,
  A^ψ = (2q^{11/60}ψ₁(q), 2q^{−1/60}ψ₀(q))ᵀ,  B^φ = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))ᵀ.

Theorem 16 of v24, with M = (M₁, M₀)ᵀ (the kernel integrals; by Theorem 17 of v24, M₁ = (60t/π)^{1/2}L(2/5, 10t), M₀ = (60t/π)^{1/2}L(1/5, 10t)), reads

  (F) A^f(τ) = M(τ) + 2(π/t)^{1/2}·K·B^F(σ),  (Ψ) A^ψ(τ) = −M(τ) + 2(π/t)^{1/2}·𝒮·B^φ(σ).

A pair (A, B) has the shape of these laws if A = (q^{11/60}ps(q), q^{−1/60}ps(q)) and B = (p^{−1/120}ps(p), p^{71/120}ps(p)); all four pairs above have it. The homogeneous laws are (H_F): A(τ) = 2(π/t)^{1/2}·K·B(σ) and (H_Ψ): A(τ) = 2(π/t)^{1/2}·𝒮·B(σ). The Rogers–Ramanujan functions 𝔤(z) = e^{−2πiz/60}G(e^{2πiz}), 𝔥(z) = e^{22πiz/60}H(e^{2πiz}), D = (1/2πi)·d/dz, η, E₂ = 1 − 24Σ nxⁿ/(1 − xⁿ), and

  ℰ(τ) = 2E₂(2τ) − E₂(τ),  h₁(τ) = η(2τ)³/η(τ)⁶,  ℰ̃(σ) = 2E₂(σ) − E₂(σ/2),  h̃₁(σ) = η(σ/2)³/η(σ)⁶.

Φ̃, u, ũ, Z, (H) as in v69, at the point τ′ = σ + 1, so that r = e^{πiτ′} = −p.

---

## 0. Summary

1. **Theorem 59 (proved; classical facts).** Let

     A_h(τ) = ⅔·h₁·[ℰ·(−𝔥, 𝔤) − 30·D(−𝔥, 𝔤)](τ),  B_h(σ) = (1/12)·h̃₁·[ℰ̃·(𝔥, 𝔤) + 60·D(𝔥, 𝔤)](σ).

   The pairs of the shape that satisfy (H_F) are c·(A_h, B_h), and those that satisfy (H_Ψ) are c·(A_h, diag(1, −1)·B_h), c a constant. A_h = (3q^{11/60}(1 + …), q^{−1/60}(1 + …)), B_h = (p^{−1/120}(1 + …), 2p^{71/120}(1 + …)).
2. **Theorem 60 (proved, given Theorem 16 of v24).** The solutions of (F) of the shape are (A^f + c·A_h, B^F + c·B_h), and those of (Ψ) are (A^ψ + c·A_h, B^φ + c·diag(1, −1)·B_h). Each of the four constant terms determines c. So Ramanujan's f₀, f₁, F₀, F₁ are the only power series with the law (F) and F₀(0) = 1, and ψ₀, ψ₁, φ₀, φ₁ the only ones with (Ψ) and ψ₀(0) = 0.
3. **Corollary K (proved; classical facts).** diag(1, −1)·B_h(σ) = (1/12)·diag(e^{πi/120}, e^{49πi/120})·u(σ + 1): the free solution is the generator u of v69. Of the solutions Φ̃ + E₁(Z)u + E₂(Z)Zũ of the law of v36, those that also have a partner at the cusp 1 in the sense of (Ψ) are Φ̃ + c·u.
4. **Theorem 61 (proved, given Theorems 16, 17 of v24 and Theorem 28 (i) of v36).** φ₀(r) → 1 and φ₁(r) → −1 as r → −1 inside the regions τ′ = 1 − 1/w, |Re w| ≤ c₀, and both are bounded there. Φ̃ is the only solution of its law (Theorem 28 of v36) and shape that is bounded near r = −1 in this sense; no other one is even O(e^{π·Im w/30}).
5. **The picture.** The law of v36 alone sees only the cusp ∞ of the theta group; its solutions are Φ̃ + E₁(Z)u + E₂(Z)Zũ (v69). The law (Ψ) ties the cusp 1 to ψ₀, ψ₁; then one constant is left. A constant term removes it. For the rule of v68 §0.4: on Γ₀(2) both cusps are seen here, but the bound from the Wronskian is attained (7/12 + 1/6 = 3/4), so the valence formula leaves room for exactly one solution, and it exists.

---

## 1. The homogeneous solutions

**Classical facts used.**

- **(RR)** as in v69: (𝔤, 𝔥)ᵀ(−1/z) = 𝒮·(𝔤, 𝔥)ᵀ(z), 𝔤·D𝔥 − 𝔥·D𝔤 = η⁴/5.
- **(E)** E₂(−1/z) = z²E₂(z) + 6z/(πi); for γ = (a, b; c, d) in the modular group E₂(γz) = (cz + d)²E₂(z) + 6c(cz + d)/(πi). η(−1/z) = (−iz)^{1/2}η(z).
- **(Γ₂)** The transformations τ → τ + 1 and τ → τ/(1 − 2τ) generate Γ₀(2) (as a group of transformations). It has index 3, the cusps ∞ and 0, and one class of elliptic points, of order 2, that of τ₀ = (−1 + i)/2. A function on the half-plane that is holomorphic, invariant under Γ₀(2), and holomorphic at both cusps in the local parameters q and p is constant.

**Lemma P31 (proved, given (RR), (E), (Γ₂), (V) of v68).**

- (a) ℰ(τ) = −½σ²·ℰ̃(σ) and h₁(τ) = 2^{−3/2}(−iσ)^{−3/2}·h̃₁(σ).
- (b) ℰ = 1 + 24q + …, ℰ̃ = 1 + 24p + …, h₁ = 1 + 6q + …, h̃₁ = p^{−3/8}(1 − 3p + …); h₁ has no zeros; ℰ has simple zeros at the points of Γ₀(2)·τ₀ and no others.
- (c) K·(𝔥, 𝔤)ᵀ(σ) = (−𝔥, 𝔤)ᵀ(τ) and K·(D(𝔥, 𝔤)ᵀ)(σ) = τ²·(D(−𝔥, 𝔤)ᵀ)(τ).

*Proof.* (a) 2E₂(−1/(σ/2)) − E₂(−1/σ) = 2[(σ/2)²E₂(σ/2) + 3σ/(πi)] − σ²E₂(σ) − 6σ/(πi) = −½σ²ℰ̃(σ). η(2τ) = η(−1/(σ/2)) = (−iσ/2)^{1/2}η(σ/2) and η(τ) = (−iσ)^{1/2}η(σ). (b) The expansions are read off. By (E), ℰ(γτ) = (cτ + d)²ℰ(τ) for γ in Γ₀(2) (the two extra terms cancel, because 2γτ = γ′(2τ) with lower left entry c/2). By (V) the orders of ℰ add up to 2·3/12 = ½; ℰ does not vanish at ∞, nor at the cusp 0 by (a); so its only zeros are simple zeros on the elliptic class. (c) (𝔥, 𝔤)ᵀ(σ) = [0, 1; 1, 0]·𝒮·(𝔤, 𝔥)ᵀ(τ), and K·[0, 1; 1, 0]·𝒮 = (4/5)·[0, −(s₁² + s₂²); s₁² + s₂², 0] = [0, −1; 1, 0] since s₁² + s₂² = 5/4. For the second, differentiate the first in τ (dσ/dτ = 1/τ²). ∎

**Lemma P32 (proved, given (RR)).** Let (A, B) have the shape and satisfy (H_F). Then

  A = α₀·(−𝔥, 𝔤)ᵀ + α₁·D(−𝔥, 𝔤)ᵀ (at τ),  B = β₀·(𝔥, 𝔤)ᵀ + β₁·D(𝔥, 𝔤)ᵀ (at σ),

with α₀, α₁ holomorphic on the half-plane and power series in q; β₀ = p^{−3/8}·ps(p), β₁ = p^{−3/8}·ps(p) with leading coefficients b/12 and 5b, where B₁ = p^{−1/120}(b + …); and

  α₀(τ) = √2·(−iτ)^{−1/2}·β₀(σ),  α₁(τ) = √2·(−iτ)^{−1/2}·τ²·β₁(σ).

*Proof.* The determinant of ((−𝔥, 𝔤), D(−𝔥, 𝔤)) is 𝔤D𝔥 − 𝔥D𝔤 = η⁴/5, without zeros. So α₀ = 5(A₁D𝔤 + A₂D𝔥)/η⁴ and α₁ = −5(𝔥A₂ + 𝔤A₁)/η⁴ are holomorphic, and all the products have the exponent 11/60 − 1/60 = 1/6 of η⁴ plus integers. In the same way β₀ = 5(B₂D𝔥 − B₁D𝔤)/η(σ)⁴ and β₁ = 5(𝔤B₁ − 𝔥B₂)/η(σ)⁴; here 𝔤(σ) = p^{−1/30}G(p²), 𝔥(σ) = p^{11/30}H(p²), η(σ)⁴ = p^{1/3}(1 + …), D𝔤 = −(1/60)𝔤(1 + …), so the terms with B₁ have the exponent −1/120 − 1/30 − 1/3 = −3/8 and those with B₂ the exponent 71/120 + 11/30 − 1/3 = 5/8. The leading coefficients follow. By (H_F), 2(π/t)^{1/2} = √2(−iτ)^{−1/2} and Lemma P31 (c): A(τ) = √2(−iτ)^{−1/2}[β₀(σ)·(−𝔥, 𝔤)ᵀ(τ) + τ²β₁(σ)·D(−𝔥, 𝔤)ᵀ(τ)]; compare coefficients. ∎

**Theorem 59 (proved, given (RR), (E), (Γ₂), (V)).** The pairs of the shape with (H_F) are c·(A_h, B_h). The pairs of the shape with (H_Ψ) are c·(A_h, diag(1, −1)·B_h).

*Proof.* (A_h, B_h) is a solution: by Lemma P31 (c), (a), K·B_h(σ) = (1/12)h̃₁(σ)[ℰ̃(σ)·(−𝔥, 𝔤)(τ) + 60τ²·D(−𝔥, 𝔤)(τ)] = (1/12)·2^{3/2}(−iσ)^{3/2}h₁(τ)·τ²·[−2ℰ·(−𝔥, 𝔤) + 60·D(−𝔥, 𝔤)](τ); multiplied with √2(−iτ)^{−1/2} = √2(−iσ)^{1/2} this is ⅓(−iσ)²τ²·h₁[−2ℰ(−𝔥, 𝔤) + 60D(−𝔥, 𝔤)] = A_h, since (−iσ)²τ² = −1. The shapes: A_h = ⅔(1 + …)[(−𝔥, 𝔤) − 30·(−(11/60)𝔥, −(1/60)𝔤)](1 + O(q)) = (3𝔥, 𝔤)(1 + O(q)); B_h = (1/12)p^{−3/8}(1 − 3p + …)·[(1 + 24p + …)(𝔥, 𝔤) + (11𝔥(1 + O(p²)), −𝔤(1 + O(p²)))], whose components are p^{−1/120}(1 + …) and (1/12)p^{−49/120}(24p + …).

Conversely let (A, B) be a solution of the shape, with α_j, β_j as in Lemma P32.

*α₁.* Put φ₁ = α₁/h₁, holomorphic on the half-plane and a power series in q. By Lemma P32 and P31 (a), φ₁ = √2(−iτ)^{−1/2}τ²β₁(σ)/(2^{−3/2}(−iσ)^{−3/2}h̃₁(σ)) = −4β₁(σ)/h̃₁(σ) (since (−iτ)^{−1/2} = (−iσ)^{1/2} and τ² = −(−iσ)^{−2}), a function of p, holomorphic at p = 0. So φ₁ is invariant under τ → τ + 1 and under σ → σ + 2, which is τ → τ/(1 − 2τ); by (Γ₂) it is a constant c₁.

*α₀.* First α₀(τ₀) = 0. Put β₀ as a function of σ; β₀(σ + 2) = e^{−3πi/4}β₀(σ). With σ₀ = −1/τ₀ = 1 + i we have −1/(τ₀ + 1) = σ₀ − 2. So (−iτ₀)^{1/2}α₀(τ₀)/√2 = β₀(σ₀) = e^{−3πi/4}β₀(σ₀ − 2) = e^{−3πi/4}(−i(τ₀ + 1))^{1/2}α₀(τ₀ + 1)/√2, and α₀(τ₀ + 1) = α₀(τ₀). Now (−iτ₀)^{1/2} = 2^{−1/4}e^{πi/8} and (−i(τ₀ + 1))^{1/2} = 2^{−1/4}e^{−πi/8}, and e^{−3πi/4}e^{−πi/8} = −e^{πi/8}. So α₀(τ₀) = −α₀(τ₀). Put φ₀ = α₀/(ℰh₁). It is meromorphic on the half-plane, a function of q, holomorphic at q = 0; and by Lemma P31 (a) φ₀ = 8β₀(σ)/(ℰ̃(σ)h̃₁(σ)), a function of p, holomorphic at p = 0. So φ₀ is invariant under Γ₀(2), holomorphic at both cusps, and its only possible poles are simple poles on Γ₀(2)·τ₀ (Lemma P31 (b)); it has none at τ₀, hence none. By (Γ₂) it is a constant c₀.

*The constants.* β₀ = (c₀/8)ℰ̃h̃₁ and β₁ = −(c₁/4)h̃₁ have the leading coefficients c₀/8 and −c₁/4, and by Lemma P32 these are b/12 and 5b. So c₁ = −30c₀, and (A, B) = (3c₀/2)·(A_h, B_h).

(H_Ψ): 𝒮 = K·diag(1, −1), so (A, B) satisfies (H_Ψ) if and only if (A, diag(1, −1)B) satisfies (H_F), and the shape is the same. ∎

*Remark (why one).* For a solution, 𝒲 = det(B, DB) has weight 3; by (V) on Γ₀(2) its orders add up to 3/4, and the shape forces at least 7/12 at σ = i∞ and 1/6 at τ = i∞. So there is no room for a zero, and both leading coefficients of A and of B are forced to be non-zero. Verified: det(B_h, DB_h) = (3/5)·η(σ)⁸/η(σ/2)².

**Theorem 60 (proved, given Theorem 16 of v24).** The pairs of the shape that satisfy (F) are (A^f + c·A_h, B^F + c·B_h); those that satisfy (Ψ) are (A^ψ + c·A_h, B^φ + c·diag(1, −1)·B_h). The leading coefficients (of q^{11/60}, q^{−1/60}, p^{−1/120}, p^{71/120}) are (1 + 3c, 1 + c, c, 1 + 2c) for (F) and (2 + 3c, c, 1 + c, −1 − 2c) for (Ψ).

*Proof.* The difference of two solutions satisfies the homogeneous law; Theorem 59. The leading coefficients of A^f, B^F are 1, 1, 0, 1 and those of A^ψ, B^φ are 2, 0, 1, −1 (ψ₀(q) = q + …, φ₁(−p) = −p + …). ∎

**Corollary K (proved, given (RR) and the classical relations θ₃ = η𝔣², θ₄ = η𝔣₁², θ₂ = η𝔣₂², 𝔣₁(z) = η(z/2)/η(z), θ₂⁴ + θ₃⁴ = ℰ̃, and the behaviour of 𝔣, 𝔣₁, 𝔣₂, θ₃ under z → z + 1).**

- (a) diag(1, −1)·B_h(σ) = (1/12)·D₀·u(σ + 1) with D₀ = diag(e^{πi/120}, e^{49πi/120}), and B^φ(σ) = D₀·Φ̃(σ + 1).
- (b) (given Theorems 57 of v69, 16 of v24) Let v = Φ̃ + E₁(Z)u + E₂(Z)Zũ. There is an A of the shape such that (A, D₀·v(σ + 1)) satisfies (Ψ) if and only if E₁ is constant and E₂ = 0.

*Proof.* (a) u = θ₃χ₀𝔣⁹·g̃ + 60θ₃^{−3}𝔣⁹·Dg̃ with g̃ = (𝔥, −𝔤). At σ + 1: g̃(σ + 1) = diag(e^{22πi/60}, e^{−2πi/60})·g̃(σ); θ₃(σ + 1) = θ₄(σ); 𝔣(σ + 1) = e^{−πi/24}𝔣₁(σ), 𝔣₁(σ + 1) = e^{−πi/24}𝔣(σ), 𝔣₂(σ + 1) = e^{πi/12}𝔣₂(σ), so χ₀(σ + 1) = (𝔣⁸ + 𝔣₂⁸)/𝔣₁⁸ = (θ₃⁴ + θ₂⁴)/θ₄⁴ = ℰ̃/θ₄⁴ (at σ). And θ₄^{−3}𝔣₁⁹ = η(σ/2)³/η(σ)⁶ = h̃₁. So u(σ + 1) = e^{−3πi/8}·diag(e^{22πi/60}, e^{−2πi/60})·h̃₁[ℰ̃g̃ + 60Dg̃](σ) = 12·D₀^{−1}·diag(1, −1)·B_h(σ). The second statement: r = −p and r^a = e^{πia}p^a. (b) By Theorem 60 the B of (Ψ) are B^φ + c·diag(1, −1)B_h = D₀[Φ̃ + (c/12)u](σ + 1); u and ũ are independent at every point outside Γ_θ·i. ∎

## 2. φ₀ and φ₁ at r = −1

**Lemma P33 (proved).** For Re α > 0 and r = 1/5, 2/5: α·L(r, α) = ∫₀^∞ e^{−3y²/(2α)}·[cosh((3r − 2)y) + cosh((3r − 1)y)]/cosh(3y/2) dy. So |α·L(r, α)| ≤ C_r and α·L(r, α) → C_r as |α| → ∞, where C_r = (π/3)[sec((3r − 2)π/3) + sec((3r − 1)π/3)].

*Proof.* In L = ∫₀^∞ e^{−3αx²/2}[cosh((3r − 2)αx) + cosh((3r − 1)αx)]/cosh(3αx/2) dx turn the ray to x = y/α. In the sector between the two rays, Re(αx²) ≥ |α||x|²cos(arg α) and αx has an argument between 0 and arg α, where cosh(3z/2) has no zeros and the quotient is bounded (|3r − 2|, |3r − 1| ≤ 7/5 < 3/2). On the new ray |e^{−3y²/(2α)}| ≤ 1, and ∫₀^∞ cosh(ay)/cosh(3y/2) dy = (π/3)sec(πa/3) for |a| < 3/2; dominated convergence. ∎

**Theorem 61.**

- (a) (proved) φ₀(r) → 1 and φ₁(r) → −1 as r → −1 along the radius.
- (b) (proved, given Theorems 16 and 17 of v24) Let r = e^{πiτ′}, τ′ = 1 − 1/w, |Re w| ≤ c₀, Im w ≥ 1. Then φ₀(r), φ₁(r) are bounded, and φ₀(r) → 1, φ₁(r) → −1 as Im w → ∞.
- (c) (proved, given in addition Theorem 28 (i) of v36) Let v have the shape of Φ̃ and satisfy the law of Theorem 28, with r^{1/120}v₁ and r^{−71/120}v₂ bounded on the set |Re w| ≤ ½, Im w ≥ 1. Then v = Φ̃.

*Proof.* (a) r = −ϱ: φ₀(r) = Σ (−1)ⁿϱ^{n²}(ϱ;ϱ²)ₙ, and for n ≥ 1 the term is at most ϱ^{n²}(1 − ϱ) ≤ 1/(n² + 1) and tends to 0; dominated convergence. The same for φ₁(r) = −Σ (−1)ⁿϱ^{(n+1)²}(ϱ;ϱ²)ₙ.

(b) τ = w, σ = τ′ − 1, r = −p. Since 𝒮² = 1, (Ψ) gives B^φ(σ) = ½(t/π)^{1/2}·𝒮·[A^ψ(w) + M(w)]. Here |q| = e^{−2π·Im w} and |t| ≤ 2π(Im w + c₀), so ½(t/π)^{1/2}A^ψ(w) → 0. By Theorem 17, ½(t/π)^{1/2}M = (√15/(10π))·(10t·L(2/5, 10t), 10t·L(1/5, 10t)), bounded by Lemma P33 and convergent to (√15/(10π))(C_{2/5}, C_{1/5}). 𝒮 is orthogonal and |p^a| → 1. So (φ₀(r), φ₁(r)) is bounded and converges to (√15/30)·𝒮·(sec(4π/15) + sec(π/15), sec(7π/15) + sec(2π/15))ᵀ. By (a), on Re w = 0, this vector is (1, −1).

(c) v − Φ̃ satisfies (H) of v69, and by (b) and the hypothesis it is bounded on that set. The proof of Theorem 58 (b) uses the bound only there, in the form |v| ≤ C·e^{π·Im w/30}. ∎

*Remarks.* (1) The limit in (b) gives [s₂(sec(4π/15) + sec(π/15)) + s₁(sec(7π/15) + sec(2π/15))]/(5√3) = 1 and [s₁(sec(4π/15) + sec(π/15)) − s₂(sec(7π/15) + sec(2π/15))]/(5√3) = −1; verified to 25 digits. (2) The approach is slow: 1 − φ₀(−ϱ) ≈ 1 − ϱ, and for r = 1/5 the integral α·L is within 3% of C_r only at α = 10⁴. (3) The bound of Theorem 58 (a), with the rate (log 2)²/4, is attained at r → +1; at r = −1 there is no growth at all.

## 3. Numerics

`psi_star/v70/two_vector_laws.py`, 30 digits.

| statement | result |
|---|---|
| (E), Lemma P31 (a), (c), θ₂⁴ + θ₃⁴ = ℰ̃, at three τ | below 2·10⁻²⁹ |
| ℰ(τ₀) = 0, ℰ′(τ₀) ≠ 0 | 4·10⁻³¹; 6.098 |
| (H_F) for (A_h, B_h) and (H_Ψ) for (A_h, diag(1, −1)B_h), at four τ | below 2·10⁻²⁹ |
| det(B_h, DB_h) = (3/5)η(σ)⁸/η(σ/2)² | below 3·10⁻³¹ |
| leading coefficients 3, 1 of A_h and 1, 2 of B_h | to 12 digits and more |
| (F), (Ψ) with the Mordell integrals at three τ; the same with c = 0.7 − 0.2i | below 10⁻³⁰; below 5·10⁻³⁰ |
| Corollary K (a) at three σ, u from the formulas of v69 | below 2·10⁻³⁰ |
| the constant vector of Theorem 61 (b) | (1, −1) to 25 digits |
| Lemma P33: the bound, and α·L → C_r at α = 50, 400 + 150i, 10⁴ | holds; differences (in units of π/3) 0.16, 0.02, 0.001 for r = 2/5 and 6.0, 2.8, 0.26 for r = 1/5 |
| B^φ against (Ψ) solved for it, at w = 2i … 60i and ±0.5 + iY | below 5·10⁻³¹ |
| φ₀, φ₁ at w = 60i (\|r\| = 0.949); at r = −0.9999 | 0.9567, −0.9116; 0.99990004, −0.99980007 |

## 4. Open items

1. An independent check of v70.
2. The same analysis for the other laws that relate two vectors: the third-order pair is done in v68 (Theorem 56 (ii)); the seventh order and the tenth order are not looked at.
3. Does (F) have a companion on the theta group, as (Ψ) has the law of v36 for (φ₀, φ₁)? For (F₀ − 1, F₁) at the nome p the natural group is different (p → −p changes the functions).
4. Unchanged: ψ₁\*; other finite sets of points closed under the continued law.

## Scripts

`psi_star/v70/two_vector_laws.py`, `run_log.txt` (complete output), `README.md`.
