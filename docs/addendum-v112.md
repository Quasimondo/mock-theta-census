# Mock theta search: addendum v112 (the uniqueness step for k = 2 needs no further hypothesis: the relation (†) of v108 is equivalent to the conjecture for the six series of k = 2)

Session of 3 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on an audit by another model (ChatGPT), confirmed by a third (Grok), of the sentence in v108 §2 that the hypotheses of the uniqueness argument (Lemma P70 of v93) "are not rechecked" for k = 2. The audit is right: nothing is left to check. This addendum records the statement and corrects the wording of v108 and of the consolidated document. It adds one point to the audit: the relation (†) is not only sufficient for the conjecture, it is equivalent to it, so it is the conjecture in another form and not a weaker statement.

**Independent check** (Claude Opus, 6 Dec 2026): the argument read and redone: P(mN₁) = m·[N₁ + z⁻¹W₁N₁(−1/z)] by Theorem 119 (W₂·m(−1/z) = m(z)·W₁, checked in my v108 check to 45 digits), and PΔ = 0 gives Δ = −W₂²Δ at the second application (the sign of (−1/z)⁻¹ included). Correct; nothing else is used. W₂² = 1 was checked for v99. No scripts: the argument is two lines of algebra, and W₂² = 1 was checked numerically for v99 (by the second model, to 3·10⁻³¹) and exactly in `psi_star/v108/exact.py`.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Corollary 10 is the argument that was read and redone.

Labels: **proved, given …**.

Notation of v108: Im z > 0, Q = e(z); N_k(z) the vector of negative halves of k; W_k the matrix of Theorem 108 of v99; Ψ_k = F − x⁻¹W_k·F(−1/x) the period function of the vector of k, with F(x) = −N_k(−x) for Im x < 0 (v99 §3); m(z) and ĉ(z) the matrix of theta quotients and the vector of remainders of the rule for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) (v108 §0); R̂ = m·N₁ + ĉ, the vector of the six rules (by v103, v105 and Theorem 103 of v96, which gives u₀, u₋₁ as the negative halves of k = 1).

---

## 1. The statement

**Corollary 10 (proved, given Theorem 119 of v108, Theorem 108 (c) of v99 and Theorem 103 of v96).** The relation

  (†)  ĉ(z) + z⁻¹W₂·ĉ(−1/z) = m(z)·Ψ₁(−z) − Ψ₂(−z)   for all z with Im z > 0

holds if and only if R̂ = N₂, that is, if and only if Observation M15 holds for the six series F₁(2, ℓ), A₃(2, ℓ), F₃(2, ℓ) (ℓ = 1, 2); this includes Observation M11 for k = 2. (R̂ = N₂ is Theorem 145 of v150, so (†) holds: Corollary 26 (d) there.)

*Proof.* For a vector g of six functions on the upper half plane put (Pg)(z) = g(z) + z⁻¹W₂·g(−1/z). By the definition of Ψ_k on the lower half plane, N_k(z) + z⁻¹W_k·N_k(−1/z) = −Ψ_k(−z) for k = 1, 2. By Theorem 119, W₂·m(−1/z) = m(z)·W₁, so

  (PR̂)(z) = m(z)·[N₁(z) + z⁻¹W₁N₁(−1/z)] + (Pĉ)(z) = −m(z)Ψ₁(−z) + (Pĉ)(z),   (PN₂)(z) = −Ψ₂(−z).

Hence (†) is the statement PR̂ = PN₂. P is injective: if PΔ = 0, then Δ(z) = −z⁻¹W₂·Δ(−1/z) for all z, and applying this at −1/z, Δ(−1/z) = z·W₂·Δ(z), so Δ(z) = −W₂²·Δ(z) = −Δ(z) by W₂² = 1 (Theorem 108 (c) of v99). So Δ = 0. ∎

*Remarks.*

1. **What the audit found.** The argument uses only that the upper half plane is mapped to itself by z ↦ −1/z and that W₂² = 1. No growth condition at the cusps, no expansion in Q, and not the behaviour under z ↦ z + 1. In v108 I had left this open out of caution; there was nothing behind it. W₂² = 1 with the factorisation into a 3 × 3 and a 2 × 2 cosine matrix is Theorem 108 (c) of v99, for all k; the audit rederived it.
2. **The general form.** With (Sg)(z) = z⁻¹N·g(−1/z) one has S² = −N². So g = Sg + ψ implies (1 + N²)g = ψ + Sψ; for N² = 1 this is Lemma P70 of v93. In the proof above N = −W₂.
3. **(†) is the conjecture.** Since P is invertible (its inverse is ½(1 − S′) with (S′g)(z) = z⁻¹W₂g(−1/z)), (†) carries exactly the information of R̂ = N₂. It is a restatement in which the unknown is the period function: ĉ = ½(1 − S′)[mΨ₁(−·) − Ψ₂(−·)]. A proof of (†) needs Ψ₂ on the lower half plane from another source than N₂, for instance its continuation from the upper half plane, where it is given by the positive halves, the q-hypergeometric series of Theorem 113.
4. **The other six series of k = 2.** Observation M15 has two series per component. The six not covered here (B₃(2, ℓ), B₁(2, ℓ), A₅(2, ℓ)) follow from the six above if the rule respects the linear relation A_α + B_α = Laurent polynomial, which is verified and not proved (`docs/blr-components-theorems-v1.md` §0.2 B (ii)).

---

## 2. Open

1. (†) of v108, equivalently Observation M15 for the six series of k = 2.
2. Independent check of v109 to v112.
