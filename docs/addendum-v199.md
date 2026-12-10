# Mock theta search: addendum v199 (the recurrence of the constant terms of v198 is proved; Observation M79 of v198 and Observation M78 of v196 for every k now follow from the case k = 1 of M78, two Hecke-type identities for σ and σ\*)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v198.md`. Task: a proof of Observation M78 of v196; here the statement (R) of v198.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v199/check_v199.py`, own code; the constant terms, cone sums, X_L, C and row sums of my check of v198; nothing from `recur.py`; exact; 4 seconds). The proofs of Lemma P212 (the substitution g_j, the telescoping with (P1), (P2), the case m = 0), Lemma P213, Theorem 209 (the operator 𝔇 and the reduction of (G4) to the Δ_i) and Corollary 60 were read, and Corollary 61 (the three equivalences and the implication for every k) was read; no gap. Numerically: (P1), (P2) and (G4)_i = Δ_i + (Q^{i+1} − Q)Δ_{i−1} symbolically; x̃_m from its definition as a constant term equals the sum over j (m ≤ 13), and Lemma P212 for m ≤ 12, below Q²⁷; Lemma P213 for i ≤ 10 below Q¹⁵; Theorem 209 for κ ≤ 12 with ỹ_κ from the constant terms, below Q²⁷; Corollary 60 for k ≤ 4, all ℓ and all rows r (40 identities) with W built from the two cone sums of (4, 3) and the recurrence, so with neither the lattice values V nor (H), below about Q²⁶; (H1) and (H2) in the explicit form against σ(−Q) and σ\*(Q²), and the quoted form of σ\*(−q) on the positive cone, below Q¹⁰⁰. All agree. So Observation M78 for every k now rests on (H) alone, as the text says; (H) is verified, not proved.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P212–P213, Theorem 209, and Corollaries 60–61. Symbolic verification of `(P1)`, `(P2)`, and `(G4)_i = Δ_i + (Q^{i+1} − Q)Δ_{i−1}`; exact constant-term checks of Lemma P212 (`0 ≤ m ≤ 14`), Lemma P213 (`0 ≤ i ≤ 12`), and Theorem 209 (`0 ≤ κ ≤ 14`) below `Q^{36}`; **Corollary 60 extended to `k = 5`** (all 70 row-sum identities built from the `(4, 3)` cone sums alone below `Q^{36}`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **literature**.

Notation of v198 and v149. s = Q^{1/2}; Θ, E, H_κ, CT as there; γ̃_n = Σ_{b=0}^{n−1} Q^{b(2n−1−b)/2} (γ̃₀ = 0), L̃(x) = Σ_{n≥1} γ̃_n xⁿ, ỹ_κ = Q^{κ/2}·CT[Θ·E·H_κ·L̃(sz)]. From v149: e_{m,j} = (1 − Q^{m+2j})(Q)_{m+j−1}/(Q)_j for j ≥ 1, e_{m,0} = (Q)_m for m ≥ 1, e_{0,0} = 2 (Lemma P126 there: CT[Θ·H_m·z^{m+2j}] = (−1)ʲQ^{j(j−1)/2}e_{m,j}); φ_{m,j} = (−1)ʲQ^{j(j+1)/2}[m + j; j] and φ_m(1) = Σ_{j≥0} φ_{m,j}. New here:

    x̃_m = Q^{m/2}·CT[Θ·H_m·L̃(sz)] = Q^m·Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·e_{m,j}·γ̃_{m+2j},        G̃_i = Σ_{l≥0} x̃_{i+l}/(Q)_l.

(H) is the pair of identities 𝒩⁻_{(2,1)} = σ\*(Q²), 𝒩⁻_{(0,1)} = σ(−Q) for the cone sums of (p, P) = (4, 3).

---

## 0. Summary

1. **Lemma P212 (proved; §1).** For every m ≥ 0: x̃_{m+2} = Q^{m+2}·x̃_m − Q·x̃_{m+1} + 2·Q^{m+2}·(Q)_m·φ_m(1). (For the first family, Lemma P127 (ii) of v149: the same without the term −Q·x_{m+1}.)
2. **Lemma P213 (proved; §2).** For every i ≥ 0: G̃_{i+2} + (Q + Q^{i+2})·G̃_{i+1} − Q^{i+2}·G̃_i = 2·Q^{i+2}·(Q)_i.
3. **Theorem 209 (proved; §2).** For every κ ≥ 0: ỹ_{κ+2} = (Q² + Q^{κ+2})·ỹ_κ + 2·Q^{κ+2}. This is (R) of v198. With ỹ₀ = 𝒩⁻_{(2,1)} and ỹ₁ = Q·𝒩⁻_{(0,1)} (v198, Corollary 59) all ỹ_κ are fixed by the two cone sums of (4, 3).
4. **Corollary 60 (proved, given Lemmas P135, P136 of v151; §3).** Let W₀ = −½𝒩⁻_{(2,1)}, W₋₁ = −½Q·𝒩⁻_{(0,1)} (cone sums of (4, 3)) and W_{−κ−2} = (Q² + Q^{κ+2})·W_{−κ} − Q^{κ+2}. Then for every k ≥ 1, 1 ≤ ℓ ≤ k, 1 ≤ r ≤ k + 1: Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[W] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r, β)}, the cone sums of (2k + 2, 2k + 1). No observation enters. By Corollary 21 of v144 the rows r = 1 and r = k + 1 are the rule of v101 with W in place of the lattice values: the rule produces the negative cone sums of the second family for every k from the two of k = 1. This is the counterpart of Theorem 146 of v151.
5. **Corollary 61 (proved; §3).** Equivalent: (i) (H); (ii) Observation M78 of v196 at k = 1; (iii) Observation M79 of v198. Given Corollary 21 of v144 and Lemmas P135, P136 of v151, each of them implies Observation M78 of v196 for every k.
6. **What is left.** (H): σ(−Q) = Σ_{|8n| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − 2n²} and σ\*(Q²) = Σ_{|8n+2| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − n(2n+1)} (verified below Q²⁰⁰ in v198). It is the counterpart of Theorem 103 of v96 for this family. Not proved here; proved in v200 (Corollary 62 there), from the size of ỹ_κ at large κ.

---

## 1. The recurrence of the moments

**Lemma P212 (proved).** For every m ≥ 0: x̃_{m+2} = Q^{m+2}·x̃_m − Q·x̃_{m+1} + 2·Q^{m+2}·(Q)_m·φ_m(1).

*Proof.* The formula for x̃_m as a sum over j is Lemma P127 (i) of v149 with γ̃ in place of γ (the proof there uses Lemma P126 only). All sums over j below converge in ℚ((Q)): the j-th term has order at least j(j + 1)/2 − 2j.

γ̃_{n+1} = 1 + Qⁿγ̃_n for n ≥ 0 (the term b = 0, and b → b + 1 in the others). Fix m, and write M = Q^m, X = Qʲ, g_j = γ̃_{m+1+2j}. Then

    γ̃_{m+2j} = (g_j − 1)/(MX²),      γ̃_{m+2+2j} = 1 + QMX²·g_j,      g_j = 1 + MX² + Q⁻¹M²X⁴·g_{j−1}  (j ≥ 1).

Let m ≥ 1 and ε_j = (−1)ʲQ^{j(j+1)/2}(Q)_{m+j−1}/(Q)_j. Then (−1)ʲQ^{j(j+1)/2} times e_{m,j}, e_{m+1,j}, e_{m+2,j} is ε_j times (1 − MX²), (1 − MX)(1 − QMX²), (1 − MX)(1 − QMX)(1 − Q²MX²), also for j = 0. So

    𝒞 := x̃_m − x̃_{m+1}/(QM) − x̃_{m+2}/(Q²M) = Σ_{j≥0} ε_j·c(X)·g_j − Σ_{j≥0} ε_j·d(X),
    c(X) = (1 − MX²)/X² − (1 − MX)(1 − QMX²) − QMX²(1 − MX)(1 − QMX)(1 − Q²MX²),
    d(X) = (1 − MX²)/X² + (1 − MX)(1 − QMX)(1 − Q²MX²).

Let S(X) = 1 + X − MX², Φ_j = ε_j·(1 − X)·S(X)/X² and Ψ_j = MX²·Φ_j. Since ε_{j+1} = −ε_j·QX(1 − MX)/(1 − QX), Φ_{j+1} = −ε_j·(1 − MX)·S(QX)/(QX). Two polynomial identities in X, M, Q (`recur.py`, check 1):

    (P1)   X²·c(X) = (1 − X)·S(X) + Q²M²X⁵·(1 − MX)·S(QX),
    (P2)   (1 − X)·S(X) − X²·d(X) + 2X²(1 − MX) = QMX³·(1 − MX)·S(QX).

(P1) says ε_j·c(X) = Φ_j − Q³M²X⁴·Φ_{j+1}, and Q³M²X⁴ is the factor Q⁻¹M²(QX)⁴ of g_j in g_{j+1}. Φ₀ = 0. So

    Σ_{j≥0} ε_j·c(X)·g_j = Σ_{j≥1} Φ_j·(g_j − Q⁻¹M²X⁴·g_{j−1}) = Σ_{j≥1} Φ_j·(1 + MX²).

(P2) says Φ_j·(1 + MX²) − ε_j·d(X) + 2ε_j(1 − MX) = Ψ_j − Ψ_{j+1} (for j = 0 too, with Φ₀ = 0). Summed over j ≥ 0: 𝒞 + 2·Σ_j ε_j(1 − MX) = Ψ₀ = 0. And ε_j(1 − MX) = (Q)_m·φ_{m,j}. So 𝒞 = −2(Q)_m·φ_m(1), which is the claim.

For m = 0: e_{0,j} = 1 + X for every j ≥ 0, e_{1,j} = 1 − QX², e_{2,j} = (1 − QX)(1 − Q²X²). The computation is the same with ε°_j = (−1)ʲQ^{j(j+1)/2} in place of ε_j(1 − X) and (P1), (P2) at M = 1 divided by 1 − X; Φ_j = ε°_j·S(X)/X², Ψ_j = X²Φ_j. Now Φ₀ = Ψ₀ = S(1) = 1 and g₀ = γ̃₁ = 1, so Σ_j ε°_j·c·g_j = Φ₀·g₀ + Σ_{j≥1} Φ_j(1 + X²) = −Φ₀ + Σ_{j≥0} Φ_j(1 + X²), and 𝒞 + 2φ₀(1) = −Φ₀ + Ψ₀ = 0. ∎

*How it was found.* A relation with coefficients free of j between x̃_m, x̃_{m+1}, x̃_{m+2} whose g-part telescopes against the two-step relation of γ̃: a linear system for the three coefficients and for a polynomial S of degree 2 (nine equations, six unknowns, one solution up to a factor). With x̃_m, x̃_{m+2} alone, as in Lemma P127 (ii) of v149, there is none.

## 2. The recurrence of the constant terms

**Lemma P213 (proved).** G̃_{i+2} + (Q + Q^{i+2})·G̃_{i+1} − Q^{i+2}·G̃_i = 2·Q^{i+2}·(Q)_i for every i ≥ 0.

*Proof.* By Lemma P212, G̃_{i+2} = Σ_l (Q^{i+l+2}x̃_{i+l} − Q·x̃_{i+l+1} + 2Q^{i+l+2}(Q)_{i+l}φ_{i+l}(1))/(Q)_l. With Q^l/(Q)_l = 1/(Q)_l − 1/(Q)_{l−1}: Σ_l Q^l x̃_{i+l}/(Q)_l = G̃_i − G̃_{i+1}. With (Q)_{i+l}/(Q)_l = (Q)_i·[i + l; i] and Lemma P127 (iii) of v149 (Σ_{m≥i} [m; i]Q^mφ_m(1) = Qⁱ): the third sum is 2Q²(Q)_i·Qⁱ. ∎

**Theorem 209 (proved).** ỹ_{κ+2} = (Q² + Q^{κ+2})·ỹ_κ + 2·Q^{κ+2} for every κ ≥ 0.

*Proof.* Lemma P128 (ii) of v149 holds with L̃ in place of L (its proof multiplies an identity of ℚ[w][z, z⁻¹][[s]] by Θ·L(sz) and takes the constant term; nothing of L is used but that it is a power series in sz without constant term): G̃_i = Σ_{κ=0}^{i} [i; κ](−1)^{i−κ}Q^{(i−κ)(i−κ+1)/2}·ỹ_κ. As in the proof of Lemma P129 of v149 let U(w) = Σ_κ ỹ_κ w^κ/(Q)_κ, e(w) = 1/(Qw)∞ = Σ_κ Q^κw^κ/(Q)_κ, V = U/e = Σ_i G̃_i wⁱ/(Q)_i, T f(w) = f(Qw), D = (1 − T)/w. Then D(w^κ/(Q)_κ) = w^{κ−1}/(Q)_{κ−1}, TD = Q⁻¹DT, Te = (1 − Qw)e, D(eV) = e·(D + QT)V.

The claim for every κ is (D² − Q² − Q²T)U = 2Q²·e, that is 𝔇V = 2Q² with

    𝔇 = (D + QT)² − Q² − Q²(1 − Qw)T = D² + (1 + Q)DT + Q²T² − Q² − Q²T + Q³wT.

The coefficient of wⁱ/(Q)_i in 𝔇V = 2Q² is

    (G4)   G̃_{i+2} + (1 + Q)Q^{i+1}·G̃_{i+1} + (Q^{2i+2} − Q² − Q^{i+2})·G̃_i + Q^{i+2}(1 − Qⁱ)·G̃_{i−1} = 2Q²·δ_{i,0}      (i ≥ 0).

Let Δ_i = G̃_{i+2} + (Q + Q^{i+2})G̃_{i+1} − Q^{i+2}G̃_i − 2Q^{i+2}(Q)_i. The left side of (G4) minus its right side is Δ₀ for i = 0 and Δ_i + (Q^{i+1} − Q)·Δ_{i−1} for i ≥ 1 (the inhomogeneous terms cancel: Q^{i+2}(Q)_i + (Q^{i+1} − Q)Q^{i+1}(Q)_{i−1} = 0; `recur.py`, check 1). By Lemma P213 every Δ_i is 0. ∎

## 3. Consequences

**Corollary 60 (proved, given Lemmas P135, P136 of v151).** The statement of §0 item 4.

*Proof.* By Theorem 209 and Corollary 59 of v198 (its second half: ỹ₀ = 𝒩⁻_{(2,1)}, ỹ₁ = Q·𝒩⁻_{(0,1)}, by Lemma P211 there), W_{−κ} = −½ỹ_κ = −½Q^{κ/2}CT[Θ·E·H_κ·L̃(sz)] for every κ. The W_{−κ} are power series of order at least κ: the two cone sums are power series (in the cone 4Y² − 3X² ≥ Y² ≥ 1, so the exponents (4Y² − 3X² + 3α² − 4)/96 are ≥ 0), so ord W₀ ≥ 0 and ord W₋₁ ≥ 1, and the recurrence keeps this. The proof of Theorem 208 of v198 (the parts "the row sums" and "the folding") uses of the sequence V only these two properties; the part "the collapse" there is the reading of the rows r = 1, k + 1 as the rule. ∎

**Corollary 61 (proved).** The statement of §0 item 5.

*Proof.* (i) ⟺ (ii): at k = 1 the rule is rule(F₂(1, 1)) = V₀ and rule(F₄(1, 1)) = −2Q⁻¹V₋₁ (v196 §4), and V₀ = −½σ\*(Q²), V₋₁ = −½Q·σ(−Q) (Corollary 57 (a) of v196). (i) ⟺ (iii): Corollary 59 of v198 and Theorem 209. If (i) holds then W = V in Corollary 60, since both sequences satisfy the same recurrence (Lemma P209 (i) of v196) with the same two first terms; the rows r = 1 and r = k + 1 are Observation M78 (v198, proof of Theorem 208). ∎

**(H) in explicit form.** With X = 8n + α, Y = 6ν + 1:

    (H1)   σ(−Q) = Σ_{|8n| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − 2n²},
    (H2)   σ*(Q²) = Σ_{|8n+2| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − n(2n+1)}.

The sum over the other cone of the lattice of (H1) is in the literature (Bringmann, Lovejoy and Rolen, Proposition 3.2 at k = 1; `recur.py` check 7): σ\*(−q) = 2·Σ_{n≥1, −n≤ν<n} (−1)^{n+ν}·q^{2n² − ν(3ν+1)/2}. So (H1) says that the form ν(3ν + 1)/2 − 2n² carries σ\*(−q) where it is negative and σ(−Q) where it is positive, as the form of Andrews, Dyson and Hickerson carries σ and σ\* (classical; from memory).

## 4. Numerics

`psi_star/v199/recur.py`, 1 second; exact; check 1 needs sympy.

| | statement | result |
|---|---|---|
| 1 | (P1), (P2); (G4)_i = Δ_i + (Q^{i+1} − Q)Δ_{i−1} | symbolic identities |
| 2 | Lemma P212, m ≤ 14 | exact below Q⁸⁰ |
| 3 | Lemma P213, i ≤ 14 | exact below Q⁸⁰ |
| 4 | G̃_i from the x̃ and from the constant terms ỹ_κ, i ≤ 12 | exact below Q⁸⁰ |
| 5 | Theorem 209, κ ≤ 10 | exact below Q⁸⁰ |
| 6 | ỹ₀ = 𝒩⁻_{(2,1)}, ỹ₁ = Q·𝒩⁻_{(0,1)} | exact below Q⁸⁰ |
| 7, 8 | σ\*(−q) on the positive cone (literature); (H2) in explicit form | exact below Q⁸⁰ |

Corollary 60 from the definitions: `psi_star/v198/rows.py` (k ≤ 5; there the first two terms are V₀, V₋₁, which agree with W₀, W₋₁ below Q²⁰⁰ by check 5 of `second.py`).

## 5. Remarks

1. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| Lemma P212 with two terms, x̃_{m+2} − c·x̃_m, as Lemma P127 (ii) of v149 | the linear system of §1 ("how it was found") with x̃_m and x̃_{m+2} only, S of degree 2: no solution | three terms are needed |
| (H) from the proposition of Bringmann, Lovejoy and Rolen by one linear map of the lattice | multiplication by 1 + √3 (norm −2) carries the positive cone of the lattice of F₄(1, 1) to the cone of (H2) with the right exponents, but the region n ≥ 1, −n ≤ ν < n goes to the directions between slopes −1/3 and 5/9, not −1/2 and 1/2; the lattice of (H2) is not invariant under 7 + 4√3 (W ≡ 1 mod 4 becomes W ≡ 3 mod 4) | a proof on this route needs the unit 97 + 56√3 or the conjugation as well, and the invariance of the signs; not done (derivation, not checked numerically) |

2. **Where the proof of M78 stands.** Everything that depends on k is proved. What is left is (H), which contains no k: two identities between σ, σ\* and sums over the lattice points of a cone. For the first family the corresponding step is Theorem 103 of v96, whose proof goes through the period relations of the Maass forms; for σ and σ\* the classical tools (Bailey pairs, or the arithmetic of Q(√3) together with the proposition of Bringmann, Lovejoy and Rolen) should be enough. v200 proves (H) in another way: the recurrence of Theorem 209 and the size of ỹ_κ at large κ.

## 6. Open

1. The check by the second instance.
2. (H): proved in v200 (Corollary 62 there).
3. From v198: the series of the second family that belong to the rows 2 ≤ r ≤ k.

## Scripts

`psi_star/v199/recur.py` with `run_log.txt` (8 checks, 1 second); `psi_star/v199/README.md`.
