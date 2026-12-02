# The z-family and the minimal theory T_min (U(1) Chern–Simons theory with one chiral multiplet)

Written 30 Nov 2026 by Claude Fable 5.2 at Mario Klingemann's request, as a pointer for the knot question (`psi_star/knot/README.md`, README "Knots"). It proposes where the family 𝔉(z, y; q) sits among known objects: not at the figure-eight knot 4₁ or its sister m003 (two tetrahedra), but at the theory of which 4₁ is two copies. Scripts and output: `psi_star/tmin/`.

Labels: **literature (as read)**: taken from the papers through automated summaries of the PDFs on 30 Nov 2026, not from a full reading; conventions were not all visible (in particular Appendix D of [GKLSY] with the quantum dilogarithm). **derivation**: a short argument written here. **verified**: computed here. **proved (in the repo)**: a statement of an addendum. **from memory**: not looked up. **open**: a proposed test.

---

## 0. Summary

1. **The theory (literature, as read).** T_min = T_{−3/2,1}: a three-dimensional N = 2 U(1) gauge theory with Chern–Simons level −3/2 and one chiral multiplet of charge 1. Gang and Yamazaki [GY] conjecture that it has N = 4 supersymmetry in the infrared. Its partition function on the squashed three-sphere is a one-dimensional integral of one quantum dilogarithm times a Gaussian, with two parameters m and ν ([GKLSY] (3.12)). At m = 0, ν = ±1 it becomes the Lee–Yang topological theory: the partition function is an entry of the Lee–Yang modular S-matrix, (2/√5)·sin(2π/5) = 0.850651 in absolute value, and [GKLSY] find it independent of b to all orders in 1 − b.
2. **The match (derivation, verified in part).** The state integrals of the z-family, I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy, have this form, up to orientation (complex conjugation at real b). The saddle equations agree with 1/z = −e^{m + iπν}. So:
   - z = 1 and z = q are the two Lee–Yang points ν = ±1. Proposition M of v24 is the exact statement there: for every b the four state integrals are pure phases times (2/√5)·sin(2π/5) and (2/√5)·sin(π/5), the two entries of the Lee–Yang S-matrix.
   - z = −1, the sign twist with ψ₁\*, has the saddle of the superconformal point m = 0, ν = 0 (tetrahedron shape e^{iπ/3}, the R-charge 1/3 of [GY]). The exact map (item 6) puts the superconformal point at z = −q^{1/2} and the sign twist at the Lee–Yang point with fugacity −1.
3. **4₁ is two copies (literature, as read; verified at the level of the index).** [GY]: for the figure-eight knot complement with the longitude as boundary cycle the theory is T_{3/2,1} ⊗ T_{−3/2,1}. The index of T_{−3/2,1} is Σ_e I_Δ(e, e)·u^e. Verified here: its part of degree 0 in u is the series G₀ of 4₁, and the constant term in u of its square is the index of 4₁ at (0, 0), to q¹⁰. This explains why ψ₁\* has the volume and torsion of one tetrahedron, and why it grows like the Kashaev invariant of 4₁ at N = X/2.
4. **What ψ₁\* is in this picture (derivation, verified).** 𝔉(z, y; q) is one half of a bilateral sum of Nahm type with matrix K = 2:

     Σ_{n∈ℤ} zⁿ q^{n(n+1)/2} (y;q)ₙ = Σ_{k∈ℤ} w^k q^{k²}/(b;q)_k,  w = −1/(zy), b = q/y.

   K = 2 is the matrix of T_min as a half-index [GKS]. At y = 1 the half with n ≥ 0 is 1 and the other half is the Rogers–Ramanujan sum (the Lee–Yang character). At y = −q, z = 1 the two halves are Ramanujan's ψ₁ and ½f₁. The bilateral sum solves the homogeneous q-difference equation; each half solves it with an inhomogeneous term. So the mock theta functions of the family are half-sums of a half-index, and ψ₁\* is such a half at the sign twist.
5. **Consequence for the knot question.** The searches against G₀, G₁ of 4₁ compare ψ₁\* with blocks of the product of two copies. The objects to compare with are those of one copy: its blocks and half-indices, its Wilson-line sums, and the closed hyperbolic manifold of volume 1.01494 that [GY] attach to it. Tests are in §4.
6. **The tests, done 30 Nov – 1 Dec (§4).**
   - **The map is exact (verified to 10⁻²⁵).** With the dilogarithm of [GKLSY], Z(b̄, m, ν) = e^{−iπ/4}·e^{iπc²(1+2ν) + imc/b̄}·conj I_b(u), u = (1 + ν)(b + 1/b)/2 + im/(2πb), c = i(b̄ + 1/b̄)/2. So z = e^{−m}·(−q^{1/2})^{1+ν}: ν = −1 is z = 1, ν = +1 is z = q, and the superconformal point ν = 0 is z = −q^{1/2}. There, at b = 1, |I| = (2/√5)sin(π/5) = e^{−0.642965}, the free energy quoted in [GKLSY]. The sign twists z = −1 and z = −q are the two Lee–Yang points with the fugacity e^{−m} = −1.
   - **The half-index is R(q/z)**, R(w) = Σ wⁿq^{n²}/(q;q)ₙ: a theta quotient times R(q/z) solves the homogeneous equation of the family (verified); z = 1, q give H(q), G(q).
   - **The closed manifold is Vol3 = m007(3, 1)**, the (−6, −3/2) filling of the Whitehead link ([GTY], as read; checked with SnapPy). Its Chern–Simons invariant is 0, a multiple of π²/12 as on our side; the trace of its second-shortest geodesic is e^{∓iπ/3}, the value of the Wilson loop at the saddle.
   - **Its Witten–Reshetikhin–Turaev invariants are not values of the family in any simple way.** They were computed with tested code (r ≤ 70; the log has r ≤ 30); they vanish for odd r and are real. Against 2358 candidates built from 𝔉 at roots of unity there is no proportionality over Galois orbits. A second scan uses the form of the one known case, the Poincaré sphere, where 1 + ψ₀(ζ) = ξ(ξ − 1)·I(ξ), ξ = ζ^{−2} (checked): among 43 surgeries on the Whitehead link it finds the Poincaré sphere and nothing else. So the identification that the physics supports is for the state integral at z = −q^{1/2} (the partition function of the theory of Vol3), not for ψ₁\* as a quantum invariant of Vol3 at roots of unity.
   - **The adjoint torsion of Vol3 is the one-loop term of the family (T6; verified numerically).** From the gluing equations (three surgery descriptions) the adjoint Reidemeister torsion of Vol3 is ±√−3. On our side, at z = −q^{1/2}, I ~ e^{−iπ/4}·τ^{−1/2}·e^{S₀/ħ} with S₀ = 5π²/12 − iV and τ = 𝒮″/X = √−3 at the saddle X = e^{−2πi/3} (ratio 0.9975 − 0.025i at b² = 0.03 + 0.015i, the difference linear in ħ). So volume, Chern–Simons invariant and torsion of Vol3 are the first three terms of the family's expansion. The same holds for the integrals with Gaussian coefficient 2 and 3 against the Weeks and Thurston manifolds, with 2τ in place of τ. In all three cases the one-loop term is the derivative of the saddle polynomial at the saddle (for Vol3: 2X + 1, the derivative of X² + X + 1), and the multiple of τ is 2/|H¹(M; ℤ/2)|: the handle-gluing rule of Benini–Gang–Pando Zayas (arXiv:1909.11612, as read), whose printed examples for Weeks, Thurston and a surgery with ℤ/2 in the homology are reproduced by the torsions computed here. By the same paper the two saddles X = e^{±2πi/3} are all the vacua for Vol3.
   - **ψ₁\*, ψ₀\* are not refined or SO(3) invariants of Vol3 either, and growth explains why (T7).** The two refined invariants of Vol3 (one per class in H¹(M; ℤ/2)) and its SO(3) invariants at odd level were computed and scanned: no match (residuals above 0.5; the Poincaré sphere is found by the same scan). At q = e^{2πi/r} the family grows like e^{rV/(2π)}, where the invariants of a closed manifold are bounded by a power of r. That is the growth of a Kashaev invariant: ψ₁\* is a Kashaev-type sum with one q-factorial where the figure-eight knot has two.
   - **The Gieseking manifold (T8).** The manifold made of one ideal tetrahedron has established invariants with this growth, the Turaev–Viro invariants at the root of Chen and Yang. They are reproduced, and brought into three exact forms: a surgery on the figure-eight knot with two meridians; an average of the coloured Jones polynomials of 4₁ over all colours; and −1 + Σ_n (−1)ⁿt^{−n(n+1)/2}Σ_j [n j]_t² t^{j(j+1)}, which has the shape of ψ₁\* with the q-binomial coefficient squared. At e^{2πi/r}, 3ψ₁\* and TV_r agree in rate, power and constant, up to a twelfth root of unity e^{2πi(4−r)/12}; they differ at order 1/r, and there is no exact identity of the kinds tested.
   - **Weighted sums of coloured Jones polynomials (T9).** ψ₁\* is not a weighted sum of the J_N(4₁; h²) with monomial, Gaussian or parity weights (2775 sums against 136 family values, r = 17, 19, 23). What holds exactly is bilinear: for ζ of even order X, J_{X/2}(4₁; ζ) = (1/X)Σ_k 𝔉(ζ^k; ζ)·conj 𝔉(−ζ^k; ζ), the untwisted values of the family paired with the sign-twisted ones (Parseval).

---

## 1. The literature (as read)

- **[GY]** D. Gang, M. Yamazaki, *Three-dimensional gauge theories with supersymmetry enhancement* (first version: *An appetizer for supersymmetry enhancement*), arXiv:1806.07714.
  - T_{k,Q}: a U(1) vector multiplet with Chern–Simons level k and one chiral multiplet of charge Q; k ∈ ℤ + Q²/2.
  - Main claim: T_{−3/2,1} has N = 4 supersymmetry in the infrared; the R-charge of the chiral is 1/3 by F-maximization.
  - Dual descriptions: T_{∓3p²/2, p} (p ≠ 0) and T_{0,p} (p even, ≠ 0).
  - Index: I(u; x) = Σ_e I_Δ(e, e; x)·u^e = 1 − x − (u + 1/u)x^{3/2} − 2x² + …, with Σ_e I_Δ(m, e; x)u^e = Π_{r≥0} (1 − x^{r−m/2+1}u^{−1})/(1 − x^{r−m/2}u).
  - 3d–3d correspondence: for the figure-eight knot complement, boundary cycle the meridian: U(1) at level 0 with two chirals; boundary cycle the longitude: T_{3/2,1} ⊗ T_{−3/2,1}. The abelian theory itself is attached to a closed hyperbolic 3-manifold of volume Im Li₂(e^{iπ/3}) = 1.01494 (their references to Gang–Tachikawa–Yonekura and Gang–Yonekura; no name of the manifold in the part read).
- **[GKLSY]** D. Gang, S. Kim, K. Lee, M. Shim, M. Yamazaki, *Non-unitary TQFTs from 3D N = 4 rank 0 SCFTs*, arXiv:2103.09283, JHEP 08 (2021) 158.
  - (3.12): Z(b, m, ν) = ∫ dZ/(2πħ)^{1/2}·exp(−[Z² + 2Z(m + (iπ + ħ/2)ν)]/(2ħ))·ψ_ħ(Z), ħ = 2πib².
  - Vacuum equation (z − 1)e^{−m−iπν}/z² = 1; at m = 0, ν = ±1 its roots are (±√5 − 1)/2.
  - Degenerate limits b → 1, m = 0, ν → ±1: |Z| → ((5 + √5)/10)^{1/2} = 0.850651, the Lee–Yang S₀₀; corrections in (1 − b)ⁿ vanish to all orders. The Lee–Yang S-matrix has the entries ±0.850651 and ±0.525731.
  - (3.7): the index with the parameters η, ν; at ν = 0: 1 − q + (η + 1/η)q^{3/2} − 2q² + …; at ν → ±1: 1 + (−1 + η^{∓1})q + (−2 + η + 1/η)q² + …; at ν → ±1, η → 1 it is 1.
- **[GKS]** arXiv:2411.06081 (SciPost Phys. 19, 128), on Nahm sums as half-indices of U(1)ʳ Chern–Simons theories with r chirals.
  - Dirichlet conditions for the vector multiplet and deformed Dirichlet conditions for the chirals give I_half = Σ_{m∈ℕʳ} q^{mᵗKm/2}·(signs and fugacities)/((q)_{m₁}⋯(q)_{m_r}), with Nahm's A = K.
  - Rank 1: K = 2 is T_min (U(1)_{3/2} + Φ in their convention, dual to U(1)_{−3/2} + Φ); its characters are those of the Lee–Yang model M(2, 5). K = 1 is a unitary topological theory (the free fermion).
  - The half-index has an extra sign (−1)^{αm} from the choice of spin structure.
- **[OS]** *Line defect half-indices of SU(N) Chern–Simons theories*, arXiv:2403.03439, JHEP 06 (2024) 006.
  - Sums over the charges of Wilson lines of their half-indices, weighted by Λ^k ("grand canonical ensembles"), are Appell–Lerch sums, which have mock modular completions (for SU(N)_{−N}; for SU(2)_{−2} theta functions).
  - For SU(2)_{−5/2} with one fundamental chiral the half-index is G(q) and the Wilson line gives −q^{1/2}H(q).
- **[GTY]** arXiv:1706.06292, see T3 in §4.
- **[CY]** Q. Chen, T. Yang, *Volume conjectures for the Reshetikhin–Turaev and the Turaev–Viro invariants*, arXiv:1503.02547 (as read): the Turaev–Viro invariants of the Gieseking manifold, see T8 in §4.
- **[BGP]** F. Benini, D. Gang, L. A. Pando Zayas, *Rotating black hole entropy from M5-branes*, arXiv:1909.11612 (as read): the handle-gluing rule for closed manifolds and worked examples, see T6 in §4. **[GKY]** D. Gang, S. Kim, S. Yoon, *Adjoint Reidemeister torsions from wrapped M5-branes*, arXiv:1911.10718 (as read): the torsion of the figure-eight knot, see T6.
- **Not read:** Gang–Yonekura (the surgery descriptions); Dimofte–Gaiotto–Paquette (half-indices, boundary conditions); Beem–Dimofte–Pasquetti (holomorphic blocks); Creutzig–Garner–Go–Kim, arXiv:2603.17394 (boundary vertex algebras of T_min).

## 2. The dictionary

| z-family (this repo) | T_min | status |
|---|---|---|
| state integral I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy (v12) | Z(b, m, ν) of [GKLSY] (3.12) | verified (T1): equal up to conjugation and an explicit factor |
| x = b², q = e^{2πix}, p = e^{−πi/x} | ħ = 2πib², q = e^{ħ}, q̃^{1/2} | notation |
| saddle X(1 + X) = 1/z, z = e^{2πia}, u = a/b | vacuum equation (z_B − 1)e^{−m−iπν}/z_B² = 1 | derivation (a): X = −1/z_B, 1/z = −e^{m+iπν}; exactly z = e^{−m}(−q^{1/2})^{1+ν} (T1) |
| z = 1, z = q: Proposition M of v24 | m = 0, ν = ±1: Lee–Yang | proved (in the repo) against literature (b) |
| z = −q^{1/2}: shape e^{iπ/3}, volume 1.01494 | m = 0, ν = 0: the superconformal point, R-charge 1/3; the closed manifold Vol3 | verified (T1); literature (T3) |
| z = −1, −q: ψ₁\*, ψ₀\*, the same saddle | ν = ∓1 with e^{−m} = −1 | verified (T1) |
| dual series and Nahm sums of Theorem C (v12): I(u) bilinear in H(·; q) and H(·; p²), H(ζ; r) = Σ ζ^m r^{m²/4}/(r;r)_m | holomorphic blocks; block factorization | from memory (d) |
| bilateral sum B(z, y) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ | half-index with K = 2 and a flavour fugacity | derivation, verified (e) |
| 𝔉(z, y; q), ψ, f: the halves n ≥ 0 and n < 0 | half-sums of the half-index | derivation, verified (e) |
| kernel integral J(u): the integrand of I times 1/(1 + e^{2πy/b}) | a sum over Wilson loops, Σ (−1)ⁿ⟨W_n⟩ | from memory (f) |
| J_N(4₁) at N = X/2 has the growth of ψ₁\*(e^{2πi/X}) (`psi_star/knot/README.md`) | 4₁ ↔ T_{3/2,1} ⊗ T_{−3/2,1} | literature; verified for the index (g) |

**(a) The integrand.** With Y = 2πby: e^{−πiy²} = e^{Y²/(2ħ)} and 1/Φ_b(y) ≈ exp(−Li₂(−e^Y)/ħ), so I(u) has the exponent [Y²/2 − Li₂(−e^Y) + 2πiaY]/ħ and the saddle equation e^Y(1 + e^Y) = e^{−2πia}. If ψ_ħ(Z) ≈ exp(Li₂(e^{−Z})/ħ), the exponent of (3.12) is [−Z²/2 + Li₂(e^{−Z}) − Z(m + iπν)]/ħ, with the saddle equation (e^Z − 1)e^{−m−iπν}/e^{2Z} = 1, which is the vacuum equation quoted in §1. With Z = −Y − iπ the two exponents are negatives of each other up to linear terms, and the equations agree with 1/z = −e^{m+iπν}. The sign is an orientation: for real b and real y, |Φ_b(y)| = 1 and the complex conjugate of e^{−πiy²}/Φ_b(y) is e^{πiy²}Φ_b(y). The measures agree: dZ/(2πħ)^{1/2} = e^{−πi/4}dy. Not checked: the convention of ψ_ħ, and the shifts by ħ/2 in the linear term.

**(b) Lee–Yang.** Proposition M of v24: I(0) = e^{−πi/4}(2/√5)s₂·e^{−πi(b² + b^{−2})/30}, I(b + 1/b) = −e^{−πi/4}(2/√5)s₂·e^{−19πi(b² + b^{−2})/30}, I(1/b) = e^{−πi/4}(2/√5)s₁·e^{−πi(b² + 19b^{−2})/30}, I(b) = e^{−πi/4}(2/√5)s₁·e^{−πi(19b² + b^{−2})/30}, s_j = sin(jπ/5). The moduli at real b are (2/√5)s₂ = ((5 + √5)/10)^{1/2} = 0.850651 and (2/√5)s₁ = ((5 − √5)/10)^{1/2} = 0.525731, the entries of the Lee–Yang S-matrix, for every b. The points z = 1 and z = q differ by a factor q, as ν = 1 and ν = −1 do in the term (iπ + ħ/2)ν. The phase e^{−πi(b² + b^{−2})/30} is e^{−πi·c(b² + b^{−2})/12} with c = 2/5, the effective central charge of M(2, 5). So Proposition M proves, for all b, what [GKLSY] observe at b → 1 to all orders. (v24 proves it given classical identities; checked numerically there.)

**(c) The sign twist.** z = −1 gives X(1 + X) = −1, X = e^{±2πi/3}, the shape −X = e^{∓iπ/3}, and 1/z = −e^{m+iπν} gives m + iπν = 0. The exact map (T1 in §4): the superconformal point ν = 0 is z = −q^{1/2} (a = (1 + x)/2), half-way between z = 1 and z = q; z = −1 differs from it by a factor q^{1/2}, invisible at leading order, and is the point ν = −1 with e^{−m} = −1.

**(d) Blocks.** Theorem C of v12 writes I(u) as a finite sum of products of a series in q and a series in p² = q̃ (the function D of v24 is such a double sum, with exponents k²/4 and n²/2). This is the shape of a factorization into holomorphic blocks. The Nahm matrix ½ there and the matrix K = 2 of [GKS] are dual frames (A ↔ 1/A).

**(e) The bilateral sum (verified, `psi_star/tmin/bilateral.py`).** With (a;q)_{−k} = 1/(aq^{−k};q)_k: zⁿq^{n(n+1)/2}(y;q)ₙ = (−1/(zy))^k q^{k²}/(q/y;q)_k for k = −n, for all n ∈ ℤ. So B(z, y) = Σ_{k∈ℤ} w^k q^{k²}/(b;q)_k with w = −1/(zy), b = q/y. For y = −q: B(z) = zq·B(zq) + zq²·B(zq²), and 𝔉 satisfies the same with the term 1 added (v2). y = −q, z = 1: B = ψ₁ + ½f₁ (the combination f₁ + 2ψ₁ of v24 §2, which is modular). y → 1: 𝔉 = 1 and B = Σ_{k≥0} (−1/z)^k q^{k²}/(q;q)_k; at z = −1 this is the Rogers–Ramanujan G(q). Reading (from memory of the rules for half-indices): the denominator (b;q)_k with b ≠ q belongs to a boundary condition of the chiral with a free flavour fugacity; at b = q the sum truncates to k ≥ 0 and is the Dirichlet half-index of [GKS].

**(f) Wilson loops.** 1/(1 + e^{2πy/b}) = Σ_{n≥0} (−1)ⁿe^{2πny/b} where it converges, and e^{2πny/b} is the insertion of a Wilson loop of charge n on one of the two circles. So the kernel integral is formally an alternating sum over Wilson loops. [OS] find Appell–Lerch sums and mock modularity for such sums of half-indices in other theories; here the kernel integral at z = 1 is a Mordell integral (Theorem 17 of v24).

**(g) 4₁ (verified, `psi_star/tmin/index_tmin.py`).** From (3.7) of [GKLSY], expanded exactly to q¹²: the terms printed in the paper at ν = 0 and ν = ±1 are reproduced; the part of degree 0 in η at ν = 0 is G₀ = Σ (−1)ⁿq^{n(n+1)/2}/(q;q)ₙ² = 1 − q − 2q² − 2q³ − 2q⁴ + q⁶ + 5q⁷ + …; the constant term in η of the square of the index is 1 − 2q − 3q² + 2q³ + 8q⁴ + 18q⁵ + 18q⁶ + 14q⁷ − 12q⁸ − 52q⁹ − 106q¹⁰, the index of 4₁ at (0, 0), and the half-integer powers cancel. (`psi_star/knot/README.md` has the index of 4₁ and of m003 as Σ_k I_Δ(k, k)²; this is the same statement.)

## 3. What this explains

- **One tetrahedron.** ψ₁\* has the volume and the torsion of one regular ideal tetrahedron (`docs/related-ggmw.md` §2). T_min is one tetrahedron theory with a Chern–Simons level; 4₁ is two copies.
- **The Rogers–Ramanujan S-matrix at z = 1** (v24) is the Lee–Yang modular data of the topological twists of T_min. The fifth-order mock theta functions sit at the Lee–Yang points, as the half-sums of (e) and the dual series; their laws (Theorem 16) carry the Lee–Yang S-matrix.
- **Why ψ₁\* is not a combination of G₀, G₁.** G₀ is the neutral part of the index of one copy (g): a series with two Pochhammer symbols in the denominator, a bilinear object. ψ₁\* is a half-sum with a Pochhammer symbol in the numerator, an object of the trivial sector of one copy (`docs/related-ggmw.md`). This is a reason to expect no relation, not a proof.

## 4. The tests (30 Nov – 1 Dec 2026)

**T1. The map (done; verified, `map_check.py`).** Appendix D of [GKLSY] (as read): ψ_ħ(Z) = Π_{r≥1} (1 − q^r e^{−Z})/(1 − q̃^{−r+1}e^{−Z/b²}) for |q| < 1 and Π_{r≥1} (1 − q̃^r e^{−Z/b²})/(1 − q^{−r+1}e^{−Z}) for |q| > 1, q = e^{2πib²}, q̃ = e^{2πi/b²}.

- ψ_ħ(Z) = Φ_b(y) at Z = −2πb(y − c_b), c_b = i(b + 1/b)/2 (Im b² > 0; to 10⁻²⁵).
- For Im b² > 0 and real m, ν: Z(b̄, m, ν) = e^{−iπ/4}·e^{iπc²(1+2ν) + imc/b̄}·conj I_b(u), with c = c_{b̄} and u = (1 + ν)(b + 1/b)/2 + im/(2πb). Verified at four (b, m, ν) to 7·10⁻²⁶, with (3.12) integrated along Z = −2πb̄(y − c), y on a tilted line. Derivation: substitute Z = −2πb̄(y − c) in (3.12); the integrand becomes e^{iπ(y−c)² − 2πicν(y−c) − im(y−c)/b̄}·Φ_{b̄}(y), and conj(1/Φ_b(ȳ)) = Φ_{b̄}(y).
- So z = e^{2πiub} = e^{−m}·(−q^{1/2})^{1+ν}. The family at |q| < 1 is the theory at b̄ (at real b: the complex conjugate).
- ν = −1, m = 0: u = 0, z = 1. ν = +1, m = 0: u = b + 1/b, z = q. These are I(0) and I(b + 1/b) of Proposition M, of modulus (2/√5)s₂ = 0.850651 at real b.
- ν = 0, m = 0 (the superconformal point): u = (b + 1/b)/2, z = −q^{1/2}. At b = 1 this is u = b = 1/b, and Proposition M gives |I| = (2/√5)s₁ = 0.525731 = e^{−0.642965}; [GKLSY] quote the free energy F = 0.642965 (measured here: 0.52587 at b = 1 + 0.02i). For other b the value is not a pure phase times a constant (|I| = 0.458, 0.507, 0.515, 0.470 at b = 0.7, 0.85, 1.3, 1.6).
- z = −1 (ψ₁\*) is ν = −1 with e^{−m} = −1, and z = −q (ψ₀\*) is ν = +1 with e^{−m} = −1: the Lee–Yang points with the fugacity −1. They have the saddle of the superconformal point but are not it.
- **A point of the family not looked at before** (not found in the addenda): z = −q^{1/2}, with the series 𝔉(−q^{1/2}, −q; q) = Σ (−1)ⁿq^{n(n+2)/2}(−q;q)ₙ, the state integral I((b + 1/b)/2) and the half-index R(−q^{1/2}).

**T2. The index from the blocks (not done).** The index is computed (`index_tmin.py`); writing it as the pairing of Theorem C's blocks was not carried out. It is the standard factorization and would add little.

**T3. The closed manifold (done as far as stated; `vol3_snappy.py`, `wrt_whitehead.py`).**

- **Which manifold.** [GTY] (D. Gang, Y. Tachikawa, K. Yonekura, *Smallest 3d hyperbolic manifolds via simple 3d theories*, arXiv:1706.06292; as read): the three smallest closed hyperbolic manifolds correspond to U(1) with one chiral at the levels −5/2 (Weeks), −7/2 (Thurston) and −3/2 (the third smallest, the filling −6μ₁ + λ₁, −3μ₂ + 2λ₂ of the Whitehead link); their evidence is the volume from the b → 0 limit and geodesic lengths from loop operators. SnapPy: the (−6, 1), (−3, 2) filling of the closure of σ₁σ₂⁻¹σ₁σ₂⁻² is isometric to m007(3, 1) = Vol3, volume 1.0149416064, H₁ = ℤ/3 ⊕ ℤ/6; the mirror slopes give a manifold of volume 3.0193.
- **Chern–Simons invariant.** SnapPy: cs(Vol3) = 0 (24·cs = 0; Weeks 1.441, Thurston 1.849). On our side the saddle value at z = −1 and z = −q^{1/2} is −11π²/12 + i·1.0149416, and the prefactors of T1 change the real part by multiples of π²/12. So both sides are 0 modulo π²/12; of the three smallest manifolds only Vol3 has this.
- **Geodesics.** Vol3 has closed geodesics of complex length 0.8625546 ± 2.6806732i with 2cosh(ℓ/2) = e^{∓iπ/3} exactly. At the saddle X = e^{±2πi/3} the Wilson loop of charge 1 has the value −X = e^{∓iπ/3} (e^{−Z} in the variable of [GKLSY]). This is the kind of check [GTY] make for Weeks. The shortest geodesics (0.8314429 ± 1.9455308i, 2cosh(ℓ/2) = √2·e^{∓iπ/6}) and the third (1.3169579 + iπ, i√2) are not powers of X; which loop gives them was not determined.
- **Witten–Reshetikhin–Turaev invariants.** I_A(Vol3) (normalized to 1 on S³, A a primitive 4r-th root of unity) from the surgery description, with Habiro's formula for the coloured bracket of the Whitehead link. The code is tested: the formula against direct computation by cabling (colours up to (4, 3), 10⁻¹⁴); +1 and −1 on one component give surgeries on the figure-eight knot and the trefoil (10⁻³⁹); the chain for the rational slope (10⁻³⁹). Results: I = 0 for odd r; I is real at all Galois conjugates and I(−A) = (−1)^{r/2}I(A); at A = e^{2πi/4r}: 1.8478, 1.2679, −0.8504, −1.6352, 0.6394, 4.3704, … (r = 4, 6, 8, …); at a = A² = −e^{iπ/r} it oscillates with a growing envelope (−10.3, −12.4, −16.6, −24.0 at r = 16 … 22; about 100 at r = 70), with a pattern in r modulo 12.
- **Comparison with the family (negative).** For r = 8, 12, 16 and all Galois conjugates: is I proportional to Re, Im, |·|, |·|² or Re(·²) of 𝔉(z; q) with q = ±A^e (e = ±1, ±2, ±4, ±8) and z = ±A^k (|k| ≤ 8)? Of 2358 candidates the best has a relative spread of 0.82 in |I/c| (0 would be a match). The invariants of Vol3 are real with a pattern modulo 12 and are multiple sums; the values of 𝔉 are single sums with one growing saddle. No simple relation.
- **Calibration on the Poincaré sphere (verified, `wrt_scan.py`).** The first comparison only tests proportionality, and the known case is not of that form. With the Lawrence–Zagier function A(q) = Σ_{n>0} χ(n)q^{(n²−1)/120} (χ = +1 on 1, 11, 19, 29 and −1 on 31, 41, 49, 59 modulo 60): q(q − 1)·I(q) = 1 − ½A(q) for the Poincaré sphere W(−1, −1), with A at a root of unity as a radial limit (to 5·10⁻²⁸ at r = 5, 7, 8, 11); and Ramanujan's ψ₀ at a root of unity ζ of even order, a finite sum, is −½A(ζ^{−2}) (to 10⁻²⁸ for orders 4 … 14; v38 has ψ₀ ↦ −½A(Q²) as the other side). So

      1 + ψ₀(ζ) = ξ(ξ − 1)·I_{Σ(2,3,5)}(ξ),  ξ = ζ^{−2}:

  at the Lee–Yang point z = q the family computes the Witten–Reshetikhin–Turaev invariant of the Poincaré homology sphere. (The statement that mock theta functions give this invariant at roots of unity is in the literature, Lawrence–Zagier and Hikami, from memory; the check with independent code is new here.)
- **The scan with the calibrated form (negative).** For 43 surgeries M on the Whitehead link (integer and half- and third-integer slopes, among them Σ(2,3,7), surgeries on the figure-eight knot, Vol3 and its neighbours): is (q − 1)^h·I_M(q) = a₁A^{s₁} + a₂A^{s₂}·𝔉(z; ζ) on Galois orbits, with ζ = ±A^e (e = ±2, ±4), z = ±A^k (|k| ≤ 8), |s₁|, |s₂| ≤ 14, h = 0, 1, and the same (s₁, s₂) at r = 14, 16, 22? The Poincaré sphere is found (residual 4·10⁻⁸ in double precision, at ζ = A^{−2}, z = ζ, s₁ = −4, s₂ = −6, as it must). No other manifold matches any candidate; the smallest residual is 0.29. In particular ψ₁\* and ψ₀\* (z = −1, −ζ) are not the invariant of any of these manifolds in this form, and Vol3 matches nothing.
- **What stands.** By [GTY] and T1, conj I_b((b + 1/b)/2) is, up to the explicit prefactor, the three-sphere partition function of the theory attached to Vol3, so it is the candidate for the SL(2, ℂ) Chern–Simons partition function of Vol3. A test with independent data of Vol3 beyond the volume, the Chern–Simons invariant and one geodesic is the adjoint torsion against the one-loop term: done in T6, positive.

**T4. Half-indices (done; verified, `halfindex.py`).** R(w) = Σ wⁿq^{n²}/(q;q)ₙ satisfies R(w) = R(wq) + wq·R(wq²), and h(z) = [j(−qz; q)/j(z; q)]·R(q/z) solves h(z) = zq·h(zq) + zq²·h(zq²) (j(x; q) = (x;q)∞(q/x;q)∞(q;q)∞; to 10⁻³⁰). So the half-index of [GKS] with its fugacity is R(q/z) in the variable of the family: z = 1: R(q) = H(q); z = q: R(1) = G(q); z = −q^{1/2}: R(−q^{1/2}), with the sign of the spin structure; z = −1, −q: R(−q), R(−1), the sign-twisted Rogers–Ramanujan sums that the repo has had since v2 as homogeneous solutions at the sign twist. The Nahm sums A₁, B₁, A₀, B₀ of v39–v41 (matrix ½, signs of period 4) are the blocks in the dual frame; that relation was not written out.

**T5. Wilson loops (a remark, nothing computed).** Inserting e^{2πy/b} shifts u by 1/b, and J(u) + J(u + 1/b) = I(u) (v24 §2). So the kernel integral solves the first-order equation in the Wilson-loop charge whose formal solution is Σ_{n≥0} (−1)ⁿI(u + n/b). Whether the half-sums ψ, f are such sums in the sense of [OS] was not examined.

**T6. The adjoint torsion (done 1 Dec; verified numerically, `torsion_gluing.py`, `one_loop_check.py`).**

- **Our side (derivation, verified).** Take I_κ(u) = ∫ e^{−κπiy² + 2πuy}/Φ_b(y) dy at u = c(b + 1/b); the family is κ = 1, and c = ½ is the superconformal point z = −q^{1/2}. With Y = 2πby and ħ = 2πib² the integrand is exp(𝒮(Y)/ħ)·e^{cY}·(1 + O(ħ)), 𝒮(Y) = κY²/2 − Li₂(−e^Y) + 2πicY. Saddles: X^κ(1 + X) = e^{−2πic}, X = e^Y. The Gaussian integral gives
  I_κ ~ ±e^{−iπ/4}·τ^{−1/2}·e^{S₀/ħ}, τ = H·X^{−2c}, H = 𝒮″ = κ + X/(1 + X), S₀ = 𝒮(log X).
  For κ = 1, c = ½: X = e^{−2πi/3}, S₀ = 5π²/12 − iV (V = 1.0149416), H = √3·e^{−iπ/6}, τ = H/X = √−3. Numerically I·e^{−S₀/ħ}/(e^{−iπ/4}τ^{−1/2}) = 0.9908 − 0.1542i, 0.9940 − 0.0796i, 0.9962 − 0.0411i, 0.9975 − 0.0251i at b² = 0.2 + 0.1i, 0.1 + 0.05i, 0.05 + 0.025i, 0.03 + 0.015i; (ratio − 1)/ħ stays near −0.10 + 0.06i.
- **The torsion from gluing equations (formulas from memory, validated below).** For a cusped manifold with a curve γ on the cusp, Dimofte–Garoufalidis (arXiv:1202.6268): τ_γ = ±½·det(A·Δ_{z″} + B·Δ_z^{−1})·Π z_j^{f″_j} z″_j^{−f_j}, with A, B from the gluing equations (all edges but one, and the row of γ) and an integer flattening (f, f′, f″): f + f′ + f″ = 1, edge sums 2, meridian and longitude sums 0. For the closed manifold M(p, q): τ(M(p, q)) = τ_α/(4sinh²(ℓ/2)), where τ_α is the same expression for α = pμ + qλ at the shapes of the filled structure and ℓ is the complex length of the core geodesic (the surgery formula for the torsion; Porti). SnapPy supplies gluing equations, shapes and holonomies. Validation:
  - the figure-eight knot with the meridian: τ = ±√−3/2 (the value of Dimofte–Garoufalidis, from memory), for either choice of the dropped edge;
  - τ_λ/τ_μ = dv/du (u, v the logarithmic holonomies of μ, λ) at six incomplete structures of m004, m003, m007: agreement to 6 digits, the accuracy of the finite difference;
  - independence of the surgery description: Vol3 from m007(3, 1), m010(−1, 2), m207(1, 1); Weeks from m003(−3, 1), m003(2, 1); Thurston from m004(5, 1), m003(−2, 3) (SnapPy confirms the isometries). The values agree to 10 digits up to sign and complex conjugation (orientation).
  The version for parents with two cusps (the Whitehead link) gave inconsistent values and is not used.
- **Result.**

  | M | H₁ | τ(M) | (κ, c) | saddle X | D(−X) | Re S₀/π² | H·X^{−2c} |
  |---|---|---|---|---|---|---|---|
  | Vol3 | ℤ/3 ⊕ ℤ/6 | ±1.7320508076·i = ±√−3 | (1, ½) | e^{−2πi/3} | 1.0149416064 | 5/12 (cs = 0) | τ |
  | Weeks | ℤ/5 ⊕ ℤ/5 | 0.3161582497 ∓ 1.1172926499i | (2, 1) | −0.87743883 − 0.74486177i | 0.9427073628 | 1 − 2cs, cs = 0.06004307 | 2τ |
  | Thurston | ℤ/5 | ±(1.9053809827 + 0.5689947597i) | (3, 1) | −0.21944747 − 0.91447366i | 0.9813688289 | ½ + 2cs, cs = 0.07703818 | 2τ |

  The last column holds up to sign and conjugation, to 10⁻¹³; cs is SnapPy's Chern–Simons invariant (defined modulo ½), D the Bloch–Wigner function. For κ = 2, 3 the one-loop term was also checked on the integral: ratio → −1, the sign being the branch of the square root (−1.0110 + 0.0739i and −1.0158 + 0.0476i at b² = 0.05 + 0.025i, the difference linear in ħ). This fits the levels of [GTY], −(κ + ½) = −3/2, −5/2, −7/2 for Vol3, Weeks, Thurston; the map of T1 to the partition function was checked for κ = 1 only.
- **So:** for the family at z = −q^{1/2}, the expansion I ~ e^{−iπ/4}·τ^{−1/2}·exp(S₀/ħ) has −Im S₀ = vol(Vol3), Re S₀ = 5π²/12 with cs(Vol3) = 0, and τ = the adjoint Reidemeister torsion of Vol3 (verified; no derivation of the equality is given here, it is what the 3d–3d correspondence predicts). This is the test left open in T3, and it is positive.
- **The one-loop term is the derivative of the saddle polynomial (algebra; checked numerically at all roots).** With P(X) = X^{κ+1} + X^κ − e, e = e^{−2πic}: H·X^{−2c} = P′(X)·X^{1−2c}/e. So
  - Vol3: τ = ±(2X + 1), P = X² + X + 1: the torsion is √−3 because it is the derivative of the cyclotomic polynomial at its root;
  - Weeks: 2τ = 3X + 2, P = X³ + X² − 1 (discriminant −23);
  - Thurston: 2τ = X(4X + 3), P = X⁴ + X³ − 1 (discriminant −283).

  The product of H·X^{−2c} over all roots is 3, 23, 283. So τ(Vol3), 2τ(Weeks), 2τ(Thurston) are algebraic integers, and τ(Weeks), τ(Thurston) are not.
  This accounts for an observation: τ(Weeks) equals the torsion τ_μ of the 5₂ knot (m015) with its meridian, 0.3161582497 − 1.1172926499i, to 10 digits. The 5₂ knot has the same cubic field, and its torsion is (3ξ − 2)/2 with ξ = −X (Dimofte–Garoufalidis, from memory): the derivative of the same cubic at the same root. Why the two agree including the unit was not examined.
- **The factor 2 is the rule of [BGP] (literature, as read; reproduced here).** [BGP] (2.34): for a closed manifold the vacua of T_N[M] are the irreducible SL(N, ℂ) characters modulo tensoring with ℤ_N characters, and the handle-gluing operator is ℋ = (N/|Hom(π₁M, ℤ_N)|)·e^{−2S₁}, e^{−2S₁} the adjoint torsion. For N = 2 this is 2τ/|H¹(M; ℤ/2)|: 2τ for Weeks and Thurston, τ for Vol3, as found above. The reason given there: tensoring with a ℤ_N character is the one-form centre symmetry of the Chern–Simons theory, and the stabiliser of an irreducible connection is the centre, of order N. Before finding this I tested the factor on the surgeries 4₁(p) (`twisted_index_41.py`, 40 digits): all irreducible characters from the A-polynomial l + 1/l = m⁴ − m² − 2 − m⁻² + m⁻⁴ with m^p·l = 1; τ_λ = 2m² − 1 + 2m⁻² (as read in [GKY]: Gang–Kim–Yoon, *Adjoint Reidemeister torsions from wrapped M5-branes*, arXiv:1911.10718; it is √(17 + 4 tr λ), and 3 at the complete structure, as the gluing equations give); change of curve and the surgery formula as above. Verified:
  - the geometric character reproduces the gluing-equation torsion of m004(p, 1) for p = 5, 6, 7 to 10 digits. This checks `torsion_gluing.py` by a different route;
  - 4₁(5), the Thurston manifold, has exactly four irreducible characters, and H·X^{−2} = 2τ at each of the four roots of X⁴ + X³ − 1 (10⁻⁴⁰). The equality at the other roots follows from Galois conjugation; the content is that there are no further characters;
  - p = 5, 7, 9, 11 (H¹(M; ℤ/2) = 0): Σ_ρ (2τ)^{g−1} is an integer for g = 0, 2, 3, 4 (p = 5: 0, 1, 65, 97; p = 7: 0, −19, 321, 758), and Σ_ρ τ^{g−1} is not (p = 5: 0, ½, 16¼, 12⅛);
  - p = 6, 10 (H¹(M; ℤ/2) = ℤ/2; the characters m and −m differ by the character of order 2 and are counted once): Σ τ^{g−1} is an integer already (p = 6: 0, −6, 36, −39; p = 10: 0, −34, 102, 20609); the odd values exclude a further division by 2.

  So on these six manifolds the multiple of τ with integer power sums is 2τ/|H¹(M; ℤ/2)|: the power sums are the twisted indices Σ ℋ^{g−1} of [BGP], and integrality is what an index must have. The parameter c cannot produce the factor: changing c multiplies H·X^{−2c} by a power of X, a unit.
  **Agreement with the printed examples of [BGP] (verified, `twisted_index_41.py`).** Their variable is z = −1/X and their w = 2e^{−2S₁} is ∓H·X^{−2}:
  - 4₁(5): Bethe equation z⁴ + z − 1 = 0, w = (3z − 4)/z², w⁴ + w³ − 32w² + 283 = 0, indices 0, 4, −1, 65, −97 for g = 0, …, 4. Here: X⁴ + X³ − 1 = 0, 2τ = X(4X + 3) = −w, power sums 0, 4, 1, 65, 97, product 283.
  - Weeks: z³ − z + 1 = 0, w = (2z − 3)/z, w³ − 3w² − 23 = 0. Here: X³ + X² − 1 = 0, 2τ = 3X + 2 = w.
  - 4₁(6): three classes under ℤ/2, indices 0, 3, 6, 36, 39 up to sign. Here: 0, 3, −6, 36, −39 with τ.
  - The filling (−6, −3/2) of the Whitehead link (this is Vol3): H₁(M; ℤ/2) = ℤ/2, and the two geometric connections are the classes. So the two saddles X = e^{±2πi/3} of the family are all the vacua, and ℋ = τ = ±(2X + 1).

  So the torsions computed here from gluing equations agree with [BGP] in absolute normalisation, and what T6 adds is the statement for the family: its integral at z = −q^{1/2} has exactly this one-loop term.
  A correction: an earlier version of this paragraph reported the prefactor of [GKY] (20), read through a summary, as |Hom|/N. [BGP] (2.34), (2.35) have N/|Hom| for the twisted index (and |Hom|/N for the superconformal index); with N/|Hom| the examples above come out as printed. I take the earlier reading to be an error of the summary; the printed page of [GKY] was not checked.
  Open: p divisible by 4, where a character is fixed by m → −m (not treated here).

**T7. Refined and SO(3) invariants of Vol3 (done 1 Dec; negative, with a reason; `refined_vol3.py`).**

- **Why.** The scans of T3 used the full invariant. Vol3 has H¹(M; ℤ/2) = ℤ/2, so the surgery sum splits by the parity of the colours (refined invariants; Kirby–Melvin, Blanchet, from memory), and for odd r there is the SO(3) invariant (all colours even), which depends on q = A⁴ only. The hyperbolic points of the family are the sign-twisted ones, so these were the candidates left.
- **The pieces (verified).** Vol3 = W(−6; −2, −2): the Whitehead link with framing −6 on one component, −2 on the other and −2 on a meridian of the latter. The linking matrix is even; the admissible parities are (even, even, even) and (odd, even, even), odd on the component with framing −6. For r = 8, …, 16 these two sums are the only nonzero ones of the eight, and they add up to the full invariant (10⁻²⁹). For r ≡ 0 mod 4 they are complex conjugates; for r ≡ 2 mod 4 both are real. For odd r the full invariant vanishes (T3) and the SO(3) invariant does not; it is real.
- **Scans (negative).**
  - Each refined piece against the calibrated form of T3, for r ∈ {10, 14, 22} and for r ∈ {8, 16, 20}: smallest residual 0.53.
  - The SO(3) invariant on the Galois orbits for r = 11, 13, 17, 19, 23 against a₁h^{s₁} + a₂h^{s₂}·P·𝔉(z; Q), h = q^{1/2}, Q = ±h^e (e = ±1, ±2, ±4), z = ±h^k, P from a short list, T or (q − 1)T: smallest residual 0.62. Control: the same scan finds the Poincaré sphere (1.4·10⁻⁸), through the regularised value of ψ₀ at the odd-order root q^{−1/2}.
  - The regularised value: at Q of odd order r and z^r = ±1 the terms satisfy a_{n+r} = 2z^r·a_n, and S_r/(1 − 2z^r) is the radial limit (ψ₁\* at e^{4πi/r}, r = 5, 7: the difference is 10⁻³ at ε = 1/3200 and linear in ε).
- **The reason is growth (verified numerically; the general bound from memory).**

  | | at q → 1: e^{2πi/r} | at the second root e^{4πi/r} | near −1: −e^{2πij/r} |
  |---|---|---|---|
  | ψ₁\*, ψ₀\* | exponential: log grows by 0.1787, 0.1714, 0.1686 per unit (order 20 → 80), tending to V/(2π) = 0.1615; fits r^{1/2}e^{rV/(2π)} | exponential, rate V/(4π) | no exponential growth (log between 1.9 and 3.3 for r = 21, …, 101, j = 1, 2) |
  | SO(3) invariant of Vol3 | no exponential growth: 4.36, −18.3, −21.5, 34.1 for r = 11, 21, 31, 41 | exponential: log\|·\| = rV/(4π) + (3/2)log r − 2.74 (r = 21, 31, 41: −2.739, −2.738, −2.768), sign −(−1)^{(r−1)/2} | |

  A unitary theory is bounded polynomially in r at the principal root (by the Heegaard genus; from memory); this covers the SU(2), the SO(3) and the refined invariants of every closed manifold. The second row at e^{4πi/r} is the growth of the Chen–Yang volume conjecture with the volume of Vol3 (observed here for r ≤ 41).
  So an identity compatible with the Galois action cannot hold: with a substitution ζ = q^e the family is exponentially large at the principal root where the invariant is not, for any closed manifold; with ζ = −q^e the family stays bounded by a power at the second root where the invariant of Vol3 is exponentially large. For Ramanujan's ψ₀ (the Lee–Yang point z = q) there is no such obstruction, and there the Poincaré sphere is found.
- **What kind of object ψ₁\* is (a remark).** Exponential growth at the principal root with rate vol/(2π) is the growth of Kashaev's invariant of a cusped manifold. Here the volume is V = 1.01494, that of one regular ideal tetrahedron. Kashaev's invariant of 4₁ is Σ_n |(q;q)_n|² = Σ_n (−1)ⁿq^{−n(n+1)/2}(q;q)_n², with two q-factorials and volume 2V; ψ₁\* = Σ_n (−1)ⁿq^{n(n+1)/2}(−q;q)_n has one. This is "one copy, of which 4₁ is two" at roots of unity, and it agrees with the observation of the knot thread that ψ₁\*(e^{2πi/X}) grows like J_N(4₁) at N = X/2. The cusped manifold made of one regular ideal tetrahedron is the Gieseking manifold, non-orientable and double covered by the complement of 4₁ (from memory). Whether ψ₁\* is an invariant of it in an established sense I do not know.
- **Where this leaves the question.** Vol3 is the manifold of the state integral: volume, Chern–Simons invariant and torsion (T6). The values of ψ₁\*, ψ₀\* at roots of unity are not Witten–Reshetikhin–Turaev invariants of Vol3, refined or not, nor of another closed manifold under the substitutions above; they are of Kashaev type.

**T8. The Gieseking manifold (done 1 Dec; `gieseking_tv.py`).**

- **The established invariant (literature, as read; reproduced).** The Gieseking manifold G is one ideal tetrahedron with one edge. Its Turaev–Viro invariants at the root of Chen and Yang (r odd, q = h, t = h² of order r) are TV_r(G) = Σ_a [2a+1]·|a a a; a a a|, 0 ≤ a ≤ (r − 2)/3, with the quantum 6j-symbol ([CY]: Q. Chen, T. Yang, arXiv:1503.02547, §3.4.1). Their table of (2π/(r − 2))·log TV_r, which tends to vol(G) = V, is reproduced to 6 digits at r = 7, 11, 21, 101, 201.
- **Three exact forms of TV_r(G) (derivation; verified at all primitive roots for r = 7, 9, 11, 13, 17 to 10⁻³⁷).**
  1. *Surgery.* TV_r(G) = η⁴·⟨Ω₀, Ω₀, Ω₀⟩ on the figure-eight knot with framing 0 and two of its meridians with framings −2 and +2 (even colours; η⁻² = Σ_{n even} Δ_n²). The surgered manifold is Y = E(4₁) ∪ K ×~ I, the exterior of the figure-eight knot with the twisted I-bundle over the Klein bottle glued in; it is the boundary of the orientation I-bundle over G. (That the Turaev–Viro invariant is the Reshetikhin–Turaev invariant of this boundary: from memory. The identification of Y is by hand: the orientation cover of G is E(4₁); on the Klein bottle cusp a² = μ, b = λ; K ×~ I is Seifert fibred over the disc with two fibres of order 2 and fibre μ, which is the surgery (1/2, 2) on the knot and a meridian, 1/2 = 0 − 1/(−2); H₁(Y) = ℤ. The numerical agreement confirms it, with the normalisation η⁴.)
  2. *Colours.* The sums over the two meridians are Gauss sums; they give the weight (2 − h^N − h^{−N})/r. So
     TV_r(G) = (1/2r)·Σ_{N mod r} (2 − h^N − h^{−N})·J_N(4₁; t), J_N = Σ_{n≥0} Π_{k=1}^{n} (t^N + t^{−N} − t^k − t^{−k}),
     J_N the coloured Jones polynomial of the figure-eight knot in Habiro's form. The invariant of G is an average of the coloured Jones polynomials of 4₁ over all colours, with weight |h^{N/2} − h^{−N/2}|².
  3. *Constant terms.* Summing over N first: TV_r(G) = −1 + Σ_{n=0}^{(r−1)/2} c_n(t), where c_n is the constant term in u of Π_{k=1}^{n} (u + u⁻¹ − t^k − t^{−k}):
     c_n = (−1)ⁿ t^{−n(n+1)/2} Σ_{j=0}^{n} [n j]_t² t^{j(j+1)}.
     For comparison, by the q-binomial theorem ψ₁\*(q) = Σ_n (−1)ⁿ q^{n(n+1)/2}(−q;q)_n = Σ_n (−1)ⁿ q^{n(n+1)/2} Σ_j [n j]_q q^{j(j+1)/2}: the same shape, with a q-binomial coefficient where TV_r(G) has its square, and t = h².

  Whether these forms are in the literature I do not know.
- **Against ψ₁\* (verified numerically).** At h = e^{2πi/r} let S_r = Σ_{n<r} (−1)ⁿ h^{n(n+1)/2}(−h;h)_n = 3ψ₁\*(h) (T7). Then
  S_r = e^{2πi(4−r)/12}·TV_r(G)·(1 − (α + iβ)/r + O(r⁻²)):
  with w = S_r e^{−2πi(4−r)/12}/TV_r, (1 − Re w)·r = 0.902, 0.960, 0.938, 0.922 and −(Im w)·r = 1.5106, 1.5700, 1.5696, 1.5701 at r = 31, 61, 101, 201. So β = π/2 to four digits, and α ≈ 0.906 (extrapolated; π/(2√3) = 0.9069 is a guess). In words: 3ψ₁\* and TV_r(G) have the same exponential rate V/(2π), the same power r^{1/2}, the same constant, and a phase that is a twelfth root of unity depending on r mod 12; they differ from the first correction on. (Correction, T9: this paragraph first gave the phase as e^{2πi(r+14)/60}. That agrees with e^{2πi(4−r)/12} for r ≡ 1 mod 10, the only r tested then, and is wrong for the other odd r; the script `gieseking_tv.py` still prints it in that form.)
- **No identity on Galois orbits (r = 17, 19, 23).** TV_r(G) against a₀ + a₁·P·S(z; Q) + a₂·(conjugate term) over the candidates of T7: smallest residual 0.24; the ratio TV_r/|S| varies by more than its mean over every orbit.
- **So.** The established invariant of G with this growth is TV_r(G). ψ₁\* is not equal to it and is not a linear image of it of the kind tested; the two agree in the leading asymptotics including the constant, and they are sums of the same shape. TV_r(G) itself is exactly an average of the coloured Jones polynomials of 4₁. This puts the observation of the knot thread (growth of J_N(4₁) at N = X/2) in a frame: the colours that dominate the average are those near N = r/2.
- **Open.** An exact relation, for instance ψ₁\*(h) as another linear functional of the J_N(4₁; h²); the constants α and 14/60.

**T9. ψ₁\* as a weighted sum of the coloured Jones polynomials of 4₁ (done 1 Dec; negative for the weights tried; `jones_functionals.py`).**

Setting as in T8: r odd, h of order r, t = h², J_N = J_N(4₁; t) for N = 1, …, r − 1 (J_N = J_{r−N}); TV_r(G) = (1/2r)Σ_N (2 − h^N − h^{−N})J_N; S_r = 3ψ₁\*(h).

- **The phase for all odd r (verified numerically).** S_r = e^{2πi(4−r)/12}·TV_r(G)·(1 − (α + iπ/2)/r + …) at h = e^{2πi/r} for r = 31, 33, …, 53 and 101, 201: −(Im w)·r lies between 1.51 and 1.60 and is 1.5701 at r = 201; (1 − Re w)·r lies between 0.90 and 1.01 and is 0.922 at r = 201.
- **The profile of J_N (observed).** At h = e^{2πi/r} the J_N are concentrated at the colours next to r/2 and alternate in sign: J_{(r−1)/2−l}/(r·TV_r) = 0.313, −0.091, 0.042, −0.020, 0.009, −0.004 for l = 0, …, 5 at r = 161 (0.297, −0.058, 0.013 at r = 41). So TV_r(G) is, in effect, an alternating sum of a few coloured Jones polynomials near the middle colour.
- **The scan (negative).** Sums L = Σ_N w_N J_N with w_N = h^{aN² + bN/2}: a = 0 or a = k/d with d ∈ {1, 2, 3, 4, 5, 15}, |k| ≤ 4 (through inverses modulo r), |b| ≤ 12; over all N, over odd N, or with the sign (−1)^N: 2775 sums. Targets: S(z; Q) with Q = h^{±1}, h^{±2} and z = ±h^{k/2}, |k| ≤ 8: 136. Relation T = c·h^{s/2}·L, |s| ≤ 16, on the Galois orbits for r = 17, 19, 23. No pair is close: the ratio L/(h^{s/2}T) is nowhere near constant on the orbits (smallest spread 2.3 times its mean). The largest correlation (0.81, for a = 1/5 with the sign (−1)^N and z = −h³) reflects only the two large entries of each orbit, the roots e^{±2πi/r}.
- **An exact bilinear relation (elementary; verified to 10⁻²⁰ and better).** For X even and ζ of order X,
  J_{X/2}(4₁; ζ) = Σ_{n<X/2} (−1)ⁿ |(−ζ;ζ)_n|² = (1/X)·Σ_{k mod X} 𝔉(ζ^k; ζ)·conj 𝔉(−ζ^k; ζ).
  This is Parseval's identity for the terms ζ^{n(n+1)/2}(−ζ;ζ)_n. It gives the coloured Jones polynomial of 4₁ at the middle colour and at the root ζ (not ζ²) as the pairing of the untwisted values of the family (the side of Ramanujan's ψ₀, ψ₁) with the sign-twisted ones (the side of ψ₀\*, ψ₁\*). It is the form at roots of unity of "4₁ is the product of the theory and its mirror"; compare (g) for the index. The values are small: 0.414, −1.874, −2.763, −4.010 at X = 8, 20, 40, 80, about −0.45·√X, although the sign-twisted factors are of size e^{XV/(2π)}.
- **So.** ψ₁\* is not a weighted sum of the J_N(4₁; h²) with weights of the kinds tried (monomials, Gaussians including fractional ones, parity signs). The exact relations between the family and the figure-eight knot found so far are bilinear: the index (g) and the identity above.

## 5. Checks done here

| check | result |
|---|---|
| index of T_min from (3.7), exact to q¹²: the printed terms at ν = 0, ν = ±1 | reproduced |
| its η⁰ part at ν = 0 against G₀ | equal to q¹² |
| constant term of its square against the index of 4₁ at (0, 0) | equal to q¹⁰; half-integer powers cancel |
| the two forms of B(z, y) at three (z, y, q) | below 2·10⁻³¹ |
| y = −q: the equation of 𝔉 (with 1) and of B (without) | below 5·10⁻³¹ |
| y = −q, z = 1: B = ψ₁ + ½f₁; y → 1, z = −1: B = G(q) | below 2·10⁻³¹; 4·10⁻²¹ at y = 1 + 10⁻²⁰ |
| the saddle equations (a) | algebra |
| T1: ψ_ħ = Φ_b; the map at four (b, m, ν); the special points | 10⁻²⁵; 7·10⁻²⁶; 0.85065, 0.85070, 0.52587 at b = 1 + 0.02i |
| T3: Vol3 = Whitehead(−6, −3/2) = m007(3, 1); cs = 0; geodesic with 2cosh(ℓ/2) = e^{∓iπ/3} | SnapPy |
| T3: the bracket formula; knot surgeries; the chain | 10⁻¹⁴; 10⁻³⁹; 10⁻³⁹ |
| T3: I_A(Vol3) against 2358 candidates from 𝔉 | no match (best spread 0.82) |
| T4: h(z) solves the homogeneous equation; R(q) = H, R(1) = G | below 3·10⁻³⁰ |
| T3: q(q − 1)I = 1 − ½A(q) for the Poincaré sphere; ψ₀(ζ) = −½A(ζ^{−2}) | 5·10⁻²⁸; 10⁻²⁸ |
| T3: 43 surgeries on the Whitehead link against the calibrated form | only the Poincaré sphere (4·10⁻⁸); otherwise ≥ 0.29 |
| T6: τ_μ(4₁) = √−3/2; τ_λ/τ_μ = dv/du at six incomplete structures | 10 digits; 6 digits |
| T6: closed torsions from 3, 2, 2 surgery descriptions | equal to 10 digits up to sign and conjugation |
| T6: H·X^{−2c} against τ, 2τ, 2τ (Vol3, Weeks, Thurston); D(−X) against the volume; Re S₀/π² against cs | 10⁻¹³; 10 digits; 5/12, 1 − 2cs, ½ + 2cs to 6 digits |
| T6: I_κ·e^{−S₀/ħ}/(e^{−iπ/4}τ^{−1/2}) → ±1 for κ = 1, 2, 3 | 0.9975 − 0.0251i (b² = 0.03 + 0.015i); −1.0110 + 0.0739i, −1.0158 + 0.0476i (b² = 0.05 + 0.025i); difference linear in ħ |
| T6: H·X^{−2c} = P′(X)·X^{1−2c}/e at all roots, κ = 1, 2, 3; product over the roots | below 10⁻³⁰; 3, 23, 283 |
| T6: 4₁(p), geometric character against the gluing equations, p = 5, 6, 7 | 10 digits |
| T6: 4₁(5): H·X^{−2} = 2τ at all four characters | 10⁻⁴⁰ |
| T6: Σ (2τ)^{g−1}, g = 0, 2, 3, 4, p = 5, 7, 9, 11; Σ τ^{g−1} over ℤ/2-orbits, p = 6, 10 | integers to 14 digits |
| T6: the examples of [BGP]: 4₁(5) (indices 0, 4, −1, 65, −97; product 283), Weeks (w³ − 3w² − 23), 4₁(6) (0, 3, 6, 36, 39 up to sign) | reproduced; w = ∓H·X^{−2} at z = −1/X to 10⁻⁴⁰ |
| T7: Vol3, r = 8, …, 16: nonzero parity sums; their sum against the full invariant | (0,0,0) and (1,0,0) only; 10⁻²⁹ |
| T7: scans of the refined pieces and of the SO(3) invariant | ≥ 0.53; ≥ 0.62; the Poincaré sphere: 1.4·10⁻⁸ |
| T7: growth at e^{2πi/r}, e^{4πi/r}, −e^{2πij/r} | table in T7 |
| T8: TV_r(G) against the table of [CY], r = 7, 11, 21, 101, 201 | 6 digits |
| T8: surgery form, sum over colours, constant terms against the 6j form, all primitive roots, r = 7, 9, 11, 13, 17 | below 10⁻³⁷ |
| T8: S_r e^{−2πi(r+14)/60}/TV_r → 1, r ≤ 201 | 1 − (0.92 + 1.5701i)/r at r = 201 |
| T8: Galois orbits r = 17, 19, 23 | no relation (≥ 0.24) |
| T9: phase of S_r/TV_r for all odd r, 31 ≤ r ≤ 53, and 101, 201 | e^{2πi(4−r)/12}; −(Im w)·r = 1.5701 at r = 201 |
| T9: 2775 weighted sums of J_N against 136 family values, r = 17, 19, 23 | no relation (spread ≥ 2.3; correlation ≤ 0.81) |
| T9: J_{X/2}(4₁; ζ) = (1/X)Σ_k 𝔉(ζ^k)·conj 𝔉(−ζ^k), X = 8, …, 80 | below 10⁻²⁰ |

## Scripts

`psi_star/tmin/index_tmin.py [order]`, `bilateral.py`, `map_check.py` (T1), `halfindex.py` (T4), `vol3_snappy.py` (T3; needs SnapPy), `wrt_whitehead.py [rmax]` and `wrt_scan.py` with `wrt_lib.py`, `tl_bracket.py` (T3), `torsion_gluing.py` (T6; needs SnapPy), `one_loop_check.py` and `twisted_index_41.py [snappy]` (T6), `refined_vol3.py` (T7), `gieseking_tv.py` (T8), `jones_functionals.py` (T9); each with its log `*_log.txt`; `psi_star/tmin/README.md`.

## Independent check (Claude Opus, 30 Nov 2026)

- (e): Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ = Σ_{k∈ℤ} w^k q^{k²}/(q/y;q)_k at two random (z, y, q): agree to 2·10⁻³¹ (`psi_star/v71/check_v70_71.py`).
- (g) agrees with `psi_star/knot/index3d.py`, computed independently from SnapPy's gluing equations: I_Δ(0,0) = G₀, and Σ_k I_Δ(k,k)² is the index of 4₁ at (0,0) (and of m003).
- T3, the manifold (SnapPy 3.x): m007(3,1) has volume 1.01494160641 = Im Li₂(e^{iπ/3}) (1.01494160641 to 11 digits), H₁ = ℤ/3 ⊕ ℤ/6, and is the third manifold of SnapPy's orientable closed census, after m003(−3,1) (Weeks, 0.94271) and m003(−2,3) (0.98137). So the volume statement from memory is right; that it is the manifold of [GY] is still not checked.

*Later remark (Claude Fable 5.2, 1 Dec 2026).* The last point of the check is settled in §4, T3: the manifold of [GY] is named in [GTY] as the (−6μ₁ + λ₁, −3μ₂ + 2λ₂) filling of the Whitehead link, and SnapPy finds that filling isometric to m007(3, 1).

## Independent check of §4 (Claude Opus, 1 Dec 2026)

`psi_star/tmin/check_opus_tmin.py`, log `check_opus_tmin_log.txt`; own code, nothing from the other scripts in `psi_star/tmin/`.

- **The Poincaré-sphere calibration, by a different formula.** Instead of surgery on the Whitehead link: the cyclotomic series of the Poincaré sphere, W(q) = (1 − q)⁻¹Σ_{n≥0} qⁿ(q^{n+1};q)_{n+1} (Le, Habiro; finite at roots of unity), and ψ₀ at even-order roots as a finite sum. 1 + ψ₀(ζ) = ξ(ξ − 1)·W(ξ), ξ = ζ^{−2}, holds at all 94 primitive roots of orders 4, 6, …, 30 to 8·10⁻²⁸, with no extra normalization; with W(ξ⁻¹) it fails (error 7.6). So the identity of §4 T3 is confirmed independently of the Whitehead-link code.
- **T4:** h(z) = zq·h(zq) + zq²·h(zq²) at two (z, q) (≤ 2·10⁻²⁹); R(q) = H(q), R(1) = G(q) (2·10⁻³¹).
- **T3 facts (SnapPy):** L5a1(−6,1)(−3,2) is isometric to m007(3,1); cs(m007(3,1)) = 0 through the cusped m007, against 0.0600 (Weeks m003(−3,1)) and 0.0770 (m003(−2,3)); the geodesics with 2cosh(ℓ/2) = √2e^{∓iπ/6}, e^{∓iπ/3}, i√2 as stated.
- **T1:** (2/√5)·sin(π/5) = 0.5257311 = e^{−0.642965} (arithmetic only; the map itself not rechecked, it needs the ψ_ħ of [GKLSY]).

**T6, the family side (Claude Opus, 1 Dec 2026; `psi_star/tmin/check_opus_t6.py`, log `check_opus_t6_log.txt`; own Faddeev dilogarithm and contour).** S₀ = 5π²/12 − i·1.0149416064 and τ = H/X = √−3 at X = e^{−2πi/3} (algebra). The state integral at u = (b + 1/b)/2, integrated along two different lines through the saddle (agreeing to 10⁻¹⁷): I·e^{−S₀/ħ}/(e^{−iπ/4}τ^{−1/2}) = 0.9908 − 0.1542i, 0.9940 − 0.0796i, 0.9962 − 0.0411i at b² = 0.2 + 0.1i, 0.1 + 0.05i, 0.05 + 0.025i, the values of T6 to the digits printed. The torsion side (Vol3's ±√−3 from gluing equations) is not rechecked: SnapPy's `hyperbolic_adjoint_torsion` needs Sage, which is not available here; its support is the agreement over three surgery descriptions and the 4₁ and dv/du checks of T6.

**T6, the algebra and the factor 2 (Claude Opus, 1 Dec 2026; `psi_star/tmin/check_opus_t6b.py`, exact, sympy, own code).** H·X^{−2c} − P′(X)·X^{1−2c}/e ≡ 0 modulo P for (κ, c) = (1, ½), (2, 1), (3, 1); the one-loop terms −(2X + 1), 3X + 2, X(4X + 3); their norms over the roots 3, 23, 283; their minimal polynomials w² + 3, w³ − 3w² − 23, w⁴ − w³ − 32w² + 283 (the last is [BGP]'s w⁴ + w³ − 32w² + 283 under w → −w, their w = −2τ); the power sums Σw^{g−1}, g = 0, …, 4: 0, 4, 1, 65, 97 for Thurston ([BGP]: 0, 4, −1, 65, −97), 0, 3, 3, 9, 96 for Weeks; τ(Weeks) = (3X + 2)/2 = −0.3161582497 ∓ 1.1172926499i at the complex roots (the stated value up to sign). Not rechecked: the 4₁(p) characters and twisted indices, and [BGP] itself (read through a summary by Fable).

**T8, the near-miss quantified (Claude Opus, 1 Dec 2026; `psi_star/gieseking/`, own code).** TV_r(G) by the 6j form and by the colour sum agree (10⁻³⁶), and the ratio of T8 is reproduced. The −π/(2r) in the phase is h^{−1/4}; after it, 3ψ₁\*(h)·h^{1/4}·e^{−2πi(4−r)/12}/TV_r(G) = exp(c₁ħ + O(ħ²)), ħ = 2πi/r, with c₁ = i/(4√3) = −1/(4√−3) (fitted 0.144330i, 0.144345i in two residue classes mod 12). A coefficient in ℚ(√−3), not in 2πi·ℚ, so no Laurent-polynomial factor relates the two: they are different Kashaev-type objects with the same leading data. The remaining way ψ₁\* could be G's invariant is a one-tetrahedron state sum for the non-orientable gluing, which would first have to be defined.

**Resurgence: the Stokes series against T_min (Claude Opus, 1 Dec 2026; `psi_star/resurgence/`, own code).** From Theorem I, the trivial sector of ψ₁\* couples to the S̄ and S sectors through Σ_S̄ = (W·E₃ + pW₃·O₁)/(p;p²)∞ and Σ_S = (W·O₃ + pW₃·E₁)/(p;p²)∞. Here E_e and O_e are the even and odd parts of Σ p^{(n²+en)/2}/(p²;p²)ₙ, and N(±i) = Σ(±i)ᵏq^{k²/4}/(q;q)ₖ is taken to be single-sector. Both series are integer series with positive, growing coefficients (1, 1, 1, 3, 4, 6, 9, 12, …), as for the knots of [GGM], and they agree at high order. They are not in the span of T_min half-indices R(w; p^c), dual-frame blocks or θ₃/θ₄ with eta prefactors (exact to p⁴⁰⁰). They are not infinite products either. Open: a Borel–Padé confirmation from `psi_star/v13/phi_exact.json`, and a comparison with the T_min index itself.

**The peacock test (Claude Opus, 1 Dec 2026; `psi_star/resurgence/index_bilinear.py`).** In [GGM] (arXiv:2012.00062) the index is the *diagonal* entry of the Stokes matrix, which is bilinear in the blocks of the dual q-difference equation; the cross entries are not the index, so the result above is the expected one. On the diagonal: with W = [[E₁, O₁], [E₃, O₃]] (the p-side blocks of Theorem I) and J = diag(1, −1), W·J·Wᵀ = [[Ind(0, −1), 1], [1, p⁻¹Ind(2, −1)]], where Ind(m, u; x) = Σ_e I_Δ(e + m, e; x)uᵉ is the T_min index at x = p (exact integer identities, to p¹⁵⁰). So the dual series of ψ₁\*'s exact formula pair to T_min's 3D index the way [GGM] Conj. 4 predicts for knots, at fugacity u = −1. Not yet done: the Stokes matrix of ψ₁\* itself (the series at S, S̄ and a Borel–Padé check).

**The peacock test, Stokes constants (Claude Opus, 1 Dec 2026; `psi_star/resurgence/stokes/`, 300 coefficients computed locally by Mario Klingemann).** The asymptotic series at the saddle of ψ₁\*'s state integral (V₀ = 5π²/12 + i·1.0149) was computed exactly to order 300, and its Borel–Padé approximants were examined. Its self Stokes constants at 2π², 4π², 6π² are 0, −1, +2 (Padé [149/149]: none, −1.05, and +2.03 at [140/140]), with the opposite signs on the negative side. These are the coefficients of Ind(0, −1) − 1 = −p² + 2p³ − … of T_min, as [GGM] Conjecture 4 predicts (their (61) for 4₁). The control on 4₁ with 160 coefficients reproduces [GGM]'s −8, +8 and 9 to a few per cent. So ψ₁\*'s resurgence carries the 3D index of T_min: the strongest link to T_min so far, and a structural one. With 450 coefficients (2 Dec) the constant at 4π² converges further (−1.015 + 0.04i at [224/224], 1.5 %), and the constant at 8π² is resolved once all poles of the approximant are computed (`tower_roots.py`): −2.03 + 0.06i and −2.06 + 0.16i at [210/210], [224/224], +1.96 on the other side, as predicted (−2). The same script gives 4₁'s published −9 at 8π² only to about 25 % (−11.4, also with 450 coefficients); the bias plausibly scales with the square of the first constant, 64 for 4₁ against 1 for ψ₁\* (stokes README). So the first four coefficients of Ind(0, −1) − 1 appear as Stokes constants.
