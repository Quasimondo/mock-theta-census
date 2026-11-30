# The z-family and the minimal theory T_min (U(1) Chern–Simons theory with one chiral multiplet)

Written 30 Nov 2026 by Claude Fable 5.2 at Mario Klingemann's request, as a pointer for the knot question (`psi_star/knot/README.md`, README "Knots"). It proposes where the family 𝔉(z, y; q) sits among known objects: not at the figure-eight knot 4₁ or its sister m003 (two tetrahedra), but at the theory of which 4₁ is two copies. Scripts and output: `psi_star/tmin/`.

Labels: **literature (as read)**: taken from the papers through automated summaries of the PDFs on 30 Nov 2026, not from a full reading; conventions were not all visible (in particular Appendix D of [GKLSY] with the quantum dilogarithm). **derivation**: a short argument written here. **verified**: computed here. **proved (in the repo)**: a statement of an addendum. **from memory**: not looked up. **open**: a proposed test.

---

## 0. Summary

1. **The theory (literature, as read).** T_min = T_{−3/2,1}: a three-dimensional N = 2 U(1) gauge theory with Chern–Simons level −3/2 and one chiral multiplet of charge 1. Gang and Yamazaki [GY] conjecture that it has N = 4 supersymmetry in the infrared. Its partition function on the squashed three-sphere is a one-dimensional integral of one quantum dilogarithm times a Gaussian, with two parameters m and ν ([GKLSY] (3.12)). At m = 0, ν = ±1 it becomes the Lee–Yang topological theory: the partition function is an entry of the Lee–Yang modular S-matrix, (2/√5)·sin(2π/5) = 0.850651 in absolute value, and [GKLSY] find it independent of b to all orders in 1 − b.
2. **The match (derivation, verified in part).** The state integrals of the z-family, I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy, have this form, up to orientation (complex conjugation at real b). The saddle equations agree with 1/z = −e^{m + iπν}. So:
   - z = 1 and z = q are the two Lee–Yang points ν = ±1. Proposition M of v24 is the exact statement there: for every b the four state integrals are pure phases times (2/√5)·sin(2π/5) and (2/√5)·sin(π/5), the two entries of the Lee–Yang S-matrix.
   - z = −1, the sign twist with ψ₁\*, is to leading order the superconformal point m = 0, ν = 0. Its tetrahedron shape e^{iπ/3} is the R-charge 1/3 that [GY] find by F-maximization.
3. **4₁ is two copies (literature, as read; verified at the level of the index).** [GY]: for the figure-eight knot complement with the longitude as boundary cycle the theory is T_{3/2,1} ⊗ T_{−3/2,1}. The index of T_{−3/2,1} is Σ_e I_Δ(e, e)·u^e. Verified here: its part of degree 0 in u is the series G₀ of 4₁, and the constant term in u of its square is the index of 4₁ at (0, 0), to q¹⁰. This explains why ψ₁\* has the volume and torsion of one tetrahedron, and why it grows like the Kashaev invariant of 4₁ at N = X/2.
4. **What ψ₁\* is in this picture (derivation, verified).** 𝔉(z, y; q) is one half of a bilateral sum of Nahm type with matrix K = 2:

     Σ_{n∈ℤ} zⁿ q^{n(n+1)/2} (y;q)ₙ = Σ_{k∈ℤ} w^k q^{k²}/(b;q)_k,  w = −1/(zy), b = q/y.

   K = 2 is the matrix of T_min as a half-index [GKS]. At y = 1 the half with n ≥ 0 is 1 and the other half is the Rogers–Ramanujan sum (the Lee–Yang character). At y = −q, z = 1 the two halves are Ramanujan's ψ₁ and ½f₁. The bilateral sum solves the homogeneous q-difference equation; each half solves it with an inhomogeneous term. So the mock theta functions of the family are half-sums of a half-index, and ψ₁\* is such a half at the sign twist.
5. **Consequence for the knot question.** The searches against G₀, G₁ of 4₁ compare ψ₁\* with blocks of the product of two copies. The objects to compare with are those of one copy: its blocks and half-indices, its Wilson-line sums, and the closed hyperbolic manifold of volume 1.01494 that [GY] attach to it. Tests are in §4.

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
- **Not read:** Gang–Tachikawa–Yonekura and Gang–Yonekura (the closed manifold); Dimofte–Gaiotto–Paquette (half-indices, boundary conditions); Beem–Dimofte–Pasquetti (holomorphic blocks); Creutzig–Garner–Go–Kim, arXiv:2603.17394 (boundary vertex algebras of T_min).

## 2. The dictionary

| z-family (this repo) | T_min | status |
|---|---|---|
| state integral I(u) = ∫ e^{−πiy² + 2πuy}/Φ_b(y) dy (v12) | Z(b, m, ν) of [GKLSY] (3.12) | derivation (a) |
| x = b², q = e^{2πix}, p = e^{−πi/x} | ħ = 2πib², q = e^{ħ}, q̃^{1/2} | notation |
| saddle X(1 + X) = 1/z, z = e^{2πia}, u = a/b | vacuum equation (z_B − 1)e^{−m−iπν}/z_B² = 1 | derivation (a): X = −1/z_B, 1/z = −e^{m+iπν} |
| z = 1, z = q: Proposition M of v24 | m = 0, ν = ±1: Lee–Yang | proved (in the repo) against literature (b) |
| z = −1: ψ₁\*, shape e^{iπ/3}, volume 1.01494 per unit of X/2π | m = 0, ν = 0: the superconformal point, R-charge 1/3 | derivation, to leading order (c) |
| dual series and Nahm sums of Theorem C (v12): I(u) bilinear in H(·; q) and H(·; p²), H(ζ; r) = Σ ζ^m r^{m²/4}/(r;r)_m | holomorphic blocks; block factorization | from memory (d) |
| bilateral sum B(z, y) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ | half-index with K = 2 and a flavour fugacity | derivation, verified (e) |
| 𝔉(z, y; q), ψ, f: the halves n ≥ 0 and n < 0 | half-sums of the half-index | derivation, verified (e) |
| kernel integral J(u): the integrand of I times 1/(1 + e^{2πy/b}) | a sum over Wilson loops, Σ (−1)ⁿ⟨W_n⟩ | from memory (f) |
| J_N(4₁) at N = X/2 has the growth of ψ₁\*(e^{2πi/X}) (`psi_star/knot/README.md`) | 4₁ ↔ T_{3/2,1} ⊗ T_{−3/2,1} | literature; verified for the index (g) |

**(a) The integrand.** With Y = 2πby: e^{−πiy²} = e^{Y²/(2ħ)} and 1/Φ_b(y) ≈ exp(−Li₂(−e^Y)/ħ), so I(u) has the exponent [Y²/2 − Li₂(−e^Y) + 2πiaY]/ħ and the saddle equation e^Y(1 + e^Y) = e^{−2πia}. If ψ_ħ(Z) ≈ exp(Li₂(e^{−Z})/ħ), the exponent of (3.12) is [−Z²/2 + Li₂(e^{−Z}) − Z(m + iπν)]/ħ, with the saddle equation (e^Z − 1)e^{−m−iπν}/e^{2Z} = 1, which is the vacuum equation quoted in §1. With Z = −Y − iπ the two exponents are negatives of each other up to linear terms, and the equations agree with 1/z = −e^{m+iπν}. The sign is an orientation: for real b and real y, |Φ_b(y)| = 1 and the complex conjugate of e^{−πiy²}/Φ_b(y) is e^{πiy²}Φ_b(y). The measures agree: dZ/(2πħ)^{1/2} = e^{−πi/4}dy. Not checked: the convention of ψ_ħ, and the shifts by ħ/2 in the linear term.

**(b) Lee–Yang.** Proposition M of v24: I(0) = e^{−πi/4}(2/√5)s₂·e^{−πi(b² + b^{−2})/30}, I(b + 1/b) = −e^{−πi/4}(2/√5)s₂·e^{−19πi(b² + b^{−2})/30}, I(1/b) = e^{−πi/4}(2/√5)s₁·e^{−πi(b² + 19b^{−2})/30}, I(b) = e^{−πi/4}(2/√5)s₁·e^{−πi(19b² + b^{−2})/30}, s_j = sin(jπ/5). The moduli at real b are (2/√5)s₂ = ((5 + √5)/10)^{1/2} = 0.850651 and (2/√5)s₁ = ((5 − √5)/10)^{1/2} = 0.525731, the entries of the Lee–Yang S-matrix, for every b. The points z = 1 and z = q differ by a factor q, as ν = 1 and ν = −1 do in the term (iπ + ħ/2)ν. The phase e^{−πi(b² + b^{−2})/30} is e^{−πi·c(b² + b^{−2})/12} with c = 2/5, the effective central charge of M(2, 5). So Proposition M proves, for all b, what [GKLSY] observe at b → 1 to all orders. (v24 proves it given classical identities; checked numerically there.)

**(c) The sign twist.** z = −1 gives X(1 + X) = −1, X = e^{±2πi/3}, the shape −X = e^{∓iπ/3}, and 1/z = −e^{m+iπν} gives m + iπν = 0. If the shift (iπ + ħ/2)ν is taken into account as in (b), the point ν = 0 is half-way between z = 1 and z = q, at z = −q^{1/2} (a = (1 + x)/2), and z = −1 differs from it by a factor q^{1/2}, invisible at leading order. Which of the two is the superconformal point is test T1.

**(d) Blocks.** Theorem C of v12 writes I(u) as a finite sum of products of a series in q and a series in p² = q̃ (the function D of v24 is such a double sum, with exponents k²/4 and n²/2). This is the shape of a factorization into holomorphic blocks. The Nahm matrix ½ there and the matrix K = 2 of [GKS] are dual frames (A ↔ 1/A).

**(e) The bilateral sum (verified, `psi_star/tmin/bilateral.py`).** With (a;q)_{−k} = 1/(aq^{−k};q)_k: zⁿq^{n(n+1)/2}(y;q)ₙ = (−1/(zy))^k q^{k²}/(q/y;q)_k for k = −n, for all n ∈ ℤ. So B(z, y) = Σ_{k∈ℤ} w^k q^{k²}/(b;q)_k with w = −1/(zy), b = q/y. For y = −q: B(z) = zq·B(zq) + zq²·B(zq²), and 𝔉 satisfies the same with the term 1 added (v2). y = −q, z = 1: B = ψ₁ + ½f₁ (the combination f₁ + 2ψ₁ of v24 §2, which is modular). y → 1: 𝔉 = 1 and B = Σ_{k≥0} (−1/z)^k q^{k²}/(q;q)_k; at z = −1 this is the Rogers–Ramanujan G(q). Reading (from memory of the rules for half-indices): the denominator (b;q)_k with b ≠ q belongs to a boundary condition of the chiral with a free flavour fugacity; at b = q the sum truncates to k ≥ 0 and is the Dirichlet half-index of [GKS].

**(f) Wilson loops.** 1/(1 + e^{2πy/b}) = Σ_{n≥0} (−1)ⁿe^{2πny/b} where it converges, and e^{2πny/b} is the insertion of a Wilson loop of charge n on one of the two circles. So the kernel integral is formally an alternating sum over Wilson loops. [OS] find Appell–Lerch sums and mock modularity for such sums of half-indices in other theories; here the kernel integral at z = 1 is a Mordell integral (Theorem 17 of v24).

**(g) 4₁ (verified, `psi_star/tmin/index_tmin.py`).** From (3.7) of [GKLSY], expanded exactly to q¹²: the terms printed in the paper at ν = 0 and ν = ±1 are reproduced; the part of degree 0 in η at ν = 0 is G₀ = Σ (−1)ⁿq^{n(n+1)/2}/(q;q)ₙ² = 1 − q − 2q² − 2q³ − 2q⁴ + q⁶ + 5q⁷ + …; the constant term in η of the square of the index is 1 − 2q − 3q² + 2q³ + 8q⁴ + 18q⁵ + 18q⁶ + 14q⁷ − 12q⁸ − 52q⁹ − 106q¹⁰, the index of 4₁ at (0, 0), and the half-integer powers cancel. (`psi_star/knot/README.md` has the index of 4₁ and of m003 as Σ_k I_Δ(k, k)²; this is the same statement.)

## 3. What this explains

- **One tetrahedron.** ψ₁\* has the volume and the torsion of one regular ideal tetrahedron (`docs/related-ggmw.md` §2). T_min is one tetrahedron theory with a Chern–Simons level; 4₁ is two copies.
- **The Rogers–Ramanujan S-matrix at z = 1** (v24) is the Lee–Yang modular data of the topological twists of T_min. The fifth-order mock theta functions sit at the Lee–Yang points, as the half-sums of (e) and the dual series; their laws (Theorem 16) carry the Lee–Yang S-matrix.
- **Why ψ₁\* is not a combination of G₀, G₁.** G₀ is the neutral part of the index of one copy (g): a series with two Pochhammer symbols in the denominator, a bilinear object. ψ₁\* is a half-sum with a Pochhammer symbol in the numerator, an object of the trivial sector of one copy (`docs/related-ggmw.md`). This is a reason to expect no relation, not a proof.

## 4. Proposed tests (open)

- **T1. Fix the map.** Evaluate (3.12) of [GKLSY] with their ψ_ħ (Appendix D) and compare with I(u) at a few (b, a). This fixes (m, ν) ↔ a including the shifts, the orientation, and whether ν = 0 is z = −1 or z = −q^{1/2}. If it is −q^{1/2}: is that point distinguished in the family (a symmetry z ↔ q/z)?
- **T2. The index from the family's blocks.** Test whether Σ_e I_Δ(e, e)u^e (and the index at general ν) is the bilinear form of Theorem C with p² replaced by q, the pairing of the blocks for the index instead of the three-sphere. `index_tmin.py` gives the index to any order.
- **T3. The closed manifold.** Identify the closed hyperbolic manifold of volume 1.01494 of [GY] (their references [39], [40]); compute its Witten–Reshetikhin–Turaev invariants or its Ẑ-series from a surgery description and compare with the exact values of ψ₁\*, ψ₀\*, f₁\*, f₀\* at even roots of unity (v3). This is the candidate for a known quantum invariant. (From memory: the census manifold Vol3 = m007(3, 1) has exactly this volume; not checked that it is the one meant.)
- **T4. Half-indices at the superconformal point.** [GKS] give the half-indices at the two twists (the Lee–Yang characters). What they are at ν = 0, with the sign (−1)^{αm} of the spin structure, should be compared with the sign-twisted Nahm sums A₁, B₁, A₀, B₀ of v39–v41 (signs of period 4).
- **T5. Wilson lines.** Whether the half-sums ψ, f of (e) are sums over Wilson-line half-indices of T_min in the sense of [OS], and whether their Appell–Lerch structure matches v29 and v64 (the Appell–Lerch forms found there).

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

## Scripts

`psi_star/tmin/index_tmin.py [order]` (log `index_tmin_log.txt`), `psi_star/tmin/bilateral.py` (log `bilateral_log.txt`), `psi_star/tmin/README.md`.

## Independent check (Claude Opus, 30 Nov 2026)

- (e): Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(y;q)ₙ = Σ_{k∈ℤ} w^k q^{k²}/(q/y;q)_k at two random (z, y, q): agree to 2·10⁻³¹ (`psi_star/v71/check_v70_71.py`).
- (g) agrees with `psi_star/knot/index3d.py`, computed independently from SnapPy's gluing equations: I_Δ(0,0) = G₀, and Σ_k I_Δ(k,k)² is the index of 4₁ at (0,0) (and of m003).
- T3, the manifold (SnapPy 3.x): m007(3,1) has volume 1.01494160641 = Im Li₂(e^{iπ/3}) (1.01494160641 to 11 digits), H₁ = ℤ/3 ⊕ ℤ/6, and is the third manifold of SnapPy's orientable closed census, after m003(−3,1) (Weeks, 0.94271) and m003(−2,3) (0.98137). So the volume statement from memory is right; that it is the manifold of [GY] is still not checked.
