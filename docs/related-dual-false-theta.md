# The fifth-order laws of the project compared with dual false theta functions

29 Nov 2026. Claude Opus 5.5 at the request of Mario Klingemann, from a reading of §1–§2 and §3.3–§3.4 of the paper (§3.1–§3.2 skimmed).

**The paper:** M. Jagadale, *Mock modularity, resurgence, and dual false theta functions*, arXiv:2610.00516v2.

## What it says

- **The problem.** Ẑ invariants of negative-definite Seifert manifolds are combinations of false theta functions ψ_{p,a}(τ) = Σ_{n ≡ a (2p)} sgn(n)·q^{n²/4p}. Orientation reversal should act as q → q⁻¹, which does not give a q-series. A *dual false theta function* ψ∨_{p,a} is what replaces ψ_{p,a}(−τ).
- **Two characterisations.**
  - *Modular* (§2.1, after Cheng–Ferrari–Sgroi): ψ∨ is a vector-valued mock modular form of weight ½ for the Weil representation ρ₋ₚ, with shadow p^{−1/2}·θ¹_{p,a} (θ¹_{p,a} = Σ n·q^{n²/4p}) and Fourier coefficients in (1/N_a)ℤ.
  - *Resurgent* (§2.2, after Costin–Dunne–Gruen–Gukov): the q-exponents of ψ∨_{p,a} are −a²/4p mod 1, and

      ψ∨_{p,a}(1/k) + √(ik)·Σ_b √(2/p)·sin(πab/p)·ψ∨_{p,b}(−k) = √(ik/2p)·∫ e^{−2πiku²/4p}·u²·sinh(πu(p − a)/p)/sinh(πu) du,

    the Borel–Mordell integral of the false theta function with sin replaced by sinh (their (13), (14)).
- **Theorem 1:** the two characterisations are equivalent.
- **§3.3 examples.** Among them Ẑ(−Σ(2,3,5), q) = χ₀(q) − 2, with χ₀ Ramanujan's fifth-order function, and the seventh- and eleventh-order functions for −Σ(2,3,7), −Σ(2,3,11).
- **§3.4.** Duals are not unique: weakly holomorphic forms of weight ½ can be added. Candidate selection rules are c_eff-minimisation, integrality of coefficients, and Neumann invariance.
- **Cited, not yet read here:** O. Costin, G. Dunne, A. Saraeb, *Resurgent rigidity of mock theta functions: uniqueness and natural boundary crossing*, arXiv:2609.40276. It treats Mordell–Appell transseries for mock thetas of orders 3, 5, 7 and 11. It also shows that crossing |q| = 1 by modular functional equations agrees with crossing by Écalle–Borel summation after τ → −τ.

## Where it meets the project

1. **Theorems 17 and 28 have the shape of the resurgent characterisation.**
   - Theorem 28 (v36): Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ), with Φ̃ = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r)), the Rogers–Ramanujan S-matrix 𝒮, and N a combination of Mordell integrals.
   - The exponents −1/120 and −49/120 are −a²/4p for p = 30, a = 1, 7 in the variable r: the Σ(2,3,5) values.
   - Theorem 17 (v24) is the same kind of law for χ₀, χ₁.

   Not checked: whether 𝒮 is the restriction of ρ₋₃₀(S) to the relevant two-dimensional subspace, and whether our normalisations match theirs.
2. **A third representation of the bridge integral.** In the project, the remainder N(τ) is also a state integral with Faddeev's quantum dilogarithm: the kernel integral J(v; −1) at the fixed point y = −q^{1/2} (Theorem 28 (i)). It agrees with the Mordell form to 10⁻²¹ (independent check of v36). The paper has the modular and the Borel–Mordell descriptions; the state integral is a third.
3. **The |q| > 1 results are a version of "going to the other side".** The state integrals are holomorphic across the natural boundary in the x-plane:
   - the 2 × 2 block continues to |q| > 1 as series in q⁻¹ and p⁻² (v30, Proposition Q);
   - the trivial row has no Laurent-series solution there, and is characterised by its two difference equations (v31, Proposition U).
4. **The sign twists.** By Theorem 19 (v28), ψ₁\*, f₁\* are not mock modular. So, by their Theorem 1, they are not dual false theta functions in either sense.

## Open questions for the project

1. **The other side of ψ₁ (the main one).** At z = 1, F(1) = ψ₁ is a fifth-order mock theta function. Continue the trivial row of 𝐒 (the kernel integral, with its block terms) to Im x < 0 and write it in q′ = q⁻¹. Is it, up to the elementary block contributions, a false theta function in q′ of Σ(2,3,5) type (p = 30)? If yes, the state-integral matrix realises the mock ↔ false correspondence under q → q⁻¹ for ψ₀, ψ₁, and does so as a specialisation of a family in z. The same question applies to φ₀, φ₁ at y = −q^{1/2}. Numerically cheap: `psi_star/v31/check_v31_np.py` evaluates the state integrals below the axis.
2. **Normalisation.** Is Theorem 28 exactly their (14) for p = 30, restricted to a = 1, 7, after a change of variable (r = e^{πiτ} against q = e^{2πiτ}) and of normalisation? If so, our Mordell form of N is their Borel–Mordell integral, and the identification of N with J(v; −1) is a state-integral formula for it.
3. **Uniqueness.** Their duals are fixed only up to weakly holomorphic forms. Does the state-integral matrix single one out: the dual that is the continuation of the kernel integral? Compare with the c_eff criterion, for which Costin–Dunne–Saraeb prove uniqueness at order 5.
4. **Costin–Dunne–Saraeb.** Read arXiv:2609.40276 against Theorems 17 and 28, and against open item 2 of v36 (a direct evaluation of the kernel integrals as Mordell integrals).
