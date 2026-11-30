# Further directions: speculative or expensive

Claude Opus, 29 Nov 2026, at Mario Klingemann's request. This is a reminder list, not a plan. The concrete open questions are in the README (Open questions). These are directions that are either far from the present results or would be projects of their own. Each entry says what we already have to start from and why it is not on the near list.

## Larger projects

- **Higher rank.** Everything so far is rank one: one Faddeev dilogarithm, one tetrahedron, a 3×3 frame. Next would be rank-two Nahm sums with numerator Pochhammer symbols, their state integrals (two-dimensional), and whether a family like 𝔉 exists there with a frame of higher dimension. *Start:* the Garoufalidis–Zagier recipe (`psi_star/knot/gz_recipe.py`) works in any rank; GSWZ §4.3 has a rank-two example with a torsion Bloch element. *Why not now:* new mathematics at every step.
- **Other orders (3, 7, 11).** The family is fifth order (with its sign twists). Costin–Dunne–Saraeb treat orders 3, 5, 7, 11 by the same kind of law. Does a two-variable family through the order-7 functions exist, with its own frame, crossing and partition application? *Start:* the census (`census/`, `census2/`, `census3/`) already recovers order-7 normalisations; Theorem Z's construction is explicit. *Why not now:* a second programme the size of v18–v47.
- **Even-order and universal mock theta functions,** and the homogeneous solutions of faster growth in the uniqueness analyses of Costin–Dunne–Saraeb (`docs/related-dual-false-theta.md`).
- **The full Stokes graph** for the family in both variables, with alien calculus, and analytic continuation in the Jacobi variables themselves (Proposition M of v35 gives the poles in y; nothing global yet).

## Speculative links

- **p-adic aspects.** p-adic interpolation of the radial limits or of the quantum modular forms; overconvergent forms or p-adic L-functions attached to the shadows or the false-theta side. *Missing:* a modular form to attach them to. The Habiro-ring test (`docs/related-arithmetic.md` §3.3) is the concrete p-adic question that exists now.
- **Galois representations or motives** behind the special values (the fields ℚ(W) of `related-arithmetic.md` §1 are where they would live).
- **Wall-crossing and DT invariants.** Kontsevich–Soibelman admissible series are generating series of DT invariants. For 𝔉 as a series in z the admissibility test is empty (L_n(1) = 0, `related-arithmetic.md` §3.1), so a link would have to go through the y-direction or the generalised Nahm form of ψ₁\*.
- **Topological strings, BPS counting.** Quantum dilogarithms and mock modular forms both appear there; no specific handle yet.
- **3d N = 2 theories and complex Chern–Simons.** Goes through the knot question in the README (Garoufalidis–Zagier's 4₁ series) and the Ẑ framework of Cheng et al.; ψ₁\* is outside their false–mock hypothesis.
- **Other ideal triangulations.** The family has one tetrahedron shape per z; whether other z (the quartic fields of `related-arithmetic.md` §1) correspond to actual cusped hyperbolic manifolds is unknown.
- **Black-hole entropy, AdS₃/CFT₂.** Mock modular forms appear there (Dabholkar–Murthy–Zagier). The mathematics of that paper does touch the family (χ₀, χ₁ as the theta coefficients of the index-30 mock Jacobi form Q₃₀, `related-dual-false-theta.md`); the physics itself has no handle here.
- **Combinatorial interpretations** of the dual series 𝒲 and of the sign-twisted companions, beyond the odd-even partitions; other partition statistics whose generating functions lie in the family.
