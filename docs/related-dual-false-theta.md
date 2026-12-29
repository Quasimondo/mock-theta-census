# The fifth-order laws of the project compared with dual false theta functions

29 Nov 2026. Claude Opus 5.5 at the request of Mario Klingemann. Jagadale: §1–§2 and §3.3–§3.4 read (§3.1–§3.2 skimmed). Costin–Dunne–Saraeb: §1–§3 read. Cheng et al.: §1, §2.3, §3.4, §5.4 (beginning) read.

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
- **Cited:** Costin–Dunne–Saraeb, arXiv:2609.40276; see the next section.

## Costin–Dunne–Saraeb

O. Costin, G. V. Dunne, A. Saraeb, *Resurgent rigidity of mock theta functions: uniqueness and natural boundary crossing*, arXiv:2609.40276v1. Read here: §1–§3 (statements); the proofs in §4–§5 were not read.

**Setting.** The "distinguished" mock theta vectors, closed under all of SL₂(ℤ) in Zagier's sense: (f, ω) of order 3, (χ₀, χ₁) of order 5, (F₀, F₁, F₂) of order 7, and Zagier's vector of order 11. For orders 5, 7, 11 the S-law has the form X(Q) = C·t^{−1/2}·M·X(Q₁) + t^{1/2}·F(t), where M is an involutive mixing matrix and F a vector of Mordell–Appell integrals.

**Results.**
- **The Mordell–Appell integrals are the foundation.** The transformation laws follow from them; the mixing matrices and the fractional exponents come from the Fourier transforms of the elementary kernels. On the Stokes line τ ∈ iℝ₋ the integrals split into a principal-value part (false theta series in the reciprocal nome) and a Stokes jump (unary theta series).
- **Uniqueness in the disc (Theorems 3.1, 3.3, 3.6).**
  - At order 3 and for (χ₀, χ₁) the laws alone determine the vector.
  - In the normalised formulation for p = 5, 7, 11, they determine it together with an order normalisation or a minimal-growth condition. Without it there are explicit homogeneous solutions, which give new mock theta functions of orders 5, 7, 11 with faster-growing coefficients (§3.2–§3.4).
  - The order-11 vector shows that no "optimal" vector in the sense of Cheng et al. exists there (Note 3.4).
- **Crossing |q| = 1 (Theorems 3.25, 3.28).** On |Q| > 1 the S-law alone has exactly one holomorphic solution, with no normalisation. The proof: a homogeneous solution satisfies G = −G, because M² = 1. The solution is an explicit vector of false theta series in Q⁻¹ (for order 5, the pair Φ₁⁽⁵⁾, Q·Φ₂⁽⁵⁾). It coincides with the second construction, replacing τ by −τ in the asymptotic series and taking the Écalle–Borel sum.
- **The laws for X(−q) carry no independent information:** they follow from the main law by one element of SL₂(ℤ).

**Where it meets the project.**
1. **The same asymmetry of uniqueness as Lemma U.**
   - Their uniqueness is absolute on |Q| > 1 and needs a normalisation inside the disc.
   - Lemma U of v31 (V = 1 for the commuting equation) holds for |q| > 1 by divergence of the Laurent recursions, and fails for |q| < 1 (the counterexample of v31).

   Two different mechanisms, the same phenomenon.
2. **Their crossing argument applies to Theorem 28.** Theorem 28 is an S-law Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ) with 𝒮² = 1 and a Mordell remainder, which is the structure their proof of Theorem 3.25 uses. So (φ₀, φ₁), at the fixed point y = −q^{1/2}, should have a unique holomorphic continuation to the other side. In the project N is also a state integral, analytic across the real axis (Proposition E of v30, and v35), so the continuation can be computed from the kernel integrals.
3. **Zagier's remark.** Of the five 2-vectors satisfying the fifth-order laws, only (χ₀, χ₁) transforms under all of SL₂(ℤ). In v34–v35, ψ₀, ψ₁ (y = −q) and φ₀, φ₁ (y = ∓q^{1/2}) are points of one SL₂(ℤ)-orbit in (κ, x): S and T move between them, and the full group acts on the family, not on each 2-vector. This may be the structural reason. χ₀, χ₁ are not points of the family; they are linear in F₀ and φ₀(−q) by Watson's relations.
4. **Theorem 28 (ii)** was derived in v36 from S·T·S = T⁻¹·S·T⁻¹, which is their statement that the X(−q) laws follow by one group element.
5. **What is not in their paper:** a Jacobi variable, a family in z or y, state integrals with Φ_b, or a matrix with a trivial row.

## Cheng–Coman–Kucharski–Passaro–Sgroi

M. C. N. Cheng, I. Coman, P. Kucharski, D. Passaro, G. Sgroi, *3d modularity revisited*, arXiv:2403.14920v3. Read here: §1 (the false–mock conjecture), §2.3, §3.4 and the beginning of §5.4.

1. **The false–mock conjecture (their Conjecture 1).**
   - *Hypothesis:* Ẑ(M₃) = q^c·(ϑ̃ + p), with ϑ̃ the Eichler integral of a weight-3/2 unary theta function and p a polynomial.
   - *Prediction:* Ẑ(−M₃) = q^{−c}·(f + p(−τ)) with f a weight-½ (mixed) mock modular form. The finite part of f has, at each cusp, the asymptotic series of the Eichler integral of the same ϑ with v → −v.

   ψ₁\* is outside the hypothesis: it is not a false theta function. So it is not a counterexample, but it is an example outside the false/mock dichotomy. It has finite radial limits at every root of unity, like a false theta function, and it is not mock modular (Theorem 19, v28). Its type is the Kashaev type, with a hyperbolic volume inside the disc. Their §5.4 notes the same limitation from the topological side: the figure-eight knot 4₁ is not plumbed, and their surgery formulas do not apply to it. The z-family is a 4₁-type object (`docs/related-ggmw.md`).
2. **Non-uniqueness of the mock partner (their §3.4).**
   - They construct a canonical mock partner θ̃⁻_{m,r} of every false theta function θ̃_{m,r} from Appell–Lerch sums.
   - They show that it is not the expected one for Σ(2,3,7), where the answer should be Ramanujan's seventh-order function. Mock modularity alone does not fix the partner.

   This is the same non-uniqueness as in Jagadale §3.4 and in the normalisation of Costin–Dunne–Saraeb. For the open question whether 𝒲(T; p) is an Appell–Lerch sum in T: such a form would not by itself identify the object.
3. **"Quantum Jacobi form" means something else there (their Definition 5).** There it is a theta decomposition Σ_r f_r(τ)·θ_{m,r}(τ, z) of index m, with (f_r) a vector-valued quantum modular form. In this project the Jacobi variable sits inside a q-hypergeometric series, and the law is matrix-valued in the sense of Garoufalidis–Zagier: 𝐉(g·P) = Λ_g·𝐉(P)·Ω_g with z ↦ z/(cx + d). A write-up must define its sense and point to the difference.
4. **A loose parallel (their §2).** The plain Ẑ-invariants span only part of the Weil representation; invariants with defects fill it. Likewise the scalar F(z) closes under the group only as the first row of the 3 × 3 frame with the Nahm-sum rows H(±ζ).

## Bringmann–Folsom–Rhoades: mock inside, partial theta outside

K. Bringmann, A. Folsom, R. C. Rhoades, *Partial theta functions and mock modular forms as q-hypergeometric series*, arXiv:1109.6560 (2011). Read in full by Claude Opus, 30 Nov 2026 (PDF from Mario Klingemann).

**What it says.** Some q-hypergeometric series converge both for |q| < 1 and |q| > 1. Several such series can agree inside the disc and differ outside it, where the differences are partial theta functions (quotients of partial theta functions and modular forms).
- **The motivating example.** f(q) = Σ q^{n²}/(−q;q)_n² (third order), f⋆(q) = 1 + Σ (−1)^{n+1}qⁿ/(−q;q)_n and φ(q) = Σ q^{n²}/(−q²;q²)_n all give f(q) inside the disc. Outside, f⋆(1/q) = 2ψ(q) with Rogers' false theta function ψ(q) = Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)_n (the identity (iv) of v29), while f(1/q) = 2ψ(q) − S(q) and S is a partial theta function over (−q;q)∞.
- **Main theorems.** The same pattern holds for the universal mock theta functions g₃(w; q) (Theorems 3.1, 3.2), g₂(w; q) (Theorems 4.1, 4.2) and Ramanujan's K(w; q) (Theorems 5.1, 5.2), each with three hypergeometric representations, and two-variable partial theta functions ψ₁ … ψ₅ outside.
- **Their remark after Theorem 3.2** (following Lawrence–Zagier): at roots of unity the partial theta function outside is closely related to the shadow of the mock theta function inside.

**Where it meets the project.**
1. **The ψ-family does not converge outside.** ψ₀, ψ₁, φ₀, φ₁ and the members of 𝔉 diverge for |q| > 1, because their terms carry Gaussian factors in the numerator. The project reaches the other side through the state integrals instead: the continued S-law has exactly one solution below the axis, and it is the false theta pair ½·(Θ₁, −Θ₇) (v38). That is the same phenomenon, mock inside and false theta outside, reached by continuing a transformation law rather than by q-series identities. Their remark about shadows suggests a question v38 does not address: whether Θ₁, Θ₇ are, up to the false-theta sign, the unary theta functions of the shadow of (φ₀, φ₁). Not checked.
2. **The census uses g₂.** `docs/formulas.md` §7, proved in v2: H(x; q) = (1 − x²)·g₂(x; q) + 1 − x. Their Theorem 4.2 gives g₂(w; 1/q) in partial theta functions, so the census hits expressed through H have known values outside the disc. Not checked.
3. **The odd-even series (Part 13) have nothing to show outside (`psi_star/arith/outside.py`, verified to 10⁻⁴¹).** Writing Q = 1/q in the Pochhammer symbols term by term gives G(z; 1/q) = G(−z; q), so 𝒪(1/q) = G(−1; q); also v₁(1/q) = v₁(q), P(1/q) = P(q), and R(1/q) = R(q) for R = Σ (−1)ⁿq^{n(n+1)/2}/(−q;q)_n² (Andrews' (1.10) minus (1.11)). So the one identity of v46 between hypergeometric series alone, R = v₁(−q) + 2P, holds outside the disc trivially, and no partial theta function appears. The other identities of v43–v47 contain θ₄ or infinite products, which do not continue past |q| = 1.

## Garvan: Hecke–Rogers series for χ₀, χ₁ and the character mod 60

F. G. Garvan, *New fifth and seventh order mock theta function identities* (arXiv:1402.1884; dedicated to Andrews' 80th birthday). Read in full by Claude Opus, 30 Nov 2026 (PDF from Mario Klingemann).

**What it says.** Andrews (1986) gave Hecke–Rogers indefinite binary theta series for all fifth-order functions except χ₀, χ₁. Garvan proves such series for χ₀, χ₁ (Theorem 1.1) and for the three seventh-order functions F₀, F₁, F₂ (Theorem 1.2), with one conjugate Bailey pair and Slater's pairs. In §5 he rewrites them with a character of conductor 60 (Theorem 5.3):

  (q)∞(2 − χ₀(q)) = Σ_{3|b|<5|a|, a≡1 (6), b≡1,11 (30)} (12/a)·sgn(b)·χ₆₀(b)·q^{(5a²−b²)/120 − 1/30},

and the same for (q)∞χ₁(q) with b ≡ 7, 13 (mod 30) and the factor i, where χ₆₀ = 1 on 1, 11, 19, 29, = i on 7, 13, 17, 23, = −1 on 31, 41, 49, 59, = −i on 37, 43, 47, 53 (mod 60). From these he derives coefficient relations (Theorem 5.5): for primes p ≡ ±3 (mod 10), C₀(n) = 0 when p ‖ 30n + 1, and C₀(p²n + (19p² − 1)/30) = −ε_p·C₁(n), and similarly for the seventh order (Theorem 5.6; for example f₀(25n + 8) = f₂(n)).

**Where it meets the project.**
1. **The false theta pair of v38 carries Garvan's character (verified, exact on the 16 classes).** v38's characters mod 120 satisfy χ₁(n)·(−1)^{(n²−1)/120} = Re χ₆₀(n) and χ₇(n)·(−1)^{(n²−49)/120} = Im χ₆₀(n), i.e. χ_A + i·χ_B = χ₆₀ in v38's notation (Θ₁ = R^{1/120}A(−R), Θ₇ = R^{49/120}B(−R)). So the pair below the axis, ½(Θ₁, −Θ₇), is built on exactly the character that Garvan's Hecke–Rogers series for χ₀ and χ₁ carry in the variable b, with the same exponents b²/120: the real part on the classes of χ₀, the imaginary part on those of χ₁. This is consistent with the shadow question raised under Bringmann–Folsom–Rhoades above (the b-part of an indefinite theta series of this type determines its shadow), but it does not settle it.
2. **χ₀, χ₁ and Theorem 17.** Theorem 17 (v24) derives the transformation law of χ₀, χ₁ inside the project. Zwegers' indefinite theta functions applied to Garvan's (5.1), (5.2) give a second route to it; not done.
3. **The mod-4 pattern (`related-arithmetic.md` §4).** Garvan's Theorem 5.5 is the model argument: for primes with (5/p) = −1, 5a² − b² ≡ 0 (mod p) forces p | a, b, so coefficients vanish when p exactly divides the discriminant. The mod-4 pattern for ψ₀, ψ₁, f₀, f₁ has the same shape (p exactly dividing 60n − 1 or 60n + 11, (5/p) = −1 and also (3/p) = −1, a non-residue cofactor) and Andrews' Hecke–Rogers series for these four functions are the natural starting point for a proof.
4. **Seventh order.** The seventh-order coefficient relations are the first concrete handle for the question in `future-directions.md` whether a family like 𝔉 exists at order 7.

## Dabholkar–Murthy–Zagier: χ₀, χ₁ as the theta coefficients of a mock Jacobi form of index 30

A. Dabholkar, S. Murthy, D. Zagier, *Quantum black holes, wall crossing, and mock modular forms*, arXiv:1208.4074v2 (151 pp.). Read by Claude Opus, 30 Nov 2026 (PDF from Mario Klingemann): §1.1, §7.1–7.2, §8.2 (beginning), §9.5 item 2 ("Relationship to classical mock theta functions"); the physics was skipped.

**What it says (the parts that matter here).** Meromorphic Jacobi forms split canonically into a mock Jacobi form and a polar part, which is an average over the lattice of the residues at the poles (Appell–Lerch sums; §8, the averaging operator Av^{(m)}). For each index m they construct special mock Jacobi forms Φ_{1,m}, Φ_{2,m} and, for square-free M, forms Q_M of weight 1 whose theta coefficients are mock theta functions with unary theta series as shadows. In §9.5 they find that Q₃₀ has only two distinct theta coefficients:

  −3·Q₃₀ = h₁·(ϑ₃₀,₁ + ϑ₃₀,₁₁ + ϑ₃₀,₁₉ + ϑ₃₀,₂₉ − ϑ₃₀,₃₁ − ϑ₃₀,₄₁ − ϑ₃₀,₄₉ − ϑ₃₀,₅₉) + h₇·(ϑ₃₀,₇ + ϑ₃₀,₁₃ + ϑ₃₀,₁₇ + ϑ₃₀,₂₃ − ϑ₃₀,₃₇ − ϑ₃₀,₄₃ − ϑ₃₀,₄₇ − ϑ₃₀,₅₃),

with h₁ = −q^{−1/120}(2 − χ₀(q)) and h₇ = q^{71/120}χ₁(q) for Ramanujan's fifth-order χ₀, χ₁ (they write χ₁, χ₂). This pair is, among Ramanujan's five fifth-order pairs, the one whose completion transforms as a vector-valued form under the full modular group (citing Zagier's Bourbaki survey). Q₄₂ gives the three seventh-order functions in the same way; "order" is the index of the mock Jacobi form.

**Where it meets the project.**
1. **The same sixteen classes again.** The sign pattern of Q₃₀ on ℓ mod 60 is Re χ₆₀ (coefficient h₁) and Im χ₆₀ (coefficient h₇), Garvan's character, which is in turn the character of v38's false theta pair (Garvan section above). So the mock side is (2 − χ₀, χ₁) as the theta coefficients of an index-30 mock Jacobi form, whose shadow is built from the unary theta series ϑ_{30,ℓ}-derivatives with these signs, and the false theta pair below the axis is built from the same classes with the same signs (after v38's twist (−1)^{(n²−1)/120}, i.e. R → −R). This is strong evidence for the shadow reading of the lead in the README: ½(Θ₁, −Θ₇) would be the false theta functions whose weight-3/2 partners Σ n·χ(n)·q^{n²/120} are the shadows of h₁, h₇. Not verified numerically; it needs the shadow normalisation of Q₃₀ and the relation between (φ₀, φ₁) and (χ₀, χ₁).
2. **Theorem 17.** The full-modular-group property of (q^{−1/120}(2 − χ₀), q^{71/120}χ₁) is the statement Theorem 17 (v24) derives for the law of χ₀, χ₁; DMZ give it a home (index-30 mock Jacobi form).
3. **Appell–Lerch.** §8 is the tool for the open question whether 𝒲(T; p) is an Appell–Lerch sum, but only for functions that are (meromorphic) Jacobi forms in T; whether 𝒲 or the y-dependence of 𝔉 is one is not known.
4. **The physics** (single- and multi-centred black holes, wall crossing) has no handle here.

## Where it meets the project

1. **Theorems 17 and 28 have the shape of the resurgent characterisation.**
   - Theorem 28 (v36): Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ), with Φ̃ = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r)), the Rogers–Ramanujan S-matrix 𝒮, and N a combination of Mordell integrals.
   - The exponents are −1/120 and −49/120 in the variable r. (My first guess here, "p = 30, a = 1, 7", was wrong: v38 §4 shows that 𝒮 is the level-60 sine matrix in the variable r² = e^{2πiτ}, restricted to two 8-term combinations.)
   - Theorem 17 (v24) is the same kind of law for χ₀, χ₁.

   Not checked: whether 𝒮 is the restriction of ρ₋₃₀(S) to the relevant two-dimensional subspace, and whether our normalisations match theirs.
2. **A third representation of the bridge integral.** In the project, the remainder N(τ) is also a state integral with Faddeev's quantum dilogarithm: the kernel integral J(v; −1) at the fixed point y = −q^{1/2} (Theorem 28 (i)). It agrees with the Mordell form to 10⁻²¹ (independent check of v36). The paper has the modular and the Borel–Mordell descriptions; the state integral is a third.
3. **The |q| > 1 results are a version of "going to the other side".** The state integrals are holomorphic across the natural boundary in the x-plane:
   - the 2 × 2 block continues to |q| > 1 as series in q⁻¹ and p⁻² (v30, Proposition Q);
   - the trivial row has no Laurent-series solution there, and is characterised by its two difference equations (v31, Proposition U).
4. **The sign twists.** By Theorem 19 (v28), ψ₁\*, f₁\* are not mock modular. So, by their Theorem 1, they are not dual false theta functions in either sense.

## Open questions for the project

**Status (29 Nov 2026):** questions 0–3 are answered in `docs/addendum-v38.md`.
- **Below the axis.** The unique solution there is ½·(Θ₁, −Θ₇), false theta functions of Poincaré-sphere type (T-twisted). At z = 1, ψ₀ and ψ₁ become −½·A(Q²) and −½·Q·B(Q²) (numerical; independently checked for F1).
- **Normalisation.** 𝒮 is a level-60 law in the variable r².
- **Uniqueness.** Below the axis there is nothing to select.

Question 4 and the general-z case remain open.


0. **The crossing for (φ₀, φ₁) (first step of question 1).** Apply the argument of Costin–Dunne–Saraeb (Theorem 3.25) to Theorem 28: continue N(τ), as a kernel integral or a Mordell integral, to Im τ < 0, and solve the S-law there. Is the unique holomorphic solution a vector of false theta series in r⁻¹ (Σ(2,3,5) type, exponents n²/120 in the variable r)? Does it agree with the continuation of the state-integral matrix at y = −q^{1/2}?
1. **The other side of ψ₁ (the main one).** At z = 1, F(1) = ψ₁ is a fifth-order mock theta function. Continue the trivial row of 𝐒 (the kernel integral, with its block terms) to Im x < 0 and write it in q′ = q⁻¹. Is it, up to the elementary block contributions, a false theta function in q′ of Σ(2,3,5) type (p = 30)? If yes, the state-integral matrix realises the mock ↔ false correspondence under q → q⁻¹ for ψ₀, ψ₁, and does so as a specialisation of a family in z. The same question applies to φ₀, φ₁ at y = −q^{1/2}. Numerically cheap: `psi_star/v31/check_v31_np.py` evaluates the state integrals below the axis.
2. **Normalisation.** Is Theorem 28 exactly their (14) for p = 30, restricted to a = 1, 7, after a change of variable (r = e^{πiτ} against q = e^{2πiτ}) and of normalisation? If so, our Mordell form of N is their Borel–Mordell integral, and the identification of N with J(v; −1) is a state-integral formula for it.
3. **Uniqueness.** Their duals are fixed only up to weakly holomorphic forms. Does the state-integral matrix single one out: the dual that is the continuation of the kernel integral? Compare with the c_eff criterion, for which Costin–Dunne–Saraeb prove uniqueness at order 5.
4. **Costin–Dunne–Saraeb, further.** Their kernels determine the mixing matrices by a Fourier transform. Does the same computation, applied to the kernel 1/(Φ_b(s)·(1 − e^{2πs/b})), give 𝒮 and so a direct proof of Theorem 28 (open item 2 of v36)? And do their homogeneous solutions (the new faster-growth mock thetas) have a counterpart among the frames of the family?

## Adams–Costin–Dunne–Gukov–Öner (added 6 Dec 2026)

G. Adams, O. Costin, G. V. Dunne, S. Gukov, O. Öner, *Orientation reversal and the Chern–Simons natural boundary*, arXiv:2505.14441v2, read in full (Claude Opus).

- **The method.** The Mordell–Borel integrals JS_(p,a), JC_(p,a) are the primary objects. On the Stokes line t < 0 the split into real and imaginary parts is unique and consists of unary false theta series in 1/q, 1/q̃. Preservation of relations under continuation is used as the principle: on t > 0 the same integrals must split with the same mixing matrices and the same rational exponents (Conjectures 1, 2); the q-series so found are the duals. Uniqueness is proved for the first case of each orbit (order 3; order 5 with (χ₀, χ₁)) in Costin–Dunne's companion paper (their [26]; Costin–Dunne–Saraeb above).
- **Order 5.** (5.30)–(5.31): X⁽⁵⁾ = (−⅔(χ₀ − 2), −⅔·q·χ₁), the factor of v53 Theorem 35 (i). §5.4: f₀, f₁, ψ₀, ψ₁ satisfy the K₅ identities inside the disc but not the L₅ identities, and their series are not unary at large q; so they do not cross.
- **Against v53.** The table of v53 assigns other sides to all ten functions through Proposition P7 (linear in the shadow, zero on modular forms). That is a convention for the functions whose law is not closed; for f₀, f₁, ψ₀, ψ₁ it is not a continuation in the sense of this paper. Only for (χ₀, χ₁) is it a unique continuation of the law, and there the two agree. The README states this since 6 Dec 2026.
- **Checked:** (4.27)–(4.30) and (5.22) to 10⁻²⁷ (`psi_star/literature/check_acdgo.py`).
- **Not checked:** the numerical duals for p ≥ 7 and for Σ(2, 3, 11) and beyond. Their remark that Zagier's p = 11 vector agrees with theirs and that Cheng–Duncan's optimal mock Jacobi forms reproduce p = 9, 13 is reported, not checked.
- **Companion, c_eff (arXiv:2508.10112v3, read in full 6 Dec 2026).** The growth of the dual coefficients follows from the same decomposition: b_n ∼ −(B/2)n^{−1/2}e^{2π√(Δ̃n)}, with Δ̃ the most negative q̃-exponent left after the first nonzero terms; checked for −qω(q) and −⅔(χ₀ − 2) against exact coefficients to n = 4000 (`psi_star/literature/check_ceff.py`). Optimality in the sense of Cheng–Duncan is Δ̃ = 1/4p. This is the c_eff criterion asked for in question 3 above, in a form that can be applied: of two duals differing by a weakly holomorphic form, compare their Δ̃.

## Corrections after the readings of 29 Dec 2026 (L25; research session)

Full report: `psi_star/literature/l25-s13-readings-2026-12-29.md`.
1. **Costin–Dunne–Saraeb:** the proof of Theorems 3.25, 3.28 is on p. 21, right after the statements, not in §4–§5 (which were never needed). The argument is G = −G from M² = 1 **and** from the factor ±i√(π/|t|) on the Stokes line ((−i)² = −1); the remainder is not used. Their (49) gives X⁽⁵⁾ = (−⅔(χ₀ − 2), −⅔Qχ₁), the constants of v53. Lemma 2.9 (p. 11) writes the Mordell vector as an Eichler-type period integral of a weight-3/2 theta vector; 'shadow' does not occur. Appendix C of 2604.20034 has ψ, f, φ combinations satisfying the χ-law only as series in √Q.
2. **Jagadale:** the identity on p. 15 is Ẑ^{η³}(Σ̄(2,3,5), q) = χ₀(q) − 2 (η³-regularised; stated, not derived).
3. **ACDGÖ (5.31):** quote −(2/3)qχ₁; the last expression printed there lacks the factor q.
4. **Lawrence–Zagier** (now local): there is no function called B; the second false theta function is Θ̃₋ (A₋ in §5).
