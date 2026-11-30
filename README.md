# mock-theta-census

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24443194.svg)](https://doi.org/10.5281/zenodo.24443194)

A numerical census of Ramanujan-style q-series that led to one q-hypergeometric family,

  **𝔉(z, y; q) = Σₙ≥0 zⁿ q^{n(n+1)/2} (y; q)ₙ**,

which contains Ramanujan's fifth-order mock theta functions ψ₁, ψ₀ (y = −q; z = 1, q), φ₀, φ₁ (y = −q^{1/2}; z = q^{∓1/2}) and the sign twists ψ₁\*, ψ₀\* (y = −q; z = −1, −q), each up to a power of q. The family has an exact formula in terms of state integrals of Faddeev's quantum dilogarithm. Its 3 × 3 frame of q-series transforms under the full modular group with those state integrals as cocycle.

**Main findings** (each with its status; the details, with references, are under [Main results](#main-results)):

- **An exact formula for every member (proved).** Each member is a state integral plus state integrals times the same family at the dual point (Theorems Z, Y, Y′). Its growth at roots of unity is the volume of an ideal tetrahedron with shape W² + W = 1/z, and the tetrahedron flattens exactly at Ramanujan's point z = 1 (Theorems 13–15′). *Item 7.*
- **A quantum Jacobi form under SL₂(ℤ) (proved).** The frame transforms under S and T for all z, y (Theorems 26, 29). For y = −q it is a matrix-valued holomorphic quantum Jacobi form of weight ½ on Γ₀(2), with an exact domain and a natural boundary (Theorems 20–25, 30). *Item 7.*
- **The classical laws as special cases (proved, given classical identities).** At the classical points the formula becomes the transformation laws of the fifth-order mock theta functions. Their Mordell integrals are also state integrals (Theorems 16, 17, 28). *Item 7.*
- **Mock becomes false across the real axis (proved, given the classical laws of Theorems 17, 28; v38, v51–v53).** The same kernel integrals continue below the axis. There the law has one solution, a pair of false theta functions of the Poincaré sphere. The reason (v51): the kernel integrals are the period integral of one weight-3/2 theta pair; it is the shadow of (φ₀, φ₁) above the axis, and its Eichler integral is the false theta pair below. For ψ₀, ψ₁ the kernel integral below the axis is a period integral on its second sheet (v52). The other sides of all ten fifth-order functions are multiples of the two false theta functions of the Poincaré sphere (table in v53). So the state integrals realise the mock ↔ false correspondence of q → 1/q. For the sign twist at y = −q^{1/2} the law is half free and half rigid on each side, so there the other side is not a single function (v39–v41). *Item 7.*
- **One single sum for the whole family (proved; not new in substance).** Theorem 32 writes every member through one Nahm-type sum and its partial sums. It is the companion of an identity on page 27 of Ramanujan's Lost Notebook, as stated by Dixit–Kumar (arXiv:2411.06412). Whether the companion itself is in print is open. *Item 7.*
- **A new term in a published asymptotic (derivation, verified against exact counts).** The number OE(n) of odd-even partitions of Andrews has, after Jang's main term, a parity term (−1)ⁿ·W(n) of size n^{−3/4}e^{√(Cl₂n)}, with Cl₂ the volume of the regular ideal tetrahedron. At n = 6000 it matches what is left of the exact count to 16 digits. A second conjecture, for the theta-weighted sums Σⱼ(−1)ʲOE(n − j²), is led by an oscillation of the same exponential rate √(Cl₂n) (v47). Beyond that, a sum over all roots of unity with dual terms reproduces OE(40 000), a 118-digit number, to a relative error of 6·10⁻¹¹⁶ (v48; it is an approximation, not exact by rounding, v49). *Item 11, and the note [`docs/odd-even-partitions-note-v4.md`](docs/odd-even-partitions-note-v4.md).*

**Status.** All proofs were written by an AI model (Claude Fable 5.2). Each addendum through v54 was rechecked numerically by a second model (Claude Opus 5.5) with separate code (spot checks from v37 on); v53 and v54 have not been yet. The addenda through v48 were attacked in adversarial stress tests (rounds 1 to 5). No proved claim was violated; in round 5 one numerical claim of v48 about the counts failed and was withdrawn in v49. No mathematician has refereed any of it. As far as we could find, the family as a whole, its exact formula, its frame under SL₂(ℤ), the volume rule, and the passage from the sign twist (z = −1) to Ramanujan's functions (z = 1) are not in the literature. **We'd be glad to hear if they are.**

**Where to start.**

| To read | Document |
|---|---|
| The theorems on the family, in logical order, with one statement of the results, a map of the proofs and where a referee should look | [`docs/zfamily-theorems-v1.md`](docs/zfamily-theorems-v1.md) |
| The case z = −1 in full (ψ₁\*, ψ₀\*: exact formulas, Borel summability, laws at roots of unity), and the shared tools | [`docs/psi-star-theorems-v1.md`](docs/psi-star-theorems-v1.md) |
| The partition result, for outside readers | [`docs/odd-even-partitions-note-v4.md`](docs/odd-even-partitions-note-v4.md) |
| How it relates to other work (GGMW; dual false theta functions; 3d modularity; odd-even partitions and the Lost Notebook) | [Related work](#related-work), [`docs/related-ggmw.md`](docs/related-ggmw.md), [`docs/related-dual-false-theta.md`](docs/related-dual-false-theta.md), [`docs/related-arithmetic.md`](docs/related-arithmetic.md) |
| Formulas to copy (LaTeX, Unicode, plain text, Mathematica) | [`docs/formulas.md`](docs/formulas.md) |
| Interactive pages: the explorer and the classifier | [quasimondo.github.io/mock-theta-census](https://quasimondo.github.io/mock-theta-census/) ([Explorer](https://quasimondo.github.io/mock-theta-census/explorer-v4.html), [Fingerprints](https://quasimondo.github.io/mock-theta-census/fingerprints-v3.html)) |
| Every step as it happened: the addenda v2–v54, each with scripts and (through v52) a check note | [`docs/`](docs/), `psi_star/vN/` |

**How we got here.**
1. A growth test at 19 roots of unity classifies q-series (item 1). The census of 8,869 single sums (item 2) found 25 mock theta functions, all identified, and among the bounded ones the sign twists ψ₁\*, ψ₀\* of Ramanujan's ψ₁, ψ₀.
2. Working out what they are gave identities, quantum modular laws with the tetrahedron volume, and exact state-integral formulas with Borel summability (items 3–6).
3. That led to the family F(z) = 𝔉(z, −q; q), from ψ₁\* at z = −1 to ψ₁ at z = 1 (item 7). Then to the matrix of state integrals, the second variable y, the full modular group and the crossing of the real axis (the later bullets of item 7). The partition result (item 11) came from the sign twist at y = −q^{1/2}.
4. Two other findings along the way: the same sign twist gives bounded companions of other mock theta functions (item 8), and a census of 6,327 double sums found one mock-theta-like double sum D = θ₄·f + 4R (item 9).

**Status labels.** Every item or bullet under Main results carries one of four labels: **proved** (a complete argument is written in the cited addendum), **proved in part** (the label says which part), **numerical** (verified, usually to 15–50 digits) or **heuristic** (a derivation or fit not verified to that standard). "Exact to qᴺ" is a series check that accompanies a proof, not a status. From addendum v3 on, the addenda were written by Claude Fable 5.2, and each one through v48 was rechecked independently by Claude Opus 5.5 with separate code (the `check_*.py` scripts and the note at the top of each addendum; spot checks from v37 on). The analytic estimates in the proofs were read but not checked line by line, and no mathematician has refereed them yet. Computations used Arb ball arithmetic (python-flint) and mpmath at 30–300 digits, and exact integer arithmetic for series identities.

A running account for a fresh session (one paragraph per addendum, a status table, notation, numerical methods; long) is [`docs/psi-star-handoff.md`](docs/psi-star-handoff.md).

**For referees.**

- **The main document** is [`docs/zfamily-theorems-v1.md`](docs/zfamily-theorems-v1.md). It has the results for the whole family in one notation (§0.0 in brief, §0.2 the statements), the map of the proofs and the places most in need of checking (§0.6).
- **Its parts.** Parts 1–8 are the exact formula, the state integrals, the volume rule and z = 1. Then come the matrix and Γ₀(2) (Part 9), two Jacobi variables and SL₂(ℤ) (Part 10), the other side of the real axis (Part 11), the single sum (Part 12) and the partitions (Part 13).
- **The case z = −1** is in [`docs/psi-star-theorems-v1.md`](docs/psi-star-theorems-v1.md), in the same format.
- **Questions a strict referee would ask,** with where the project stands on each, which parts are conceded, and a proposed minimal core (the exact layer) for a human check: [`docs/referee-questions-v1.md`](docs/referee-questions-v1.md).
- **Stress tests.** The addenda through v48 were attacked numerically in five adversarial rounds (the fourth in two parts), each inequality and identity on its full stated domain with independent code. No claim was violated in rounds 1 to 4b. In round 5 one numerical claim of v48 failed (see below). The reports give the implicit constants and list missing hypotheses and wording gaps.
  - Round 1, [`docs/psi-star-stress-test-v1.md`](docs/psi-star-stress-test-v1.md): addenda v2–v21. Its findings are corrected in `docs/addendum-v26.md`.
  - Round 2, [`docs/psi-star-stress-test-v2.md`](docs/psi-star-stress-test-v2.md): v22–v26, and what round 1 left untested. Its findings are corrected in `docs/addendum-v27.md`. The main point: the O(1/X) term of the volume rule (Theorem 15) is not uniform in z; v27 writes the error out in the parameter X·Vol(z), and a version with constants uniform in z is open.
  - Round 3, [`docs/psi-star-stress-test-v3.md`](docs/psi-star-stress-test-v3.md): the matrix chapter (v30–v33, with v27–v29). It found Λ_g multiplicative numerically (open in v33; proved since in v37, Theorem 30), the radius ½ of the Taylor series of Ω_γ at 0, and one wording correction to v29.
  - Round 4, [`docs/psi-star-stress-test-v4.md`](docs/psi-star-stress-test-v4.md): Parts 10–13 (v34–v45). It confirmed v45's coefficients by an independent method, identified the Borel singularity of the q = 1 series as −2π²/5, and explained the remainder of OE(n) after M and W: the roots of unity ±i and e^{±2πi/3}, the fourth roots dominating asymptotically (e^{0.504√n} against e^{0.468√n}).
  - Round 4b, [`docs/psi-star-stress-test-v4b.md`](docs/psi-star-stress-test-v4b.md): v46, v47. The second conjecture holds (−2p(n)/C(n) − 1 = 1.2·10⁻⁴¹ at n = 20 000), and its remainder comes from the roots of order 6 and 10 (±iCl₂/18, ±iCl₂/50), not from q = ±i, reproduced to 2.4·10⁻¹¹. Folsom–Males–Rolen–Storzer's constants hold with the phase, and they identify round 4's constants at q = ±i in closed form.
  - Round 5, [`docs/psi-star-stress-test-v5.md`](docs/psi-star-stress-test-v5.md): v48. The expansions at all roots of unity (38 classes, N ≤ 20), the closed forms (60 digits), the Stokes constants and Proposition K hold. The dual factor 𝒪(ζ̄·e^{−4π²/(N²w)}) holds in the w-plane at N = 2, 4, 6, 8 through nine coefficients, in directions near the imaginary axis; at real w it depends on the resummation. One claim failed: the 34-term sum for OE(n) is not exact by rounding (off by ½ or more at 31 of 418 n ≤ 6001). And at odd N a second exponential is present beyond all orders. Both are answered in `docs/addendum-v49.md`.
- **Not yet stress-tested:** v49 (the answer to round 5) and v50 (the Habiro-ring test), each with one spot check, and v51, v52 (the period integrals behind v38; Theorems 33, 34 spot-checked from the q-series), and v53, v54 (all ten fifth-order functions; order 3 and the q-series outside; spot-checked, and the factor −3/2 compared with Costin–Dunne–Saraeb). Brief for round 6 (v49–v54): [`docs/psi-star-stress-test-brief-v6.md`](docs/psi-star-stress-test-brief-v6.md). Everything through v48 has been.

## Main results

1. **A validated classifier (numerical).** Along q = e^{−t}ζ, fit log|g| = c/t + α log t + β + γt (+ exponentially small terms) at 19 roots of unity ζ, and test whether κ = c·m²/4π² is rational and whether the fit is exact.
   - On a labeled catalog of 51 known functions, it classifies every one correctly except a sum of two modular forms with different q-offsets, which is a documented limitation.
   - It recovers known normalizations (q^{−1/24}f, q^{−1/60}f₀, q^{−1/168}F₀ of order 7) and dilogarithm values of non-modular Nahm sums to 11–12 digits.
2. **A census (numerical).** All 9,936 formulas Σ ±q^{(An²+Bn)/2} × (one or two q-product factors from a fixed list) are classified. They reduce to 8,869 distinct functions: **25 mock, 28 modular, 1,357 bounded at all 19 roots**, and the rest rejected.
   - 23 of the 25 mock hits are known functions, rescalings, or specializations of universal mock theta functions. This includes the elementary identity **H(x) = (1−x²)·g₂(x,q) + 1 − x** (proved by telescoping), which identifies two hits as g₂(∓ω, q).
   - The other two hits are ½ψ + ½ψ\*, i.e. mock only in Ramanujan's original sense.
3. **Identities for ψ\* (proved, `docs/addendum-v2.md`; exact to q³⁹⁹):**
   - (I) 2ψ₀\* = f₀\* − θ₄·R₀,  (II) 2ψ₁\* = f₁\* + θ₄·R₁

   with f₀\* = Σ(−1)ⁿq^{n²}/(−q;q)ₙ, f₁\* = Σ(−1)ⁿq^{n²+n}/(−q;q)ₙ, θ₄ = Σ(−1)ⁿq^{n²}, R₀ = Σ(−1)ⁿq^{n²}/(q;q)ₙ, R₁ = Σ(−1)ⁿq^{n²+n}/(q;q)ₙ (R₀, R₁ are Ramanujan's entire Rogers–Ramanujan function at a = 1, q). These are the z = −1 analogues of the classical bilateral-series identities for f₀ + 2ψ₀ and f₁ + 2ψ₁; the method of relating fifth-order functions to modular bilateral series is that of Bajpai, Kimport, Liang, Ma and Ricci (*Bilateral series and Ramanujan's radial limits*, Proc. AMS 2015).
4. **Values and asymptotics at roots of unity.**
   - **Radial limits (proved, `docs/addendum-v3.md` §1):** at even order m the series terminates; at odd order m the terms repeat with a factor −2 every m steps, and the limit is one third of the first m terms.
   - **Resurgence (numerical, 15–30 digits):** at q = −1, ψ₁\*(−e^{−t}) = Σ cₖ tᵏ/k! with integer cₖ = 1, −1, 27, −1237, …, Borel singularity at −π²/60 and Stokes data in ℚ(√5), matching R₀, R₁ exactly (`docs/addendum-v2.md`); at q = i the singularity is at −π²/240; at q → 1 at π²/3 ∓ i·Cl₂(π/3), with closed-form Stokes constants (`docs/addendum-v3.md` §3).
5. **Quantum modularity of ψ\*: the three laws** (`docs/addendum-v3.md`–`v5.md`; found numerically and rechecked independently; the forward law is now proved, inside the disk in v19 and at the roots e^{2πi/X} in v20, v21, see item 6).
   - **Forward law (proved in part: the leading term, v20, v21; the correction s̄₁ is numerical):** As X → ∞, ψ₁\*(e^{2πi/X}) = C̄·t^{−1/2}·e^{−S̄/t}·W(e^{−πiX})·(1 + s̄₁t + …) + O(1), with t = −2πi/X, S̄ = π²/3 + i·Cl₂(π/3), C̄ = √(π/√3)·e^{5πi/12}, s̄₁ = 1/4 + i√3/54, and a **new dual sum W(ξ) = Σ(−1)ʲ ξ^{j²+j}(ξ;ξ²)ⱼ**. The growth rate is Cl₂(π/3)/2π: the volume of the regular ideal tetrahedron, half that of the figure-eight knot complement. This explains why earlier fits under Γ₀(2) found a weight of ≈ 0.508 instead of ½.
   - **The W family (proved, v4):** W = G(−q) has exactly one companion W₃ = G(−q³) in G(z) = Σ zʲq^{j²}(q;q²)ⱼ, with bilateral identities (V), (VI) of the same type as (I), (II) and Ramanujan's ψ(q) = Σq^{n(n+1)/2} as prefactor.
   - **Converse and mirror laws (numerical; v4, v5):** (W, W₃) goes back to (ψ₀\*, ψ₁\*) through a 2×2 matrix with golden-ratio entries and Rogers–Ramanujan phases; near q = −1 the pair goes to itself under x ↦ (x−1)/(2x−1) ∈ Γ₀(2) with weight ½.
   - **Three sectors (numerical, v5; the forward law is proved in v19):** inside the unit disk (along horocycles) all three laws hold to about 10⁻²⁹, and the decaying sector of the forward law carries q̃·W₃(q̃). So the sectors (trivial, growing, decaying) of ψ\* pair with the basis (1, W, q̃W₃).
   - **The same pattern for F₀\*, F₁\* (numerical; v8, v9):** their duals are 𝒥(r) = Σ r^{2m²+m}/(−r²;r²)ₘ and 𝒦(r) = 2Σ r^{(n+1)²}(−r²;r²)ₙ, unsigned fifth-order-type sums at a half shift, with a new bilateral identity (VII) 𝒥 + 𝒦 = ψ(r)(r²;r⁴)∞·Σ r^{m(m+1)/2}/(r²;r²)ₘ (exact to r³²⁹, not proved), and 𝒥 goes back to (q^{−1/120}(F₀\* − 1), q^{71/120}F₁\*), the exponents of Ramanujan's unsigned pair. Both families are closed two-way dualities.
6. **Exact formulas and their proof** (`docs/addendum-v6.md`–`v17.md`, `v19.md`–`v21.md`, `v25.md`, `v26.md`).
   - **One function behind both sides (proved, v6; an instance of the rank-one Nahm theory, see Related work):** R₀, R₁, the bilateral parts of the W family, and X, Y of (III), (IV) are all values of the Nahm-type sum H(z;q) = Σ zᵐq^{m²/4}/(q;q)ₘ, with Casoratian identities X·N₀ + N₁·Y = 1 and E₊′E₋ + E₋′E₊ = 2.
   - **State integrals (proved, v7 + v12 §4.1):** the bilinear combinations 𝓑₁…𝓑₄ that carry the growing and decaying sectors are one-dimensional state integrals ∫Φ_b(y)·e^{−πiy²/2 + 2πuy}dy of Faddeev's quantum dilogarithm, b² = x. Their stationary-phase constants reproduce the measured ones exactly (`psi_star/knot/saddle_B.py`).
   - **The exact formula (proved, v11 + v12):** ψ₁\*(q) = P·J + (κ/2)·[𝓑₂·p·W₃(p) − 𝓑₄·W(p)], where P·J = P·∫ e^{−πiy² + πy/b}/(Φ_b(y)(1 + e^{2πy/b}))dy is a state integral with a kernel, p the dual nome; likewise for ψ₀\*, f₁\*, f₀\*. The kernel is of the same kind as the tanh kernel in the trivial-connection state integral of the figure-eight knot (Garoufalidis–Gu–Mariño–Wheeler, arXiv:2111.04763); their proof does not carry over, and v12 uses a geometric series of kernel-free integrals and a three-term recursion whose generating sums are W, W₃.
   - **Borel summability (proved, v13–v17, using the Nevanlinna–Sokal theorem):** the perturbative series Φ has a closed form (301 exact coefficients); P·J is analytic and has Φ as its asymptotic expansion, with factorial constants, on the sector −210° ≤ arg t ≤ 10° (which includes |q| = 1, where ψ₁\* does not exist); hence **P·J is the Borel sum of Φ** in the directions −120° … −80°. So for |q| < 1: ψ₁\* = (Borel sum of its perturbative series) + (state integrals) × (dual series), as a theorem.
   - **The forward law as a theorem (proved, v19):** steepest-descent contours with closed-form heights give 𝓑₄, 𝓑₃ = (4/3)^{1/4}e^{∓iπ/12}e^{−i·Cl₂/t}(1 + O(t)) and 𝓑₂, 𝓑₁ = (4/3)^{1/4}e^{±iπ/12}e^{+i·Cl₂/t}(1 + O(t)), uniformly for 0 ≤ arg x ≤ 11° including tangential approach. Hence, for 0 < arg x ≤ 10°, ψ₁\* = 𝒮[Φ₁] + (π/√3)^{1/2}t^{−1/2}[e^{5πi/12}e^{−S̄/t}W(p)(1 + O(t)) + e^{−5πi/12}e^{−S/t}p·W₃(p)(1 + O(t))], and the same for f₁\*, ψ₀\*, f₀\*: the law of item 5 with its constants, a Borel sum, exact dual functions and error terms. Checked against ψ₁\* summed directly up to |ψ₁\*| ≈ 10²⁷, where the first correction comes out as s̄₁ = 1/4 + i√3/54 (`psi_star/v19/check_thm68.py`). The converse and mirror laws are still numerical.
   - **At roots of unity e^{2πi/X} (proved, v20, v21, v25):** for even X ≥ 2 (X = 2: v25), ψ₁\*(e^{2πi/X}) = P·[J + I(1/(2b)) − I(−1/(2b))] exactly, with Faddeev's Φ_b at real b (the dual series become 1 there). Hence ψ₁\*(e^{2πi/X}) = 3^{−1/4}·(X/2)^{1/2}·e^{Cl₂(π/3)·X/2π}·e^{2πi/3 − iπX/6}·(1 + O(1/X)), and the same times e^{2πi/3} for ψ₀\*: the law as measured on the unit circle is a theorem for even X. For odd X ≥ 1 (v21; X = 1, 3: v25) the radial limit, one third of a period by the odd-root rule, equals P·[J − ⅓I(1/(2b)) − ⅓I(−1/(2b))], because W → ⅓ and p·W₃ → −⅓ at p = −1, and its asymptotics is one third of the same expression. So the forward law ψ₁\*(e^{2πi/X}) ≈ C̄·t^{−1/2}·e^{−S̄/t}·W(e^{−πiX}) is a theorem as X → ∞ through either parity. Checked against the exact sums up to X = 3201; the next term is −2πi·s̄₁/X for both parities (`psi_star/v20/check_thm10.py`, `psi_star/v21/check_thm12.py`).
7. **The z-family: a bridge to Ramanujan's mock theta functions** (`docs/addendum-v18.md`, `docs/addendum-v22.md`, `docs/addendum-v23.md`, `docs/addendum-v24.md`, `census3/zfamily/`, `psi_star/knot/`).
   - **Exact formula for every z (proved, from v12):** F(z) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲(T) + p·T·I(a/b)·𝒲(p²T)], z = e^{2πia}, with T = e^{πi(2a−1)/x}: the dual side carries a Jacobi variable transformed as a → a/x. ψ₁\* is the case a = ½.
   - **Tetrahedron volumes (proved in part: at the even roots of unity e^{2πi/X} for every z ≠ 1 on the unit circle, constant and phase included, v23 Theorem 15; elsewhere numerical, 10⁻²⁶ … 10⁻³⁶):** the growth of F(z) at roots of unity is Vol(z)/2π, where Vol(z) is the volume of the ideal tetrahedron with shape W, W² + W = 1/z; the dominant saddle is the root with Im W > 0. Both state integrals are proved to have the predicted asymptotics for every z: the decaying one in v19 (Theorem 7; for 0 ≤ arg x ≤ 60° by v26), the growing one in v22 (Theorem 13, at real x and in a small sector), on a contour whose heights are closed-form (the ray Im w = 2π, the imaginary axis, the edge of the strip, the vertical line through the saddle, the real axis). At even roots of unity F(z; e^{2πi/X}) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b) + z^X·I(a/b)] exactly (v22, Theorem 14; checked to 10⁻⁹ … 10⁻¹³). The kernel integral is bounded at real x by an elementary argument: for real b Faddeev's dilogarithm has modulus 1 on the real line, so |P·J(a/b)| ≤ 1/(2√2·sin πa) (v23, Lemma J). Together these give F(z; e^{2πi/X}) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t}·(1 + O(1/X)) for even X → ∞ (v23, Theorem 15). The error is not uniform near z = 1: with κ = X·Vol(z)/2π it is at most C(z)/X + e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}/(2·X^{1/2}·sin πa) + |W|·e^{−2κ}·(1 + O(1/X)), so it is of order 1/X only once κ exceeds about ½·ln X + ln(1/sin πa) (v27, Theorem 15′; that C(z) stays bounded is measured, not proved). Odd X for z ≠ −1 is open. For example z = −1, i, ω, −ω give 1.014942, 0.696701, 0.865129, 0.486618.
   - **z = 1 and z = q (proved in part: the laws with the kernel integral, given classical Rogers–Ramanujan identities; the Mordell integral, given in addition the known law of χ₀, χ₁ and relations of Ramanujan's last letter; everything verified to 10⁻³⁰; `docs/addendum-v24.md`, `docs/addendum-v30.md` §1):** the tetrahedron flattens (Vol ≈ 2π·ln φ·|a|) and the formula of the family becomes, term by term, the classical transformation law of Ramanujan's fifth-order functions ψ₁, f₁ (z = 1) and ψ₀, f₀ (z = q). The state integrals are pure powers times the Rogers–Ramanujan S-matrix entries, for example ∫ e^{−πiy²}/Φ_b(y) dy = e^{−πi/4}·(2/√5)·sin(2π/5)·e^{−πi(b² + b⁻²)/30}; the dual series are φ₀, φ₁, F₀, F₁; and the kernel integral is a Mordell integral, 2i·q^{11/60}·P·J(1/b) = (60t/π)^{1/2}·L(2/5, 10t) with L as in Gordon–McIntosh. So the trivial sector P·J(a/b) of the family interpolates between a Mordell integral (z = 1) and the Borel sum of item 6 (z = −1). A proof of the Mordell identity from the integral itself, which would reprove the fifth-order laws, is open.
   - **The 3 × 3 matrix (proved; `docs/addendum-v30.md` to `docs/addendum-v33.md`):** the six state integrals at a and a + x form a matrix 𝐒(a, x) = 𝐉̃(ζ̃; p)⁻¹·Δ(a, x)·𝐉(ζ; q), with 𝐉 a matrix of q-series (first row 1, F(z), F(zq); the other rows from the rank-one Nahm sum H(±ζ; q)), 𝐉̃ a matrix of series in the dual nome (first row 1, p·T·𝒲(p²T), −𝒲(T)), and Δ diagonal with a weight-½ factor and the Jacobi factor e^{−πia²/(2x)} (Theorem 20; the analogue of (83) of Garoufalidis–Gu–Mariño–Wheeler). 𝐒 is holomorphic in x on ℂ \ (−∞, 0]. The q-frame transforms under Γ₀(2): 𝐉(a; x+1) = C_T·𝐉(a; x), and for x′ = x/(1+2x), a′ = a/(1+2x), 𝐉(a′; x′) = Λ·𝐉(a; x)·Ω_γ with Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′) holomorphic on ℂ \ (−∞, 0] (Theorem 21). Ω_γ continues across (−½, 0) as well, to ℂ \ (−∞, −½], which is the domain of Garoufalidis–Zagier's definition (v31, Theorem 22: a second, reflected matrix of state integrals gives a continuation through (−½, 0), and the two continuations agree below the real axis because for |q| > 1 the equation of the family has no Laurent series solution; v32, Theorem 23: the single formula Ω_γ(a, x) = 𝐒(a, x+1)⁻¹·𝐒ᶜ(a′, x′−1) on the whole domain, which also covers the point x = 0 that the gluing of v31 missed). So (1, F(z), F(zq)) is the first row of a matrix-valued holomorphic quantum Jacobi form on Γ₀(2), of weight ½. This holds for every element g = (a b; c d) of Γ₀(2), with a product formula for Ω_g along a Euclidean word and the domain cx + d ∉ (−∞, 0] (v33, Theorem 24). The domain is exact for γ: the state integrals have the negative real axis as a natural boundary (jointly in the Jacobi variable), so Ω_γ does not continue past −½ (Theorem 25). At x = 0 the Taylor series of Ω_γ is the convergent series by which the divergent perturbative series of F (for z = −1: 1/3, 1/9, 5/162, … of v3) transforms under γ (Proposition T). For |q| > 1 the 2 × 2 block is given by series in q⁻¹, but the trivial row is not: there the kernel integral is the only object.
   - **The second variable and the full group (proved; `docs/addendum-v34.md`, `v35`, `v37`):** the same formula holds for 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ with a free second argument y = −q·e^{2πic₀} (Theorems Y, Y′), with a kernel 1/(1 + e^{2πs/b}/w̃), w̃ = e^{2πic₀/x}, and the Faddeev dilogarithm in the prefactor. The dual series are the same function 𝔉 at the point z ↦ −T, y ↦ w̃·p, q ↦ p²; in the variables z = −e^{2πia₀}, y = −q^{1/2}e^{2πiκ} this is S: (a₀, κ, x) ↦ (a₀/x, κ/x, −1/x). So there is one frame 𝐉(a, c₀; x) with 𝐉(S·P) = Λ_S·𝐉(P)·W(P)⁻¹ and 𝐉(T·P) = C_T·𝐉(P) (Theorem 26): the full group SL₂(ℤ) acts, with two Jacobi variables, and Γ₀(2) was the stabiliser of the choice y = −q.
     - With lines that do not pass through 0 the formula holds for every y outside one sector, and a higher line gives the tail of the series; so the matrix of state integrals is meromorphic in both Jacobi variables and the S-law holds for all y (v35, Proposition M).
     - The inverse of the matrix of state integrals is, up to a rational matrix, the complex conjugate of the matrix at the reflected dual point (Theorem 27, v35); at y = −q this gives the inverse of the matrix 𝐒 of v30 by state integrals at the dual point.
     - The cocycle of every g = (A B; C D) ∈ SL₂(ℤ) with C > 0 (Theorem 29, v37): along the Euclidean word of g every S is applied at a positive modulus, so Ω_ĝ = W(P₁)⁻¹ ⋯ W(P_k)⁻¹ is meromorphic in both Jacobi variables and in x on Cx + D ∉ (−∞, 0], and holomorphic there for y = −q. The cocycle of v33 on Γ₀(2) is a cocycle and Λ_g is multiplicative (Theorem 30; lattice covariance plus the uniqueness Lemma U of v31). Open: the cocycle property for general y.
   - **The fixed point y = −q^{1/2}: φ₀, φ₁ (proved; the comparison of the two forms of N numerical to 10⁻²⁵; `docs/addendum-v35.md`, `v36`):** the frame of U(z; r) = Σ zⁿ r^{n(n+1)}(−r; r²)ₙ, r = q^{1/2}, is mapped to itself by S. U is the z-family of the fifth-order φ₀, φ₁ (U(1/r; r) = φ₀(r), r·U(r; r) = φ₁(r); OEIS A053258), so the family 𝔉 contains ψ₀, ψ₁, φ₀, φ₁. With Φ̃(τ) = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r)), r = e^{πiτ}: Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ) with the S-matrix 𝒮 of the Rogers–Ramanujan pair, and N is given once by the two kernel integrals of the fixed point and once by Mordell integrals (Theorem 28). Not compared with the printed laws.
   - **The other side of the real axis (the uniqueness proved; the identification numerical to 10⁻²¹ in `docs/addendum-v38.md`, proved for (φ₀, φ₁) in v51, next item):** continued to Im τ < 0, the law of (φ₀, φ₁) has exactly one solution, G = ½[N(τ) + (−iτ)^{−1/2}𝒮N(−1/τ)], and this solution is a pair of false theta functions, (½R^{1/120}A(−R), −½R^{49/120}B(−R)) with R = 1/r and the Lawrence–Zagier-type functions A, B of the Poincaré sphere. In the same sense ψ₀(q) becomes −½A(q⁻²) and ψ₁(q) becomes −½q⁻¹B(q⁻²). So one kernel integral is the period function of the mock theta pair above the axis and of the false theta pair below it (the questions of `docs/related-dual-false-theta.md`).
   - **Why: the kernel integrals are a period integral (Theorem 33; proved, given Theorem 28 (ii); `docs/addendum-v51.md`):** on the whole cut plane N(τ) = κ∫₀^{i∞} ĝ(z)(z + τ)^{−1/2}dz, κ = e^{−πi/4}/(2√120), with the theta pair ĝ = Σ n·(χ₁, −χ₇)(n)·e^{πin²z/120} of weight 3/2 (characters mod 120 of v38). Consequences: the identification of the false theta pair for (φ₀, φ₁) is a theorem, G(τ) = κ∫_{−τ}^{i∞} ĝ(z)(z + τ)^{−1/2}dz = ½(Θ₁, −Θ₇) below the axis; above it Φ̃ − κ∫_{−τ̄}^{i∞} ĝ(z)(z + τ)^{−1/2}dz is modular of weight ½ on the theta group, so ĝ is the shadow of (φ₀, φ₁); the factor ½ is the constant κ; the Mordell pair of Theorem 17 is 𝒮 times a period integral of the untwisted pair. The proof converts the Mordell integrals of Theorem 28 (ii) by partial fractions and three finite identities, checked exactly in ℚ(e^{2πi/240}).
   - **The same for ψ₀, ψ₁ (Theorem 34; proved, given Theorems 16, 17; `docs/addendum-v52.md`):** below the axis ψ₀, ψ₁ become −½A(q⁻²), −½q⁻¹B(q⁻²), as observed in v38. The kernel integrals M of the type y = −q are the period integral of the untwisted pair g^{AB} at −1/x; crossing the positive real axis in x crosses the cut of that integral, and M continues on the second sheet. The other side is the piece of the period integral from 0 to 1/x, which the law g^{AB}(z) = (−iz/2)^{−3/2}𝒮J₀g^{AB}(−4/z) turns into the false theta pair at 4x; this explains the nome q⁻² and the exchange of A and B. With v51, both identifications of v38 are theorems.
   - **All ten fifth-order functions, and the principle (Proposition P7, Theorem 35; `docs/addendum-v53.md`):** if the remainder of an S-law of weight ½ is a period integral k∫₀^{i∞}h(w)(w + u)^{−1/2}dw of a weight-3/2 theta vector, then below the axis the unique solution is the Eichler integral k∫_{−u}^{i∞}h(w)(w + u)^{−1/2}dw, and above the axis k∫_{−ū}^{i∞} completes the mock object (proved). So the other side is linear in the shadow and vanishes on modular forms. With Q = 1/q: φ₀(−q) ↦ ½A(Q), F₀ − 1 ↦ −½A(Q), χ₀ − 2 ↦ −(3/2)A(Q), ψ₀ ↦ −½A(Q²), f₀ ↦ A(Q²), and φ₁(−q) ↦ −½B(Q), F₁ ↦ −½Q·B(Q), χ₁ ↦ −(3/2)Q·B(Q), ψ₁ ↦ −½Q·B(Q²), f₁ ↦ Q·B(Q²). For (χ₀, χ₁) this is the unique solution of the continued law (given the quoted law of χ₀, χ₁); for f it comes from the formula of the family (given Theorems 16, 17); for F it is defined by Ramanujan's relations, which hold for all the other sides. The kernel integrals of the type y = −q are M(x) = 2κJ₀∫₀^{i∞}g^{AB}(z)(z + 4x)^{−1/2}dz (Lemma P6).
   - **The law against q-series outside the disc (`docs/addendum-v54.md`):** at order 3 the same principle gives f(q) ↦ 2ψ(1/q) with Rogers' false theta function ψ, and ω(q) ↦ −Q·Σ(−1)ⁿsgn(3n+1)Q^{n(3n+2)} (Theorem 36; proved, given the classical third-order law, quoted from memory and verified to 10⁻²²). 2ψ(1/q) is also the outside value of the q-series f⋆ = 1 + Σ(−1)^{n+1}qⁿ/(−q;q)ₙ, which equals f inside the disc: here the continued law and a q-series reach the same other side. At order 5 the defining series of χ₀, χ₁ converge outside the disc to 2 − A(Q) and −Q·B(Q) (verified to q¹⁵⁰), which is 2/3 of the law's values 2 − (3/2)A(Q), −(3/2)Q·B(Q). The q-series value is the pairing used for Ẑ(∓Σ(2,3,5)); the law's value is normalised by the shadow.
   - **The sign twist at the fixed point: half rigid, half free (proved; `docs/addendum-v39.md` to `v41`):** for the pair u = U(−1; r), v = U(−r²; r) the doubled law is a reflection on both sides of the axis, so one direction is rigid and one is free above and below alike; below, the continued law selects no "other side". The pair is equivalent to two single sums μ_± = Σ ε^±_n r^{n(n+1)/2} Σ_{m≤n} (−r)^m/(r²;r²)_m with sign patterns (+,−,−,+) and (+,+,−,−) (Theorem 31), each with a scalar law of weight ½: μ₋ is rigid (kernel integrals alone, false theta leading term), μ₊ is free (theta leading term, a law of the shape of a mock theta law). Neither series is identified with a known function.
   - **The single-sum formula for the whole family (proved; `docs/addendum-v42.md`):** 𝔉(z, y; q) = ½[H(−ζ)𝒯_y(ζ) + H(ζ)𝒯_y(−ζ)] with z = −ζ²y/q (Theorem 32): a Nahm-type sum times theta-weighted partial sums. At the classical points it gives uniform formulas for φ₀, φ₁, ψ₀, ψ₁ with Rogers' products. It is the companion, for the other half of a bilateral series, of the identity on page 27 of Ramanujan's Lost Notebook (Dixit–Kumar, arXiv:2411.06412), so it is not new in substance.
   - **Figure-eight knot (proved in part: the ratio 2/X, given the known asymptotics of J; the rest numerical):** ψ₁\*(e^{2πi/X}) has the exponential growth and the torsion 3^{−1/4} of the Kashaev invariant of 4₁ at N = X/2 (|ψ₁\*|/J_{X/2} → 2/X), but weight ½ instead of 3/2 and a different perturbative series, so it is not that invariant in disguise. With v20 the ratio |ψ₁\*|/J_{X/2} → 2/X is proved for even X (given the known asymptotics of J); at odd X the radial limit is one third of that size. The Garoufalidis–Zagier recipe for perturbative series of (generalized) Nahm sums, applied to ψ₁\*, reproduces the measured constants exactly: ψ₁\* behaves like a rank-1, one-tetrahedron example of their framework.
8. **Sign twists: a pattern beyond ψ\* (numerical; identities (III), (IV) proved).** Inserting (−1)ⁿ into the other catalog mock theta functions gives more companions that are bounded at all 19 roots and are not a known function at ±q: the 5th-order F₀, F₁ and the 8th-order T₀, and the family F(z) at z = i, −ω (now covered by item 7). The twist of the 3rd-order ψ is also bounded, but it is a known function: −σ\*(q)/2, the Andrews–Dyson–Hickerson companion of σ(q). Three more twists turn out to be false theta functions. None of the dense bounded twists becomes sparse after multiplying by an eta quotient, so none of them is a single Hecke-type double sum over such a product (`census3/hecke/`). F₀\*, F₁\* follow the ψ\* pattern (proved, `docs/addendum-v3.md` §4): (III) F₀\* + Σₙ≥₁ q^{n²}(q;q²)ₙ = θ₄(q²)(−q;q)∞·X(q²) and (IV) qF₁\* − Σₙ≥₀ q^{(n+1)²}(q;q²)ₙ = θ₄(q²)(−q;q)∞·Y(q²), with X = Σ(−1)ⁿq^{n²}/(q;q)₂ₙ, Y = Σ(−1)ⁿq^{(n+1)²}/(q;q)₂ₙ₊₁. Details and the full table: [`docs/twists.md`](docs/twists.md).
9. **The double sum d1151, and an identity for it.** The rank-2 census left one candidate,

     D(q) = Σ_{m,n≥0} q^{m²−mn+n²} / ((−q;q)ₘ (−q;q)ₙ).

   - **Observed (numerical):** the growth fingerprint of Ramanujan's third-order f(q) (κ = 1/24 at all 12 even-order roots), and at q = 1 an exact expansion whose large-order behaviour carries golden-ratio constants (π²/60, π·K² = 8(5+√5)/25, s₁ = (35+6√5)/300; numerical).
   - **The identity (proved):** D = θ₄(q)·f(q) + 4R(q) with R = Σ_{d>k≥0} (−1)^{d+k+1} q^{d²}/(−q;q)ₖ. Each diagonal m − n = d of D is ±f plus a finite sum of 1/(−q)ₖ (a three-line telescoping lemma), and the signs are those of θ₄. The same argument gives an identity for the whole family Σ q^{m²−mn+n²}/((zq)ₘ(q/z)ₙ) in terms of the rank generating function, a theta series and tail sums. So D is not a new mock theta function in the strict sense; whether the general-z identity is known is open.

   Details: [`docs/d1151.md`](docs/d1151.md) (how it was found), [`docs/d1151-identity.md`](docs/d1151-identity.md) (the identity and its proof). Census results and scripts: `census2/`.
10. **One-parameter families at roots of unity (numerical; the threshold rule is heuristic)** (`census3/`). F(z), g₂(x,q) and g₃(x,q) at all z, x of order ≤ 12 (136 functions).
    - g₂, g₃ behave like mock theta functions everywhere, with κ = (1−4a)²/16 and (1−6a)²/24 at q = 1 for x = e^{2πia} below a = 1/4, 1/6.
    - F(z) is bounded at even-order roots. At odd order m it grows exactly when z^m is closer than a₀ = 0.107366 of a turn to 1, so it is bounded everywhere only for z = −1, ±i, −ω, −ω̄. a₀ is where a dilogarithm saddle-point value changes sign; its predicted κ matches the fits to 4–5 digits (heuristic).
    - Negative result: ψ₀\*, ψ₁\* have no q → 1/q partner (like σ ↔ σ\*) among 1,110 testable bounded census functions (`census3/qm/`).
11. **The number of odd-even partitions: a parity term with the tetrahedron volume (numerical, from a formal derivation without error bounds; one formula proved)** (`docs/addendum-v43.md` to `v48`; standalone note for outside readers: [`docs/odd-even-partitions-note-v3.md`](docs/odd-even-partitions-note-v3.md)). In the nome −r the Nahm-type sum of the sign twist is 𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m, the generating function of the partitions with parts alternating in parity, smallest part odd (Andrews 1984; asymptotics of OE(n) by Jang 2017).
    - **Proved (v43, from Theorem C of v12):** near q = 1 and q = −1, 𝒪 and its twist by i equal an elementary factor times one state integral, up to exponentially small terms.
    - **The two expansions (formal derivation; numerical to 10⁻³⁰ and 10⁻²²; v45):** 𝒪(e^{−ε}) = √(2/√5)·e^{π²/(20ε)}·[1 − (√5/40)ε + (69/3200)ε² − …] and Σ iᵐ(…) = √(2/√3)·e^{i·Cl₂/(2ε)}·[1 − (17√3/216)iε − (4321/31104)ε² + …], with exact coefficients in ℚ(√5) and ℚ(√−3) to any order. At q = −1 the function is bounded and oscillates.
    - **The counts (numerical against exact OE(n), n ≤ 6000; v44, v45):** OE(n) = M(n) + (−1)ⁿW(n) + smaller, with Bessel series M (Jang's formula is its leading term) and W ≈ 0.3618·n^{−3/4}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + 3π/8), Cl₂ = Cl₂(π/3). With 15 terms of each series the remainder is 5·10⁻¹⁷ of W at n = 6000.
    - **The theta-weighted sums (numerical; v47):** Σ_j (−1)ʲOE(n − j²) = C(n) + (−1)ⁿV₁(n) + smaller, with C(n) ≈ (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Cl₂·n)}·cos(√(Cl₂·n) + π/4) from q = −1 (agreement 9·10⁻¹⁸ at n = 6000) and V₁ the sequence of Folsom–Males–Rolen–Storzer (arXiv:2305.16654). Through Ramanujan's identity θ₄𝒪 = v₁(−q) − 2P their theorem and this term are two layers of one picture; the formal expansion reproduces the constants of their Theorem 1.2.
    - **Every root of unity (formal derivation; selection of saddles numerical; v48):** at ζ of odd order N, 𝒪(ζe^{−w}) ~ e^{π²/(20N²w)}·(c₀ + c₁w + …); at even order there are two exponentials e^{±2iCl₂/(N²w)}. The coefficients are computed to any order, with closed forms at N = 3, 4, 6 (for example c₀² = 3/2 − √5/10 + i(√3/2 + √15/10) at e(1/3); at q = i the constants are twice those of Folsom–Males–Rolen–Storzer for v₁). At sixth roots one of the two leading constants is zero, which explains the irregular exponent seen in stress test round 4.
    - **OE(n) as a sum over roots of unity (numerical against exact OE(n), n ≤ 40 001; v48):** each root contributes Bessel sums Z_N(n) of size e^{ρ_N√n}, ρ_N = π/(√5N) for N odd and 2√Cl₂/N for N even (order: N = 1, 2, 4, 3, 6, 5, 8, 10, 7, 12, …). In addition there are **dual terms**: near q = −1 the expansion is multiplied by 𝒪(−p), p = e^{−π²/w}, as far as the counts determine it (coefficients −1, 0, −2 of p, p², p³). With the 34 terms of rate ≥ 0.067 the sum gives OE(40 000) (118 digits) up to 5·10². For n ≤ 6001 it is within 0.8 of OE(n) at the 426 tested n, so it is not exact by rounding (round 5; v49 withdraws that remark of v48). Round 5 measured the dual factor in the w-plane: 𝒪(ζ̄·e^{−4π²/(N²w)}) at N = 2, 4, 6, 8, the first coefficient to 6·10⁻¹⁷, in directions near the imaginary axis.
    - **The complete expansion at q = 1 (v49):** Proposition K′ (proved, given Proposition J and Theorem 32 (c)): 𝒪(q) = A(P)·J₀ + i·P^{3/4}·B(P)·J₂ with P = e^{−2π²/w}, A(P) = Σ(−1)ᵏP^{k²}/(P;P)_{2k}, B(P) = Σ(−1)ᵏP^{k(k+2)}/(P;P)_{2k+1}. Numerically the two state integrals are the two saddles, J₀ ~ c₀e^{π²/(20w)}S(w) and J₂ ~ c₀e^{−π²/(20w)}S^σ(w), with S^σ the Galois conjugate (√5 → −√5) of S; a fit near the imaginary axis returns 14 integer coefficients of A and B, the first to 10⁻²⁶. The second term is the exponential that round 5 found at odd N; it does not grow in the counts.
    - **Proposition K (proved, given Proposition J and Theorem 31; v48):** 𝒪(−q) = ½(1 + i)·J₁·A₃(p) + ½(1 − i)·J₋₁·𝒪(−p), with two state integrals J_{±1} and the dual nome p. This is where the dual series comes from.
    - **Large orders (numerical, 10⁻¹²–10⁻¹⁵; v48):** the Borel singularity −2π²/5 at q = 1 found in round 4 is the second solution (3 + √5)/2 of the saddle equation, with Stokes constant 1/π; at q = ±i the large orders are governed by saddles that are absent from the expansion.
    - **Ramanujan's four identities for 𝒪 (from Andrews' paper; exact to q³⁰⁰⁰; v46):** they concern the point z = 1 of the family, half-way between φ₀ and φ₁, not the sign twist z = −1.

## Open questions

- **Is f\* a Nahm-type or indefinite-theta object?** Answered in part in `docs/addendum-v28.md`. Not mock modular and not an indefinite theta series of Zwegers' type: along rays near the unit circle f\* and ψ\* grow with an exponent Cl₂·cos ε that no modular, mock modular or false theta object can have (Theorem 19). Not a Nahm sum of the family of R either: (−q;q)∞·f₁\* = Σ_{n,k≥0} (−1)ⁿ q^{n²+n+nk+k(k+1)/2}/(q;q)ₖ is a Nahm-type sum over a half-lattice, θ₄R₁ is the same sum with the character (−1)ᵏ, and the sum over all n ∈ ℤ is θ₄ times a rank-one Nahm sum. So f\* is to the non-modular Nahm sum R what a mock theta function is to a modular form (at z = 1 the same construction gives Ramanujan's ψ₁, f₁). The Casoratians of the trivial series with the homogeneous solutions are Appell–Lerch type sums one level up, on the q-side and on the dual side, where they are the state-integral part of the exact formula (`docs/addendum-v29.md`; comparison with knots in `docs/related-ggmw.md`). Still open: whether a positive definite Nahm sum of higher rank equals f\*.
- **Is any of this known?** ψ₀\*, ψ₁\*, the family F(z), the dual sums W, W₃, 𝒥, 𝒦, the identities (I)–(VII), the laws of items 5–7, the general-z identity for Σ q^{m²−mn+n²}/((zq)ₘ(q/z)ₙ) (`docs/d1151-identity.md` §3).
- **An independent reader** for the proofs: addenda v12, v14–v17, v19–v27 and v30–v42, and the formulas of v18. The two consolidated documents are meant as the starting point: `docs/zfamily-theorems-v1.md` for the family (v18, v19, v22–v24, v26, v27, v30–v47; its §0.6 lists where to look first) and `docs/psi-star-theorems-v1.md` for ψ₁\*, ψ₀\* (its §0.5).
- **From exact formulas to asymptotic laws:** the tetrahedron-volume rule of item 7 at odd roots of unity for z ≠ −1 (even ones are done, v23); radial limits at the other roots of unity e^{2πih/k}, h ≠ 1 (e^{2πi/X} is done for every X, v20, v21, v25); the converse and mirror laws of item 5; Borel summability in directions outside −120° … −80°, and the Stokes jump at arg t = −17.1°.
- **The rest of the structure:** the trivial sector for general z; a proof from the integral itself that the kernel integral at z = 1 is the Mordell integral (v24 proves it from the known law of χ₀, χ₁); whether 𝒲(T; p) is an Appell–Lerch sum. For the 3×3 matrix (v30 to v37): the cocycle property of the SL₂(ℤ) cocycle for general second argument y (v37 has the cocycle of every element and its domain; word independence needs Lemma U for general y); the comparison of the law of (φ₀, φ₁) in v36 with the printed laws (Zwegers, Gordon–McIntosh), which were not available; the expansions of the cocycle at other rational points.
- **The sign twist and the odd-even partitions (items 7, 11):** a proof of the two conjectures on OE(n), for which the method of Folsom–Males–Rolen–Storzer looks suited (expansions in sectors, bounds on the rest of the circle); error bounds for the expansions at all roots of unity, which v48 derives formally after rounds 4 and 4b found the next layers numerically (for OE(n) the order of the layers is N = 1, 2, 4, 3, 6, 5, …; for p(n) round 4b finds the orders 6 and 10 only, presumably all orders ≡ 2 mod 4), and a derivation of the rule that selects the saddles; a proof that the dual factor at a root of even order is 𝒪(ζ̄·e^{−4π²/(N²w)}) (numerical at N = 2, 4, 6, 8), and why at q = −1 both exponentials carry the same factor while at q = 1 the two exact p-series of Proposition K′ appear (v49 §4); whether the sum with dual terms, whose series diverge, can be made an exact formula of Rademacher type (v48 §10, v49 §8); what the series μ₊, μ₋ of the sign twist are, and whether the integral term in the law of μ₊ is a period integral of a modular form; a Ramanujan-type identity at z = −1; whether the companion (T) of Ramanujan's page-27 identity and the bilateral identity (B) of v42 are in the literature.
- **Knots: is ψ₁\* one of the weight-½ q-series that Garoufalidis–Zagier attach to the figure-eight knot** (*Knots and their related q-series*)? It has the 4₁ volume and torsion but not the Kashaev invariant's weight (`psi_star/knot/README.md`). A match would identify the family with a known quantum invariant.
- **Arithmetic (`docs/related-arithmetic.md`):** the Habiro-ring test of Garoufalidis–Scholze–Wheeler–Zagier now passes at q = 1 (v50: the symmetrised saddle series of ψ₁\*, ψ₀\* in q − 1 have denominators only at 3, to order 30); open there: the series at the other roots of unity and their compatibility under Frobenius (the expansions of v48 are the material), and the family's own series over the quartic fields at z of order 3, 4, 6 (v50 tests the Nahm sums with those saddle equations by traces); which members sit at the Bloch-torsion point z = 1; congruences: a scan (`related-arithmetic.md` §4) finds none for OE(n), φ₀, φ₁, and for ψ₀, ψ₁, f₀, f₁ a mod-4 pattern beyond Wang's parity theorems (c ≡ 0 mod 4 when p ‖ 60n − 1 resp. 60n + 11 with a non-residue cofactor, for the primes p ≡ ±7, ±17 mod 60; numerical to n = 30 000), which the sign twists lose; a proof (Chen–Garvan's method) and a literature check are open.
- **Formal verification:** the exact layer of `docs/referee-questions-v1.md` (the series identities, e.g. Theorem 32 at the classical points and Ramanujan's identities of v46, v47) in a proof assistant such as Lean. State integrals are out of reach for now.
- **Leads from the literature (30 Nov; details in the documents named):**
  - *Shadow side of v38:* done in v51 for (φ₀, φ₁), in v52 for ψ₀, ψ₁ and in v53 for χ, F, f. Compared (note at the top of v53): the factor −3/2 for (χ₀ − 2, χ₁) is Costin–Dunne–Saraeb's (their X⁽⁵⁾ = −⅔(χ₀ − 2, Qχ₁) continues to (A, Q·B)); Jagadale and Cheng et al. state Ẑ(−Σ(2, 3, 5)) ∼ χ₀ − 2 only up to normalisation. Still open: a second q-series for χ₀ with the law's value 2 − (3/2)A(Q) outside (not in Bringmann–Folsom–Rhoades; Gordon–McIntosh or Hickerson needed). The false theta pair below the axis is the Eichler integral of the shadow of (φ₀, φ₁), a weight-3/2 theta pair with the characters of v38 (Garvan's χ₆₀ twisted by τ → τ + 1). The normalisation agrees with Zwegers' thesis (Proposition 4.13: his G_{5,2} in the φ-block is v51's R, to 3·10⁻²⁵; note in v51). Left: the link to the b-part of Garvan's indefinite series, and the normalisation against Q₃₀ of Dabholkar–Murthy–Zagier (§9.5).
  - *Theorem 17 by a second route:* Zwegers' indefinite theta functions applied to Garvan's series (5.1), (5.2) for χ₀, χ₁.
  - *The mod-4 pattern* (`related-arithmetic.md` §4): a proof from Andrews' Hecke–Rogers series for ψ₀, ψ₁, f₀, f₁, along the lines of Garvan's Theorem 5.5.
  - *Antiquantum identities* (Related work below): do the unsigned ψ₀, ψ₁, or 𝔉 at other z, have identities like v3's odd-root theorem? Cheap to test numerically.
  - *The census hits through g₂* (`formulas.md` §7): their values outside the disc from Bringmann–Folsom–Rhoades Theorem 4.2.
  - *Appell–Lerch structure* (Dabholkar–Murthy–Zagier §8, read; `related-dual-false-theta.md`): the theory of meromorphic Jacobi forms split into a mock Jacobi form plus an Appell–Lerch polar part, as the tool for the open question whether 𝒲(T; p) is an Appell–Lerch sum in T and for the poles of 𝔉 in y.
  - *Round 4b:* closed forms for the constants at the roots of order 6 and 10 in p(n) (v48 §10 item 7 is the same question from the other side).
- **Smaller items:** the correction −2πi·s̄₁/X at roots of unity as a theorem; the two series identities ψ₁ − f₁ = q·χ₁(q²), ψ₀ − f₀ + 2 = χ₀(q²) of v24 from Ramanujan's relations; a proof of (VII); W, W₃ and 𝒥 in their bounded directions; identities for the twist T₀\*; a proof of the F(z) threshold rule of item 10.
- **Further directions (speculative or expensive, kept as reminders):** [`docs/future-directions.md`](docs/future-directions.md).

## Related work

The asymptotic and exact-formula part of this project uses the framework of quantum modularity for knots and Nahm sums of Garoufalidis, Zagier and collaborators. Three references describe the closest known results:

- S. Garoufalidis, D. Zagier, *Knots, perturbative series and quantum modularity*, SIGMA 20 (2024), 055 (arXiv:2111.06645). Their recipe for perturbative series of Nahm sums reproduces our measured constants for ψ₁\* (`psi_star/knot/gz_recipe.py`).
- C. Wheeler, *Modular q-difference equations and quantum invariants of hyperbolic three-manifolds*, PhD thesis, Bonn 2023. It treats rank-one Nahm sums f_{A,m,n} = Σ e(nk) q^{Ak²/2+km}/(q;q)ₖ in general. Their asymptotics come from the Nahm equation 1 − X = e(n)X^A (§4.7). They are quantum modular (Theorems 5 and 6, §8.7). The proof factorises a state integral ∫ e(Az²/τ + uz/τ)/Φ(z;τ) dz into q- and q̃-series (§9.1, §10.1, worked out for A = 4). Nahm sums satisfy quadratic relations (Proposition 7).
- S. Garoufalidis, J. Gu, M. Mariño, C. Wheeler, *Resurgence of Chern–Simons theory at the trivial flat connection* (arXiv:2111.04763; Comm. Math. Phys. 406 (2025) 20). For the figure-eight knot it extends the matrix of non-trivial q-series by a trivial row that solves the inhomogeneous q-difference equation, given by a state integral with a tanh kernel, and conjectures its asymptotics and Borel resummation. ψ₁\* fits this template point by point: F(z) solves the inhomogeneous equation and the Nahm part the homogeneous one (v28), and our kernel is ½(1 − tanh). For ψ₁\* the analogous asymptotic and Borel statements are proved (v14–v17). The dictionary, the differences and four questions it suggests are in [`docs/related-ggmw.md`](docs/related-ggmw.md).

**What this means for our results.** R₀ and R₁ in identities (I) and (II) are the rank-one Nahm sums f_{2,0,½} and f_{2,1,½}. Their Nahm equation 1 − X + X² = 0 has the roots e^{±iπ/3} of the regular ideal tetrahedron, so the volume Cl₂(π/3) in the laws of ψ\* comes from them. The sum H(z;q) of item 6 is the dual member with A = ½. The kernel-free state integrals I(u) of v7 and v12 (Theorem C) are of the type Wheeler factorises, and the Casoratian identities of v6 are quadratic relations of the kind in his Proposition 7. Those parts are instances of known methods, here for A = 2 and A = ½ with a phase, which are not written out there.

We found no treatment of the following:
- the sign-twisted fifth-order functions ψ₀\*, ψ₁\*, f₀\*, f₁\*, F₀\*, F₁\*;
- the identities (I)–(VII);
- the dual sums W, W₃, 𝒥, 𝒦, which are not Nahm sums;
- the state integral with the kernel 1/(1 + e^{2πy/b}) and its Borel summability;
- the forward laws as theorems, inside the disk and at the roots of unity e^{2πi/X};
- the z-family and its limit to the transformation laws of Ramanujan's fifth-order functions ψ₀, ψ₁, f₀, f₁ (laws of the type Watson found for third order; for fifth order due to Zwegers and Gordon–McIntosh);
- the parity term in the number of odd-even partitions (item 11; a conjecture).

In short: ψ\* = ½(f\* ± θ₄·R) splits into a rank-one Nahm part R, which is covered by the known theory, and a sign-twisted fifth-order part f\*. The f\* part is not a Nahm sum of that family and not a mock modular form (v28): it is the same lattice sum as θ₄·R restricted to a half-lattice, a one-sided companion of the Nahm sum, as a mock theta function is of a modular form. It is quantum modular as well, with its own non-Nahm duals and a kernel state integral. The new material is the f\* side, the single exact formula that joins both parts, and the bridge to Ramanujan's mock theta functions.

Also checked, without overlap: Folsom–Ono–Rhoades and later work on radial limits of mock theta functions, Lovejoy's quantum q-series identities (which contain the unsigned ψ₁, not ψ₁\*), Folsom–Metacarpa on (anti)quantum q-series identities (third order only; but see below), Hikami's mock and false theta functions as quantum invariants, and Lovejoy–Osburn's mock theta double sums. Pointers to anything we missed are very welcome.


**3-manifold invariants with a second variable.** L. Liles, E. McSpirit, *Infinite families of quantum modular 3-manifold invariants* (arXiv:2306.14765), compute the two-variable series Ẑ̂(t, q) of Akhmechet–Johnson–Krushkal for Brieskorn spheres. For each Brieskorn sphere it is a false theta function q^Δ·(C − Σ φ(n; t)q^{n²/4p}) with coefficients that are Laurent polynomials in t, periodic in n. At t = 1 it is the GPPV series, and for Σ(2,3,5) the Lawrence–Zagier series. For t a root of unity it is a scalar quantum modular form of weight ½ on Γ(4pj²).
- **Different type from ours.** Their objects are bounded false thetas without a hyperbolic volume, and t enters only at roots of unity. Here z is a continuous Jacobi variable, the law is matrix-valued (Γ₀(2), and SL₂(ℤ) with y), and the growth is governed by a tetrahedron volume.
- **A contrast worth noting.** Their root-of-unity twists of the Lawrence–Zagier series (t = −1, i in their Table 1) remain quantum modular, because the twist acts on the coefficients of a theta series. The sign twist (−1)ⁿ of Ramanujan's ψ₁ acts inside the q-hypergeometric sum and takes the function out of the modular class (Theorem 19, v28).

**Dual false theta functions.** M. Jagadale, *Mock modularity, resurgence, and dual false theta functions* (arXiv:2610.00516), treats the q-series that replace false theta functions under orientation reversal (q → q⁻¹). Such a "dual" is characterised in two ways: as a mock modular form of weight ½ with a unary-theta shadow, or by a resurgent identity whose remainder is a Borel–Mordell integral. The paper proves the two equivalent. Among its examples, Ẑ(−Σ(2,3,5), q) = χ₀(q) − 2 with Ramanujan's fifth-order χ₀.
- **Shape.** Our Theorems 17 and 28 have the shape of that resurgent identity, with exponents −a²/4p for p = 30, a = 1, 7.
- **A third description.** In the project the remainder is also a state integral with Faddeev's quantum dilogarithm (Theorem 28 (i)).
- **Across the boundary.** The state-integral matrix continues across |q| = 1 (v30 §6, v31).

O. Costin, G. Dunne, A. Saraeb, *Resurgent rigidity of mock theta functions* (arXiv:2609.40276), derive the laws of the distinguished mock theta vectors of orders 3, 5, 7, 11 (for order 5, (χ₀, χ₁)) from Mordell–Appell integrals.
- **Inside the disc,** the laws fix each vector uniquely, at orders 5, 7, 11 only with a growth normalisation.
- **On |q| > 1,** they fix it uniquely with no normalisation, and the solution is an explicit vector of false theta series in q⁻¹. That is their crossing of the natural boundary.
- **Relation to us.** The asymmetry matches our Lemma U (v31), uniqueness for |q| > 1 only, by a different mechanism. Their crossing argument applies to our Theorem 28 for (φ₀, φ₁).

M. C. N. Cheng, I. Coman, P. Kucharski, D. Passaro, G. Sgroi, *3d modularity revisited* (arXiv:2403.14920), state the false–mock conjecture for Ẑ-invariants. ψ₁\* lies outside its hypothesis: it has finite radial limits at all roots of unity, but it is neither a false theta function nor mock modular. Their "quantum Jacobi form" (a theta decomposition of index m) is not the matrix-valued sense used here.

**Odd-even partitions and Ramanujan's Lost Notebook (item 11, v42 to v47).**
- G. E. Andrews, *Ramanujan's "Lost" Notebook IV: Stacks and alternating parity in partitions*, Adv. Math. 53 (1984): defines OE(n) and proves four identities of Ramanujan for 𝒪. No asymptotics. All four identities are verified here to q³⁰⁰⁰ (v46).
- M.-J. Jang, *Asymptotic behavior of odd-even partitions* (arXiv:1703.01837): the leading term of OE(n) by a Tauberian argument. Our main series contains it; the parity term is not in the paper.
- A. Folsom, J. Males, L. Rolen, M. Storzer, *Oscillating asymptotics and conjectures of Andrews* (arXiv:2305.16654): the companion series v₁, with the same dilogarithm constant, at the roots of unity of order divisible by 4; contour integrals of Watson's type, saddle points, circle method. They do not treat 𝒪. Our statements do not follow from theirs; the two are complementary layers (v47).
- A. Dixit, G. Kumar, *The Rogers–Ramanujan dissection of a theta function* (arXiv:2411.06412): Ramanujan's identity of page 27 and a generalisation. Theorem 32 (v42) is its companion for the other half of a bilateral series; its Casoratian identity is in their §6.

**Antiquantum identities** (A. Folsom, D. Metacarpa, *Antiquantum q-series identities and mock theta functions*, arXiv:2507.03824v2; read, 30 Nov 2026). Two series that are equal inside the disc; at a dense set of roots of unity one of them converges and equals a constant times the other, which diverges there, truncated to its first k terms (k the order of the root). For the third-order ψ(q) = Σ q^{n²}/(q;q²)ₙ and its companion ψ̃(q) = Σ (−q²;q²)ₙq^{n+1}, for example, ψ(−q) = ⅓·ψ̃_[k](−q) at roots of odd order k. Their Theorem 1.3 gives such identities for all seven third-order functions, almost all with the constant ⅓ (and ⅔ or 4/3 added for ϕ, f), on progressions of k. The proofs go through general identities (their Prop. 5.1 of the 2024 paper and Theorem 1.1) in which a factor 1/(2 − bᵏ) produces the ⅓, and an eta-quotient term, present inside the disc, vanishes at the roots in question (Lemma 2.4).
- **v3's odd-root theorem has the same shape, at fifth order.** At a primitive root ζ of odd order m (v3 §1, proved): f₁\*(ζ) converges (its terms repeat with ratio −½, because (−ζ;ζ)_m = 2), ψ₁\* diverges, and ½f₁\*(ζ) = ⅓·(ψ₁\*)_[m](ζ) = lim_{r→1} ψ₁\*(rζ); the same for ψ₀\*, f₀\*. Inside the disc the two are related by 2ψ₁\* = f₁\* + θ₄R₁, where the theta term θ₄R₁ tends to 0 at odd-order roots: the role of their vanishing eta-quotient. The ⅓ comes from the same geometric factor (1/(1 + ½)·½).
- The difference: their pairs are equal as series inside the disc; ours differ by θ₄R₁, a theta function times a Nahm sum rather than an eta quotient. So it is an antiquantum identity "up to a term that vanishes at the roots", like their general identity (1.5) before specialisation. Folsom–Metacarpa treat third order only; whether the unsigned ψ₀, ψ₁ or general z in 𝔉 have such identities is open.

**Arithmetic: K₃, the Bloch group, the Habiro ring** ([`docs/related-arithmetic.md`](docs/related-arithmetic.md)).
- At a root of unity z the saddle −W (W² + W = 1/z) is an element of the Bloch group of ℚ(W); Zagier's ζ_F(2) theorem checks out for z of order 2, 3, 4, 6 (ratios 2/9, 8/117, 8/51, 16/63). At z = −1 this is the 4₁ field ℚ(√−3).
- S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field* (arXiv:2412.04241): predicts integrality of symmetrised saddle series. Two cheap tests pass but are not discriminating (controls pass too). The sharp test is done in v50 (`docs/addendum-v50.md`) and passes: with the saddle series f(h) of v48's routine, exact to order 30, f(h)f(−h) written in q − 1 has denominators that are powers of 3 only for R₀, R₁ (ψ₁\*, ψ₀\*), powers of 2 and 3 for the sums of the sign twist and of 𝒪(−q), while f itself has every prime up to 31; the figure-eight knot is reproduced as a validation. For phases of order N = 2, …, 12 the traces of f(h)f(−h) are integral away from the primes of the norm of 1 + 4s (13, 17, 3·7, 5·41, 257, 241). At the golden saddle of 𝒪(q) the series itself is integral away from 30.
- P. Di Francesco, R. Kedem, S. Khoroshkin, G. Schrader, A. Shapiro, *Ruijsenaars wavefunctions as modular group matrix coefficients* (arXiv:2402.14214): same building blocks (Φ_b, punctured torus), a different SL₂(ℤ); no link found.

Questions these papers raise for the project, the first being whether that crossing, computed from our state integrals, gives false theta series in q⁻¹: [`docs/related-dual-false-theta.md`](docs/related-dual-false-theta.md).

## Layout

| Folder | Contents |
|---|---|
| `census/` | Evaluator and labeled catalog (`catalog.py`), per-root probe (`probe.py`), generator and dedupe (`search.py`), staged search (`stage.py`, `filt.py`, `dclass.py`), q→1 dilogarithm pre-filter (`dilog.py`), identification tools (`ident.py`, `shadow.py`, `companions.py`, …), plus all result data (`cands.json`, `labels.json`, `stageC_summary.json`, `*.jsonl`) |
| `census2/` | Rank-2 (double-sum) census: generator (`gen2.py`), evaluators (`sum2_fast.py`, `sum2.py`), staged runner (`run2.py`), report (`report2.py`); results of the first run in `census2/results/`, the analysis of d1151 in `census2/d1151/`; sign-twist scripts are in `census/twist.py` and `census/twist_checks/` |
| `psi_star/` | Quantum-modularity tests with Kontsevich–Zagier control (`qmf*.py`); exact identities, expansion at q = −1 and large-order analysis (`s1`–`s11`) |
| `census3/` | One-parameter families F(z), g₂(x,q), g₃(x,q) at all roots of unity of order ≤ 12 (`zfam.py`, `zreport.py`, `zextra.py`, results and `README.md`); `zfamily/`: growth rates of F(z) as tetrahedron volumes; `hecke/`: sparsity test of the bounded twists against eta quotients and an f_{a,b,c} matcher; `qm/`: radial limits of the 1,357 bounded census functions and the q → 1/q duality search |
| `docs/` | The documents: overviews, addenda v2–v47, briefs, stress-test reports, comparisons with the literature, and the GitHub Pages site. Listed by topic under [Documents](#documents-docs) below |
| `psi_star/stress/` | The stress test of the proofs (round 1): one script per block S1–S7, SA, `README.md` with numerical notes, `run_log.txt` |
| `psi_star/stress2/` | The stress test, round 2 (v22–v26): one script per block (T13a, T13b, T14, J, T15, M, R3′, P3), `README.md` with numerical notes, `run_log.txt` |
| `psi_star/stress3/` | The stress test, round 3 (v30–v33, with v27–v29): one script per block, `README.md`, `run_log.txt` |
| `psi_star/stress4b/` | The stress test, round 4b (v46, v47): the second conjecture, the remainder, FMRS, the identities; `README.md`, `run_log.txt` |
| `psi_star/stress4/` | The stress test, round 4 (v34–v45): one script per block (Y′, 26/27, 28, W2/29, C/30, X, H, P2, P3), `README.md`, `run_log.txt` |
| `psi_star/theorems/` | Sources of the two consolidated documents: for `docs/psi-star-theorems-v1.md` the hand-written overview (`overview.md`) and the script that appends the proofs from the addenda (`assemble.py`); for `docs/zfamily-theorems-v1.md` likewise `overview_zfamily.md` and `assemble_zfamily.py` |
| `psi_star/formulas_check.py` | Checks every equivalent form in `docs/formulas.md` to 50 digits |
| `psi_star/s12_odd_limits.py` | Radial limits of ψ₁\*, ψ₀\* at odd-order roots vs. the closed form (first period)/3 |
| `psi_star/v29/` | Scripts of `docs/addendum-v29.md` (the Casoratians on the q-side and on the dual side) |
| `psi_star/v30/` | Scripts of `docs/addendum-v30.md` (the matrix of state integrals, its continuation in x, the q-frame under Γ₀(2); state integrals for Im x < 0) |
| `psi_star/v31/` | Script of `docs/addendum-v31.md` (the reflected matrix, the invariance below the real axis, the cocycle on the interval (−½, 0)) |
| `psi_star/v32/` | Script of `docs/addendum-v32.md` (the formula Ω_γ = 𝐒(a, x+1)⁻¹·𝐒ᶜ(a′, x′−1); the cocycle at and around x = 0) |
| `psi_star/v33/` | Scripts of `docs/addendum-v33.md` (the Euclid word and the cocycle along it; monodromy traces at rational x; the trivial series and the Taylor series of the cocycle) |
| `psi_star/v34/` | Scripts of `docs/addendum-v34.md` (the formula for general y, the frame under S and T, the lattice shift, the inverse matrix, continuation in x) |
| `psi_star/v35/` | Scripts of `docs/addendum-v35.md` (kernel integrals over lines not through 0, tails of the series, the sector; Theorem 27; the self-dual series U) |
| `psi_star/v36/` | Scripts of `docs/addendum-v36.md` (the law of φ₀, φ₁ into itself with kernel integrals and with Mordell integrals; an exact matrix identity) |
| `psi_star/v37/` | Scripts of `docs/addendum-v37.md` (the Euclidean word in SL₂(ℤ), the cocycle along it at 20 digits and in double precision across the real axis; lattice covariance and the cocycle property on Γ₀(2)) |
| `psi_star/v38/` | Scripts of `docs/addendum-v38.md` (kernel integrals below the real axis; the unique solution of the continued law against false theta series; the other side of ψ₀, ψ₁; the level-60 sine matrix) |
| `psi_star/v39/` | Scripts of `docs/addendum-v39.md` (the sign-twisted pair at the fixed point: the law, its double, the homogeneous solutions and the state-integral solution on both sides; an exploratory fit) |
| `psi_star/v40/` | Scripts of `docs/addendum-v40.md` (the integer series σ behind the scalar of the sign twist, exactly to r²⁰⁰; the covector, the scalar law and f at three τ) |
| `psi_star/v41/` | Scripts of `docs/addendum-v41.md` (Theorem 31 as exact power series to r³⁰⁰; the two scalar laws at three τ) |
| `psi_star/v42/` | Scripts of `docs/addendum-v42.md` (Theorem 32 at general points and in exact arithmetic; the classical points as exact series to t²⁴⁰; Ramanujan's identity and the bilateral identity) |
| `psi_star/v43/` | Scripts of `docs/addendum-v43.md` (Proposition J against quadrature; the limits q → 1 and q → −1 of the odd-even partition function) |
| `psi_star/v44/` | Scripts of `docs/addendum-v44.md` (exact OE(n) to n = 6100 against the two-term main term and the predicted parity term; radial growth at roots of unity) |
| `psi_star/v45/` | Scripts of `docs/addendum-v45.md` (the formal saddle-point expansion in exact arithmetic; tests against the generating functions and against exact OE(n)) |
| `psi_star/v46/` | Script of `docs/addendum-v46.md` (Ramanujan's four identities for 𝒪 from Andrews' paper, exact to q³⁰⁰⁰; growth rates of the related series) |
| `psi_star/v47/` | Scripts of `docs/addendum-v47.md` (general formal expansion; check against the constants of Folsom–Males–Rolen–Storzer; the theta-weighted sums c(n) against the prediction and against V₁(n)) |
| `psi_star/v50/` | Scripts of `docs/addendum-v50.md` (the Habiro-ring integrality test: exact saddle series to order 30 by rational reconstruction, re-expansion in q − 1, primes in the denominators; traces over fields of higher degree) |
| `psi_star/v51/` | Scripts of `docs/addendum-v51.md` (the kernel integrals of (φ₀, φ₁) against the period integral of the theta pair in both half-planes; the completion above the axis; the Eichler integral below; the steps of the proof: Mordell integral as period integral, finite identities exactly in ℚ(e^{2πi/240}), the contour) |
| `psi_star/v52/` | Scripts of `docs/addendum-v52.md` (the other side of ψ₀, ψ₁: the finite identity (F3) exactly, the law of g^{AB} under z → −4/z, the kernel integrals against the period integral on both sheets, the last step of Theorem 34) |
| `psi_star/v53/` | Scripts of `docs/addendum-v53.md` (the law of χ₀, χ₁ from the q-series against the period integral; its unique solution below the axis; M(x) as a period integral at 4x, above and below the axis; f₀, f₁ below the axis from the kernel integrals) |
| `psi_star/v54/` | Scripts of `docs/addendum-v54.md` (the third-order law from the q-series of f, ω against a period integral; its unique solution below the axis; exact power series: f⋆ = f, f⋆(1/q) = 2ψ(q), χ₀(1/q) = 2 − A(q), χ₁(1/q) = −q·B(q)) |
| `psi_star/v49/` | Scripts of `docs/addendum-v49.md` (the second saddle at q = 1 as the Galois conjugate of the first; fit of the two dual series; the third root of unity; Proposition K′ with state integrals) |
| `psi_star/v48/` | Scripts of `docs/addendum-v48.md` (the expansion of 𝒪 at any root of unity to any order, in ball arithmetic; the selection of saddles; closed forms at N = 3, 4, 6; large orders; Proposition K with state integrals; exact OE(n) to n = 40 001 against the sum over roots of unity with dual terms) |
| `psi_star/v28/` | Scripts of `docs/addendum-v28.md` (double-sum identities to q³⁰⁰, growth along rays, the q-difference equations in z) |
| `psi_star/v27/` | Scripts of `docs/addendum-v27.md` (Theorem 15 with κ = X·Vol/2π, Lemma J up to x = 1) |
| `psi_star/v26/` | Scripts of `docs/addendum-v26.md` (checks for the corrections after the stress test) |
| `psi_star/v25/` | Scripts of `docs/addendum-v25.md` (the root-of-unity formulas at X = 1, 2, 3), plus the independent check `check_small_X.py` |
| `psi_star/v24/` | Scripts of `docs/addendum-v24.md` (series identities to q³⁰⁰, the laws at z = 1 and z = q, the Mordell integrals), plus the independent check `check_thm17.py` |
| `psi_star/v23/` | Scripts of `docs/addendum-v23.md` (unitarity of Φ_b on the real line, bound for the kernel integral, Theorem 15 against the finite sums), plus the independent check `check_lemmaJ.py` |
| `psi_star/v22/` | Scripts of `docs/addendum-v22.md` (contour tests for the growing integral, F(z) at even roots of unity), plus the independent check `check_thm13.py` |
| `psi_star/v21/` | Scripts of `docs/addendum-v21.md` (odd roots of unity), plus the independent check `check_thm12.py` |
| `psi_star/v20/` | Scripts of `docs/addendum-v20.md` (even roots of unity), plus the independent check `check_thm10.py` |
| `psi_star/v19/` | Scripts of `docs/addendum-v19.md` (contours and asymptotics of the state integrals), plus the independent check `check_thm68.py` |
| `psi_star/v18/` | Scripts of `docs/addendum-v18.md`, plus independent checks (`check_rr.py`, `check_saddle.py`, `check_thmZ.py`) |
| `psi_star/v17/` | Scripts of `docs/addendum-v17.md`, plus the independent check `check_v17.py` |
| `psi_star/v16/` | Scripts of `docs/addendum-v16.md` (`fad.py`: Faddeev's integral), plus the independent check `check_faddeev.py` |
| `psi_star/v15/` | Scripts of `docs/addendum-v15.md`, plus independent checks (`check_prop1.py`, `check_thm2.py`) |
| `psi_star/v14/` | Scripts of `docs/addendum-v14.md`, plus the independent check `check_thm1.py` |
| `psi_star/v13/` | Scripts of `docs/addendum-v13.md` (`phi_exact.json`: 301 exact coefficients), plus the independent check `check_borel.py` |
| `psi_star/v12/` | Scripts of `docs/addendum-v12.md` (`run_all.sh`, `t1`–`t5`, `common.py`), plus the independent check `check_thmAC.py` |
| `psi_star/v11/` | Script of `docs/addendum-v11.md`, plus the independent check `check_kernel.py` (with `tfun.py`) |
| `psi_star/v10/` | Scripts of `docs/addendum-v10.md`, plus independent checks (`phi_psi1.py`, `check_exact.py`) |
| `psi_star/arith/` | Bloch group and ζ_F(2) for the saddles (`bloch.py`); admissibility and Habiro-type integrality tests with controls; the congruence scan and the mod-4 pattern (`congruences.py`, `mod4.py`); the odd-even series at |q| > 1 (`outside.py`); `README.md` |
| `psi_star/knot/` | Comparison of ψ₁\* with the Kashaev invariant of the figure-eight knot (`fig8.py`); the Garoufalidis–Zagier recipe applied to ψ₁\* (`gz_recipe.py`); stationary phase of the four state integrals (`saddle_B.py`); `README.md` |
| `psi_star/v9/` | Scripts of `docs/addendum-v9.md`, plus independent checks (`phiJ.py`, `check_Jloop.py`) |
| `psi_star/v8/` | Scripts of `docs/addendum-v8.md`, plus independent checks (`check_VII.py`, `check_F0_law.py`) |
| `psi_star/v7/` | Script of `docs/addendum-v7.md` (`state_integral.py`), plus the independent check `check_state_integral.py` |
| `psi_star/v6/` | Scripts of `docs/addendum-v6.md`, plus independent checks (`check_casoratian.py`, `check_B1.py`) |
| `psi_star/v5/` | Scripts of `docs/addendum-v5.md`, plus independent checks (`check_M.py`, `check_psi_mod.py`, `check_converse_disk.py`) |
| `psi_star/v4/` | Scripts of `docs/addendum-v4.md`, plus independent checks (`check_V_VI.py`, `check_laws.py`, `conv_trend.py`, `check_W_stokes.py`) |
| `psi_star/v3/` | Scripts of `docs/addendum-v3.md` (`run_log.txt` is their output), plus the independent checks `check_III_IV.py` and `check_law.py` |

### Documents (`docs/`)

- **Entry points**
  - `handoff-v1.md`: full account of method and results
  - `psi-star-handoff.md`: running account of the ψ\* work for a fresh session: one paragraph per addendum, a status table, notation, numerical methods; updated in place
  - `zfamily-theorems-v1.md`: the main document: the theorems on the family 𝔉(z, y; q) and their proofs in one place (Parts 1–13, from addenda v18–v47), for referees
  - `psi-star-theorems-v1.md`: the same for the case z = −1 (ψ₁\*, ψ₀\*), with the tools the family shares
  - `odd-even-partitions-note-v4.md`: standalone note for outside readers: the three conjectures on OE(n) (the parity term, the theta-weighted sums, the sum over all roots of unity with dual terms), the exact formula at q = 1, evidence, status, relation to the literature (`-v2.md` and `-v3.md` are previous versions, kept because the stress-test briefs and reports refer to them)
  - `formulas.md`: every formula in LaTeX, Unicode, plain text and Mathematica, with equivalent forms and coefficients
- **Census and first findings**
  - `d1151.md`: the double sum d1151, how it was found
  - `d1151-identity.md`: its identity and proof
  - `d1151-brief.md`: the brief that led to it
  - `twists.md`: sign twists of the catalog functions
  - `index.html`, `explorer-v4.html`, `fingerprints-v3.html`: the GitHub Pages site
- **Addenda** (`addendum-vN.md`; the scripts of vN are in `psi_star/vN/` from v3 on)
  - *ψ\*: identities and the three laws*
    - v2: identities, proofs, resurgence analysis
    - v3: odd-root rule, identities (III), (IV), resurgence at q = i and q → 1, the law with W
    - v4: the W family, identities (V), (VI), converse and mirror laws
    - v5: the laws inside the disk, the third sector
    - v6: one function H behind both sides, Casoratians
    - v7: the bilinear combinations as state integrals
    - v8: the law for F₀\*, F₁\*, identity (VII)
    - v9: 𝒥 back to F₀\*, F₁\*; status table
  - *The exact formula and its proof*
    - v10: the one-sided law as an exact formula with a Borel sum
    - v11: the trivial sector as a state integral with a kernel
    - v12: proof of the exact formula
    - v13: closed form of Φ, the kernel integral as Borel sum on both sides of the real axis
    - v14, v15, v16: P·J ~ Φ proved on a 220° sector
    - v17: factorial constants; P·J is the Borel sum of Φ
  - *The z-family; roots of unity*
    - v18: the z-family: exact formula, tetrahedron volumes, the limit z → 1
    - v19: asymptotics of the state integrals; the forward laws as theorems
    - v20: exact formula and asymptotics at even roots of unity
    - v21: the same at odd roots of unity
    - v22: the growing state integral for every z; F(z) at even roots of unity
    - v23: bound for the kernel integral at real x; the volume rule at even roots of unity as a theorem
    - v24: z = 1 and z = q: state integrals as S-matrix entries, the fifth-order laws, the Mordell integral
    - v25: the formulas at roots of unity for X = 1, 2, 3
  - *Corrections after the stress tests; what kind of object f\* is*
    - v26: corrections after the stress test: analyticity of P·J, the e^{w}-versions, Theorem 7 for 0 ≤ arg x ≤ 60°, measured constants
    - v27: after the second stress test: Theorem 15 in the parameter X·Vol, the sector of Theorem 13 (b), Lemma J for x ≤ 1, Theorem 17 on the unit circle
    - v28: what kind of object f\* is: not mock modular, a one-sided Nahm sum
    - v29: Casoratians of the trivial series with the homogeneous solutions; the state-integral part of the exact formula as an Appell–Lerch type sum
  - *The matrix of state integrals and its cocycle*
    - v30: the 3 × 3 matrix of state integrals as dual frame⁻¹ · Jacobi factor · q-frame; the q-frame under Γ₀(2); (R3), (R4) of v24 from Ramanujan's last letter
    - v31: the cocycle continues across (−½, 0): proof
    - v32: the cocycle at x = 0: one formula on the whole domain
    - v33: the cocycle for every element of Γ₀(2); the natural boundary; the Taylor series at 0 and the perturbative series
  - *The second variable, SL₂(ℤ), the fixed point φ₀, φ₁, the other side of the axis*
    - v34: 𝔉(z, y; q) for general y: the exact formula, one frame under S and T, SL₂(ℤ) with two Jacobi variables
    - v35: the same for all y: shifted lines, meromorphic continuation in y, the fixed point y = −q^{1/2}; Theorem 27, the inverse of the matrix of state integrals
    - v36: Theorem 28: the transformation law of the fifth-order φ₀, φ₁ into themselves, with kernel integrals and with Mordell integrals
    - v37: Theorem 29: the cocycle of SL₂(ℤ) with two Jacobi variables and its domain; Theorem 30: the Γ₀(2) cocycle is a cocycle and Λ_g is multiplicative
    - v38: the other side of the real axis: the unique solution of the continued law of φ₀, φ₁ is a false theta pair; ψ₀, ψ₁ become the false theta functions of the Poincaré sphere
  - *The sign twist; the single-sum formula*
    - v39: the sign twist at the fixed point: one rigid and one free direction on each side of the axis; no selected other side
    - v40: the scalar of the sign twist: the S-average of one integer q-series with a scalar law; the series is not identified
    - v41: Theorem 31: the sign twist as two single sums, one rigid and one free, each with a scalar law
    - v42: Theorem 32: the single-sum formula for the whole family; φ₀, φ₁, ψ₀, ψ₁; the relation to Ramanujan's identity of page 27 of the Lost Notebook
  - *The odd-even partitions*
    - v43: the odd-even partition function of Andrews and Jang: state-integral formula near q = 1, oscillation with the tetrahedron volume at q = −1
    - v44: the number of odd-even partitions: a second term for Jang's formula and an oscillating parity term, tested to n = 6000
    - v45: the constants in closed form: the formal expansions at q = ±1 to all orders in ℚ(√5) and ℚ(√−3); the parity term seen by plain subtraction
    - v46: Andrews' 1984 paper read in full: Ramanujan's four identities for the odd-even partition function
    - v47: the paper of Folsom–Males–Rolen–Storzer read in full: relation to the partition result; the theta-weighted sums
    - v48: answers to stress test round 4: 𝒪 at every root of unity (closed forms at orders 3, 4, 6; the zero at sixth roots; large orders); OE(n) as a sum over roots of unity with dual terms; Proposition K
    - v49: answers to stress test round 5: corrections to v48 (rounding; the selection rule; directions of the dual factor); the second saddle at q = 1 as the Galois conjugate of the first; Proposition K′ and the complete expansion at q = 1
    - v50: the integrality test of the Habiro ring (Garoufalidis–Scholze–Wheeler–Zagier) for the saddle series of ψ₁\*, ψ₀\*, the sign twist and 𝒪: passes to order 30; the second saddle at q = 1 is the first at −w
    - v51: the kernel integrals of (φ₀, φ₁) are the period integral of a weight-3/2 theta pair (Theorem 33); Observation F1 of v38 becomes a theorem; the shadow of (φ₀, φ₁); the Mordell integrals of v24 as period integrals
    - v52: the other side of ψ₀, ψ₁ (Theorem 34; Observation F2 of v38 becomes a theorem): the kernel integral below the axis is the period integral on its second sheet
    - v53: the general principle (Proposition P7: the other side is the Eichler integral of the shadow); the other sides of χ₀, χ₁, F₀, F₁, f₀, f₁ (Theorem 35), so of all ten fifth-order functions; M(x) as a period integral at 4x (Lemma P6)
    - v54: the principle at order 3 (Theorem 36: f ↦ 2ψ(1/q), equal to the outside value of the q-series f⋆); the q-series outside of χ₀, χ₁ is 2/3 of the law's
- **Briefs and stress tests**
  - `psi-star-brief.md`, `psi-star-brief-v2.md`: the two briefs that started the work on ψ₀\*, ψ₁\*
  - `psi-star-stress-test-brief-v1.md`: brief for an adversarial numerical test of every inequality in the proofs
  - `psi-star-stress-test-v1.md`: its report: v2–v21, no claim violated, constants measured, findings F1–F5; scripts in `psi_star/stress/`
  - `psi-star-stress-test-brief-v2.md`: brief for the second round: v22–v25 and what round 1 did not test
  - `psi-star-stress-test-v2.md`: its report: v22–v26, no claim violated, findings F1–F5; scripts in `psi_star/stress2/`
  - `psi-star-stress-test-brief-v3.md`, `psi-star-stress-test-v3.md`: third round: the matrix chapter v30–v33, with v27–v29; no claim violated, findings F1–F6; scripts in `psi_star/stress3/`
  - `psi-star-stress-test-brief-v4.md`, `psi-star-stress-test-v4.md`: fourth round: v34–v45 (Parts 10–13 of the z-family document); no claim violated, findings F1–F6; scripts in `psi_star/stress4/`
  - `psi-star-stress-test-brief-v6.md`: brief for round 6: v49 (Proposition K′, the complete expansion at q = 1), v50 (the Habiro-ring test), v51, v52 (the period integrals), v53, v54 (the other sides of all fifth-order functions; order 3)
  - `psi-star-stress-test-brief-v4b.md`, `psi-star-stress-test-v4b.md`: round 4b: v46, v47; no claim violated, findings F1–F4; scripts in `psi_star/stress4b/`
  - `psi-star-stress-test-brief-v5.md`, `psi-star-stress-test-v5.md`: fifth round: v48; expansions, closed forms, dual factor and Proposition K hold; the rounding claim fails; a second exponential at odd N; findings F1–F6; scripts in `psi_star/stress5/`
  - `referee-questions-v1.md`: seven questions a strict referee would ask, the answers with pointers, and the open tasks that follow
- **Comparisons with the literature**
  - `related-ggmw.md`: comparison of ψ₁\* and the z-family with Garoufalidis–Gu–Mariño–Wheeler (the figure-eight knot)
  - `related-dual-false-theta.md`: comparison with Jagadale's dual false theta functions, Costin–Dunne–Saraeb, Bringmann–Folsom–Rhoades (mock inside, partial theta outside), Garvan (Hecke–Rogers series for χ₀, χ₁; his character mod 60 is that of v38's false theta pair) and Dabholkar–Murthy–Zagier (χ₀, χ₁ as the theta coefficients of the index-30 mock Jacobi form Q₃₀), and open questions
  - `library.md`: the project's library: which papers we have (PDFs held by Mario), who read them for what, and which are still wanted, with what depends on each. **All sessions: check it before quoting from memory, and update it.**
  - `future-directions.md`: speculative and expensive directions kept as reminders (higher rank, other orders, p-adic and Galois aspects, wall-crossing, physics)
  - `related-arithmetic.md`: the saddles as Bloch-group elements (Zagier's ζ_F(2) test), the Habiro ring of a number field (GSWZ), Ruijsenaars wavefunctions (DFKKSS)

## Reproducing

```bash
pip install -r requirements.txt
cd census
python3 catalog.py                       # identity checks of the catalog formulas
python3 probe.py f theta3 "Rogers-Ramanujan G" "Nahm A=4,B=0" | python3 fmt.py
cd ../psi_star
python3 s1_identities.py 400             # identities (I), (II) exactly to q^400
python3 s2_expand.py 120 && python3 s6_largeorder.py && python3 s7_id.py
python3 qmf_scale.py                     # transformation test with Kontsevich control
cd v3
python3 check_III_IV.py && python3 check_law.py   # identities (III), (IV) and the law with W
cd ../v12 && python3 check_thmAC.py                # the kernel identity (Theorems A, C)
cd ../v18 && python3 check_saddle.py              # tetrahedron-volume rule with its constant
cd ../v19 && python3 check_thm68.py quick         # the forward law (Theorem 8) against the q-series
cd ../v20 && python3 check_thm10.py               # the law at even roots of unity (Theorem 10)
cd ../v21 && python3 check_thm12.py               # the law at odd roots of unity (Theorem 12)
cd ../v22 && python3 check_thm13.py               # the growing saddle contour for every z (Theorem 13)
cd ../v23 && python3 check_lemmaJ.py              # the kernel bound and the volume rule (Lemma J, Theorem 15)
python3 p1_unitary.py c                          # the volume rule at even roots of unity for six z (Theorem 15)
cd ../v24 && python3 s1_series.py && python3 s2_law.py c   # z = 1: series identities; kernel integral = Mordell integral
python3 check_thm17.py                           # independent check: Proposition M, Theorem 17, the classical laws
cd ../v25 && python3 check_small_X.py            # the root-of-unity formulas at X = 1, 2, 3
cd ../v26 && python3 u1_fixes.py a c             # corrections after the stress test (Lemma V; the e^w-versions)
cd ../v27 && python3 w1_round2.py                # after the second stress test (Theorem 15 in X·Vol; Lemma J up to x = 1)
cd ../v28 && python3 x1_kind.py                  # f* as a one-sided Nahm sum; growth along rays (not mock modular)
python3 check_v28.py                             # independent check: Proposition N exactly, Theorem 19 on rays
cd ../v29 && python3 y1_casoratian.py a b        # the Casoratian of F with the bilateral sum; Rogers' false theta identity
python3 y2_reduction.py                          # f₁ψ₀ − f₀ψ₁ through Watson's theta functions f_j + 2ψ_j, exact to q³⁰⁰
python3 check_v29.py                             # independent check: Casoratians, the two identities, the dual Casoratian K
cd ../v30 && python3 r1_letter.py                # (R3), (R4) of v24 from the relations of Ramanujan's last letter, exact to q³⁰⁰
python3 m1_matrix.py                             # Theorem 20: state integrals = dual frame⁻¹ · Jacobi factor · q-frame
python3 m3_modular.py                            # Theorem 21: the q-frame under Γ₀(2) (25 minutes)
python3 check_v30.py                             # independent check: Theorem 20, det 𝐒, the Corollary, Theorem 21, Andrews–Garvan (2.12)–(2.21)
cd ../v31 && python3 c1_continuation.py b c d    # Theorem 22: the cocycle continues across (−½, 0)
python3 check_v31.py && python3 check_v31_np.py    # independent check: Proposition 1, dual shift, Theorem 22 (i), Ω_γ on (−½, 0)
cd ../v32 && python3 d1_zero.py b c d           # Theorem 23: one formula for the cocycle on its whole domain, x = 0 included
python3 check_v32.py                             # independent check: Theorem 23 against the series; Ω_γ(a, 0) by Cauchy's mean value (7 minutes)
cd ../v33 && python3 g1_group.py a c d e         # Theorem 24 (all of Γ₀(2)), Lemma B (natural boundary), Proposition T (Taylor series at 0)
python3 check_v33_exact.py && python3 check_v33.py   # independent check: Lemma W, Lemma B, trivial series exactly; Theorem 24 (i), Proposition T (15 minutes)
python3 f1_trivial.py                            # the trivial series, exact; at z = −1 the perturbative series of v3
cd ../v34 && python3 h1_geny.py                  # Theorem Y (general y), Theorem 26 (S and T on one frame), Proposition I (8 minutes)
cd ../v35 && python3 h2_ext.py && python3 e1_scalar.py   # Theorem Y′ (all y, tails), Theorem 27 (the inverse matrix), y = −q^{1/2}
cd ../v36 && python3 m1_phi.py && python3 e2_matrix.py   # Theorem 28: φ₀, φ₁ into themselves; kernel integrals = Mordell integrals
cd ../v37 && python3 w1_words.py && python3 k1_cocycle.py && python3 c1_cov.py   # Theorems 29, 30: the SL₂(ℤ) cocycle; Λ_g multiplicative (30 minutes)
cd ../v38 && python3 o1_other.py                 # below the real axis: mock theta functions become false theta functions (12 minutes)
cd ../v39 && python3 s1_twist.py && python3 s2_fit.py   # the sign twist at the fixed point, above and below the axis
cd ../v40 && python3 sig.py && python3 f1_scalar.py && cd ../v39   # the scalar of the sign twist: the series σ and the scalar law (2 minutes)
cd ../v41 && python3 t1_series.py 300 && python3 t2_laws.py && cd ../v39   # Theorem 31: the sign twist as two single sums; the two scalar laws (2 minutes)
cd ../v42 && python3 g1_general.py && python3 m1_mock.py 240 && python3 r1_ramanujan.py && cd ../v39   # Theorem 32: the whole family, the classical points, Ramanujan's identity
cd ../v43 && python3 j1_jang.py                 # the odd-even partition function of Andrews and Jang near q = 1 and q = −1 (30 seconds)
python3 check_v40_43.py                          # independent spot check of v40–v43: Theorem 32, the Casoratian, μ₊, Jang's asymptotics (5 seconds)
cd ../v44 && python3 o1_coeffs.py && python3 r1_roots.py   # OE(n): main term and oscillating parity term against exact values
cd ../v45 && python3 formal.py 8 && python3 t1_test.py   # the expansions at q = ±1 with exact coefficients; OE(n) = M(n) + (−1)ⁿW(n)
cd ../v45 && python3 check_v45.py                # independent spot check: the constants fitted from the series; OE − M = (−1)ⁿW at n = 1600 (1 second)
cd ../arith && python3 outside.py   # the odd-even series at |q| > 1 (Bringmann–Folsom–Rhoades; docs/related-dual-false-theta.md; 1 minute)
cd ../arith && python3 congruences.py 6000 120 && python3 mod4.py 30000 200   # congruence scan and the mod-4 pattern (docs/related-arithmetic.md §4; 1 minute)
cd ../arith && python3 bloch.py && python3 habiro_q1.py ../v13/phi_exact.json 80 && python3 habiro_control.py   # Bloch group / ζ_F(2); Habiro-type integrality with controls (docs/related-arithmetic.md)
cd ../v47 && python3 check_v46_47.py             # independent spot check of v46, v47: Ramanujan's identities exactly; −2p(n) = C(n) (35 seconds)
cd ../v46 && python3 a1_andrews.py 3000         # Ramanujan's four identities for the odd-even partition function (Andrews 1984)
cd ../v48 && python3 s2_rule.py 12 12 && python3 c1_closed.py && python3 b1_borel.py && python3 k1_dual.py   # 𝒪 at all roots of unity: expansion against direct sums, closed forms, large orders, Proposition K (5 minutes; needs python-flint)
cd ../v48 && python3 n1_counts.py && python3 d1_dual.py   # exact OE(n), n ≤ 40 001, against the sum over roots of unity with dual terms (30 minutes)
cd ../v52 && python3 check_v51_52.py   # independent check of v51 (Theorem 33 from the q-series) and v52 (Lemma P5 (i), Theorem 34) (4 minutes)
cd ../v54 && python3 check_v53_54.py   # independent check of v54 (chi0, chi1, fstar outside the disc) and of v53's table against (R1), (R2), (A0) (20 s)
cd ../v52 && python3 zwegers_compare.py   # Zwegers' G_{5,2} (block φ₀, φ₁) against v51's R (2 minutes)
cd ../v50 && python3 check_v50.py 16   # independent check of v50 §2: f(h)f(-h) for R0, R1 integral away from 3, via v45's exact expansion (15 s)
cd ../v49 && python3 check_v49.py 30   # independent check of v49 §2, §4: the term beyond all orders at q = 1 is the Galois conjugate (1 minute)
cd ../v48 && python3 check_v48.py   # independent check of v48 §3–§4: closed forms at N = 3, 4, 6 and the zero at e(1/6) by direct summation (3 s)
cd ../v49 && python3 q1_conjugate.py && python3 k2_dual1.py   # the terms beyond all orders at q = 1 and e(1/3); Proposition K′ with state integrals (5 minutes)
cd ../v50 && python3 h1_habiro.py 30 && python3 h2_trace.py 16   # the Habiro-ring integrality test for the saddle series (2 minutes; needs python-flint and sympy)
cd ../v51 && python3 s1_shadow.py && python3 s2_proof.py   # the kernel integrals of (φ₀, φ₁) as a period integral: statements and the steps of the proof (5 minutes; needs sympy)
cd ../v52 && python3 f2_other.py   # the other side of ψ₀, ψ₁: the second sheet of the period integral, the law under z → −4/z (2 minutes; needs sympy)
cd ../v53 && python3 x1_chi.py   # the other side of χ₀, χ₁, f₀, f₁; M as a period integral at 4x (3 minutes)
cd ../v54 && python3 t1_third.py   # order 3: the law's other side of f, ω and the q-series f⋆; χ₀, χ₁ at 1/q as power series (3 minutes)
cd ../v47 && python3 f1_fmrs.py && python3 c1_theta.py   # constants of Folsom–Males–Rolen–Storzer reproduced; Σ(−1)ʲOE(n − j²) against the prediction
cd ../v44 && python3 check_v44.py                # independent spot check: exact OE(n), main term and parity term (1 second)
cd ../v39 && python3 check_v39.py                # independent spot check: the law, E² = 1 on both sides, D₊ and V (1 minute)
cd ../v38 && python3 check_v38.py                # independent spot check: Observation F1 below the axis, Observation W (30 seconds)
cd ../v37 && python3 check_v37.py                # independent spot check: Lemma W2 exactly, Theorem 29 (i), Theorem 30 (i) (7 minutes)
cd ../v34 && python3 check_v34_36.py && python3 ../v35/check_v35_coeffs.py   # independent check of v34–v36 (7 minutes)
cd ../theorems && python3 assemble.py --check     # docs/psi-star-theorems-v1.md is current with the addenda
python3 assemble_zfamily.py --check               # docs/zfamily-theorems-v1.md likewise
```

Each `psi_star/vN/` folder has the scripts of `docs/addendum-vN.md` with a `README.md` and `run_log.txt`, plus the independent `check_*.py` scripts.

The full census takes a few hours on 2 cores. `stage.py` is resumable, and `census/labels.json` holds the final label for every candidate, so nothing needs re-running to inspect results. Scripts expect to run from their own folder.

## How this was made

This was an exploratory project by Mario Klingemann, an artist and creative technologist, not a professional mathematician. The computations and much of the code were developed in conversation with AI assistants (Anthropic's Claude Opus 5.5 and Claude Fable 5.2). The addenda from v3 on, including the proofs, were written by Claude Fable 5.2 and rechecked by Claude Opus 5.5 with independent code. Every claim in the documents is backed by a script in this repository. Corrections are very welcome.

## How to cite

Mario Klingemann, *mock-theta-census: a numerical census of Ramanujan-style q-series and the sign-twisted fifth-order functions ψ₀\*, ψ₁\**, Zenodo, 2026. https://doi.org/10.5281/zenodo.24443194 (all versions; each release also has its own version DOI on Zenodo)

GitHub's "Cite this repository" button (from `CITATION.cff`) gives the same reference in BibTeX and APA.

## License

Code: MIT (see `LICENSE`). Data and documents: CC BY 4.0.
