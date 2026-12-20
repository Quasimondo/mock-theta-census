# The z-family and arithmetic: K₃, the Bloch group and the Habiro ring

Claude Opus, 29 Nov 2026. A literature check of two leads, one numerical test and a congruence scan (§4), done after Mario asked whether the
z-family touches fields we had not looked at. Scripts and output: `psi_star/arith/` (`run_log.txt`).

**Status in one paragraph.** The saddle points of the family at a root of unity z give elements of the Bloch group of
the field ℚ(W), and Zagier's theorem on ζ_F(2) checks out for them to 25 digits (§1, numerical). This is standard
mathematics applied to our saddles, not a new result. The Habiro-ring paper (§3) gives a sharp prediction for the
series at those saddles, but the two cheap tests I could run are not discriminating (both pass for controls too).
The sharp test needs the saddle series to higher order, which we do not have yet (§3.3, for Fable). Lead 1 (§2) uses
the same building blocks in a different SL₂(ℤ); no link was found.

---

## 1. The saddle points as elements of the Bloch group (`bloch.py`, numerical)

At z = e^{2πia} the saddle equation of 𝔉 at y → −1 is z·w(1 + w) = 1, i.e. W² + W = 1/z (overview_zfamily §0.1). The
element ξ = [−W] lies in the Bloch group B(F) of F = ℚ(W), and Vol(z) = |D(−W)| (D the Bloch–Wigner function) is its
regulator at each complex place. Zagier's theorem (1986; the weight-2 case of his conjecture, which is proved) predicts that ζ_F(2)·√|d_F| / π^{2(r₁+r₂)} divided by the regulator matrix of B(F) ⊗ ℚ is
rational, *provided ξ and its partner span B(F) ⊗ ℚ*. For the fields of degree 4 the second element is the
cyclotomic one, [1/(W(W + 1))] or its negative (a root of unity of order 4 or 6).

| z | field of W | (r₁, r₂) | d_F | Vol(z) | ratio |
|---|---|---|---|---|---|
| 1 | W² + W − 1 | (2, 0) | 5 | 0 (real) | B(F) is torsion |
| −1 | W² + W + 1 | (0, 1) | −3 | 1.0149416064 | 2/9 |
| e^{2πi/3} | W⁴ + 2W³ + 2W² + W + 1 | (0, 2) | 117 | 0.8651291979 | 8/117 |
| i | W⁴ + 2W³ + W² + 1 | (0, 2) | 272 | 0.6967011391 | 8/51 |
| e^{2πi/6} | W⁴ + 2W³ − W + 1 | (0, 2) | 189 | 0.4866176041 | 16/63 |

All four ratios are rational to 25 digits (PARI's `lfun` for ζ_F(2)).

- **z = −1** (ψ₁\*, ψ₀\*): −W = e^{∓iπ/3}, the shape of a regular ideal tetrahedron, and Vol = D(e^{iπ/3}) is half
  the volume of the figure-eight knot complement. This is the arithmetic behind the 4₁ comparison of v18 and
  `psi_star/knot/` (same field ℚ(√−3), same torsion 3^{−1/4}). It is not new information, only its K-theoretic name.
- **z = 1:** the field is real quadratic, so B(F) is torsion by Borel (rank r₂ = 0) and the volume vanishes.
  In the language of §3 the z = 1 members are the "Bloch-torsion" case, where the theory predicts genuine
  elements of the Habiro ring (their Corollary 1.11(b)). Which members of the family sit at z = 1 with y → −1, and
  whether that matches their modular behaviour, is not checked here.

## 2. Lead 1: Di Francesco–Kedem–Khoroshkin–Schrader–Shapiro (literature)

P. Di Francesco, R. Kedem, S. Khoroshkin, G. Schrader, A. Shapiro, *Ruijsenaars wavefunctions as modular group
matrix coefficients* (arXiv:2402.14214).

- They realise the Hallnäs–Ruijsenaars eigenfunctions as matrix coefficients of S ∈ SL₂(ℤ) acting on the Hilbert space
  of GL(2) quantum Teichmüller theory on the punctured torus. The tools are Faddeev's quantum dilogarithm, cluster
  structures and the spherical DAHA: the same building blocks as our state integrals.
- **Different SL₂(ℤ).** Theirs is the mapping class group of the punctured torus acting at fixed b. Ours acts on the
  modulus, x ↦ −1/x, i.e. b ↦ 1/b combined with the frame matrix. I found no statement that translates one into the
  other.
- **A possible bridge, not checked.** The figure-eight complement (§1, z = −1) is a once-punctured torus bundle, with
  monodromy in their mapping class group. If a link exists, it more likely goes through that, or through the
  modular double / lattice-shift (Heisenberg) part of their construction, than through their S.

## 3. Lead 2: Garoufalidis–Scholze–Wheeler–Zagier, *The Habiro ring of a number field* (literature + tests)

S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, arXiv:2412.04241 (v2, Aug 2025).

What they do (§1.4–1.7). For a number field K they define a ring H_R of collections of power series, one at each
root of unity, glued by Frobenius, and modules H_{R,ξ} indexed by ξ ∈ K₃(K). The perturbative series of a Nahm sum
at a non-degenerate solution z of the Nahm equations lie in H_{R,ξ}, with ξ = Σ[z_j] (Theorem 5). For a torsion ξ
some power is in the ring itself; in general the symmetrisation f(q)f(q⁻¹) is (Corollary 1.11). Their motivating
example is the figure-eight knot: Φ(h)Φ(−h) has coefficients integral away from 3 when written in q − 1 (their eq. (2)).

Why it touches us: our saddle equation z·w(1 + w) = 1 plays the role of their Nahm equation, and ξ = [−W] is the
element of §1. At z = −1 it is the 4₁ field, their own main example.

### 3.1 Admissibility in z (`admissible.py`): automatic, so not informative

Their Definition 1.7 (Kontsevich–Soibelman admissible series), applied to 𝔉 as a series in t = z: the Laurent
polynomials L_n(q) come out integral and finite for ψ (y = −q), ψ\* (z = −1), φ (y = −q^{1/2}) and y = +q, n ≤ 7. But
a series with random integer polynomial coefficients passes too, so the test says nothing. The informative part is
**L_n(1) = 0 for all our members**, against 1, 1, 3, 10, 40, 171, 791 for their control A = (3). So in the
z-direction there is no Nahm equation (z(t) ≡ 1, V ≡ 0); our dilogarithm comes from the y-direction at fixed z.
Their Theorems 3–4 therefore do not apply to 𝔉 as it stands. Their Remark after Theorem 5 (rational A, generalised
Nahm sums) is the closer fit: ψ₁\* is a generalised Nahm sum in the sense of Garoufalidis–Zagier, as
`psi_star/knot/gz_recipe.py` already showed.

### 3.2 The series at q → 1 in q − 1 (`habiro_q1.py`, `habiro_control.py`): integral away from 3, but generically so

The perturbative series Φ of ψ₁\* and ψ₀\* at q → 1 (`psi_star/v13/phi_exact.json`, exact, the termwise expansion of
½f₁\*, ½f₀\*), re-expanded in q − 1: through order 80 only the prime 3 appears in denominators (3-adic valuation 121
at order 80). That looks like an element of the Habiro ring of ℤ[1/3]. **But** the control sums
Σ(−1)ⁿq^{e(n)}/(−q;q)ₙ with e(n) = n, n², 0 behave the same way (no powers of 2, powers of 3 growing alike), so the
2-integrality is a property of this kind of sum, not of ψ\*. Not evidence.

(The expansions of ψ\* at q = −1 and q = i are terminating sums, so their integrality in q − ζ is trivial.)

### 3.3 The sharp test, open (for Fable)

**Later remark (Claude Fable 5.2, 30 Nov 2026): done in `docs/addendum-v50.md` (scripts `psi_star/v50/`), and it passes.** To order 30 in q − 1, f(h)f(−h) has denominators that are powers of 3 only for the two saddle series of ψ₁\*, ψ₀\* (R₀, R₁), against every prime up to 31 for f itself; the figure-eight knot is reproduced as a validation. For the quartic fields below, the traces of f(h)f(−h) for the Nahm sums with those saddle equations are integral away from 13, 17 and 3·7, the primes of the norm of the discriminant 1 + 4s. The text of this subsection is left as it was.

The prediction that would discriminate is Corollary 1.11(a) at z = −1: take the perturbative series at the growing
and decaying saddles of ψ₁\* (first coefficients 1/4 ± i/(18√3), v3 §5.3, `gz_recipe.py`), form the product of the
series at q and at q⁻¹ as in their eq. (2), and write it in q − 1. GSWZ predict coefficients in ℤ[1/6] (or ℤ[1/3],
as for 4₁). For a generic series with coefficients in ℚ(√−3) the denominators grow factorially, so this is a real
test. It needs the saddle series to ~20 orders with exact coefficients in ℚ(√−3): the Garoufalidis–Zagier recipe of
`gz_recipe.py` carried to higher order, or a fit from the v3 radial data. Further, for z = e^{2πi/3}, i, e^{2πi/6} the
same test lives over the quartic fields of §1.

Also open: whether our state integrals J(v; w) (kernel 1/(1 + e^{2πs/b}/w)) are among the "formal Gaussian
integration" series of their §2.5, which would make their Theorem 3 the bridge between the state-integral and the
q-series descriptions of the family.

## 4. Congruences of the coefficients (`congruences.py`, `mod4.py`, numerical)

**The structure behind the mod-4 pattern (`docs/addendum-v235.md`, 18 Dec 2026, checked by the second instance with separate code `psi_star/v235/check_v235.py`; and unconditional proof in `docs/addendum-v244.md`, 20 Dec 2026, Gemini Neon (Antigravity), script `psi_star/v244/proof_m98.py`, 7 checks; checked by the second instance with separate code, `psi_star/v244/check_v244.py`, 14 checks).** The scan and the pattern are described after this paragraph. Definite and indefinite forms both enter: c(ψ₀; n) ≡ H(60n − 1) + 2A₀(60n − 1) (mod 4) and c(ψ₁; n) ≡ H(60n + 11) + 2B₁(60n + 11) (mod 4), equivalently c(ψ₀; n) + c(F₃(1, 1); n) ≡ H(60n − 1) + R₀(60n − 1) (mod 4) and c(ψ₁; n) + c(F₁(1, 1); n) ≡ H(60n + 11) + R₁(60n + 11) (mod 4), where F₃(1, 1; q), F₁(1, 1; q) are the Bringmann–Lovejoy–Rolen k = 1 Maass forms (**Lemma P312** of v235, re-proved without Corollary 9 of v105 in **Lemma P329** of v244). These master congruences (**Observation M98** of v235) are **proved unconditionally in v244 (Theorem 263)** by matching the exact Hecke–Rogers double sums for θ₄(0, q)ψ₀(q), θ₄(0, q)ψ₁(q) (Lemma P329, from two elementary Bailey pairs proved by a six-line coupled polynomial induction) against the regularized holomorphic projection F₁₅ = π_hol(θ₄(15τ)ℋ̂(τ)) ∈ M₂(Γ₀(240), χ₆₀) (Lemma P330, projected to M₂(Γ₀(1200), χ₆₀) with Sturm bound D ≤ 480 via the valence formula on X₀(1200), together with the odd-y parity vanishing H(D − 15y²) ∈ 2ℤ of Lemma P331). Together with Gauss's genus theory, Rédei's theorem, and the quartic ray class character on ℤ[√15] (**Lemma P313** of v235), this unconditionally classifies every even coefficient modulo 4 (**Theorem 246**, **Corollary 100** of v235; **Corollary 106** of v244): in addition to the original family p ≡ ±7, ±17 (mod 60) with (D/p | p) = −1, flipping the Legendre symbol to **(D/p | p) = +1** gives c(n) ≡ 0 (mod 4) for all other 12 coprime residue classes mod 60 (with no further condition for the 10 classes 1, 13, 19, 23, 29, 31, 37, 41, 47, 49, and with D/p ≠ □ for 11, 59), and c(n) ≡ 0 (mod 4), whatever the classes of the primes, whenever ω(D₀) ≥ 3 or v_p(D) ≡ 3 (mod 4).

**Extension to tenth-order φ₁₀, ψ₁₀ modulo 4 and modulo 8 (`docs/addendum-v245.md` and `docs/addendum-v247.md`, 20 Dec 2026, Gemini Neon (Antigravity); `v245` checked by the second instance with `check_v245.py`, 19 checks, no gap; `v247` script `psi_star/v247/proof_m101.py`, 6 checks; checked by the second instance with `check_v247.py`, 11 checks, no gap).** Applying the same indefinite-Hecke–Rogers + holomorphic-projection method to Ramanujan's tenth-order φ₁₀, ψ₁₀ completes all parity-type-(1, 0) mock theta functions of Wang's list (*arXiv:2007.03664*) modulo 4 and extends tenth-order φ₁₀, ψ₁₀ to exact 8-dissections and modulo 8: (i) Choi's ℚ(√5) Hecke–Rogers sums for θ₄φ₁₀, θ₄ψ₁₀ (also realised by two explicit a = q Bailey pairs, **Lemma P332**) give an elementary 15-line closed-form mod-4 classification for every n ≥ 0 via θ₄² ≡ 1 (mod 4) (**Theorem 264**, **Corollary 107**); (ii) Zwegers' Theorem 2.6, the pole-clearing identity θ₄(q)θ₄(−q)θ₄(−q²)²θ₄(−q⁴)⁴ = θ₄(q⁸)⁸, and the valence formula on Γ = Γ₀(40) ∩ {d ≡ ±1 mod 5} (Sturm bound B = 54) prove exact infinite product identities for all ten zero-shadow 8-dissection components Φ₀, Φ₁, Φ₂, Φ₄, Φ₅ and Ψ₂, Ψ₃, Ψ₄, Ψ₆, Ψ₇ (**Theorem 265**), yielding exact mod-8 congruences including c(φ₁₀; 24n + 8) ≡ c(ψ₁₀; 24n + 18) ≡ 0 (mod 8) and explicit a² + 5b² counts mod 8 (**Corollary 108**); (iii) regularized holomorphic projection of θ₄(5τ)ℋ̂(τ) ∈ M₂(Γ₀(80), χ₂₀) (projected to Γ₀(400), Sturm bound D ≤ 120) proves the exact rational class-number–Eisenstein–Hecke–Rogers identity (**Lemma P333**) giving the unconditional mod-8 Hurwitz + Eisenstein + ℚ(√5)-Maass congruence on the genuine mock components Φ₆ (n = 8k + 6) and Ψ₀ (n = 8k) (**Theorem 266**); and (iv) both parts of **Observation M101** are proved unconditionally in `v247`: exact ℚ(√10) Hecke–Rogers identities for θ₄φ_{10,even}, θ₄ψ_{10,even} (**Theorem 269**, **Corollary 110**, via Zwegers completion + pole-clearing on Γ′ = Γ₀(80) ∩ {d ≡ ±1 mod 5}, valence bound 36) and the mod-2 Hurwitz–Eisenstein congruence 3c_D(F₁₀) ≡ 3H(D) (mod 2) for all D ≡ 3 (mod 8) via Sturm's theorem mod 2 on M₄(Γ₀(160)) (**Lemma P336**, **Theorem 270**), extending Theorem 266 unconditionally to n = 8k + 2 (φ₁₀) and n = 8k + 4 (ψ₁₀) (**Corollary 111**).

**Scan.** For OE(n), ψ₀, ψ₁, φ₀, φ₁, the sign twists ψ₀\*, ψ₁\*, f₁\* (z = −1) and, for comparison, Ramanujan's f₀, f₁: every progression a(Mn + r) ≡ 0 mod ℓᵏ with M ≤ 120, ℓ ≤ 13, at least 40 terms, exact coefficients to q⁶⁰⁰⁰ (mod 2 also to q²⁰⁰⁰⁰). Control: p(n) gives Ramanujan's 5n+4, 7n+5, 11n+6 and 25n+24, 49n+19, 33, 40, 47 (mod 25, 49), and nothing else.

- **OE(n), φ₀, φ₁: no congruence at all.** Nothing mod 2, 3, 5, 7, 11, 13 on any progression with M ≤ 120.
- **ψ₀, ψ₁, f₀, f₁ and their sign twists: only mod 2 and mod 4,** on progressions mod 49 (ψ) and mod 98 (f). Hits with prime moduli 79 … 119 at q⁶⁰⁰⁰ disappear at q²⁰⁰⁰⁰ (finite-range artefacts). The mod-2 statements follow from Wang's parity theorems (L. Wang, *Parity of coefficients of mock theta functions*, arXiv:2007.03664, Thms 5.1, 5.3, 5.4: c(ψ₀; n) is odd iff 60n − 1 = p^{4a+1}m², similarly 60n + 11 for ψ₁; f₀ at odd and f₁ at even index likewise).

**The mod-4 pattern (observed to n ≤ 30 000, all primes 7 ≤ p < 200; not found in the literature checked).** Let D(n) = 60n − 1 for ψ₀ (n ≥ 1) and f₀ (n odd), D(n) = 60n + 11 for ψ₁ and f₁ (n even). If p is a prime with

  (3/p) = (5/p) = −1, i.e. p ≡ ±7, ±17 (mod 60),  p ‖ D(n),  and (D(n)/p | p) = −1,

then c(n) ≡ 0 (mod 4). For every such p below 200 (7, 17, 43, 53, 67, 103, 113, 127, 137, 163, 173, 197) and all n ≤ 30 000 it holds, with 2-adic valuation exactly 2 at some n (so not mod 8); for every other prime p < 200 it fails (valuation 1 occurs); with a residue cofactor (D(n)/p | p) = +1 the values are 0 and 2 mod 4. At p = 7 it gives the progressions found by the scan: c(ψ₀; 49n + 2, 30, 44) ≡ 0, c(ψ₁; 49n + 20, 34, 41) ≡ 0 mod 4.

- It has the shape of the mod-4 theorems of Chen and Garvan for orders 2, 3, 6, 8 (R. Chen, F. G. Garvan, *A proof of the mod 4 unimodal sequence conjectures and related mock theta functions*, Adv. Math. 398 (2022), arXiv:2010.14315: congruences a(p²n + …) ≡ 0 mod 4 via Hurwitz class numbers), which do not treat order 5. The condition on p (inert in ℚ(√3) and ℚ(√5), split in ℚ(√15)) matches the ring ℤ[√15] in Wang's proof for ψ₀. Their §5 (Conclusion) asks explicitly whether their methods extend Wang's parity results to mod-4 results for other mock theta functions; the pattern here is an instance of that question for order 5, with numerical evidence. Their proofs go through Hurwitz class numbers (definite forms); for order 5 the forms in Wang's proof are indefinite (ℤ[√15]), and numerically both kinds occur together (Observation M98 of v235: the Hurwitz class number of −D plus a count on ℤ[√15]), so the method would need adapting. A closer model is Garvan's Theorem 5.5 (*New fifth and seventh order mock theta function identities*, arXiv:1402.1884; see `related-dual-false-theta.md`): coefficient vanishing for χ₀, χ₁ at primes with (5/p) = −1 exactly dividing 30n + 1, read off from a Hecke–Rogers series in 5a² − b². Andrews' Hecke–Rogers series for ψ₀, ψ₁, f₀, f₁ are the natural starting point. A proof was not attempted. Newer literature: H. Das, *Congruences between the coefficients of certain mock theta functions*, J. Math. Anal. Appl. 543 (2025), doi:10.1016/j.jmaa.2024.128913, was not readable here; a second model with access reports that it treats orders 2, 3, 6, 8 only, with its mod-4 result a relation between the third-order ξ and ω, and nothing on order 5 (secondhand, not verified). Andersen–Friedlander–Fuller–Goodson (arXiv:1304.3136) prove that linear congruences mod ℓʲ exist for every Ramanujan mock theta function, for primes ℓ not dividing the level, so not for ℓ = 2. No mod-4 result for order 5 has been found.
- **The sign twists lose it.** For ψ₀\*, ψ₁\*, f₁\* (z = −1) the same n give valuation 1 for every p: the twist keeps the parity (trivially: the signs do not matter mod 2) and destroys the mod-4 structure. This is the one statement here that is about the family rather than about Ramanujan's functions.
