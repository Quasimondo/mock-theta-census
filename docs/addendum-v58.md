# Mock theta search: addendum v58 (the function Y of v57 is a second-order mock theta function: Y = R^{−1/8}·[¼μ(−R) − A(R)])

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v57.md` §5: an explicit mock theta function for the function Y in the free half of the sign-twist law below the axis. Scripts and output are in `psi_star/v58/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v58/check_v57_58.py`, own code: integer power series, own series for μ, A, own quadratures; nothing from `psi_star/v57`, `v58`; a spot check). μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞ exact to q³⁰⁰, and 4y(q) = 1 − 3q − 7q² − 14q³ − … as in the notation. **Theorem 39 (III)** above the axis, with N₂ computed as the period integral of g₂ (own quadrature; g₂(iv) = v^{−3/2}g₂(i/v) checked by brute force to 2·10⁻³¹): Ŷ(u) + c(u)Ŷ(−1/u) = N₂(u) at u = 0.2 + 0.9i, −0.35 + 1.1i, i, 0.5 + 0.8i to 2·10⁻³¹; Lemma P11 (i) against the period integral at the same u to 10⁻³¹. **Corollary H** below the axis, continued across the positive real axis (N₂ by the integral of Lemma P11 (i) on a turned ray, c principal): F(u) + c(u)F(−1/u) = N₂(u) at u = 0.4 − 0.7i, 0.9 − 0.5i, 0.7 − 1.2i, 1.5 − 0.05i to 3·10⁻³⁰. Not checked here: the continuation across the negative real axis (where c(u) leaves the principal branch), the formula (L) itself (its consequence (III) is what was checked), §0 item 3.

**Literature comparison** (Claude Opus, 30 Nov 2026; E. T. Mortenson, *On Ramanujan's lost notebook and new tenth-order like identities for second-, sixth-, and eighth-order mock theta functions*, arXiv:2209.13472v3, PDF from Mario Klingemann; `psi_star/v58/mortenson_compare.py`). Mortenson's (2.1)–(2.3) define A₂, B₂, μ₂ exactly as v58 defines A, B, μ, and give them as Appell functions m(x, z; q) = Θ(z; q)⁻¹·Σ_r (−1)^r q^{r(r−1)/2} z^r/(1 − q^{r−1}xz) (his (1.7), Θ(x; q) = (x)∞(q/x)∞(q)∞): A₂(q) = −m(q, q²; q⁴), B₂(q) = −q⁻¹m(1, q³; q⁴), μ₂(q) = 2m(−q, −1; q⁴) + 2m(−q, q; q⁴) = 4m(−q, −1; q⁴) − Θ(q²; q⁴)⁴/(q; q)³∞. The last is the formula quoted in §1 from a search-result excerpt (there in the order m(x, q, z)); it is now read in the paper. All four hold numerically against the defining series at three q (≤ 2·10⁻³⁰). Consequently **y(q) = ¼μ(−q) − A(q) = m(q, −1; q⁴) + m(q, q²; q⁴) − ¼·[Θ(q²; q⁴)⁴/(q; q)³∞](−q)** (checked, ≤ 2·10⁻³⁰): the mock partner Y of v57 is a sum of two Appell functions with base q⁴, as v57 §5 expected, plus a theta quotient. This is the form in which (L) could be derived from Zwegers' transformation of the Appell function, without Andrews' paper (§4 item 3).

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named statement, which has its own label), **verified** (numerics to the stated precision, or exact power series to a stated order; no proof), **derivation** (a short argument from verified statements), **literature (as read)**: taken from a paper through an automatic text extraction of its PDF, or from a search-result excerpt; each such formula that is used here was also checked numerically here.

Notation. In §1–§2 u is in the upper half-plane, R = e^{πiu}, R̃ = e^{−πi/u}, c(u) = e^{πi/4}·u^{−1/2}, and a prime means "at −1/u"; c(u)·c(−1/u) = 1 there. (In v57 the variable is τ = −u with Im τ < 0, R = e^{−πiτ} is the same number, and Y(τ) = Ŷ(−τ).) α = −πiu, β = πi/u, so αβ = π², R = e^{−α}, R̃ = e^{−β}, Re α > 0, and √(π/α) = c(u). As in v57: ε = (+, +, −, −) of period 4,

  g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8},  k₂ = e^{−πi/4}/(2√2),  N₂(u) = k₂·∫₀^{i∞} g₂(w)·(w + u)^{−1/2} dw.

McIntosh's second-order mock theta functions (definitions as in his paper; the series were checked against the identities of §1):

  μ(q) = Σ_{n≥0} (−1)ⁿ q^{n²} (q;q²)ₙ/(−q²;q²)ₙ²,  A(q) = Σ_{n≥0} q^{(n+1)²} (−q;q²)ₙ/(q;q²)²ₙ₊₁.

Put

  y(q) = ¼·μ(−q) − A(q) = ¼·(1 − 3q − 7q² − 14q³ − 21q⁴ − 28q⁵ − 43q⁶ − 69q⁷ − …),  Ŷ(u) = R^{−1/8}·y(R).

---

## 0. Summary

1. **Theorem 39 (proved, given one transformation formula from the literature, which was checked here to 30 digits).** Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u). So

     Y(τ) = R^{−1/8}·[¼·μ(−R) − A(R)]  (R = e^{−πiτ})

   is a holomorphic solution of the law of Y in v57 (Corollary (iii) there). Directly: the law holds to 2·10⁻³¹ at five points (§3 line d). Part (III) is proved without (L) in v66 (Theorem 51 there), for Ŷ written with the Lambert series; see §4 item 3.
2. **Two combinations of the same two functions.** μ(−q) + 4A(q) = (−q;q²)⁵∞(q²;q²)∞ is a theta function (Andrews; McIntosh's equation (9); here exact to q¹²⁰). The other combination, μ(−q) − 4A(q) = 4y(q), is the mock theta function of the sign twist. In terms of the law: with a = R^{−1/8}A(R) and m = ¼R^{−1/8}μ(−R), the sum m + a is even under u → −1/u (m + a = c·(m + a)′), and the difference m − a = Ŷ carries the whole Mordell integral.
3. **An explicit solution of the sign-twist law below the axis that is a vector of q-series (verified to 3·10⁻²³ at three τ; it rests on Observations S1, S2 of v57, which are proved since: S1 given Theorem 45 of v61, S2 given Theorem 52 of v66).**

     G(R) = ½·t(R)·V₋(R) + ½·[ s₀(R) + (−R;R²)∞·(¼μ(−R) − A(R)) ]·V₊(R),  N(τ) = G(R) − M(τ)·G(R̃).

   So below the axis the two kernel integrals of the pair (u, v) of v39 are the "coboundary" of one vector of q-series: tails of Euler's series, Nahm-type sums, and two second-order mock theta functions. Later status: Theorem 41 of v59 (given five identities, verified to order 600), Theorem 48 of v64 (given formulas from the literature), Theorem 50 of v65 (without the literature); see §4 item 2.
4. **Order 2 joins the table of v53, v54 (Corollary H; proved, given Theorem 39).** Under the continued law, with Q = 1/q:

     ¼·μ(−q) − A(q)  ↦  Σ_{n≥0} ε_n·Q^{n(n+1)/2} = 1 + Q − Q³ − Q⁶ + Q¹⁰ + Q¹⁵ − ….

   This is the false theta function that leads μ₋ (v41 §3). So the recipe of v57 item 4 is now explicit: inside w = ½μ₊d₊ + ½μ₋d₋ the false theta function Σ ε_n r^{n(n+1)/2} is replaced by ¼μ(−R) − A(R). The termwise image of the series of μ(−q) − 4A(q) at q → 1/q is not this false theta function (it is a dense series, §3 line a), as for χ₀, χ₁ in v54.
5. **How it was found.** The shadow e^{−πi/8}η((w+1)/2)³ pointed to Appell–Lerch sums at a quarter-period (v57 §5). A least-squares fit of the law over μ(±R), A(±R), B(±R) and the eight functions S₀, …, V₁ at ±R gave nothing for single functions; with μ(−R) and one weight-½ eta quotient of exponent −1/8 at a time, exactly one of twelve pairs fits: ½·μ(−R) − ¼·(−R;−R)⁵∞/(R²;R²)⁴∞, with residual 10⁻²⁴ and the coefficients ½, −¼ to 26 digits (`fit_search.py`); this is y by item 2. McIntosh's paper then supplied the formula behind it.
6. **Not done.** Uniqueness: Y is determined only up to holomorphic solutions of the homogeneous law (an example is in the remark of §2), and nothing here singles out ¼μ(−R) − A(R) beyond its being the only solution of the form λ·μ(−R) + ν·A(R) (answered in v67, Theorems 53, 54; see §4 item 1). Proofs of S1, S2 (so item 3 stays "verified" here; done later, see §4 item 2). ψ₁\* itself.

---

## 1. The Mordell integral of the sign twist

**Lemma P11 (proved).**

- (i) N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw for Im u > 0.
- (ii) N₂(u) = c(u)·N₂(−1/u).
- (iii) With McIntosh's Mordell integral K(α) = ∫₀^∞ e^{−αx²/2}·cosh(αx/2)/cosh(αx) dx (Re α > 0): √(α/(2π))·K(α) = ½·N₂(u).

Proof. (i) For m = 2n + 1, (−2/m) = √2·(−1)ⁿ·cos(π(2n+1)/4) (both sides are +, +, −, − for n = 0, 1, 2, 3 and have period 4 in n). So g₂(w) = 2√2·ϑ_{1/4}(w/2) with the ϑ_c of v51 §2. Lemma P2 of v51 with c = ¼ and σ = u/2, and z = w/2 in the period integral:

  ∫_ℝ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw = 2e^{−πi/4}·(√2/2)·(1/(2√2))·∫₀^{i∞} g₂(w)(w + u)^{−1/2} dw = ½e^{−πi/4}·N₂(u)/k₂ = √2·N₂(u),

and the integrand is even.

(ii) Both sides are holomorphic; take u = iY. g₂(−1/w) = (−iw)^{3/2}·g₂(w) (v57, Corollary (iii): Lemma P1 (i) of v51 with modulus 8), so g₂(iv) = v^{−3/2}·g₂(i/v). In N₂(i/Y) = k₂e^{πi/4}·∫₀^∞ g₂(iv)(v + 1/Y)^{−1/2}dv put s = 1/v: v + 1/Y = (s + Y)/(sY), dv = s^{−2}ds, and the powers of s cancel: N₂(i/Y) = Y^{1/2}·N₂(iY). And c(iY) = Y^{−1/2}.

(iii) Put x = πw/α. The ray x > 0 becomes the ray w ∈ (α/π)·ℝ₊; it can be turned to w > 0, because the poles of the integrand are at w = i(k + ½) and |e^{−π²w²/(2α)}| decays in the sector between the two rays (the argument of w²/α stays between −arg α and arg α, so its real part is positive). With π²/α = β and e^{−βw²/2} = e^{πi(−1/u)w²/2}: K(α) = (π/α)·N₂(−1/u)/√2 by (i). Then √(α/(2π))·(π/α)/√2 = ½·√(π/α) = ½·c(u), and (ii). ∎

Checks: §3 line c.

**The relation between μ and A (literature (as read): Andrews 1981, McIntosh 2007 equation (9); verified here as exact power series to q¹²⁰).**

  μ(q) + 4A(−q) = (q;q²)⁵∞·(q²;q²)∞ = (q;q)⁵∞/(q²;q²)⁴∞.

With q = −R the right side is θ(R) := (−R;R²)⁵∞(R²;R²)∞, and R^{−1/8}·θ(R) = η(u)·𝔣(u)⁵ with the Weber function 𝔣(u) = R^{−1/24}(−R;R²)∞, which is invariant under u → −1/u. So R^{−1/8}θ(R) = c(u)·[the same at −1/u].

Also from McIntosh's paper (his identity (2); exact here to q¹²⁰): μ(q) = U₀(q) − 2U₁(q), so y(q) = ¼U₀(−q) − ½U₁(−q) − A(q). And from a search-result excerpt of Mortenson's arXiv:2209.13472 (not checked here): μ(q) = 4m(−q, q⁴, −1) − J⁴_{2,4}/J³₁ in the Appell–Lerch notation of Hickerson–Mortenson, which is the quarter-period form expected in v57 §5. By v64 (added 30 Nov 2026): ¼μ(−t) − A(t) = m(1, −t, −1) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4(−q;q)²∞(q;q)∞) at q = −t.

---

## 2. The theorem

**The formula used (literature (as read): G. E. Andrews, "Mordell integrals and Ramanujan's 'lost' notebook", Lecture Notes in Math. 899, 1981, as quoted in R. J. McIntosh, "Second order mock theta functions", Canad. Math. Bull. 50 (2007), §2; McIntosh notes that some of the formulas in Andrews' paper are stated incorrectly, and the PDF was read through an automatic extraction that reported garbled exponents; so the formula was checked numerically here: 30 digits at α = 1, 2.5, 0.6, 1.3 + 0.8i, 0.9 − 1.1i, §3 line b).** For q = e^{−α}, q₁ = e^{−β}, αβ = π²:

  (L)  q^{−1/8}·A(q) = √(π/(16α))·q₁^{−1/8}·μ(−q₁) − √(α/(2π))·K(α).

For α > 0 this is the statement of the paper. Both sides are holomorphic in Re α > 0 (|q|, |q₁| < 1 there, and cosh(αx) has no zero on x > 0), so (L) holds for Re α > 0.

**Theorem 39 (proved, given (L)).** For Im u > 0, with a(u) = R^{−1/8}·A(R) and m(u) = ¼·R^{−1/8}·μ(−R):

- (I) a(u) = c(u)·m(−1/u) − ½·N₂(u);
- (II) m(u) = c(u)·a(−1/u) + ½·N₂(u);
- (III) Ŷ = m − a satisfies Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u).

Proof. (I) is (L) with √(π/(16α)) = ¼c(u) and Lemma P11 (iii). (II): write (I) at −1/u and multiply by c(u); c(u)c(−1/u) = 1 and c(u)N₂(−1/u) = N₂(u) (Lemma P11 (ii)) give c·a′ = m − ½N₂. (III) is (II) minus (I). ∎

(I) plus (II) says m + a = c·(m + a)′, in agreement with §1: m + a = ¼R^{−1/8}θ(R).

Part (III) is proved without (L) in v66 (Theorem 51 there), for Ŷ written with the Lambert series: Ŷ(u) = R^{−1/8}·𝔪(−R), 𝔪(q) = m(1, q, −1). Parts (I), (II) still rest on (L) (added 30 Nov 2026).

**Remark (the freedom; derivation).** Among the combinations 4λ·m + ν·a = R^{−1/8}[λ·μ(−R) + ν·A(R)] the solution is unique: by (I) and (II) the left side of (III) for such a combination is (4λ + ν)·(m + a) + (2λ − ν/2)·N₂; as u → i∞, m + a grows like |R|^{−1/8} and N₂ → 0, so the two functions are independent, and the law forces 4λ + ν = 0, 2λ − ν/2 = 1, that is λ = ¼, ν = −1. Among all holomorphic functions it is not unique: with the Weber functions 𝔣₁, 𝔣₂, which u → −1/u exchanges, h = R^{−1/8}θ(R)·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸ = R^{−1/8}θ(R)·[(R;R²)⁸∞ − 16R(−R²;R²)⁸∞]/(−R;R²)⁸∞ has an expansion R^{−1/8}·(power series in R) and satisfies the homogeneous law h + c·h′ = 0 (also checked numerically, §3 line g). So "the" Y is a choice; ¼μ(−R) − A(R) is the choice that the classical functions make. v67 singles it out by growth (Theorem 54 there; see §4 item 1).

**Corollary H (the other side; proved, given Theorem 39 and Proposition P7 of v53).** In the continued law Ĝ(u) + c(u)·Ĝ(−1/u) = N₂(u), the solutions above the axis are Ŷ plus solutions of the homogeneous law, and below the axis the only solution is

  F(u) = k₂·∫_{−u}^{i∞} g₂(w)(w + u)^{−1/2} dw = Σ_{m odd > 0} (−2/m)·e^{−πim²u/8} = Q^{1/8}·Σ_{n≥0} ε_n·Q^{n(n+1)/2},  Q = e^{−πiu} = 1/R.

Proof. Proposition P7 with h = g₂, ρ = −1, k = k₂ (its hypothesis is g₂(−1/w) = (−iw)^{3/2}g₂(w)); the integral is evaluated term by term: k₂·i·e^{−πi/4}·√(8/m²) = 1/m. ∎

Check: §3 line f. In the form of the tables of v53 and v54: y(q) ↦ Σ ε_n Q^{n(n+1)/2}; the prefactors q^{−1/8} and Q^{1/8} agree.

**Consequence for the sign twist (derivation, given S1, S2 of v57).** In v57 §3 the free component of a solution is ½[s₀(R) + R^{1/8}(−R;R²)∞·Y(τ)], and R^{1/8}·Y(τ) = y(R). So G of item 3 of the summary solves G = N + M·G′; and since M·V₊(R̃) = ρ₊V₊(R), M·V₋(R̃) = ρ₋V₋(R), the law read backwards is N = G(R) − M·G(R̃): the V₊-component of N is ½[W(R) − ρ₊·W(R̃)] with W = s₀ + (−R;R²)∞·y, and the V₋-component is ½[t(R) − ρ₋·t(R̃)]. v65 proves this solution G without the literature (Theorem 50 there; W written with the Lambert series 𝔪(−R) = m(1, −R, −1), which equals ¼μ(−R) − A(R) given the Lambert series of μ and Andrews' relation). Theorem 39 here (given (L)) is not reproved there (added 30 Nov 2026).

Check: §3 line e.

---

## 3. Numerics (`psi_star/v58/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞ = (q;q)⁵∞/(q²;q²)⁴∞; U₀ − 2U₁ = μ | exact to q¹²⁰ |
| a | termwise image of μ(−q) − 4A(q) at 1/q | 1 − 4q − 7q² − 15q³ − 29q⁴ − …, not sparse |
| b | (L) at α = 1, 2.5, 0.6, 1.3 + 0.8i, 0.9 − 1.1i | ≤ 2·10⁻³⁰ |
| b | the two other formulas quoted by McIntosh (for q^{−1/8}μ(q) and q^{−1/8}A(−q), with B and J), same α; q₁^{1/2} read as e^{−β/2} | ≤ 3·10⁻³¹ |
| c | Lemma P11 (i), (iii) with (ii), (ii) at u = 0.2 + 0.9i, −0.35 + 1.1i, 0.5 + 0.8i, i | ≤ 1.1·10⁻³¹ |
| d | Theorem 39 (III), (I), (II) and m + a = c(m + a)′ at these u and at 0.6i | ≤ 2·10⁻³¹ |
| e | G = N + M·G′ with the q-series vector G, at τ = 0.3 − 0.6i, −0.2 − 0.5i, 0.7 − 0.9i (N, M by Theorems 37, 38) | ≤ 2.7·10⁻²³ |
| f | Corollary H at u = 0.4 − 0.7i, 0.9 − 0.5i, 0.25 − 1.2i | ≤ 2·10⁻³¹ |
| g | h + c·h′ = 0 for the h of the remark in §2; R^{−1/8}θ(R) even | ≤ 8·10⁻³¹ |

The search of item 5 of the summary is `fit_search.py` with `fit_log.txt`: for single functions the ratio N₂/D_f varies by 9 % to 89 % over four points; of the twelve pairs only the one named there has a residual below 10⁻².

---

## 4. Open

1. **Is there a canonical Y?** Growth at the cusps or a second law (u → u + 1 mixes μ(−R) with μ(R) and A(R) with A(−R)) might single out ¼μ(−R) − A(R) or a different representative. Answered in v67: the solutions with power-series components are Ŷ + E(Z)·𝔣³θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸ with E entire and Z = 𝔣^{−24} (Theorem 53), and Ŷ = R^{−1/8}𝔪(−R) is the one for which the free component of the solution grows slowest at R = −1 (Theorem 54).
2. **Proofs of S1, S2** (v57). With Y explicit, S2 is an identity between Theorem 38 at the two points (a, c₀) = (½, −τ/2), (½ + τ, −τ/2) and the functions μ, A; (L) is the only transcendental input that should be needed. Taken up in v59: S1 and S2 follow from Theorem 38, the three formulas quoted by McIntosh and five identities between power series in one variable, which are verified to order 600 and not proved; the formula N = G(R) − M·G(R̃) of item 3 of the summary becomes Theorem 41 there, under the same condition. v64 proves the last of the five identities; S2 in the form of this addendum (G = ½𝔱V₋ + ½WV₊) is Theorem 48 there, given the literature formulas named there. v65 proves the solution G without the literature (Theorem 50).
3. **(L) without the literature.** A proof from Zwegers' transformation of the Appell–Lerch sum at the quarter-period, in the style of v51. Done in part in v66 (Theorem 51): Theorem 39 (III) is proved there without (L), for Ŷ(u) = R^{−1/8}·𝔪(−R), 𝔪(q) = m(1, q, −1). Parts (I), (II) still rest on (L).
4. **ψ₁\*** (v57 §5 item 3), now with explicit other sides of u, v.
5. **Above the axis** (v57 §5 item 4): whether r^{1/6}μ₊ is related to the second-order function B (the partner of μ in the first of the three formulas quoted by McIntosh, q^{−1/8}μ(q) = √(8π/α)·q₁^{1/2}B(q₁) + √(2α/π)·J(α/2), J(α) = ∫₀^∞ e^{−αx²}/cosh(αx)dx; as read, and checked here, §3 line b).

---

## 5. Scripts (`psi_star/v58/`)

- `y2_identify.py [a b c d e f g]`: all checks of §3. 15 seconds. Uses `../v57/w1_twist.py` (g₂, the period integral, t, s₀, V₊, V₋ and N, M by the formulas of v55, v56).
- `fit_search.py`: the search of item 5 of the summary (single functions; μ(−R) with one eta quotient). 3 seconds. Output in `fit_log.txt`.
- `run_log.txt`: the complete output of `y2_identify.py`. `README.md`: requirements.
