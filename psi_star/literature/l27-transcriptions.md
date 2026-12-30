# L27: transcriptions (30 Dec 2026, research session, Claude Opus 5.5)

All formulas below were read on page images (110 dpi) and copied as printed. Where a formula is not taken literally, that is said explicitly.

## 1. Shibukawa–Tsuchimi, *A degeneration of the generalized Zwegers' μ-function according to the Ramanujan difference equation*, arXiv:2603.03693v2 (7 Apr 2026), local `papers/2603.03693v2.pdf`. Printed page = PDF page.

### Conventions (p. 1)
- τ with Im τ > 0, **q := e^{2πiτ}**, a := q^α (α ∈ ℂ).
- (x)_∞ = (x;q)_∞ := ∏_{n≥0}(1 − xqⁿ); (x)_α = (x;q)_α := (x)_∞/(ax)_∞; (a₁,…,a_r)_β = (a₁,…,a_r;q)_β := ∏_j (a_j)_β, β ∈ ℂ ∪ {∞}.
- **θ(x;q) = θ(x) := (x, q/x)_∞ = (1/(q)_∞) Σ_{n∈ℤ} (−x)ⁿ q^{n(n−1)/2}.**
- _rφ_s(a₁…a_r; b₁…b_s; q; x) := Σ_{n≥0} (a₁,…,a_r)ₙ/(b₁,…,b_s,q)ₙ · ((−1)ⁿq^{n(n−1)/2})^{s−r+1} xⁿ;
  _rψ_s(a₁…a_r; b₁…b_s; q; x) := Σ_{n∈ℤ} (a₁,…,a_r)ₙ/(b₁,…,b_s)ₙ · ((−1)ⁿq^{n(n−1)/2})^{s−r} xⁿ.
  So **₀φ₁(−; 0; q; z) = Σ_{n≥0} q^{n(n−1)} zⁿ/(q)ₙ**.
- Generalized μ-function (1.1), x, y ∉ q^ℤ: μ̂(x, y; a) := i q^{−1/8} (xy)^{α/2}(ax)_∞/((x)_∞θ(y)) · ₁ψ₂(x; 0, ax; q; q/y). (The paper says it uses the definition of [ST2].)
- Zwegers' μ as the case a = q: μ̂(x, y; q) = μ(x, y) := i q^{−1/8} √(xy)/((q)_∞θ(y)) · Σ_{n∈ℤ} (−1)ⁿyⁿq^{n(n+1)/2}/(1 − xqⁿ).
- (1.2): 𝓑_q(g)(ξ) := Σ aₙ q^{n(n−1)/2} ξⁿ for g = Σ aₙxⁿ; 𝓛_q(g)(x; λ) := Σ_{n∈ℤ} g(λqⁿ)/θ_q(λqⁿ/x) = (1/(1 − q))∫₀^{λ∞} g(t)/θ_q(t/x) d_qt, with the Jackson integral ∫₀^{λ∞} f(t) d_qt := (1 − q)Σ_{n∈ℤ} f(λqⁿ) (p. 2).

### The Ramanujan equation and its solutions (p. 3)
- (1.17): **[T_x² − T_x − qxy] f(x) = 0**, T_x f(x) := f(qx).
- Convergent solution: **f̃₀(xy) := (1/θ(xyq)) · ₀φ₁(−; 0; q; xyq²)** = lim_{a→0} g̃₀(xyq; a).
- Divergent solution: **f̃₁(x) := ₂φ₀(0, 0; −; q; xy)** = lim_{a→0} g̃₁(xyq; a).
- Printed: 'θ(xq)f̃₀(x/q) is sometimes called the Ramanujan entire function. The special cases of θ(xq)f̃₀(x/q) coincide with the series of the Rogers–Ramanujan identities: **G(q) = θ(q)f̃₀(1/q), H(q) = θ(q²)f̃₀(1)**', with G(q) := Σ q^{n²}/(q;q)ₙ = 1/(q, q⁴; q⁵)_∞, H(q) := Σ q^{n²+n}/(q;q)ₙ = 1/(q², q³; q⁵)_∞.
  - **Not to be used literally.** With the conventions above, θ(q) = θ(q²) = 0 and f̃₀ has poles at 1/q and 1. Read as limits x → 1 they give lim θ(xq)f̃₀(x/q) = **−G(q)** and lim θ(xq²)f̃₀(x) = **−H(q)/q** (θ(qx) = −x⁻¹θ(x); checked numerically at q = 0.3, `psi_star/literature/l27_checks/l27_st_G_H.py`). We have not found the convention under which the printed equalities hold. This is not entered as an erratum. What is safe is that, with u = xy, ₀φ₁(−; 0; q; uq) = Σ q^{n²}uⁿ/(q)ₙ = N(u), so G = N(1) and H = N(q).
- (1.18): f̃₀(xq^{n−1}) = f̃₀(xq⁻¹)T_{n−1}(x, q) + f̃₀(x)S_n(x, q).
- (1.19): f̃₀(q^{n−1}) = (G(q)/θ(−q))·T_{n−1}(q) + (H(q)/θ(−q²))·S_n(q). The paper says this 'equals [GIS, (3.2)]'. Taken literally, the left side has poles at n = 0, 1 (θ(1) = θ(q) = 0) while the right side is finite. So (1.19) also relies on a convention that is not visible here (perhaps y = −1 is understood). It is not a literal identity in the variables of the definition.
- (1.20)–(1.22): the q,t-Fibonacci sequences F_n(t, q) = F_{n−1}(t, q) + tq^{n−2}F_{n−2}(t, q), with S₀ = 0, S₁ = 1, T₋₁ = 1, T₀ = 0; S_n(q) := S_n(1, q), T_n(q) := T_n(1, q) (Schur); (1.22) x ↦ tq^{n−1}/y, f(tq^{n−1}/y, y) = F_n(t, q).

### The little μ-function (p. 4)
- **Definition 1.** For x, y ∉ q^ℤ: **lμ̂(x, y) := i q^{−1/8} · (1/((x, q)_∞ θ(qy))) · ₁ψ₂(x; 0, 0; q; 1/y).** Only lμ̂ is defined; there is no separate 'lμ'. By the convention of p. 1, (x, q)_∞ = (x)_∞(q)_∞.
- **Theorem 1.** (1.23) lμ̂(x, y) = i q^{−1/8} 𝓛_q ∘ 𝓑_q(f̃₁)(x, −x/y), i.e. the q-Borel transform of the divergent solution f̃₁ followed by the q-Laplace transform (1.2) along the Jackson path λ = −x/y. (1.24) lμ̂(x, y) = lim_{a→0} (xy)^{−α/2}a^{−1/2} μ̂(qx, y; a) = lim_{a→0} (xy)^{−α/2}a^{−1/2} μ̂(x, qy; a).
- Theorem 2 (1.25)–(1.32): q-difference equation (1.25) lμ̂(x, y) = lμ̂(qx, y) − xy·lμ̂(x/q, y); symmetries (1.26); a ₀ψ₂ form (1.27); a bilateral sum (1.28) iq^{−1/8}/((x, yq)_∞θ(x/yq)) Σ_{n∈ℤ}(1 − (x/y)q^{2n−1})(x)ₙ/(1/y)ₙ q^{(5/2)n(n−1)}(−x²/(y³q))ⁿ; (1.29) the limit y → 1; connection formulas (1.30), (1.31); (1.32) lμ̂(xq^{n−1}, y) = lμ̂(xq⁻¹, y)T_{n−1}(xy, q) + lμ̂(x, y)S_n(xy, q).
- M_n(x; q) := −i q^{1/8} lμ̂(x, q^{n−1}/x) = (1/((x, q)_∞θ(qⁿ/x))) · ₁ψ₂(x; 0, 0; q; xq^{1−n}). Theorem 3 (1.33)–(1.37), with (1.35) a bilateral sum and (1.37) M_n as GH × theta quotients in T_{n−1}, S_n.

### (1.38), (1.39) (p. 5)
- (1.38) **M₀(x; q)** = (1/((q/x, q)_∞θ(x))) ₀ψ₂(−; x, 0; q; x²) = **G(q)H(q)·[θ(x⁵q²; q⁵)/(θ(xq)θ(x²)) + θ(x⁵q³; q⁵)/(θ(x)θ(x²q))]**.
- (1.39) **M₁(x; q)** = (1/((q²/x, q)_∞θ(x))) ₀ψ₂(−; x/q, 0; q; x²/q) = **G(q)H(q)·[θ(x⁵q; q⁵)/(θ(x)θ(x²)) + θ(x⁵q⁴; q⁵)/(θ(xq)θ(x²q))]**.

### Theorem 4 (p. 5)
- (1.40), (1.41): Casoratians for general m, n (right sides with S_m T_{n−1} − S_n T_{m−1}).
- (1.42) (m = n + 1): lμ̂((x/c)q^{n−1}, yc)·lμ̂(xqⁿ, y) − lμ̂((x/c)qⁿ, yc)·lμ̂(xq^{n−1}, y) = (−xy)ⁿq^{n(n−1)/2 − 1/4}θ(c)θ(yc/x)/(θ(c/x)θ(yc)θ(x)θ(y)).
- (1.43) **₀φ₁(−; 0; q; xyq^{n+1})·lμ̂(xqⁿ, y) + xyqⁿ·₀φ₁(−; 0; q; xyq^{n+2})·lμ̂(xq^{n−1}, y) = i q^{−1/8}.**
- (1.44) (n = 0): lμ̂(x/(cq), yc)·lμ̂(x, y) − lμ̂(x/c, yc)·lμ̂(x/q, y) = q^{−1/4}θ(c)θ(yc/x)/(θ(c/x)θ(yc)θ(x)θ(y)).
- (1.45) **₀φ₁(−; 0; q; xyq)·lμ̂(x, y) + xy·₀φ₁(−; 0; q; xyq²)·lμ̂(x/q, y) = i q^{−1/8}.** With u = xy: ₀φ₁(−;0;q;uq) = N(u) and ₀φ₁(−;0;q;uq²) = N(uq), in the notation N(u) = Σ Q^{j²}uʲ/(Q;Q)ⱼ of S15 item 4 (Q = q).

### Corollary 1 (p. 5)
- (1.46), (1.47): the same for M_n.
- (1.48) M_n(y, q)M_{n+1}(x, q) − M_{n+1}(y, q)M_n(x, q) = (−1)ⁿxq^{n(n−1)/2}θ(xy)θ(y/x)/(θ(x)²θ(y)²).
- (1.49) **₀φ₁(−; 0; q; q^{n+1})·M_{n+1}(x; q) + qⁿ·₀φ₁(−; 0; q; q^{n+2})·M_n(x; q) = 1.**
- (1.50) M₀(y, q)M₁(x, q) − M₁(y, q)M₀(x, q) = xθ(xy)θ(y/x)/(θ(x)²θ(y)²).
- (1.51) **G(q)M₁(x; q) + H(q)M₀(x; q) = G(q)M₁(q^{1/5}; q) + H(q)M₀(q^{1/5}; q) = (η(5τ)/η(τ/5))·(1/R(q) − 1 − R(q)) = 1.** This is (1.49) at n = 0, since ₀φ₁(−;0;q;q) = G and ₀φ₁(−;0;q;q²) = H.

### Other forms asked for
- **No Appell–Lerch form, no double sum, and no continuous (Mordell-type) integral for lμ̂.** The searched text layer has no 'Appell', 'Lerch', 'double sum' or 'Mordell'. The only integral is the Jackson integral of the q-Laplace transform (1.2), p. 2. The available forms are the ₁ψ₂ of Definition 1, the ₀ψ₂ (1.27), the bilateral very-well-poised sum (1.28), (1.35), and, for M₀, M₁, theta quotients times GH (1.37)–(1.39).
- **Direction for the comparison with s(u) or M(c) (Lemma P419).** The second solution of (1.17) is determined only modulo q-periodic multiples of N. The natural test is whether Q^{1/2}s(u) + (something)·N(u) equals a constant multiple of lμ̂ at u = xy with a fixed choice of x/y. The Casoratian constant of 343, (Q;Q)_∞, against i q^{−1/8} in (1.45), suggests the normalisation −i q^{1/8}(Q;Q)_∞·lμ̂. Not tested here; this is Fable's planned test.

## 2. Lovejoy–Osburn, Lemma P420, Slater's pair, Bailey's lemma (fork J; Lovejoy Lemma 2.4 on p. 8 of Baileyindef4 also seen by the session on the image)

## L27, fork J: Lovejoy–Osburn Theorem 1.3 and Lemma P420; Slater's pair label; the weak Bailey lemma (29–30 Dec 2026)

Everything quoted below was read on page images (100–110 dpi). Checks: `psi_star/literature/l27_checks/p420.py` and `psi_star/literature/l27_checks/b2.py` (mpmath, 40 digits).

### 1. Lovejoy–Osburn, *Mock theta double sums*, arXiv:1502.00387v2 (local)

- **Definition (p. 1, (1.1)):** a Bailey pair relative to a satisfies βₙ = Σ_{k=0}^{n} α_k/((q)_{n−k}(aq)_{n+k}), base q, (a)ₙ = (a; q)ₙ. (1.2) is the inverse relation. (1.3)–(1.4) give the Bailey lemma; (1.5), p. 2, is its limit n → ∞.
- **Theorem 1.3 (p. 4), as printed:** "If (αₙ, βₙ) is a Bailey pair relative to 1 with α₀ = β₀ = 1, then (α″ₙ, β″ₙ) is a Bailey pair relative to q, where
  α″₂ₙ = (1/(1−q))·(q^{2n²}Σ_{j=0}^{n} q^{−2j²}α_{2j} − q^{2n²+2n}Σ_{j=0}^{n−1} q^{−2j²−2j}α_{2j+1})  (1.26),
  α″₂ₙ₊₁ = (1/(1−q))·(q^{2n²+2n}Σ_{j=0}^{n} q^{−2j²−2j}α_{2j+1} − q^{2n²+4n+2}Σ_{j=0}^{n} q^{−2j²}α_{2j})  (1.27),
  and β″ₙ = βₙ/(1 − q^{2n+1})  (1.28)."
  p. 3: "Theorem 1.3 is simply an application of Theorem 1.1 followed by an application of Theorem 1.2."
- **First example (p. 4):** Slater's pair relative to 1 "[16, p. 468]", α₀ = 1, αₙ = 2(−1)ⁿ (n ≥ 1), βₙ = (−1)ⁿ/(q²;q²)ₙ. Theorems 1.1 and 1.3 applied to it give the Bringmann–Kane pairs (1.6)–(1.11) of p. 2. The second of these is relative to q: α₂ₙ = (1/(1−q))(q^{2n²+2n}Σ_{j=−n}^{n−1}q^{−2j²−2j} + q^{2n²}Σ_{j=−n}^{n}q^{−2j²}) (1.9); α₂ₙ₊₁ = −(1/(1−q))(q^{2n²+4n+2}Σ_{j=−n}^{n}q^{−2j²} + q^{2n²+2n}Σ_{j=−n−1}^{n}q^{−2j²−2j}) (1.10); **βₙ = (−1)ⁿ(q;q²)ₙ/(q)_{2n+1}** (1.11). The double-sum identities themselves are Corollaries 2.2–2.4 and Theorems 1.5–1.7 (mock theta double sums, pp. 5–11).
- **Is Lemma P420 a case of Theorem 1.3? No, not directly.** Theorem 1.3 works in base q, from a pair relative to 1 to a pair relative to q, and divides by (1 − q^{2n+1}) = 1 − (base)^{2n+1}. P420 is relative to a = q² in base q², and its pole 1 − q^{2n+1} = 1 − q·Qⁿ (Q = q²) is a half-integer power of the base.
- **P420 is, however, a known lattice step applied to a known pair (new finding, checked):** Lovejoy, *Bailey pairs and indefinite quadratic forms* (local `papers/Baileyindef4.pdf`), **Lemma 2.4, p. 8**, quoting [18] = J. Lovejoy, *A Bailey lattice*, Proc. Amer. Math. Soc. 132 (2004) 1507–1516, p. 1510: "If (αₙ, βₙ) is a Bailey pair relative to a, then (α′ₙ, β′ₙ) is a Bailey pair relative to aq, where α′ₙ = (1 − aq^{2n+1})(aq/b)ₙ(−b)ⁿq^{n(n−1)/2}/((1 − aq)(bq)ₙ) · Σ_{r=0}^{n} (b)_r/(aq/b)_r · (−b)^{−r}q^{−r(r−1)/2}α_r (2.8) and β′ₙ = (b)ₙ/(bq)ₙ·βₙ (2.9)."
  Take base Q = q², a = 1, b = q, and the pair relative to 1: βₙ = 1/(Q;Q)ₙ, αₙ = (−1)ⁿQ^{n(3n−1)/2}(1 + Qⁿ) (n ≥ 1), α₀ = 1. The ratio (b)_r/(aQ/b)_r = (q;q²)_r/(q;q²)_r is 1, and Σ_{r≤n}(−1)^r q^{−r²}α_r = Σ_{j=0}^{2n} q^{j(j+1)/2}. **The output is exactly (1 − q) times the pair of Lemma P420**, for both β and α. Checked at q = 0.37 and q = −0.61 for n ≤ 8, errors below 10⁻⁴⁰ (`p420.py`). The input pair is Lovejoy's unit pair (3.1)–(3.2), p. 8, after one step of the ρ₁, ρ₂ → ∞ lemma, his (3.3)–(3.4), p. 8. It is also DS15's (1.2.12)–(1.2.13), p. 6, the pair behind the first Rogers–Ramanujan identity (Slater's B1, see 2.).
  So **Lemma P420 = (1/(1 − q)) × Lovejoy's Lemma 2.4 (base q², a = 1, b = q) applied to the Euler pair.** v294 can cite it and shorten its proof.
- **Lovejoy's own paper, *A Bailey lattice* (PAMS 2004):** free on ams.org, but the site returns a bot-verification page to scripts. It needs a browser (Mario). Lemma 2.4 as quoted in Baileyindef4 (image, p. 8) is citable meanwhile.
- **Is the identity (q²;q²)_∞Σ q^{2k²+2k}/((q²;q²)ₖ(1 − q^{2k+1})) = Σ(−1)ⁿq^{3n²+2n}(1 + q^{2n+1})Σ_{j≤2n}q^{j(j+1)/2} printed? Not found.**
  - Lovejoy–Osburn: their identities are mock theta double sums.
  - Lovejoy, Baileyindef4: Theorems 1.1–1.6 are multisums with k, K parameters.
  - Lovejoy II, `papers/falsebinary_draft.pdf`: Corollaries 1.5 (1.23)–(1.25), p. 5, are multisums (2k − 1 summation variables, k ≥ 2) with sgn(j) false indefinite theta series. They are not our single sum.
  - None of the three uses Lemma 2.4 with b = q in base q².
- **Note (not tested further):** S15 states that L(q) = Σ q^{2k(k+1)}(q;q²)ₖ/(q;q)_{2k+1}. In that form the terms are q^{2k²+2k}·(−1)ᵏ·β_k(BK), with β(BK) the Bringmann–Kane pair (1.11) relative to q. Their α (1.9)–(1.10) has the same partial-theta shape as P420's αₙ. The weak Bailey lemma in base q would give q^{n²+n}, not q^{2n²+2n}, so this is a structural resemblance, not a derivation.
- **Bringmann–Kane** (Trans. AMS 363 (2011) 2191–2209): their two pairs are transcribed by Lovejoy–Osburn (1.6)–(1.11), p. 2, read on the image. Their β's have no pole of our type. Their paper was not downloaded; Lovejoy–Osburn's transcription suffices for this question.

### 2. Slater's pair relative to a = q: ~~B(2), not B(3)~~ — corrected 30 Dec 2026: **B(3)** (Slater's own table read; see the end of this section)

- **Slater 1951 itself:** *A new proof of Rogers's transformations of infinite series*, Proc. London Math. Soc. (2) 53 (1951) 460–475, doi:10.1112/plms/s2-53.6.460. Bibliographic data are as printed in Lovejoy–Osburn ref. [16] and Andrews 1984 ref. [22], and confirmed by Crossref. **Not obtained:** Wiley returns 403, the paper is paywalled, and no shadow libraries are used. Her table could not be read directly.
- **Open source:** J. Mc Laughlin, A. V. Sills, P. Zimmer, *Rogers–Ramanujan–Slater type identities*, Electron. J. Combin., Dynamic Survey DS15 (2022 version). Now local as `papers/McLaughlinSillsZimmer_RRSlaterTypeIdentities_EJC_DS15_2022.pdf`.
  - **Example 1 (p. 6):** "The pair (αₙ(x,q), βₙ(x,q)), where αₙ(x,q) = (−1)ⁿxⁿqⁿ⁽³ⁿ⁻¹⁾/²(1 − xq²ⁿ)(x)ₙ/((1 − x)(q)ₙ) and βₙ(x,q) = 1/(q)ₙ, form a Bailey pair", with a proof by Jackson's ₆φ₅ sum. At x = q this is exactly αₙ = (−1)ⁿq^{n(3n+1)/2}(1 − q^{2n+1})/(1 − q), βₙ = 1/(q)ₙ, relative to q. At x = 1 it is (1.2.13), the B1 pair.
  - **Table 5 (pp. 52–54):** B1 → S18 via (PBL); B2 → S14 (PBL) and S34 (TBL); B3 → S8 only, via (S2BL). DS15 (2.5.1), (2.5.3): S14 is H(q) = Σq^{n²+n}/(q)ₙ (Rogers) and S18 is G(q). p. 54: "the same choice of parameters give rise to pairs B1 and B2, but only B1 follows directly from substituting these values into Equation (4.1) of [42]".
  - The pair above, inserted into the weak lemma with a = q, gives H(q). Checked numerically: Σqⁿ²⁺ⁿβₙ = (1/(q²;q)_∞)Σqⁿ²⁺ⁿαₙ = H(q) = 1/((q²;q⁵)_∞(q³;q⁵)_∞) at q = 0.43, 25 digits (`b2.py`). The Bailey pair relation is checked for n ≤ 9.
  - **Conclusion:** the pair is **Slater's B(2)** (the a = q companion of B(1)). B(3) is a different pair, used only for S8. This is an inference from DS15's table plus the numerical identification, not read in Slater's own table. Cite it as "Slater's B(2) [Slater 1951]; see Mc Laughlin–Sills–Zimmer, DS15, Example 1 with x = q and Table 5", or simply as DS15 Example 1.
  - **CORRECTION (30 Dec 2026): wrong.** Slater 1951 was supplied by Mario (`papers/Slater_NewProofRogersTransformations_PLMS1951.pdf`).
    - Her convention (p. 462): βₙ = Σα_r/((x)_{n+r}(q)_{n−r}), so x = q² means relative to a = q.
    - Group B, p. 468: **B(3) = (βₙ = 1/(q)ₙ, α_r = (−1)^r q^{(3r²+r)/2}(1 − q^{2r+1})/(1 − q), x = q²)** is our pair. B(2) = (qⁿ/(q)ₙ, (−1)^r q^{3r²/2}(q^{3r/2} + q^{−3r/2}), x = q) is relative to a = 1 and also gives H(q); that is what misled the inference.
    - All four B rows were checked exactly (`l27_checks/slater_B.py`). Details: the correction under L27 in `docs/literature-requests.md`.

### 3. The weak Bailey lemma Σaⁿqⁿ²βₙ = (1/(aq)_∞)Σaⁿqⁿ²αₙ

- **Andrews, *Multiple series Rogers–Ramanujan type identities*, Pacific J. Math. 114 (1984) 267–283** (open access at msp.org; now local as `papers/Andrews_MultipleSeriesRR_PJM1984.pdf`):
  - **Theorem 2, (3.1), p. 273**, case k = 1: (1/(aq)_∞)Σ_{n≥0} q^{kn²}a^{kn}αₙ = Σ … a^{n₁+…+n_k}q^{n₁²+…+n_k²}β_{n₁}/((q)_{n_k−n_{k−1}}⋯(q)_{n₂−n₁}). For k = 1 this is exactly the statement. Its proof lets N and all b_i, c_i tend to ∞ in Theorem 1.
  - p. 270 gives Bailey's lemma (2.3)–(2.4), "the assertion by Bailey in [13; §4]".
- **Also citable:**
  - DS15, **Corollary 2 (1.2.8), p. 5**: Σxⁿqⁿ²βₙ(x,q) = (1/(xq)_∞)Σx^r q^{r²}α_r(x,q), obtained from (1.2.7) (= Andrews CBMS [8, pp. 25–27, Theorem 3.3]) with n, ρ₁, ρ₂ → ∞.
  - Lovejoy, Baileyindef4 (3.3)–(3.4), p. 8: the pair form, ρ₁, ρ₂ → ∞ in Lemma 2.1.
- **Bailey's paper:** W. N. Bailey, *Identities of the Rogers–Ramanujan type*, Proc. London Math. Soc. (2) 50 (1949), 1–10, as printed in Andrews 1984 ref. [13], p. 282 (image). Crossref (doi:10.1112/plms/s2-50.1.1) dates the issue 1948. Both years occur; "(2) 50 (1949) 1–10" is the usual citation. The lemma is in its §4 (Andrews, p. 270).

### New local PDFs
- `papers/Andrews_MultipleSeriesRR_PJM1984.pdf` (MSP, open access)
- `papers/McLaughlinSillsZimmer_RRSlaterTypeIdentities_EJC_DS15_2022.pdf` (EJC, open access)

### Not obtained
- Slater 1951: Wiley paywall (403).
- Lovejoy, *A Bailey lattice*, PAMS 2004: open on ams.org but behind a bot-verification page; needs a browser.
