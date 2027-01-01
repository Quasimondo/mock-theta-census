# L33 item 4: Vignéras, and a weight-2 indefinite theta series (signature (1,1), linear factor)

Fork of the research session (Claude Opus 5.5), 1 Jan 2027. Statements were read from page images in `img/`. Downloads are in `dl/` (all open). My own check is in `chk/vig_kernel.py`.

## (i) Vignéras's theorem

**The LNM version:** M.-F. Vignéras, *Séries thêta des formes quadratiques indéfinies*, in: Modular Functions of One Variable VI (Bonn 1976), Lecture Notes in Math. 627 (1977), 227–239, DOI 10.1007/BFb0065303. **Paywalled, not obtained.**

**Obtained and read in full (open, Numdam):** M.-F. Vignéras, *Séries thêta des formes quadratiques indéfinies*, Séminaire Delange–Pisot–Poitou (Théorie des nombres) 17 (1975/76), no. 1, exp. no. 20, 3 pp. (dated 1 March 1976, "Texte reçu le 6 décembre 1976"). URL http://www.numdam.org/item?id=SDPP_1975-1976__17_1_A18_0; zbMATH 0363.10016 (the LNM paper is 0363.10017). File `dl/SDPP_vigneras.pdf`, pp. 20-01 to 20-03, read from the 150 dpi images, with formula (1) again at 300 dpi.

Its reference [1] is the LNM paper, announced as "Lecture Note Anvers n° 5 (à paraître)". The note says "Le théorème admet une démonstration élémentaire [1]" and then gives a second proof via the Weil representation.

What is printed, p. 20-01 to 20-02, verbatim up to typography:
- **Setting:** L ⊂ ℝⁿ is a lattice, q : L → ℤ an integral quadratic form, with "triplet (n/2, N, (Δ/·))" (N the level, Δ the discriminant).
- **Modular of weight k/2:** "f : H → ℂ est dite modulaire, de poids k/2 (k ∈ ℕ), de niveau N, de caractère (Δ/·) si
  - (a) pour tout γ = (a b; c d) ∈ SL₂(ℤ), c ≡ 0 (mod N), f((aτ+b)/(cτ+d)) = (Δ/d) v(γ)(cτ+d)^{k/2} f(τ), où v(γ) = 1 si k est pair, v(γ) = (c/d)(−4/d)^{−n/2} si k est impair;
  - (b) la limite de f((aτ+b)/(cτ+d))(cτ+d)^{−n/2} est finie quand τ tend vers l'infini, pour tout (a b; c d) ∈ SL₂(ℤ).
  
  Remarquer que f n'est pas supposée holomorphe."
- **The class P_λ:** "On note P_λ l'ensemble des fonctions p : ℝⁿ → ℂ vérifiant
  - 1° f(X) = p(X) exp(−2πq(X)), D(X)f(X), R(X)f(X) appartiennent à L²(ℝⁿ) ∩ L¹(ℝⁿ) pour tout polynôme de dérivation D(X) et tout polynôme R(X) de degrés inférieurs ou égaux à 2;
  - 2° p(X) est solution de l'équation différentielle **(E − λ) p(X) = (Δ/4π) p(X)**, où E = Σ_{i=1}^n x_i ∂/∂x_i est l'opérateur d'Euler et Δ = Σ_{i=1}^a ∂²/∂x_i² − Σ_{i=a+1}^n ∂²/∂x_i² est le laplacien de q(X), et où (x₁ … x_n) sont les composantes de X sur une base de ℝⁿ telle que q(X) = ½[Σ_{i=1}^a x_i² − Σ_{i=a+1}^n x_i²]."
- **THÉORÈME.** "Soit q(X) : L → ℤ une forme quadratique entière sur un réseau L ⊂ ℝⁿ de triplet (n/2, N, (Δ/·)); pour tout p(X) ∈ P_λ, les séries thêta
  - (1) θ(τ) = Σ_{X∈L} v^{−λ/2} p(X√v) exp(2iπτq(X)), τ = u + iv, v > 0,
  
  sont des formes modulaires (non holomorphes) de poids **λ + (n/2)**, de niveau N, de caractère (Δ/·)."
- **Inversion, p. 20-02 (in the proof, not in the statement):** with F(X, τ) = v^{−k/4} r(σ_τ)f(X), the theorem is "une conséquence de (2) F̂(X, τ) = (−i)^{(q−p)/2} τ^{−k/2} F(X, −1/τ), k = λ + (p/2)". Here (p, q) is evidently the signature and F̂ the Fourier transform. The equation is recovered as (6) (Δ − 8π²q(X)) f(X) = −2πk f(X) and (7) (E − λ)P(X) = (Δ/4π)P(X) (p. 20-03).
- **What the note does not give:** the transformation under τ → −1/τ for the full theta series with its Gauss-sum factor, characteristics, glue vectors and elliptic variables. It treats only the scalar series over L of level N.

**Restatements with characteristics (open, read from images):**
- **Alexandrov–Banerjee–Manschot–Pioline**, *Indefinite theta series and generalized error functions*, arXiv:1606.05495v3, **§2.1, Theorem 2.1 (p. 5)**, conditions (i), (ii) and eq. (2.3). This is the most usable general form.
  - Vector-valued, with glue vector μ ∈ Λ*/Λ and characteristics b, c; (2.1) is ϑ_μ[Φ, λ](τ, b, c) = τ₂^{−λ/2} Σ_{k∈Λ+μ+½p} (−1)^{B(k,p)} Φ(√(2τ₂)(k+b)) q^{−½Q(k+b)} e(B(c, k+½b)).
  - Condition (2.3): [B⁻¹(∂_x, ∂_x) + 2πx∂_x]Φ(x) = 2πλΦ(x).
  - Conclusion: "transforms as a vector-valued Jacobi form of weight λ + n/2", with the explicit (2.4): ϑ_μ[Φ, λ](−1/τ, c, −b) = (−iτ)^{λ+n/2}/√|Λ*/Λ| · e((Q(p)+λ+n₊)/4) Σ_ν e(B(μ, ν)) ϑ_ν[Φ, λ](τ, b, c), plus the T-transformation.
  - Note their "unusual sign convention" (q^{−½Q}).
  - Also useful: (2.6) (p. 6), the raising and lowering operators on ϑ[Φ, λ], which change the weight by ±2; Theorem 2.6 (pp. 6–7), Zwegers's signature (1, n−1) completion via E₁ = Erf(u√π), weight n/2, with shadow (2.11).
- **Westerholt-Raum**, *Indefinite theta series on cones*, arXiv:1608.08874v2, **Theorem 1.1 "(cf. Vignéras [Vig77])" (p. 7)**.
  - Hypotheses: h·exp(−2πq) is Schwartz, and (1.6) Δh/4π = (E − k₀)h.
  - Conclusion: θ_L(h; τ, z) = y^{−k₀/2} Σ_{l∈L^∨} e_l h(√y(l + v/y)) exp(2πi(q(l)τ + ⟨z, l⟩)) is "a real-analytic Jacobi form of weight k₀ + (d⁺+d⁻)/2, index L, and type ρ_L".
  - Preceded by "Vignéras proved a stronger version of the following theorem".
- C. Roehrig, arXiv:2009.08230v2: the Siegel (genus n) generalization; Remark 2.5 reviews Vignéras's genus-1 construction. Located with pdftotext only, not read on images.

## (ii) A weight-2 statement for signature (1,1) with a linear factor

**No printed theorem was found that states exactly "binary indefinite form, linear factor, Erf-completion, weight 2".** I searched:
- ABMP and Westerholt-Raum (above);
- Zwegers's thesis Ch. 2 (weight 1 only);
- Mertens 1404.5491: Theorem 5.4 writes Λ_{s,t} as "an indefinite theta function with some polynomial factor" (p. 18 of the text), but proves modularity by holomorphic projection, not Vignéras;
- Bringmann–Kane 1305.0112 (holomorphic projection);
- Williams 1711.10519 (holomorphic projection of a Jacobi Eisenstein series);
- Bringmann–Rolen–Zwegers 1506.07833;
- Chen–Garvan 2010.14315 (no Vignéras);
- arXiv queries for "indefinite theta" together with class number, Hurwitz or weight 2.

Two citable routes, each fully in print:

**Route A: Vignéras's theorem directly, with λ = 1 and n = 2 (weight 2).** My check (`chk/vig_kernel.py`, sympy, exact) uses Vignéras's normalization q = Q = 15y² − x², X = (y, x), B(r, s) = 30r₁s₁ − 2r₂s₂, Δ = (1/30)∂_y² − (1/2)∂_x², and E(z) = Erf(√π z) (Zwegers's E).
- p₀ = E(B(c₁, X)/√(−Q(c₁))), c₁ = (0, 1), satisfies (E − 0)p₀ = Δp₀/4π exactly. This is Zwegers's weight-1 kernel in Vignéras's sign convention.
- **B(w, X)·p₀ alone does not satisfy** the equation with λ = 1 (w = (4, 15), B(c₁, w) = −30). The residual is (30/π)e^{−4πx²}.
- **p = B(w, X)·p₀ + (15/π)·exp(−πB(c₁, X)²/(−Q(c₁))) does satisfy** (E − 1)p = Δp/4π exactly. The Gaussian's coefficient is 15/π = −B(c₁, w)/(2π) here.
- For c₂ = (1, 4), B(c₂, w) = 0, so no Gaussian term is needed there. This matches the Lean files: the correction series of c₂ vanishes (`n72_vCorr2`), and that of c₁ carries the factor 15 (`n72_vCorr1`).
- So the Lean N̂ should be, up to normalization, the Vignéras series of weight 1 + 2/2 = 2 for this p. I did not check that identification term by term against `thetaHatLin`.
- Condition 1° (decay) for the difference of the c₁ and c₂ kernels follows as in Zwegers's Lemma 2.5 (p. 27) and ABMP's proof of Theorem 2.6 (p. 7).
- The character (−1)^y and the level need the version with characteristics: ABMP Theorem 2.1 (c = b-type characteristic), or the LNM paper (not obtained). The SDPP note alone has no characteristics.

**Route B: Zwegers's ϑ in the elliptic variable, then the first Taylor coefficient.** From Zwegers, *Mock theta functions* (thesis, arXiv:0807.4834v1), read from the images:
- **Definition 2.1 (printed p. 26–27):** ϑ^{c₁,c₂}_{a,b}(τ) = Σ_{ν∈a+ℤʳ} ρ(ν; τ)e^{2πiQ(ν)τ+2πiB(ν,b)}, where ρ = ρ^{c₁} − ρ^{c₂}, and ρ^c(ν; τ) = E(B(c, ν)√y/√(−Q(c))) for c ∈ C_Q. The z-version is ϑ(z; τ) = Σ ρ(n+a; τ)e^{2πiQ(n)τ+2πiB(n,z)}, with z = aτ + b.
- **Proposition 2.7 (printed p. 32):** (2) elliptic, (3) ϑ(−z; τ) = −ϑ(z; τ), and (7) ϑ(z/τ; −1/τ) = i/√(−det A) · (−iτ)^{r/2} Σ_{p∈A⁻¹ℤʳ/ℤʳ} e^{2πiQ(z+pτ)/τ}ϑ(z + pτ; τ).
- **Corollary 2.9 (printed p. 42),** the same for ϑ_{a,b}.

Here Q has type (r−1, 1) with Q(c) < 0 on the cone. In our case r = 2, Q(c₁) = Q(c₂) = −1, and B(c₁, c₂) = −8 < 0, so both vectors lie in the same component C_Q. Since both are in C_Q (not cusps), ϑ is real-analytic in z everywhere (R(c) = ℝʳ). (1/2πi)∂_z at a torsion point gives the linear factor B(n, w) together with the derivative of the E-terms, which is the Gaussian correction of Route A. It is modular of weight 1 + 1 = 2, because the factor e^{2πiQ(z)/τ} is quadratic in z.

This "D_{z,0} of a Jacobi form" step is used, for example, by Bringmann–Rolen–Zwegers, arXiv:1506.07833v3, Proposition 3.4 and the proof of Theorem 3.3 (p. 10; read on pp. 9–10 via the extracted text, not from images), where they note "this follows from general facts concerning differential operators acting on Jacobi forms". The same pages are also where their weight-2 statement, Theorem 3.3 (p. 9), sits; it concerns an Appell-function case, not a binary indefinite theta.

**Recommendation for the draft:** cite Vignéras (the LNM paper, with the SDPP note as the open summary of the statement) together with ABMP Theorem 2.1 for the version with characteristics. Give the kernel p explicitly and verify the differential equation in one line, as above. Optionally mention Route B (Zwegers Prop. 2.7 with the z-derivative) as the equivalent construction.

Side note, outside item 4: Chen–Garvan, arXiv:2010.14315 (Adv. Math. 398 (2022)), Theorems 2.1–2.3, pp. 6–7, give mod-4 statements for H(n), n ≡ 3 (mod 4) squarefree, citing Pizer (J. Number Theory) [37], Propositions 3 and 4. They may serve item 3(b). Seen in the text only, not on images.
