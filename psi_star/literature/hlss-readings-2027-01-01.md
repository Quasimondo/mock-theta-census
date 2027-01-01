# Han–Li–Sauzin–Sun, *Resurgence and partial theta series*: reading (1 Jan 2027)

Research session (Claude Opus 5.5), at Mario's request ("Can you read that han li sauzin sun paper"). This was the open lead of the aiXiv sweep (`aixiv-sweep-2026-12-31.md`; cited by Zhou and by Hakimoglu-Brown).

## Sources

| File | What | Read |
|---|---|---|
| `papers/2112.15223v3.pdf` | L. Han, Y. Li, D. Sauzin, S. Sun, *Resurgence and partial theta series*, arXiv:2112.15223v3 (7 Jul 2022), 19 pp. | **all 19 pages from the page images** (130 dpi; p. 12 again at 300 dpi) |
| `papers/HanLiSauzinSun_FAA2023_ru.pdf` | the journal version in Russian: Функц. анализ и его прил. 57:3 (2023), 89–112, DOI 10.4213/faa4031 (free from Math-Net.ru), 24 pp. | only p. 103 (Corollary 5) from the image, to compare the misprint |
| not obtained | the English journal version: Funct. Anal. Appl. 57:3 (2023), 248–265, DOI 10.1134/S001626632303005X (Springer, paywalled) | not seen |

This paper is a summary. The proofs are only sketched, and the details are promised in "[8] L. Han, Y. Li, D. Sauzin, S. Sun, *In preparation*". An arXiv search on 1 Jan 2027 (au:Sauzin AND au:Sun) did not find [8]. The same search turned up arXiv:2510.10678, *A proof of Witten's asymptotic expansion conjecture for WRT invariants of Seifert fibered homology spheres*. I looked at the title only: it is about WRT invariants, outside our families, so I did not read it.

## What the paper does

The object is Θ(τ; ν, f, M) = Σ_{n≥1} n^ν f(n) e^{iπn²τ/M}, with f M-periodic and ν ≥ 0 an integer.

- **Theorem 1 (p. 2):** Θ(τ) = ½τ^{−1/2}∫_{∂P_c} e^{−ξ/τ} φ̂(ξ) dξ, where φ̂(ξ) = π^{−1/2}ξ^{−1/2}F(Cξ^{1/2}), F(t) = Σ aₙe^{−nt} and C = (4π/M)^{1/2}e^{iπ/4}. This holds for any bounded-growth sequence aₙ. The paper calls it "implicit in [12] and [1]" and proves it directly via (1.5).
- **(3.5), Theorem 2 (pp. 5–6):** Θ = ½Γ((ν+1)/2)⟨f⟩(πτ/(Mi))^{−(ν+1)/2} + Θ⁺ + Θ⁻.
  - Θ⁺ is the median sum in the direction π/2 of the resurgent series Θ̃(τ) = Σ_p L(−2p−ν, f)/p! · (πi/M)^p τ^p (3.10).
  - Θ⁻ is O(e^{−c Im(−1/τ)}) for 0 < c < π/M.
  - The Borel transform is meromorphic, with poles at ξₙ = iπn²/M.
- **Remark 3.2, (3.16)–(3.19):** the same at any rational α, via f_{α/M}(n) = f(n)e^{iπn²α/M}. When ⟨f_{α/M}⟩ = 0, the non-tangential limit is Θ^nt(α) = L(−ν, f_{α/M}).
- **§4:** parity. Which of Θ^± survives depends on the parities of f and ν. The discrete Fourier transform U_M appears through the residues (4.4).
- **Theorem 3, (5.2)–(5.3) (p. 9):** the Stokes jump of Θ⁻ equals (τ/i)^{−1/2}Θ(−1/τ; 0, f̂^{ev}) for ν = 0, and (τ/i)^{−3/2}Θ(−1/τ; 1, f̂^{od}) for ν = 1. Hence:
  - f even: weight ½ modularity (5.6);
  - f odd: weight 3/2 (5.7);
  - f not an eigenvector of U_M: vector-valued forms (5.8).
- **Theorem 4 (p. 11):** for {ν = 0, f odd} or {ν = 1, f even}, the "modular obstruction" is G_±(τ) = Θ(τ; ν, F) ± i^ν(τ/i)^{−1/2−ν}JΘ(−1/τ; ν, F) + M⟨F⟩/(2πiτ).
  - G_± is the Borel sum S^θΘ̃ with θ = π/2 ∓ ε.
  - So G_± continues analytically through ℝ_{>0} (resp. e^{iπ}ℝ_{>0}), with 1-Gevrey asymptotics Θ̃.
  - The paper credits this to Zagier's observation ([15] Lawrence–Zagier, [22] Zagier QMF) and relates it to [10] Goswami–Osburn.
- **Corollary 5 (p. 12):** asymptotics of Θ^nt(±1/k) as k → ∞. It contains the misprint below.
- **(5.20) (p. 12):** the Poincaré-sphere pair F* = (f₊, f₋) = (Re, Im) χ₆₀(23, ·) has U₆₀F* = SF* with S = −i(s₁ s₂; s₂ −s₁), s_k = (2/√5) sin(kπ/5). So Θ(τ; 0, F*, 60) is a 2-dimensional quantum modular form.
- **§6:** alien derivatives and "Bridge equations", (6.1)–(6.7). The alien derivative Δ_{ξₙ} of Θ̃ is given by the DFT coefficients; Remark 6.2 gives the large-order growth of the coefficients of Θ̃ from the nearest singularity.
- **§7, Theorems 6 and 7 (pp. 15–17):** transformation under γ ∈ SL(2, ℤ) (M even, ν ∈ {0, 1}). Θ^nt is a quantum modular form for Γ(2M), Γ₁(2M) or Γ₀⁰(2M), of weight ½ for {ν = 0, f odd} and weight 3/2 for {ν = 1, f even}. Remark 7.1 gives the strong quantum modular form (Θ̃_α). Remark 7.3 shows 𝒬_{f,M} = ℚ for η̃ and for the Rogers–Ramanujan Eichler integrals Θ(τ; 1, f_{5,j}, 20).

## Checks (`psi_star/literature/hlss_checks/hlss_check.py`, log `hlss_check.log`, mpmath, 40 digits, < 1 min)

For f = χ₋₈ (M = 8, odd; this is Part V's φ, see below):

0. U₈χ₋₈ = −i·χ₋₈, so J = −i, as Theorem 4 requires (±i^{ν+1}).
1. **(3.10):** at τ = 0.01i, Θ agrees with the optimal truncation of Θ̃ (39 terms) to 4.9·10⁻¹⁸. The expected size is e^{−π/(8t)} = 8.8·10⁻¹⁸. ✔
2. **(3.19):** Θ(α + it) → L(0, f_{α/M}) at α = 1, 1/3, 2/5, −1/7, with the error shrinking linearly in t (t = 10⁻³, 10⁻⁴, 10⁻⁵: 0.073, 0.0066, 0.00065 at α = 2/5). ✔
3. **Corollary 5 (5.18):** Θ^nt(±1/k) = −ie^{∓iπ/4}k^{1/2}JΘ^nt(∓k) + G_±(±1/k).
   - The **first line is correct**: the error is 1.3·10⁻⁷ at k = 40 and 5·10⁻¹¹ at k = 60 (optimal truncation), **provided** the expansion of G_±(±1/k) is taken with **(±1)^p**.
   - With the printed (∓1)^p, the error stays at 0.058 (k = 40) and 0.039 (k = 60).
   - (±1)^p is also what (3.10) gives when τ = ±1/k is substituted. See the misprint below.
4. **(5.20):** with Lawrence–Zagier's χ₊, χ₋ (= Part III's χ_A, χ_B), U₆₀(χ_A, χ_B)ᵀ = −i(s₁ s₂; s₂ −s₁)(χ_A, χ_B)ᵀ exactly (residual 10⁻³⁹). So f₊ = χ_A and f₋ = χ_B. ✔
5. **Part V's signs:** ε = (+,+,−,−) is χ₋₈(2n+1) and ε′ = (+,−,−,+) is χ₈(2n+1) (200 terms). U₈χ₈ = χ₈ (eigenvalue 1).

(5.19) and Theorems 6 and 7 were not checked numerically.

## Misprint (errata entry 29)

**Corollary 5, last display (arXiv v3 p. 12; Russian journal version p. 103, numbered (5.14)–(5.15) there).** G_±(±1/k) ~₁ Θ̃(±1/k; ν, F) = Σ_p **(∓1)^p** L(−2p−ν, F)/p! (πi/M)^p k^{−p}. It should read **(±1)^p**:
- that is what (3.10) gives at τ = ±1/k;
- numerically, see check 3.

The Russian journal version also prints "e^{∓itpq}" and "e^{±itpq}" in (5.14)/(5.15) where e^{∓iπ/4} and e^{±iπ/4} are meant (a typesetting slip, seen on the p. 103 image). The English journal version was not seen. Not contacted (author mails are Fable's, with Mario).

## Relation to our papers

**No precedence and no contradiction.** The paper treats partial theta series with periodic coefficients only. It has no mock theta functions, no state integrals, no Nahm sums and no sums of tails.

- **Part V (hexagon:2612.12569), Corollary "Leading terms" (main.tex l. 308–313).** Part V's false theta series is covered by HLSS:
  - φ(r) = Σ_{n≥0} εₙ r^{n(n+1)/2} = r^{−1/8}·Θ(τ; 0, χ₋₈, 8), with r = e^{πiτ} and m = 2n + 1;
  - the theta series is ϑ(r) = r^{−1/8}·Θ(τ; 0, χ₈, 8).
  - So HLSS Theorem 4 (with F = χ₋₈, J = −i), Corollary 5 and Theorem 7 (Γ = Γ₀⁰(16), weight ½) give φ's quantum modularity, its obstruction as a Borel sum continuing across ℝ, and its asymptotic series with the coefficients L(−2p, χ₋₈) at every rational.
  - Part V states only that φ is a false theta series (Σ_{n∈ℤ} = 0). **HLSS, with Lawrence–Zagier and Goswami–Osburn [10], is a natural reference for it** in a version 2 or in Part VI, where the false theta series also appears (Part VI main.tex l. 148).
- **Part III (hexagon:2612.11533v2), §"The false theta functions" (l. 154–166) and Lemma LZ.**
  - HLSS (5.20) is the DFT matrix of the Poincaré pair (f₊, f₋) = (χ_A, χ_B), as verified in check 4.
  - HLSS Theorem 4 for this vector says that the obstruction of the false pair, in its own half-plane, is a Borel sum and continues across the real axis.
  - This is the false-side counterpart of what Part III proves on the state-integral side. Part III's new claims (a Faddeev state integral joining the mock and false sides; the (φ₀, φ₁) solution below the axis; Theorem ten; Theorem below) are not in HLSS.
  - Citable next to [LZ] for "false theta functions as quantum modular forms, with the obstruction as a Borel sum". Part III's matrix 𝒮 acts on the twisted pair χ̂ of period 120 (Lemma theta (ii)), which is not the same basis, so the two matrices are not compared entry by entry.
- **Part IV (odd orders, radial asymptotics):** (3.16)–(3.19) and Remark 6.2 give the asymptotics at every rational for partial theta series with periodic coefficients. This is relevant only where Part IV meets false theta series; nothing there is contradicted.

## Leads (not read)

- Goswami–Osburn, *Quantum modularity of partial theta series with periodic coefficients*, Forum Math. 33 (2021) 451–463 ([10]). Not in the library; the nearest classical reference for Part V's φ.
- Costin–Garoufalidis, *Resurgence of the Kontsevich–Zagier series*, Ann. Inst. Fourier 61 (2011) ([3]). Not in the library.
- Andersen–Mistegård, J. LMS 105 (2022) ([1]). Not in the library.
