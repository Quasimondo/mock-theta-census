# Stress test, round 16a: k = 1, the member y = q, what rounds 13–15 skipped (v89–v92, v98, v102)

6 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v16a.md`. This session also ran rounds 13–15 and wrote the brief.

Scripts: `psi_star/stress16a/` (README, complete output in `run_log.txt`). Own code: nothing from `psi_star/v85` … `v102`. Reused own code: `stress15d/m15.py` (the chains of v101 §1) and `stress13d/lp.py` (Gaussian binomials).

**Done:** Priority 1 and Priority 2 in full; from Priority 3, Corollary 5 (a).
**Not done:** Corollary 5 (b) (the L-values as lattice sums) and the comparison with Lewis–Zagier.

## Summary

**Nothing is violated, and the readings found no gap.** Two of my own controls were wrong at first; both are corrected below and say nothing against the addenda.

**Theorem 90 (v89): holds.** Three bases B (one with |B| = 0.72), four directions μ: close to B (μ = B(1 + 10⁻³)), close to the point of order two −1, |μ| ≈ 7.6, and generic.
- (a), by a second method: the Laurent coefficients of f^E_μ at E = −1 come from a circle |1 + E| = 10⁻² (trapezoid rule). On that circle K is the defining sum with every θ₁ a product, and there is no E-derivative.
  - The residue equals R_μ to 2·10⁻³⁰.
  - The constant term equals K₁ − c₁R_μ to 5·10⁻²⁸.
  - L₋₁R_μ = 0 to 7·10⁻³⁰.
- (b): L₋₁𝒢̃_μ = 1 and L₋₁𝒰_μ = 1.
  - With z∂_z and μ∂_μ by numerical differentiation (22 digits): to 2·10⁻¹⁵.
  - With both derivatives from the sums (30 digits): to 10⁻²⁴.
  - Control: 𝒰_μ without the term λ(−μz)R_μ fails by at least 0.69.
  - My first control was +½ → −½. It is not a control: it adds R_μ, and L₋₁R_μ = 0. Remark 2 of Theorem 91 says exactly this.
- (c): 𝒢̃_μ = 𝒢̃_{1/μ} to 1.4·10⁻²⁰, and the difference law with S_B to 1.2·10⁻²⁰ (22 digits).
  - On the spiral, at z₀(1 + δ) with δ = 10⁻⁶, 10⁻⁹, 10⁻¹² (six cases): 𝒢̃_μ stays bounded and converges. Its values at δ = 10⁻⁶ and 10⁻⁹ differ by 10⁻⁷ … 2·10⁻⁶, which is O(δ).
    - At δ = 10⁻¹² the double poles of z∂_zR and μ∂_μR cancel over 24 digits. So the last step (≤ 2.4·10⁻⁷) is limited by precision.
    - Meanwhile δ·𝒰_μ converges, to 10⁻⁹ relative, to a nonzero residue of modulus 0.4 … 8.7.
  - On the lattice z = −B²: δ·𝒢̃_μ converges to 4·10⁻⁹ relative, so the pole is simple.
  - Here only the derivatives from the sums can be used. The step of numerical differentiation is larger than the distance to the pole.
- (d): the closed form of μ∂_μR_μ holds to 10⁻²⁸ (derivative from the sums) and 10⁻²⁰ (numerical derivative). The relation between 𝒰_μ and 𝒢̃_μ holds to 4·10⁻³¹.

**Theorem 91 (v89): holds, in every direction tested, and the wrong pairing fails.**
- Setup: four x below the axis, two α and two a, so 16 cases per statement.
  - x = 1 − 0.15i, near the axis: |Q| = |P²| = 0.4.
  - x = 2.5 − 0.4i: |P²| = 0.68.
  - x = −0.8 − 0.3i: the admissible line is only 5° from the real axis.
- Method:
  - I and J₀ by quadrature on a line through i/(2b), at half the admissible angle.
  - The heights of s₋₁, s₀ and of the zeros of Φ_b are printed for each x.
  - ℬ₀′(½) by differentiating under the integral, including the dependence of w̃ on c₀.
- Lemma P63, ℬ₀(½) = 0: to 5·10⁻²¹ of the size of the integrals. This also checks my integrals.
- (a) R^Q_μ = x·L_h[R^P_ν]: 10⁻²⁰ … 1.2·10⁻¹⁶.
- (b) for 𝒰 and 𝒢̃: 10⁻²⁰ … 2·10⁻¹⁵. The worst values are at x = 0.3 − 0.6i, where |P²| = 2·10⁻⁴ and the dual functions are evaluated at |w| ≈ 10⁸.
- (c) L_h[n^P] = J_{P²}n^Q/(x²J_Q): to 3·10⁻²⁰. The law of 𝒢^∘ with the constant i/(2πxJ_Q): to 2·10⁻¹⁵.
- **Wrong pairing ν = e^{−2πiα/x}:**
  - (a) fails by a relative 0.16 to 79;
  - (b) for 𝒰 fails by 0.26 to 150;
  - (b) for 𝒢̃ still holds (to 10⁻¹⁷), as Remark 1 of v89 §3 says: 𝒢̃ is even in the direction.
  - v89 quotes 0.08 to 0.7 for 𝒰 at its points. The order of magnitude depends on the point; both are failures by order 1.
- Two steps of the proof, separately, at four x and three β, to 3·10⁻³⁰:
  - the Jacobi step λ_P(e^{2πiβ/x}) = xλ_Q(e^{2πiβ}) − β + ½ − x/2;
  - the E₂ law S_Q(μ) − S_{P²}(ν)/x² = i/(2πx).

**Theorem 93 (v91): holds at two points.** The points are (x, c₀, a) = (0.3 − 0.6i, 0.2, 0.13 + 0.05i), with κ̂ = ½, and (1 − 0.15i, −0.3 + 0.1i, −0.31 − 0.08i), with κ̂ = −⅙, near the edge κ̂ > −½.
- D = f_μ − Φ_y[g_ν] = 0 at three α: to 8·10⁻²⁰ relative. This is Theorem 89 itself.
- The residues at α = 0, from a circle |α| = 10⁻³, against the two formulas of Theorem 93:
  - f_μ: to 1.2·10⁻²⁰;
  - Φ_y[g_ν]: to 7·10⁻²¹.
  - The residue of D vanishes (1.5·10⁻²⁰ of the residue of f).
- 𝒦_y[n_P] = κ_y·n_Q with κ_y = (w̃P;P²)∞/(x(−E;Q)∞): to 2·10⁻²⁰. Control: (E;Q)∞ in place of (−E;Q)∞ fails by 1.2 and 1.9.
- The hypotheses of Lemma P67 for D:
  - L_E Φ_y[g] = 1 to 3·10⁻²¹;
  - D(α + 1) − D(α) and D(α + x) − D(α) are at the level of D itself (10⁻²¹).

**Theorems 95, 96 and Lemma P69 (v92): hold exactly.** The round 15a check of v92 had left Theorem 95 (v) and Lemma P69 unchecked.
- 𝔐 and 𝔇 from their definitions.
- Theorem 95 (i): to Q¹⁰⁰.
  - The bracket for n must be carried to Q^{100 + n(n+1)}. I checked separately that each bracket is O(Q^{(n+1)²}).
- Theorem 95 (ii)–(v): to Q³⁰⁰, including Σw_m = 1, 𝔇 and C(1) = −½(𝔐 + 𝔇).
  - Controls fail: Φ_m in place of Φ_{m−1}; H_A in place of H_{A−1}.
- Theorem 96 (a)–(d) coefficientwise in x, to Q³⁰⁰:
  - c_{−k} = c_k for |k| ≤ 300; c₀ = 𝔇; Σc_k = 𝔐;
  - the functional equation for |k| ≤ 25;
  - F̃_k = f_k and F̃_k = −f_{−k−1};
  - the first-order relation of F̃;
  - F̃(Qⁱ) = (−1)ⁱQ^{i(i−1)/2}(Q)∞²H_{i−1} for i = 1 … 6;
  - 𝔐 = (Q)∞⁻²Σ(2k + 1)f_k.
- Lemma P69:
  - symbolically (sympy): involutions; the action on (X, Y); 3X² − 5Y² preserved; n′ + ν′ − (n + ν) = 0, resp. −10n + 6ν − 2, which is even;
  - on all lattice points |n|, |ν| ≤ 60: the exponent of Q is preserved; the fixed points are exactly X = ∓Y; the sign of Y is kept on 5Y² > 3X²; the open cone goes to its complement.
- Pitfall: in my first run, (iii) and Theorem 96 (b)–(d) failed in the last coefficients. The cause was the one listed in brief §3: series multiplied by Q^{−j(j+1)/2} or Q^{−i(k+1)} had been truncated at the final order. After carrying the extra precision, all hold.

**Theorem 107 (v98): holds through s⁸ at ζ = 1, −1, i for k = −1, 0, 1, 2.**
- u_k comes from the double sums of Theorem 94 (b), at Q = ζe^{−s} on the radius, at 60 + π²/(6N²s ln 10) digits. The heights are s = σ/N² with σ = 0.04 … 0.005, and N is the order of ζ.
- The comparison is with the formal power series of 𝒢(−q^{−k}; q) at q = ζ⁻¹e^{s}, as exact power series in s.
- The test: for K = 0 … 7, |E_K(s)/(a_{K+1}s^{K+1}) − 1| falls linearly in s.
  - The quotient over the last halving of s is 2.05 … 2.19 in all 12 cases.
  - So the expansion is confirmed to eight orders, not just the five the brief asked for.
- Control: the series of 𝒢(−q^{+k}; q) fails by 10 … 10⁶ for k ≠ 0. At k = 0 it is the same series, so the control is empty there.
- I did not use the residues r_m(s) of round 14b. The direct comparison of the expansion was enough.

**Theorem 110 (b), (c) (v102): holds at three Q.**
- (b), for every pair (c, m) with c ≤ 12: the two identities are each an alternating sum of lattice values against a contour integral L[·] on |t| = |Q|^{1/2}, with 256 nodes.
  - The F₁ type holds to 3·10⁻²⁹ relative, the F₃ type to 8·10⁻²⁹.
  - The alternating sums cancel strongly: their terms reach 10⁸ for c = 12. I raised the working precision until two passes agreed to 10⁻³⁶.
- (c): the full sums R_{k,ℓ} and R^{(3)}_{k,ℓ}, k = 2 (ℓ = 1, 2) and k = 3 (ℓ = 1, 2, 3).
  - The rule of v101, computed with my round 15d chains and lattice values, equals the kernel form to ≤ 10⁻³⁰.
  - For k = 2, the single kernel 𝒦_{2,ℓ} of v102 §0 item 5 holds to 3·10⁻³¹.
  - Chains whose kernel term is below 10⁻⁴⁰ were left out of both sums.
- Control: (tQ^{1−m};Q)_m in place of (tQ^{−m};Q)_m fails by at least 0.67.

**Corollary 5 (a) (v98): holds exactly.**
- D₁⁺(−k), D₂⁺(−k) for k ≤ 8 by two exact methods:
  - the generating function at t = 0;
  - the regularised sums Σ b_{n,m}(m + κ)^k over the polynomials of the terms n ≤ k.
- The two methods agree with each other, with the table of v98 for k ≤ 5, and with `psi_star/v98/run_log.txt` for k = 6, 7, 8 (read as output; no code taken).
- 60^k·D(−k) is an integer.

## Table

| Item | Test | Label |
|---|---|---|
| Theorem 90 (a) | second method (circle in ε, product thetas), 12 cases, 30 digits | **holds** (5·10⁻²⁸) |
| Theorem 90 (b)–(d) | 24 cases each, two ways of differentiating; poles | **holds** (10⁻²⁴; numerical derivative 10⁻¹⁵) |
| Lemma P63 | 8 points (four x, two a) | **holds** (5·10⁻²¹) |
| Theorem 91 (a), (b), (c) | 16 cases, wrong pairing | **holds** (10⁻²⁰ … 2·10⁻¹⁵); wrong pairing fails by 0.16 … 150 |
| Theorem 93 | two points, residues, constant, hypotheses of P67 | **holds** (10⁻²⁰) |
| Theorem 95 (i) | exact to Q¹⁰⁰ | **holds** |
| Theorem 95 (ii)–(v), Theorem 96 | exact to Q³⁰⁰ | **holds** |
| Lemma P69 | symbolic and lattice | **holds** |
| Theorem 107 | 12 cases, 8 orders, heights scaled with 1/N² | **holds** |
| Theorem 110 (b), (c) | three Q; all (c, m) ≤ 12; full sums k = 2, 3 | **holds** (10⁻²⁹, 10⁻³⁰) |
| Corollary 5 (a) | exact, k ≤ 8, two methods | **holds** |
| Corollary 5 (b), Lewis–Zagier | — | **could not test** (not reached) |

## Readings

**Theorem 93 and Lemma P67 (v91 §1). Read line by line. Holds.**
- Lemma P67:
  - The equation on the line a = c − α, after ellipticity in α, is μD̃(μ) = (C/Q)D̃(Qμ) + (EC/Q²)D̃(Q²μ). I rederived it.
  - The recursion c_{k−1} = CQ^{k−1}(1 + EQ^{k−1})c_k is right.
  - A nonzero coefficient forces all lower ones to be nonzero, and the ratio grows, so the Laurent series diverges.
- Theorem 93:
  - The two periods (ν → P²ν under α → α + 1, μ → μ/Q under α → α + x) are right.
  - The polar sets α + a ∈ ½ + ℤ + xℤ (from θ₁(μz) and from g at −T and −T/P²) and α ∈ ℤ + xℤ are right.
  - The residues are right: μ − 1 = 2πiα + …, ν − 1 = 2πiα/x + …, and the dual factor is (−s;P²)∞ = (w̃P;P²)∞.
- Leans on, not re-read:
  - Lemma P51 (ii) of v83, which gives f_μ − f_μ′;
  - the residue 1 of 𝔢 at μ = 1 (v90);
  - Theorem 78;
  - Lemmas P56 and P57 of v88.

  The numerics test the conclusions directly.

**Theorem 91 (v89 §3). Read; the coefficient arithmetic line by line. Holds.**
- The final sum of five brackets: I redid it with N₀/(2πiN) = 1/(2x) − a/x − c₁(P²)/x − ½ + c₁(Q). The first bracket is then a/x − 1/(2x), and the total is 0.
- The Jacobi step and the E₂ law: tested separately (above).
- Not re-derived:
  - the expression for N₀/N (four logarithmic derivatives);
  - the identity for N·((∂_a + ∂_{c₀})𝒦^♯) with the multiplicities 2 and 3.

  The tests of (b), which contains ℬ₀′(½), cover them.
- Leans on Theorem 89 and Lemmas P61, P63 (Lemma P63 tested above), and on Lemma P52 (d) of v84.

**Theorem 90 (v89 §1). Read (a) and (c) line by line, (b) and (d) for the structure. Holds.**
- (a): the expansion (−E;B)∞ = εJ(1 + c₁ε + …) and equation (1) are right.
- (c): I rederived 𝒢̃_μ − 𝒢̃_μ′ = (n/J)(μ∂_μ + μ′∂_μ′ − z∂_z)𝔢. Taking the logarithmic derivative of 𝔢 gives β = 1 + λ(−μμ′z) − λ(−z) − λ(μ) − λ(μ′).
- β vanishes on S_μ: at −μz = Bᵏ, (λ1) and (λ2) give λ(μ′) − k and 1 − λ(μ) − k, and the sum is 0.
- Leans on Lemma P51 (i), (ii) of v83 and Lemma P52 (a) of v84, not re-read.

**Theorems 95, 96 and Lemma P69 (v92 §§2, 3, 5). Read line by line. Holds.**
- Theorem 95 (ii): the Durfee-square bijection (parts ≥ n + 1, at least n + 1 parts) is right.
- Theorem 95 (iii): the exponent identity ab + j(a + b) + j(j − 1)/2 = (a + j)(b + j) − j(j + 1)/2 is right.
- Theorem 96 (b): ab + a − b = (a − 1)(b + 1) + 1, with the new and missing terms, is right.
- Theorem 96 (c), (d): the induction from F̃(1) = 0 is right.
- Lemma P69 is a computation, redone symbolically.

**Theorem 110 (a) (v102). Read the residue computation line by line. Holds.**
- θ(Qⁱx) = (−1)ⁱQ^{−i(i−1)/2}x^{−i}θ(x), and Res_{Qⁱ} θ(t²)/θ(t)² = −2Q^{−i²+i}/(Q)∞².
- (b) and (c) are read as statements only, and tested.

**Theorem 107 (v98 §3).** Statement only. It leans on Theorems 103 (v96) and 106 (v98), which were not read here.

## Not tested

- Corollary 5 (b): the L-values as lattice sums over the two cones, with the constant N. Not reached; it needs the normalisation of v94/v95.
- Lemmas P75 and P77 against Lewis–Zagier (arXiv math/0101270), Ch. II (2.33) and Ch. III §3: not compared.
- Theorem 91 at x closer to the axis than arg x = −8.5°: not tried. (Round 16b covers small angles for k = 2.)
