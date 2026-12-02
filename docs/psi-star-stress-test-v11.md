# Stress test, round 11: the proof of M8 and M9 (v93–v96) and the chain under it

2 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v11.md`.

Scripts: `psi_star/stress11/` (README, complete output in `run_log.txt`). Own code throughout: nothing from `psi_star/v85`–`v96` (in particular not the other instance's `v96/check_v93_96.py`), `v55`, `v24`, `v35`, nor from the files excluded in earlier rounds. Reused: my own quadratures of round 4 (J, I above the axis), my Theorems 37, 38 and line quadrature of round 6 (below the axis), and `law_up.py` of round 10.

**Done:** Priority 1 completely, numerically and by reading. Of Priority 2, a reading of the core of Theorem 89 (Lemma P60 and steps 2–4 of the proof).

**Not done:** the numerical part of Priority 2 (Theorem 88 by direction, Theorem 89 at new members, Lemmas P56, P58) and all of Priority 3. See "Not tested".

## Summary

**Nothing is violated, and no gap was found in the proofs I read.** Every link of v96 §4 that I could test numerically holds, mostly to 25–40 digits. The readings (Lemma P71 against Lewis–Zagier, Theorem 100, Lemma P70, Theorem 99, Corollary 3, Lemma P60 and the end of the proof of Theorem 89) hold line by line. The places where a proof leans on an earlier result that I did not re-read are listed under Readings, not as gaps.

- **M8 and M9 exactly to Q⁴⁰⁰.** The cone sums 2P₁, 2P₃ (my coset convention X = 10n + 3 / 10n + 1, Y = 6ν + 1, weight ½ on |X| = |Y|) equal the double sums of v92 coefficient by coefficient.
- **Lemma P74 (iii), (iv) exactly.** Zwegers' lattice sums, with the weights ρ_A for Q(r) > 0 and ρ_A^⊥ for Q(r) < 0 computed in exact rationals, give q^{11/60}𝒢(−1; q), q^{59/60}𝒢(−q; q) as positive halves and Q^{−11/60}P₁, Q^{1/60}P₃ as negative halves, with no mismatch, no stray exponent class and no missing term up to |m| = 118.
- **Theorem 98 to 10⁻⁴⁰.** From K₀-series with coefficients taken from the q-series and the double sums (not the lattice), U(−1/τ) = N·U(τ) and U(τ + 1) = diag(e(11/60), e(59/60))·U(τ) hold to 4·10⁻⁴² … 9·10⁻⁴¹ at six τ, two of them with v = 0.60 and 0.62. With the negative halves of the other sign the S-relation fails by 1.05.
- **û_a = 0 for a₁ or a₂ ∈ ½ + ℤ**, five such a, to 10⁻³¹ (largest single term 0.05 to 0.3). At the two a of the vector the lattice route gives |u₁|, |u₃| equal to the K₀-series values to all 30 digits.
- **Theorem 101 to 10⁻³⁰, on both sides of the axis.** The four state integrals agree with Proposition M at four x above (round 4 quadrature) and four x below (round 6, series route and direct line quadrature, which are independent). Relation (R) holds at generic v to 10⁻³⁰ above and below; with the second term's sign flipped it fails by 0.3 to 2.
- **Theorem 100 to 10⁻³⁰, with ℬ₀′(½) by Cauchy's formula.** Three x, three a each. With radius 0.05 and 24 nodes: 4·10⁻³² … 3·10⁻³⁰; with radius 0.02 and 16 nodes: 10⁻²⁸ … 5·10⁻²⁷. The smaller radius is worse because the quadrature noise of B₀ (≈ 10⁻³¹) is divided by r.
- **Theorem 102 (a) to 10⁻³⁰ (v96: 10⁻¹³).** Eight x with |x| from 0.30 to 2.92 and Re x of both signs: 2.5·10⁻³¹ … 1.1·10⁻³⁰ for |x| ≥ 0.85, 5·10⁻²⁷ and 5·10⁻²⁵ at |x| = 0.30. What limits: at |x| = 0.3 the derivative (Cauchy's circle must stay small relative to the distance of the nearest singularity in c₀, which shrinks with |x|); elsewhere the working precision.
- **Theorem 102 (b), Corollary 3 and Lemma P70 below the axis.** At eight x (|x| = 0.28 … 2.86, Re x of both signs, two near the negative axis), ψ from round 6's integrals equals −f(x) + x⁻¹N·f(−1/x) (cone sums). Accuracy: 5·10⁻³⁰ … 7·10⁻²⁴ for |x| ≥ 0.85 off the cut; 2·10⁻¹⁷ at |x| ≈ 0.28; 3·10⁻¹⁸ at −0.8 − 0.15i. The control with +f fails by 0.9 to 2.1. Lemma P70 (2g = ψ + x⁻¹N·ψ(−1/x), with g = −f) holds to 10⁻¹⁷ … 5·10⁻²⁵. The limit is the derivative ℬ₀′ when x or −1/x is small. Since g = −f exactly (1.1), this is also the law below the axis on the lattice at a = ½, ½ + x (v90 §0 item 2), with my own integrals.
- **Corollary 3 across the positive axis, and the cut.** From q-series only: Ψ above at r + iε and below at r − iε differ by c·ε with c fixed (0.44, 0.24, 0.12, 0.061 at r = 0.4), so they join continuously. Extrapolating Ψ from above to Im x = −0.1 agrees with the cone-sum side to 4·10⁻⁹, 5·10⁻¹², 2·10⁻¹⁶ (r = 0.7, 1, 1.6), each within the node-halving error. On the negative axis the difference does not go to zero (|Ψ| ≈ 4 to 6 just below it), and the extrapolation diverges (10³). So the negative axis is a real cut, as ℂ′ says.
- **Zwegers 2012 could not be reached** (not open; no preprint found). I did not compare the quotation of Bringmann–Lovejoy–Rolen with the source. Theorem 98, the halves and the vanishing û_a are tested directly instead, which is what the proof uses. The claim Φ̂ = Φ for these a is confirmed indirectly: the uncompleted series alone satisfy the S-relation to 10⁻⁴⁰.

## Table

### Priority 1

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v92 M8, v93 M9] 2P₁, 2P₃ (cone sums) = double sums | exact integers to Q⁴⁰⁰ | 2 × 400 | 0 mismatches | holds (exact) |
| 1.2 | [v95 Lemma P74 (ii)–(iv)] lattice sums with ρ_A, ρ_A^⊥ = the halves | a = (3/10, 1/6), (−1/10, 1/6); exact, \|m\| ≤ 118 | 4 halves | 0 mismatches, 0 stray classes, 0 missing | holds (exact) |
| 1.3 | [v95 Thm 98] U(−1/τ) = N·U(τ), T-relation; K₀-series from q-series and double sums | τ = i, 0.3+0.8i, −0.45+1.1i, 0.25+0.6i, −0.6+0.8i, 0.1+0.62i (v ≥ 0.6 at τ and −1/τ); 40 digits | 6 × 2 | S 5.7·10⁻⁴¹, T 9.3·10⁻⁴¹; control 1.04–1.07; \|N² − 1\| 10⁻⁴¹ | holds |
| 1.4 | [v95 Lemma P74, remark] û_a = 0 for a₁ or a₂ ∈ ½ + ℤ | (½, ⅙), (3/10, ½), (½, ½), (7/10, −½), (½, ⅚); τ = 0.21 + 0.83i | 5 | 1.1·10⁻³¹ (terms up to 0.29) | holds |
| 1.5 | [v96 Thm 101, v24 Prop M] I(0), I(1/b), I(b), I(b + 1/b) | 4 x above (round 4), 4 x below (two routes of round 6), incl. x = −0.15 + 0.25i, −1.5 − 0.3i | 48 | 2.2·10⁻³⁰ | holds |
| 1.6 | [v96 §2 (R)] I(v − 1/b) = p e^{2πiv/b}[I(v) + I(v + 1/b)/p] | 3 x above, 2 below, generic v | 5 | 8.5·10⁻³¹; control 0.3–2.0 | holds |
| 1.7 | [v96 Thm 100] the law above the axis, ℬ₀′(½) by Cauchy (r = 0.05, 24 nodes; r = 0.02, 16 nodes) | x = 0.3+0.8i, −0.5+0.9i, 1.1+0.6i; a = 0.37+0.1i, 0.8−0.15i, −0.2+0.25i | 9 | 3.0·10⁻³⁰ (r = 0.05); 4.9·10⁻²⁷ (r = 0.02) | holds |
| 1.8 | [v96 Thm 102 (a)] G⁺(x) − x⁻¹N·G⁺(−1/x) = ψ(x) | 8 x, \|x\| = 0.30 … 2.92, Re x of both signs | 8 | 1.1·10⁻³⁰ (\|x\| ≥ 0.85); 5·10⁻²⁵ (\|x\| = 0.30); control 0.1–0.66 | holds (v96: 10⁻¹³) |
| 1.9 | [v96 Thm 102 (b), v95 Cor 3 + Thm 99] ψ below = −f + x⁻¹N·f(−1/x) | 8 x: 0.3−0.8i, −0.45−1.1i, 1.2−0.5i, −1.5−0.3i, 0.15−0.25i, −0.2−0.2i, 2.6−1.2i, −0.8−0.15i (\|x\| = 0.28 … 2.86; two near the cut); B₀′ by Cauchy (r = 0.02, 16 nodes) | 8 | 4.6·10⁻³⁰ … 7.4·10⁻²⁴ (\|x\| ≥ 0.85, off the cut); 1.9·10⁻¹⁷ (\|x\| ≈ 0.28); 2.6·10⁻¹⁸ (−0.8 − 0.15i); control 0.89–2.1 | holds |
| 1.10 | [v93 Lemma P70] 2g = ψ + x⁻¹N·ψ(−1/x) | the x of 1.9 | 8 | 3.5·10⁻²² … 4.9·10⁻²⁵ (\|x\| and \|1/x\| ≥ 0.75); 1.9·10⁻¹⁷ … 6.8·10⁻²⁰ when x or −1/x is small (the derivative) | holds |
| 1.11 | [v95 Cor 3] Ψ continuous across the positive axis | r = 0.4, 1, 2.5; ε = 0.2 … 0.025 | 10 | difference = c·ε (0.061 at r = 0.4, ε = 0.025); control 3–5.5 | holds |
| 1.12 | [v95 Cor 3] extrapolation from above to Im x = −0.1 | r = 0.7, 1, 1.6; 12 and 23 nodes | 3 | 4.4·10⁻⁹, 4.6·10⁻¹², 2.3·10⁻¹⁶ (each below its halving error) | holds |
| 1.13 | [v95 Cor 3] the cut (−∞, 0] | r = −0.7, −1, −2.5 | 3 | jump 1.3–8 (does not shrink with ε); extrapolation diverges | as stated: a cut |

### Priority 2

Numerics not done. Readings: see below.

## Readings

| item | read | verdict |
|---|---|---|
| Lemma P71 (v94 §1) against Lewis–Zagier, Ch. I §4 (arXiv math/0101270, read through a summarising tool for (1.6), (1.10), (1.15)–(1.17)) | line by line | **holds** |
| Theorem 100 (v96 §1), including the sector argument | line by line | **holds** |
| Theorem 102 (c) (holomorphy of ψ on ℂ′) | line by line | **holds**, given Proposition M (iii) of v35 (not re-read) |
| Lemma P70 (v93) | line by line | **holds** |
| Corollary 3 (v95), including the two inversion formulas | line by line | **holds** |
| Theorem 99 (v95) | line by line | **holds** |
| Lemma P60 and steps 2–4 of the proof of Theorem 89 (v88) | line by line | **holds** |

**Lemma P71.** I checked each change v94 makes to the paper's argument.
- (i) The functional equation. From U(−1/z) = W·U(z) at z = iy: U₀(1/y) = y·W·U₀(y), and U₁(1/y) = −y·W·U₁(y), because d(−1/z)/dz = 1/z² = −1/y² is real at z = iy. The substitution y → 1/y in the Mellin integral then gives L*_ε(1 − ρ) = (−1)^ε·W·L*_ε(ρ). Correct.
- (ii) The Mellin formulas (1.16a). They use only the Fourier expansion: f(iy) gives Γ(ρ)(2π)^{−ρ}·Σ_{n>0}A_n n^{s−½−ρ}, f(−iy) gives the same with −Σ_{n<0}. Both hold for frequencies in κ + ℤ, not only integers. The pairing A_n + (−1)^ε A_{−n} of the paper's (1.10) becomes, in v94's form, two Dirichlet series over the positive elements of κ + ℤ and of −κ + ℤ. Same content.
- (iii) The combination. W·F̃(2s − ρ) contains W·L*_ε(1 − (ρ − s + ½)) = (−1)^ε·W²·L*_ε(ρ − s + ½). With W² = 1 this is exactly the scalar case with W = 1. The paper's two trigonometric identities then apply unchanged. Also checked: the branch (−1/z)^{−ρ} = e^{−iπρ}z^ρ for Im z > 0, and the sign convention of F on the lower half-plane. The latter is the paper's (1.11) and matches F⁻ = −f via Lemma P74 (iv): e^{2πinx} = Q^{|n|} for n < 0.
- Roots of unity in the periodicity: they enter only through the frequencies n ∈ κ_k + ℤ. Nothing in the argument needs n to be an integer, and there is no constant term because κ_k ∉ ℤ.
- The growth bound: O(|z|^{−C}) for |arg z| ≤ π/2 from |z^{−ρ}| ≤ |z|^{−C}e^{(π/2)|Im ρ|} and the π-exponential decay of the integrand. Correct.
- The deferral to part II (congruence subgroups) is not needed. The direction used, Maass form ⟹ period function, uses only the S-relation and the Fourier expansion of each component, not the group.
- One hypothesis is assumed rather than proved in v94: the coefficients are O(|n|^c). It holds here. By Lemma P74 (ii) each coefficient is a signed count of lattice points of one value of the indefinite form in a fixed cone. That count is finite and polynomially bounded. Worth one sentence in v94, but not a gap in the chain.

**Theorem 100.** The cone of Σ(x) is spanned by ib, −1 and −x, of arguments π/2 + β, π and π + 2β. Since π/2 + β < π + 2β < π/2 + β + π, it is the sector of directions [π/2 + β, π + 2β], as v96 says. I checked this directly, not through Lemma L of v35. The vector x + 1 has argument in (0, 2β) for Im x > 0, below π/2 + β, so c₀ = ½ is outside Σ(x) for every x of the upper half-plane, not only for those used. Other points checked:
- the pole of ν: (pw̃; p²)∞ = −η·(p²;p²)∞(1 + O(η)), giving ν = ν₀/δ + O(1) with the stated ν₀;
- 𝔉(Z, 1 + η; r) = 1 − η·Zr·𝒢(Zr; r) + O(η²), by re-indexing;
- the derivative: the w̃-dependence of the factors in front of 𝔉 sits in ℬ₀′, and η(½) = 0 removes the derivative of the bracket.
All correct. Holomorphy of J₀ in c₀ is taken from Lemma L (iii) of v35, which I did not re-read.

**Theorem 102 (c).** The argument that no zero of ν meets the pole line κ = (x + 1)/2 for x ∈ ℂ′ is correct as written. A coincidence needs mx + n = 0 or (m + 1)x + n + 1 = 0 with m, n ≥ 0, and that is impossible off the negative axis. It rests on Proposition M (iii) of v35 (ν·J₀ meromorphic with poles at most those of ν), which I did not re-read. Numerically, rows 1.9 and 1.12 confirm that the ψ evaluated below the axis by an independent route is the continuation of the ψ above.

**Lemma P70.** At −1/x the relation reads g(−1/x) = −x·N·g(x) + ψ(−1/x). Inserting it gives g = −N²g + x⁻¹Nψ(−1/x) + ψ. Only N² = 1 and the fact that −1/x preserves each half-plane are used. Correct.

**Corollary 3.** Both inversion formulas, 2G⁺ = Ψ + x⁻¹NΨ(−1/x) above and −2f = Ψ + x⁻¹NΨ(−1/x) below, follow by the same algebra. The identification F⁻ = −f is checked under Lemma P71. Correct.

**Theorem 99.** ψ = Ψ above the axis by (A), hence on ℂ′ by Theorem 102 (c) and Corollary 3. Below the axis Corollary 3 gives the relation for −f, and (B) gives it for g. Lemma P70 then gives 2g = ψ + x⁻¹Nψ(−1/x) = −2f. Correct.

**Lemma P60 and the end of Theorem 89.**
- The coefficient recursion is c_n = c_{n−1}Q^{−n}(1 + EQ^{−n}) + γδ_{n0}. Upward growth of the ratio rules out n ≥ 0, downward growth rules out n < 0, and then γ = −c₋₁(1 + E) = 0. Correct.
- Step 3: in Σc_k f_k = 0 with disjoint pole sets, each coefficient must vanish, since f_k has a pole that no other term can cancel. λ is symmetric because both sides of step 2 are. Correct.
- Step 4: C = D_μ − (1 − λ)f_μ has no poles, has period 1 and satisfies L_E C = −(1 − λ). So Lemma P60 forces λ = 1 and C = 0. Correct.
- Steps 0–1 rest on Theorem 78, Lemmas P51, P56, P57, P59, which I did not re-read.

## Findings, by how much depends on them

1. **The chain of v96 §4 holds, link by link, numerically and on reading.** M8 and M9 hold exactly to Q⁴⁰⁰ with my own cone sums. Theorems 98, 100, 101, 102 (a) and (b) hold to 25–40 digits with my own integrals. The arguments of Lemmas P70, P71 and Theorems 99, 100 hold line by line.
2. **Theorem 102 (a) holds to 10⁻³⁰, not only 10⁻¹³.** What limited v96 was its derivative. With Cauchy's formula at radius 0.05 and 24 nodes, the remaining error is the working precision for |x| ≥ 0.85. At |x| = 0.3 the circle is too large relative to the nearest singularity in c₀ (10⁻²⁵).
3. **The negative real axis is a genuine cut of the period function.** Approaching it from both sides, Ψ_above − Ψ_below does not tend to 0, and Ψ grows to about 6 near it. On the positive axis the two sides join continuously, with an O(ε) difference and extrapolation to 10⁻¹⁶.
4. **One unstated hypothesis in Lemma P71 is satisfied.** The polynomial bound on the coefficients follows from Lemma P74 (ii). v94 should say so.
5. **Zwegers 2012 is still unread.** The quotation was not compared with the source, but everything the proof takes from it is verified directly (1.2–1.4).

## Not tested

- Zwegers, *Mock Maass theta functions* (2012): not reached (not open access). The quotation in Bringmann–Lovejoy–Rolen was not compared with the source.
- Lewis–Zagier was read through a summarising tool (the formulas of Ch. I §4 and the introduction), not as a PDF on screen.
- Results the read proofs lean on and that I did not re-read: Theorem Y′ and Lemma L (i), (iii) of v35; Proposition M (iii) of v35; Proposition M of v24 (its numbers are confirmed, 1.5); v85 §1 (a), (b); v90 §0 item 2 and Theorems 91, 92 (their consequence for the lattice is confirmed by 1.9 together with 1.1); Theorem 78 and Lemmas P51, P56, P57, P59 of v87, v88.
- Priority 2 numerics: Theorem 88 of v87 by direction and the other pairing; Theorem 89 at new members (near κ̂ = −½, near y ∈ q^ℕ); Lemmas P56, P58 at a new point.
- Priority 3: v86's M6 at Q → −1, i and the rest of M4; Theorem 84's control; Lemma P5 (ii); Theorem 33 at |Im τ| < 0.005.
