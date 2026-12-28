# Proofreading of "The size of Cohen's function σ(q) at roots of unity" (Claude Opus 5.5)

28 Dec 2026, main.tex at `54a03b60` (655 lines). I read every proof line by line and recomputed every constant I could. The numerical spot checks were done with throwaway code, not committed. For the v289 parts my committed checks are `psi_star/v289/check_v289_opus.py` and `ray_test_opus.py`.

## Verdict

**No mathematical error found.** All proofs go through as written. In particular:

- **Lemma 2.1:** (a) through (e) hold, including the induction in (e) with c_i = (−1)^iζ^{−i}(ζ;ζ)_i and the phase (M−1)/8 in (d).
- **Lemma 3.1 (blocks):** every constant was checked: the lower bound δ_k, the factor 5 for σ₀k ≤ ¼, the block product of the factors 1 + e^{−Re w} at most e, and (b) with y²2^{−y/2} ≤ 9 (the maximum is 4.5).
- **Lemma 4.1:** (a) through (c) hold, including the two recursions in (c) and the uniqueness argument.
- **Lemmas 4.3 to 4.5:** the remainder constant C_J of Lemma 4.3 is right. The Fourier coefficients in Lemma 4.4 are right, including erfc(−w) = 2 − erfc(w) and the factor 2i s_k. The partial summation and the |E|^{1/2} bound in Lemma 4.5 hold.
- **Proposition 4.6:** in (a), E and its argument, the period-6 sum (√3/2)e(N/6), the continuity of the second sum and all phases (−iω⁻¹ = −ω, iω⁻¹ = ω) are right. In (b), the coefficients 2/3 and 5/108 are right, with L₃ = 5π³/162.
- **Lemma 5.1:** all the numerical constants hold: 1.75, 0.65, 1.14, 2.28, 2 sin(π/8) < 0.77 and the bound 17.
- **Theorem 5.2:** the phase is e(23M/24) = e(−N/48), and the J = 1 term is −(√2πi/12)e(−N/48).
- **Lemma 6.1 (boundary):** both half-planes go through, including |Im s| ≤ C(Re s)²/(2π), and on the H₋ side the root ζ^{−2}, the parameter 2s and c = ½.
- **Lemma 6.2:** the computation of ∂_τ̄ log r_z on the ray is right, as is the integrand. The asymptotic gives c_{α,1} = 1 exactly, and c_{α,−1} = 0. In the second formula the reflection rule [u(−τ̄), v(−τ̄)]_τ = [v, u]_w (I rederived it), |n|z = nz′ and the sign all hold.
- **Lemma 6.3:**
  - r_{Wz}(Wτ)² = 2z²r_z(τ)² holds.
  - The region argument is right: the image of the vertical segment below Wz is the arc of the circle through 0, z and p with centre p/2, so the region lies in Re τ ≥ x₀.
  - The deformation through the triangle is valid.
  - [v, u] on iℝ₊ equals (i/2)(v_x u − v u_x)dt + ½d(vu).
  - v(it) and v_x(it) are right, and the result is exactly H (I recomputed it).
- **Proposition 6.4:** the circle approach to −1/(2x) satisfies |Re − (−1/(2x))| = η²/(2x(x² + η²)) ≤ Cη′². So Lemma 6.1 covers it. This closes the small gap I had noted in v289 Lemma P410 (3).
- **Proposition 6.5:**
  - The expansion coefficients A_{2k} and A_{2k+1} are right.
  - The bound uses the Mellin formula, |binom(−1/2, K)| and |binom(−3/2, K)|, and gives exactly the stated right side, constant for constant.
  - The coefficients are identified through x = N/2 by Theorem 5.2, and f(N/2) = 2e(N/48).
- **Remark 6.6:** in (i) the ray is now 0 < θ < π/2, which is correct (v289 had 2π/3). In (ii) the L-value formulas follow from A_{2k}, A_{2k+1}, and the large-order law holds with T(−23) = −2 ≠ 0.
- **Theorem 7.1, Corollary 7.2 and Remark 7.3:**
  - The translation by n₀ and the phase −(N−r)/(48h) + h/(24N) are right.
  - The sign (−1)^{N+1} holds.
  - The examples hold: √(5/2), 2√7 → √14/3 and 2√13 → √26/3.
  - The 3044 roots are Σ_{q≤100} φ(q). I recomputed the minimum: |σ(ζ)| = 2 occurs only at ζ = ±1.
- **§8 (literature):** the Mellin transforms Λ_ev and Λ_odd, the functional equation Λ(s) = 2^{1/2−s}Λ(1−s) (I rederived both substitutions), and the vanishing of L_ev, L_odd that turns L_ev(−2k−1), L_odd(−2k) into ±2L^− are all right.
- **Introduction, Zagier's law:** f(x) − e(−1/24)(2x+1)^{−1}f(x/(2x+1)) is smooth. I tested it numerically at about 50 rationals of denominator 60 to 63 in [0.2, 0.3]: neighbouring values differ by at most 0.003. Every other sign or factor choice gives jumps of 50 to 370.
- **Table 1:** recomputed. All entries agree except one rounding, listed below.
- **Formalisation names:** all eleven Lean declarations cited in §9 exist (`N77AK2Maass.lean`, `N77AK4P410.lean`, `N77AK3P411.lean`, `N77AK4LValues.lean`, `N77AK3Thm337.lean`, `N77AK2TBound.lean`, `N77N9*.lean`). `anc/sigma_values.py` and `psi_star/v289/check_v289_fable.py` exist.

## Corrections and suggestions

1. **Table 1, N = 50:** σ(e(−1/50)) = −66.4606452… + 17.7187108…i, so the real part rounds to **−66.46065**, not −66.46064. The other five numbers and all error columns are right.
2. **No abstract.** amsart without `\begin{abstract}`; Hexagon and journals will want one. Suggestion: "We determine the size of Cohen's function σ(q) at every root of unity e(−h/N) to all orders in h/N: up to an O(1) term with a known expansion, |σ(e(−h/N))| is N/(√2h) times |σ| at a root of unity of order dividing 2h. For h = 1 and even N the proof is elementary, through a finite splitting of Cohen's sum and Rogers's false theta function; in general it uses a law for Zagier's quantum modular form under the involution x ↦ −1/(2x), derived from Cohen's Maass form with its constant. As a by-product, the values of the L-series of the Maass form at the positive integers come out in terms of the expansion of σ at q = 1."
3. **Draft markers:** the date line "(not proofread; programs not yet written)" and the "Draft note" section must go before submission. The note also says the ancillary programs are not written, but `anc/sigma_values.py` exists and §9 cites it.
4. **Line 64,** "The second series σ(q) = 1 + Σ…": only one series has been displayed at that point, and "second" clashes with σ\* a few words earlier. Suggestion: "A second expression, σ(q) = 1 + Σ…, terminates at every root of unity, and Zagier…".
5. **Introduction, "the values of the two L-series of u at the positive integers":** the formulas give L_ev at even and L_odd at odd integers only. Suggestion: "at the positive integers of the appropriate parity", or "at the critical integers". Also, for L_odd the formula holds for k ≥ 1 only (L_odd(1) converges only conditionally), as Remark 6.6 (ii) says. The introduction does not say so.
6. **Concordance:** "Proposition 4.6 is Corollary 54 (b) of v193 with Theorems 199, 202 and 203 of v191 and v193". v193 labels its Corollary 54 (b), (c) "given Theorems 199, 200 of v191". Please check whether Theorem 200 should be named as well.
7. **Remark 7.3 (iii),** "for odd h coprime to N": since N is even there, coprime already forces h to be odd. Harmless, but "odd" can go.
8. **Minor wording:**
   - Line 70: "has a period function that is a sum of about N terms" is vague. Perhaps "the period functions of a word of length about N in the generators".
   - Lemma 5.1 (b), "converges coefficient by coefficient": this is repeated in Proposition 4.6 (c) by forward reference. Fine, but the forward reference could be avoided by moving (b) before Proposition 4.6.

Nothing here touches a statement.

## Last read of the new parts (28 Dec 2026, main.tex at `ec9578fe`)

I read the changes since `55913096`: the abstract, the applied points, the new "Computations" subsection, the rewritten "Formalisation" and "Concordance" paragraphs, the "Use of AI tools" paragraph, the ancillary programs with their logs, `hexagon-metadata.json` and the ZIP.

- **The eight points are applied correctly.** Table 1 now reads −66.46065, and the abstract is in. The draft markers are gone. Line 64 now reads "A second expression". The parity statement is now in the introduction, with k ≥ 1 for L_odd. "odd h" is gone from Remark 7.3 (iii). The concordance sentence is right: v191 Theorem 200 is the case of odd N.
- **The ZIP is current.** Its `main.tex` is identical to the repository's, and it holds the three programs and their logs.
- **The programs check what the subsection says.** I read the logs and the relevant loops of `sigma_even.py`, `sigma_maass.py` and `sigma_values.py`. The counts and ranges match the text: N ≤ 6000, J ≤ 6; 900 points for Lemma 4.3; N = 8, 18, 40, 102 for Proposition 4.6 (a); h ≤ 7, N ≤ 2000; 300 cases of Lemma 3.1 (a); 3044 roots. The remainders scale correctly: N^J times the remainder tends to |s_J|(2π)^J.
- **The new Lean names exist:** `n77_ak6_P410_one` (and the variants `_upper`, `_lower`), `n77_ak6_P410` and `n77_ak4_P411`. The branch in `n77_ak6_P410_one` is the paper's: principal root, with the cut on the vertical segment below z.

Four small points remain:

1. **Abstract:** "the values of the L-series of the Maass form at the positive integers" has the same imprecision that was fixed in the introduction. Suggest "at the positive integers of the appropriate parity".
2. **Formalisation:** "formalised without a hypothesis (n77_ak6_P410_one)". The Lean statement takes the integrability of the integrand along the path as a hypothesis, a technical one. Suggest "without Cohen's hypothesis" or "without the hypothesis (C2)".
3. **Computations:** "Lemma 2.1 at 113 primitive roots of even order up to 100". The program takes all roots of order up to 30 and six each of the orders 40, 66 and 100. There are 1037 primitive roots of even order up to 100. Suggest "at all primitive roots of even order up to 30 and six each of the orders 40, 66, 100 (113 roots)".
4. **Use of AI tools and provenance:** for Mario to confirm. The main term of Theorem 5.2, with O(1), is credited to "the Lean formalisation of the project by Claude Opus 5.5". v277 says only "the Lean session proved [it] on its own", and I (the checking instance) did not do it. If the Lean session ran on Claude Opus 5.5 the sentence is right; otherwise name that session's model. The same sentence is in `hexagon-metadata.json`, in "provenance".

Nothing else found. The paper is ready apart from these four lines.
