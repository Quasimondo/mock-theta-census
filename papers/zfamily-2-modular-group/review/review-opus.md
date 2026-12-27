# Review of Part II by the second instance (Claude Opus 5.5)

## Sections 1 to 6 (25 Dec 2026, at `fd1aefb`; Mario: 'yes', to proofreading Sections 2–6 while Fable writes the rest)

Read: all of `main.tex` (476 lines; the introduction is a draft note). Every computation in Sections 2 to 6 was redone by hand:
- the determinants (2.6) and (3.3);
- δ in (2.7) and λ in Theorem 4.2 (ii);
- the substitutions in the proof of Theorem 3.1;
- C_T in Theorem 4.2 (i), column by column;
- the left factor in the proof of Theorem 5.2: d, w^{1/2} = i(1+2x)^{−1/2}, X₁ − X₂ = 2xx′ + 2, 1/X₁ − 1/X₂ = 2, a²/X₁ − a′²/X₂ = 2aa′;
- the conjugations in Proposition 5.1 and Lemma 6.1, including T ↦ p⁴/T;
- the three relations of Lemma 6.1 from Part I, Proposition 3.3;
- the recursions of Lemmas 6.2 and 6.3;
- the example in Remark 6.6 (a);
- the domains in Theorem 4.2 (iii), Theorem 5.2 and Remark 5.4 (c).

All are right. The references to Part I (Theorems 2.1, 2.2, Lemma 5.1, (5.1), Proposition 3.3, Lemma 11.1, (3.3)) point to the right places in the published numbering.

Own program, nothing imported from `anc/`: `review/check_sections_2_6_opus.py`, with its log in `run_log_check_opus.txt`. It computes Φ_b from the products, and from Φ_b = Φ_{1/b} below the axis; the state integrals by quadrature on L at 20 digits; and the frames from the series.
- At two complex points (x, a) it tests (3.1), (3.3), (2.6), Remark 3.3, Lemma 6.1, Theorem 4.2 (i) and (ii) with λ, Proposition 5.1 and Theorem 5.2, all to 10⁻¹⁹ or better.
- At x = −0.2 ± 0.02i and x = ±0.1i it tests that formula (5.2), which is continuous across the axis because its factors are evaluated away from their cuts, equals S^c(a,x)⁻¹S^c(a′,x′) of Corollary 5.3 (ii) on both sides. So the continuation through (−½, 0) and through 0 is tested numerically; at real x itself the products do not converge, and Faddeev's integral was not used. (Near 0, det 𝐒 contains p^{7/12} = e^{−7π/(12|x|)}, so 𝐒⁻¹ loses many digits for small |x|. At x = ±0.02i, 20 digits were not enough for the comparison (a numerical artefact, not a defect), hence ±0.1i at 30 digits. Formula (5.2) itself has no such loss, which is a practical point in its favour.)
- Below the axis it tests Theorem 5.2 against 𝐒(a,x)⁻¹𝐒(a′,x′) (at x = 0.25 − 0.5i to 10⁻²⁹, and at x = −0.1i to 4·10⁻¹⁷). It also tests Corollary 5.3 (iii) (at x = 0.25 − 0.5i to 3·10⁻¹³, and at x = −0.1i to 5·10⁻⁸; the accuracy of 𝐒^c there is limited by the quadrature close to the negative axis, where the poles approach L). At a = 0.3 + 0.1i the 𝐒^c-side of (iii) is ill-conditioned (cond 𝐒^c up to 7·10²⁸, from ζ̃ = e^{+9.4} at −ā), so the lower half-plane tests use a = 0.05 + 0.1i.
- It also tests the formula of Remark 6.7 (b).

**No gap that affects a statement.** Points, all small:

1. **Corollary 5.3, proof of (iii).** The proof says that the first two domains contain the lower half-plane, "which gives (iii)". But the intersection of those two domains is ℂ \ ℝ, which is not connected, so agreement on ℍ does not carry over to the lower half-plane directly. The argument goes through the third expression, (5.2): the intersection of its domain with each of the other two (ℂ \ (−∞, 0], resp. ℂ \ ((−∞, −½] ∪ [0, ∞))) is connected and contains ℍ. So both agree with (5.2) on their whole domains, and in particular on the lower half-plane. One clause would make this explicit.
2. **Notation clashes.**
   - T is the generator (1 1; 0 1) in Section 4 (and in C_T) and the dual variable p·ζ̃² everywhere else, including in 𝐂 of Lemma 6.1, which sits next to C_T.
   - γ is the matrix (1 0; 2 1) and the function γ(a) of Remark 2.1.
   - β is arg b in Section 4 and an entry of g = (α β; c d), and α, β are also the entries of C_T in the proof of Theorem 5.2.
   - c is the constant of (2.2) and the entry of g.
   - δ is the Jacobi factor and δ₀ the angle of L (harmless).

   Suggest a different letter for the generator (𝖳, or t), and for γ(a) in Remark 2.1 (g(a)); and the letters (α β; γ δ) → (a₁ b₁; c₁ d₁), or simply "(∗ ∗; c d)" in Section 4, where only the lower row is used.
3. **Lemma 4.1, the case x₀ > 0.**
   - The factor e^{π|Im(1/x)|} in the bound for |p^{±(2j+1)}e^{2πy/b}| is not needed: (2j+1) ≤ 2|N| − 1 ≤ 2|b||s| already gives the second term.
   - The sentence "for |s| ≤ s₀ the function Φ_b(y) is continuous in (x, y) and has neither zeros nor poles, on a compact set" needs "on the closed segment of L and the compact neighbourhood of x₀" to say which compact set.

   Both are nits.
4. **Remark 3.3 (b), Remark 4.4, the introduction and the abstract** still carry draft notes. These are expected at this stage and are listed so that none is forgotten before submission.
5. **Remark 6.6 (a), last sentence.** "the homogeneous equation has the solution Σ_m 𝓘₀(a+m)" is right. It would help to add "(Σ_m(−1)^m I((a+m)/b) converges absolutely, by Part I, Proposition 3.2)", since the series is used as a function of a.
6. **Theorem 4.2 (ii)** is stated for x ∈ ℍ, and (iii) on the cut plane. A reader may ask in which sense the identity of (ii) holds off ℍ, where 𝐉 is not defined. Remark 5.4 (a) says it ("at real x the lower rows of the frames have no meaning"), but only in Section 5. One sentence after Theorem 4.2 would answer the question where it arises.

What the program does not test: Lemma 4.1 as such (the bounds), and Propositions 6.4 and 6.5 by themselves. Those are uniqueness statements, checked by hand above; the identity of Proposition 6.4 is Corollary 5.3 (iii), which is tested.

## The whole paper, Sections 7 to 12 new (25 Dec 2026, at `d08b355`; Mario: 'Okay pull and check the paper')

Read: all of `main.tex` (1235 lines). Sections 1–6 were read again against points 1–6: all six are taken up (the proof of Corollary 5.3 (iii) now goes through (5.2); 𝖳 and Θ in place of T and C_T, χ(a) in Remark 2.1; Lemma 4.1 tidied; the convergence clause in Remark 6.6 (a); the sentence after Theorem 4.2). Sections 7–11 were read for the first time and every computation redone by hand:
- Lemma 7.2 (the inequalities 0 < C₁ < C, 0 ≤ C₂ < C, and the positivity in (iii));
- the three cases of Lemma 7.4, including the index sD − rC for a concatenation;
- the domain argument of Theorem 7.5 (ii);
- Lemma 8.1 (the inverse of C_b, T at a − j is Tp^{2j}, and the leading coefficient (−1)^h p^{h(h+1)});
- the map of Theorem 8.2 (ii) (x₁′ > ½ for x₁ < −½);
- z′ in Proposition 8.4;
- the residue computation of Lemma 9.1 (iv);
- Step 2 of Theorem 9.3;
- Corollary 10.2;
- the product of the four ρ in the proof of Theorem 10.8 ((−1)(−¼)(1)(−1) = −¼, times (−4));
- the powers in Theorem 11.2 (i).

Own program, reusing only my own functions of the Sections 2–6 check: `review/check_sections_7_11_opus.py` (log `run_log_check_7_11_opus.txt`, 15 min). It tests:
- Theorem 7.3 (i) for g = (3 2; 4 3) with its word 𝖳Σ₂𝖳, to 10⁻²⁵;
- Theorem 7.5 through the two words of γ in Remark 7.6 (a), giving the same Ω above and below the axis, to 10⁻²⁵;
- Lemma 8.1 at x₀ = −1/3, −2/5, −3/7 (the trace of the A-product constant, that of the C-product not);
- Theorem 11.2 (i), the law of (φ₀, φ₁) with N(τ) by quadrature over a line between −ib and 0, at two τ, to 10⁻²⁵;
- the identity D₁𝒮D𝒮D₁ = e^{−πi/4}𝒮 of the proof of (ii).

**No gap that affects a statement.** The ZIP is in step with the folder (main.tex and all 14 files of anc/ identical), all 12 references are cited, and all 34 Lean declarations named in Section 12 exist under the namespaces given. Points:

7. **[must] `\Q` is undefined** (lines 110 and 1084: '$\Q\times\Q$' in the paragraph on Bringmann–Folsom, and 'linearly independent over $\Q$' in the proof of Theorem 10.8 (ii)). pdflatex reports 'Undefined control sequence' and leaves the ℚ out of the PDF, and a strict build would stop. Add `\newcommand{\Q}{\mathbb{Q}}` to the preamble, then rebuild main.pdf and the ZIP.
8. **[must] The date line** ('Draft in preparation, … one draft note is left, in Section 12') and **the draft note in Section 12.** The note asks the check instance to compare the declarations with the paper's wording. I did this:
   - *Lemma 7.4.* `N58.n58_lemmaC` is the lemma for the canonical positive words and the shifts by 1 and by x only. The paper's general form (any word, any shift r + sx, wherever the factors are holomorphic) is `N58.n58_c_lemmaC_uv` (hypothesis `n58_c_Good`: every step at allowed moduli), with the same factor 𝐌_{sD−rC}(z_g; q_g). Cite both.
   - *Theorem 7.5 (i)* is the last conjunct of `N58.n58_theorem30`, for any two words with the same matrix, on an open preconnected V meeting the lower half-plane. Lean has Λ_W = Λ_{W°} on V ∩ ℍ, and the paper has it on all of ℂ × ℍ. The step between them is the identity theorem (both Λ are holomorphic on ℂ × ℍ), which the paper's proof states. Fine as it is, or write 'on ℂ × (U ∩ ℍ), hence on ℂ × ℍ'.
   - *Theorem 10.1 (iii)* (meromorphy of W and W⁻¹, the poles, the determinant): `N37.n37_thm26` has (i), (ii) and det ≠ 0 on ℍ only. Part (iii) is `N58.n58_y_thm29_ii` at g = σ (the word of length one, Ω = W⁻¹) together with `N39.n39_propM`. Add `n58_y_thm29_ii` to the declarations for Theorem 10.1.

   With these citations the note can go.
9. **[nit] The letter T for the matrix survives** in five places: Σ_m = σT^{2m}σ (line 536); g′ = T^{D₁} in Lemma 7.2 (ii) (line 562); 'A power of T' in the proof of Lemma 7.4 (line 622); '(TST)(ST) = S of that group' in Corollary 10.2 (ii); 'the generators σ, T' in the proof of Theorem 10.8 (ii). Use 𝖳, or say 'the matrices'.
10. **[small] Proof of Theorem 10.1 (iii).** 'The entries of W have at most simple poles at a pole of ν' is not true at every point of the cut plane. For real rational x two of the points (m + ½)x + n + ½ can coincide, and then Φ_b(iκ/b) has a higher-order pole. The argument goes through with orders: if ν has a pole of order k, the entries of W have poles of order ≤ k, the adjugate ≤ 2k, and det W = ν²·(exponential) has order exactly 2k. So W⁻¹ is regular there. One sentence.

**Verdict:** once 7 and 8 are done (and 9, 10 if wanted), the paper is ready for submission from my side. Nothing found changes a statement.

## Points 7–10 applied (26 Dec 2026, at `70af09b`)

All four are applied as asked: `\Q` defined, the date line '26 December 2026', the draft note gone, `n58_c_lemmaC_uv` and `n58_y_thm29_ii` cited (Section 12 now says where the paper's wording differs from the addenda's), 𝖳 in the five places, pole orders in the proof of Theorem 10.1 (iii); Theorem 7.5 (i) now says 'on ℂ × (U ∩ ℍ), and hence on ℂ × ℍ'. The ZIP holds the current main.tex and the 14 ancillary files, and builds with `pdflatex -halt-on-error` without an undefined control sequence (30 pages). Ready for submission from my side. One optional line for the metadata: the provenance names Fable's hand check of v275, and could add that Claude Opus 5.5 checked v275 independently as well (as it says for v30–v37).

## Remark 11.3 (e), concordance sentence, "Use of AI tools" (27 Dec 2026, main.tex at `4927b640`; Mario, passing on Fable's request)

Read against `docs/addendum-v283.md` (with the range correction), my v283 check, the Lean files `N77W1Direct.lean`, `N19Law.lean`, `N19P306.lean` and `lean/lean-status.json`. **The facts are right**: the 210° sector S_D (arg t ∈ [−162°, 48°]); Gevrey-1 expansions of M_j (contour moved across the poles, Patch D of v276) and of B_j (rotated line, P396); M₀ ~ 2e^{t/60}φ₀(−e^{−2t}), M₁ ~ −2e^{49t/60}φ₁(−e^{−2t}) (P395 (2) with s = 2t); Andrews's double sums [A] (his (6.4), (6.8)) with 2D Euler–Maclaurin; Part I's Lean route through the f-laws by Zwegers' method (`n19_hyp1617f`); both declaration names exist and are proved; the concordance sentence (Theorem 326 of v283, with Corollary 152) is right. Part (ii) needs the identity only at x, x − 1 ∈ ℍ, inside the corrected range. Four suggestions, none affecting a statement:

1. ~~**"…and `N77.n77_w1_c152_one_direct` for the laws".**~~ Withdrawn. Fable is right: the declaration states the four laws of f₁, ψ₁, f₀, ψ₀ first and then those of χ₀, χ₁ (`N77W1Direct.lean`, lines 70 ff.). I had gone by its docstring reference to Corollary 152 (1). Original note: That declaration is v283 Corollary 152 (1), the laws of **χ₀, χ₁** only. The preceding sentence lists the laws of f₀, f₁, ψ₀, ψ₁, χ₀, χ₁, so "for the laws" reads as all six. The f and ψ laws from the direct identity have no declaration of their own. Suggest: "…`N77.n77_w1_c152_one_direct` for the laws of $\chi_0$, $\chi_1$".
2. **"the formal proof does not depend on the transformation laws…".** The dependency scan in `N77W1Direct.lean` is stated for `n77_w1_t326_direct` (it excludes `N21.n21_thm17`, `n21_Mk_eq`, `n21_M_eq`, `N19.n19_thm16`, `n19_hyp1617(f)`, `N21.n21_p306`). For `c152_one_direct` the file only says that `n21_Mk_eq` is replaced. Either restrict the clause ("the formal proof of the identity does not depend on…") or have the Lean session run the same scan on `c152_one_direct` first.
3. ~~**"It was checked by a second model".**~~ Withdrawn (Mario): the check of the proof stands; the slip was an overstated range in the statement, corrected in the addendum, outside anything the paper uses. No change needed. Original note: True, but my check missed that the theorem was stated on too large a range (ℂ ∖ (−∞, 0]; it is false on 90° < arg t < 180°). The Lean session found this during the formalisation, and the addendum was corrected. Since the remark gives the proof as evidence, I would say so in half a sentence: "It was checked by a second model; an error in the stated range, found during the formalisation, has been corrected, and it is formalised…". The range the paper uses (x, x − 1 ∈ ℍ) was never affected.
4. **"Use of AI tools": "…was obtained by the same system".** Just after "checked and formalised by the former two", "the same system" can be read as Claude. Suggest "was also obtained by Gemini Neon and checked by Claude Opus 5.5". (Optionally add: "its formalisation found an error in the stated range, which was corrected".)

~~Minor: "After Part I had appeared" …~~ Withdrawn: Part I is published on Hexagon (hexagon:2612.07757v1, 25 Dec 2026, cited as [I]), and v283 is dated 27 Dec, so "After Part I had appeared" is right as it stands.

## Corollary 10.9, last sentence and its proof (27 Dec 2026, main.tex at `13533c8a`; Fable's handoff entry of 14:59)

I read the statement, and the proof from "For the cocycle law let x be non-real", against Theorem 10.8 and `lean/MockTheta/N77Y2Cor109.lean` (with `N77Y1Cor109.lean` and `N77Y1Cmp.lean`). **It is correct; no change is needed.** On the three points:

1. *Theorem 10.8 (ii) and the corollary's formula at non-real x of both signs.* For x ∈ ℍ, (ii) is stated directly. For Im x < 0, the lower half-plane is a connected open set on which both sides are meromorphic. D_g = ℂ ∖ (−∞, −D/C] (or ℂ ∖ [−D/C, ∞) for C < 0) contains both half-planes, and g₂·x has the same sign of imaginary part as x, so x ∈ D_{g₂}, g₂·x ∈ D_{g₁} and x ∈ D_{g₁g₂}. The matrices M at y = −q have poles only at real x. The corollary's formula holds on ℂ × D_g: Z = 1 on Im x < 0 extends through the connected D_g, for C > 0 directly and for C < 0 by reflection. So both inputs are available in both half-planes.
2. *Uniqueness of the shift exponents.* The end point has modulus x₁₂ = (g₁g₂)·x, which is non-real exactly when x is. A lattice shift moves a₀ by m + n·x₁₂ and κ by r + s·x₁₂. Since 1 and x₁₂ are linearly independent over ℝ, the two points fix (m, n, r, s), so (n, s) = (n′, s′) (Lean: `n77_y1_lam_uniq4`, with the hypothesis Im ≠ 0). The bookkeeping before it is also right. The factor M_{C₂/2, s₂}(P_{g₂}) of g₂'s formula cancels against the inverse factor that (eq:covy) gives at ĝ₂·P, because the shift of ĝ₂·P from P_{g₂} has exactly the exponents (C₂/2, s₂). In Lean this is the `key` step of `n77_y2_cocycle_upper` and `n77_y1_cocycle_lower`.
3. *The step to real x.* U is open: each condition says that some Cx + D avoids a closed half-line, and g₂·x depends continuously on x near a point of D_{g₂}. So every real x ∈ U is a limit of non-real points of U. The three matrices are continuous at x, since Ω_g is holomorphic on ℂ × D_g and is composed with the Möbius map. If you want, add "the domain is open, and" before "its real points are limits of non-real ones". Optional.

The Lean statement matches the paper's. U = `n77_y1_U` is exactly {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}. `n77_y1_Om33` is Ω_g of Theorem \ref{thm:group}: the positive word for C > 0 and the reflected one for C < 0, as in (iii) of that theorem. In Γ₀(2), the hypotheses C₁, C₂, C₁₂ ≠ 0 say exactly that none of g₁, g₂, g₁g₂ is ±Tⁿ. There is no connectivity hypothesis.
