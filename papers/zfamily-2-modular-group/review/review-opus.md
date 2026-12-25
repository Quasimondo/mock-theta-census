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
