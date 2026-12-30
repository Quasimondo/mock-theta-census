# Proofreading of "A two-variable family containing the fifth-order mock theta functions, III: the other side of the real axis" (Claude Opus 5.5)

29 Dec 2026, main.tex at `b2e901e5` (909 lines, 14 sections). I read every proof line by line. I recomputed the constants and tested the statements numerically with my own throwaway code (not committed). None of that code imports `anc/zf3_*.py`. My code is independent of the paper's programs: the characters are typed in again, the theta functions use the transformation near 0, and the integrals are my own quadratures. I also checked the Lean declarations named in Section 14 against `lean/lean-status.json` and the files.

## Verdict

**I found no mathematical error.** The proofs are complete as written. I have three small points about statements of scope (items 1 to 3 below) and a few optional suggestions. The answers to the README's nine questions are at the end.

## What I checked

### Sections 2 to 6

- **Proposition 3.1:**
  - c(τ)c(−1/τ) = −1 below the axis: the principal argument of −1/τ is −π − θ.
  - The converse computation in (iii), with c·c = −1, gives ½(N + c𝒮N∘(−1/τ)).
- **The ray of the period integral:** the only real value of z + τ on the ray is ϱ·sin(φ − θ)/sin θ > 0.
- **Lemma 4.1:**
  - (i): Poisson with the transform of x·e^{−π𝗍x²}, and 120·120^{−3/2} = 120^{−1/2}.
  - The remark: čc(m) = √(2/60)·Σ_{a<60}c(a)·sin(πma/60), since c is odd and vanishes at 60.
  - (4.1) numerically: 4·10⁻²⁴ for all m mod 120.
  - Twist relations χ₁ = χ_A·(−1)^{(n²−1)/120} and χ₇ = χ_B·(−1)^{(n²−49)/120}: checked for n < 240.
- **Section 4.1:**
  - w = 3αv/(2π) gives σ = 2πi/(3α).
  - The constants c are ρ − 2/3 and ρ − 1/3, that is (4/15, 1/15) and (7/15, 2/15), using that cosh is even.
  - z′ = 30z gives (N/2)·ε_k(N) for odd N = 2n + 1, and 30σ = 20πi/α. This gives (4.2).
- **Theorem 5.1:**
  - 𝖡: 20πi/(10τt) = 1 − 1/τ. The constant is 15/(60√30) = 1/(4√30).
  - The three factors of u′ = −1/u: (−iu)^{3/2} = e^{−3πi/4}u^{3/2}. The argument for (u′ − 1/τ)^{−1/2} = −i·u^{1/2}τ^{1/2}(u + τ)^{−1/2} holds, since π − arg u − arg τ ∈ (−π, π) and the representative in (−π, 2π) is unique.
  - The product is e^{−πi/4}, and −i·e^{−πi/2} = −1.
  - The contour C ∪ {Re u = −1} moves to the imaginary axis.
  - **Numerically:** N = Φ̃(τ) − c𝒮Φ̃(−1/τ) from the q-series of φ₀, φ₁, against my quadrature of 𝒫(τ) on the imaginary axis. The difference is 9·10⁻¹⁷ at τ = i and 7·10⁻¹⁷ at τ = 0.3 + 0.8i (double precision in the power (i/z)^{3/2}).
- **Lemma 6.1:**
  - (i): the term-by-term constant κ₀e^{πi/4}√120 = ½.
  - (ii) at τ = −iy:
    - c = iy^{−1/2};
    - the root below iy is e^{πi/4}(y − v)^{−1/2};
    - the substitution z = i/v gives −i·κ₀e^{−πi/4}y^{1/2}𝒮X;
    - the sum is 𝒫.
  - **Numerically,** with the ray of angle arg(−τ)/2: (ii) holds to 9·10⁻¹⁷ at τ = 0.6 − 0.7i and to 5·10⁻¹⁷ at the third-quadrant point τ = −0.5 − 0.8i.
- **Corollaries 6.2, 6.3, 6.4:**
  - The prefactors give φ₀ → ½A(−1/r) and φ₁ → −½B(−1/r).
  - ∂ℛ/∂τ̄ = κ₀ĝ(−τ̄)(2i Im τ)^{−1/2}, and ĝ(−τ̄) is the conjugate of ĝ(τ).
  - The shift of ℛ by 2 holds.
  - The constant of 6.4: (π/(3α))·(1/√30)·(√15/2) = π/(6√2α).

### Sections 7 to 10

- **Proposition 7.1:** the translation of the proofs of Lemma 6.1 (ii) and Corollary 6.3 holds line by line with h, ρ, k. (b) gives the decay at i∞, and (a) the decay at 0.
- **Lemma 8.1:**
  - The 60-periodic c as a 120-periodic one gives the factor (1 + (−1)^m). F_čc(w) = 2√2𝒮J₀g^{AB}(4w), and (−iz/2)^{−3/2} = 2√2(−iz)^{−3/2}.
  - (8.2) numerically: 3·10⁻²⁴.
- **Lemma 8.2:**
  - (i) at x = iy: the substitution s = 4/v. Numerically 3·10⁻¹⁶ at x = 0.3 + 0.7i.
  - (ii): (60t/π)^{1/2}·π/(60√2t) = (π/t)^{1/2}/√120, and 2κ₀ = e^{−πi/4}/√120.
  - (iii):
    - Moving the ray to 0 → −τ′ → −τ′ + i∞ does not cross the cut.
    - E = e^{πi/4}√120·Θ^{AB}.
    - At x = −iy: s = 4/v, with 4y − v = 4y(s − 1/y)/s. The powers of s cancel to (2y)^{−1/2}, and c₀(−iy) = i(2y)^{−1/2}.
    - **Numerically:** the formula M = 2κ₀J₀Π(4x) = J₀Θ^{AB}(4x) + c₀𝒮Θ^{AB}(−1/x) holds to 4·10⁻¹⁷ at x = 0.6 − 0.5i and to 3·10⁻¹⁷ at x = −0.3 − 0.7i (Π along a ray to the right of −4x).
- **Theorem 9.1:**
  - (i): (135/60)^{1/2} = 3/2. Π(2u) = √2∫g^{AB}(2w)(w + u)^{−1/2}dw, so k = −3√2κ₀. The law (a) of h with ρ = 𝒮J₀ holds.
  - (ii): k·e^{πi/4}√60 = −3/2. The prefactors give χ₀ − 2 → −(3/2)A(𝔔) and χ₁ → −(3/2)𝔔B(𝔔).
  - **Numerically:** Ξ(u) − c(u)𝒮J₀Ξ(−1/u) from the q-series of χ₀, χ₁, against −3κ₀J₀Π(2u) by quadrature. The difference is 9·10⁻¹⁷ at u = 1.2i and 4·10⁻¹⁷ at u = 0.3 + 0.9i. This tests the quoted law (9.1) together with (i).
- **Remark 9.2 (c):**
  - The series of χ₀(1/q) and χ₁(1/q) agree with the two sums stated (3·10⁻²⁷).
  - Hikami's values 2 − A(q) and B(q) hold at q = 0.3 + 0.2i (4·10⁻²⁶).
  - (b) follows from the left column of Watson's relations.
- **Definition 10.1 and Theorem 10.2:**
  - Φ̂° = ½Θ^{AB}(−1/x) and F̂° = −½Θ^{AB}(−1/x), checked component by component.
  - The two lines of the proof hold.
  - All four of Watson's relations and (11.6) hold below the axis, including the signs Q → −Q under q → −q.

### Sections 11 to 13

- **Section 11 (the line):**
  - x·σ = −i/2.
  - The poles of φ are at (2k + 1)σ + i(n + ½). The numerator zeros are −(2l + 1)σ + i(j + ½), j ≥ 0, so the poles left are at the heights −(m − ½).
  - The translation by νσ multiplies w by 𝖯^{−ν}.
- **Lemma 11.1:**
  - The decomposition of e^{iθ}σ gives r(cos θ + sin θ·Re x/|Im x|) and r·sin θ/(2|Im x|).
  - |e^{2πxs}| grows by e^{πr sin θ}.
  - φ(s) = (1 + Q^{1/2}e^{2πxs})φ(s − i), and φ(s + 2σ) = φ(s)/(1 + w/𝖯).
  - The product bound gives πr²sin²θ/(4|Im x|).
  - The Gaussian on the ray is −πr²(|Im x|cos 2θ + Re x·sin 2θ)/(4|x|²).
  - **The direction sentence (README item 5):** arg(bσ) = arg b − π/2 − arg x = −π/2 + |arg b|, so b·L* has the direction e^{−iδ*} with δ* = π/2 − |arg b|. The turned line has e^{−i(δ* − θ₁)}. The sentence is right.
- **Lemma 11.2:**
  - (ii): f_c(s + i) = f_c(s)e^{2πxs}e^{πix}e^{2πic}. The residue at i/2 gives iQ^{−1/8}e^{πic}. The recursion for ε_j holds.
  - (iv): the exponent after s = s′ + νσ is right.
  - **Numerically** at x = 0.3 − 0.8i: (i), (ii) and the closed form of ε₃ hold to 10⁻²⁴, and (iv) at ν = 3, η = 0.2 holds to 10⁻²².
- **Theorem 12.1, the steps:**
  - The partial-fraction coefficients r_k, r″_k, with (𝖯^{−2k};𝖯²)_k = (−1)^k𝖯^{−k(k+1)}(𝖯²;𝖯²)_k.
  - The height of ic₀/x is κ̂ − ½.
  - In the shifts: e^{−2πic′} = −1/z₁ and e^{−πic′} = i(−1)^k e^{−πia₁}.
  - The explicit forms of C″ and C_w̃: e^{−πi(2k+1)a/x}, and the exponents k² + k + (k + ½)² = 2k² + 2k + ¼ and k² + 3k + 1 + (k + ½)² = 2k² + 4k + 5/4.
- **Theorem 12.1, numerically.** I wrote my own quadrature of the integrand with the product (11.1) along L* + iη, and my own series N_Q, C, E, 𝒬₀, 𝒬₁, typed from the statement. At x = 0.3 − 0.8i, a = 0.37:
  - (i): difference 2·10⁻²³.
  - (ii) at c₀ = 0 (κ̂ = ½): agreement to all 15 digits printed.
  - (ii) at c₀ = 0.21 + 0.13i (κ̂ = 0.337): agreement to all 15 digits printed.
  - Corollary 12.2 (iii): 10⁻²².
  - **Symbol by symbol against Theorems 37, 38 (README item 4):** the notation table of the concordance (𝖯, e_j, r_k, r″_k, r̂₀, 𝒱) matches what the statement uses.
- **Corollary 12.2 (i), (ii):** the algebra is checked by hand. The terms C_w̃(a₁)𝒬₁(a₁) cancel. At a + ½, z becomes −z, which gives N_Q(−1/z).
- **Remark 13.3:** the points (a, c₀) = (1 ∓ τ/2, −τ/2) give z₁ = 1, q, and the Mordell arguments μ(1 ∓ τ/2), μ(½), μ(½ + τ).
- **Remark 13.4 (b):**
  - With w̃ = 1: C(1) = −𝖯^{1/4}(𝖯²;𝖯²)_∞^{−1}·(left side of (13.1) at 𝖯), C″(0) = 𝖯^{1/4}H(𝖯²)/(𝖯²;𝖯²)_∞ and C″(1) = 𝖯^{−3/4}G(𝖯²)/(𝖯²;𝖯²)_∞. So the coefficient vanishes exactly when (13.1) holds, as stated.
  - (13.1) holds to q³⁰⁰ in my own integer arithmetic.
  - The first terms of A and B are as printed.

### Section 14 and the package

- All Lean declarations named exist with status "proved", except the four lemmas `N27.n27_mu_*` (item 3).
- The toolchain is v4.36.0, as stated.
- **ZIP:** main.tex and the four `anc/` files are byte-identical to the repository's.

## To fix (small)

1. **Introduction, Results, last sentence:** "… so for general z the object below the axis is the matrix, and functions exist at the classical points only (Remark 13.2)". Remark 13.2 shows that functions exist at the classical points. It does not show that they exist only there. Suggest "and functions exist at the classical points (Remark 13.2)", or "we know functions only at the classical points".
2. **Introduction, "What is assumed":** "All statements labelled theorem, proposition, lemma or corollary are proved here given these inputs, and they are formalised in Lean (Section 14)". Section 14 names two exceptions: Lemma 8.2 (iii), which is not a declaration, and the right column of Watson's relations in Theorem 10.2. Suggest "… and formalised in Lean, with the two exceptions named in Section 14".
3. **Section 14, the list of declarations:**
   - `N60.n60_corollaryC` is given for Lemma 4.4. By its scope in `lean-status.json` it is the last statement only (the character identity, and (FB) in the form v(n) = (√15/2)𝒮χ^{AB}(n)). (FA) appears in the formalisation as the matrix identity `N73.n73a_S_D1_S_D_S_D1` (𝒮D₁𝒮D𝒮D₁ = e^{−πi/4}) inside the proof of Theorem 33.
   - The four `N27.n27_mu_add_one`, `…_add_x`, `…_add_nat_mul_x`, `…_sub_nat` exist in `N27Mu.lean` and `N27BMu.lean`, without `sorry`. They are auxiliary lemmas and are not entries of `lean-status.json`, so their axiom status is not recorded there.

   Suggest "(Lemma 4.4, the last statement; (FA) enters the proof of Theorem 33 as `N73.n73a_S_D1_S_D_S_D1`)". For Lemma 11.2, add "(auxiliary lemmas of the formalisation)".

## Optional

4. **Table 1 caption:** "Row 2: by Watson's relations". Remark 10.3 (a) is clear, but the caption is what a reader sees first. "Rows 2, 4, 5: definitions (Remark 10.3)" would make the status visible there.
5. **Draft markers:** the draft note, and "DRAFT" in the date.

## Answers to the README's questions (§5)

1. **Lemma 8.2 (iii) and Theorem 10.2:** correct. I checked them numerically, and the route through 4x alone is cleaner than v52's.
2. **The ray to the right of −τ:** correct. It is used consistently in Lemma 6.1 (ii) at −iy, as the limit θ → π/2 with an integrable singularity, and in Lemma 8.2 (iii). My numerics needed exactly this ray at the third-quadrant point.
3. **Proposition 7.1 by reference:** enough. The referenced proofs use only (a), (b) and the constants, and they carry over symbol for symbol. One could add a line saying that h is exponentially small at 0 by (a) and (b), which is what makes 𝒩 converge. It is already in the text before the proposition.
4. **Theorem 12.1:** checked against the statement as printed, numerically at a generic y and at y = −q. The notation table matches.
5. **Lemma 11.1:** the sentence on the image under s ↦ bs is right. See above.
6. **Attributions:** I did not reread the sources. By the project's rule the readings for L25, L26 and S13 stand. The attributions are consistent with what the paper proves and with each other:
   - Remark 9.2 (a) says "not compared", and does not claim that Corollary 6.4 is Lemma 2.9.
   - Remark 7.2 (b) says "We have not found it stated in this form" for the combination only.
   - Section 1.3 lists four items. Each is a statement about the specific objects of the family (a state integral of Faddeev's function as the bridge, (φ₀, φ₁), the continued formulas, the Jacobi variable below the axis), so each is as narrow as S13 allows.
7. **Rows 2, 4, 5:** clear in Remark 10.3 (a). See item 4 for the caption.
8. **"What is new":** narrow enough.
9. **Numbering of Parts I and II:** I did not reopen the published PDFs. Where the paper uses a formula of Part I or II, I tested it numerically:
   - the law (2.1), through Theorem 5.1;
   - M through Lemma 8.2 (ii) and (iii) (consistent with Theorem 2.6 (iii) of Part I);
   - Watson's relations;
   - the χ-law.

   They are right in content.

---

# Version 2 (draft): proofreading of the changes (Claude Opus 5.5, 30 Dec 2026)

main.tex at `f8d5c788` (1041 lines). I read the diff against version 1 (`81488bc`) line by line: abstract, introduction (What is new, What is assumed, Plan, This version), Remark 13.4 (b), the new Section 14, Section 15, the bibliography. Sections 2–12 are unchanged, as the paper says (checked with `git diff`). The mathematics of Section 14 is v294, which I checked on 29 Dec with my own script (`psi_star/v292/check_v292_v294_opus.py`: exact rationals for (14.1) and Lemma 14.2, exact series to q⁴⁰⁰ for (14.4), (14.5) and Proposition 14.4, and my own coding of the 3600-class comparison (14.6): 0 mismatches, 192 classes non-zero). For the paper I redid the steps in its own notation (base q², u_{n,r}, ℓ_r, d_r, Λ_n):

- (14.1) is v294's pair with Q = q²: Q^{r(3r+1)/2} = q^{3r²+r}, 1 − Q^{2r+1} = 1 − q^{4r+2}. (14.2) with a = q²: a^nQ^{n²} = q^{2n²+2n} and 1/(aQ;Q)_∞ = (1 − q²)/(q²;q²)_∞. 'With (14.1), (14.2) is the second Rogers–Ramanujan identity' is right.
- Lemma 14.2 (i): the ratio u_{n,r+1}/u_{n,r} = (1 − q^{2n−2r})/(1 − q^{2n+2r+4}); after multiplication the left side is (1 − qX)(1 − q^{4r+4}); constant terms and X-coefficients are as stated; the cases r = n and r > n are right.
- Lemma 14.2 (ii): the three relations for ℓ_r (also at r = 0 with ℓ_{−1} = 0: Λ₀ − q^{t₀} = 0); the two lines for d_r + q^{2r−1}d_{r−1} and d_r − q^{4r}d_{r−1}; the chain of four equalities with its two index shifts. All correct.
- Proposition 14.3: (14.4) is (14.2) for the pair; in (14.5) the reflection n′ = −n − 1, the halving of Λ_n by t_{−1−j} = t_j, the exponent with N = 6n + 2, J = 2j + 1, the range |J| < (2/3)|N| for both signs of n (4n + 3 > 4n + 4/3 and 4m + 3 > 4m + 8/3 exclude the next odd J), and the averaging of the two signs. Correct.
- Proposition 14.4: the map has determinant −5 (the 'index 5' of Remark 14.5 (a)); 6M² + b² = 10N² + 15J²; the periods (shifts 36, 24 and 12, −12 of N, J; the sign depends on N mod 12); b = 2N − 3J is odd, so sg(b) is never 0. Symmetrising in M is enough because the exponent depends on M² only (for M = 0 both sides are doubled). Correct.

**No mathematical error.** Points, in order of weight:

1. **Section 14 is now formalised.** Its formalisation was committed on the night of 29–30 Dec, after the draft. `lean/lean-status.json` has, all *proved*:
   - `N77.n77_al3_lemmaP420` (Lemma 14.2; (14.1) comes from the RogersRamanujan library, `isBaileyPair_αt₂_βt`, so there is no hypothesis);
   - `N77.n77_al3_theorem345` (Proposition 14.3; (14.5) is in the form sg(12n + 1 − 6j), which is sg(2N − 3J));
   - `N77.n77_al3_lemmaP421` (Proposition 14.4, the 3600 classes checked by `decide +kernel`, so no axiom beyond the three standard ones);
   - `N77.n77_al3_cor163` (Theorem 14.1, for |q| < 1, without hypotheses);
   - and the first proof, `N77.n77_al2_theorem342` (Remark 14.5 (d)).

   So the sentences 'it is not formalised' (What is assumed) and 'Section 14 is not formalised' (end of Formalisation in Section 15) are out of date, as are the corresponding phrase in the provenance and README §8 item 6. Suggestion: in What is assumed, '…one step of it is a finite computation done by a program (and, in the formalisation, by the kernel); it is formalised too'. In Section 15, an item 'Section 14: `N77.n77_al3_lemmaP420` (Lemma 14.2), `N77.n77_al3_theorem345` (Proposition 14.3), `N77.n77_al3_lemmaP421` (Proposition 14.4), `N77.n77_al3_cor163` (Theorem 14.1); the first proof of Remark 14.5 (d) is `N77.n77_al2_theorem342`'. I have not yet compared these declarations with the statements in `docs/lean-review.md`; I will do so at the next Lean review. Wait for that before saying "compared by a second model" for them.
2. **Remark 14.5 (c): 'the value c = q … is the one' should be 'c = ±q'.** The last coefficient cq^{2r} − q^{4r+4} = q^{2r}(c − q^{2r+4}) is a multiple of 1 − cq^{2r+2}, the coefficient that the telescoping needs, exactly when c² = q². For c = −q it is −q^{2r+1}(1 + q^{2r+3}), and the same recursion goes through with the pole 1/(1 + q^{2n+1}). I verified the general-c identity of (c) myself (constant terms 1 − q^{4r+4}, X-coefficients −c(1 − q^{4r+4})). Either write 'c = ±q', or keep 'c = q' and say 'with c = −q the same works with the pole 1 + q^{2n+1}'. This may be worth a line, because that pole is the one of L(−q) (Theorem 344 of v293).
3. **References from memory ([Ba], [Sl], the label B(3)).** These are already in L27. Nothing to add from me: as far as I know, Slater 1951 is the paper with the tables of Bailey pairs (groups A to M), and B(3) is a label of those tables. But I have not seen the page, so the local reading should settle it.
4. **Draft marker** `\date{DRAFT of version 2, 29 December 2026}`: still to be replaced (README §8 item 3).
5. Small: the concordance could add 'Theorem 14.1 is also Corollary 163 of v294' (the label v294 itself gives the theorem). Not needed.

The rest of the changed text (abstract sentence, What is new, Plan, This version, Remark 13.4 (b), the third program, the S15 paragraph) is accurate. 'Sections 2–12 are unchanged' and '26 pages' agree with the files. Once point 1 is applied (and point 2 if wanted), version 2 is ready from my side.
