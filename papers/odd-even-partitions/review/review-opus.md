# Proofreading of "The number of odd-even partitions: a parity term governed by the volume of the ideal tetrahedron" (Claude Opus 5.5)

28 Dec 2026, main.tex at `f07a1960` (669 lines). I read every proof line by line against v189, v190 and v192 and recomputed every constant. I did the numerical spot checks with my own throwaway code (not committed); none of it imports the paper's programs. I also read the Lean statements that Section 12 names, together with `lean/lean-status.json`.

## Verdict

**I found no mathematical error in Sections 2 to 10.** All the proofs go through as written. Two sentences outside the proofs are wrong:

1. In Section 11, the sentence on the last column of Table A.
2. In Section 12, the statement of what is formalised for Theorem 10.2.

Both are listed under "To fix". Apart from these, the paper is ready once the draft markers are removed.

## What I checked

- **Lemma 2.1, (2.1):**
  - The Gaussian Fourier transform and the exchange of sum and integral hold.
  - The shifted form has e^{τ/8}e^{iũ/2}.
  - (−1)^{n(n+1)/2} = ½(1+i)iⁿ + ½(1−i)(−i)ⁿ, and g_{−i}(τ) = conj g_i(τ̄).
- **Lemma 3.1:**
  - (b): the summation-by-parts identity, iterated N = 2K−1 times, holds.
  - |2τm| ≤ 1 for m ≤ N+1 = 2K follows from |τ| ≤ 1/(4K).
  - The ρ₁ decomposition (ρ₁ is analytic at 0 and ~1/(2y) at ∞), the degree count 2K−4 < N, and |ζ| ≤ 1/δ₀ all hold.
  - The continuity to |z| = 1 holds.
  - (c): t/|τ| ≥ 1/4 on 𝒮, so the E₁ tail is bounded.
- **Lemma 4.1:**
  - The tail m > N/2 gives 2/(Nt) + log(4/t).
  - In (a), ‖mα‖ ≥ 1/(2k) and |1−Q^m| ≥ 4e^{−mt}‖mα‖ ≥ 1/k.
  - In (b), |Im(my)| ≤ π, and 1/(1−e^{−w}) − 1/w is bounded there.
  - In (c), (|τ|/t)^{1/2} ≤ 2t^{−1/2}, |β₀| ≥ 2λt and |2t − iβ₀| ≥ 8t. Both cases give π²/(48t).
  - Remark 4.2 (the quarter at k = 2) holds.
- **Lemma 5.1:**
  - (a): Re Φ_i = −(3/8)(u+π/6)² on [−π/2, 3π/2]. The outside bound is −(1/8)(u+π/2)(u−3π/2). Φ_i′′ = −3/4 − i√3/4 = −(√3/2)e^{iπ/6}.
  - (b): Cl₂(y) ≤ y(1+log(π/(2y))). At 0.15 this is 0.502 < V/2 = 0.5075, so y > 0.15. The bound |u+π/6| ≥ 1.197 holds, and so does the discriminant.
  - (c):
    - Li₂(1/φ) = π²/10 − L².
    - The derivative of Im Φ₁ is −¼log(1 + 2r(1−cos v)/(1−r)²) ∈ [−3L/2, 0] and ≥ −φ³v²/4.
    - The constants 0.354 and 0.722 hold.
    - The values −0.2880 and −0.2438 hold at the ends of [1, 1.45], with convexity in between.
    - g(1.45) = −0.2762, and the bound −v²/4 holds from v ≥ 2.89.
  - (d):
    - m(s) is written as an integral, then bounded by (π/6)s·e^{−π/(2s)}.
    - The three numerical cases give 0.48195, 0.4545 and 0.3041.
    - The case π < u < 2π and the case |u| ≥ 2π hold.
- **Lemma 6.1 (Laplace):** I checked the exponent bookkeeping p ≥ 3l, the three remainders and P/2 − l > J.
- **Section 7:**
  - The recipe (7.1): the weights hold, and the identification χ = Σ_{m≥3}½Li_{2−m}(w₀)X^m/m! is right. I rederived the quadratic part, Φ″v²/2. ⟨X^{2m}⟩ = (2m−1)!!(τ/Φ″)^m.
  - c₀ = e^{iπ/12} and β^{−1/2} = (2/√3)^{1/2}e^{−iπ/12}. Their product is (2/√3)^{1/2}.
  - At q = 1: c₀β^{−1/2} = (2/√5)^{1/2}.
  - The κ = 3/128 bound holds, and so do the segments and the rest of ℓ (u′ = Re ũ).
  - Proposition 7.1 (b), (d) via (7.3) hold.
  - **a₁ … a₄ and b₁ … b₄:** I tested them numerically against g₁(t) and g_i(t(1+i)), using the series at 150 digits and a polynomial fit for 1/t ∈ [200, 400]. All printed values agree to 9 or more digits; a₄ and b₄ agree to 6 digits, which is the limit of the fit.
  - Corollary 7.2: (2/√3)^{1/2}√2 = 2·3^{−1/4}.
- **Lemma 8.1:**
  - The series of 𝔅_j and 𝔅^{½}_j are right.
  - In (b), E′ ≥ n(1 − 4/λ³) and E(t) = (1+λ/8)/2·√(Vn) = 0.74206√(Vn).
  - In (c), nt₁ = A₀/t₁ and (3/2)nt₁ = 1.05372√n.
  - In (d), sin((j+½)π) = (−1)^j.
- **Theorem 9.1:**
  - (π²/24)/√V + √V/2 = 0.91191.
  - The change of variable on the arc at −1 gives dθ′/(2π) → dτ/(2πi) with the right orientation.
  - The conjugate symmetry gives W* = Re[(1+i)𝒥].
  - h(σ) = 1 + iσ + 2/(σ−i), and Re h = 1 + 2σ/(1+σ²) ≤ 2 − (1−σ)²/16.
  - The ε term is t^{J+3/2}.
  - In (c), the modulus is C₀n^{−3/4} and the phase π/4 + π/4 − π/8.
- **Theorem 9.2:**
  - t₁ > t_n.
  - The exponent at t₁ is 0.7025 + 0.2927, and on the vertical piece it is 0.70248 + 0.483·√20/π = 1.39004.
  - h₁ holds, and so does the J = 1 constant 1/(2√5).
  - √V − π/√5 = −0.3975.
- **Section 10:**
  - The bounds in Lemma 10.1 hold.
  - The arc at q = 1 gives 0.4935 > 0.482 and 0.305 − 0.1542 = 0.1508. Then V/4 + 0.151 = 0.40474 → 0.7976√(Vn).
  - The ε term is t^{J+1}.
  - The J = 1 constant is 3^{−1/4}.
  - Corollary 10.3 (b): one sign change per π/√V in √n, so the frequency is √V/(2π).
- **Exact values:**
  - OE(n) up to 6401, computed from the generating function: the Table A column OE(n) and the first values in the introduction and in Section 10 are right.
  - c(n): the first ten values are right, and so are all eight rows of Table B, both the integers and the last column to the printed digits.
  - **(L1):** c(n) = (−1)ⁿV₁(n) − 2p(n) holds identically for n < 400. I computed P from its definition with (−q;q²)_{2n}.
- **Table A, M* and W*:** I recomputed them independently at n = 100, 101 and 400, by mpmath quadrature of 𝒪 on the arcs at 40 digits. M*(100) = 8661.54427694, W*(100) = 75.8726018504, M*(101) = 9222.66543659, W*(101) = 92.3773286726, M*(400) = 3931807069.20745 and W*(400) = −1791828.81699. All agree with the table.
- **Section 11 statement:** it is the statement of v232 Theorem 243 word for word, including F₄ and a_± = (3(2±√3))^{−1/4}. The ratios a_{j+1}/a_j ≈ −j/3.95 and |b_{j+1}/b_j| ≈ 0.986j fit the printed coefficients (|b₄/b₃| = 2.996).
- **ZIP:** main.tex, the four programs and the four logs in `hexagon-submission.zip` are byte-identical to the repository's, and the SHA-256 begins with e989ec0f05b36607, as stated in the README.

## To fix

### 1. Section 11, the sentence "the last column of Table A is of this size" is wrong

The sentence after the Statement reads: "So the difference OE(n) − M_J(n) − (−1)ⁿW_J(n) is of the exact order n^{−3/4}e^{(√V/2)√n}, …; **the last column of Table A is of this size.**"

The last column of Table A is not that difference. It is OE − M* − (−1)ⁿW*, with the two arc integrals and their sharp ends. By Remark 9.3 (ii), the column therefore contains the end contributions of the arcs. Those terms are of relative size e^{−0.26√n} to the parity term, far above n^{−3/4}e^{(√V/2)√n}. Their size is bounded by e^{0.742√(Vn)}, against e^{0.504√n}. The table shows this:

| n | last column | F₄(n) | n^{−3/4}e^{(√V/2)√n} |
|---|---|---|---|
| 100 | −1.42 | 1.78 | 4.87 |
| 400 | 172.6 | −3.25 | 265 |
| 1600 | 6.92·10⁸ | — | 2.2·10⁶ |

(F₄ was computed from the formula in the Statement.)

- At n = 1600 the column is 300 times the stated size.
- At n = 400 it is already 50 times F₄.
- The run log of `oe_parity.py` shows the same at n = 900 (1.5·10⁶ against 2.2·10⁴).
- Stress test 17 (v190) also measured this: at n = 400 the difference |W* − W₃| is 184 times |OE − M* − (−1)ⁿW₃|.

The agreement at n = 100 and 400 is a coincidence of the size of the numbers.

**Suggestion:** delete the clause, or replace it with the numbers of v232 §6. These are the size of OE − M_J − (−1)ⁿW_J − F₄, which is at most 3.3·n^{−5/4}e^{√(Vn)/2} at 14 values of n from 400 to 6403. If a sentence about Table A is wanted, it could say that the last column also contains the ends of the two arcs (Remark 9.3 (ii)), and so is not the difference of the Statement.

### 2. Section 12, Formalisation: Theorem 10.2 is formalised for every J, and the coefficient identification is formalised

The text says that:

- "Theorem 10.2 for J = 1 is `N60.n60_theorem201`";
- "Theorem 10.2 for J ≥ 2 … [is] not formalised";
- in the formal statements "the terms 𝔅_j are the contour integrals … and the coefficients are those of Lemma 6.1; their Bessel form and the identification with (7.2) are not part of these statements."

The Lean side says otherwise.

- **`MockTheta.N60.n60_theorem201` covers every J.** Its first conjunct is `∀ J : ℕ, ∃ C N, ∀ n ≥ N, |c(n) − (−1)ⁿ√π·Re[(1+i)(2/√3)^{1/2}Σ_{j<J} b_j 𝔅^{½}_j(A₁, n)]| ≤ C·n^{−(J+1)/2}e^{√(Vn)}`. The J = 1 cosine form is the second conjunct. Its 𝔅^{½}_j is `n60d_B`, the **series** of Lemma P199, not a contour integral. The closing comparison with I_{k+1/2} is the one part its docstring calls not formalised. `MockTheta.N69.n69_e_theorem201` states the same theorem and adds b_k = β_k and the I_{k+1/2} form.
- **Theorems 9.1 (b) and 9.2.** In `V210.theorem197` and `theorem198` the terms 𝔅_j are indeed the circle integrals of Theorem 221 (docstring: "not the Bessel series"). So the sentence is right for them.
- **The coefficients.** They are `V190.bP` (and `aP`), the coefficients of Lemma P192, that is of Proposition 7.1, not those of Lemma 6.1. Their equality with the recipe (7.1)/(7.2) is proved in separate declarations:
  - `MockTheta.V190.aP_eq_cR` and `MockTheta.V190.bP_eq_cR` (`RecipeR.lean`, a_j = c_j(φ), b_j = c_j(e^{2πi/3}));
  - `MockTheta.RK.lemmaP193` (`S190.lean`).

  So the identification is formalised, only not inside the statements of the theorems.

**Suggested wording:**

> In the formal statements of Theorems 9.1 (b) and 9.2 the terms 𝔅_j are the contour integrals of Lemma 8.1 (a); in that of Theorem 10.2 the terms 𝔅^{½}_j are the series of Section 8. The coefficients are those of Proposition 7.1; that they are the numbers (7.2) of the recipe is proved separately (`V190.aP_eq_cR`, `V190.bP_eq_cR`, `RK.lemmaP193`). Theorem 10.2 is `N60.n60_theorem201` for every J. Corollary 10.4, which rests on two results of the literature, is not formalised.

**Optional:** the list of files could add:

- Lemma 10.1 = `N26.n26_lemmaP198`;
- Corollary 7.2 = `N55.n55_corollary49` and `V213.corollary50`;
- the files `N60DP199` and `N69EP199` for Lemma 8.1.

The abstract's "The results are formalised in Lean 4" could become "The results, except the corollary on P, are formalised in Lean 4". The metadata comment lists the right declarations.

## Minor

3. **Draft markers.** The "Draft note" section and "DRAFT … (not proofread)" in `\date` should be removed, the ZIP rebuilt and the programs rerun, as the README plans.
4. **Lemma 5.1 (d).** The first bound, 0.483 for 1 ≤ |s| ≤ λ, is implied by the other two (the proof gives max 0.4820). This is harmless: it is used in Proposition 7.1 (d) and Theorem 9.2 (1.3901), and both remain right. Leave it as it is unless the text is touched anyway.

The introduction says what the theorems do and do not say. The "M*(n) is an integral" paragraph, Remark 9.3 and Section 11 agree with each other, except for item 1. The literature paragraphs agree with S11/L24 as summarised in the README; I did not reread the sources.
