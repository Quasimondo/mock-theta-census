# Proofreading of "A two-variable family containing the fifth-order mock theta functions, IV: roots of unity of odd order" (Claude Opus 5.5)

30 Dec 2026, main.tex at `f96b4b13` (792 lines, 11 sections). I read every proof line by line and redid the computations by hand. I also tested the statements numerically with my own throwaway code (not committed; mpmath, 30 digits), without using `anc/`.

## Verdict

**No mathematical error found.** The paper is ready from my side once the points below are considered. Points 1–3 are worth a change; the rest are optional.

## What I checked

**By hand, line by line:**
- **Lemma 3.1:** summation by parts, Σ|e_k − e_{k+1}| ≤ 2τ∫|σ′|.
- **Lemma 3.2 (a):**
  - the poles need T·Im x ≡ π mod 2π;
  - n(n+1)/2 ≡ r(r+1)/2 mod m, by j(jm + 2r + 1) even;
  - z^{jm} = e^{2πiαj}.
- **Lemma 3.2 (b):**
  - |1 − u| ≥ δ₀;
  - the integral for Li(ve^{−θt}) − Li(v);
  - Σ_ρ Li(−ζ^ρY) = Li(−Y^m)/m;
  - the exponents ρ/m − ½ − ε_ρ;
  - Y^{r+½} from the quadratic factor;
  - the principal powers in 𝔤(Y): Re(1 + ζ^ρY) ≥ 0, so the logarithm of the quotient is the difference of the logarithms.
- **Lemmas 4.1 and 4.2:**
  - in 4.1, the kernel identities on the two paths;
  - in 4.2, Re β ≥ 2κ, and the odd terms vanish.
- **Lemma 5.1:**
  - (a): |arg w| < 2π/3 from |1 + w| > 1; the sign of Im w via dw/dα; the branch of log w + log(1 + w).
  - (b): dR/dα = −2πy*; R(0) = π²/60 via Li(−1/φ); R(½) = −π²/3 via Re Li(e^{iπ/3}) = π²/36.
  - (c): the distance sin(π/3).
  - (d): arg(1 + λe^{−iy}) as a convex combination; both signs of y.
  - (e).
- **Section 6:**
  - the Laplace part with κ = 2/5;
  - the vertical part of I₀: μ(y₂) = −4π²α²/3, convexity;
  - I± with y₀ = 1/10: the exponents −0.45 and −0.14; ∫e^{(min−π²/60)/T} ≤ 3 (actually ≈ 2.0);
  - α = ½;
  - where the term e^{R/T}O(e^{−c/T}) is absorbed.
- **Section 7:**
  - ζ^{m/2} = −1;
  - B_l ≤ (8/5)min(1, lT);
  - |(−q;q)_n| ≤ 4^m·m·t·P_j;
  - L = ⌊1/(4T)⌋;
  - completing the square: (log 1.6)²/2 = 0.1105 and log 2.5/4 = 0.229.
- **Lemma 8.1:**
  - the block ratio 1/(2z^m);
  - (−ζ;ζ)_{m−1} = 1;
  - the reflection n ↦ m − 1 − n;
  - the bounds in (b): (21/16)^J and (4/7)^J;
  - the bilateral term (−q;q)_{−k−1};
  - the constant of BKLMR equals −F_{[m]}(1;ζ), as the paper says.
- **Theorem 8.2:**
  - the linear model, with V_α′(0) = λ and Σ𝔞_r(0) = F_{[m]};
  - the bound (8.4) and the three model integrals, with signs and convergence;
  - Euler's partial fractions in the halved form;
  - the sum −e^λ/(e^λ − 1) = 2z^m/(1 − 2z^m).
- **Section 9:**
  - Lemma 9.1, all four parts, including the factor −z^m(1 + w) = 1/(1 + w′) in (d).
  - Lemma 9.2 (c): the coefficient ratio (1 − ζ^{−i})/(1 − ζ^i) = −ζ^{−i}.
  - Lemma 9.3: the surviving n, its parity and exponent, and −2cos(4πh/5).
  - Theorem 9.4:
    - (a): YX = ζXY, the q-binomial theorem, and the trace argument;
    - (b): P_k = Ω_{m−k};
    - (c);
    - (d): ℓW = m²/(zy(1 + y)), and the diagonal words with exponent e ≡ k² mod m;
    - (e).
  - Corollary 9.5: the four values of w(w + S_m), β = √5/φ, and κ against Remark 9.6 (a).
- **Section 10:**
  - Theorem 10.2: T → −z^X, pT → z^X, both dual series tend to 1/(1 − 2z^X), and the step to all a by entireness.
  - Lemma 10.4: the limit of the shift relation of Part I; the modes; both forms of c_X.
  - Proposition 10.7: the form of ρ, and |W| ≤ φ; in (b), the reduction to φI(b) − I(b + 1/b), and 1 + e^{−3πiX/5} = 0 iff 5 ∣ X (X odd). I did not recompute the values of I(b) and I(b + 1/b) from Part I.

**Numerically, with my own code:**
- R(0) = π²/60, and a₀ = 0.107365841812…
- **Theorems 2.1 (a) and 8.2 (a)** together, from the series itself. The leading term plus F_{[m]}/(1 − 2z^m) was compared with F at t = 0.04, 0.02, 0.01. The error divided by t stays bounded at nine points:
  - (m, h) = (1, 0), (3, 1), (3, 2), (5, 1), (5, 2), (7, 3), (9, 4);
  - α both below and above a₀, including α = −0.46;
  - and the zero z = ζ for (5, 1), where |𝔤A| < 10⁻¹⁶.
- **Theorem 2.2** at four points (m = 4, 6, 8):
  - the error is O(t); at m = 6, 8 only from t ≈ 0.005 on, with a constant ≈ 70 — the t₀ of the proof is small there;
  - the statement holds.
- **Lemma 8.1 (a).**
- **Section 9:**
  - Lemmas 9.1 (a), (b) and 9.2 (b), (c);
  - Theorem 9.4 (b), (d);
  - for m = 3, 5, 7, 9, 15, 25, three h each and four z each, the largest error is 2·10⁻²⁶.
- **Lemma 9.3 and Corollary 9.5 (a), (b)** for all 136 fractions h/m with odd m ≤ 25: no exception.
- **Corollary 9.5 (c)** from ψ₁ itself at h/m = 1/3, 2/7, 1/5: the quotient tends to 0.5257, 0.5257, 1 (slowly at m = 7, consistent with O(t)).
- Section 10 not tested numerically: that needs the Faddeev integrals, and I did not recompute them.

## Points

1. **Formalisation, Theorem 10.6.**
   - The paper states E_dec as an *equality*, |E_dec| = (X/2)^{1/2}(|W|/|1 + 2W|)^{1/2}e^{−κ}(1 + ρ₂), and ρ₁ as a relative error of Π. The formal statement `N56.n56_thm283` is weaker: according to `lean-status.json` it is one bound, |S_X − Π| ≤ (K/X)|Π| + 3/(2√2 sin πa) + K·X^{1/2}e^{−Vol·X/2π}, for odd X ≥ X₀. That suffices for the limit, but not for the asymptotic form of E_dec.
   - So "the results … are formalised" is too strong for Theorem 10.6 as printed.
   - Suggestion: in the list, '`N56.n56_thm283` (Theorem 10.6, in the form of one bound |S_X − Π| ≤ (K/X)|Π| + 3/(2√2 sin πa) + K·X^{1/2}e^{−κ}, which gives the limit)'. Alternatively, weaken the theorem to that form, since only the limit is used afterwards.
   - Related: Section 11 says the paper differs from the addenda by restrictions "in both cases the formal statements are the wider ones". That is true for the two cases named, but Theorem 10.6 is a case the other way round.
2. **Proposition 10.7 (a), formal scope.** The scope of `N56.n56_thm288` says that K is a closed interval and that X₀ does not depend on δ; fine. It also says "oddness of X is not used in the proof". That could be a half-sentence in the paper, but it is not needed.
3. **Unused references.** [II] and [III] are in the bibliography but never cited (amsart prints them anyway). Either cite them where the abstract says "the first three parts", e.g. "of [I, II, III]" in the first sentence of the introduction, or drop them.
4. **Theorem 2.2, constants.** "There are t₀ > 0 and C, depending on m only" is right (the bounds do not depend on z, and h runs over finitely many classes). The numerics show that t₀ is really small for m ≥ 6 (the O(t) regime starts near t ≈ 0.005). Nothing to change; just to note in case a reader tests it at t = 0.02.
5. **Section 6, the bound ∫e^{(min(π²/60, π²/12−s²/2)−π²/60)/T}ds ≤ 3.** It is ≈ π(2/15)^{1/2} + T/(π(2/15)^{1/2}) ≤ 2.02 for T ≤ 1. Correct as stated; no change needed.
6. **Lemma 9.2 / Theorem 9.4 (c), (e) and the formal hypothesis w ≠ −½.** The Lean statement `Z2.theorem245` carries the hypothesis w ≠ −1/2 in (c) and (e). Under |α| < ½ it is automatic (1 + 2w ≠ 0, Lemma 5.1 (a)), so the paper's statement is covered. No change needed.
7. **Draft marker:** `\date{DRAFT, 30 December 2026}` is to be replaced (README).

The abstract, the introduction (What is new, What is assumed, What is not in this part), the remarks marked as repository results, the computations paragraph and the concordance agree with the body and with the repository (all 21 declarations named in Section 11 exist in `lean/lean-status.json` with status *proved*).
