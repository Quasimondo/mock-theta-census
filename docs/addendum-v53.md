# Mock theta search: addendum v53 (the other side of χ₀, χ₁, F₀, F₁, f₀, f₁: all ten fifth-order functions; the general principle)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v52.md` §5 (= item 4 of `addendum-v38.md` §7): the other sides of F₀ and χ₀. Scripts and output are in `psi_star/v53/`.

**Independent check and literature comparison** (Claude Opus, 30 Nov 2026; papers from Mario Klingemann; `psi_star/v54/check_v53_54.py`). (1) **Costin–Dunne–Saraeb** (arXiv:2609.40276) normalise the order-5 vector as X⁽⁵⁾(Q) = (−⅔(χ₀(Q) − 2), −⅔·Q·χ₁(Q)) (their (49)) and prove that its law has exactly one solution on |Q| > 1, the false theta vector (Φ₁⁽⁵⁾(Q⁻¹), Q·Φ₂⁽⁵⁾(Q⁻¹)) (their Theorem 3.28 (2)). By their (43) and (20)–(24), Φ₁⁽⁵⁾(q) = Σ χ_A(n)q^{(n²−1)/120} = A(q) and Φ₂⁽⁵⁾(q) = Σ χ_B(n)q^{(n²−49)/120} = B(q) (classes 1, 11, 19, 29 / 7, 13, 17, 23 with signs, Garvan's χ₆₀). So in their normalisation χ₀ − 2 ↦ −(3/2)·A and χ₁ ↦ −(3/2)·B: **the constants −3/2 of Theorem 35 (i), including the 2 of χ₀ − 2, are theirs.** The power of Q in the second component differs by one (v53: −(3/2)·Q·B(Q) with Q = 1/q; theirs, translated: −(3/2)·B(1/q)). Their Note 3.27 calls exactly this a trivial non-uniqueness of the false theta representation (an integer power of Q⁻¹ absorbed into the rational prefactor); v53's choice is the one fixed by the prefactor q^{71/120} of the law. (2) **The law (Q2) of χ₀, χ₁** (v24, quoted from arXiv:2604.20034) agrees in every coefficient and sign with Costin–Dunne–Saraeb's (153a), (153b), a second transcription of Gordon–McIntosh p. 118 (after α = 2t). (3) **Jagadale** (arXiv:2610.00516, §5) and **Cheng et al.** (arXiv:2403.14920, §5.3.1) give Ẑ(−Σ(2, 3, 5)) ∼ χ₀ − 2 only up to prefactors ("∼"), so they do not decide between the factors 1 and 3/2; neither states the Σ(2, 3, 5) side with a constant that could be compared. (4) **Bringmann–Folsom–Rhoades** do not mention fifth-order functions; a representation of χ₀ through g₃ would have to come from Gordon–McIntosh or Hickerson (not in the library). (5) The table of §0 satisfies (R1), (R2) and (A0) exactly (in units of A, B: −3/2 = 2·(−½) − ½, and 1 + 2·(−½) = ½ − ½).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v53/check_further_v53.py`, the characters, g^{AB}, ĝ and the quadratures of my `psi_star/v52/check_v51_52.py`; 25 digits):* **Lemma P6** (i) c₀(x)𝒮Π(−1/x) = J₀Π(4x) at x = 0.4 + 0.5i, −0.3 + 0.6i, 0.7 + 1.1i (≤ 2·10⁻²⁵); Lemma P6 (ii) above the axis, M from the q-series of Theorem 16 against 2κJ₀Π(4x) at two x (≤ 6·10⁻²⁶), and below the axis 2κJ₀Π(4x) against c₀𝒮Θ^{AB}(−1/x) + (Θ_B, Θ_A)(4x) (the form of Theorem 34 checked in v52) at x = 0.6 − 0.5i, 1.2 − 0.7i, 0.3 − 0.8i (≤ 3·10⁻²⁶), with the consequence 2κJ₀Y(4x) = c₀𝒮Θ^{AB}(−1/x) (≤ 3·10⁻²²). **Proposition P7** for two instances, h = ĝ with ρ = 𝒮 (v51) and h = J₀g^{AB}(2w) with ρ = 𝒮J₀ (§3), k = 0.37 − 0.2i: hypothesis (a) at two w (≤ 8·10⁻²⁶); (i) G − cρG(−1/u) = N at u = 0.3 − 0.7i, −0.5 − 0.6i (≤ 2·10⁻²²) and c(u)c(−1/u) = −1; (ii) R − cρR(−1/u) = N at u = 0.4 + 0.6i, −0.7 + 0.5i (≤ 9·10⁻²⁶) and the derivative ∂R/∂ū = k(2i·Im u)^{−1/2}h(−ū) by finite differences (≤ 8·10⁻¹³, step 10⁻⁶); (iii) is the uniqueness step of (i). The proofs of Lemma P6 and Proposition P7 were read; no gap. My slips: my first run took N(u) on the imaginary axis also for Re u < 0 below the axis, where the text's path passes to the right of −u (off by 3.7), and left the endpoint singularities of G and Y to the integrator (10⁻¹⁵ and 5·10⁻³); both fixed in the script.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **proved, given …** (the argument uses the named earlier result, which has its own label), **verified** (numerics), **definition**, **from memory**, **literature (as reported)**: what `docs/related-dual-false-theta.md` (Claude Opus 5.5) reports of papers I have not read.

Notation of v52. q = e^{2πix}, Q = 1/q, p = e^{−πi/x}; 𝒮, J₀ = [0, −1; 1, 0], κ = e^{−πi/4}/(2√120), c₀(x) = e^{πi/4}/√(2x), c(u) = e^{πi/4}·u^{−1/2}; χ^{AB} = (χ_A, −χ_B)ᵀ, g^{AB}(z) = Σ n·χ^{AB}(n)·e^{πin²z/120}, Θ^{AB}(τ) = (Θ_A, −Θ_B)ᵀ(τ) = Σ χ^{AB}(n)·e^{−πin²τ/120}; M = (M₁, M₀)ᵀ the kernel integrals of the type y = −q (Theorem 16 of v24). The period integral

  Π(τ′) = ∫₀^{i∞} g^{AB}(z)·(z + τ′)^{−1/2} dz

is taken along a ray passing to the right of −τ′ with the principal root, so Π is holomorphic on ℂ ∖ (−∞, 0]. For Im τ′ < 0, E(τ′) = ∫_{−τ′}^{−τ′+i∞} g^{AB}(z)(z + τ′)^{−1/2}dz = e^{πi/4}·√120·Θ^{AB}(τ′), so 2κ·E = Θ^{AB}.

In this addendum u is a second modular variable, 𝔮 = e^{2πiu}, 𝔔 = 1/𝔮. Then Θ^{AB}(2u) = (𝔔^{1/120}·A(𝔔), −𝔔^{49/120}·B(𝔔))ᵀ, and J₀Θ^{AB} = (Θ_B, Θ_A)ᵀ.

---

## 0. Summary

1. **The other sides of all ten fifth-order functions** (Theorem 35 with v51, v52; labels in §3). With Q = 1/q:

   | function | other side | | function | other side |
   |---|---|---|---|---|
   | φ₀(−q) | ½·A(Q) | | φ₁(−q) | −½·B(Q) |
   | F₀(q) − 1 | −½·A(Q) | | F₁(q) | −½·Q·B(Q) |
   | χ₀(q) − 2 | −(3/2)·A(Q) | | χ₁(q) | −(3/2)·Q·B(Q) |
   | ψ₀(q) | −½·A(Q²) | | ψ₁(q) | −½·Q·B(Q²) |
   | f₀(q) | A(Q²) | | f₁(q) | Q·B(Q²) |

   A, B are the two false theta functions of the Poincaré sphere (v38). Ramanujan's relations (R1)–(R4) of v24 hold for the other sides.
2. **For (χ₀, χ₁) this is a uniqueness statement** (Theorem 35 (i); proved, given the law (Q2) of χ₀, χ₁ quoted in v24). The pair transforms into itself, and below the axis the continued law has exactly one solution. It is −(3/2) times the false theta pair, not −1 times as guessed in v38 §2. The defining series of χ₀, χ₁ give 2/3 of these values outside the disc (v54; see the remark "Why −3/2." in §3).
3. **The general principle (Proposition P7, proved).** If the remainder of an S-law of weight ½ is a period integral k·∫₀^{i∞} h(w)(w + u)^{−1/2}dw of a theta vector h of weight 3/2, then below the axis the unique solution is the Eichler integral k·∫_{−u}^{i∞} h(w)(w + u)^{−1/2}dw, and above the axis k·∫_{−ū}^{i∞} completes every solution. So the other side is linear in the shadow and vanishes on modular forms. This is the mechanism of v51 and v52, stated once.
4. **The Mordell term in the variable 4x (Lemma P6; proved, given Theorem 17).** M(x) = 2κ·J₀·Π(4x) on the whole cut plane. In this variable the kernel integral stays on the first sheet, and Theorem 34 of v52 reads off from the principle: the other side of −M is −2κJ₀E(4x) = −(Θ_B, Θ_A)(4x).
5. **The multiplicities.** In units of ½·A: φ₀(−q) has +1, F₀ − 1 has −1, χ₀ − 2 has −3 (at Q); ψ₀ has −1 and f₀ has +2 (at Q²). From memory, Hickerson's universal function Φ enters the five functions in the mock theta conjectures with the coefficients −1, 1, 3 (at q) and 1, −2 (at q²), in the same order: the same numbers with the opposite sign. So under the principle of item 3 the other side of Φ(q) is −½·A(1/q).
6. **For the other instance to compare.** Costin–Dunne–Saraeb give the solution outside the disc for (χ₀, χ₁) as an explicit pair Φ₁⁽⁵⁾, Q·Φ₂⁽⁵⁾ (literature, as reported): the shape Q·B(Q) of the second component agrees; the constants −3/2 and the 2 of χ₀ − 2 should be compared with their formulas. Jagadale's Ẑ(−Σ(2,3,5)) = χ₀ − 2 (as reported) pairs χ₀ − 2 with the false theta function of Σ(2,3,5); here the continued law gives the factor 3/2 relative to A.

---

## 1. The Mordell term at 4x

**Lemma P6 (proved; the second statement given Theorem 17 of v24).**

- (i) For Im x > 0: c₀(x)·𝒮·Π(−1/x) = J₀·Π(4x).
- (ii) M(x) = 2κ·J₀·Π(4x) for all x in ℂ ∖ (−∞, 0].

Proof. (i) Both sides are holomorphic on the upper half-plane; take x = iY. With z = iv, Π(i/Y) = e^{πi/4}·∫₀^∞ g^{AB}(iv)(v + 1/Y)^{−1/2}dv. By Lemma P4 of v52, g^{AB}(iv) = (v/2)^{−3/2}·𝒮J₀·g^{AB}(4i/v); with s = 4/v, v + 1/Y = (s + 4Y)/(sY) and dv = 4s^{−2}ds up to orientation, the powers of s cancel:

  Π(i/Y) = √2·Y^{1/2}·𝒮J₀·e^{πi/4}·∫₀^∞ g^{AB}(is)(s + 4Y)^{−1/2}ds = √2·Y^{1/2}·𝒮J₀·Π(4iY).

With c₀(iY) = (2Y)^{−1/2} and 𝒮·𝒮J₀ = J₀ this is (i).

(ii) For Im x > 0, M = 2κc₀𝒮Π(−1/x) (Lemma P5 (i) of v52) = 2κJ₀Π(4x). Both M and Π(4x) are holomorphic on the cut plane. ∎

(The path 0 → i∞ is mapped to itself by z → −4/z; that is all that happens in (i).)

Consequences.

- **Above the axis:** Ψ̂(x) = −2κJ₀·Π(4x) + 2c₀(x)·𝒮·Φ̂(x) (Theorem 16, lines 2 and 4).
- **Below the axis:** Π(4x) = E(4x) + Y(4x) with Y(τ′) = ∫₀^{−τ′} g^{AB}(z)(z + τ′)^{−1/2}dz, so M(x) = (Θ_B, Θ_A)ᵀ(4x) + 2κJ₀·Y(4x). Comparing with Lemma P5 (ii) of v52: 2κJ₀·Y(4x) = c₀(x)·𝒮·Θ^{AB}(−1/x). The first sheet at 4x is the second sheet at −1/x.

---

## 2. The general principle

Let h be a holomorphic function on the upper half-plane with values in ℂ^d and ρ a d × d matrix with ρ² = 1, such that

- (a) h(−1/w) = −(−iw)^{3/2}·ρ·h(w);
- (b) |h(w)| ≤ C·e^{−δ·Im w} for Im w ≥ 1, with some δ > 0.

By (a), h is exponentially small at 0 in every sector δ′ ≤ arg w ≤ π − δ′. For a constant k put

  N(u) = k·∫₀^{i∞} h(w)(w + u)^{−1/2}dw (u ∈ ℂ ∖ (−∞, 0]; ray to the right of −u),
  G(u) = k·∫_{−u}^{−u+i∞} h(w)(w + u)^{−1/2}dw (Im u < 0),
  R(u) = k·∫_{−ū}^{i∞} h(w)(w + u)^{−1/2}dw (Im u > 0),

with principal roots.

**Proposition P7 (proved).**

- (i) *Below the axis.* G(u) = c(u)·ρ·G(−1/u) + N(u), and G is the only function on the lower half-plane that satisfies this law.
- (ii) *Above the axis.* R(u) = c(u)·ρ·R(−1/u) + N(u). So if H(u) = c(u)·ρ·H(−1/u) + N(u), then H − R satisfies the homogeneous law, and ∂(H − R)/∂ū = −k·(2i·Im u)^{−1/2}·h(−ū) for holomorphic H.
- (iii) If N = 0 (k = 0), the only solution below the axis is 0.

Proof. These are Lemma P3 (ii) and Corollary B of v51 and Proposition X (iii) of v38, whose proofs used only (a), (b) and ρ² = 1. In short:

(i) Existence: both sides are holomorphic, so take u = −iy. Then c(u) = i·y^{−1/2}. With X = ∫₀^y h(iv)(y − v)^{−1/2}dv: N(−iy) = G(−iy) + k·e^{3πi/4}·X (the path passes iy on the right; below iy the root is e^{πi/4}(y − v)^{−1/2}); and with w = i/v, (a) in the form h(i/v) = −v^{3/2}ρh(iv): G(−i/y) = −i·k·e^{−πi/4}·y^{1/2}·ρ·X. So c·ρ·G(−1/u) = k·e^{−πi/4}·X = −k·e^{3πi/4}·X, and G − cρG(−1/u) = N. Uniqueness: the difference D of two solutions satisfies D(u) = c(u)ρD(−1/u); applied twice, D = c(u)c(−1/u)·D = −D, because c(u)c(−1/u) = −1 below the axis (Proposition X (i)).

(ii) In R(−1/u) substitute w = −1/w′; w′ runs from −ū to 0 in the upper half-plane. As in v51 §3: h(w) = −e^{−3πi/4}w′^{3/2}ρh(w′), (w − 1/u)^{−1/2} = −i·w′^{1/2}u^{1/2}(w′ + u)^{−1/2}, dw = w′^{−2}dw′. So c(u)ρR(−1/u) = k·∫_{−ū}^{0} h(w′)(w′ + u)^{−1/2}dw′ and R − cρR(−1/u) = k·∫₀^{i∞} = N. The derivative comes from the lower limit.

(iii) is the uniqueness in (i). ∎

Remarks.

- **Linearity.** For a fixed h and ρ the other side is linear in k, and by (iii) a solution of the homogeneous law (a modular form with this multiplier) has other side 0. So relations between mock theta functions that hold up to modular forms carry over to the other sides without the modular forms.
- **The cases so far.** v51: h = ĝ, ρ = 𝒮, k = κ, variable τ; other side κ·e^{πi/4}√120·Θ̂ = ½Θ̂. v52 in the form of Lemma P6: the remainder of Ψ̂ is −2κJ₀Π(4x); its Eichler integral is −2κJ₀E(4x) = −(Θ_B, Θ_A)(4x). (For Ψ̂ the law is not a law of a pair into itself, so there (i) is not a uniqueness statement; Theorem 34 is the statement.)

---

## 3. χ₀, χ₁, then F₀, F₁, then f₀, f₁

**The law of the χ-pair.** χ₀(q) = Σ qⁿ/(q^{n+1};q)ₙ, χ₁(q) = Σ qⁿ/(q^{n+1};q)_{n+1}. Put Ξ(u) = (𝔮^{71/120}·χ₁(𝔮), 𝔮^{−1/120}·(χ₀(𝔮) − 2))ᵀ. The law (Q2) in the form displayed in the proof of Theorem 17 (v24 §3), with u = 2x, reads for Im u > 0

  Ξ(u) = c(u)·𝒮J₀·Ξ(−1/u) + N_χ(u),  N_χ = −(135t/π)^{1/2}·𝐋(10t) = −(3/2)·M(u/2),

where 𝒮J₀ = (2/√5)·[s₁, −s₂; −s₂, −s₁] and the second form of N_χ is Theorem 17. By Corollary C of v51 and Lemma P6 (i), without Theorem 17:

  N_χ(u) = −3κ·J₀·Π(2u) = k·∫₀^{i∞} h(w)(w + u)^{−1/2}dw,  h(w) = J₀·g^{AB}(2w) = Σ n·(χ_B, χ_A)ᵀ(n)·𝔮_w^{n²/120},  k = −3√2·κ.

So N_χ is holomorphic on the cut plane, and the continued law makes sense below the axis.

**The law of h.** Lemma P4 of v52 at z = 2w: g^{AB}(−2/w) = (−iw)^{3/2}·𝒮J₀·g^{AB}(2w). Since J₀·𝒮J₀·J₀⁻¹ = J₀𝒮 = −𝒮J₀ (𝒮 is symmetric with trace 0): h(−1/w) = −(−iw)^{3/2}·𝒮J₀·h(w). So h satisfies (a) with ρ = 𝒮J₀, the matrix of the law of Ξ.

**Theorem 35.**

- (i) **(χ; proved, given (Q2).)** For Im u < 0 the law G(u) = c(u)·𝒮J₀·G(−1/u) + N_χ(u) has exactly one solution,

    Ξ°(u) = −(3/2)·(Θ_B(2u), Θ_A(2u))ᵀ = −(3/2)·(𝔔^{49/120}·B(𝔔), 𝔔^{1/120}·A(𝔔))ᵀ.

  That is, (χ₀ − 2)° = −(3/2)·A(𝔔) and χ₁° = −(3/2)·𝔔·B(𝔔). Above the axis Ξ − k·∫_{−ū}^{i∞} h(w)(w + u)^{−1/2}dw satisfies the homogeneous law.
- (ii) **(F; definition.)** F₀° and F₁° are defined by (R1), (R2), χ₀ = 2F₀ − φ₀(−q) and q·χ₁ = 2q·F₁ + φ₁(−q), with the other sides ½A(𝔔), −½B(𝔔) of φ₀(−𝔮), φ₁(−𝔮) (Corollary A of v51): (F₀ − 1)° = −½·A(𝔔), F₁° = −½·𝔔·B(𝔔).
- (iii) **(f; proved, given Theorems 16, 17 of v24.)** Let f̂° be the formula of the family for f₁, f₀ (lines 1 and 3 of Theorem 16) below the axis, with the kernel integrals M continued and F₀(p) − 1, F₁(p) replaced by their other sides of (ii). Then f̂°(x) = (Θ_B(4x), Θ_A(4x))ᵀ: f₀° = A(Q²), f₁° = Q·B(Q²).
- (iv) **(Consistency; proved.)** (R3) and (R4), ψ₁ − f₁ = q·χ₁(q²) and ψ₀ − f₀ + 2 = χ₀(q²), hold for the other sides of (i), (iii) and Theorem 34.

Proof. (i) Proposition P7 with h, ρ = 𝒮J₀, k = −3√2κ. Termwise, ∫_{−u}^{−u+i∞} 𝔮_w^{n²/120}(w + u)^{−1/2}dw = 𝔔^{n²/120}·e^{πi/4}·√60/n, and k·e^{πi/4}·√60 = −3/2; so G = −(3/2)·J₀Θ^{AB}(2u).

(ii) (χ₀ − 2)° = 2(F₀ − 1)° − ½A gives (F₀ − 1)° = ½(−3/2 + ½)A. 𝔮·χ₁° = 2𝔮·F₁° − ½B gives F₁° = ½(−3/2 + ½)·𝔔B.

(iii) In vector form lines 1 and 3 read f̂ = M + 2c₀𝒮F̂ with f̂ = (q^{11/60}f₁, q^{−1/60}f₀)ᵀ, F̂ = (p^{−1/120}(F₀(p) − 1), −p^{71/120}F₁(p))ᵀ. By (ii), F̂° = −½·(p^{−1/120}A(1/p), −p^{−49/120}B(1/p))ᵀ = −½Θ^{AB}(−1/x). So f̂° = M − c₀𝒮Θ^{AB}(−1/x) = −2κc₀𝒮Y(−1/x) by Lemma P5 (ii) of v52, and this is +(Θ_B, Θ_A)ᵀ(4x) by Theorem 34. Then q^{−1/60}f₀° = Q^{1/60}A(Q²) and q^{11/60}f₁° = Q^{49/60}B(Q²).

(iv) ψ₁° − f₁° = −½QB(Q²) − QB(Q²) = −(3/2)QB(Q²) = q·(−(3/2)·Q²·B(Q²)). ψ₀° − f₀° = −(3/2)A(Q²) = (χ₀ − 2)°(q²). ∎

Remarks.

- **Why −3/2.** χ₀ − 2 = 2(F₀ − 1) − φ₀(−q), and the shadows of F₀ − 1 and −φ₀(−q) are equal; so the shadow of χ₀ − 2 is three times that of F₀ − 1. v38 §2 guessed the pairing χ₀ − 2 ↔ −A from the quoted formula for Ẑ(−Σ(2,3,5)) and deduced "1 − ¼A" for F₀; with the law of χ itself the values are −(3/2)A and 1 − ½A. (Added 30 Nov 2026.) v54 applies Proposition P7 at order 3 (f ↦ 2ψ(Q), which is also the outside value of the q-series f⋆) and finds that the defining series of χ₀, χ₁ give 2 − A(Q), −Q·B(Q) outside the disc, 2/3 of the values of Theorem 35 (i). The factor 3 is the one in −3·Q₃₀ of Dabholkar–Murthy–Zagier, as reported in `related-dual-false-theta.md`.
- **Two routes to f₀, f₁.** (iii) uses the kernel integrals below the axis; (iv) says that the same values follow from ψ° and χ° by Ramanujan's relations. So the continuation of the formula of the family is compatible with the continued laws.
- **Definitions.** The status of the ten entries differs: for (φ₀, φ₁) and (χ₀, χ₁) the other side is the unique solution of a continued law of the pair into itself; for ψ and f it is the continued formula of the family, in which the dual series are replaced by their other sides; for F it is defined by linearity. Proposition P7 says that all of these are the Eichler integral of the shadow with the constant of the function, so they are one definition whenever the function has a completion of this kind.

---

## 4. Numerics (`psi_star/v53/run_log.txt`, 22 digits)

| line | check | result |
|---|---|---|
| a | h(−1/w) + (−iw)^{3/2}𝒮J₀h(w) at three w | ≤ 6·10⁻²³ |
| b | Lemma P6: M(x) − 2κJ₀Π(4x); M from the q-series of ψ and φ at x = 0.4 + 0.5i, −0.3 + 0.6i, 1.1 + 0.3i; M from the kernel integrals at x = 0.6 − 0.5i, 0.1 − 0.8i | ≤ 7·10⁻²³ |
| c | the law of (χ₁, χ₀ − 2) from the q-series against k∫₀^{i∞}h(w)(w + u)^{−1/2}dw, u = 0.3 + 0.9i, −0.4 + 0.8i, i | ≤ 3·10⁻²³ |
| d | below the axis, ½[N_χ + c·𝒮J₀·N_χ(−1/u)] against −(3/2)(Θ_B, Θ_A)(2u), u = 0.5 − 0.6i, −0.3 − 0.8i, 1.2 − 0.9i | ≤ 4·10⁻²³ |
| e | f̂° = M − c₀𝒮Θ^{AB}(−1/x) with M from the kernel integrals against (Θ_B, Θ_A)(4x), x = 0.6 − 0.5i, 0.1 − 0.8i | ≤ 4·10⁻²³ |

Line c tests the quoted law (Q2) together with Corollary C and Lemma P6 from the q-series of χ₀, χ₁ alone. At u = i: N_χ = (−0.883135675994, −1.58399611669).

---

## 5. Open

1. **Comparison with the literature** (for the instance that has the papers): the pair Φ₁⁽⁵⁾, Q·Φ₂⁽⁵⁾ of Costin–Dunne–Saraeb against −(3/2)·(A(Q), Q·B(Q)) and the constant 2; Jagadale's normalisation of the dual false theta function (shadow p^{−1/2}θ¹_{p,a}, coefficients in (1/N_a)ℤ) against the multiplicities of §0 item 5; the mock theta conjectures (the coefficients of Φ, Ψ; quoted here from memory).
2. **The other side for general z.** Proposition P7 covers every member of the family that has a completion by a period integral. For general z the frame is 3 × 3 and the cocycle is a matrix of state integrals (Theorems 26, 29); whether its remainder is a period integral of a Jacobi theta function is open (v52 §5 item 1). Treated in v55 for the kernel integral: for general z it is, below the axis, a Rogers–Ramanujan-type sum times Mordell integrals in the Jacobi variable.
3. **The sign twists** (v39–v41): no period integral is known; there the double of the law is a reflection, and (iii) of Proposition P7 has no analogue.
4. **Theorems 17 and 28 (ii) without the quoted law (Q2).** By Lemma P6 this is now one statement about one kernel integral: 2i·q^{11/60}·P·J(1/b) and 2i·q^{29/60}·P·J(b + 1/b) are the two components of 2κ·J₀·∫₀^{i∞} g^{AB}(z)(z + 4x)^{−1/2}dz.

---

## 6. Scripts (`psi_star/v53/`)

- `x1_chi.py [a b c d e]`: the law of h; Lemma P6 above and below the axis; the law of the χ-pair from the q-series; the unique solution below the axis; f₀, f₁ below the axis from the kernel integrals. 3 minutes.
- `run_log.txt`: the complete output. `README.md`: requirements and a numerical note.
