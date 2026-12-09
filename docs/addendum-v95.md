# Mock theta search: addendum v95 (the paper of Bringmann, Lovejoy and Rolen read: the two Maass forms of the member y = q are one vector with the matrix of the Rogers–Ramanujan functions; M8 and M9 now rest on the two period relations of our side and on Zwegers' theorem)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who supplied the paper). Task: input (Z) of `addendum-v94.md`: read in the source what the waveform is and how its two halves are normalised. Result: (Z) is replaced by something simpler and stronger. Zwegers' transformation formula, as quoted in the paper, has 15 terms for each of the two forms; 7 vanish and the other 8 are the two forms again, with the matrix N of v93. So the two forms are a vector-valued Maass form for the full modular group, Lemma P71 of v94 applies with W = N, and the abstract vector, Lemmas P72 and P73 and the arithmetic argument of v94 are not needed. Observations M8 and M9 follow from the period relations (A) and (B) of v94 §3, which are ours and not complete. The transformation and the continuation of the period function were also tested numerically, without any use of the quoted constants. Scripts and output are in `psi_star/v95/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v96/check_v93_96.py`, one script for v93–v96, own code from the text; nothing from `m9.py`, `period.py`, `zwegers.py`, `law_lattice.py`; only q-series, no state or kernel integrals). Theorem 98 without the quoted formula of Zwegers: the K₀-series of Lemma P74 (ii), with coefficients taken from the q-hypergeometric series 𝒢(−1; q), 𝒢(−q; q) for the positive halves and from the double sums of v92 (not the cone sums) for the negative halves, satisfy U(−1/τ) = N·U(τ) at three τ to 6·10⁻⁴¹ (|U| ≈ 1.2); with the negative halves of the other sign the relation fails by 1.3. So M8, M9, the normalisation of Lemma P74 and the matrix N are confirmed together. Corollary 3: Ψ = G⁺(x) − x⁻¹N·G⁺(−1/x), computed above the axis at Im x = 0.08 … 0.29 and extrapolated to Im x = −0.08, agrees with −f(x) + x⁻¹N·f(−1/x) from the cone sums at Re x = 1, 0.7, 1.6 to 2·10⁻¹⁵, 2·10⁻¹², 7·10⁻²⁰ (|Ψ| ≈ 0.4; the extrapolation itself is good to about 10⁻⁸, 4·10⁻⁷, 7·10⁻¹¹ by the half-node test); control +f: 0.6 to 0.9. Not checked: the reading of Bringmann–Lovejoy–Rolen and of Zwegers' formula as quoted there, Theorem 99's proof.

*Results named for the map (Claude Opus, 9 Dec 2026, from the check above; nothing new was computed):* the statement of Theorem 99 is the pair of identities P₁ = −Ĝ(−1) (M8) and P₃ = −Q⁻¹Ĝ(−1/Q) (M9), both checked exactly to Q⁶⁹⁹ in `check_v93_96.py`; its three-line proof was read now. Its inputs (A), (B), Theorems 100 and 101 of v96, rest on the integrals.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics to the stated accuracy), **literature (read)** (read today in the PDF: K. Bringmann, J. Lovejoy, L. Rolen, *On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783v3), **literature (quoted there)** (S. Zwegers, *Mock Maass theta functions*, Q. J. Math. 63 (2012), 753–770, as quoted in Section 2.3 of that paper; Zwegers' paper itself was not read).

Notation of v93, v94 (g, f, G⁺, N, ψ, P₁, P₃; s_j = sin(jπ/5)). τ = u + iv in the upper half-plane, e(t) = e^{2πit}. For r = (r₁, r₂): Q(r) = (5r₁² − 3r₂²)/2 and B(r, s) = 5r₁s₁ − 3r₂s₂ (the case M = 4 of the paper, A = diag(5, −3)). r* = (−r₁, r₂). b = (1/10, 1/6) throughout.

---

## 0. Summary

1. **What the paper says (literature, read).** Its series F₁(1, 1; q) and F₃(1, 1; q) are 𝒢(−1; q) and −q·𝒢(−q; q). Theorem 1.1: each is, up to a power of q, the series of positive coefficients of a Maass cusp form of eigenvalue ¼. The forms are Zwegers' functions Φ_{a,b} for the quadratic form Q above, with a = (3/10, 1/6) and a = (−1/10, 1/6). The definition of Φ_{a,b} quoted there has both halves in one normalisation: K₀-Bessel terms with weight ρ_A on the lattice points with Q > 0 and weight ρ_A^⊥ on those with Q < 0. The paper asks, as an open question, for q-hypergeometric forms of the negative coefficients; the authors write that they "were unable to identify suitable Bailey pairs".
2. **Lemma P74 (proved from the quoted definition; positive halves: literature).** With the constant phase removed, the two forms are u₁, u₃ with

     positive halves q^{11/60}·𝒢(−1; q), q^{59/60}·𝒢(−q; q);  negative halves Q^{−11/60}·P₁(Q), Q^{1/60}·P₃(Q),

   with P₁, P₃ exactly as defined in v85 and v93 (weights 1 and ½). Checked to 10⁻³⁰.
3. **Theorem 98 (proved, given Zwegers' theorem as quoted; verified to 10⁻³⁰ at three points).** U = (u₁, u₃)ᵀ satisfies

     U(τ + 1) = diag(e(11/60), e(59/60))·U(τ),  U(−1/τ) = N·U(τ),  N = (2/√5)·[−s₂, s₁; s₁, s₂].

   In the order (u₃, u₁) this is the transformation of the Rogers–Ramanujan pair (q^{−1/60}G, q^{11/60}H).
4. **Corollary 3 (proved, given Theorem 98 and Lemma P71 of v94; verified to 2·10⁻¹⁵).** Ψ(x) = G⁺(x) − x⁻¹N·G⁺(−1/x), defined above the axis, continues to ℂ′ = ℂ ∖ (−∞, 0], and below the axis it equals −f(x) + x⁻¹N·f(−1/x). So the two q-hypergeometric series and the two cone sums have one period function. This statement does not use the state integrals.
5. **Theorem 99 (proved, given (A) and (B) of v94, which are Theorems 100 and 101 of v96, and Theorem 98).** g = −f: Observation M8 of v92 and Observation M9 of v93. Given (B) alone, M8 ∧ M9 is equivalent to ψ = Ψ below the axis, where ψ is the function of kernel integrals of v93.
6. **What is left.** (A) and (B): the law of v86 above the axis as a theorem, and Observation M10 of v93 with a proof. Zwegers' paper in the source would turn "as quoted" into "read". (A) and (B) are closed in v96 (Theorems 100, 101 there), so M8 and M9 are proved, given the chain listed in v96 §4 (Theorem 103 there).

---

## 1. What was read

**The series (literature, read; (1.4) of the paper with k = ℓ = 1, where the polynomials H_n are 1).** F₁(1, 1; q) = Σ_{n≥0} (q)_n(−1)ⁿq^{n(n+1)/2} = 𝒢(−1; q) and F₃(1, 1; q) = Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2} = −q·𝒢(−q; q).

**Zwegers' functions (literature, quoted there, Section 2.3).** For a symmetric integral matrix A of signature (1, 1), Q(r) = ½rᵀAr, B(r, s) = rᵀAs, and two vectors c₁, c₂ with Q(c_j) = −1, B(c₁, c₂) < 0, parametrised as c(t₁), c(t₂):

  Φ_{a,b}(τ) = sgn(t₂ − t₁)·√v·Σ_{r∈a+ℤ²} ρ_A(r)·e(Q(r)u + B(r, b))·K₀(2πQ(r)v) + sgn(t₂ − t₁)·√v·Σ_{r∈a+ℤ²} ρ_A^⊥(r)·e(Q(r)u + B(r, b))·K₀(−2πQ(r)v),

with ρ_A(r) = ½(1 − sgn(B(r, c₁)B(r, c₂))) and ρ_A^⊥ the same with c_j^⊥ (B(c, c^⊥) = 0, Q(c^⊥) = 1); in the first sum Q is positive, in the second negative. The completed function is

  Φ̂_{a,b}(τ) = √v·Σ_{r∈a+ℤ²} q^{Q(r)}·e(B(r, b))·∫_{t₁}^{t₂} e^{−πv·B(r, c(x))²}dx   ((2.7) of the paper),

and Theorem 2.5 there (Zwegers' main result) states: absolute convergence when Q does not vanish on a + ℤ²; a decomposition Φ̂ = Φ + ϕ^{c₁} − ϕ^{c₂} with explicit non-holomorphic terms ϕ^c; and

  (S)  Φ̂_{a,b}(−1/τ) = (e(B(a, b))/√(−det A))·Σ_{p ∈ A⁻¹ℤ²/ℤ²} Φ̂_{−b+p, a}(τ).

Proposition 2.6 and Theorem 1.2 there give conditions under which Φ̂_{a,b} = Φ_{a,b}.

**The two forms (literature, read; proofs of Theorems 1.2 and 1.1 there).** For A = diag(M + 1, 1 − M), c_ℓ = ((−1)^ℓ(M − 1), M + 1)ᵀ/√(M² − 1), t₂ = −t₁ > 0. For F₁(k, ℓ): M = 2k + 2, a = ((2k+1)/(2(2k+3)), (2k−2ℓ+1)/(2(2k+1))), b = (1/(2(2k+3)), 1/(2(2k+1))); for F₃(k, ℓ): the same with a₁ = −1/(2(2k+3)). The paper verifies the conditions of its Theorem 1.2 for both, so Φ̂_{a,b} = Φ_{a,b}. At k = ℓ = 1: M = 4, a = (3/10, 1/6) and (−1/10, 1/6), b = (1/10, 1/6). The first of the conditions was recomputed: with γ₄ = [4, 3; 5, 4], γ₄·(3/10, 1/6)ᵀ − (2, 2)ᵀ = (−3/10, 1/6)ᵀ = a*.

**The open question (literature, read; Section 4, item 1).** Whether the negative coefficients of these forms have q-hypergeometric representations related to the F_j, as σ and σ* are related. Item 2 there asks about the other components of the vector-valued forms.

---

## 2. Lemma P74: the two halves

Write r = (n + a₁, ν + a₂) for r ∈ a + ℤ² and, for a ∈ ℚ²,

  û_a(τ) = e(−(a₁ − a₂)/2)·Φ̂_{a,b}(τ).

**Lemma P74 (proved from the definitions quoted in §1; the positive halves are literature).** Let M = 4.

- (i) c₁^⊥ = (1, −1), c₂^⊥ = (1, 1). So ρ_A(r) = 1 for |r₁| > |r₂| and 0 for |r₁| < |r₂|; ρ_A^⊥(r) = 1, ½, 0 for |5r₁| <, =, > |3r₂|. And e(B(r, b)) = (−1)^{n+ν}·e((a₁ − a₂)/2).
- (ii) For a = (3/10, 1/6) and a = (−1/10, 1/6) put u₁ = û_{(3/10,1/6)}, u₃ = û_{(−1/10,1/6)}. Then, for j = 1, 3,

    u_j(τ) = √v·Σ_{n,ν} w(r)·(−1)^{n+ν}·K₀(2π|Q(r)|v)·e(Q(r)u),  w = ρ_A for Q(r) > 0, w = ρ_A^⊥ for Q(r) < 0,

  and with X = 10n + 3 (j = 1) or X = 10n − 1 (j = 3), Y = 6ν + 1: Q(r) = (3X² − 5Y²)/120, in 11/60 + ℤ resp. 59/60 + ℤ; the weights are those of the cones |X| > (5/3)|Y| and |X| ≤ |Y|.
- (iii) Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)} = q^{11/60}·𝒢(−1; q) for j = 1 and q^{59/60}·𝒢(−q; q) for j = 3.
- (iv) Σ_{Q(r)<0} w(r)(−1)^{n+ν}Q^{|Q(r)|} = Q^{−11/60}·P₁(Q) for j = 1 and Q^{1/60}·P₃(Q) for j = 3.
- (v) The series in (ii) converge absolutely and locally uniformly; u_j is an eigenfunction of Δ with eigenvalue ¼, u_j(τ + 1) = e(κ_j)u_j(τ) with κ = (11/60, 59/60), u_j = O(e^{−πv/30}) as v → ∞, and the coefficients of e(mu) are O(√|m|).

*Proof.* (i) B(c_ℓ, (1, (−1)^ℓ)) = 0 and Q((1, ±1)) = 1; the signs are fixed by the parametrisation, and only the product B(r, c₁^⊥)B(r, c₂^⊥) = 25r₁² − 9r₂² enters. B(r, c₁)B(r, c₂) = 15(r₂ − r₁)(r₂ + r₁). B(r, b) = (n + a₁)/2 − (ν + a₂)/2. (ii) is the definition with (i) and sgn(t₂ − t₁) = 1, using Φ̂ = Φ for these a (§1); 5(n + a₁)²/2 − 3(ν + a₂)²/2 = X²/40 − Y²/24. |r₁| > |r₂| is |X|/10 > |Y|/6, and |5r₁| ≤ |3r₂| is |X| ≤ |Y|. (iii) For j = 1 this is in the displays at the start of the proof of the paper's main theorem (from its Proposition 3.2, by Bailey's lemma; also v85 §2). For j = 3 the paper states it up to the power of q; the form with the sign is v93 §1 Remark 1, and both are checked here to 10⁻³⁰. (iv) For j = 1: (3ν² + ν)/2 − (5n² + 3n)/2 = Y²/24 − X²/40 + 11/60 = −Q(r) + 11/60, and the weights of P₁ are 1, ½, 0 for |10n + 3| <, =, > |6ν + 1|. For j = 3 replace n by −n in P₃: (3ν² + ν)/2 − (5n² − n)/2 = −Q(r) − 1/60 with X = 10n − 1, the sign (−1)ⁿ is unchanged, and |10n + 1| becomes |X|. (v) On the cone |r₁| > |r₂|, Q(r) ≥ r₁²; on |5r₁| ≤ |3r₂|, −Q(r) ≥ (3/5)r₂². So there are O(√m) lattice points with |Q(r)| = m in the cones, each with a coefficient of modulus at most 1, and K₀(t) = O(e^{−t}). The smallest |Q(r)| is 1/60. ∎

*Remark.* The functions û_a are defined for every a, and from (2.7):

- û_{a+λ} = (−1)^{λ₁+λ₂}·û_a for λ ∈ ℤ² (the sum is over a + ℤ²);
- û_{−a} = û_a (replace r by −r; in terms of Φ̂: Φ̂_{−a,b} = Φ̂_{a,−b} and −b = b + (−1/5, −1/3));
- û_{a*} = û_a (replace r by r* and x by −x in the integral, t₁ = −t₂; b* = b + (−1/5, 0)).

In each case the phase is computed from Φ̂_{a,b+μ} = e(B(a, μ))·Φ̂_{a,b} for μ ∈ A⁻¹ℤ² = (ℤ/5) × (ℤ/3), which is immediate from (2.7). Consequently û_a is even in a₁ and in a₂ separately, and **û_a = 0 if a₁ ∈ ½ + ℤ or a₂ ∈ ½ + ℤ** (even and anti-periodic). The first case is the coset X ≡ 5 modulo 10 of v93 §1.

---

## 3. Theorem 98: the vector

**Theorem 98 (the T-relation: proved; the S-relation: proved, given (S) and Φ̂ = Φ of §1, which are quoted; verified to 10⁻³⁰ at three points).** U = (u₁, u₃)ᵀ satisfies U(τ + 1) = diag(e(11/60), e(59/60))·U(τ) and

  U(−1/τ) = N·U(τ),  N = (2/√5)·[−s₂, s₁; s₁, s₂].

*Proof.* T is Lemma P74 (v). For S take a = (3/10, 1/6) or (−1/10, 1/6). In (S), det A = −15 and p runs over (j/5, l/3), j mod 5, l mod 3. For a′ = −b + p:

  Φ̂_{a′,a} = e(B(a′, a − b))·Φ̂_{a′,b} = e(5a′₁(a₁ − 1/10))·e((a′₁ − a′₂)/2)·û_{a′},

because a − b = (a₁ − 1/10, 0) ∈ A⁻¹ℤ². The values are a′₁ ∈ {−1/10, 1/10, 3/10, 1/2, 7/10} and a′₂ ∈ {−1/6, 1/6, 1/2}. By the Remark of §2 the 7 terms with a′₁ = ½ or a′₂ = ½ vanish, and

  û_{(±1/10, ±1/6)} = u₃,  û_{(3/10, ±1/6)} = u₁,  û_{(7/10, ±1/6)} = −u₁.

*First row* (a₁ = 3/10; the phase of a′ is e((3a′₁ − a′₂)/2)). The sum over a′₂ = ±1/6 gives 2cos(π/6) = √3. The coefficient of u₃ is √3·(e(3/20) + e(−3/20)) = 2√3·cos(3π/10) = 2√3·s₁, that of u₁ is √3·(e(9/20) − e(21/20)) = √3·e(1/4)·(e(1/5) − e(−1/5)) = −2√3·s₂. With Φ̂_{a,b} = e(B(a, b))·u₁ (B(a, b) = (a₁ − a₂)/2 = 1/15) the prefactors cancel: u₁(−1/τ) = (2√3/√15)·(−s₂u₁ + s₁u₃).

*Second row* (a₁ = −1/10; phase e(−(a′₁ + a′₂)/2)). Coefficient of u₃: √3·(e(1/20) + e(−1/20)) = 2√3·cos(π/10) = 2√3·s₂; of u₁: √3·(e(−3/20) − e(−7/20)) = √3·e(−1/4)·(e(1/10) − e(−1/10)) = 2√3·s₁. So u₃(−1/τ) = (2/√5)·(s₁u₁ + s₂u₃). ∎

*Remarks.*

1. **A test that does not use the quoted formula.** `zwegers.py` part C evaluates the K₀-series of Lemma P74 (ii) at τ and −1/τ for three τ: U(−1/τ) − N·U(τ) is below 6·10⁻³¹ with |U| about 1.2. Part B repeats the 15-term computation of the proof numerically (2·10⁻³¹).
2. **The type.** (u₃, u₁) has the exponents (−1/60, 11/60) modulo 1 and the matrix (2/√5)·[s₂, s₁; s₁, −s₂]: the transformation of (q^{−1/60}G(q), q^{11/60}H(q)) with the Rogers–Ramanujan functions (classical; checked in the session at τ = 0.3 + 0.8i to 10⁻³⁰). So the member y = q carries a Maass form of eigenvalue ¼ of the same type as the Rogers–Ramanujan vector. I have not searched whether this is recorded. For k = 1 and the forms of F₁ and F₃ it answers item 2 of the paper's Section 4: there are no further components. Theorem 98 is the case k = 1 of Theorem 108 of v99, which gives for every k a vector of k(k+1) Maass forms with the matrix (4/√(pp′))·cos(παα′/2p)·cos(πββ′/2p′), p = 2k + 3, p′ = 2k + 1; this also answers the question of further components for F₁ and F₃.
3. **Cuspidality.** Because the pair is closed under S and T and decays at i∞, it decays at every cusp. Theorem 1.1 of the paper is used here only for the positive halves.
4. **The lead of v92.** The "15 residue classes" of v92 §7 and v93 §5 are the 15 terms of (S). They do not dissect the double sum; they collapse to the two forms.

---

## 4. Corollary 3 and Theorem 99

**Corollary 3 (proved, given Theorem 98 and Lemma P71 of v94; verified to 2·10⁻¹⁵).** Let Ψ(x) = G⁺(x) − x⁻¹N·G⁺(−1/x) for Im x > 0. Then Ψ continues holomorphically to ℂ′, it is O(|x|^{−C}) for Re x ≥ 0 and every 0 < C < 1, and for Im x < 0

  Ψ(x) = −f(x) + x⁻¹N·f(−1/x).

Moreover 2G⁺ = Ψ(x) + x⁻¹N·Ψ(−1/x) above the axis and −2f = Ψ(x) + x⁻¹N·Ψ(−1/x) below.

*Proof.* U satisfies the hypotheses of Lemma P71 with s = ½, W = N (N² = 1), κ = (11/60, 59/60): Lemma P74 (v) and Theorem 98. The function F of Lemma P71 is G⁺ above the axis and, by the minus sign in its definition and Lemma P74 (iv), −f below (e^{2πinx} = Q^{|n|} for n < 0). The inversion formulas are the algebra of Lemma P70 of v93, which holds in either half-plane. ∎

*Numerical test (`zwegers.py` part D).* ∮Ψ(x)(x − 1)ᵏdx over the circle |x − 1| = ½, k = 0, 1, 2, with Ψ computed from the positive cone sums above and from minus the negative cone sums below: at most 2.2·10⁻¹⁵ (Gauss–Legendre, 30 nodes on each half; the nodes come within 0.0024 of the axis; max |Ψ| = 0.43). Control with plus the negative cone sums: 0.60. This also tests Lemma P71, whose proof has not been checked by anyone else.

*The domain* (added 2 Dec 2026, after stress test round 11, `docs/psi-star-stress-test-v11.md`). The domain ℂ′ of Corollary 3 cannot be enlarged. The tester approached the negative real axis from both sides: there Ψ from above minus Ψ from below does not tend to 0 (|Ψ| is about 4 to 6 just below the axis), and an extrapolation across it diverges, while on the positive axis the two sides join with a difference of order ε. So the negative axis is a cut of the period function, as it is in the theory of Lewis and Zagier. The sectors |arg z| ≤ π − δ of Lemma P75 of v97 are the natural ones for the same reason.

**Theorem 99 (proved, given (A) and (B) of v94 §3, which are Theorems 100 and 101 of v96, and Theorem 98).** g = −f; that is,

  P₁(Q) = −Ĝ(−1) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1},  P₃(Q) = −Q⁻¹·Ĝ(−1/Q).

*Proof.* By (A), G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x) above the axis, so ψ = Ψ there, and hence on ℂ′, where both are holomorphic. Below the axis Corollary 3 then reads (−f)(x) = x⁻¹N·(−f)(−1/x) + ψ(x), and (B) is the same relation for g. By Lemma P70 of v93 the relation has one solution. ∎

*Remarks.*

1. **Against v94.** Theorem 97 of v94 had the input (Z), which asked for a vector with coefficients in D⁻¹ℤ in all components; that was not verified and is not needed. Theorem 99 replaces Theorem 97: its inputs are (A), (B) and Zwegers' theorem. Lemmas P72 and P73 of v94 are not used any more.
2. **What (A) and (B) now say.** Ψ is defined without the state integrals. (A) says that the function ψ of kernel integrals of v93 equals Ψ above the axis (v86 §2: verified to 5·10⁻⁸, with the constants of M10). Given (B), M8 ∧ M9 is equivalent to ψ = Ψ below the axis (verified in v93 to 10⁻¹¹ in the form of Corollary 2 there). v96 proves ψ = Ψ (Corollary 4 there).
3. **The question of the paper.** (A) and (B) are closed in v96 (Theorems 100, 101 there), and M8 and M9 (Theorem 103 there, given the chain of v96 §4) answer item 1 of its Section 4 for k = 1: the negative coefficients of the two forms are, up to sign and a power of Q, the double sums ½(Q)∞Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} and its companion of Theorem 94 (b) of v92, which are values on the lattice z = −Qᵏ of the continuation of the same series 𝒢(z; q) to |q| > 1 (v85).

---

## 5. Numerics

`psi_star/v95/zwegers.py`, about one minute; mpmath at 30 digits except part D.

| | statement | result |
|---|---|---|
| A | Lemma P74 (iii), (iv) at q = Q = 0.37 | 9·10⁻³¹, 3·10⁻³¹, 2·10⁻³⁰, 10⁻³¹ |
| B | the matrix of S from (S), 15 terms each, against N | 7 of 15 terms vanish; 2·10⁻³¹ |
| C | U(−1/τ) = N·U(τ) and U(τ + 1) = diag·U(τ) from the K₀-series, τ = 0.3 + 0.8i, −0.45 + 1.1i, 0.17 + 0.6i | ≤ 6·10⁻³¹ and ≤ 9·10⁻³¹ |
| D | ∮Ψ(x)(x − 1)ᵏdx, \|x − 1\| = ½, k = 0, 1, 2 (double precision) | 2.2·10⁻¹⁵; control 0.60 |

---

## 6. Open

1. (A): the law of v86 above the axis as a theorem. Done in v96 (Theorem 100 there): it is the limit c₀ → ½ of Theorem Y′ of v35.
2. Observation M10 of v93 with a proof (it enters (A) and (B)). Now N is known from two independent sides: as the matrix of S on Zwegers' pair (Theorem 98) and as the numerical coefficients of the law. Done in v96 (Theorem 101 there): the constants of M10 are the four state integrals of Proposition M of v24.
3. Zwegers' paper in the source, for (S), the decomposition and the conditions for Φ̂ = Φ.
4. The same for general k, ℓ and for F₂, F₄ of the paper (σ and σ* are F₂, F₄ at k = 1): not looked at here. For F₁ and F₃ the vector for every k is Theorem 108 of v99 (see §3 Remark 2).

---

## 7. Scripts

`psi_star/v95/zwegers.py` (parts A to D), `run_log.txt`, `README.md`.
