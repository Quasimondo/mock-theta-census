# Mock theta search: addendum v233 (ψ₁ and ψ₀ at every root of unity of odd order, and where the amplitude A of v231 vanishes. Along the radius at ζ = e^{2πih/m}, m odd, ψ₁ is the growing unit (π/(mt))^{1/2}e^{π²/(60m²t)} times one entry of the Rogers–Ramanujan representation at a matrix that depends on h/m, plus O(1). The entry depends on h, m modulo 5 only: it is 0 exactly when 5 | m and h ≡ ±2 (mod 5). With Theorem 241 this gives part 3 of the conjecture of 16 Dec and the exact size of the amplitude)

Session of 17 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v232.md`. Task: the open point of v231 §9 (part 3 of the conjecture of the second instance of 16 Dec): at z = 1 the amplitude A(h/m) vanishes exactly when 5 | m and h ≡ ±2 (mod 5), and ψ₁ is bounded there.

**Independent check** (Claude Opus, 17 Dec 2026, `psi_star/v233/check_v233.py`, output in `run_log_check_v233.txt`; 27 checks, all passed; own code throughout, nothing from `cusps.py`). All proofs were read line by line, with the eight points of §6.4; no gap. By hand: **Lemma P306** (b), both scalars (diag(e(11/60), e(−1/60)) = e(1/6)·ϱ(T)^{−1}, diag(e(−1/120), e(−49/120)) = e(−1/24)·ϱ(T)^{−2}); (c), the turned ray (no pole of the kernel between the rays, Re(αu²) > 0 in between) and the bound 2/c; (d), S·T^{−2}·S^{−1} = γ₂, ι(γ₂^{−k}) = γ₂^{k}, and that the product of the principal roots is the principal root of 1 − 2kx. **Lemma P307** (c): both decompositions modulo 5, D·T·D^{−1} = T⁴, diag(3, 2) = −D. **Theorem 244**: the descent (|m − 2kh′| ≤ |h′| < m/2, odd, so no cusp 0 or ∞ before the end), the boundedness of the terms B_i, x_n, y_n, t_n, |p_n| and |E(t)|, γ = ι(g)^{−1}·S, the reading of the table (hc ≡ 1 mod 5 when 5 | m), and that the other solutions (c + 2jm, d − 2jh) change ϱ(γ)(1, 0)ᵀ by a unit. **Corollary 98**: the division by (π/(mt))^{1/2}e^{π²/(60m²t)}, β = √5/φ and β^{−1/2} = (2/√5)·s₂. Numerically: the law of **Lemma P306** (a) with my own q-series and my own Mordell integrals at five new points of ℍ (defects ≤ 2·10⁻⁴⁰; this also tests the signs of the second row); (c): the kernel minimum 0.6568 on |Z| ≤ 60, and |M₁|, |M₀| ≤ 2.0000 at 56 points down to Im x = 10⁻⁹. **Lemma P307**: the relations; (c) at all 846 matrices of SL₂(ℤ) with entries in [−9, 9] (v233: 372 with entries in [−6, 6]), with ϱ built by my own word decomposition, checked to be a homomorphism up to scalars; and that ϱ(g) depends on g mod 5 up to a scalar. **Theorem 244** as a statement about the vector, which v233 tests only in modulus: at 12 cusps not used there (3/7, 2/9, 4/11, 6/13, 1/15, 7/15, 4/17, 2/21, 3/25, 11/25, 8/35, 12/35), with γ computed here, |det[Ψ̃(x), ϱ(γ)(1, 0)ᵀ]| stays between 0.47 and 1.27 and does not change when m²t is halved from 0.06 to 0.03, while |E| grows from about 300–660 to 6 500–14 600; the moduli |ψ₁|/|E|, |ψ₀|/|E| agree with the table to 5·10⁻⁴ there. **Corollary 98** (a) with my own A and |𝔤| (the modulus of 𝔤 does not depend on the branches) at all 423 fractions with odd m ≤ 45 (v233: m ≤ 35), largest difference 3·10⁻³⁷; A(h/m; 1) = 0 to 10⁻³⁰ exactly at the 60 fractions with 5 | m, h ≡ ±2 (mod 5), odd m ≤ 55. My slips: none in the results; two unused lines in a first version of the word decomposition were removed before the run.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**.

Notation. x in the upper half-plane ℍ, q = e^{2πix}, t = −2πix (Re t > 0), y = −1/x, p = e^{πiy} = e^{−πi/x}; e(s) = e^{2πis}; q^s means e(sx) and p^s means e^{πisy}. ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n = F(1; q), ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n = q·F(q; q), φ₀(q) = Σ q^{n²}(−q; q²)_n, φ₁(q) = Σ q^{(n+1)²}(−q; q²)_n (Ramanujan's fifth-order functions). s₁ = sin(π/5), s₂ = sin(2π/5), φ = (1 + √5)/2 (the golden ratio; φ₀, φ₁ with an index are the functions). The vectors

    Ψ̃(x) = (q^{11/60}·ψ₁(q), q^{−1/60}·ψ₀(q))ᵀ,    Φ̃(y) = (p^{−1/120}·φ₀(−p), p^{−49/120}·φ₁(−p))ᵀ,    M(x) = (M₁, M₀)ᵀ,

with M₁, M₀ the kernel integrals of Theorems 16, 17 of `docs/zfamily-theorems-v1.md` (called [Z] below). Matrices: S = (0 −1; 1 0), T = (1 1; 0 1), γ₂ = (1 0; 2 1) = S·T^{−2}·S^{−1}, acting on ℍ by Möbius maps; ι(g) = (a −b; −c d) for g = (a b; c d) (conjugation by diag(1, −1)); j(g, x) = cx + d. The Rogers–Ramanujan representation is

    ϱ(T) = diag(e(−1/60), e(11/60)),    ϱ(S) = 𝒮 = (2/√5)·(s₂ s₁; s₁ −s₂).

𝔤, A, w, y of v231 are used in §4 only (there y = φ^{−1/m}). C denotes constants that do not depend on t.

---

## 0. Summary

1. **Theorem 244** (proved, given Theorems 16, 17 of [Z]; §3; *23 Dec 2026: proved in Lean without that given, through the bilateral vector and Lemma P315 of `docs/addendum-v236.md`; `MockTheta.N15.n15_t244`, see `docs/lean-review.md`*). Let m be odd, gcd(h, m) = 1, ζ = e(h/m), let c be even and d such that md + hc = 1, and γ = (−h −d; m −c). As t → 0⁺:

       ψ₁(ζe^{−t}) = E₁(t)·ϱ(γ)₁₁ + O(1),    ψ₀(ζe^{−t}) = E₀(t)·ϱ(γ)₂₁ + O(1),
       |E₁(t)| = e^{11t/60}·(π/(mt))^{1/2}·e^{π²/(60m²t)},    |E₀(t)| = e^{−t/60}·(π/(mt))^{1/2}·e^{π²/(60m²t)}.

   The error is O(1), not a relative error: the identity behind it is exact.
2. **The entries** (Lemma P307; classical facts with proofs; §2). ϱ factors through PSL₂(𝔽₅) up to scalars, and

   | h/m, m odd | \|ϱ(γ)₁₁\| (ψ₁) | \|ϱ(γ)₂₁\| (ψ₀) |
   |---|---|---|
   | m ≡ ±1 (mod 5) | (2/√5)·s₂ = 0.85065 | (2/√5)·s₁ = 0.52573 |
   | m ≡ ±2 (mod 5) | (2/√5)·s₁ | (2/√5)·s₂ |
   | 5 \| m, h ≡ ±1 (mod 5) | 1 | 0 |
   | 5 \| m, h ≡ ±2 (mod 5) | 0 | 1 |

   So at a root of unity of odd order, ψ₁ is bounded along the radius exactly when 5 | m and h ≡ ±2 (mod 5), and ψ₀ exactly when 5 | m and h ≡ ±1 (mod 5); in all other cases they grow like (π/(mt))^{1/2}e^{π²/(60m²t)} with the constant of the table. (At even order both are bounded: Theorem 242 of v231.)
3. **Corollary 98** (the amplitude of v231; proved, given Theorems 241, 244; §4). For odd m: |𝔤·A(h/m; 1)| = (m/2)^{1/2}·|ϱ(γ)₁₁|/((2/√5)·s₂), that is (m/2)^{1/2} times 1, 1/φ, (√5/φ)^{1/2} = 1.17557 or 0 in the four cases of the table. In particular A(h/m; 1) = 0 exactly when 5 | m and h ≡ ±2 (mod 5). This is part 3 of the conjecture of 16 Dec, and the finite identity it contains (a sum of m terms in ℚ(ζ, φ^{1/m}) is 0) is proved here by analysis; a direct, finite proof is in `addendum-v234.md` (Corollary 99).
4. **How.** The law of ψ₁, ψ₀ under x → −1/x ([Z], Theorem 16) reads Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½M(x). Φ̃ has the period 2 and Ψ̃ the period 1, up to diagonal matrices, which are ϱ(T^{−2}) and ϱ(T^{−1}) up to scalars. So Ψ̃(g·x) is ϱ(ι(g))·Ψ̃(x) up to a factor and bounded terms, for every g in Γ₀(2) (Lemma P306); the Mordell integrals M are bounded on all of ℍ. A Euclidean descent carries the cusp h/m to 0, where the law is applied once more and Φ̃ is p^{−1/120}(1, 0)ᵀ up to exponentially small terms.
5. **What is classical here.** The law of the fifth-order functions and the representation are classical (Watson; Zwegers; Gordon–McIntosh; in [Z] they are proved from the exact formula of the family, given classical identities). The statement of Theorem 244 follows from them. Found on 18 Dec 2026 (literature, read; `docs/library.md`): by Bajpai–Kimport–Liang–Ma–Ricci (arXiv:2202.12141), ψ₁ + ½f₁ and ψ₀ + ½f₀ are modular forms of weight ½ (explicit combinations of θ₄, G, H and Σq^{n(n+1)/2}), and f₁, f₀ are continuous at the roots of odd order (their Theorem 1.2 (a)). So ψ₁(ζe^{−t}) is a modular form minus ½f₁(ζ) + o(1): the shape of Theorem 244, with the term O(1) equal to −½f₁(ζ), follows from that paper by expanding the modular form at the cusp. The paper does not compute the constants at the cusps or say where they vanish; the table of Theorem 244 and the proof through the law of the mock theta functions are from here, and `addendum-v236.md` (Lemma P315) does the computation for the bilateral series. New is the link to Theorem 241: the amplitude of the saddle-point expansion is an entry of this representation in absolute value. *(Stress round 25d, 24 Dec 2026: at all 20 cusps of m ≤ 25 where the table entry is 0, ψ₁ (resp. ψ₀) at ζe^{−t} equals −½f₁(ζ) (resp. −½f₀(ζ)) to 10⁻⁴², the working precision; there the modular part is exponentially small, so the bounded term is exactly −½f with no further constant, as the representation of Bajpai–Kimport–Liang–Ma–Ricci predicts. The other entries of the table agree at all 46 cusps.)*

---

## 1. The law, and the action of Γ₀(2)

**Lemma P306 (proved, given Theorems 16, 17 of [Z]).**

(a) *The law.* For x ∈ ℍ: Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½·M(x), with the principal root.

(b) *The two periods.* Ψ̃(x + l) = e(l/6)·ϱ(T^{−l})·Ψ̃(x) and Φ̃(y + 2k) = e(−k/24)·ϱ(T^{−2k})·Φ̃(y), for integers l, k.

(c) *The Mordell integrals are bounded.* There is C₀ with |M₁(x)|, |M₀(x)| ≤ C₀ for all x ∈ ℍ.

(d) *The moves.* For x ∈ ℍ and integers l, k, with x′ = γ₂^{−k}·x = x/(1 − 2kx):

    (T)    Ψ̃(x + l) = e(l/6)·ϱ(ι(T^l))·Ψ̃(x),
    (E)    Ψ̃(x′) = (1 − 2kx)^{1/2}·e(−k/24)·ϱ(ι(γ₂^{−k}))·(Ψ̃(x) + ½M(x)) − ½M(x′),

with the principal root, ι(T^l) = T^{−l} and ι(γ₂^{−k}) = γ₂^{k}.

*Proof.* (a) Theorem 16 of [Z]: ψ₁ = iP[I(0)φ₀(−p) + I(1/b)φ₁(−p)/p − J(1/b)] and ψ₀ = iPq^{1/2}[I(b)φ₀(−p) + I(b + 1/b)φ₁(−p)/p − J(b + 1/b)] (the forms after J(u) = I(u) − J(u + 1/b)), with iP·I(0) = c₊q^{−11/60}p^{−1/120}, iP·I(1/b) = c₋q^{−11/60}p^{71/120}, iPq^{1/2}·I(b) = c₋q^{1/60}p^{−1/120}, iPq^{1/2}·I(b + 1/b) = −c₊q^{1/60}p^{71/120}, M₁ = 2iq^{11/60}P·J(1/b), M₀ = 2iq^{29/60}P·J(b + 1/b), and c_± = (π(5 ± √5)/(10t))^{1/2} = (π/t)^{1/2}·(2/√5)·s₂ and (π/t)^{1/2}·(2/√5)·s₁ (since (4/5)s₂² = (5 + √5)/10, (4/5)s₁² = (5 − √5)/10). So q^{11/60}ψ₁ = c₊p^{−1/120}φ₀(−p) + c₋p^{−49/120}φ₁(−p) − ½M₁ and q^{−1/60}ψ₀ = c₋p^{−1/120}φ₀(−p) − c₊p^{−49/120}φ₁(−p) − ½M₀.

(b) ψ₁, ψ₀ depend on q only, and q^{11/60}, q^{−1/60} are multiplied by e(11l/60), e(−l/60); diag(e(11/60), e(−1/60)) = e(1/6)·ϱ(T)^{−1}. φ₀(−p), φ₁(−p) depend on p only, p is unchanged by y → y + 2, and p^{−1/120}, p^{−49/120} are multiplied by e(−k/120), e(−49k/120); diag(e(−1/120), e(−49/120)) = e(−1/24)·ϱ(T)^{−2}.

(c) Theorem 17 of [Z]: for Re t > 0, M₁ = (60t/π)^{1/2}·L(2/5, 10t) and M₀ = (60t/π)^{1/2}·L(1/5, 10t) with L(r, α) = ∫₀^∞ e^{−3αu²/2}·2cosh(3(r − ½)αu)/(2cosh(αu) − 1) du, and the integral may be taken over the ray u = ρ·e^{−iθ/2}, θ = arg α (shown there in v27 §5: no pole of the kernel lies between the rays). On this ray αu² = |α|ρ² and αu = |α|ρe^{iθ/2} =: Z with |arg Z| < π/4 and Re Z = ξ ≥ |Z|/√2. The function |2cosh Z − 1|·e^{−Re Z} is continuous and positive on the closed sector |arg Z| ≤ π/4 (the zeros of 2cosh Z − 1 are purely imaginary and not 0) and tends to 1 at infinity; so it is at least some c > 0 there (c = 0.6568, numerical). The numerators are at most 2e^{0.9ξ}. Hence |L(r, α)| ≤ (2/c)·∫₀^∞ e^{−3|α|ρ²/2} dρ = (2/c)·½·(2π/(3|α|))^{1/2}, and with α = 10t: |M_j| ≤ (60|t|/π)^{1/2}·(1/c)·(π/(15|t|))^{1/2} = 2/c.

(d) (T) is (b). For (E): −1/x′ = y + 2k. By (a) at x′ and (b): Ψ̃(x′) = (π/t′)^{1/2}·𝒮·e(−k/24)·ϱ(T^{−2k})·Φ̃(y) − ½M(x′), and by (a) at x and 𝒮² = 1: Φ̃(y) = (t/π)^{1/2}·𝒮·(Ψ̃(x) + ½M(x)). The product of the principal roots (π/t′)^{1/2}(t/π)^{1/2} is the principal root of t/t′ = x/x′ = 1 − 2kx (both t and t′ have positive real part). And 𝒮·ϱ(T^{−2k})·𝒮 = ϱ(S·T^{−2k}·S^{−1}) = ϱ(γ₂^{k}) by Lemma P307 (a). ∎

---

## 2. The representation

**Lemma P307 (classical; proofs included except where marked).**

(a) 𝒮² = 1 and (𝒮·ϱ(T))³ = 1 (classical: these are the transformation formulas of the Rogers–Ramanujan functions, (Q1) of [Z]; checked to 30 digits). So ϱ extends to a homomorphism of PSL₂(ℤ) = ⟨S, T | S², (ST)³⟩ into the unitary 2 × 2 matrices modulo ±1.

(b) ϱ(T)⁵ = e(−1/12)·1. So the map ϱ̄ into PU(2) kills T⁵, and it factors through the reduction PSL₂(ℤ) → PSL₂(𝔽₅) (classical: PSL₂(ℤ)/⟨⟨T⁵⟩⟩ is the triangle group (2, 3, 5), of order 60, and the reduction modulo 5 is onto PSL₂(𝔽₅), of order 60, and kills T⁵).

(c) Let g = (a b; c d) ∈ SL₂(ℤ). If 5 | c: ϱ(g) is diagonal for d ≡ ±1 (mod 5) and antidiagonal for d ≡ ±2 (mod 5). If 5 ∤ c: |ϱ(g)₁₁| = |ϱ(g)₂₂| = (2/√5)s₂ and |ϱ(g)₂₁| = |ϱ(g)₁₂| = (2/√5)s₁ for c ≡ ±1 (mod 5), and the two values exchanged for c ≡ ±2 (mod 5).

*Proof of (c).* By (b) the class of ϱ(g) modulo scalars depends on g modulo 5 and ±1 only, and ϱ(g) is unitary, so the absolute values of its entries depend on that class only. Let D = diag(2, 3) ∈ SL₂(𝔽₅). D·T·D^{−1} = T⁴ in SL₂(𝔽₅), so ϱ̄(D) conjugates ϱ̄(T) into ϱ̄(T)^{−1}. ϱ(T) is diagonal with the ratio e(−1/5) of its entries; a matrix that conjugates it into a multiple of its inverse permutes its two eigenlines, and it is not diagonal (that would give e(−1/5)² = 1); so ϱ̄(D) is antidiagonal. *Case 5 | c.* Modulo 5, g = T^{ab}·diag(a, a^{−1}), and diag(a, a^{−1}) is ±1 for a ≡ ±1 and ±D for a ≡ ±2; d ≡ a^{−1}, and a ≡ ±2 exactly when d ≡ ±2. *Case 5 ∤ c.* Modulo 5, g = T^{a/c}·S·diag(c, c^{−1})·T^{d/c} (multiply out: the product is (a, (ad − 1)/c; c, d)). So ϱ̄(g) is diagonal·𝒮·diagonal for c ≡ ±1, and diagonal·𝒮·antidiagonal·diagonal for c ≡ ±2; the absolute values of the entries are those of 𝒮, with the columns exchanged in the second case. ∎

---

## 3. The theorem

**Theorem 244 (proved, given Lemmas P306, P307, hence given Theorems 16, 17 of [Z]).** Let m ≥ 1 be odd, gcd(h, m) = 1, ζ = e(h/m). Let c be an even integer and d an integer with md + hc = 1, g = (m −h; c d) ∈ Γ₀(2) and γ = ι(g)^{−1}·S = (−h −d; m −c). Then for x = h/m + it/(2π), t → 0⁺:

    Ψ̃(x) = E(t)·ϱ(γ)·(1, 0)ᵀ + O(1),    |E(t)| = (π/(mt))^{1/2}·e^{π²/(60m²t)},

that is ψ₁(ζe^{−t}) = E₁(t)·ϱ(γ)₁₁ + O(1) and ψ₀(ζe^{−t}) = E₀(t)·ϱ(γ)₂₁ + O(1) with E₁ = q^{−11/60}E, E₀ = q^{1/60}E. Consequently, by Lemma P307 (c) (the lower row of γ is (m, −c), and hc ≡ 1 (mod 5) when 5 | m), the table of §0 holds; in particular ψ₁ is bounded on the radius at ζ if and only if 5 | m and h ≡ ±2 (mod 5), and ψ₀ if and only if 5 | m and h ≡ ±1 (mod 5).

*Proof.* *The descent.* There are moves g₀, …, g_{n−1}, each of the form T^l or γ₂^{−k}, such that with G_i = g_{i−1}⋯g₀ and r_i = G_i·(h/m): r_n = 0, and r_i is finite and not 0 for i < n. For m = 1: one move T^{−h} (none if h = 0). For m ≥ 3 by induction on m: a move T^l brings the cusp to h′/m with 0 < |h′| < m/2; then a move γ₂^{−k} sends it to h′/(m − 2kh′), and k can be chosen with |m − 2kh′| ≤ |h′|; m − 2kh′ is odd, hence not 0, so the new cusp is finite, not 0, and has an odd denominator of absolute value below m/2. Each move γ₂^{−k} is applied at a cusp r = h′/m with m odd, where 1 − 2kr ≠ 0.

*The chain.* Let x_i = G_i·x. By induction on i, for small t:

    Ψ̃(x_i) = μ_i(x)·ϱ(ι(G_i))·Ψ̃(x) + B_i(x),    |μ_i(x)|² = |j(G_i, x)|,    |B_i(x)| ≤ C.

For a move T^l this is (T) (j(T^l, ·) = 1). For a move γ₂^{−k} it is (E) at x_i: the factor (1 − 2kx_i)^{1/2} has the modulus |j(γ₂^{−k}, x_i)|^{1/2}, it is bounded near the cusp, ϱ is unitary, M is bounded on ℍ (Lemma P306 (c)), ϱ(ι(g_i))·ϱ(ι(G_i)) = ±ϱ(ι(G_{i+1})) because ι is an automorphism, and j is a cocycle. Now G_n is in Γ₀(2) and sends h/m to 0, so G_n = ±(m −h; c d) with c even and md + hc = 1; every such pair (c, d) occurs for a suitable chain or differs from one that occurs by (c, d) → (c + 2jm, d − 2jh), which multiplies γ on the right by T^{−2j} and ϱ(γ)·(1, 0)ᵀ by a number of modulus 1. So let g = G_n.

*At the cusp 0.* x_n = g·x = (mx − h)/(cx + d) with mx − h = imt/(2π) and cx + d = 1/m + ict/(2π). So y_n = −1/x_n = 2πi/(m²t) − c/m, |p_n| = e^{−2π²/(m²t)} → 0, t_n = −2πix_n = m²t/(1 + icmt/(2π)), and |j(g, x)| = |1 + icmt/(2π)|/m. By Lemma P306 (a) at x_n: Ψ̃(x_n) = (π/t_n)^{1/2}·𝒮·Φ̃(y_n) − ½M(x_n), and φ₀(−p) = 1 + O(|p|), φ₁(−p) = O(|p|) give Φ̃(y_n) = p_n^{−1/120}·(1, 0)ᵀ + O(|p_n|^{71/120}). Solving the chain for Ψ̃(x):

    Ψ̃(x) = μ_n(x)^{−1}·ϱ(ι(g))^{−1}·[(π/t_n)^{1/2}·p_n^{−1/120}·𝒮·(1, 0)ᵀ + O(1)] = E(t)·ϱ(ι(g)^{−1}·S)·(1, 0)ᵀ + O(1),

with E(t) = μ_n(x)^{−1}·(π/t_n)^{1/2}·p_n^{−1/120}; the terms O(t_n^{−1/2}|p_n|^{71/120}), M(x_n) and B_n are O(1) and |μ_n|^{−1} is bounded. |E(t)| = (m/|1 + icmt/(2π)|)^{1/2}·(π|1 + icmt/(2π)|/(m²t))^{1/2}·e^{(π/120)·Im y_n} = (π/(mt))^{1/2}·e^{π²/(60m²t)}. Last, ι(g)^{−1} = (d −h; c m) and ι(g)^{−1}·S = (−h −d; m −c). ∎

*Remarks.* 1. The same chain gives the two functions at any point x near h/m, not only on the radius: Ψ̃(x) = E(x)·ϱ(γ)(1, 0)ᵀ + O(1) uniformly for x → h/m in ℍ with |p_n| → 0, with E(x) = μ_n(x)^{−1}(π/t_n)^{1/2}p_n^{−1/120}.

2. The phases of E(t) are explicit along a chain (the factors e(l/6), e(−k/24) and the roots); they are not needed here and not written out.

3. ψ₀, ψ₁, φ₀, φ₁ are components of vector-valued forms for the full modular group (Zwegers; Andersen–Anderson; see [Z] v24 §4, where the second source is compared). Lemma P306 (d) is the part of this that concerns the pair (ψ₁, ψ₀) alone: Γ₀(2) is generated by T, γ₂ and −1, and the fractions with odd denominator are the Γ₀(2)-orbit of 0, those with even denominator the orbit of ∞.

---

## 4. The amplitude of v231

**Corollary 98 (proved, given Theorem 241 of v231 and Theorem 244).** Let m be odd, gcd(h, m) = 1, and let 𝔤, A = A(h/m; 1) be the quantities of Theorem 241 of v231 at z = 1 (w = 1/φ, y = φ^{−1/m}), γ as in Theorem 244.

(a) |𝔤·A(h/m; 1)| = (m/2)^{1/2}·|ϱ(γ)₁₁|/((2/√5)·s₂).

(b) So |𝔤·A|·(2/m)^{1/2} is 1 for m ≡ ±1 (mod 5), s₁/s₂ = 1/φ for m ≡ ±2 (mod 5), 1/((2/√5)s₂) = (√5/φ)^{1/2} = 1.17557 for 5 | m and h ≡ ±1 (mod 5), and 0 for 5 | m and h ≡ ±2 (mod 5).

(c) A(h/m; 1) = 0 if and only if 5 | m and h ≡ ±2 (mod 5). With Theorem 244 this is part 3 of the conjecture of 16 Dec (`docs/open-questions.md`): the amplitude vanishes exactly there, and ψ₁ is bounded exactly there.

*Proof.* At z = 1: α = 0, w = 1/φ, V₀(X\*) = π²/60 (Lemma P302 (b) of v231), β = (1 + 2w)/(1 + w) = √5/φ. Theorem 241: ψ₁(ζe^{−t}) = (2π/(m²tβ))^{1/2}·e^{π²/(60m²t)}·(𝔤A + O(t)) + O(1). Theorem 244: |ψ₁(ζe^{−t})| = e^{11t/60}·(π/(mt))^{1/2}·e^{π²/(60m²t)}·|ϱ(γ)₁₁| + O(1). Divide by (π/(mt))^{1/2}e^{π²/(60m²t)} and let t → 0: (2/(mβ))^{1/2}·|𝔤A| = |ϱ(γ)₁₁|. And β^{−1/2} = (φ/√5)^{1/2} = (2/√5)·s₂, because (4/5)·s₂² = (5 + √5)/10 = φ/√5. (b) is Lemma P307 (c) with s₂/s₁ = 2cos(π/5) = φ. (c): 𝔤 ≠ 0. ∎

*Remark.* The same argument for ψ₀ = q·F(q; q) would need Theorem 241 for z = q (z depends on t); the proof of Theorem 241 covers it with one more factor y in the amplitude, but this is not written out. Numerically (v233 part D) ψ₀ behaves as the table says.

---

## 5. Numerics

`psi_star/v233/cusps.py` (15 seconds; mpmath). 10 checks, all passed.

| part | what | result |
|---|---|---|
| A1 | the law of Lemma P306 (a) at four points of ℍ, M by the Mordell integrals on the turned ray | defect 4·10⁻³¹ |
| A2 | Lemma P306 (c): inf of \|2cosh Z − 1\|e^{−Re Z} on \|arg Z\| ≤ π/4 (grid); sup of \|M₁\|, \|M₀\| at 43 points, down to Im x = 10⁻⁸ and near x = 0 | 0.6568; 2.0 |
| B1 | 𝒮² = 1, (𝒮ϱ(T))³ = 1, ϱ(T)⁵ scalar | hold |
| B2 | Lemma P307 (c) at all 372 matrices of SL₂(ℤ) with entries in [−6, 6] | holds; the values 1, 0, 0.85065, 0.52573 |
| B3 | the word algorithm for ϱ is a homomorphism up to sign, 40 random pairs | holds |
| C1, C2 | the moves (T), (E) at 3 and 12 cases, and that the factor of (E) is the principal root | 3·10⁻³¹, 1·10⁻³⁰ |
| D1 | \|ψ₁\|, \|ψ₀\| at ζe^{−t} against the table, 15 cusps with m ≤ 25, m²t = 0.08 and 0.04 | e.g. 1/5: ψ₁ 0.99835 (1), ψ₀ bounded 0.382; 2/5: ψ₁ bounded 0.381, ψ₀ 0.99806 (1); 3/7: 0.52439 (0.52573), 0.84929 (0.85065); 7/15: ψ₁ bounded 1.25, ψ₀ 0.99774 (1) |
| E1 | Corollary 98 (a) at all 257 fractions h/m with odd m ≤ 35 | largest difference 5·10⁻²⁸; 28 zeros, all at 5 \| m, h ≡ ±2 |
| E2 | (1 + w)/(1 + 2w) = ((2/√5)s₂)² = φ/√5, s₂/s₁ = φ | hold |

In D1 the scaled values are not yet at their limits because of the O(1) term (the scale is only about e^{4} at m²t = 0.04).

---

## 6. Remarks

1. **What was blocking (the question of 17 Dec).** Theorem 241 is a statement about the leading term of one saddle. Where the amplitude vanishes it says only that this term is absent. The missing input was the behaviour of ψ₁ at every cusp of odd denominator, with an error O(1); the law of [Z] gives it, once it is noticed that the Mordell integrals are bounded on the whole upper half-plane and that the diagonal matrices of the two periods are powers of ϱ(T).

2. **The finite identity.** For 5 | m, h ≡ ±2 (mod 5), ζ = e(h/m) and y = φ^{−1/m}: Σ_{r=0}^{m−1} ζ^{r(r+1)/2}·y^r·Π_{k=1}^{r} (1 + ζ^k y) = 0. E.g. m = 5: five terms in ℚ(ζ₅, φ^{1/5}). The proof above goes through the asymptotics of ψ₁. The exact values of |𝔤A| in the other cases look like those of a quadratic Gauss sum (modulus (m/2)^{1/2} times a unit); a direct evaluation is open.

3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| bounding the Mordell term near x = 0 by Theorem 241 at m = 1 | Theorem 241 has the relative error O(t), which is larger than O(1) by the factor t^{1/2}e^{π²/(60t)} | the bound has to come from the integral itself (Lemma P306 (c)) |
| the cocycle Ω_g of Theorems 21 to 25 of [Z] (the route named in v231 §8) | not needed: at z = 1 the state integrals are constants times powers, so Theorem 16 and the two periods are enough | the proof uses only the law at z = 1 |
| first numerical test of the law with the Mordell integral on the real ray | defects 10⁻⁹ and 10⁻⁶ near the real axis (oscillating integrand) | the turned ray of [Z] v27 §5: 10⁻³⁰ |

4. **For the second instance.** Points worth checking by hand: (i) Lemma P306 (a) against Theorem 16 of [Z], the signs of the second row; (ii) the two scalars e(1/6), e(−1/24) of (b); (iii) Lemma P306 (c), the ray and the lower bound of the kernel; (iv) (E), in particular S·T^{−2k}·S^{−1} = γ₂^{k} and the twist ι; (v) Lemma P307 (c), the two decompositions modulo 5 and that ϱ̄(D) is antidiagonal; (vi) the descent: that no intermediate cusp is 0 or ∞; (vii) γ = ι(g)^{−1}S and the reading of the table (lower row (m, −c), hc ≡ 1); (viii) |E(t)|, where the factors |1 + icmt/(2π)| cancel.

---

## 7. Open

1. A direct proof of the finite identity of remark 2 and of Corollary 98 (b): done in `addendum-v234.md` (Corollary 99, through Schur's polynomials at roots of unity). The zeros of A(h/m; z) for z ≠ 1: v234 gives an exact criterion (Theorem 245 (c)) and finds, numerically, only z = ζ for 5 | m, h ≡ ±1 on the unit circle; that there are no others is open.
2. Theorem 241 for z = q (ψ₀), to have Corollary 98 for the second row.
3. The same for the other pairs of the family at z = 1 and z = q with y = −q^{1/2} (φ₀, φ₁), where [Z] has the laws.

## Scripts

`psi_star/v233/`: `cusps.py` (15 seconds; mpmath) with `run_log.txt` (10 checks, all passed) and `README.md`.
