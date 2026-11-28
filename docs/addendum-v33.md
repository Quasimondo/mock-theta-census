# Mock theta search: addendum v33 (the cocycle on all of Γ₀(2), the natural boundary, and the Taylor series at 0)

Session of 28 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the three open points of v32 §3. All three are settled here. Scripts and output are in `psi_star/v33/`.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **from memory**.

Notation of v30 to v32. A pair P = (a, x) is a point; g = (a_g b_g; c d) ∈ SL₂(ℤ) acts by g·(a, x) = (a/(cx + d), (a_g·x + b_g)/(cx + d)). 𝐒(P) is the matrix of state integrals, holomorphic for x ∉ (−∞, 0]; 𝐒ᶜ(a, x) = conj 𝐒(−ā, −x̄), holomorphic for x ∉ [0, ∞). T = (1 1; 0 1), S = (0 −1; 1 0), γ = (1 0; 2 1), E = diag(1, 1, −1).

---

## 0. Summary

1. **Theorem 24 (proved): all of Γ₀(2).** For every g ∈ Γ₀(2) with c > 0 there is a product formula

     Ω_g(a, x) = Π_{j=1}^{k} 𝐒(P_j)⁻¹·𝐒ᶜ(P_j′),

   with points P_j, P_j′ given by a Euclidean algorithm for g, such that 𝐉(g·(a, x)) = Λ_g·𝐉(a; x)·Ω_g for Im x > 0 (Λ_g elementary), and Ω_g is holomorphic on the whole domain cx + d ∉ (−∞, 0]. For c < 0 the same holds by reflection. For γ this is Theorem 23. So the q-frame is a holomorphic quantum Jacobi form on Γ₀(2) in the sense of Garoufalidis–Zagier for every element, not only for the generators.
2. **Why it works.** Write g as a word T^{n_k}·Σ_{m_k}·…·Σ_{m_1}·T^{n_0} with Σ_m = S·T^{2m}·S. Each S is applied either by 𝐒 (allowed when the modulus is not ≤ 0) or by 𝐒ᶜ (allowed when it is not ≥ 0). For real x with cx + d > 0 the Euclidean algorithm keeps a chain of linear forms positive, and this is exactly what puts every modulus on the allowed side.
3. **Theorem 25 (proved): the natural boundary.** 𝐒(a, x) has no continuation across any point of the negative real axis that is holomorphic in (a, x) for all a. Consequently Ω_γ has no such continuation across any point of (−∞, −½), and the cocycle of −1 (which relates F(1/z) to F(z), F(zq)) has none across any real point. The proof is a trace computation at negative rational x: the two shifts of the 2 × 2 block give two monodromy matrices that would have to be conjugate, and one trace is constant in a while the other is not.
4. **Proposition T (proved): the Taylor series at 0.** Let 𝓕(z; x) be the trivial (perturbative) series of F(z; e^{2πix}) at x = 0; its coefficients are rational functions of z, and for z = −1 it is the perturbative series 1/3, 1/9, 5/162, … of ψ₁\* from v3. Then, as formal power series in x,

     𝓕(z′; x′) = Ω₁₂ + 𝓕(z; x)·Ω₂₂ + 𝓕(zq; x)·Ω₃₂,

   with the Taylor series of Ω_γ(a, x) at x = 0 on the right, and the same for the third column. So the divergent perturbative series transforms under γ by a convergent power series, which is the Taylor expansion of the cocycle at the fixed point of γ. Verified to order 5.
5. **A check of Theorem 21.** The elementary left factors Λ are consistent around the relation E₂⁴ = 1 of Γ₀(2) (verified to 10⁻³⁰), and the Λ of the Euclid word agrees with the Λ of a word in T, γ in two examples.

---

## 1. The moves

Let 𝐁 be the dual frame as a function of its own variables: 𝐉̃(a; x) = 𝐁(S·(a, x)), with 𝐁(ã; x̃) depending on e^{πiã} and e^{πix̃/2}. For Im x > 0:

- (T) 𝐉(T·P) = C_T·𝐉(P) (Theorem 21).
- (T²) 𝐁(ã; x̃ + 2) = E·𝐁(ã; x̃) (p^{1/2} changes sign).
- (S₊) 𝐁(S·P)·𝐒(P) = Δ(P)·𝐉(P) (Theorem 20); 𝐒(P) is holomorphic for x ∉ (−∞, 0].
- (S₋) 𝐁(S⁻¹·P)·𝐒ᶜ(P) = Δ(P)·𝐉(P) (Proposition 1 of v31; S⁻¹·(a, x) = (−a/x, −1/x)); 𝐒ᶜ(P) is holomorphic for x ∉ [0, ∞).

The domains of (S₊) and (S₋) are the rule cx + d ∉ (−∞, 0] for S = (0 −1; 1 0) and for S⁻¹ = (0 1; −1 0).

**Lemma Σ (proved).** Let Σ_m = S·T^{2m}·S = (−1 0; 2m −1), m ∈ ℤ, P = (α, ξ) and P′ = Σ_m·P = (α/(2mξ − 1), −ξ/(2mξ − 1)). For Im ξ > 0:

  𝐉(P′) = Δ(P′)⁻¹·E^m·Δ(P) · 𝐉(P) · 𝐒(P)⁻¹·𝐒ᶜ(P′).

Proof. T^{2m}·S·P = S⁻¹·P′. By (S₋) at P′, (T²) and (S₊) at P: Δ(P′)·𝐉(P′)·𝐒ᶜ(P′)⁻¹ = 𝐁(S⁻¹P′) = E^m·𝐁(SP) = E^m·Δ(P)·𝐉(P)·𝐒(P)⁻¹. ∎

The right factor 𝐒(P)⁻¹·𝐒ᶜ(P′) is holomorphic where ξ ∉ (−∞, 0] and ξ′ ∉ [0, ∞). For real ξ this means ξ > 0 and 2mξ − 1 > 0.

---

## 2. The Euclid word and Theorem 24

**Lemma W (the word; proved).** Let g = (a b; c d) ∈ Γ₀(2) with c > 0. Put

  n = ⌊a/c⌋ + 1, c₁ = nc − a, d₁ = nd − b;  m = ⌈c/(2c₁)⌉, c₂ = 2mc₁ − c, d₂ = 2md₁ − d;  g′ = (c₁ d₁; c₂ d₂).

Then

- 0 < c₁ < c, m ≥ 1, 0 ≤ c₂ < c, c₂ is even, g′ ∈ Γ₀(2), and g = T^n·Σ_m·g′;
- if c₂ = 0 then g′ = T^{d₁};
- for real x: if cx + d > 0 then c₁x + d₁ > 0 and c₂x + d₂ > 0;
- with P = g′·(a, x) and P′ = Σ_m·P = T^{−n}·g·(a, x), the moduli are ξ = (c₁x + d₁)/(c₂x + d₂) and ξ′ = −(c₁x + d₁)/(cx + d).

Iterating with g′ until c₂ = 0 gives g = T^{n_k}·Σ_{m_k}·T^{n_{k−1}}·…·Σ_{m_1}·T^{n_0} with all m_j ≥ 1.

Proof. a is odd and prime to c ≥ 2, so a/c is not an integer and 0 < c₁ < c. If c₁ ≤ c/2 then c₂ < 2c₁ ≤ c; if c₁ > c/2 then m = 1 and c₂ = 2c₁ − c < c. Σ_m·g′ = (−c₁, −d₁; 2mc₁ − c₂, 2md₁ − d₂) = (−c₁, −d₁; c, d), and T^n turns the first row into (a, b). The determinants are c·d₁ − d·c₁ = 1 and c₁·d₂ − d₁·c₂ = 1. Hence c₁x + d₁ = (c₁·(cx + d) + 1)/c and c₂x + d₂ = (c₂·(c₁x + d₁) + 1)/c₁, which gives the positivity. If c₂ = 0 the determinant gives c₁ = d₂ = 1. The two moduli are read off from g′ and from T^{−n}g = (−c₁, −d₁; c, d). ∎

**Theorem 24 (proved).** Let g ∈ Γ₀(2) with c > 0, with the word of Lemma W. Put P₁ = T^{n₀}·(a, x), P_j′ = Σ_{m_j}·P_j, P_{j+1} = T^{n_j}·P_j′, and

  Ω_g(a, x) := 𝐒(P₁)⁻¹·𝐒ᶜ(P₁′) · 𝐒(P₂)⁻¹·𝐒ᶜ(P₂′) ⋯ 𝐒(P_k)⁻¹·𝐒ᶜ(P_k′),
  Λ_g(a, x) := C_T^{n_k}·D_k·C_T^{n_{k−1}} ⋯ D₁·C_T^{n₀},  D_j = Δ(P_j′)⁻¹·E^{m_j}·Δ(P_j).

- (i) For Im x > 0: 𝐉(g·(a, x)) = Λ_g(a, x)·𝐉(a; x)·Ω_g(a, x). Λ_g has the block form diag(1, 2 × 2) and is elementary.
- (ii) Ω_g is holomorphic in (a, x) for all x with cx + d ∉ (−∞, 0], that is on ℂ \ (−∞, −d/c].
- (iii) For g with c < 0 put g\* = (a −b; −c d) and Ω_g(a, x) := conj Ω_{g\*}(−ā, −x̄), Λ_g likewise. Then (i) holds, and Ω_g is holomorphic for cx + d ∉ (−∞, 0], that is on ℂ \ [−d/c, ∞).

Proof. (i) Apply (T) and Lemma Σ along the word; the right factors accumulate on the right, the elementary ones on the left. (ii) For non-real x all moduli are non-real. For real x with cx + d > 0, Lemma W gives at every level ξ > 0 and ξ′ < 0 (all linear forms are positive), and no denominator vanishes. (iii) g\*·(−ā, −x̄) = (−conj a_g, −conj x_g) where (a_g, x_g) = g·(a, x), and conj 𝐉(−ā; −x̄) = 𝐉(a; x). The condition c\*·(−x̄) + d ∉ (−∞, 0] is cx + d ∉ (−∞, 0]. ∎

Remarks.

- **Examples.** γ = T·Σ₁·T (Theorem 23). γ² = T·Σ₁·T²·Σ₁·T. (3 2; 4 3) = T·Σ₂·T, so Ω = 𝐒(a, x+1)⁻¹·𝐒ᶜ(g·(a, x) − (0, 1)), holomorphic on ℂ \ (−∞, −¾]. (17 5; 44 13) = T·Σ₁·T³·Σ₂·T²·Σ₁·T.
- **c = 0.** Ω_{Tⁿ} = 1. For −Tⁿ the rule gives the empty set, and indeed the cocycle of −1, Ω₋₁(a, x) = 𝐒(a, x)⁻¹·𝐒ᶜ(−a, x) (the word S·S; it relates 𝐉(−a; x) to 𝐉(a; x)), has the real line as natural boundary (Theorem 25).
- **The left factors (verified).** Λ_γ of the Euclid word is the Λ of Theorem 21 (proof of Theorem 23). For the word E₂·E₂ of −1, E₂ = γT⁻¹, the left factor is diag(1, e^{−2πia}, e^{−2πia}), and for E₂⁴ it is 1, both to 10⁻³⁰. Γ₀(2) is generated by T and E₂ with the relations E₂⁴ = 1 and E₂²·T = T·E₂² (from memory), and diag(1, e^{−2πia}, e^{−2πia}) commutes with C_T; so the factors Λ of words in T, γ depend on the group element only, as Theorem 21 assumed. For g = (3 2; 4 3) and (7 −2; 4 −1) the Λ of the Euclid word equals the Λ of the word −T·γ⁻²·T, resp. −T²·γ⁻², to 2·10⁻¹⁵. A general proof that Λ_g is multiplicative is not written.

---

## 3. The natural boundary

Let A(z; q) = [ 0, 1/(zq²) ; 1, −1/q ] and C_b(a, x) = [ p, −p/T ; −1, 0 ] be the lower blocks of 𝐀 and 𝐂 (v30, v31). The lower block B(a, x) of 𝐒 satisfies B(a + x) = B(a)·A(z; q) and B(a + 1) = C_b(a, x)·B(a).

**Lemma B (proved).** Let x₀ = −h/k with coprime integers h, k ≥ 1, q₀ = e^{2πix₀}. There is no function B̂: ℂ → GL₂(ℂ) with B̂(a + x₀) = B̂(a)·A(z; q₀) and B̂(a + 1) = C_b(a, x₀)·B̂(a) for all a.

Proof. k·x₀ = −h. The first relation gives B̂(a − h) = B̂(a)·𝒜(z), 𝒜(z) = A(z)·A(zq₀)⋯A(zq₀^{k−1}). The second gives B̂(a − h) = 𝒞(a)·B̂(a), 𝒞(a) = C_b(a − h)⁻¹⋯C_b(a − 1)⁻¹. So 𝒜(z) and 𝒞(a) are conjugate and tr 𝒜(z) = tr 𝒞(a) for all a.

- *tr 𝒜 is constant.* It is a polynomial in 1/z. The entry (1,1) of A vanishes, so in a cyclic product each use of the entry (1,2), the only one that contains 1/z, is preceded by a use of the entry (2,1); hence the degree is at most k/2. Since q₀ᵏ = 1, 𝒜(zq₀) = A(z)⁻¹·𝒜(z)·A(z), so the trace is invariant under z → zq₀, and q₀ is a primitive k-th root of unity; so only powers z^{−kj} occur. Together: tr 𝒜 is constant.
- *tr 𝒞 is not constant.* C_b(a)⁻¹ = [ 0, −1 ; −T/p, −T ], and T(a − j) = T(a)·p^{2j}. The trace is a polynomial in T = T(a) of degree at most h, and the coefficient of T^h comes from the product of the entries (2,2) alone: it is (−1)^h·p^{h(h+1)} ≠ 0. T = e^{πi(2a−1)/x₀} is not constant in a. ∎

For x₀ = +h/k the second product is C_b(a + h − 1)⋯C_b(a), with the entry containing 1/T off the diagonal, and its trace is constant by the argument used for 𝒜. Numerically both traces are (−1)ᵏ there.

**Theorem 25 (proved).**

- (i) Let x₁ < 0 and U a disc around x₁ that does not contain 0. There is no function holomorphic on ℂ × U that agrees with 𝐒(a, x) for Im x > 0 (or for Im x < 0). The same holds for 𝐒ᶜ and x₁ > 0.
- (ii) Let x₁ < −½. There is no function holomorphic in (a, x) on ℂ × U, U a disc around x₁, that agrees with Ω_γ(a, x) on one side of the real axis.
- (iii) The same holds for Ω₋₁(a, x) = 𝐒(a, x)⁻¹·𝐒ᶜ(−a, x) at every real x₁ ≠ 0.

Proof. (i) Suppose 𝐒̂ is such a continuation. The relations 𝐒(a + x, x) = 𝐒(a, x)·𝐀(z) and 𝐒(a + 1, x) = 𝐂(a, x)·𝐒(a, x), and the formula for det 𝐒, are identities between functions holomorphic on ℂ × U, valid on one side, hence on U. U contains a rational x₀ = −h/k. The lower block of 𝐒̂(·, x₀) is invertible and satisfies both relations at x₀, against Lemma B. For 𝐒ᶜ reflect. (ii) On each side of the real axis near x₁, Ω_γ = 𝐒ᶜ(a, x)⁻¹·𝐒ᶜ(a′, x′) (v31, v32). 𝐒ᶜ(a, x) is holomorphic and invertible near x₁ < 0. If Ω_γ continued, then 𝐒ᶜ(a′, x′) = 𝐒ᶜ(a, x)·Ω_γ(a, x) would continue across x₁, and (a, x) → (a′, x′) is a holomorphic change of variables near x₁ with x₁′ > ½: this contradicts (i). (iii) For x₁ > 0, 𝐒ᶜ(−a, x) = 𝐒(a, x)·Ω₋₁ would continue across x₁; for x₁ < 0, 𝐒(a, x) = 𝐒ᶜ(−a, x)·Ω₋₁⁻¹ would. ∎

Remarks.

- The statement is about continuation jointly in a. A continuation for one fixed value of a is not excluded by this argument.
- (ii) and Theorem 23 together: ℂ \ (−∞, −½] is the exact domain of Ω_γ (in the joint sense). For other g the non-continuation across cx + d < 0 was not examined; the method should apply to any formula in which exactly one factor sits on its cut.
- This also explains the asymmetry between positive and negative rational x in the earlier addenda: at x = h/k > 0 the two monodromies of the block are compatible (and the state integrals exist), at x = −h/k they are not.

---

## 4. The Taylor series at x = 0 and the perturbative series

**The trivial series.** For n ≥ 0 the n-th term of F(z; e^{2πix}) is zⁿ·Π_{j=1}^{n}(e^{2πijx} + e^{4πijx}). Its coefficient of xᵏ is (2z)ⁿ·π_k(n) with a polynomial π_k of degree 2k. Put

  c_k(z) := Σ_{n≥0} (2z)ⁿ·π_k(n),  𝓕(z; x) := Σ_k c_k(z)·xᵏ.

c_k is a rational function of z whose only pole is z = ½; c₀ = 1/(1 − 2z), and in the variable t = −2πix, c₁ = −3z/(1 − 2z)³. For z = −1 the coefficients in t are 1/3, 1/9, 5/162, 5/486, 29/17496, −1937/262440, −23207/944784: the perturbative series of ψ₁\* of v3 §3.2 (exact, `f1_trivial.py`).

**Proposition T (proved).** Let Ω_ij(a, x) denote the Taylor series at x = 0 of the entries of Ω_γ(a, x) (they exist by Theorem 23). For every a with z = e^{2πia} ≠ ½, as formal power series in x,

  𝓕(z′; x′) = Ω₁₂ + 𝓕(z; x)·Ω₂₂ + 𝓕(zq; x)·Ω₃₂,  𝓕(z′q′; x′) = Ω₁₃ + 𝓕(z; x)·Ω₂₃ + 𝓕(zq; x)·Ω₃₃,

where x′ = x/(1 + 2x), z′ = z·e^{−4πiax/(1+2x)}, and 𝓕(zq; x), 𝓕(z′q′; x′) are 𝓕 with z replaced by z·e^{2πix}, z′·e^{2πix′}. At order 0: (1 − 2z)·Ω₁₂(a, 0) = 1 − Ω₂₂(a, 0) − Ω₃₂(a, 0), and the same with the third column.

Proof. Let |z| < ½. For Im x ≥ 0 the n-th term of F and each of its x-derivatives of order k is bounded by C_k·n^{2k}·(2|z|)ⁿ, since |q| ≤ 1. So F(z; e^{2πix}) is smooth on the closed upper half-plane near 0, with Taylor series 𝓕(z; x) at 0; the same holds for F(zq; q), and for F(z′; q′), F(z′q′; q′) because x′ stays in the closed upper half-plane and z′ → z. The first row of Theorem 21 (γ) is (1, F(z′; q′), F(z′q′; q′)) = (1, F(z; q), F(zq; q))·Ω_γ(a, x) for Im x > 0, and Ω_γ is holomorphic at 0. Comparing Taylor series at 0 gives the two identities for |z| < ½. Their coefficients are meromorphic in a (rational in z, polynomial in a, and the entire Taylor coefficients of Ω_γ), so they hold for all a with z ≠ ½. ∎

Remarks.

- **Meaning.** 𝓕(z; x) diverges (for z = −1 it is the Gevrey-1 series whose Borel sum is P·J, v16). The proposition says that the combination 𝓕(z′; x′) − 𝓕(z; x)·Ω₂₂ − 𝓕(zq; x)·Ω₃₂ of divergent series is the convergent series Ω₁₂. This is the form in which a quantum modular form is usually stated at a rational point, here at the fixed point 0 of γ and with the Jacobi variable. The cocycle moves a: even for a = ½ (ψ₁\*) the left side is 𝓕 at z′ ≠ −1.
- **What the first row of Ω_γ(a, 0) is.** By the order-0 identity it is determined by the block: Ω₁₂(a, 0) = (1 − Ω₂₂(a, 0) − Ω₃₂(a, 0))/(1 − 2z).
- The same argument at another real point x₀ of the domain would need the asymptotic series of F there; for rational x₀ these are the series at roots of unity of v3, v14. Not done.

---

## 5. Numerical checks (verified; `psi_star/v33/g1_group.py`, `f1_trivial.py`, `run_log.txt`)

| check | result |
|---|---|
| Theorem 24 (i): max\|Ω_g − 𝐉⁻¹Λ_g⁻¹𝐉(g·)\| for g = γ, γ², (3 2; 4 3), (5 2; 12 5), (7 −2; 4 −1), (17 5; 44 13), two points each, Im x > 0 | ≤ 10⁻¹² |
| Theorem 24 (ii): Ω_g at real points of the domain against the series at x₀ + iε, ε = 0.04, 0.02, 0.01; nine pairs (g, x₀), among them (3 2; 4 3) at x₀ = −0.7 and −0.5 | the distance halves with ε in every case |
| (3 2; 4 3) on the circle \|x + 0.5\| = 0.1 (series above, formula below): mean value against Ω_g(−0.5); negative Fourier modes | 3·10⁻¹⁰; ≤ 4·10⁻⁹ |
| Lemma B: at x = +h/k both traces equal (−1)ᵏ; at x = −h/k the first is (−1)ᵏ and the second varies with a; (h, k) = (1,1), (1,2), (1,3), (2,3), (3,2), (3,5) | as stated, to 6 digits shown |
| Proposition T: the two identities at a = 0.3 + 0.4i, orders 0 to 5 (Taylor coefficients of Ω_γ from 48 points on \|x\| = 0.15) | 10⁻¹³ at order 0 to 10⁻⁹ at order 5 (coefficients up to 2·10³) |
| the trivial series at z = −1 against the series of v3; c₀, c₁ at two rational z (`f1_trivial.py`) | exact |
| left factors: Λ(E₂⁴) = 1 and Λ(E₂²) = diag(1, e^{−2πia}, e^{−2πia}), three points | ≤ 2·10⁻³⁰ |
| left factors: Euclid word against the word in T, γ, −1 for (3 2; 4 3) and (7 −2; 4 −1), two points each | ≤ 2·10⁻¹⁵ |

---

## 6. Open

1. The formula of the type of Theorem Z for 𝔉(z, y; q) with general second argument y (SL₂(ℤ) instead of Γ₀(2)).
2. A written proof that Λ_g is multiplicative on Γ₀(2) (§2, last remark).
3. Non-continuation of Ω_g across cx + d < 0 for g other than γ and −1; continuation for a single value of a.
4. The expansions of Ω_g at other rational points and the series of F at roots of unity.
5. Unchanged: whether the entries of 𝐒⁻¹ are single state integrals; odd and general roots of unity for z ≠ −1; Borel summability of the trivial sector for z ≠ −1; constants uniform near z = 1; a direct proof of Theorem 17.

---

## 7. Scripts (`psi_star/v33/`)

- `g1_group.py [a b c d e]`: the checks of §5 (about 15 minutes).
- `f1_trivial.py [K]`: the trivial series as rational functions of z, exact (under a second).
- `words.py`: the Euclid word, its points and linear forms. `cocy.py`: Ω_g and Λ_g along the word, the series form for Im x > 0. `smat.py`: 𝐒, 𝐒ᶜ in double precision (from v32).
- `frames.py`, `npint.py`, `lowint.py`, `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged. `run_log.txt`, `README.md`.
