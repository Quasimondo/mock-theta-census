# Mock theta search: addendum v37 (the cocycle of SL₂(ℤ) with two Jacobi variables; Λ_g is multiplicative on Γ₀(2))

Session of 28–29 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Tasks: (1) open item 1 of v35, the cocycle of a general element of SL₂(ℤ) on the frame with two Jacobi variables, and its domain in x; (2) item W.7 of stress test v3: a proof that the elementary factors Λ_g of v33 are multiplicative. Scripts and output are in `psi_star/v37/`.

**Independent check** (Claude Opus, 29 Nov 2026, `psi_star/v37/check_v37.py`, own code: my own word with ceilings, the general-y frames, W and Λ_S of my v34–v36 check, and my v33 cocycle code for Γ₀(2); a spot check, not a full re-run).
- (i) Lemma W2, exactly: for 8818 matrices with C ≤ 60 the word reproduces g, n_j ≥ 1 inside, and every partial form is positive just above −D/C, at −D/C + 7/3 and at 10⁵.
- (ii) Theorem 29 (i) at 20 digits:
  - g = (1 0; 2 1), y = −q: 3·10⁻¹⁷;
  - g = (1 0; 3 1) at a generic κ: 9·10⁻¹⁴. Its third modulus has imaginary part 0.15, where the product formula is slow, and this point is the least accurate.
- (iii) Theorem 30 (i) for (1 −2; 2 −3)·(7 5; 4 3) = (−1 −1; 2 1), whose word is not the concatenation, at one point above and one below the axis: 1.0·10⁻¹³ and 1.4·10⁻¹³ relative.

Lemma C, the proof of Theorem 30 and the §3 relation to Ω_γ were read, not recomputed.

Labels: **proved** (a complete argument is written here or in an earlier addendum; nobody else has checked it), **verified** (numerics), **exact** (integer arithmetic).

Notation of v34, v35. A point is P = (a, c₀, x); a₀ = a − ½, κ = c₀ + x/2; z = −e^{2πia₀}, y = −q^{1/2}·e^{2πiκ}. 𝐉(P) is the frame, W(P) = R·𝐒_y(P) the matrix of state integrals, continued to all (a, κ) and to x ∈ ℂ \ (−∞, 0] (Proposition M of v35). The maps are

  T: (a₀, κ, x) ↦ (a₀, κ + ½, x + 1),  S: (a₀, κ, x) ↦ (a₀/x, κ/x, −1/x),

with 𝐉(T·P) = C_T·𝐉(P) and 𝐉(S·P) = Λ_S(P)·𝐉(P)·W(P)⁻¹, Λ_S = K⁻¹·Δ_y (Theorem 26).

---

## 0. Summary

1. **Theorem 29 (proved): the cocycle of every g ∈ SL₂(ℤ) with C > 0.** Write g = (A B; C D) as the word g = T^{n_k}·S·T^{n_{k−1}}·S ⋯ S·T^{n₀} of the Euclidean algorithm with ceilings. Then every S in the word is applied at a modulus that is positive for real x > −D/C (Lemma W2, proved; exact for all 52 635 matrices tested). So, with the points P_j at which the S act,

     𝐉(ĝ·P) = Λ_ĝ(P)·𝐉(P)·Ω_ĝ(P),  Ω_ĝ(P) = W(P₁)⁻¹·W(P₂)⁻¹ ⋯ W(P_k)⁻¹,

   and Ω_ĝ is meromorphic in (a, κ, x) on ℂ × ℂ × {Cx + D ∉ (−∞, 0]}. This is the domain of v33, now for the full group and all y, and the proof is shorter than in v33: with the second variable the dual frame is a frame of the same kind, so no reflected matrices are needed.
2. **y = −q (proved).** There Ω_ĝ is holomorphic in (a, x) on ℂ × {Cx + D ∉ (−∞, 0]}. For g = (1 0; 2 1) the word is the one of v32, and Ω_ĝ = Ω_γ·M with the cocycle Ω_γ of v30–v32 and an explicit rational matrix M (verified to 4·10⁻¹⁹): the word moves y by powers of q. For this reason det Ω_ĝ vanishes at isolated real points.
3. **Theorem 30 (proved): on Γ₀(2), y = −q, the cocycle of v33 is a cocycle and Λ_g is multiplicative,**

     Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P),  Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P)  (c₁, c₂, c₁₂ > 0).

   The proof is short, but not as short as stress test v3 expected: that Λ_g is elementary and 𝐉 invertible only turns the claim into "a certain product Y of state-integral matrices equals 1". Y = 1 follows from the uniqueness Lemma U of v31, once Ω_g is shown to be covariant under the lattice a → a + 1, a + x (Lemma C).
4. **Not done.** The cocycle property of Ω_ĝ for general y (it needs Lemma U for general y); C < 0 and g = −1; the exactness of the domain for general y.

---

## 1. The word

**Lemma W2 (proved; exact for C ≤ 120).** Let g = (A B; C D) ∈ SL₂(ℤ), C > 0, x₀ = −D/C. Put n = ⌈A/C⌉ and g′ = (C, D; nC − A, nD − B). Then g = Tⁿ·S·g′ with S = (0 −1; 1 0), g′ ∈ SL₂(ℤ), 0 ≤ nC − A < C, and

- both rows of g′, as linear forms in x, are positive for x > x₀;
- if nC − A = 0 then g′ = T^D (and C = 1).

Iterating gives g = T^{n_k}·S·T^{n_{k−1}}·S ⋯ S·T^{n₀} with n_j ≥ 1 for 1 ≤ j ≤ k − 1. For the partial products g_j = T^{n_{j−1}}·S ⋯ S·T^{n₀} = (a_j b_j; c_j d_j), j = 1, …, k, both forms a_j·x + b_j and c_j·x + d_j are positive for x > x₀. So the j-th S is applied at the modulus ξ_j = (a_j x + b_j)/(c_j x + d_j) > 0.

Proof. S·g′ = (−(nC − A), −(nD − B); C, D), and Tⁿ adds n times the second row to the first. det g′ = AD − BC. The first row of g′ is (C, D), positive for x > x₀. The second is n·(Cx + D) − (Ax + B): at x₀ it equals −(Ax₀ + B) = 1/C > 0, and its slope nC − A is ≥ 0. If the slope is 0 then C·(nD − B) = 1. Otherwise g′ has a positive lower left entry, its lower form vanishes at a point x₀′ < x₀, and the statement for g′ holds on the larger ray x > x₀′. For the later steps the upper left entry is positive, so n ≥ 1. ∎

The word of (1 0; 2 1) is T·S·T²·S·T, the word of Theorem 23 (v32).

---

## 2. Theorem 29

Let ĝ denote the word of g acting on points, P₁ = T^{n₀}·P, P_{j+1} = T^{n_j}·S·P_j, ĝ·P = T^{n_k}·S·P_k. Explicitly P_j = (a₀/(c_j x + d_j), κ_j, ξ_j) with ξ_j = g_j·x and κ_j = (κ + α_j·x + β_j)/(c_j x + d_j), α_j, β_j ∈ ½ℤ (T adds ½, S divides by the modulus). Put D_g = {x : Cx + D ∉ (−∞, 0]}.

**Theorem 29 (proved).** Let g ∈ SL₂(ℤ) with C > 0.

- (i) For Im x > 0 and all (a, κ): 𝐉(ĝ·P) = Λ_ĝ(P)·𝐉(P)·Ω_ĝ(P) with

    Ω_ĝ(P) = W(P₁)⁻¹·W(P₂)⁻¹ ⋯ W(P_k)⁻¹,  Λ_ĝ = C_T^{n_k}·Λ_S(P_k)·C_T^{n_{k−1}} ⋯ Λ_S(P₁)·C_T^{n₀}.

- (ii) Ω_ĝ and Ω_ĝ⁻¹ continue to meromorphic functions of (a, κ, x) on ℂ × ℂ × D_g. Ω_ĝ⁻¹ has poles at most where some ν(P_j) has a pole (κ_j = (m + ½)ξ_j + n + ½, m, n ≥ 0), and Ω_ĝ at most where some ν(P_j) vanishes (κ_j = −(m + ½)ξ_j − n − ½). det Ω_ĝ is an elementary function divided by Π_j ν(P_j)².

Proof. (i) Induction along the word with the two laws of Theorem 26; (S) holds for all (a, κ) by Proposition M (ii) of v35. (ii) Each ξ_j is a real Möbius map, so it sends non-real x to non-real points, and by Lemma W2 it sends real x > −D/C to positive numbers; its pole −d_j/c_j is ≤ −D/C. So x ↦ P_j is holomorphic on D_g with ξ_j ∈ ℂ \ (−∞, 0], and W(P_j) is meromorphic there with the poles of ν(P_j) (Proposition M (iii)). For Im x > 0, Theorem 26 (S) gives det W = det Δ_y·det 𝐉(P)/(det K·det 𝐉(S·P)); det 𝐉 = −2μ and det K are monomials, and det Δ_y = δ_y² is an elementary function times ν². So det W vanishes exactly where ν does, and W⁻¹ is meromorphic with poles there. ∎

Remarks.

- **Why this is simpler than v33.** In v30–v33 only the matrix 𝐒 of the type y = −q was available. The intermediate points of a word have the types y = ±q^{1/2}, so every second S had to be written through the reflected matrix 𝐒ᶜ, and the words needed the blocks S·T^{2m}·S. Here W exists at every point, and its inverse is known (Theorem 27 of v35): Ω_ĝ = Π_j 𝐀_lat(P_j)·conj W(P_j′) is also a product of state-integral matrices without inverses.
- **The lift.** S and T act on κ through SL₂(ℤ) only up to shifts by the lattice ℤ + ℤx ((S∘T)³ = S²∘τ, v34). So ĝ is a lift of g; another word for g ends at a point with y multiplied by a power of q and z likewise, and the frames there differ by rational matrices (v34 §2, v35 §3).
- **Poles on the real axis.** For a fixed real "type" (κ = t·x + s with real t, s) the poles of ν(P_j) are real points x at which ξ_j is rational. Example: g = (1 0; 2 1), y = −q: κ₂ = 3/2, and ν(P₂) has poles at ξ₂ = 2/3, 2/5, …, that is x = −1/4, −3/8, …, accumulating at −1/2.
- **C < 0 and C = 0.** By the reflection ρ₀: (a₀, κ, x) ↦ (−ā₀, −κ̄, −x̄), which turns S into S⁻¹ and W into its conjugate, a matrix with C < 0 has a cocycle on the same kind of domain, Cx + D ∉ (−∞, 0]. This was not written out. For g = S² = −1 the two moduli x and −1/x are never both in the cut plane at real x; v33 (Theorem 25) shows for y = −q that Ω₋₁ has no continuation across the real axis.

---

## 3. The case y = −q

**Corollary (proved).** For κ = x/2 (y = −q) and g with C > 0, Ω_ĝ is holomorphic in (a, x) on ℂ × D_g.

Proof. κ₁ = ξ₁/2, and κ_{j+1} = κ_j/ξ_j + n_j/2 with n_j ≥ 1 (Lemma W2). So κ_j > 0 at real x > −D/C. A zero of ν(P_j) is a solution of κ_j + (m + ½)ξ_j + n + ½ = 0; multiplied by c_j x + d_j this is a linear equation in x with real coefficients, so its solution is real, and at real points of D_g the left side is positive. ∎

**The relation to v30–v33 (verified, not proved).** For g = γ = (1 0; 2 1) the end point of the word is (z, y) = (z′q′, −1/q′) at the modulus x′ = x/(1 + 2x), where z′ = e^{2πia/(1+2x)}: the frame of v30 at (a′, x′) with z multiplied by q′ and y divided by q′². Numerically, at two points,

  Ω_ĝ(P) = Ω_γ(a, x)·M,  M = 𝐀_y(z′/q′)⁻¹·𝐀_lat(z′/q′, y′)·𝐀_lat(z′, y′/q′) at y′ = −q′,

to 4·10⁻¹⁹, with Ω_γ = 𝐉(P)⁻¹·diag(1, 1/λ, −1/λ)·𝐉(a′; x′) of Theorem 21 (v30), 𝐀_y(z) = [1, 0, 1/(zqy); 0, 0, −1/(zqy); 0, 1, 1/y] the matrix of z → zq, and 𝐀_lat of v34. So the two cocycles differ by the rational matrix of a lattice shift. M is singular where q′ = −1; there y at the end point equals 1, and det Ω_ĝ has a double zero (x = −1/4: |det Ω_ĝ| falls like ε² in the table).

---

## 4. Γ₀(2): Λ_g is multiplicative

Notation of v33 (y = −q, P = (a, x)): for g = (A B; C D) ∈ Γ₀(2), C > 0, g·P = (a/(Cx + D), g·x), Ω_g(P) = Π_j 𝐒(P_j)⁻¹·𝐒ᶜ(P_j′) along the word g = T^{n_k}·Σ_{m_k} ⋯ Σ_{m₁}·T^{n₀}, Σ_m = S·T^{2m}·S, P_j′ = Σ_{m_j}·P_j; it is holomorphic on ℂ × D_g, and 𝐉(g·P) = Λ_g(P)·𝐉(P)·Ω_g(P) for Im x > 0 (Theorem 24). 𝐀(z) is the matrix of a → a + x (𝐒(a + x) = 𝐒(a)·𝐀(z), the same for 𝐒ᶜ), 𝐂(a, x) the one of the dual shift (𝐒(a + 1) = 𝐂·𝐒(a), 𝐒ᶜ(a + 1) = 𝐂ᶜ·𝐒ᶜ(a) with 𝐂ᶜ(a, x) = conj 𝐂(−ā − 1, −x̄)⁻¹; v31 §2). Put 𝐌_n(z, q) = 𝐀(z)·𝐀(zq) ⋯ 𝐀(zq^{n−1}) for n ≥ 0 and 𝐌_{−n}(z, q) = 𝐌_n(zq^{−n}, q)⁻¹.

**Lemma C (covariance; proved).** For a ∈ ℂ, x ∈ D_g, with z_g = e^{2πia/(Cx+D)}, q_g = e^{2πig·x}:

  (C1) Ω_g(a + x, x) = 𝐀(z)⁻¹·Ω_g(a, x)·𝐌_D(z_g, q_g),  (C2) Ω_g(a + 1, x) = Ω_g(a, x)·𝐌_{−C}(z_g, q_g).

(At the image point, 1/(Cx + D) = A − C·x_g and x/(Cx + D) = −B + D·x_g: the shifts by 1 and x become shifts by these lattice vectors, and only their x_g-parts act on the right.)

Proof. One level, P′ = Σ_m·P = (a/(2mx − 1), x/(1 − 2mx)), Ω = 𝐒(P)⁻¹·𝐒ᶜ(P′).

- a → a + x moves a′ to a′ − x′. So Ω ↦ 𝐀(z)⁻¹·Ω·𝐀(z′/q′)⁻¹ = 𝐀(z)⁻¹·Ω·𝐌₋₁(z′, q′).
- a → a + 1 moves a′ to a′ − 1 − 2m·x′. So Ω ↦ 𝐒(P)⁻¹·𝐂(a, x)⁻¹·𝐂ᶜ(a′ − 1, x′)⁻¹·𝐒ᶜ(P′)·𝐌_{−2m}(z′, q′). Now 𝐂 = [1, −1, 0; 0, p, −p/T; 0, −1, 0] depends on p = e^{−πi/x} and T = e^{πi(2a−1)/x} only, and 𝐂ᶜ(α, ξ) is the inverse of the same matrix at (p(ξ), p(ξ)⁴/T(α, ξ)) (v31 §2). Since 1/x′ = 1/x − 2m and a′/x′ = −a/x: p(x′) = p and T(a′ − 1, x′) = e^{−πi(2a+3)/x} = p⁴/T(a, x). Hence 𝐂ᶜ(a′ − 1, x′) = 𝐂(a, x)⁻¹, and Ω ↦ Ω·𝐌_{−2m}(z′, q′).

This is the lemma for Σ_m (C = 2m, D = −1). For Tⁿ, Ω = 1 and the statement is 𝐀(z)⁻¹·𝐀(z) = 1. General lattice vectors follow by composing, and the levels of a word telescope: the image vector of one level is the input vector of the next, and Tⁿ changes neither z nor q nor the x-part of a lattice vector. ∎

**Theorem 30 (proved).** Let g₁, g₂ ∈ Γ₀(2) with c₁, c₂ > 0 and c₁₂ > 0 for g₁g₂. Let U be the set of x with x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}; it is the complex plane without the real points x ≤ max(−d₂/c₂, −d₁₂/c₁₂). Then:

- (i) Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P) for a ∈ ℂ, x ∈ U;
- (ii) Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P) for Im x > 0.

More generally, two words in the Tⁿ and Σ_m for the same g give the same Ω and the same Λ on every connected set of x on which both products are holomorphic and which meets the lower half-plane.

Proof. Put Y(a, x) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)·Ω_{g₁g₂}(P)⁻¹ on U. It is holomorphic in (a, x), entire in a, invertible, and of the form [1, ∗; 0, ∗].

- *Y is periodic.* By (C2) for g₂ the first factor gets 𝐌_{−c₂}(z₂, q₂) on the right. The point g₂·P moves by A₂ − c₂·x₂, so by Lemma C the second factor gets 𝐌_{−c₂}(z₂, q₂)⁻¹ on the left and 𝐌_n(z₁₂, q₁₂) on the right, where n is the x₁₂-part of (A₂ − c₂x₂)/(c₁x₂ + d₁) = A₁₂ − c₁₂·x₁₂, that is n = −c₁₂. By (C2) for g₁g₂ the third factor gets 𝐌_{−c₁₂}(z₁₂, q₁₂)⁻¹ on the left. So Y(a + 1) = Y(a).
- *Y commutes with the shift.* In the same way, with (C1): Y(a + x) = 𝐀(z)⁻¹·Y(a)·𝐀(z).
- *Y = 1 below the axis.* For Im x < 0 (then |q| > 1), Y is a matrix of Laurent series in z converging on ℂ \ {0} with 𝐀(z)·Y(zq) = Y(z)·𝐀(z). By Lemma U of v31, Y = 1.
- *Continuation.* U is connected (it contains both half-planes and a real ray: at real x the three conditions are c₂x + d₂ > 0 and c₁₂x + d₁₂ > 0, since c₁·g₂x + d₁ = (c₁₂x + d₁₂)/(c₂x + d₂)). So Y = 1 on U: (i).
- *(ii).* For Im x > 0, Theorem 24 (i) for g₂ at P, for g₁ at g₂·P and for g₁g₂ at P gives Λ_{g₁}(g₂P)·Λ_{g₂}(P)·𝐉(P)·Ω_{g₂}(P)·Ω_{g₁}(g₂P) = 𝐉(g₁g₂P) = Λ_{g₁g₂}(P)·𝐉(P)·Ω_{g₁g₂}(P). With (i) and the invertibility of 𝐉 and Ω the Λ's agree.

The general statement has the same proof, with Y the quotient of the two products. ∎

Remarks.

- **On the "short proof" of stress test v3 (F3, W.7).** The report expected that the multiplicativity follows because Λ_g is the elementary part of Theorem 24 (i) and 𝐉 is invertible. These two facts give X·𝐉 = 𝐉·Y⁻¹ with X = Λ_{g₁g₂}⁻¹·Λ_{g₁}·Λ_{g₂}; any block matrix X = 1 ⊕ X₂ is compatible with this for a suitable Y. The content is Y = 1, a statement about state integrals for two different words. It is the general form of Theorem 22 (i) of v31, and the proof is the one given there.
- **Why the detour through |q| > 1.** Lemma U is false for |q| < 1 (v31 §4). So the cocycle property on the upper half-plane, where the frames live, is proved on the lower one, where they do not.
- **What this settles.** Open item 2 of v33 §6. The numerical evidence of the stress test (1000 pairs, 10⁻³⁰) concerned (ii); (i) is checked here on pairs whose product has a word different from the concatenated one.

---

## 5. Numerical checks (`psi_star/v37/run_log.txt`)

| check | result |
|---|---|
| Lemma W2: all g with C ≤ 120, D ∈ [−2C, 2C], three (A, B) each: the word reproduces g; all partial forms positive on x > −D/C | exact; 52 635 matrices, 543 327 applications of S, no failure |
| Theorem 29 (i) at nine (g, P): g = (1 0; 2 1), (2 1; 3 2), (1 0; 3 1), (0 −1; 1 0), (1 −1; 1 0), (3 1; 5 2), (2 −1; 5 −2), (3 2; 4 3), (1 1; 2 3); y = −q, ±q^{1/2} and two generic κ; one to three applications of S; 20 digits | ≤ 1.1·10⁻¹⁵ (six of them ≤ 3·10⁻¹⁸) |
| Theorem 29 (ii), double precision, circles around real points of the domain, relative to max\|Ω\|: g = (1 0; 2 1), y = −q, \|x + 0.15\| = 0.12 (contains x = −1/4, a pole of ν(P₂)); (2 1; 3 2), y = −q, \|x + 0.3\| = 0.1; (2 −1; 5 −2), y = −q^{1/2}, \|x − 0.8\| = 0.1 | negative Fourier modes ≤ 10⁻¹⁰; against 20 digits above the axis ≤ 2.4·10⁻¹¹ |
| the same for g = (1 0; 3 1), κ = 0.2 + 0.1i fixed, \|x − 0.2\| = 0.05 | 10⁻⁸ (the double-precision code loses digits here) |
| y = −q, g = (1 0; 2 1): \|det Ω_ĝ\| at x = −1/4 + ε, ε = 0.04, 0.02, 0.01, 0.005 | 1.64, 0.46, 0.12, 0.031 (∝ ε²) |
| Ω_ĝ = Ω_γ·M at two points (§3) | ≤ 3.7·10⁻¹⁹ |
| §4: 𝐂ᶜ(a′ − 1, x′)·𝐂(a, x) = 1 at P′ = Σ_m·P, 200 random points | 7·10⁻¹⁵ relative to the size of the entries (which reach 5·10¹⁰) |
| Lemma C, (C1) and (C2), for g = (1 0; 2 1), (3 2; 4 3), (5 2; 12 5), (1 0; 4 1), one point above and one below the axis | ≤ 6·10⁻¹⁴ above, ≤ 1.2·10⁻¹¹ below |
| Theorem 30 (i) for four pairs whose product word is not the concatenation, e.g. (1 −2; 2 −3)·(7 5; 4 3) = (−1 −1; 2 1): above and on the real axis, two pairs also below | ≤ 4·10⁻¹⁴ above and on the axis, 3·10⁻¹² below |

Numerical remarks.

- Circles for the Fourier test must stay small and away from −D/C: on |x + 0.1| = 0.25 for g = (1 0; 2 1) the entries reach 5·10⁴ and 64 points alias (the essential singularity at −1/2; stress test v3, F2).
- The 20-digit code uses the product formula for Φ_b and is slow when a modulus of the word has imaginary part below about 0.03.
- Below the real axis the v33 code fails when a modulus of the word comes within about 0.01 of the axis; this limits the tests of Theorem 30 there.

---

## 6. Open

1. The cocycle property of Ω_ĝ for general y, and with it the independence of the word up to lattice shifts. It needs Lemma U for the equation of general y, and the covariance of W under the lattice.
2. A proof of the relation Ω_ĝ = Ω_g·M_g between the cocycles of §2 and of v33 for g ∈ Γ₀(2), y = −q (verified for γ).
3. C < 0 by reflection, written out; the natural boundary for general y (v33, Theorem 25, treats y = −q).
4. Unchanged: the comparison of the law of φ₀, φ₁ with a printed source (v36); the older items.

---

## 7. Scripts (`psi_star/v37/`)

- `w1_words.py [Cmax]`: Lemma W2, exact.
- `k1_cocycle.py [a b c]`: Theorem 29 (i) at 20 digits; (ii) in double precision; the comparison with Ω_γ (about 25 minutes).
- `c1_cov.py`: §4 (uses the code of `psi_star/v33/`).
- `cocy2.py`: the word, its partial products, the points, C_T, the continued W, Λ_S, the cocycle. `wnp.py`: W and Ω in double precision.
- `lines.py`, `geny.py` (v35, v34), `fad.py`, `common.py`, `a1_formula.py` (v30): unchanged. `run_log.txt`, `README.md`.
