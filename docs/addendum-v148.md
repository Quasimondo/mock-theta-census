# Mock theta search: addendum v148 (the generating function of the lattice values of k = 1 in closed form: Φ_u(z) = −½·E(z)·(L(sz) + L(s/z)) with L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}; the cone sums of k = 1 as double sums over a, b ≥ 0; the correction polynomials of v147 do not have a product as generating function)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v147.md`, whose open item 1 it takes up: the generating function Π(z) of the correction polynomials π_κ of Observation M33, and then that of the lattice values.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v148/check_v148.py`, own code from the text and from v103, v147; nothing from `corr.py` or `failed.py`; about seven minutes, almost all for the double sums). Observation M34 (a) for κ ≤ 9 below Q²⁰ by a direct expansion of Θ, E, L(sz), H_κ in s = Q^{1/2} and z, against 2u_{−κ} from the cone sums of k = 1 and the three-term relation (only integral powers of Q occur; with Q^{ab+1} in L it fails); (b) in the moment form π_κ = Q^{κ/2}CT[½ΘE(S + L(sz) + L(s/z))H_κ], same range, with π_κ from the recurrence of v147 (with L(sz) − L(s/z) it fails). Lemma P123 (ii) for |N| ≤ 20 below s⁵¹. Corollary 24: the double sums for P₁ and Q·P₃ against the cone sums below Q⁶⁰⁰ (with τ unsigned it fails). Lemma P125 (γ) for κ ≤ 8 below s⁵⁰. Lemma P124 (i) for n ≤ 40, (ii) at two points to 20 digits. §4: π = −c + π̃, π̃(1) = 2^κ − F_{κ+1} and the lowest term κQ^κ for κ ≤ 61; the Mehler formula at one point to 20 digits. Observation M35 (a) for 12 ≤ r ≤ 61 (305 cases; with 5j in place of 7j it fails). Not checked: M34 (b) in the form S − Π/E = g coefficient by coefficient, Lemma P125 (α), (β) apart from Corollary 24, M35 (b), Remarks 2 and 3 of §6. A slip of my own on the way: the cone sum of my v147 check ran its outer index only to √(24P), which suffices for P = 160 (its range) but not for P = 600, where the boundary |X| = |Y| with exponent about Y²/60 needs √(60P); widened in both scripts, same result at P = 160.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 6 results read line by line and tested independently, closing the `M34 (b)` coefficient-by-coefficient and `M35 (b)` gaps). `Lemma P123` (i), (ii) (`|N| ≤ 40`, `s¹⁰⁰`); `Lemma P124` ((i) exact `n ≤ 60`, (ii) Kronecker at 3 complex `(Q, z)` to max rel. err **`1.26 × 10⁻⁶²`**); **`Observation M34`** ((a) `κ ≤ 12` below `Q²⁸`; **(b) directly as `S − Π/E = g` coefficient by coefficient for `|r| ≤ 10`, `s⁵⁶`**); `Corollary 24` ((i) `P₁, Q·P₃` extended to **`Q¹²⁰⁰`**; (ii) exact dual sequence `û_r` for `r ≤ 24`, `Q¹⁰⁰`); `Lemma P125` (α), (β), (γ) direct Laurent CT (`κ ≤ 12`, `s⁵⁶`); **`Observation M35`** ((a) `294` cases `r ≤ 60` + Mehler; **(b) all six `k = 2` single sums below `Q¹²⁰`**, confirming bounds `{c: 6, π: 11, π̃: 7}` and nonzero counts `[81, 105]/120`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exact arithmetic, to the stated ranges; no proof), **classical** (from memory where it says so), **derivation**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v103, v147: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1; u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); c_κ the remainder; [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m} the q-Hermite polynomials; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; E(z) = 1/((sz; Q)∞(s/z; Q)∞); S(z) = Σ_{n≥0} (Q)_nQ^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}); π_κ the polynomials of Observation M33. CT is the constant term in z. All series are taken in ℚ[z, z⁻¹][[s]]: power series in s whose coefficients are Laurent polynomials in z. New here:

    L(x) = Σ_{a,b≥0} Q^{ab}·x^{a+b+1} = Σ_{a≥0} x^{a+1}/(1 − x·Qᵃ) = Σ_{n≥1} γ_n·xⁿ,   γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)}.

---

## 0. Summary

1. **Observation M34 (verified here; proved, given Theorem 144 of v149, which is (a) for every κ, and Corollary 29 of v154, which is (b); §1).** For κ ≤ 60, below Q²⁹⁸,

       u_{−κ} = −½·Q^{κ/2}·CT[ Θ(z)·E(z)·H_κ(z)·L(sz) ].

   In words: the generating function of the lattice values against the q-Hermite polynomials is Φ_u(z) = −½·E(z)·(L(sz) + L(s/z)), an infinite product times the even part of one series of Lambert type. With Observation M33 (Theorem 149 of v154) this is the same as Π(z) = E(z)·(S(z) + L(sz) + L(s/z)) for the generating function of the π_κ, which was checked separately. So Π is not a product (v147 expected one), but it and Φ_u are known in closed form.
2. **Lemma P123 (proved; §2).** Θ(z)E(z) is a product of two theta series, and CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2) with τ(N) = (−1)^{⌊N/3⌋}Q^{N(N+2)/6} for N ≢ 2 mod 3 and τ(N) = 0 otherwise. **Lemma P124 (proved; one part classical; §2).** L(x) = x²L(Qx) + x(1 + x)/(1 − x), and the odd part L(sz) − L(s/z) is the quotient of products s·(Q)∞Θ(z)E(z)²/(z⁻¹ − z).
3. **Corollary 24 (proved, given Theorem 144 of v149, which is Observation M34 (a) for every κ; §3).** Every lattice value is a finite combination of double sums over a, b ≥ 0 of signed powers of Q; for κ = 0,

       P₁ = ½·Σ_{a,b≥0} Q^{ab + n/2}·(τ(n) − τ(n − 2)),   n = a + b + 1,

   with the quadratic form (a² + 8ab + b²)/6 of discriminant 60, the field ℚ(√15) of the cone sums of k = 1. The formulas for P₁ and Q·P₃ were checked against the cone sums below Q¹⁰⁰⁰. The dual sequence of the lattice values (Observation M32 (b)) is given exactly by such sums.
4. **Lemma P125 (proved; §3).** Observation M34 is equivalent to three statements: the two formulas for P₁ and Q·P₃, and CT[Θ·E·L(sz)·((z + z⁻¹ − s)H_{κ+1} − H_κ)] = 2Q·s^κ for κ ≥ 0. By Lemma P123 each is an identity between explicit double sums. All three are proved in v149.
5. **Observation M35 (verified; §4).** The polynomials π_κ are −c_κ + π̃_κ with π̃_κ(1) = 2^κ − F_{κ+1} (proved). The dual sequence of π̃ has the shape of Observation M32 with the partial sums Σ_{|n|≤j} (−1)ⁿQ^{n(3n−1)/2} of the pentagonal series in place of (Q)∞. For k = 2 the single sums with c, π or π̃ in place of the lattice values are, times (Q)∞, series with small coefficients that are not sparse: replacing the lattice values by the moments of Θ·E·S gives no shortcut.

What did not work is listed in §6 Remark 1, with the tests.

What this changes: the lattice values of k = 1, which so far were defined by two cone sums and a recurrence, have one formula (a theorem since v149). The sums over the lattice values in Observation M30 become constant terms of theta series against E(z)L(sz). Nothing is proved about them here.

---

## 1. The closed form

**Observation M34 (verified here; proved, given Theorem 144 of v149, which is (a) for every κ, and Corollary 29 of v154, which is (b); (b) is Observation M33 in another form).**

(a) For 0 ≤ κ ≤ 60, below Q²⁹⁸ (for κ ≤ 40 below Q¹⁹⁸ in the default run),

    u_{−κ} = −½·Q^{κ/2}·CT[ Θ(z)·E(z)·H_κ(z)·L(sz) ] = ¼·Q^{κ/2}·CT[ Θ(z)·E(z)·H_κ(z)·g(z) ],   g(z) = −(L(sz) + L(s/z)).

The lattice values on the left are computed from the cone sums P₁, P₃ of v103 and the three-term relation. The two forms are equal because Θ, E, H_κ are symmetric under z → 1/z.

(b) For |r| ≤ 12, below s⁸⁸, the coefficient of z^r in S(z) − Π(z)/E(z) is that of g(z), where Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ:

    Π(z) = E(z)·(S(z) + L(sz) + L(s/z)).

The coefficient of z^r and of z^{−r} in g is g_r = −s^r·γ_r = −Σ_{j=0}^{r−1} s^{r + 2j(r−1−j)} for r ≥ 1, and g₀ = 0:

    g₁ = −s,  g₂ = −2s²,  g₃ = −2s³ − s⁵,  g₄ = −2s⁴ − 2s⁸,  g₅ = −2s⁵ − 2s¹¹ − s¹³.

*How (a) and (b) are related (proved).* CT[½Θ(z)H_κ(z)H_λ(z)] = δ_{κλ}(Q)_κ (classical), and a symmetric f with CT[½Θ·f·H_κ] = 0 for every κ is zero (the H_κ span the symmetric Laurent polynomials, so every coefficient of the symmetric series Θf vanishes, and Θ is not a zero divisor). So (a) for every κ says that the function with the moments 2Q^{−κ/2}u_{−κ} is E·g, and Observation M33 for every κ says that the function with the moments Q^{−κ/2}(2u_{−κ} + π_κ) is E·S. Given (a), (b) is Observation M33 in another form; and (b) is a statement about the polynomials π_κ alone,

    π_κ = Q^{κ/2}·CT[ ½·Θ(z)·E(z)·(S(z) + L(sz) + L(s/z))·H_κ(z) ],

with no cone sum in it.

*What Φ_u is.* The sum Σ_κ H_κ(z)·Q^{−κ/2}u_{−κ}/(Q)_κ does not converge coefficientwise in s (u_{−κ} has order about κ/2 in Q). Φ_u is the symmetric series with CT[½Θ·Φ_u·H_κ] = Q^{−κ/2}u_{−κ} for every κ; by the uniqueness just shown there is at most one, and (a) says that it is −½E(z)(L(sz) + L(s/z)). For Π the sum converges, since π_κ = O(Q^κ).

*How it was found.* Π(z) was computed from the π_κ. It is not a product, but in a scratch computation (Q)∞·Π(z)/E(z) had small coefficients. Then S(z) − Π(z)/E(z), which by Observation M33 should be 2Φ_u(z)/E(z), was computed: its coefficients are the polynomials g_r above, and the exponents r + 2j(r − 1 − j) were read off for r ≤ 13.

---

## 2. The weight and the series L

**Lemma P123 (proved).** (i) Θ(z)·E(z) = (1 − z⁻²)·[Σ_m (−1)^m Q^{m²−m} z^{2m}]·[Σ_l s^{l²} z^l] / (Q²; Q²)∞.

(ii) For every integer N, θ_N := CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2), where τ(N) = (−1)^{⌊N/3⌋}·Q^{N(N+2)/6} if N ≢ 2 mod 3 and τ(N) = 0 if N ≡ 2 mod 3. θ_{−N} = θ_N.

θ₀ = 2, θ₁ = s, θ₂ = −1, θ₃ = −s − s⁵, θ₄ = −Q⁴, θ₅ = s⁵.

*Proof.* (i) (z²; Q)∞ = (z²; Q²)∞(Qz²; Q²)∞ and (Qz²; Q²)∞ = (sz; Q)∞(−sz; Q)∞, so (z²; Q)∞/(sz; Q)∞ = (z²; Q²)∞(−sz; Q)∞, and the same with 1/z. Hence ΘE = (z²; Q²)∞(z⁻²; Q²)∞ · (Q)∞(−sz; Q)∞(−s/z; Q)∞. By the Jacobi triple product (classical) the second factor is Σ_l s^{l²}z^l, and (z²; Q²)∞(z⁻²; Q²)∞ = (1 − z⁻²)·(z²; Q²)∞(Q²z⁻²; Q²)∞ = (1 − z⁻²)·Σ_m (−1)^m Q^{m²−m} z^{2m}/(Q²; Q²)∞.

(ii) The constant term of z^N times the product of the two theta series is Σ_m (−1)^m Q^{m²−m}s^{(N+2m)²} = Σ_m (−1)^m Q^{3m² + (2N−1)m + N²/2}. Write 2N − 1 = 6j + ε with ε ∈ {1, −1, 3}, that is N = 3j + 1, 3j, 3j + 2. Then 3m² + (6j + ε)m = 3(m + j)² + ε(m + j) − 3j² − εj, and Σ_m (−1)^m Q^{3m² + εm} is (Q²; Q²)∞ for ε = ±1 (Euler's pentagonal number theorem, classical) and 0 for ε = 3 (m → −m − 1 changes the sign). So the sum is (Q²; Q²)∞·(−1)ʲQ^{N²/2 − 3j² − εj}, and N²/2 − 3j² − εj = N(N + 2)/6 in both cases. This gives τ(N); the factor 1 − z⁻² gives τ(N) − τ(N − 2). The symmetry holds because Θ and E are symmetric. ∎

**Lemma P124 ((i) proved; (ii) classical, from memory, verified numerically).** (i) γ₁ = 1, γ₂ = 2 and γ_n = Q^{n−2}γ_{n−2} + 2 for n ≥ 3; equivalently

    L(x) = x²·L(Qx) + x(1 + x)/(1 − x).

(ii) For Q < |x| < 1, L(x) − L(Q/x) = x·(Q)∞²(x²; Q)∞(Q/x²; Q)∞ / ((x; Q)∞(Q/x; Q)∞)². For x = sz:

    L(sz) − L(s/z) = s·(Q)∞·Θ(z)·E(z)² / (z⁻¹ − z).

*Proof.* (i) In γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)} the terms j = 0 and j = n − 1 are 1, and for 1 ≤ j ≤ n − 2, with j = j′ + 1, j(n − 1 − j) = j′(n − 3 − j′) + n − 2. (ii) Kronecker's identity (classical, from memory): Σ_{a,b≥0} Q^{ab}xᵃyᵇ − Σ_{a,b≥1} Q^{ab}x^{−a}y^{−b} = (Q)∞²(xy)∞(Q/(xy))∞/((x)∞(Q/x)∞(y)∞(Q/y)∞) for Q < |x|, |y| < 1. Put y = x and multiply by x: the first sum becomes L(x), and x·Σ_{a,b≥1} Q^{ab}x^{−a−b} = Σ_{a,b≥0} Q^{ab}(Q/x)^{a+b+1} = L(Q/x). For x = sz, (Qz²)∞ = (z²)∞/(1 − z²). ∎

So only the even part of L(sz) carries information that is not a product; Observation M34 uses exactly this part.

---

## 3. What a proof needs, and the double sums

**Lemma P125 (proved).** (i) For every w in ℚ[z, z⁻¹][[s]] and y_κ = CT[w·H_κ],

    y_{κ+2} − s·y_{κ+1} − Q^{κ+1}·y_κ = CT[ w·((z + z⁻¹ − s)·H_{κ+1} − H_κ) ].

(ii) Observation M34 (a) holds for every κ if and only if

    (α)  P₁ = ½·CT[Θ·E·L(sz)],
    (β)  Q·P₃ = ½·s·CT[Θ·E·(z + z⁻¹)·L(sz)],
    (γ)  CT[ Θ·E·L(sz)·((z + z⁻¹ − s)·H_{κ+1} − H_κ) ] = 2Q·s^κ  for every κ ≥ 0.

*Proof.* (i) H_{κ+2} = (z + z⁻¹)H_{κ+1} − (1 − Q^{κ+1})H_κ (classical), so H_{κ+2} − sH_{κ+1} − Q^{κ+1}H_κ = (z + z⁻¹ − s)H_{κ+1} − H_κ. (ii) Put v_κ = −½s^κy_κ with w = ΘE·L(sz). The lattice values are determined by u₀, u₋₁ and u_{−κ−2} − Q·u_{−κ−1} − Q^{κ+2}u_{−κ} = −Q^{κ+2}. For v this relation reads s^{κ+2}(y_{κ+2} − s·y_{κ+1} − Q^{κ+1}y_κ) = 2Q^{κ+2}, that is (γ) by (i); (α), (β) are v₀ = u₀, v₁ = u₋₁ (H₁ = z + z⁻¹). ∎

*Remark (proved).* For the weight alone, CT[½ΘE·H_κ] = s^κ (orthogonality and E = Σ_λ H_λ s^λ/(Q)_λ, classical), so CT[½ΘE·((z + z⁻¹ − s)H_{κ+1} − H_κ)] = −Q^{κ+1}s^κ. In generating functions (i) reads: with K_t(z) = 1/((tz)∞(t/z)∞) = Σ_κ H_κ t^κ/(Q)_κ, Σ_κ ((z + z⁻¹ − s)H_{κ+1} − H_κ)t^κ/(Q)_κ = K_t(z)·((z + z⁻¹ − t)(z + z⁻¹ − s) − 1), so (γ) is CT[Θ·K_s·K_t·L(sz)·((z + z⁻¹ − t)(z + z⁻¹ − s) − 1)] = 2Q/(st; Q)∞.

**Corollary 24 (proved, given Theorem 144 of v149, which is Observation M34 (a) for every κ).** With θ_N of Lemma P123 and n = a + b + 1:

(i) u_{−κ} = −½·Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{a,b≥0} Q^{ab + n/2}·θ_{n+κ−2m}. In particular

    P₁ = ½·Σ_{a,b≥0} Q^{ab + n/2}·θ_n,     Q·P₃ = ½·Σ_{a,b≥0} Q^{ab + (n+1)/2}·(θ_{n+1} + θ_{n−1}).

(ii) The dual sequence of the lattice values (v147 §1) is û₀ = −½·Σ_{a,b≥0} Q^{ab+n/2}θ_n and, for r ≥ 1, û_r = −½·Q^{[r odd]/2}·Σ_{a,b≥0} Q^{ab+n/2}(θ_{n+r} + θ_{n−r}).

*Proof.* L(sz) = Σ_{a,b≥0} Q^{ab}sⁿzⁿ, so CT[ΘE·z^k·L(sz)] = Σ_{a,b≥0} Q^{ab}sⁿθ_{n+k}; expand H_κ. For (ii) collect the terms m and κ − m (v147 §2). ∎

The two formulas for P₁ and Q·P₃ are (α), (β); they were checked directly against the cone sums below Q¹⁰⁰⁰ (§5), and they are proved in v149 (Lemma P130).

*Remark (proved in v149, Lemma P130).* In the terms with τ(n) the exponent is ab + n/2 + n(n + 2)/6 = (5Y² − 3X² + 22)/120 with Y = 2a + 8b + 7, X = 10b + 7, and n ≢ 2 mod 3 is Y ≡ ±1 mod 6. The cone sum P₁ has the exponent Y²/24 − X²/40 + 22/120 on X ≡ 3 mod 10, Y ≡ 1 mod 6, |X| ≤ |Y|. So, up to the signs of X and Y, both sides of (α) are sums of the same kind of term over points of the same lattice. The summand is symmetric in a and b, and |Y| − |X| = 2(a − b): the terms with a ≥ b are exactly the points of the cone, with a = b on its edge. This, with the terms τ(n − 2) in the coordinates Y = 2a + 8b + 3, X = 10b + 3 and a comparison of the signs, is the proof of (α) and (β) in v149. No automorphism of the form a² + 8ab + b² is needed.

---

## 4. The correction polynomials

Let π̃₀ = 0, π̃₁ = Q, π̃_{κ+2} = Q^{κ+2}π̃_κ + Q·π̃_{κ+1} + Q^{κ+2}h_κ with h_κ = Σ_m [κ; m]Q^m = Q^{κ/2}H_κ(s⁻¹).

**Proved.** π_κ = −c_κ + π̃_κ (the three recurrences are linear with the sources 1 + h_κ, −1, h_κ and the same start apart from π₁ = π̃₁ = Q, c₁ = 0). π̃_κ(1) = 2^κ − F_{κ+1} with the Fibonacci numbers F₁ = F₂ = 1 (at Q = 1 the recurrence is p_{κ+2} = p_κ + p_{κ+1} + 2^κ; induction). So π_κ(1) = 2^κ − 1 and c_κ(1) = 1 − F_{κ+1}.

**Verified (κ ≤ 82).** π̃_κ = κ·Q^κ + higher terms.

**Classical (from memory; checked for i, j ≤ 12 as polynomial identities).** The source of π̃ has a product as generating function: Σ_{i,j≥0} h_{i+j}αⁱβʲ/((Q)_i(Q)_j) = (Qαβ)∞/((α)∞(Qα)∞(β)∞(Qβ)∞) (the Mehler formula for the Rogers–Szegő polynomials at the argument Q). The solution π̃ of the recurrence does not.

**Observation M35 (verified).** (a) Let π̃̂_r be the dual sequence of π̃ (v147 §1) and b_r(j) = jr − (5j² + 7j)/2. For 12 ≤ r ≤ 82 and 0 ≤ J ≤ ⌊(2r − 7)/10⌋ − 1 (582 cases),

    π̃̂_r ≡ −2·Q^{⌈r/2⌉−1}·Σ_{j=0}^{J} (−1)ʲ·Q^{b_r(j)}·(1 − Q^{2j+1})·Σ_{|n|≤j} (−1)ⁿ·Q^{n(3n−1)/2}   mod Q^{⌈r/2⌉−1+b_r(J+1)}.

With Observation M32 (a): below the turn, the dual sequence of π = π̃ − c is −2Q^{⌈r/2⌉−1}Σ_j (−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})·((Q)∞ + Σ_{|n|≤j} (−1)ⁿQ^{n(3n−1)/2}).

(b) For k = 2, put 𝔲₊[x] = Σ_i Q^{i²−i}x_{2i}/(Q)_{2i} and 𝔲₋[x] = Σ_i Q^{i²}x_{2i+1}/(Q)_{2i+1} (the two single sums of v104 with a sequence x in place of the lattice values). For x = c, π, π̃ the six series have coefficients up to 4.7·10⁹ below Q¹²⁰; times (Q)∞ their coefficients are at most 6, 11, 7 in absolute value, and 81 to 105 of the 120 are not zero.

---

## 5. Numerics

`psi_star/v148/corr.py` (python-flint; part 3 with mpmath; 30 seconds; `python3 corr.py 600 60` for the larger range of part 1, 67 seconds, `run_log_60.txt`).

| Part | What | Range |
| --- | --- | --- |
| 1 | M34 (a): Θ·E·g as a Laurent series in z with coefficients in ℤ[[s]], its moments against H_κ, against the lattice values from the cone sums | κ ≤ 40 below Q¹⁹⁸; κ ≤ 60 below Q²⁹⁸ |
| 1 | Lemma P123 (ii) against the coefficients of Θ·E | \|N\| ≤ 150, below s⁴⁰⁰ |
| 1 | the double sums of Corollary 24 for P₁ and Q·P₃ against the cone sums | below Q¹⁰⁰⁰ |
| 2 | M34 (b): S − Π/E against g | \|r\| ≤ 12, below s⁸⁸ |
| 3 | Lemma P124 (ii); the partial fractions of E (§6 Remark 2); the poles of S (§6 Remark 3) | Q = 0.3, 0.55; 22 digits |
| 4 | π = −c + π̃, π̃(1), the lowest term; the Mehler formula | κ ≤ 82; i, j ≤ 12 |
| 5 | M35 (a) | 12 ≤ r ≤ 82: 582 cases |
| 6 | M35 (b) | below Q¹²⁰ |

`psi_star/v148/failed.py` (8 seconds, `run_log_failed.txt`): the region fit of §6 Remark 1 (iii), 12 ≤ r ≤ 30, and the relation of §6 Remark 1 (viii), |N| ≤ 12 below s³⁴⁰.

---

## 6. Remarks

1. **What did not work.** Listed with the test that was made, so that it is not tried again in the same form.

   | # | What was tried | Test and outcome | What it rules out, what stays open |
   | --- | --- | --- | --- |
   | (i) | A product for Π(z), expected in v147 from the Mehler formula | Π computed from the π_κ (part 2 of `corr.py`); it equals E·(S + L(sz) + L(s/z)) to the range of M34 (b) and has a double pole at sz = 1 (Remark 3) | The Mehler formula gives a product only for the source of the recurrence (§4); Π itself is not a product. Closed |
   | (ii) | A closed form for π̃_κ made of Rogers–Szegő polynomials, as a particular solution of its recurrence | A search over small parameters, run inline; the script and its ranges were not kept. Nothing found | Weak evidence only. No longer needed: M34 (b) gives the π_κ as moments |
   | (iii) | ĉ_r + π̃̂_r exactly, as the sum of Observation M32 with the pentagonal index restricted to j < \|n\| ≤ N(j), N(j) = ⌊(r − 5j + const)/3⌋, four constants in [−6, 6] | `failed.py` part A, 12 ≤ r ≤ 30: the best constants leave 848 of 1215 monomials wrong | With constants in this box the region is not bounded by lines of slope −5/3 in (j, n); other shapes were not tried. For the lattice values Corollary 24 (ii) gives the dual sequence exactly; for the remainder alone the region stays unknown |
   | (iv) | The single sums of k = 2 with π_κ in place of the lattice values, as a shortcut to (★) of v104 through Observation M33 | Observation M35 (b): times (Q)∞ the coefficients are small, but 81 to 105 of 120 are not zero, the same as for the remainder | Replacing u by the moments of Θ·E·S moves the difficulty into π. No shortcut |
   | (v) | A numerical test of (★) through the constant terms CT[ϑ(z)Φ_u(z)] | None made: these constant terms are the single sums by construction | Only an evaluation of the constant terms in closed form carries information (§7 item 4) |
   | (vi) | (γ) of Lemma P125 by the substitution z → Qz, to use L(x) = x²L(Qx) + x(1 + x)/(1 − x) | As functions E(Qz) = −sz·E(z) and Θ(Qz) = Q⁻³z⁻⁴(1 − Q²z²)/(1 − z²)·Θ(z), but z → Qz is not defined on ℚ[z, z⁻¹][[s]] (the coefficient of z⁻ⁿ in E has order n in s), and moving the contour from \|z\| = 1 to \|z\| = Q crosses the pole of E at z = s | A proof on this route needs the residues at the poles of E. Not carried further; (γ) was proved in v149 by another route (the moments against Θ alone) |
   | (vii) | (γ) in the generating form of the Remark in §3, through the moments of zⁿ against Θ·K_s·K_t | No closed form for these moments was recalled; no computation was made | Not a tested failure. With t = 0 the moments are the θ_N of Lemma P123; the second parameter is the obstacle. In v149 the q-Mehler formula takes the place of these moments |
   | (viii) | A relation for λ_N = Σ_{n≥1} γ_n sⁿ τ(n + N) from the recurrence of γ_n and τ(M + 3) = −Q^{M+5/2}τ(M) | Derived and checked (`failed.py` part B, \|N\| ≤ 12 below s³⁴⁰): λ_N + Q^{−N−7/2}λ_{N+5} = s·τ(N + 1) + 2Σ_{n≥2} sⁿτ(n + N) | True, but it has step 5 in N, while (γ) mixes N with step 2 through the H_κ. It was not connected with (γ), and the proof of v149 does not use it |

   A trap in the computations: Π(z) below sᴹ needs the π_κ for every κ ≤ M (the term κ has order s^κ), and S(z) as a Laurent series needs the powers z^r up to about |r| = M/2, since 1/((1 − sz)(1 − s/z)) decays only like s^{|r|}. A first run that cut either too early showed large or wrong coefficients.
2. **For every k (interpretation).** By v147 §3 item 2 every single sum 𝔑_{r,ρ} of the collapse is CT[ϑ_{r,ρ}(z)Φ_u(z)] with a difference ϑ_{r,ρ} of two theta series. With Φ_u = −½E(z)(L(sz) + L(s/z)), and E(z) = (Q)∞⁻²·Σ_j (−1)ʲQ^{j(j+1)/2}/(1 − szQʲ) summed over all integers j (classical, from memory; checked numerically), these are sums over a, b ≥ 0, one theta index and j, divided by (Q)∞². Observation M30 is then an identity between such sums and cone sums. Not worked out, not tested in this form.
3. **The poles of S (verified numerically).** In x = sz, S has simple poles at x = Q^{−i} (i ≥ 0) and, by symmetry, at x = Q^{i+1}; the coefficient of 1/(1 − xQⁱ) is (−1)ⁱQ^{(i+1)(i+2)/2}/(Q)∞ · Σ_{k≥0} (−1)ᵏQ^{k(k+3)/2+ki}(Q)_{i+k}/((Q)_k(Q)_{2i+k+1}). L(x) has the coefficient Q^{−i(i+1)} there. They do not cancel in S + L(sz) + L(s/z): with the simple pole of E at sz = 1, Π(z) has a double pole there, in agreement with the lowest coefficient of π_κ growing linearly in κ.
4. **The two-variable form (proved, formal).** For a sequence x_κ put F_x(α, β) = Σ_{i,j} x_{i+j}αⁱβʲ/((Q)_i(Q)_j), so that Φ_x(z) = F_x(z/s, 1/(sz)). With D_α = (1 − T_α)/α (T_α: α → Qα), D_αF_x = D_βF_x, and x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} + Q^{κ+2}f_κ for every κ is (D_αD_β − Q·D_α − Q²T_αT_β)F_x = Q²T_αT_βF_f. For the remainder f = −1 and the right side is −Q²/((Qα)∞(Qβ)∞); for π̃ it is Q² times the product of §4 at (Qα, Qβ).

---

## 7. Open

1. A proof of Observation M34 (a): done in v149 (Theorem 144). (α), (β) by folding the quadrant along a = b; (γ) through the moments against Θ alone and the q-Mehler formula.
2. A proof of Observation M33, now in the form M34 (b): the polynomials π_κ as moments of Θ·E·(S + L(sz) + L(s/z)). Done in v154 (Theorem 149, Corollary 29).
3. With Corollary 24 (ii), which holds without condition since v149: Observation M32 (b) exactly, that is the dual sequence of the lattice values as (Q)∞ times a sum, beyond the turn of the exponents.
4. The sums over the lattice values of Observation M30 as constant terms against E(z)L(sz), first for k = 2: (★) of v104 as an identity between explicit sums. (Done for k = 2 in v150: Theorem 145.)
5. Whether the formula of Observation M34, or the double sum for P₁, is in the literature on Cohen's function and the forms of Bringmann, Lovejoy and Rolen. No search was made.

## Scripts

`psi_star/v148/corr.py` (the six parts of §5), `run_log.txt`, `run_log_60.txt`; `failed.py` (what did not work, §6 Remark 1 (iii), (viii)), `run_log_failed.txt`; `README.md`.
