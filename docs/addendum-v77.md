# Mock theta search: addendum v77 (the signed weights: the other side of f₁\*, f₀\* as Laurent coefficients of a theta quotient, and a formula with the Rogers–Ramanujan sums)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v76.md` §5: the sums with the signed weights. Result: the Appell–Lerch sum in their generating function is a mock constant plus an elliptic function with a double pole (Theorem 74). By Theorem 66 of v73, the correction that turns these sums into the canonical other side of ψ₁\*, ψ₀\* (v72) replaces that mock constant by a modular one. So the other sides of f₁\*, f₀\* are the Laurent coefficients, at z⁰ and z¹ in the annulus |Q| < |z| < 1, of one explicit theta quotient in z (Theorem 75), and they are Lambert-type series in the Rogers–Ramanujan sums G, H and their neighbours. Lemma P39 and Theorem 66 themselves are not rederived; Theorem 66 is used. Scripts and output are in `psi_star/v77/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v77/check_v76_79.py`, own code from the text, numerics at 40 digits at q = 0.25 + 0.2i, z = 0.45 − 0.3i; nothing from the scripts of v76–v79; a spot check). Theorem 74, both equalities (Σ zⁱq^{i(i−1)/2}Ψ_i = E(z)m(1, q, −z) to 8·10⁻³⁵ with i from −150 to 160; m(1, q, −z) = 𝔪 − J₁³T(z)²/(4ψ²) to 10⁻⁴⁰); Theorem 75 (b) in both forms (the mean at ±q^{1/2}); Theorem 75 (a) against my exact series of 2Ψ₁, 2Ψ₀ (from my v72/v73 checks) at Q = 0.06 + 0.05i, to 2·10⁻¹⁷, the truncation of those series. Not checked: the Lambert formula of Theorem 75 (c) term by term.

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order, or numerics), **from memory** (a statement of the literature that was not looked up; not used in any proof).

Notation of v76 (base q, |q| < 1; j(x; q); ν_i; Υ_i; the signed sums Ψ_i = Σ_j (−1)ʲq^{j²+ij}α_{j+i−1}/(q;q)_j with α_n = Σ_{m=0}^{n} (−1)^mq^{−m(m+1)/2}, α₋₁ = 0, α_{−n−2} = α_n; m(x, q, z) as in v64). In addition:

  E(z) = (q/z;q)∞·j(−z; q),  J₁ = (q;q)∞,  ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = (q²;q²)∞/(q;q²)∞,  T(z) = j(z; q)/j(−z; q),
  𝔪(q) = [1 + 4Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)]/(4ψ(q))  (the Lambert series of v64),
  ρ_n = Σ_{j≥0} q^{j²+nj}/(q;q)_j  (n ∈ ℤ; ρ₀ = G(q), ρ₁ = H(q), the Rogers–Ramanujan functions),
  φ_ev = ½[φ(q^{1/2})⁴ + φ(−q^{1/2})⁴] = 1 + 24q + 24q² + 96q³ + …  (v73),  ĉ = φ_ev/(4J₁³).

From v72, v73, with Q = q: X, Y, U_±, and the other side (Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋ of (ψ₁\*, F(−q)); these two functions are called Ψ₁, Ψ₀ in v72 and carry the circle here, because Ψ_i now denotes the lattice sums. R₀ = ν₀, R₁ = ν₁.

---

## 0. Summary

1. **Theorem 74 (proved).** For |q| < |z| < 1, Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·Ψ_i = E(z)·m(1, q, −z), and

     m(1, q, −z) = 𝔪(q) − [J₁³/(4ψ²)]·T(z)².

   So the three generating functions of v76 are E(z) times 1, times an odd theta quotient, and times (a mock constant minus an elliptic function with a double pole at z = −1). With the Laurent series of T this gives q^{i(i−1)/2}(Ψ_i − 𝔪·ν_i) = −((−1)ⁱ/(2ψ))·Λ_i for all i ∈ ℤ, where

     Λ_i = ½·q^{i(i−1)/2}ρ_i + Σ_{k≥1} [q^{(i−k)(i−k−1)/2}·ρ_{i−k} + q^{k+(i+k)(i+k−1)/2}·ρ_{i+k}]/(1 + qᵏ).

2. **Theorem 75 (proved, given Theorems 66, 67 of v73).** Put Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i. Then

     (Ψ₁°, Ψ₀°) = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q;Q)∞),  Σ_i zⁱq^{i(i−1)/2}·Ψ̂_i = E(z)·[ĉ − (J₁³/(4ψ²))·T(z)²].

   The right side is a theta quotient in z: in the generating function of the signed sums, the mock constant 𝔪 is replaced by the modular constant ĉ = φ_ev/(4J₁³). And ĉ is the mean of the elliptic function at the two points ±q^{1/2}: ĉ = (J₁³/(4ψ²))·½[T(q^{1/2})² + T(−q^{1/2})²].
3. **The other sides in closed form.** With the canonical choice (v75, Theorem 71):

     f₁\* ↦ 2Ψ₁° = (1/(−Q;Q)∞)·{ −ĉ·R₀(Q) + Λ₀/(2ψ(Q)) },  Λ₀ = ½G + Σ_{k≥1} Q^{k(k+1)/2}(ρ_{−k} + ρ_k)/(1 + Qᵏ),
     f₀\* ↦ 2Ψ₀°/Q = (1/(−Q;Q)∞)·{ ĉ·R₁(Q) + Λ₁/(2ψ(Q)) },  Λ₁ = ½H + Σ_{k≥1} [Q^{k(k−1)/2}ρ_{1−k} + Q^{k(k+3)/2}ρ_{1+k}]/(1 + Qᵏ).

   Exact to Q⁴⁰: these are −5Q − 16Q² − 41Q³ − … and 1 + 6Q + 21Q² + …, with integer coefficients. Every ρ_n is a combination of G and H (ρ_n − ρ_{n+1} = q^{n+1}ρ_{n+2}). So the other side of the sign-twisted pair is built from its own Nahm sums R₀, R₁ at Q and from the untwisted Rogers–Ramanujan pair at Q.
4. **Reading.** The sign-twisted functions on the other side of the axis are Fourier coefficients in z of a meromorphic theta quotient whose poles, z ∈ −q^ℤ, lie on the boundary of the annulus. That such coefficients are mock modular is the general picture of Zwegers and of Dabholkar, Murthy and Zagier (from memory; not used). The freedom of v67, v75 is the constant: another solution W + E(Z)s^h replaces ĉ by ĉ − 2(−Q;Q)²∞·E(Z)·σ^h(Q).
5. **Not done.** A proof of Theorem 66 in this picture (it is what identifies the constant ĉ), and with it Lemma P39; the meaning of Ψ̂_i for i ≠ 0, 1 (taken up in v78).

---

## 1. The Appell–Lerch sum with x = 1

**Theorem 74 (proved).**

- (a) For |q| < |z| < 1: Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·Ψ_i = z·(q/z;q)∞·Σ_{r∈ℤ} z^rq^{r(r+1)/2}/(1 + zq^r) = E(z)·m(1, q, −z).
- (b) m(1, q, −1) = 𝔪(q), and m(1, q, −z) = 𝔪(q) − [J₁³/(4ψ²)]·T(z)² for z ∉ −q^ℤ.
- (c) For |q| < |z| < 1: T(z) = (2ψ/J₁³)·[½ + Σ_{k≥1} (−1)ᵏ(zᵏ + qᵏz^{−k})/(1 + qᵏ)].
- (d) (q/z;q)∞·j(z; q) = Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}·ρ_n·zⁿ for z ≠ 0. Hence, for all i ∈ ℤ, q^{i(i−1)/2}·(Ψ_i − 𝔪·ν_i) = −((−1)ⁱ/(2ψ))·Λ_i.

*Proof.* (a) The proof of Theorem 72 (c) of v76 with α in place of β. The bounds are the same (|q^{n(n+1)/2}α_n| ≤ Σ_r |q|^{r(r+1)/2} for n ≥ 0, and O(|q|^{N+1}) for n = −N − 2). For n ≥ 0, with n = m + r: Σ_{r,m≥0} z^{m+r}(−1)^mq^{r(r+1)/2+rm} = Σ_{r≥0} z^rq^{r(r+1)/2}/(1 + zq^r). For n = −N − 2, with α_n = α_N and N + 1 = m + r, r ≥ 1: z⁻¹·Σ_{r≥1} z^{−r}q^{r(r+1)/2}/(1 + q^r/z), and r → −r turns each term into z^rq^{r(r+1)/2}/(1 + zq^r). The last equality is the definition of m: m(1, q, −z) = z·j(−z; q)⁻¹·Σ_r z^rq^{r(r+1)/2}/(1 + zq^r).

(b) At z = 1 the series is Σ_r q^{r(r+1)/2}/(1 + q^r) = ½ + 2Σ_{r≥1} q^{r(r+1)/2}/(1 + q^r) (the terms r and −r are equal), and j(−1; q) = 2(−q;q)²∞(q;q)∞ = 2ψ. So m(1, q, −1) = 𝔪. Let M(z) = m(1, q, −z). It is invariant under z → qz (v73, proof of Lemma P40) and holomorphic outside −q^ℤ. At z → −1 the term r = 0 gives Σ_r … = 1/(1 + z) + O(1) and j(−z; q) = (1 + z)·J₁³·(1 + O(1 + z)), so M(z) = −1/(J₁³(1 + z)²) + O(1/(1 + z)). T is holomorphic outside −q^ℤ, T(qz) = −T(z), and T(z) = 2ψ/(J₁³(1 + z)) + O(1) at z → −1. So M + [J₁³/(4ψ²)]·T² is invariant under z → qz with at most a simple pole in each period annulus. The residues of f(z)·dz/z over a period annulus add up to 0, so there is no pole, and the function is constant. T(1) = 0 gives the constant M(1) = 𝔪.

(c) Let S(z) be the bracket. Summing the geometric series, S(z) = ½ − Σ_{n≥0} (−1)ⁿzqⁿ/(1 + zqⁿ) + Σ_{n≥1} (−1)ⁿ(qⁿ/z)/(1 + qⁿ/z), a meromorphic function on ℂ∖{0} with simple poles on −q^ℤ. Shifting n: S(qz) = ½ − z/(1 + z) − 1/(1 + z) + [the same two sums with opposite signs] = −S(z). At z → −1, S(z) = 1/(1 + z) + O(1). So T − (2ψ/J₁³)·S is holomorphic on ℂ∖{0} (the poles at the other points of −q^ℤ cancel by the two functional equations) and changes sign under z → qz. Its Laurent coefficients satisfy c_n·(qⁿ + 1) = 0, so it vanishes.

(d) By (E1) of v76, (q/z;q)∞ = Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j; multiply by j(z; q) = Σ_n (−1)ⁿq^{n(n−1)/2}zⁿ and collect zⁱ: the exponent is j² + ij + i(i−1)/2 and the sign (−1)ⁱ. Now E(z)·T(z)² = (q/z;q)∞·j(z; q)·T(z). By (a), (b) and Theorem 72 (a) of v76, Σ_i zⁱq^{i(i−1)/2}(Ψ_i − 𝔪ν_i) = −[J₁³/(4ψ²)]·(q/z;q)∞·j(z; q)·T(z); insert (c) and compare the coefficients of zⁱ in the annulus. The series for Λ_i converges: q^{n(n−1)/2}ρ_n = O(|q|^{n²/4−|n|}) for n → −∞. ∎

*Remark (the recurrence of ρ).* ρ_n − ρ_{n+1} = Σ_{j≥1} q^{j²+nj}/(q;q)_{j−1} = q^{n+1}·ρ_{n+2}. So ρ_n = a_n·G + b_n·H with Laurent polynomials a_n, b_n in q, for every n ∈ ℤ.

---

## 2. The canonical other side

**Theorem 75 (proved, given Theorems 66 and 67 of v73; Theorem 67 is given Theorems 20, 37 and Proposition Q).** Let Ψ̂_i = Ψ_i − (𝔪 − ĉ)·ν_i, i ∈ ℤ, with q = Q.

- (a) (Ψ₁°, Ψ₀°) = X·U₊ + Y·U₋ = (−Ψ̂₀, Q·Ψ̂₁)/(2(−Q;Q)∞).
- (b) For |q| < |z| < 1: Σ_i zⁱq^{i(i−1)/2}·Ψ̂_i = E(z)·[ĉ − (J₁³/(4ψ²))·T(z)²] = (q/z;q)∞·(J₁³/(4ψ²))·[T₊·j(−z; q) − j(z; q)²/j(−z; q)], with T₊ = ½[T(q^{1/2})² + T(−q^{1/2})²]. Equivalently 𝔪 − ĉ = ½[m(1, q, q^{1/2}) + m(1, q, −q^{1/2})].
- (c) For all i ∈ ℤ: q^{i(i−1)/2}·Ψ̂_i = ĉ·q^{i(i−1)/2}·ν_i − ((−1)ⁱ/(2ψ))·Λ_i.

*Proof.* (a) In the proof of Theorem 65 of v73: (−Ψ₀, Q·Ψ₁) = Q^{1/8}𝐯₀ = 2(−Q;Q)∞·[(𝒮/(Q²;Q²)∞)·U₊ + Y·U₋]. By Theorem 66, 𝒮/(Q²;Q²)∞ = X − ½(Q;Q²)²∞·(𝔪 − ĉ). By Lemma P37, U₊ = (−Q;Q)∞·(ν₀, −Q·ν₁), and (Q;Q²)∞(−Q;Q)∞ = 1. So

  (−Ψ₀, Q·Ψ₁) = 2(−Q;Q)∞·[X·U₊ + Y·U₋] − (𝔪 − ĉ)·(ν₀, −Q·ν₁),

which is (a); X·U₊ + Y·U₋ = (Ψ₁°, Ψ₀°) is Theorem 67.

(b) The first equality is Theorem 74 (a), (b) and Theorem 72 (a) of v76. For the second: T(±q^{1/2}) = [(±q^{1/2};q)∞/(∓q^{1/2};q)∞]². With a = (q^{1/2};q)∞, b = (−q^{1/2};q)∞: a·b = (q;q²)∞, T₊ = (a⁸ + b⁸)/(2(q;q²)⁴∞), and ψ²(q;q²)⁴∞ = J₁², so (J₁³/(4ψ²))·T₊ = J₁(a⁸ + b⁸)/8. And φ(q^{1/2}) = b²J₁, φ(−q^{1/2}) = a²J₁ (Jacobi's product), so φ_ev = ½J₁⁴(a⁸ + b⁸) and ĉ = J₁(a⁸ + b⁸)/8. The last statement is Theorem 74 (b) at z = ∓q^{1/2}.

(c) Theorem 74 (d). ∎

**Corollary (the other sides of f₁\*, f₀\*; the canonical choice of Theorem 71 of v75).**

  f₁\* ↦ 2Ψ₁° = −Ψ̂₀/(−Q;Q)∞ = (1/(−Q;Q)∞)·{ −ĉ·R₀(Q) + Λ₀/(2ψ) },  f₀\* ↦ 2Ψ₀°/Q = Ψ̂₁/(−Q;Q)∞ = (1/(−Q;Q)∞)·{ ĉ·R₁(Q) + Λ₁/(2ψ) },

with Λ₀ = ½G + Σ_{k≥1} Q^{k(k+1)/2}(ρ_{−k} + ρ_k)/(1 + Qᵏ) and Λ₁ = ½H + Σ_{k≥1} [Q^{k(k−1)/2}ρ_{1−k} + Q^{k(k+3)/2}ρ_{1+k}]/(1 + Qᵏ).

*Remarks.*

1. **The freedom.** By Theorem 71 the candidates are (X + E(Z)σ^h)·U₊ + Y·U₋. Adding E(Z)σ^h·U₊ = E(Z)σ^h·(−Q;Q)∞·(ν₀, −Qν₁) replaces Ψ̂_i by Ψ̂_i − 2(−Q;Q)²∞·E(Z)σ^h·ν_i, that is ĉ by ĉ − 2(−Q;Q)²∞·E(Z)·σ^h(Q) in (b). So the set of other sides is: one elliptic function with a double pole, plus a constant that the law leaves free; the solution of slowest growth has the mean of the elliptic function at ±q^{1/2} as its constant. By v78, 2(−Q;Q)²∞σ^h = −4ĉ, so the constants of the candidates are ĉ·(1 + 4E(Z)) (Proposition V there). These are the two points where the generating function of the rigid solution Υ vanishes (Lemma P45 of v76). The lattice sums Ψ_i themselves have the mock constant 𝔪.
2. **What Theorem 66 says in this picture.** Its right side X − 𝒮/(Q²;Q²)∞ = ½(Q;Q²)²∞[𝔪 − ĉ] is the difference between the mock constant and the modular one. Theorem 66 is used in (a); it is not reproved here. A proof in this picture would need the generating function of the sums of tails that define X and Y in v72.
3. **Integrality.** 2Ψ₁° and 2Ψ₀°/Q have integer coefficients to Q⁴⁰ (§3 line a), although the formula has the denominators 4J₁³ and 2ψ and the terms 1/(1 + Qᵏ). Round 8 of the stress test found the same to Q³⁰ from the series of v72.
4. **The other indices.** Ψ̂_i is defined for all i. The index is the step a → a + x of the kernel integrals, that is z → zq in F(z). Whether Ψ̂_i is the other side of F at the points −qⁱ was not examined here. v78 takes this up: the sequence Ψ̂_i continues the two functions to the whole lattice as a solution of the image of the functional equation of F.

---

## 3. Numerics (`psi_star/v77/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | Theorem 75 (c) for i = 0 … 3: Ψ̂_i from the definitions of Ψ_i, ν_i, 𝔪, ĉ against the formula with ρ_n; exact power series with rational coefficients | true to q⁴⁰ |
| a | −Ψ̂₀/(−q;q)∞ and Ψ̂₁/(−q;q)∞ against the coefficients of 2Ψ₁ (14) and 2Ψ₀/Q (10) printed in v72; all coefficients to q⁴⁰ integers | true |
| b | m(1, q, −1) = 𝔪; Theorem 74 (b); ĉ as the mean of T² and 𝔪 − ĉ as the mean of m; at (q, z) = (0.3, 0.6 + 0.2i), (0.1 + 0.35i, −0.4 + 0.5i), (−0.3 + 0.2i, 1.7 − 0.4i) | ≤ 1.3·10⁻²⁹ |
| b | Theorem 74 (c) at the two points inside the annulus | ≤ 1.2·10⁻³⁰ |

2Ψ₁° = −5Q − 16Q² − 41Q³ − 82Q⁴ − 153Q⁵ − 260Q⁶ − 396Q⁷ − 550Q⁸ − 679Q⁹ − 654Q¹⁰ − 266Q¹¹ + 878Q¹² + 3488Q¹³ + 8672Q¹⁴ + 18238Q¹⁵ + …; 2Ψ₀°/Q = 1 + 6Q + 21Q² + 64Q³ + 150Q⁴ + 326Q⁵ + 655Q⁶ + 1230Q⁷ + 2196Q⁸ + 3778Q⁹ + 6258Q¹⁰ + 10046Q¹¹ + ….

---

## 4. Open items

1. Theorem 66 in this picture (Remark 2), and a reason for the constant ĉ that does not go through the integrals: why the mean at ±q^{1/2}. Taken up in v78: the rigid component Y is forced by the two divergent expansions of the image of the functional equation of F (Theorem 76 there). The constant ĉ is not: the solutions that remain differ by terms beyond all orders, and 2(−Q;Q)²∞σ^h = −4ĉ, so the constants of the candidates are ĉ·(1 + 4E(Z)) (Proposition V there).
2. The other indices (Remark 4; taken up in v78), and the same for the half-integer lattice with signed weights ((I2) of v59, proved in v61).
3. The modular completion of the Laurent coefficients of E(z)·[ĉ − (J₁³/(4ψ²))T(z)²], and from it the law of Ψ₁°, Ψ₀° under Q → the other cusps; whether this theta quotient or the series 2Ψ₁°, 2Ψ₀°/Q are in the literature.
4. Unchanged: whether another principle fixes the bilateral sum (v75); the Borel structure of v74; a proof that W(e^{−ε}) − ¼ρ₊ stays bounded (v71 §3, the paragraph on the exponent in (b)).
5. An independent check.

## Scripts

`psi_star/v77/signed.py [a b] [order]` (1 second), `run_log.txt` (complete output), `README.md`.
