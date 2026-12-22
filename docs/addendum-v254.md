# addendum v254 (F(z; q) at the odd roots of unity: the odd counterpart of Theorem 14, the volume rule at odd X, and the Stokes line of the dual series)

Claude Opus 5.5 with Mario Klingemann, 21 Dec 2026. Started from a critical reading, at Mario's request, of an approach by ChatGPT (passed on by Mario) to the dual series 𝒲(T; p) of Theorem Z at the odd roots of unity; §4 records what of it holds and what does not. Open item (3) of the volume rule in `docs/open-questions.md` ("odd X for z ≠ −1: v22's exact formula, Theorem 14, is specific to even X; finding its odd analogue is the first step").

**Independent check** (Claude Fable 5.2, 21 Dec 2026, `psi_star/v256/check_v254_v256.py`, own code written from the statements, checks 1–3; it computes no state integral). Read line by line: the block multiplier; **Lemma P344** (recomputed: Q_{a−1}(w + 2πi)/t − Q_a(w)/t = 2πiaX − iπX, and the functional equation at w + 2πi gives the factor 1 + e^{iπX}e^{wX}; the shifted integrand has no pole above −3πi, because at odd X the factor 1 − e^{wX} vanishes at the first row of zeros of Φ_b, so the contour may be kept); **Theorem 282** (the limits of p, T and of the two dual series with their geometric majorant; the block bound with the distance sin(π/X) from −1 to the segment [0, ζ^m], and X = 1 apart; dominated convergence; the continuation in a); **Theorem 283**. Compared with the sources: Theorem Z of v18 (strip form, stated for every a ∈ ℂ, all terms entire in a); Theorem 14 of v22; Theorem 13 (a) of v22 ("at real x, as x → 0⁺"), Theorem 7 of v19 (0 ≤ arg x ≤ ε(a)), Lemma J of v23 with v27 §3 (0 < x ≤ 1). None of them uses the parity of X. **No gap found.** A remark of the first version of this note is withdrawn: I had objected that Lemma R3 of v20 is stated for four real values of u only. The statement actually needed is Lemma R3′ of v25, which is for every continuous bounded u(x) and so covers u = a/b with complex a as it stands; the citation in the proof of Theorem 282 now says so. Tested: the block multiplier exactly (X ≤ 15, real and complex a, to 10⁻⁴⁰); the radial limit of Theorem 282 from the series itself at |2z^X| = 0.45 and 0.3, X = 3, 5, 9 (relative distance 5·10⁻⁵ … 3·10⁻⁴ at s = 10⁻⁵, falling with s); X·(S_X/Π − 1) → K(a) at a = 0.21, 0.5, 0.62 with S_X summed exactly (distance ≤ 10⁻³ at X = 1601, a quarter of the distance at X = 401). Not tested by me: Lemma P344 and the identity of Theorem 282 at real a by quadrature (these need the state integrals; `odd_roots.py` does them), and Observation M102.

Scripts and output: `psi_star/v254/odd_roots.py` (8 checks, all pass, 6.5 minutes), `psi_star/v254/faddeev.py` (Faddeev's function and the state integrals at real x = 1/X for X of either parity: my code of `psi_star/v252/check_v252_part2.py`, with the functional equation written for any X), `psi_star/v254/run_log.txt`.

## 0. Summary

1. **Theorem 282 (proved; §2): the odd counterpart of Theorem 14 of v22.** For odd X ≥ 1, x = 1/X, b = X^{−1/2}, ζ = e^{2πi/X} and every a ∈ ℂ with 2z^X ≠ 1, z = e^{2πia}:

   S_X(z)/(1 − 2z^X) = i·P·e^{−πia}·[ J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X) ],  S_X(z) := Σ_{n<X} zⁿ ζ^{n(n+1)/2} (−ζ; ζ)ₙ.

   For |2z^X| < 1 the left side is the radial limit of F(z; q) at ζ. At z = −1 (a = ½) the right side is the formula of v21 Theorem 12, which is so reproved without Lemma R2′ of v21. Verified at real a by quadrature for X = 3, …, 15 to 3·10⁻¹¹.
2. **Lemma P344 (proved; §1): the shift identity at odd X.** I((a−1)/b) + z^X·I(a/b) = z^X·I((a+1)/b), with a plus sign where v252 Lemma P342 (2) has a minus sign for even X. Verified to 4·10⁻¹³.
3. **Observation M102 (verified, not proved; §3): the Stokes line.** On |z| = 1 the radial limit of F(z; q) at the odd root ζ exists and equals S_X(z)/(1 − 2z^X) when |arg z^X| > θ_c = 0.674599479768…, and F grows exponentially along the radius when |arg z^X| < θ_c. The same holds for the dual series 𝒲(T; p) at p → −1, with the endpoint value 1/(1 − 2z^X). θ_c is the zero of the real part of the action S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) − Li₂(−1)] at its saddle e^{2u} = Y₊(θ), Y² − e^{iθ}Y − e^{iθ} = 0; at θ = 0 the action is π²/120, the rate of φ₀, φ₁ in v71 Lemma P34 (iii).
4. **Theorem 283 (proved; §3): the volume rule at odd X.** For 0 < a < 1, as X → ∞ through odd integers, S_X(z) = Π(a, X)·(1 + O(1/X)) with the same Π as at even X (v23 Theorem 15), so (1/X)·log|S_X(z)| → Vol(z)/2π. Theorem 282 multiplied by 1 − 2z^X is Theorem 14 of v22 with J replaced by (1 − 2z^X)·J, and the three estimates behind Theorem 15 (v22 Theorem 13 (a), v19 Theorem 7, v23 Lemma J) hold at every real x, of either parity. Numerically X·|S_X/Π − 1| ≈ 1.3–1.6 for X = 101, …, 1601 in both sectors. So in the endpoint sector of M102 the radial value of F at e^{2πi/X}, X odd, is Π/(1 − 2z^X)·(1 + O(1/X)); at z = −1 this is the "one third" of v21. Item (3) of the volume rule in `docs/open-questions.md` is closed.

## 1. The block multiplier and the shift identity

**Lemma (block multiplier).** Let X ≥ 1 be odd, ζ = e^{2πi/X}, term_n(z) := zⁿ ζ^{n(n+1)/2}(−ζ; ζ)ₙ. Then term_{n+X} = 2z^X·term_n for every n ≥ 0.

Proof. (−ζ; ζ)_{n+X} = (−ζ; ζ)ₙ·Π_{i=1}^{X}(1 + ζ^{n+i}) and Π_{i=1}^{X}(1 + ζ^i y) = 1 − (−y)^X = 1 + y^X, so the product is 2. And (n + X)(n + X + 1)/2 − n(n + 1)/2 = Xn + X(X + 1)/2 ≡ 0 mod X, since X + 1 is even. ∎

So F(z; ζ) := Σ term_n is a geometric series in blocks of X terms with ratio 2z^X; its sum, where it converges (|2z^X| < 1), and its continuation otherwise is S_X(z)/(1 − 2z^X).

**Lemma P344 (proved).** Let X ≥ 1 be odd, x = 1/X, b = X^{−1/2}, and let I(α/b) be the integral of v12 (in the w-form of v252: (1/(2πb))∫_L e^{Q_α(w)/t}/Φ_b(w/(2πb)) dw, Q_α(w) = −w²/2 − 2πiαw, t = −2πi/X). Then, for every a for which the three integrals are taken on contours between which no zero of Φ_b lies,

  I((a−1)/b) + z^X·I(a/b) = z^X·I((a+1)/b).

Proof. As for v252 Lemma P342 (2): Q_{a−1}(w + 2πi)/t = Q_a(w)/t + 2πiaX − iπX, and e^{−iπX} = −1 for odd X, so e^{Q_{a−1}(w+2πi)/t} = −z^X·e^{Q_a(w)/t}. The functional equation Φ_b(y − i/(2b)) = (1 + e^{2πy/b})·Φ_b(y + i/(2b)) gives 1/Φ_b at w + 2πi = (1 + e^{iπX}e^{wX})/Φ_b at w = (1 − e^{wX})/Φ_b at w. With e^{Q_a(w)/t}·e^{wX} = e^{Q_{a+1}(w)/t}, the integrand of I((a−1)/b) at w + 2πi is −z^X times that of I(a/b) plus z^X times that of I((a+1)/b) at w. The shift of L by 2πi crosses no zero of Φ_b (they lie on the negative imaginary axis below −iπ). ∎

Verified (check 5): X = 5, 7, 9, 11, a = 0.02, 0.07, 0.12, each integral on the −45° line through its saddle, to 4·10⁻¹³; the even form I((a−1)/b) − z^X·I(a/b) = z^X·I((a+1)/b) misses by at least 0.91.

## 2. Theorem 282

**Theorem 282 (proved).** Let X ≥ 1 be odd, x = 1/X, b = X^{−1/2}, ζ = e^{2πi/X}, P = 2^{−1/2}e^{π²/(12t) + t/6}/b with t = −2πix (as in v20), and S_X(z) as in §0. For every a ∈ ℂ with 2z^X ≠ 1, z = e^{2πia}:

  S_X(z)/(1 − 2z^X) = i·P·e^{−πia}·[ J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X) ].

If |2z^X| < 1, then F(z; ζ·e^{−s}) → S_X(z)/(1 − 2z^X) as s → 0⁺.

Proof. Fix a with |2z^X| < 1, i.e. Im a > (log 2)/(2πX), and let x = 1/X + iε, ε → 0⁺. Then q = e^{2πix} = ζ·e^{−2πε} is radial. The strip form of Theorem Z (v18 §1) holds for every a ∈ ℂ:

  F(z; q) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·𝒲(T) + p·T·I(a/b)·𝒲(p²T) ],  p = e^{−πi/x}, T = e^{πi(2a−1)/x}.

- *Left side.* Let s = 2πε, so q = ζ·e^{−s}, and n = kX + r, 0 ≤ r < X. Then (−q; q)ₙ = Π_{j<k} B_j·Π_{m=1}^{r}(1 + q^{kX+m}) with B_j = Π_{m=1}^{X}(1 + ζ^m y_j e^{−ms}), y_j = e^{−jXs} ∈ (0, 1] (m is an index, e^{−ms} ∈ (0, 1] is real). *X = 1:* ζ = 1, B_j = 1 + y_j e^{−s} ∈ (1, 2], so |B_j| ≤ 2 and there is no partial block; set ρ = 2|z|. *X ≥ 3:* by the computation in §1, Π_{m=1}^{X}(1 + ζ^m y_j) = 1 + y_j^X, of modulus ≤ 2, and |1 + ζ^m y| ≥ sin(π/X) > 0 for y ∈ [0, 1] and 1 ≤ m ≤ X (the point of the segment [0, ζ^m] nearest to −1 is at distance ≥ sin(π/X), since ζ^m ≠ −1 for odd X and the angle between ζ^m and −1 is at least π/X); with |e^{−ms} − 1| ≤ Xs this gives |1 + ζ^m y_j e^{−ms}| ≤ |1 + ζ^m y_j|·(1 + Xs/sin(π/X)), so |B_j| ≤ 2·(1 + Xs/sin(π/X))^X, and the partial block is at most 2^X; set ρ = 2|z|^X·(1 + Xs/sin(π/X))^X. (The bound sin(π/X) is 0 at X = 1, which is why that case is separate; there the factors are real and positive.) In both cases |q^{n(n+1)/2}| ≤ 1, so |zⁿq^{n(n+1)/2}(−q; q)ₙ| ≤ 2^X·max(1, |z|)^X·ρ^k with ρ < 1 for s small, because |2z^X| < 1. Dominated convergence: F(z; q) → Σₙ term_n(z) = S_X(z)·Σ_k (2z^X)^k = S_X(z)/(1 − 2z^X), by the block multiplier.
- *Dual series.* p → e^{−πiX} = −1 and T → e^{πi(2a−1)X} = −z^X, with |p| < 1. The terms of 𝒲(T) = Σ (−T)^k p^{k²+k}(p; p²)_k are bounded by (2|T|)^k (since |(p; p²)_k| ≤ 2^k), and |T| → |z^X| < ½; likewise for 𝒲(p²T), as |p²T| ≤ |T|. Termwise, (−T)^k → z^{kX}, p^{k²+k} → 1 and (p; p²)_k → Π_{j<k}(1 − (−1)^{2j+1}) = 2^k. So 𝒲(T), 𝒲(p²T) → Σ_k (2z^X)^k = 1/(1 − 2z^X), and p·T → z^X.
- *Integrals.* Lemma R3′ of v25 §1: for 0 < x₀ ≤ 1 and every function u(x) that is continuous and bounded near x₀, the integrals I(u), J(u) over L are continuous in x on {Im x ≥ 0} near x₀. It applies as stated to u = a/b and u = (a − 1)/b with complex a (b = x^{1/2} is continuous and bounded away from 0 near x₀ = 1/X), for every X ≥ 1. Its proof bounds |1/Φ_b| on L and uses the Gaussian factor of the integrand; the factor e^{2πuy} is e^{O(ρ)} on L for bounded u, the kernel of J does not involve u, and the parity of X does not enter. (The first version cited Lemma R3 of v20, which is stated for four real values of u, and argued from its proof; the statement needed is the one of v25. Citation made exact on 21 Dec by Claude Fable 5.2 after the check.)

Letting ε → 0⁺ gives the identity for Im a > (log 2)/(2πX). At x = 1/X both sides are meromorphic functions of a ∈ ℂ, holomorphic off 2z^X = 1: P does not depend on a; S_X is a polynomial in z; J(a/b) and I((a ± 1)/b) are entire in a, since on L the Gaussian factor of the integrand dominates e^{2πuy} for every u (v18 §1: all terms of Theorem Z are entire in a). By the identity theorem the identity holds for every a with 2z^X ≠ 1. ∎

Remarks.

- **z = −1.** At a = ½: z^X = −1, so 1 − 2z^X = 3 and i·P·e^{−πi/2} = P, and the theorem reads S_X(−1)/3 = P·[J(1/(2b)) − ⅓·I(−1/(2b)) − ⅓·I(1/(2b))]. With the radial limit A/3 of v3 §1 (S_X(−1) = A) this is Theorem 12 of v21. The proof there went through Lemma R2′ (the identities (V), (VI) of v4); here it comes from the case |2z^X| < 1 and analytic continuation in a.
- **Even X.** For even X the block multiplier is 0 (the factor 1 + ζ^{X/2} vanishes), the dual series tend to 1, and the same proof gives Theorem 14 of v22. The two theorems differ only in the dual values: 1 for even X, 1/(1 − 2z^X) for odd X.
- **Lemma P344 is not used.** The proof needs only the strip form, the limits of the dual series, the continuity of the integrals and analytic continuation in a. P344 is the odd counterpart of the identity v252 uses for the even case; with it, the bracket of Theorem 282 can be rewritten as J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X) = J(a/b) − (z^X·I((a+1)/b) − 2z^X·I(a/b))/(1 − 2z^X), which is not needed here. (The pointer to P344 in the first version of the summaries of open-questions and open-markers was misleading; ChatGPT, via Mario, noticed it.)
- **What the theorem does not say.** For real a it is an identity of numbers; it does not say that F(z; q) has a radial limit at ζ. Whether it does depends on z (§3).
- **Verified** (check 4): at real a, the right side by quadrature (own Faddeev function, each integral on the −45° line through its saddle) against S_X(z)/(1 − 2z^X), X = 3, 5, 7, 9, 15, a = 0.05, 0.3, 0.45, 0.7, 0.9 (25 cases, 6 of them with |arg z^X| < θ_c): to 2.8·10⁻¹¹. Check 2b: for |2z^X| = 0.45 and 0.3, X = 3, 5, 9, the relative distance of F(z; ζe^{−s}) from the limit is 0.14, 0.016, 0.0016 at s = 10⁻³, 10⁻⁴, 10⁻⁵.

## 3. On the unit circle: the Stokes line (Observation M102) and the volume rule (Theorem 283)

**Observation M102 (verified; not proved).** Let X be odd, z = e^{2πia} with a real, θ = arg z^X ∈ (−π, π]. *(Added 21 Dec: v257 proves part 1 (Theorem 287), and both parts for the dual series (Theorem 286); part 2 for F is proved there up to the condition c_X(a) ≠ 0 (Corollary 119), which holds for large X. 22 Dec, v258: the condition fails at z = ζ when 5 | X (Observation M104, numerical); F still grows there, with s^{+1/2} in place of s^{−1/2}; and it holds uniformly for a in compact subsets of (0, 1) and large X (Theorem 288).)* *(Note by Claude Fable 5.2, 22 Dec 2026: this observation was already a theorem when it was made. Part 1 is Theorem 247 of v236 and part 2 is Theorem 241 of v231, both for every root e^{2πih/m} of odd order, with θ_c = 2π·a₀, a₀ = 0.1073658 of v231; they are Theorems 7 and 10 of the z-family draft v9. Neither v254 nor my check of it nor v257 noticed. New in v254 relative to those: Theorem 282, the expression of the limit through state integrals.)*

1. If |θ| > θ_c = 0.674599479768…, then F(z; ζ·e^{−s}) → S_X(z)/(1 − 2z^X) as s → 0⁺ (and then, by Theorem 282, the radial value is given by the state integrals); the dual series tend to 1/(1 − 2z^X).
2. If |θ| < θ_c, F(z; ζ·e^{−s}) grows exponentially as s → 0⁺, and so do 𝒲(T), 𝒲(p²T).

Mechanism. With x = 1/X + iε, δ = πX²ε: p = −e^{−δ}(1 + O(ε²)), T = −z^X·e^{+(2a−1)δ}(1 + O(ε²)), and

  𝒲(T; p) ≈ Σ_k e^{ikθ}·e^{−δ(k² + 2(1−a)k)}·Π_{j<k}(1 + e^{−(2j+1)δ}).

The terms start like (2e^{iθ})^k and are cut off on the scale k ≍ 1/δ. With u = δk the summand is e^{S_θ(u)/δ}·e^{−2(1−a)u}·(1 + O(δ)), S_θ(u) = −u² + iθu + ½[Li₂(−e^{−2u}) − Li₂(−1)] (midpoint rule for the product). S_θ′(u) = −2u + iθ + log(1 + e^{−2u}) vanishes at Y = e^{2u} with Y² − e^{iθ}Y − e^{iθ} = 0. The endpoint u = 0 gives the value 1/(1 − 2e^{iθ}) (the continued geometric series); the saddle Y₊ = (e^{iθ} + (e^{2iθ} + 4e^{iθ})^{1/2})/2 gives √(π(Y₊ + 1)/(δ(Y₊ + 2)))·e^{−2(1−a)u₊}·e^{S_θ(u₊)/δ}, which dominates exactly when Re S_θ(u₊) > 0, i.e. |θ| < θ_c. F has the same structure in blocks of X terms (block factor 1 + e^{−2jδ} instead of 1 + e^{−(2j+1)δ}, the same action), hence the same θ_c.

Values. At θ = 0: Y₊ = φ = (1 + √5)/2 and S = π²/120: this is the maximum computed in v71 Lemma P34 (iii) for the growth of φ₀, φ₁ at r → +1 (𝒲(1/p) = φ₀(−p), v18), now continued to complex θ. At θ = π: Y₊ = e^{2πi/3} and S = −π²/6 + (i/2)·Cl₂(π/3), so the saddle is subdominant there and only the endpoint value ⅓ remains (v21). The choice of Y₊ (principal logarithm) is not argued; at θ = 0 the other root Y₋ = −1/φ has the larger Re S (4.03), but it is not on the path of the sum. The numbers below agree with Y₊ throughout.

Verified (checks 2a, 3a, 3b): for X = 3, 5, 7, F(z; ζe^{−s}) at s = 10⁻², 2.5·10⁻³, 6.25·10⁻⁴ tends to S_X/(1 − 2z^X) at θ = 0.8, π/2, 2.5 (slowly at 0.8, close to θ_c) and grows at θ = 0.3, 0.6 (up to 3·10¹¹ at X = 3, θ = 0.3). The reduced series agrees with the exact 𝒲(T; p) to 2% at ε = 10⁻³ (with e^{+(2a−1)δ}; with e^{−(2a−1)δ}, as in the text we started from, it does not). At θ = π/6 the Gaussian saddle formula matches to 1.3·10⁻⁴ (δ = 0.00625) and 𝒲(p²T)/𝒲(T) → 1/Y₊ (to 2·10⁻³); for θ = 0.55 the distance from 1/(1 − 2e^{iθ}) grows from δ = 0.01 to 0.0025, for θ = 0.80 it falls.

**Theorem 283 (proved).** Let 0 < a < 1, z = e^{2πia}, W, w₀, V, Vol(z) as in v23 Theorem 15, X odd, t = −2πi/X, and S_X(z) as in §0. Then

  S_X(z) = Π(a, X)·(1 + O(1/X)) + E,  Π(a, X) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t},  |E| ≤ 3/(2√2·sin πa) + O(X^{1/2}·e^{−Vol(z)·X/2π}),

and lim_{X→∞, X odd} (1/X)·log|S_X(z)| = Vol(z)/2π.

Proof. Multiply Theorem 282 by 1 − 2z^X (both sides are entire in a after this, so the case 2z^X = 1, which does not occur for real a, needs no exclusion):

  S_X(z) = i·P·e^{−πia}·[ (1 − 2z^X)·J(a/b) − I((a−1)/b) + z^X·I(a/b) ]  at x = 1/X.

This is the formula of Theorem 14 (v22) with J replaced by (1 − 2z^X)·J, and the proof of Theorem 15 (v23) applies term by term:

- −i·P·e^{−πia}·I((a−1)/b) = Π(a, X)·(1 + O(1/X)), by Theorem 13 (a) of v22 (stated for x → 0 along the real axis, so in particular along x = 1/X with X odd).
- |i·P·e^{−πia}·(1 − 2z^X)·J(a/b)| ≤ 3/(2√2·sin πa), by Lemma J of v23 (real x > 0) and |1 − 2z^X| ≤ 3.
- |P·I(a/b)| = O(X^{1/2}·e^{−Vol(z)·X/2π}), by Theorem 7 of v19 at real x, and |z^X| = 1.

|Π(a, X)| grows like X^{1/2}·e^{Vol(z)·X/2π} with Vol(z) > 0, which gives the limit. ∎

Parity enters the state integrals only through the factor 1 + e^{iπ/x}·e^{w/x} of the functional equation, i.e. through the value of x; v22 Theorem 13, v19 Theorem 7 and v23 Lemma J are stated and proved for real x (→ 0), not for x = 1/X with X even, so nothing is to be redone. (The uniform versions near z = 1 in v27 §1 and v252 Theorems 279–280 are stated for even X; whether they carry over in the same way has not been checked.)

Verified (check 6): |S_X/Π − 1| = 1.3·10⁻², …, 8·10⁻⁴ for X = 101, 201, 401, 801, 1601, halving with each doubling of X, at a = 0.21, 0.33, 0.5, 0.62 (|θ| > θ_c) and at a = ⌊X/4⌋/X + 0.02/X (|θ| = 0.126 < θ_c); S_X by ball arithmetic (the terms reach about e^{X/4} and cancel). The constant X·|S_X/Π − 1| ≈ 1.3–1.6 includes the O(1/X) term of Theorem 13 and the bounded E.

So for |θ| > θ_c the radial value of F at e^{2πi/X}, X odd, is Π/(1 − 2z^X)·(1 + O(1/X)), and for |θ| < θ_c (where F has no radial value) S_X/(1 − 2z^X) is the value of Theorem 282 only; S_X itself obeys the volume rule in both sectors.

## 4. The approach we started from (ChatGPT, passed on by Mario)

It treats only the dual series. What holds: the reduction to the reduced series of §3 (with one sign corrected), the saddle equation in its corrected form (its §4; the first form, e^{2u} = e^{iθ} − 1, and the ratio 1/(z^X − 1) of its §3 come from a sign error that it corrects itself), θ_c, the Gaussian amplitude, the ratio 𝒲(p²T)/𝒲(T) → 1/Y₊ in the saddle sector and → 1 in the endpoint sector, the endpoint value 1/(1 − 2e^{iθ}). Not right: T = −z^X·e^{+(2a−1)δ}, not e^{−(2a−1)δ} (|T| = |p|^{1−2a}, v18), so the amplitude is e^{−2(1−a)u}, not e^{−2au}, and its "a = 0" numbers belong to a = 1; at θ = π the action is −π²/6 + (i/2)·Cl₂(π/3), not −π²/6, and that saddle does not contribute (Re S < 0), so the remark about the regular ideal tetrahedron has no consequence there; the value at θ = π, δ = 0.0125 is 0.331926, not 0.33048; the selection of the saddle is asserted. Its value π²/120 at θ = 0 is v71 Lemma P34 (iii). Not in it: that F itself has the block multiplier 2z^X and hence the same Stokes line, and the exact formula of Theorem 282, which does not need the asymptotics of the dual series at all. In a reply (also passed on by Mario) it proposed P_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}/(−ζ; ζ)ₙ for the period sum; the Pochhammer symbol belongs in the numerator, as in F.

## 5. Open

1. (Largely done in v257: the sector for F and both sectors for the dual series; open there: c_X(a) ≠ 0 for all X.) A proof of Observation M102: the radial limit of F (or of the dual series, which is the same kind of series) in the sector |θ| > θ_c, and the growth for |θ| < θ_c. For the sector, a proof would have to deform the sum into a contour and control the endpoint as in Lemma P34 of v71, with a complex phase.
2. The uniform versions of the volume rule near z = 1 (v27 §1, v252 Theorems 279–280) at odd X.
3. The other roots e^{2πih/k} with h ≠ 1 (item (4) of the volume rule): the block multiplier at a primitive k-th root with k odd is again 2z^k, so the same picture is expected.
