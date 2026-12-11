# Mock theta search: addendum v190 (the parity term of the odd-even partitions to every order: OE(n) is the arc integral at q = 1 plus (−1)ⁿ times the sum of the first J Bessel terms of the series W of the note, with an error of the size of the next term, for every J; the same for the arc integral and the series M; the coefficients come from one recipe and are those of v45 for j ≤ 20, exactly)

Session of 8 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v189.md`. Task: write out what v189 left unwritten, the expansion of the parity term to every fixed order, and compare its coefficients with the β_j of `docs/odd-even-partitions-note-v4.md`.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v190/check_v190.py`, own code from the text; nothing from `recipe.py`, `orders.py`, `probe.py` or `v45/formal.py`; one minute; 16 checks). **Lemma P193**: the recipe (R) implemented anew in exact arithmetic in ℚ(√5) and ℚ(√−3) (the exponential of S by its grading in the weights of X and τ, the Li_{−k}(w₀) as polynomials in y₀): a_j, b_j for j ≤ 20 equal the 42 exact values of `recipe_log.txt`, the first five of each as printed in §0 item 5, and the α_j, β_j of v45 as printed in `psi_star/v45/run_log.txt` (j ≤ 14, six digits); the parity pattern (rational for even j, a rational multiple of √5 or √−3 for odd j) for j ≤ 20. The recipe against the functions themselves, independently of v45: **Lemma P192** (a), (b): after J terms of the expansion of g_i (0 ≤ σ ≤ 3.8) and g₁ (|σ| ≤ 1), J = 1, …, 6, t = 0.01, 0.004, the remainder is the term J times 1 + r with |r| ≤ 8.2|τ| and 1.6|τ|; on the radius at t = 0.002 the same to within 3 per cent for J = 7, …, 14 for both functions, so fourteen coefficients of each recipe are seen in the function. **Corollary 50**: the remainder after J ≤ 5 terms is 0.32 to 0.95 times √2(2/√3)^{1/2}|b_J|t^J at t = 0.04, 0.02, 0.01, as in the text. **Lemma P191**: R_K = (term K)(1 + r), |r| ≤ 0.26|τ|, K = 1, 2, 3, five points z (three on the unit circle), σ = 0, 1, −2 at t = 0.01 and σ = 3.8 at t = 0.002 (the text's note that σ = 3.8 needs t ≤ 0.004 is consistent with this). **Lemma P194** (a): series, Bessel function and contour integral of 𝔅_j agree; (b) at n = 400 the segment differs from 𝔅_j by 9·10⁻⁴ (j = 0) and 8·10⁻³ (j = 2) relative, against e^{(0.7421−1)√(Vn)} = 6·10⁻³ times a power; the constants 0.74206, 1 − 4/λ³ ≥ ½, 1.05372. **Theorem 198** with my arc integral M*(n) of `check_v189.py`: the quotients (M* − J terms)/(term J), J = 1, …, 6, at n = 900, 1600, 1601 are those of the table of §4 (0.99158 … 0.97534; at n = 900 the columns 5, 6 show the end of the arc, as the text says). **Theorem 197** with exact OE(n): the quotients for J = 1, 2, 3 at n = 1600, 1601 (−0.980, −0.600, 0.082 and −0.982, −0.610, 0.070) and, with M replaced by 20 Bessel terms of the series M, J = 1, …, 10 at n = 6400, 6401, all as in the table; OE − M − (−1)ⁿ(14 terms of W) = −3.3·10⁻¹⁸ and −2.2·10⁻¹⁸ of the amplitude, the same sign at both n. The case J = 1 against Theorem 195. The proofs were read: Lemma P190 (the truncations K = J, L = 5J, P = 2J + 2L and the bookkeeping of the exponents), Lemma P191 (the N = 2K − 1 summations by parts, the degree of the polynomial part below N, |ζ| ≤ 1/δ₀), the identification of c_j/c₀ with the recipe (the linear term of Φ_c at the saddle cancels, X = iv turns β into −Φ″), Lemma P194 (Hankel's formula, the completions of the contours), and the assembly in Theorems 197, 198 (the error terms O(t^{J+3/2}e^{V/(2t)}) and the absorbed exponents 0.75, 0.7421, 0.9053 in units of √(Vn)). No gap found. Remark 2 (a_j = α_j for every j) is correctly left open; the identity is checked for j ≤ 20 only. Slips of my own: constants (π²/20 at 30 digits, the coefficients at 40) carried into a computation at 60 and 90 digits, which first put an error of 10²⁰ into the sum M at n = 6400 and made the test of order 14 fail; and a number read from the wrong log of v45 (now `run_log.txt`, the output of the formal expansion). Both are recorded in `docs/checking-pitfalls.md`.

**Stress test (round 17)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v17_neon.md`, script `psi_star/v192/stress_v17_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 197, Theorem 198, Corollary 50, and Lemmas P190–P194; all printed constants certified on the safe side in Arb balls. **Extension:** exact `flint.fmpq` computation in `ℚ(√5)` and `ℚ(√−3)` of both Recipe `(R)` and an independent `v45` formal saddle expansion confirms `a_j = α_j`, `b_j = β_j`, and the parity pattern for all `0 ≤ j ≤ 25` (extending `j ≤ 20` by 5 orders). Lemma P192 holds at the exact sector edges (`σ = +√15` for `g_i`, `σ = +1` for `g₁`) through `J = 10` (100 dps); Corollary 50 holds on the radius (`t = 0.002`, 180 dps) through `J = 15`; Theorem 197 confirms Remark 1's endpoint-floor cancellation (`|OE − M* − (−1)ⁿW₃|` is 184× smaller than `|W* − W₃|` at `n = 400, J = 3`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (numerically), **interpretation**, **from memory**.

Notation. As in v189: 𝒪(q) = Σ_{m≥0} q^{m(m+1)/2}/(q²; q²)_m = Σ_n OE(n)qⁿ; q = e^{−τ}, Q = e^{−2τ}, τ = t(1 + iσ), t > 0; g_c(τ) = Σ_n cⁿe^{−τn(n+1)/2}/(Q; Q)_n, so that g₁(τ) = 𝒪(e^{−τ}) and 𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ); Φ_c(u) = −u²/2 + ½Li₂(c·e^{iu}); V = Cl₂(π/3); λ = √15; 𝒮 = {t(1 + iσ): t > 0, |σ| ≤ λ}; t_n = (V/(4n))^{1/2}; C₀ = (V/(6π²))^{1/4}; φ = (1 + √5)/2, L = log φ; M*(n) and W*(n) are the parts of Cauchy's integral for OE(n) on |q| = e^{−t_n} over the arcs within the angle λt_n of q = 1 and of q = −1 (v189 §0). New here:

    A₀ = π²/20,   A₁ = iV/2,   𝔅_j(A, n) = (A/n)^{(j+1)/2}·I_{j+1}(2√(An)) = Σ_{m≥0} A^{m+j+1}·n^m/(m!·(m + j + 1)!)

(I_ν the modified Bessel function; the series shows that 𝔅_j is entire in A, so no choice of a root is involved). B_{2k} are the Bernoulli numbers. Li_{−k}, k ≥ 0, are the rational functions Li₀(w) = w/(1 − w), Li_{−k} = (w·d/dw)^k Li₀. C denotes constants that may depend on the order J (or K) of an expansion and on nothing else; "t ≤ t₀" means: for all sufficiently small t, with t₀ depending on the order.

---

## 0. Summary

1. **Theorem 197 (the parity term to every order; proved, given Theorem 195 of v189; §4).** For every J ≥ 1, as n → ∞,

       OE(n) = M*(n) + (−1)ⁿ·Re[(1 + i)·(2/√3)^{1/2}·Σ_{j<J} b_j·𝔅_j(A₁, n)] + O(n^{−3/4−J/2}·e^{√(Vn)}).

   The sum is the series W(n) of Conjecture 1 of the note, cut after J terms, with the coefficients b_j of item 5; the error is of the size of the term j = J. For J = 1 this is Theorem 195.
2. **Theorem 198 (the arc at q = 1 to every order; proved, given Lemmas P186 and P189 of v189; §4).** For every J ≥ 1: M*(n) = (2/√5)^{1/2}·Σ_{j<J} a_j·𝔅_j(A₀, n) + O(n^{−3/4−J/2}·e^{π√(n/5)}). The sum is the series M(n) of the note, cut after J terms.
3. **Lemma P192 (the functions in the sector; proved, given Lemmas P184 and P187 of v189; §3).** For every J: g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} b_jτ^j + O(|τ|^J)) for 0 ≤ σ ≤ λ, and g₁(τ) = e^{π²/(20τ)}·(2/√5)^{1/2}·(Σ_{j<J} a_jτ^j + O(|τ|^J)) for |σ| ≤ 1.
4. **Corollary 50 (the two sums on the radius to every order; proved; §3).** For every J, as t → 0+: Σ_n (−1)ⁿOE(n)e^{−nt} = (2/√3)^{1/2}·Re[(1 + i)·e^{iV/(2t)}·Σ_{j<J} b_jt^j] + O(t^J) and Σ_n OE(n)e^{−nt} = (2/√5)^{1/2}·e^{π²/(20t)}·(Σ_{j<J} a_jt^j + O(t^J)).
5. **Lemma P193 (the coefficients; proved; §3).** a_j and b_j are given by one recipe (R): the formal Gaussian integral of an explicit series whose coefficients are polynomials in y₀ = w₀/(1 − w₀), with w₀ = 1/φ for a_j and w₀ = e^{iπ/3} for b_j. So a_j ∈ ℚ(√5), b_j ∈ ℚ(√−3). **For j ≤ 20 they are the coefficients α_j, β_j of the formal expansion of v45, exactly** (`recipe.py` against `psi_star/v45/formal.py`, arithmetic in the two fields):

       a = 1, −√5/40, 69/3200, −1669√5/384000, 155187/20480000, …;   b = 1, −(17√3/216)i, −4321/31104, (16874869√3/100776960)i, 25218124997/29023764480, ….

6. **The tools.** Lemma P190 (classical, with proof): Laplace's method with a complex parameter, to every order. Lemma P191 (proved, given Lemma P185 of v189): log(1/(z; Q)_∞) = Li₂(z)/(2τ) − ½log(1 − z) + Σ_{k<K} B_{2k}(2τ)^{2k−1}Li_{2−2k}(z)/(2k)! + O(|τ|^{2K−1}) for τ ∈ 𝒮, uniformly for |z| ≤ 1 away from z = 1; on the unit circle, where the saddle of g_i lies, the bound needs 2K − 1 summations by parts. Lemma P194 (proved): the integrals of e^{A/τ+nτ}τ^j over the pieces of the arcs are the Bessel terms 𝔅_j up to exponentially smaller terms.
7. **What is proved and what is not.** Proved: the first 21 terms of the series W(n) of the note are the terms of an asymptotic expansion of OE(n) − M*(n), each with an error bound; the same for M(n) and M*(n); the first 21 coefficients of the two expansions of v45 on the radius, with error bounds, in a sector. Not proved here: that a_j = α_j and b_j = β_j for every j (the formal expansion of v45 is another recipe, for another integral; §5 Remark 2; proved in v213, Theorem 226); Conjecture 1 as it is stated in the note, with M* replaced by the series M: Theorem 198 has an error O(n^{−J/2}) relative to the main term for fixed J, which is far above the parity term, so the two theorems cannot be combined into a statement without M*. That needs a bound on the remainder that is explicit in J (§5 Remark 3).

---

## 1. Laplace's method to every order

**Lemma P190 (classical; proof included).** Let δ > 0, and let Ψ and 𝔞₀, 𝔞₁, 𝔞₂, … be continuous on [−δ, δ] and analytic in a neighbourhood of 0, with Ψ(0) = Ψ′(0) = 0, Ψ″(0) = −β ≠ 0. Let T be a set of complex τ ≠ 0 and κ > 0 such that Re(Ψ(v)/τ) ≤ −κv²/|τ| for real |v| ≤ δ and τ ∈ T. Let A(v, τ) be continuous in v with |A(v, τ) − Σ_{k<K} 𝔞_k(v)τ^k| ≤ C_K|τ|^K for every K, |v| ≤ δ, τ ∈ T. Put χ(v) = Ψ(v) + βv²/2 = O(v³), and for j ≥ 0

    c_j = Σ [v^p](χ(v)^l·𝔞_k(v)/l!)·(p − 1)!!/β^{p/2},        the sum over l, k ≥ 0 and even p ≥ 0 with p/2 + k − l = j

([v^p] is the coefficient of v^p in the Taylor series at 0, (−1)!! = 1; the sum is finite, because p ≥ 3l gives l ≤ 2j, k ≤ j, p ≤ 6j). Then for every J ≥ 1 and τ ∈ T, τ → 0,

    ∫_{−δ}^{δ} A(v, τ)·e^{Ψ(v)/τ} dv = (2πτ/β)^{1/2}·(Σ_{j<J} c_jτ^j + O(|τ|^J)),

the root with positive real part; the constant in O depends on J, δ, κ, the C_K and on bounds for Ψ and the 𝔞_k.

*Proof.* As in Lemma P188 of v189: Re(β/τ) ≥ 2κ/|τ|, so |e^{−βv²/(2τ)}| ≤ e^{−κv²/|τ|}, and ∫_ℝ e^{−βv²/(2τ)}v^p dv = (2πτ/β)^{1/2}·(p − 1)!!·(τ/β)^{p/2} for even p, 0 for odd p. Let ϱ = |τ|^{2/5}. The part ϱ ≤ |v| ≤ δ of the integral is O(e^{−κ|τ|^{−1/5}}), and so is the part |v| ≥ ϱ of every Gaussian moment. For |v| ≤ ϱ: |χ(v)/τ| ≤ C|τ|^{1/5}. Take K = J, L = 5J, P = 2J + 2L. Then

    A·e^{χ/τ} = Σ_{k<K} Σ_{l<L} τ^{k−l}·𝔞_k(v)χ(v)^l/l! + O(|τ|^K) + O(|τ|^{L/5}),

and 𝔞_kχ^l/l! = Σ_{p<P} [v^p](𝔞_kχ^l/l!)·v^p + O(|v|^P), where only p ≥ 3l occurs. Integrated against e^{−βv²/(2τ)}, the term with (k, l, p) gives (2πτ/β)^{1/2}·[v^p](𝔞_kχ^l/l!)·(p − 1)!!·β^{−p/2}·τ^{p/2+k−l} for even p and 0 for odd p; the exponent p/2 + k − l is an integer ≥ l/2 + k ≥ 0. The three remainders give O(|τ|^{K+1/2}), O(|τ|^{L/5+1/2}) and O(|τ|^{P/2+k−l+1/2}) with P/2 − l ≥ J. Collecting the terms with p/2 + k − l = j < J gives the c_j (all their terms have l < L, k < K, p < P), and the finitely many terms with p/2 + k − l ≥ J are O(|τ|^{J+1/2}). ∎

In words: c_j is the coefficient of τ^j in the formal Gaussian integral ⟨e^{χ(v)/τ}·Σ_k 𝔞_k(v)τ^k⟩ with ⟨v^p⟩ = (p − 1)!!·(τ/β)^{p/2} for even p and 0 for odd p.

---

## 2. The product to every order

**Lemma P191 (proved, given Lemma P185 of v189).** Let K ≥ 1 and 0 < δ₀ ≤ 1. For τ ∈ 𝒮 with |τ| ≤ 1/(4K), Q = e^{−2τ}, and |z| ≤ 1, |1 − z| ≥ δ₀:

    log(1/(z; Q)_∞) = Li₂(z)/(2τ) − ½·log(1 − z) + Σ_{k=1}^{K−1} B_{2k}·(2τ)^{2k−1}·Li_{2−2k}(z)/(2k)! + R_K(z, τ),        |R_K(z, τ)| ≤ C·|τ|^{2K−1}/δ₀^{2K−1},

with C depending on K only. (For K = 1 this is Lemma P185 (b) of v189.)

*Proof.* Let r_K(y) = 1/(1 − e^{−y}) − 1/y − ½ − Σ_{k=1}^{K−1} B_{2k}y^{2k−1}/(2k)!; this is the remainder of the Laurent series of 1/(1 − e^{−y}) at 0, so r_K(y) = O(y^{2K−1}) at 0, and r_K is analytic in the closed sector |arg y| ≤ arctan λ. For |z| < 1, by Lemma P185 (a) and Σ_m m^{2k−2}z^m = Li_{2−2k}(z): the formula holds with R_K(z, τ) = Σ_{m≥1} z^m·f(m), f(x) = r_K(2τx)/x, all series converging absolutely.

*Summation by parts.* For |z| < 1 and a sequence with Σ|z|^m|f(m)| < ∞: (1 − z)·Σ_{m≥1} z^mf(m) = z·f(1) + z·Σ_{m≥1} z^m·Δf(m), Δf(m) = f(m + 1) − f(m). Applied N = 2K − 1 times, with ζ = z/(1 − z):

    R_K = Σ_{i=0}^{N−1} ζ^{i+1}·Δ^if(1) + ζ^N·Σ_{m≥1} z^m·Δ^Nf(m).

*The two bounds.* (i) For 1 ≤ m ≤ N + 1: |2τm| ≤ 1, so |f(m)| ≤ C|τ|^{2K−1}, and |Δ^if(1)| ≤ 2^i·C|τ|^{2K−1}. (ii) Δ^Nf(m) = ∫_{[0,1]^N} f^{(N)}(m + s₁ + … + s_N)ds, so Σ_{m≥1} |Δ^Nf(m)| ≤ ∫_1^∞ |f^{(N)}(x)|dx. With ρ(y) = r_K(y)/y: f(x) = 2τ·ρ(2τx), f^{(N)}(x) = (2τ)^{N+1}ρ^{(N)}(2τx), and ∫_1^∞ |f^{(N)}|dx ≤ |2τ|^N·∫_0^∞ |ρ^{(N)}(e^{i·arg τ}s)|ds. Now ρ(y) = ρ₁(y) − Σ_{k<K} B_{2k}y^{2k−2}/(2k)! with ρ₁(y) = 1/(y(1 − e^{−y})) − 1/y² − 1/(2y), and the polynomial has the degree 2K − 4 < N, so ρ^{(N)} = ρ₁^{(N)}. ρ₁ is analytic in the closed sector, and ρ₁(y) = 1/(2y) − 1/y² + e^{−y}/(y(1 − e^{−y})) there, with Re y ≥ |y|/4; so |ρ₁^{(N)}(y)| ≤ C·min(1, |y|^{−N−1}) in the sector, and the integral is at most C. Together, since |ζ| ≤ 1/δ₀: |R_K| ≤ C|τ|^{2K−1}·δ₀^{−N} for |z| < 1, |1 − z| ≥ δ₀.

*The unit circle.* Both sides of the formula are continuous on |z| ≤ 1, z ≠ 1 (as in Lemma P185 (b); the Li_{2−2k} are rational with the only pole at 1), so formula and bound hold there. ∎

*Check* (script, part 2): R_K divided by the term with k = K is 1 + O(|τ|) at five points z, three of them on the unit circle, for σ = 0, 1, 3.8, −2 and K = 1, 2, 3 (the deviation divided by |τ| is at most 0.13). For σ = 3.8 this is seen only for t ≤ 0.004: at t = 0.02 a term of the size e^{−(π²/3)·Re(1/τ)} = e^{−10.7}, exponentially small in 1/t but with a small rate at the edge of the sector, is as large as the term with k = 2. It is the first of the terms that the summation over m leaves beyond all orders: the poles of 1/(1 − e^{−2τm}) at m = ±πi/τ against the factor z^m = e^{iπm/3} (interpretation; the size fits: the excess is 2.3·10⁻⁵ and e^{−10.65} = 2.4·10⁻⁵).

---

## 3. The functions in the sector

**The recipe (R).** For w₀ ≠ 0, 1 put y₀ = w₀/(1 − w₀), Φ″ = −1 − y₀/2 and

    S(X, τ) = (1/τ)·Σ_{m≥3} ½Li_{2−m}(w₀)·X^m/m! + X/2 + ½·Σ_{m≥1} Li_{1−m}(w₀)·X^m/m! + τ/8 + Σ_{k≥1} (B_{2k}(2τ)^{2k−1}/(2k)!)·Σ_{m≥0} Li_{2−2k−m}(w₀)·X^m/m!.

With X of the weight ½ and τ of the weight 1 every term of S has a positive weight, so e^{S} is a formal series whose part of each weight is a polynomial in X and τ^{±1}. Define c_j(w₀) as the coefficient of τ^j in ⟨e^{S(X, τ)}⟩, where ⟨X^{2m}⟩ = (2m − 1)!!·(τ/Φ″)^m and ⟨X^{2m+1}⟩ = 0. All Li_{−k}(w₀) are polynomials in y₀ with integer coefficients (Li₀ = y, and w·d/dw acts on polynomials in y by y ↦ y(1 + y)), so c_j(w₀) ∈ ℚ(y₀), and c₀ = 1.

    a_j := c_j(1/φ)   (y₀ = φ, Φ″ = −(1 + φ/2)),        b_j := c_j(e^{iπ/3})   (y₀ = e^{2πi/3}, Φ″ = −(√3/2)e^{iπ/6}).

**Lemma P192 (proved, given Lemmas P184 and P187 of v189).** For every J ≥ 1 there are t₀, C such that for τ = t(1 + iσ), 0 < t ≤ t₀:

(a) for 0 ≤ σ ≤ λ: g_i(τ) = e^{iV/(2τ)}·(2/√3)^{1/2}·(Σ_{j<J} b_jτ^j + ε), |ε| ≤ C|τ|^J;

(b) for |σ| ≤ 1: g₁(τ) = e^{π²/(20τ)}·(2/√5)^{1/2}·(Σ_{j<J} a_jτ^j + ε), |ε| ≤ C|τ|^J.

*Proof.* The proof of Lemma P189 (a), (c) of v189 is repeated with Lemma P190 in the place of Lemma P188 and Lemma P191 in the place of Lemma P185 (b). The form used is g_c(τ) = (2πτ)^{−1/2}·∫ 𝒜(ũ, τ)·e^{Φ_c(ũ)/τ}dũ with

    𝒜(ũ, τ) = e^{τ/8}·e^{iũ/2}·(1 − w)^{−1/2}·exp(Σ_{k=1}^{K−1} B_{2k}(2τ)^{2k−1}Li_{2−2k}(w)/(2k)! + R_K(w, τ)),        w = c·e^{iũ}.

(a) c = i, saddle ũ₀ = −π/6, w₀ = e^{iπ/3}, Φ_i(ũ₀) = iV/2. The contour is the one of v189: the line ℝ + iτ/2, with its part over |Re ũ + π/6| ≤ ½ replaced by the real interval I and two vertical segments. On I: |w| = 1 and |1 − w| ≥ ½, so by Lemma P191 (with 2K − 1 ≥ J) 𝒜(ũ, τ) = Σ_{k<J} 𝔞_k(ũ)τ^k + O(|τ|^J) uniformly, with functions 𝔞_k analytic near ũ₀ (products of e^{iũ/2}(1 − w)^{−1/2} with polynomials in the Li_{2−2k}(w)). On I, by Lemma P187 (a) of v189 and σ ≥ 0: Re((Φ_i(−π/6 + v) − iV/2)/τ) ≤ −(3/128)·v²/t ≤ −(3/128)·v²/|τ|, so the hypothesis of Lemma P190 holds with κ = 3/128. Lemma P190 gives ∫_I = e^{iV/(2τ)}·(2πτ/β)^{1/2}·(Σ_{j<J} c_jτ^j + O(|τ|^J)), β = −Φ_i″(ũ₀), and the two segments and the rest of the line are smaller by e^{−c/t}, as in v189. With (2πτ)^{−1/2}(2πτ/β)^{1/2}·c₀ = (2/√3)^{1/2} (v189) the statement follows with b_j = c_j/c₀.

(b) c = 1: the line is moved to ℝ + iL, saddle ũ₀ = iL, w₀ = 1/φ, Φ₁(iL) = π²/20; there |w| = 1/φ, |1 − w| ≥ 1 − 1/φ, so Lemma P191 applies; Lemma P190 on |v| ≤ 0.2; the rest as in v189.

*That c_j/c₀ is the c_j(w₀) of the recipe.* Let ũ = ũ₀ + v and X = iv. A function of w = w₀e^{X} has the Taylor series F(w₀e^X) = Σ_m (w·d/dw)^mF(w₀)·X^m/m!. So: Φ_c(ũ₀ + v) − Φ_c(ũ₀) = Φ″v²/2 + Σ_{m≥3} ½Li_{2−m}(w₀)X^m/m! (the term −ũ²/2 ends at the order 2; (w·d/dw)^mLi₂ = Li_{2−m}), which is −βv²/2 + χ(v) with β = −Φ″; e^{iũ/2} = e^{iũ₀/2}·e^{X/2}; (1 − w)^{−1/2} = e^{½Li₁(w)} = (1 − w₀)^{−1/2}·exp(½Σ_{m≥1} Li_{1−m}(w₀)X^m/m!); and Li_{2−2k}(w₀e^X) = Σ_m Li_{2−2k−m}(w₀)X^m/m!. Hence e^{χ(v)/τ}·Σ_k 𝔞_k(v)τ^k = c₀·e^{S(X, τ)} as formal series, c₀ = e^{iũ₀/2}(1 − w₀)^{−1/2}, and ⟨v^{2m}⟩ = (2m − 1)!!(τ/β)^m becomes ⟨X^{2m}⟩ = (−1)^m(2m − 1)!!(τ/β)^m = (2m − 1)!!(τ/Φ″)^m. ∎

**Corollary 50 (proved).** For every J ≥ 1, as t → 0+:

    Σ_n (−1)ⁿOE(n)e^{−nt} = (2/√3)^{1/2}·Re[(1 + i)·e^{iV/(2t)}·Σ_{j<J} b_jt^j] + O(t^J),        Σ_n OE(n)e^{−nt} = (2/√5)^{1/2}·e^{π²/(20t)}·(Σ_{j<J} a_jt^j + O(t^J)).

*Proof.* Lemma P192 at σ = 0, with 𝒪(−e^{−t}) = Re[(1 + i)g_i(t)] (v189, Corollary 49). ∎

**Lemma P193 (the coefficients; proved).** (i) a_j ∈ ℚ(√5) and b_j ∈ ℚ(√−3) for every j. (ii) For 0 ≤ j ≤ 20 (for every j: Theorem 226 of v213): a_j = α_j and b_j = β_j, the coefficients of the formal expansions of v45 at q = 1 and q = −1 (the output of `psi_star/v45/formal.py`; the first five of each are in §0 item 4 and in the note).

*Proof.* (i) c_j(w₀) ∈ ℚ(y₀), and y₀ = φ, resp. y₀ = e^{2πi/3}. (ii) Both sides are computed in exact arithmetic in the two fields (`recipe.py 20`, 34 seconds) and are equal as pairs of rational numbers. ∎

*Check* (script, parts 1, 3, 4). Part 1: (ii) again for j ≤ 20; for these j, a_j is rational for even j and a rational multiple of √5 for odd j, and b_j likewise with √−3 (verified here; proved for all j in v213, Corollary 76). Part 3: (g_i(τ)e^{−iV/(2τ)}/(2/√3)^{1/2} − Σ_{j<J} b_jτ^j)/(b_Jτ^J) = 1 + r with |r| ≤ 8.9|τ| for J = 1, …, 5, σ = 0, 0.5, 1, 2, 3.8, t = 0.02, 0.01; the same for g₁ with |r| ≤ 1.3|τ|, σ = 0, ±0.5, ±1. Part 4: Corollary 50 at t = 0.04, 0.02, 0.01 for J = 1, …, 5: the difference is between 0.32 and 0.95 times √2·(2/√3)^{1/2}·|b_J|·t^J in modulus.

---

## 4. The coefficients OE(n)

**Lemma P194 (the Bessel terms; proved).** Let j ≥ 0. (a) For every complex A and n ≥ 1: (1/2πi)·∫_H e^{A/τ+nτ}·τ^j dτ = 𝔅_j(A, n), for every contour H from −∞ to −∞ once around 0 in the positive sense on which the integral converges absolutely.

(b) Let t = t_n and Γ⁺ the segment from t to t(1 + iλ). Then (1/2πi)·∫_{Γ⁺} e^{A₁/τ+nτ}·τ^j dτ = 𝔅_j(A₁, n) + O(e^{0.7421·√(Vn)}).

(c) Let t₁ = π/(20n)^{1/2} and Γ₁ the segment from t₁(1 − i) to t₁(1 + i). Then (1/2πi)·∫_{Γ₁} e^{A₀/τ+nτ}·τ^j dτ = 𝔅_j(A₀, n) + O(e^{1.0538·√n}).

*Proof.* (a) Expand e^{A/τ} = Σ_m A^mτ^{−m}/m! (uniformly convergent on H, with the sum of the absolute values integrable against |e^{nτ}τ^j|) and use Hankel's formula (1/2πi)∫_H e^{nτ}τ^{−s}dτ = n^{s−1}/Γ(s) (**classical**), which is 0 for integers s ≤ 0: the terms with m ≥ j + 1 give A^m n^{m−j−1}/(m!(m − j − 1)!).

(b) Re(A₁/τ) = (V/2)·Im τ/|τ|². Complete Γ⁺ to a contour H by the ray Im τ = −t from −∞ − it to t − it, the segment from t − it to t, and the ray Im τ = λt from t + iλt to −∞ + iλt. On the first two pieces Im τ ≤ 0, so |e^{A₁/τ}| ≤ 1, |e^{nτ}| ≤ e^{n·Re τ}, and their integrals are at most C·e^{nt}. On the last ray, τ = x + iλt with x ≤ t, the exponent is E(x) = nx + (V/2)λt/(x² + λ²t²); E′(x) ≥ n − Vλt·x/(λt)⁴ ≥ n − V/(λ³t²) = n(1 − 4/λ³) ≥ n/2, so E(x) ≤ E(t) − (n/2)(t − x), and the integral is at most C·e^{E(t)} with E(t) = nt + Vλ/(32t) = (V/(4t))(1 + λ/8) = 0.74206·√(Vn).

(c) Re(A₀/τ) = A₀·Re τ/|τ|². Complete Γ₁ by the rays Im τ = ±t₁, Re τ ≤ t₁. On them the exponent is nx + A₀x/(x² + t₁²), which is at most nx for x ≤ 0 and increasing on [0, t₁] with the derivative ≥ n; so the integrals are at most C·e^{nt₁+A₀/(2t₁)} = C·e^{(3/2)nt₁}, and (3/2)nt₁ = (3π/(4√5))·√n = 1.05372·√n. ∎

**Theorem 197 (proved, given Theorem 195 of v189).** The statement of §0 item 1.

*Proof.* By Theorem 195, OE(n) = M*(n) + (−1)ⁿW*(n) + O(e^{0.912√n}), and W*(n) = Re[(1 + i)𝒥] with 𝒥 = (1/2πi)·∫ g_i(τ)e^{nτ}dτ over the segment from t(1 − iλ) to t(1 + iλ), t = t_n (in v189 the integral is written with dσ: dτ = it·dσ). The part σ ≤ 0 is O(t^{−C}e^{0.75√(Vn)}) (v189). On Γ⁺ (σ ≥ 0), Lemma P192 (a): g_i(τ)e^{nτ} = (2/√3)^{1/2}·e^{A₁/τ+nτ}·(Σ_{j<J} b_jτ^j + ε). As in v189, |e^{A₁/τ+nτ}| = e^{(V/(4t))·Re h(σ)} ≤ e^{V/(2t)}·e^{−(V/(64t))(1−σ)²}, and |ε| ≤ C|τ|^J ≤ C·t^J, so the term with ε contributes at most C·t^{J+1}·e^{V/(2t)}·∫e^{−(V/(64t))(1−σ)²}dσ = O(t^{J+3/2}e^{V/(2t)}) = O(n^{−3/4−J/2}e^{√(Vn)}). The other terms are given by Lemma P194 (b). So

    (1 + i)𝒥 = (1 + i)·(2/√3)^{1/2}·Σ_{j<J} b_j·𝔅_j(A₁, n) + O(n^{−3/4−J/2}e^{√(Vn)}),

the exponentially smaller terms e^{0.75√(Vn)}, e^{0.7421√(Vn)} and e^{0.912√n} = e^{0.9053√(Vn)} being absorbed. ∎

**Theorem 198 (proved, given Lemmas P186 and P189 of v189).** The statement of §0 item 2.

*Proof.* As in the proof of Theorem 196 of v189, M*(n) is the integral (1/2πi)∫g₁(τ)e^{nτ}dτ over Γ₁ up to O(e^{1.391√n}) (the two rays and the parts 1 ≤ |σ| ≤ λ of the line Re τ = t₁). On Γ₁, Lemma P192 (b): g₁(τ)e^{nτ} = (2/√5)^{1/2}·e^{A₀/τ+nτ}·(Σ_{j<J} a_jτ^j + ε), |e^{A₀/τ+nτ}| = e^{(A₀/t₁)·Re h₁(σ)} ≤ e^{2A₀/t₁}·e^{−(A₀/(2t₁))σ²}, so the term with ε is O(t₁^{J+3/2}·e^{2A₀/t₁}) = O(n^{−3/4−J/2}·e^{π√(n/5)}) (2A₀/t₁ = π√(n/5)). The other terms are given by Lemma P194 (c), and 1.391 and 1.0538 are below π/√5 = 1.4050. ∎

*That J = 1 is the earlier statement.* 2√(A₁n) = √(Vn)·(1 + i) and I₁(x) = e^x(2πx)^{−1/2}(1 + O(1/x)), so (1 + i)(2/√3)^{1/2}·𝔅₀(A₁, n) = C₀·n^{−3/4}·e^{√(Vn)}·e^{i(√(Vn)+3π/8)}·(1 + O(n^{−1/2})): the modulus is (2/√3)^{1/2}·√2·(V/(2n))^{1/2}·(2π)^{−1/2}·(2Vn)^{−1/4} = C₀n^{−3/4} and the phase π/4 + π/4 − π/8.

*Check* (script, part 5). OE(n) exactly (integers; counted directly for n ≤ 30). M*(n) by numerical integration over the arc, to 10⁻²¹ of its value.

Theorem 198, (M*(n) − Σ_{j<J} terms)/(the term j = J):

| n | J = 1 | 2 | 3 | 4 | 5 | 6 | (M* − Σ_{j<20})/M* |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 900 | 0.99158 | 0.99045 | 0.98392 | 0.98107 | 0.912 | 3.46 | 2.3·10⁻¹² |
| 1600 | 0.99357 | 0.99266 | 0.98757 | 0.98421 | 0.98057 | 0.97566 | −2.9·10⁻¹⁶ |
| 1601 | 0.99357 | 0.99266 | 0.98757 | 0.98422 | 0.98057 | 0.97572 | −2.8·10⁻¹⁶ |

The quotients tend to 1 as the theorem says (1 − 0.008 at n = 900, 1 − 0.006 at n = 1600 for J = 1). At n = 900 the columns J = 5, 6 and the last one show the ends of the arc: M* is defined with a sharp cut at the angle λt_n, which is felt at the relative size 2·10⁻¹² there (v189 §6 Remark 1: O(e^{−0.49√n}) at most), the size of the term j = 5.

Theorem 197, with R = (−1)ⁿ(OE(n) − M) and amp = C₀n^{−3/4}e^{√(Vn)}: (R − Σ_{j<J} terms of W)/(amp·|b_J|·(V/(2n))^{J/2}), which Theorem 197 says is bounded (the term j = J has at most this modulus, up to 1 + O(n^{−1/2})):

| n | M | J = 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1600 | M* | −0.980 | −0.600 | 0.082 | | | | | | | |
| 1601 | M* | −0.982 | −0.610 | 0.071 | | | | | | | |
| 6400 | 20 terms | 0.769 | 0.105 | −0.597 | −0.940 | −0.756 | −0.185 | 0.438 | 0.782 | 0.702 | 0.271 |
| 6401 | 20 terms | 0.773 | 0.111 | −0.592 | −0.939 | −0.759 | −0.190 | 0.433 | 0.781 | 0.707 | 0.311 |

In the first two rows M is the arc integral M*, as in the theorem; there the terms of the roots of unity of order 4 (v48; e^{0.51√n}, at n = 1600 about 2·10⁻⁶ of amp) hide the orders from J = 3 on. In the last two rows M is the sum of the first 20 Bessel terms of the series M(n), which stands in for M*(n) (at n = 1600 the two differ by 3·10⁻¹⁶ of their value; at n = 6400 the arc integral was not computed). These two rows are therefore a check of Theorem 197 together with the unproved replacement of M* by the series M; they show ten orders, all between −0.94 and 0.78. After 14 terms of W what remains of OE(n) − M is −3.3·10⁻¹⁸ and −2.2·10⁻¹⁸ of amp at n = 6400, 6401, with the same sign for both: not a parity term, and of the size e^{(0.51−1.0075)√n} of the roots of order 4. The bound O(e^{0.912√n}) of Theorem 195 is 0.955·amp at n = 6400: with its constant 1 it falls below the amplitude only from there on, although the true remainder is far smaller.

---

## 5. Remarks

1. **What the expansion is of.** W*(n) itself, the integral over the arc at q = −1 with its sharp ends, does not have the expansion to every order: the end σ = λ of the arc contributes terms of the relative size e^{−0.26√n} (Lemma P194 (b): 0.7421 against 1), which at n = 1600 is 3·10⁻⁵, above the term j = 3. In OE(n) − M*(n) these terms are cancelled by the neighbouring piece of the circle, up to the O(e^{0.912√n}) of Theorem 195. So the statement to every order is about OE(n) − M*(n), not about W*(n).
2. **The two recipes (interpretation).** The formal expansion of v45 treats the sum over m in 𝒪 = Σ q^{m(m+1)/2}/(q²; q²)_m as an integral over m and expands at its saddle. The recipe (R) is the expansion of another integral, that of Lemma P184, which is exact. Formally the two are the two orders of integration of one double integral (the Gaussian in u that produces e^{−τm²/2}, and the integral over m), and a saddle point expansion does not depend on the order. This is a reason for a_j = α_j, b_j = β_j, not a proof: the step from the sum over m to the integral over m is not justified. (The proof in v213, Theorem 226, justifies that step for real 0 < s ≤ 1, where the terms are positive, and passes to q = −1 by the rationality of the coefficients in the saddle point.) A proof for all j would follow from a proof that the expansion of v45 is asymptotic on the radius, by the uniqueness of asymptotic expansions and Corollary 50. For q = 1 the function is a Nahm sum of rank one, and the asymptotic expansion of Nahm sums at roots of unity is in the literature (Garoufalidis and Zagier; **from memory**, not checked, and whether the half-integral exponents and the twist by i at q = −1 are covered I do not know).
3. **What Conjecture 1 still needs, and why the plan that suggests itself is not enough.** Needed: a bound |g₁(τ)e^{−A₀/τ}(2/√5)^{−1/2} − Σ_{j<J} a_jτ^j| ≤ K·J!·ρ^{−J}·|τ|^J with constants K, ρ independent of J and ρ > A₀ − V/4 = 0.240 (so that the best J leaves an error below the parity term), in the sector |σ| ≤ 1; and a bound e^{(V/4−ε)/t} for |g₁| on the rest of the arc. Three numerical probes (`probe.py`; nothing of this is proved or used):
   - (1) On the line Im ũ = L the exponent (Re Φ₁ − s·Im Φ₁)/(1 + s²) of g₁ for 1 ≤ |s| ≤ λ is at most A₀/2 = 0.2467, attained at the saddle for |s| = 1, against V/4 = 0.2537. So the rest of the arc is within reach, with a margin of 3 per cent.
   - (2) In the variable 𝗌 with Φ₁(ũ) = A₀ − 𝗌²/2 the nearest singular point is ũ = 0 at |𝗌| = (2(π²/12 − A₀))^{1/2} = 0.811; the preimage of the circle |𝗌| = 0.75 is a closed curve in the upper half plane (lowest point at the height 0.011, |1 − e^{iũ}| ≥ 0.019 on it), and Cauchy's estimate on it would give ρ = 0.75²/2 = 0.281 for an amplitude that does not depend on τ.
   - (3) **The obstacle.** The amplitude depends on τ, through exp(Σ_k B_{2k}(2τ)^{2k−1}Li_{2−2k}(w)/(2k)!), and at ũ = iy the terms of this series grow like (2k)!·(τ/(πy))^{2k} (Li_{−n}(e^{−y}) ≈ n!/y^{n+1}; the ratio of consecutive terms is reproduced to four digits). So the expansion in τ has the rate πy: 1.5 at the saddle, 0.16 at y = 0.05, and 0.035 at the lowest point of the circle of (2). A proof that expands in 𝗌 on that circle and then in τ gets ρ = 0.035, not 0.281. A circle on which the expansion in τ has a rate above 0.240 must stay above y = 0.077, where |𝗌| ≤ 0.62 and 𝗌²/2 ≤ 0.19: no single circle serves both expansions.
   - What could still work: the term with k orders from τ and j − k orders from 𝗌 gains a factor 1/binomial(j, k), so a circle chosen for each k (small circles for large k) may give a combined rate above 0.240; at k = j/2, for instance, the product of the two rates need only exceed 0.12² and is 0.18² on the circle |𝗌| = 0.72. This needs bounds with explicit constants for the expansion in τ on each circle, for its exponential, and for the sum over k, all with margins of some ten per cent. It was not attempted. The true coefficients do not grow at any of these rates (a_{j+1}/a_j ≈ −j/3.95): the terms that such a proof bounds one by one cancel almost completely, and a proof that sees the cancellation would have to use the structure behind it (the state integral of v43, whose series has its Borel singularity at −2π²/5), not Laplace's method on the integral of Lemma P184.
4. **The growth of the coefficients.** b_{j+1}/b_j ≈ −0.986·i·j and a_{j+1}/a_j ≈ −0.2533·j (verified in v45 and v48, not proved). Theorems 197 and 198 are for fixed J and say nothing about the best J for a given n, nor about the whole series. (Given this growth, the two Bessel series would converge for every fixed n, as v49 notes: for j far above 2√(|A|n) the j-th term is about c_j·A^{j+1}/(j + 1)!, and the ratio of consecutive terms tends to −1/8 for M and to ½ in modulus for W.)

**What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| Lemma P191 tested at σ = 3.8 with t = 0.02, 0.01 | R₂/(term k = 2) − 1 = 2.5, R₃: 400 | a term e^{−(π²/3)Re(1/τ)} beyond all orders, of the rate 0.21/t at the edge of the sector; the lemma is for t → 0, and the test needs t ≤ 0.004 there |
| the expansion tested on W*(n), the arc integral at q = −1 | not run to the end: the bound of Lemma P194 (b) shows end terms of the relative size e^{−0.26√n} | Remark 1; the test was made on OE(n) − M*(n) |
| OE(n) − M*(n) against the expansion at n = 1600 | orders J = 1, 2 seen (−0.98, −0.60); J = 3 not (0.08) | the terms of the roots of order 4 are 2·10⁻⁶ of the amplitude; larger n is needed |
| 13 Bessel terms for M at n = 6400 | a floor of 8·10⁻¹⁴ of the amplitude, the same sign at n = 6400 and 6401; J = 8 fails (−2.1, 3.7) | the 14th term of M; with 20 terms ten orders are seen and the floor is 3·10⁻¹⁸ |
| the plan for Conjecture 1 with the series M: Taylor expansion in the variable 𝗌 on a disc of the radius 0.75, Cauchy's estimate, best J | examined on 9 Dec before any proof was written: on that circle the expansion of the amplitude in τ has the rate 0.035 (`probe.py` (3)) | Remark 3: the first two probes measured only the analyticity in 𝗌; the estimate "two chances in three" given on their strength was too high |
| the first values of OE(n) written from memory in the script | wrong (the second time; v189) | they are counted directly |

**Open.**

1. The check by the second instance.
2. a_j = α_j and b_j = β_j for every j (Remark 2); that a_j ∈ ℚ·(√5)^j and b_j ∈ ℚ·(√−3)^j (verified for j ≤ 20). Both are done in v213 (Theorem 226, Corollary 76).
3. Conjecture 1 of the note with the series M (Remark 3: the obstacle is the dependence of the amplitude on τ near ũ = 0).
4. The terms of the other roots of unity; the same expansions for the other one-factor Nahm sums.

## Scripts

`psi_star/v190/recipe.py` (the recipe (R) in exact arithmetic; `recipe.py 20` with `recipe_log.txt`, 34 seconds; imports `../v45/formal.py`), `psi_star/v190/orders.py` with `run_log.txt` (9 checks, about 5 minutes; mpmath; imports `recipe.py`), `psi_star/v190/probe.py` with `probe_log.txt` (the three probes of §5 Remark 3; 20 seconds; mpmath, numpy); `psi_star/v190/README.md`.
