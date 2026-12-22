# addendum v260 (the volume rule at the roots e^{2πih/k} with a fixed odd numerator h and even k: an exact formula with a finite dual sum, and F = 𝒲_{[h]}(T; p)·Π(z; k/h)·(1 + O(h/k)))

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026. The reduction (the dual nome is a root of unity of order h, the dual series ends, the state integrals have the small parameter h/k) was proposed by ChatGPT and passed on by Mario; the statement was corrected in two points (§0), and the lemma, the proofs and the checks are written here. Extends Theorems 14 and 15 (v22, v23), which are the case h = 1.

**Searched first** (rule of 22 Dec; `tools/results_find.py --topic "roots of unity"`, the 30 titles read; keyword search; grep for "h ≠ 1"): the roots e^{2πih/k} with h ≠ 1 are listed as not covered in v21 §open, v25 and `zfamily-theorems-v1.md` §0.7, with the remark that x → h/k is not small. Related and used here: v231 Theorem 242 (the radial limit of F at every root of even order is the finite sum over n < k/2), v20 Lemma R1 (the dual series at p → 1), v22 Theorems 13, 14, v23 Lemma J and Theorem 15. Nothing on a fixed numerator with a growing denominator was found.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v260/check_v260.py`, `run_log_check_v260.txt`, 4 checks, all pass, 3 minutes). Own code, nothing from `fixed_numerator.py`. Faddeev's function is `psi_star/v258/phib_indep.py`, which is my own code and is imported by `fixed_numerator.py` too; the quadrature, the contours and the kernel integral J are written separately here. Searched first with `tools/results_find.py` (numerator, h/k, dual series, terminates): no earlier treatment of a fixed numerator with growing k. v231's Theorem 242 is the radial limit at one fixed root of even order, which is used here.

Read:
- **Lemma P353**: the block identity Π_ω(1 − ωu) = 1 − u^h; bound (iii) with sin(3π/2h) ≥ sin(π/h); the near blocks, including (2i + 2)/(2i + 1) ≤ 4/3 for their imaginary parts; the far product; the Gaussian sum in (b).
- **Theorem 291**: τ = πε/(x₀²(1 + iε/x₀)), |Im τ|/|τ|² = x₀/π, T = T₀·e^{(2a−1)τ}, p₀ primitive since gcd(k/2, h) = 1.
- **Theorem 292** and **Corollary 124**: Theorem 13 (a) of v22 is stated for real x → 0 and does not need 1/x integral; |𝒲_{[h]}| < 2^{(h+1)/2}; |1 − p| = √3 for h = 3.

**No gap found.**

Tested:
1. **Lemma P353** off the radial path (|Im τ| = 3|τ|², while the radial path has K = x₀/π < 1/3) and on it, h = 3, …, 11, |τ| down to 10⁻⁵. max_{n≥(h+1)/2}|(p; p²)ₙ|/|τ| levels off: at h = 11 it is 637, 704, 711 at |τ| = 10⁻³, 10⁻⁴, 10⁻⁵ (with K = 3 the same as with K = 0). |𝒲 − 𝒲_{[h]}|/|τ|^{1/2} falls like |τ|^{1/2}, so the difference is O(|τ|), as remarked under check 1. For h ≥ 7 the levelling-off starts only below |τ| ≈ 10⁻⁴; my first test, at 10⁻² and 10⁻³ only, misread that growth as a failure. The values depend on the choice of the primitive root p₀ and are not those of check 1 above.
2. **Theorem 291** by quadrature at eight cases (h = 3, 5, 7, 9, k ≤ 22, a up to 0.86). I((a − 1)/b) and I(a/b) are taken on lines of least cancellation, J(a/b) on the −45° line through 0 (the only lines allowed for J, v256 Lemma P345). They agree with the finite sum F_k(z) to 5·10⁻¹³.
3. **Theorem 292 with the complex first correction**: (k/h)·(F_k/(𝒲_{[h]}·Π) − 1) → K(a) of v252 Theorem 279 (3) as a complex number, for h = 3 and h = 9 (a = 0.3, 0.62), with the distance falling like h/k. At h = 9, a = 0.62, k = 800: 0.26980 − 1.30553i against K = 0.27000 − 1.30443i. This confirms the remark that the first correction does not depend on h, including its phase.
4. **Corollary 124 (3)**: min |𝒲_{[3]}| over the circle and both cube roots = √3 − 1.

Script and output: `psi_star/v260/fixed_numerator.py` (5 checks; mpmath, numpy; for the state integrals Faddeev's function from `psi_star/v258/phib_indep.py` of Claude Opus 5.5, imported unchanged), `run_log.txt`. The earlier exploration is in `psi_star/hk_volume/`.

## 0. Summary

Throughout: h ≥ 1 odd, k even, gcd(h, k) = 1, k > h; q₀ = e^{2πih/k}, x₀ = h/k, b = x₀^{1/2}, t = −2πix₀; 0 < a < 1, z = e^{2πia};

  p₀ := e^{−πik/h} (a primitive h-th root of unity),  T₀ := e^{πi(2a−1)k/h},

  F_k(z) := Σ_{n=0}^{k/2−1} zⁿ·q₀^{n(n+1)/2}·(−q₀; q₀)ₙ,  𝒲_{[h]}(T; p) := Σ_{n=0}^{(h−1)/2} (−T)ⁿ·p^{n(n+1)}·(p; p²)ₙ.

F_k(z) is the radial limit of F(z; q) at q₀ (v231 Theorem 242). 𝒲_{[h]} is the dual series 𝒲 of v18 cut after the term n = (h − 1)/2; at a primitive h-th root p the later terms of 𝒲 vanish.

1. **Lemma P353 (proved; §1): the dual series near a root of unity of odd order.** If p = p₀·e^{−τ} with Re τ > 0, |Im τ| ≤ K|τ|² and τ small, then |(p; p²)ₙ| ≤ C·|τ| for all n ≥ (h + 1)/2, and |𝒲(T; p) − 𝒲_{[h]}(T; p)| ≤ C′·|τ|^{1/2} for all |T| ≤ e^{Re τ}, with C, C′ depending on h and K only.
2. **Theorem 291 (proved; §2): the exact formula.** F_k(z) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·𝒲_{[h]}(T₀; p₀) + p₀T₀·I(a/b)·𝒲_{[h]}(p₀²T₀; p₀) ], with the state integrals at the real point x₀ = h/k. For h = 1 this is Theorem 14 of v22.
3. **Theorem 292 (proved; §3): the growth.** For fixed h and k → ∞, locally uniformly in a ∈ (0, 1):

     F_k(z) = 𝒲_{[h]}(T₀; p₀)·Π(z; x₀) + O_{a,h}((h/k)·|Π(z; x₀)|),  Π(z; x) = (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t},

   the growth factor of Theorem 15, with |Π(z; x₀)| ≍ (k/h)^{1/2}·e^{Vol(z)·k/(2πh)}.
4. **Corollary 124 (proved): the rate.** limsup (1/k)·log|F_k(z)| ≤ Vol(z)/(2πh), and (1/k)·log|F_k(z)| → Vol(z)/(2πh) along every sequence of k on which |𝒲_{[h]}(T₀; p₀)| ≥ e^{−o(k)}. For h = 3, |𝒲_{[3]}| ≥ √3 − 1 on the whole unit circle, so the limit holds for every z ≠ 1.
5. **Observation M105 (computed, not proved): no zeros of the amplitude for h ≤ 31.** For every odd h ≤ 31 and every primitive h-th root p, the polynomial T ↦ 𝒲_{[h]}(T; p) has no root on |T| = 1; the closest root is at distance 6.1·10⁻⁴ (h = 25). So for these h the limit of item 4 holds for every z ≠ 1, with F_k = 𝒲_{[h]}·Π·(1 + O(h/k)).

Two corrections to the proposal as received: T has no further factor p (T = e^{πi(2a−1)/x} as in v18, v22), and the amplitude 𝒲_{[h]}(T₀; p₀) is not constant along k ≡ r (mod 2h): T₀ contains z^{k/h} and moves on the unit circle with k.

Not covered: odd k (the dual nome then tends to a root of unity of order 2h and the series does not end); a proof that 𝒲_{[h]}(·; p) has no zero on the unit circle for all h; h growing with k.

## 1. The dual series near a root of unity of odd order

𝒲(T; p) = Σ_{n≥0} (−T)ⁿ·p^{n(n+1)}·(p; p²)ₙ, with (p; p²)ₙ = Π_{j=0}^{n−1}(1 − p^{2j+1}).

**Lemma P353 (proved).** Let h ≥ 1 be odd, p₀ a primitive h-th root of unity, K ≥ 0. There are τ₀ > 0, C, C′ depending on h and K only, such that for every τ with Re τ > 0, |Im τ| ≤ K|τ|², |τ| ≤ τ₀, and p := p₀·e^{−τ}:

- (a) |(p; p²)ₙ| ≤ C·|τ| for all n ≥ (h + 1)/2;
- (b) |𝒲(T; p) − 𝒲_{[h]}(T; p)| ≤ C′·|τ|^{1/2} for all T with |T| ≤ e^{Re τ}.

Proof. Take τ₀ so small that |τ| ≤ 2·Re τ. Put s_j := (2j + 1)τ, u_j := e^{−s_j}, ω_j := p₀^{2j+1}; the factor with index j is 1 − ω_j·u_j. Since h is odd, j ↦ 2j + 1 is a bijection modulo h; so ω_j = 1 exactly for j ≡ c₀ := (h − 1)/2 (mod h), and on every block B_i := {hi, …, hi + h − 1} the ω_j run through all h-th roots of unity. The index of B_i with ω = 1 is c₀ + hi, and there s = h(2i + 1)τ =: s̄_i.

*Elementary bounds.* (i) |1 − e^{−s}| ≤ |s| for Re s ≥ 0. (ii) |1 − e^{−s}| ≤ 1 for Re s ≥ 0, |Im s| ≤ π/3: with s = σ + iθ, |1 − e^{−s}|² = 1 − e^{−σ}(2cos θ − e^{−σ}) and 2cos θ ≥ 1 ≥ e^{−σ}. (iii) For h ≥ 3, an h-th root of unity ω ≠ 1 and u = r·e^{iφ} with 0 ≤ r ≤ 1, |φ| ≤ π/(2h): the argument of ωu differs from 0 (mod 2π) by at least 3π/(2h) ≤ π/2, so |1 − ωu| ≥ sin(3π/(2h)) ≥ sin(π/h) =: c_h.

*Near blocks.* Let M be the number of blocks B_i, i = 0, …, M − 1, with h²(2i + 1)·K|τ|² ≤ π/3 (M = ∞ if K = 0). For j in such a block, |Im s_j| ≤ (h(2i + 1) + h)·K|τ|² ≤ π/(2h) if τ₀ is small, and |Im(h·s̄_i)| ≤ π/3. For j ∈ B_i with ω_j ≠ 1, by (iii) on the segment from s̄_i to s_j (length ≤ 2h|τ|, real parts ≥ 2hi·Re τ):

  |log(1 − ω_j·u_j) − log(1 − ω_j·e^{−s̄_i})| ≤ 2h|τ|·e^{−2hi·Re τ}/c_h.

Since Π_{ω^h=1}(1 − ω·e^{−s̄_i}) = 1 − e^{−h·s̄_i}, the product over the block is

  Π_{j∈B_i}(1 − ω_j·u_j) = (1 − e^{−h²(2i+1)τ})·E_i,  |log E_i| ≤ 2h²|τ|·e^{−2hi·Re τ}/c_h,

and Σ_i |log E_i| ≤ 2h²|τ|/(c_h·(1 − e^{−2h·Re τ})) ≤ 2h|τ|/(c_h·Re τ) ≤ 4h/c_h (because 1 − e^{−y} ≥ y/2 for 0 < y ≤ 1, here with y = 2h·Re τ, and |τ| ≤ 2·Re τ). By (ii) every factor |1 − e^{−h²(2i+1)τ}| is at most 1, and by (i) the one with i = 0 is at most h²|τ|.

*Far factors.* M ≥ π/(6h²K|τ|²) − 1, so for j ≥ hM: Re s_j ≥ 2hM·Re τ ≥ Λ := π/(8hK|τ|) for small τ₀ (Re τ ≥ |τ|/2). There |1 − ω_j·u_j| ≤ 1 + e^{−Re s_j}, and the product of all these factors is at most exp(Σ_{j≥hM} e^{−(2j+1)·Re τ}) ≤ exp(e^{−Λ}/Re τ) ≤ e.

*(a).* If (h + 1)/2 ≤ n < h, the product (p; p²)ₙ contains the factor j = c₀, which is at most h|τ| by (i), and fewer than h other factors, each at most 2: |(p; p²)ₙ| ≤ 2^h·h·|τ|. If n ≥ h, it contains the whole block B₀; the complete near blocks contribute at most h²|τ|·e^{4h/c_h}, one incomplete near block at most 2^h, the far factors at most e. So (a) holds with C = 2^h·h²·e^{1+4h/c_h}. (For h = 1 every factor is 1 − e^{−(2j+1)τ}; (i), (ii) and the far bound give |(p; p²)ₙ| ≤ e·|τ| for n ≥ 1.)

*(b).* |T|ⁿ·|p|^{n(n+1)} ≤ e^{n·Re τ − n(n+1)·Re τ} = e^{−n²·Re τ}. So the terms with n ≥ (h + 1)/2 sum to at most C|τ|·Σ_{n≥0} e^{−n²·Re τ} ≤ C|τ|·(1 + (π/(4·Re τ))^{1/2}) ≤ C′|τ|^{1/2}. ∎

Check 1: on the radial path, max_n |(p; p²)ₙ|/|τ| tends to 1.0, 15.6, 55.9, 129, 242 for h = 1, 3, 5, 7, 9, and |𝒲 − 𝒲_{[h]}|/|τ|^{1/2} tends to 0 (in fact the difference is of order |τ|).

## 2. The exact formula

**Theorem 291 (proved, given Theorem Z of v18, Theorem 242 of v231, Lemma R3′ of v25 and Lemma P353).** With the notation of §0, the state integrals taken at the real point x₀ = h/k:

  F_k(z) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·𝒲_{[h]}(T₀; p₀) + p₀·T₀·I(a/b)·𝒲_{[h]}(p₀²T₀; p₀) ].

Proof. Let x = x₀ + iε, ε > 0. Then q = e^{2πix} = q₀·e^{−2πε}, and for Im x > 0 the strip form of Theorem Z holds: F(z; q) = i·P·e^{−πia}·[J(a/b) − I((a−1)/b)·𝒲(T; p) + p·T·I(a/b)·𝒲(p²T; p)], p = e^{−πi/x}, T = e^{πi(2a−1)/x}. Let ε → 0⁺.

- Left side: F(z; q₀e^{−2πε}) → F_k(z) by Theorem 242 of v231 (k even, h prime to k).
- p = p₀·e^{−τ} with τ := πi(1/x − 1/x₀) = (πε/x₀²)/(1 + iε/x₀). So Re τ > 0, τ → 0 and |Im τ| = (x₀/π)·|τ|² exactly. Also T = T₀·e^{(2a−1)τ}, so |T| ≤ e^{Re τ} and |p²T| ≤ |T|. By Lemma P353 (b), 𝒲(T; p) − 𝒲_{[h]}(T; p) → 0 and 𝒲(p²T; p) − 𝒲_{[h]}(p²T; p) → 0, and the finite sums are continuous: 𝒲(T; p) → 𝒲_{[h]}(T₀; p₀), 𝒲(p²T; p) → 𝒲_{[h]}(p₀²T₀; p₀). p₀ = e^{−2πi(k/2)/h} is a primitive h-th root of unity because gcd(k/2, h) = 1.
- P = 2^{−1/2}·b^{−1}·e^{π²/(12t) + t/6} is continuous in x, and I(a/b), I((a−1)/b), J(a/b) are continuous at the real point x₀ ≤ 1 by Lemma R3′ of v25. ∎

For h = 1: p₀ = 1, T₀ = e^{πi(2a−1)k} = z^k, 𝒲_{[1]} = 1, and the formula is Theorem 14 of v22.

Check 2 compares both sides by quadrature of the three integrals, with an independent implementation of Φ_b for real b, in seven cases (h = 1, 3, 5, 7, k ≤ 30): agreement to 5·10⁻¹³.

## 3. The growth

Let W be the root of W² + W = 1/z with Im W > 0, w₀ = Log W, V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^{w}), Vol(z) = −Im V(w₀) > 0, and for real x > 0, t = −2πix:

  Π(z; x) := (1 + W)·W^{1/2}·(π/(t(1 + 2W)))^{1/2}·e^{(V(w₀) + π²/12)/t},  |Π(z; x)| = |1 + W|·|W|^{1/2}·(2x|1 + 2W|)^{−1/2}·e^{Vol(z)/(2πx)}.

**Theorem 292 (proved, given Theorem 291, Theorem 13 (a) of v22, Lemma P351 of v258 and Lemma J of v23).** Let h be odd and K ⊂ (0, 1) compact. There are k₀ and C depending on h and K such that for all even k ≥ k₀ prime to h and all a ∈ K:

  | F_k(z) − 𝒲_{[h]}(T₀; p₀)·Π(z; h/k) | ≤ C·(h/k)·|Π(z; h/k)|.

Proof. In Theorem 291, with x₀ = h/k → 0⁺ real:

- −i·P·e^{−πia}·I((a−1)/b) = Π(z; x₀)·(1 + O(x₀)), Theorem 13 (a) of v22 (real x → 0⁺; its constants are locally uniform in a, see also Lemma P351 (2) of v258). Theorem 13 is an asymptotic statement in the continuous variable x; it does not need 1/x to be an integer.
- |I(a/b)| ≤ 2φ·e^{−Vol(z)/(πx₀)}·|I((a−1)/b)| for small x₀, by Lemma P351 (3) of v258 (stated there for real 0 < x ≤ x_K). So the third term is at most 2φ·e^{−Vol(z)k/(πh)}·2|Π|·|𝒲_{[h]}(p₀²T₀; p₀)|.
- |P·J(a/b)| ≤ 1/(2√2·sin πa) for real x₀ ≤ ¼, Lemma J of v23. This is O(1), and |Π| grows exponentially.
- |𝒲_{[h]}(T; p)| ≤ Σ_{n≤(h−1)/2} 2ⁿ < 2^{(h+1)/2} for |T| = |p| = 1.

So F_k = 𝒲_{[h]}(T₀; p₀)·Π·(1 + O(h/k)) + O(1) + O(e^{−Vol·k/(πh)}·|Π|), and the last two terms are smaller than (h/k)·|Π| for large k, uniformly on K because Vol has a positive minimum there. ∎

**Corollary 124 (proved, given Theorem 292).** Let h be odd and 0 < a < 1.

1. limsup_{k→∞} (1/k)·log|F_k(z)| ≤ Vol(z)/(2πh).
2. Along any sequence of even k prime to h with |𝒲_{[h]}(T₀; p₀)| ≥ e^{−o(k)}: (1/k)·log|F_k(z)| → Vol(z)/(2πh). If |𝒲_{[h]}(T₀; p₀)| ≥ d > 0 along the sequence, then F_k(z) = 𝒲_{[h]}(T₀; p₀)·Π(z; h/k)·(1 + O(h/(dk))).
3. For h = 3: 𝒲_{[3]}(T; p) = 1 − T·p²(1 − p) and |p²(1 − p)| = √3 for both primitive cube roots p, so √3 − 1 ≤ |𝒲_{[3]}(T; p)| ≤ √3 + 1 on |T| = 1. Hence for every z ≠ 1 on the unit circle, F_k(z) = 𝒲_{[3]}(T₀; p₀)·Π(z; 3/k)·(1 + O(1/k)) and (1/k)·log|F_k(z)| → Vol(z)/(6π), as k → ∞ through the even numbers prime to 3.

Proof. (1), (2) from Theorem 292 and log|Π(z; h/k)| = Vol(z)·k/(2πh) + ½·log k + O(1). (3) (p; p²)₁ = 1 − p and p^{2} has modulus 1; |1 − p| = √3. ∎

**Observation M105 (computed; not proved).** *(Added 22 Dec: proved in v261, Corollary 125, for all odd prime powers h, for h = 3ℓ^a, and with an exact computation for every odd h ≤ 9999.)* For every odd 3 ≤ h ≤ 31 and every primitive h-th root of unity p, no root of the polynomial T ↦ 𝒲_{[h]}(T; p) (of degree (h − 1)/2) lies on the unit circle. The distance of the closest root from the circle is 0.42, 0.034, 0.015, 0.048, 0.059, 0.0059, 0.0033, 0.0071, 0.011, 0.0053, 0.0049, 0.00061, 0.0024, 0.00076, 0.0024 for h = 3, 5, …, 31 (roots by mpmath's `polyroots` at 40 digits; check 5). So for these h the amplitude is bounded away from 0 on the circle, and by Corollary 124 (2) the volume rule (1/k)·log|F_k(z)| → Vol(z)/(2πh) holds for every z ≠ 1, with the relative error O(h/k).

Remarks.

- **The amplitude moves.** For fixed a the point T₀ = e^{πi(2a−1)k/h} depends on k; only p₀ depends on k modulo 2h. For irrational a the points T₀ are dense on the circle, so the size of F_k/Π oscillates with k between the minimum and the maximum of |𝒲_{[h]}(·; p)| on the circle. This oscillation is absent for h = 1.
- **The first correction does not depend on h.** In check 3, (k/h)·|F_k/(𝒲_{[h]}·Π) − 1| tends to the same number for h = 1, 3, 5, 7 (1.451 at a = 0.3, 1.332 at a = 0.62, 1.19 at a = 0.11): it comes from the O(t) term of the growing state integral in Theorem 13 (a), which is a function of t = −2πih/k alone; at h = 1 it is the number |K(a)| of v27.
- **Special points of the amplitude.** At T = 1/p and T = p the full series 𝒲 are φ₀(−p) and −φ₁(−p)/p (v18 §3.1); these values of T correspond to z = 1, where Vol = 0, so they play no role here.
- **Small distances.** The distance 6·10⁻⁴ at h = 25 means that |𝒲_{[25]}| can be as small as about 10⁻³ on the circle; whether exact zeros occur for some larger h is open.

## 4. Checks (`psi_star/v260/fixed_numerator.py`)

| | what | result |
|---|---|---|
| 1 | Lemma P353 on the radial path, h = 1, 3, 5, 7, 9, ε = 10⁻³, 10⁻⁴, 10⁻⁵ | both quotients bounded; values in §1 |
| 2 | Theorem 291 by quadrature (independent Φ_b), seven cases, h = 1, 3, 5, 7, k ≤ 30 | 5·10⁻¹³ |
| 3 | Theorem 292: (k/h)·\|F_k/(𝒲_{[h]}·Π) − 1\|, a = 0.3, 0.62, 0.11, h = 1, 3, 5, 7, k up to 1616 | tends to 1.451, 1.332, 1.19, the same for every h |
| 4 | log\|F_k\| − k·Vol/(2πh) at the largest k; h = 3: min \|𝒲_{[3]}\| = √3 − 1 | about 3 (= ½·log k + O(1)); 0.73205 |
| 5 | Observation M105, odd h ≤ 31 | no root on the circle; closest 6.1·10⁻⁴ |

## 5. Open

1. Odd k. Then p₀ = e^{−πik/h} = −(a primitive h-th root), of order 2h, the factors of (p; p²)ₙ do not vanish, and the dual series is of the growing type of v254, v257 with an extra root of unity. Not treated.
2. A proof that 𝒲_{[h]}(T; p) has no zero on |T| = 1 for every odd h and every primitive h-th root p (Observation M105), or the zeros if there are any. *(v261: proved for prime powers, h = 3ℓ^a and all odd h ≤ 9999; open for all h.)*
3. Uniformity in h: here h is fixed and the constants depend on it (C of Lemma P353 as proved grows like e^{4h/sin(π/h)}; the values found in check 1, 1.0, 15.6, 55.9, 129, 242 for h = 1, …, 9, grow only polynomially).
4. The other approach to these roots: q → e^{2πih/k} along the radius for fixed k is v231; the interior of the disc at an angle is open (theorems document §0.7).
