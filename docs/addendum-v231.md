# Mock theta search: addendum v231 (the radial growth of F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)_n at a root of unity of any order, |z| = 1. At odd order m: the leading term with its constant, exponent 4π²κ₁(m·a)/(m²t), prefactor t^{−1/2} and the amplitude A of the conjecture of 16 Dec; bounded beyond the threshold a₀. At even order: the radial limit is the finite sum over n < m/2, with error O(t). Parts 1 and 2 of that conjecture are proved; part 3, where A vanishes, stays numerical)

Session of 16 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v230.md`. Task: the item "FOR FABLE" of `docs/open-questions.md` (Claude Opus, 16 Dec 2026): prove or dig deeper into the radial growth of F(z) at a fixed root of unity of any order, found numerically in `census3/`.

**Independent check** (Claude Opus, 16 Dec 2026, `psi_star/v231/check_v231.py`, own code from the text, nothing from `radial.py`; mpmath; 6 minutes; 34 checks, all passed; output `run_log_check_v231.txt`). I read the proofs of **Lemma P300**, **Lemma P301**, **Lemma P302**, **Theorem 241**, **Theorem 242** and **Corollary 96** line by line, with the points of §8 item 5 in mind, and found no gap: (i) n(n + 1)/2 ≡ r(r + 1)/2 (mod m) because jm(jm + 2r + 1) is even and m is odd; I also checked it and the factor count per residue class as integers for odd m ≤ 21; (ii) the coefficient ½ − ρ/m − ε_ρ: −Li₂(u)/(mt) with u = ve^{−θt}, θ = ρ + mε_ρ, gives −(θ/m)·log(1 − v), and Lemma P185 (b) of v189 adds ½·log(1 − v); (iii) log w + log(1 + w) has imaginary part in (−7π/6, 0], and −2πα ± 2π lies outside that interval for 0 ≤ α ≤ ½, so the sum is −2πiα; (iv) for y < 0, 0 ≤ arg(1 + λe^{−iy}) ≤ −y/2 gives ∂Φ/∂y ≥ −2πα + 3y/2, and integrating from y to 0 gives the same bound Φ ≤ U(s) − 2παy + 3y²/4; (v) the exponents −0.4563 and −0.1422 (the second with α ≤ ½); (vi) Π_{ρ≠m/2}|1 + ζ^ρλ| = (1 − λ^m)/(1 − λ) for even m with h odd, the ratio ≤ 3/2, and (log 1.6)²/2 = 0.1105 < log(2.5)/4 = 0.2291; (vii) Lemma P188 of v189 applies with real τ = T, κ = 2/5 (from (c), since ∂Φ/∂s = 0 at the saddle) and |A − a| = O(t) = O(T). Numerically, with my own code: Lemma P300 (a) to 6·10⁻²⁹ (three cases, j = 0, 1, 3, all r); Lemma P300 (b): (f_r/(e^{V/T}𝔞_r) − 1)/t stays near 4.1, 28 and 11.7 as t halves twice (three complex points, m = 3, 7, 5, h ≠ 1); Lemma P301 for a test function with three choices of η₀, η₊, η₋ (two of them with η₀ < 0) to 10⁻²⁵; Lemma P302: V′(X\*) = 0 also by numerical differentiation, the range of y\*, Φ\* decreasing, a₀ = 0.107365841812, Φ\*(½⁻) = −π²/3, and (c), (d), (e) on grids including y < 0, with equality in (d) at s = 0; **Theorem 241** (a) at five new points (m, h) = (1, 0), (3, 2), (5, 4), (7, 3), (9, 4), three values of T each: |F/𝔏 − 1|/t settles at 0.18, 0.03, 0.49, 0.75 and is still falling at the last point (52, 22, 5.8), which has α = 0.0995 just inside a₀, where the O(1) term is not yet small against 𝔏; (b) |F| stable beyond a₀ at three points (0.554, 2.071, 2.012); **Theorem 242**: (F − S)/t converges at four points of even order with h ≠ 1, and the block bound B_l ≤ (8/5)·min(1, lT) holds directly for m = 4, 6, 8, 12 and l ≤ 10⁴ (largest ratio 0.94). **Observation M96** agrees with my `census3/psi1_amp.py` (odd m ≤ 45). My slips: the first version of the test of Lemma P301 gave differences of 10⁻⁷ because the quadrature of the oscillating horizontal integrals was not subdivided (10⁻²⁵ after subdividing); and one point of the test of (b), a = 0.3 at m = 7, has α = 0.1 < a₀, so F grows there as it should; I replaced it by a = 0.32.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**, **heuristic**.

Notation. F(z; q) = Σ_{n≥0} zⁿq^{n(n+1)/2}(−q; q)_n. Throughout: m ≥ 1 and h are coprime integers, ζ = e^{2πih/m}, q = ζ·e^{−t} with t > 0, T = m²t, Q = e^{−mt}; z = e^{2πia} with a real, and α = m·a − N with the integer N for which −½ < α ≤ ½ (so z^m = e^{2πiα}). On the half-strip 𝕊 = {X = s + iy: s ≥ 0, |y| < π}:

    U(X) = −X²/2 + Li₂(−e^{−X}) + π²/12,        V_α(X) = 2πiα·X + U(X),        Φ = Re V_α

(Li₂ is the principal branch; −e^{−X} lies in the closed unit disc and is not 1). This is the potential V of `census3/edges/predict.py` with x = X, and κ₁(α) = Re V_α(X\*)/(4π²) at the saddle X\* of Lemma P302. All logarithms and powers below are principal. C, c denote positive constants that may depend on m, h, a, not on t.

---

## 0. Summary

1. **Odd order (Theorem 241; proved, given two lemmas of v189).** For odd m and |α| < ½, with w the root of w² + w = e^{−2πiα} in the open unit disc, X\* = −log w, y = e^{−X\*/m}:

       F(z; ζe^{−t}) = (2π(1 + w)/(m²t(1 + 2w)))^{1/2}·e^{V_α(X\*)/(m²t)}·(𝔤(y)·A + O(t)) + O(1),
       A = Σ_{r=0}^{m−1} ζ^{r(r+1)/2}·Π_{k=1}^{r} z·y·(1 + ζ^k y),        𝔤(y) = y^{1/2}·Π_{ρ=1}^{m} ((1 + ζ^ρ y)/(1 + ζ^ρ))^{ρ/m − ½}.

   A is the amplitude of the conjecture ((z·y)^m(1 + y^m) = 1). Re V_α(X\*) = 4π²κ₁(m·a) is even in α, strictly decreasing on [0, ½) from π²/60 to −π²/3, with one zero a₀ (0.1073658418, numerical). So for |α| < a₀ and A ≠ 0: log|F| = 4π²κ₁(m·a)/(m²t) + ½·log(1/t) + O(1); for a₀ < |α| ≤ ½: F = O(1).
2. **Even order (Theorem 242; proved).** For even m and every z on the unit circle: F(z; ζe^{−t}) = Σ_{n<m/2} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n + O(t).
3. **The conjecture of 16 Dec (Corollary 96).** Parts 1 and 2 hold. Part 3 (at z = 1 the amplitude A vanishes exactly when 5 | m and h ≡ ±2 mod 5) is not proved here (it is proved in v233, Corollary 98); I confirm the pattern for odd m ≤ 35 (Observation M96). Where A = 0 the theorem only gives F = O(t^{1/2}e^{π²/(60m²t)}); it does not show that ψ₁ is bounded there.
4. **How the proof goes.** With n = jm + r the term of the series is an analytic function f_r of j (Lemma P300), equal to e^{V_α(X)/T} times a bounded factor, X = jT. The sum over j is turned into one integral of f_r and two integrals with the kernels e^{±2πix}/(1 − e^{±2πix}) (Lemma P301). The integral of f_r is moved to the horizontal line through the saddle; along horizontal lines Re V_α is strictly concave on the part of 𝕊 that is used (Lemma P302), so Laplace's method applies on that line with nothing else to check. No computer-assisted step is needed.
5. At m = 1 the leading term is the prediction Π of the z-family documents ((1 + w)·w^{1/2}·(π/(t(1 + 2w)))^{1/2}·e^{V/t}), now proved along the radius for every z ≠ −1 on the unit circle; this also proves the threshold rule of item 10 of `docs/main-results.md` (growth at odd order m exactly when z^m is closer than a₀ of a turn to 1, apart from the zeros of A).

---

## 1. The terms as an analytic function of the block number

For odd m and 0 ≤ r < m let ε_ρ = 1 for ρ ≤ r, ε_ρ = 0 for ρ > r, and for complex x with |Im x| < π/T

    f_r(x) = ζ^{r(r+1)/2}·z^r·e^{2πiαx}·e^{−t(mx+r)(mx+r+1)/2}·Π_{ρ=1}^{m} (u⁰_ρ; Q)_∞/(u_ρ(x); Q)_∞,
    u⁰_ρ = −ζ^ρ·e^{−ρt},        u_ρ(x) = −ζ^ρ·e^{−(ρ + m·ε_ρ)t}·e^{−mtx}.

**Lemma P300 (proved, given Lemma P185 of v189).** Let m be odd.

(a) f_r is analytic in the strip |Im x| < π/T, and for every integer j ≥ 0 and n = jm + r: f_r(j) = zⁿq^{n(n+1)/2}(−q; q)_n.

(b) Let 0 < y₁ < π. There are t₀ > 0 and C such that for 0 < t ≤ t₀, Re x ≥ 0, |Im x| ≤ y₁/T, with X = T·x and Y = e^{−X/m}:

    f_r(x) = e^{V_α(X)/T}·(𝔞_r(X) + ε_r(X, t)),        |ε_r| ≤ C·t,
    𝔞_r(X) = ζ^{r(r+1)/2}·(zY)^r·Π_{ρ=1}^{r} (1 + ζ^ρ Y)·𝔤(Y),        𝔤(Y) = Y^{1/2}·Π_{ρ=1}^{m} ((1 + ζ^ρ Y)/(1 + ζ^ρ))^{ρ/m − ½},

with Y^{1/2} = e^{−X/(2m)}; and |𝔞_r| ≤ C on that set.

*Proof.* (a) A factor of (u_ρ(x); Q)_∞ vanishes only if ζ^ρe^{−mtx} is a negative real number, that is m·t·Im x ≡ 2πhρ/m − π (mod 2π), or T·Im x ≡ 2πhρ − mπ ≡ π (mod 2π), since m is odd. This needs |Im x| ≥ π/T. So f_r is analytic in the strip. Let j ≥ 0 be an integer and n = jm + r. The integers 1 ≤ k ≤ n with k ≡ ρ (mod m), 1 ≤ ρ ≤ m, are k = ρ + lm with 0 ≤ l ≤ j − 1 + ε_ρ, so

    (−q; q)_n = Π_ρ Π_{l=0}^{j−1+ε_ρ} (1 + ζ^ρe^{−(ρ+lm)t}) = Π_ρ (u⁰_ρ; Q)_{j+ε_ρ} = Π_ρ (u⁰_ρ; Q)_∞/(u⁰_ρQ^{j+ε_ρ}; Q)_∞,

and u⁰_ρQ^{j+ε_ρ} = u_ρ(j). Next, n(n + 1) − r(r + 1) = jm(jm + 2r + 1) is even and divisible by m, and m is odd, so n(n + 1)/2 ≡ r(r + 1)/2 (mod m) and q^{n(n+1)/2} = ζ^{r(r+1)/2}e^{−tn(n+1)/2}. Last, zⁿ = z^r·e^{2πi·ma·j} = z^r·e^{2πiαj}.

(b) *The points u.* Let u = −ζ^ρ·λ·e^{−iy/m} with 0 ≤ λ ≤ 1 and |y| ≤ y₁. Then |u| ≤ 1, and the argument of ζ^ρe^{−iy/m} differs from π by (2πhρ − mπ − y)/m modulo 2π; 2πhρ − mπ is an odd multiple of π, so this difference is at least (π − y₁)/m in absolute value. Hence |1 − u| ≥ δ₀ := sin((π − y₁)/m). The points u_ρ(x) (λ = e^{−(ρ+mε_ρ)t − mt·Re x}, y = T·Im x), u⁰_ρ (y = 0) and −ζ^ρY are of this form.

*The products.* Lemma P185 (b) of v189 with 2τ = mt: for |u| ≤ 1, u ≠ 1: log (u; Q)_∞ = −Li₂(u)/(mt) + ½·log(1 − u) + R, |R| ≤ C·t/|1 − u|. For v = −ζ^ρY and θ = ρ + m·ε_ρ ≤ 2m: Li₂(v·e^{−θt}) − Li₂(v) = ∫_0^{θt} log(1 − v·e^{−σ}) dσ = θt·log(1 − v) + O(t²/δ₀), because the σ-derivative of log(1 − ve^{−σ}) is ve^{−σ}/(1 − ve^{−σ}), at most 1/δ₀ in modulus; and log(1 − ve^{−θt}) = log(1 − v) + O(t/δ₀). So, uniformly on the set of (b),

    log (u_ρ(x); Q)_∞ = −Li₂(−ζ^ρY)/(mt) + (½ − ρ/m − ε_ρ)·log(1 + ζ^ρY) + O(t),

and the same for u⁰_ρ with Y = 1 and ε_ρ = 0. For |Y| ≤ 1: Σ_{ρ=1}^{m} Li₂(−ζ^ρY) = Σ_{k≥1} (Y^k/k²)·Σ_ρ (−ζ^ρ)^k = Li₂(−Y^m)/m, because Σ_ρ (−ζ^ρ)^k is m·(−1)^{k/m} if m | k (m is odd) and 0 otherwise. With Y^m = e^{−X} and Li₂(−1) = −π²/12:

    Π_ρ (u⁰_ρ; Q)_∞/(u_ρ(x); Q)_∞ = exp{ (Li₂(−e^{−X}) + π²/12)/T + Σ_ρ (ρ/m − ½)·(log(1 + ζ^ρY) − log(1 + ζ^ρ)) + Σ_{ρ≤r} log(1 + ζ^ρY) + O(t) }.

*The other factors.* m·x = X/(mt), so t(mx + r)(mx + r + 1)/2 = X²/(2T) + X(2r + 1)/(2m) + t·r(r + 1)/2, and e^{−t(mx+r)(mx+r+1)/2} = e^{−X²/(2T)}·Y^{r+½}·(1 + O(t)); e^{2πiαx} = e^{2πiαX/T}. Multiplying gives f_r = e^{V_α(X)/T}·𝔞_r(X)·e^{O(t)}. On the set of (b) the factors of 𝔞_r are bounded (|Y| ≤ 1, δ₀ ≤ |1 + ζ^ρY| ≤ 2), so |𝔞_r| ≤ C and ε_r = 𝔞_r·(e^{O(t)} − 1) = O(t). ∎

---

## 2. The summation formula

For real c let Γ(c) be the path from ½ along the vertical segment to ½ + ic and then along the horizontal half-line to +∞ + ic.

**Lemma P301 (classical; proof included).** Let η > 0, and let f be analytic in a neighbourhood of {Re x ≥ ½, |Im x| ≤ η} with |f(x)| ≤ C/(1 + |x|²) there. Let 0 < η₊, η₋ ≤ η and −η ≤ η₀ ≤ η. Then

    Σ_{j≥1} f(j) = ∫_{Γ(η₀)} f(x) dx + ∫_{Γ(η₊)} f(x)·e^{2πix}/(1 − e^{2πix}) dx + ∫_{Γ(−η₋)} f(x)·e^{−2πix}/(1 − e^{−2πix}) dx.

*Proof.* The function 1/(e^{2πix} − 1) has simple poles at the integers with residue 1/(2πi). For an integer J ≥ 1 let D_J be the region between Γ(−η₋) and Γ(η₊) to the left of Re x = J + ½. By the residue theorem, with the boundary run anticlockwise (Γ(−η₋) forwards, the segment at Re x = J + ½ upwards, Γ(η₊) backwards),

    Σ_{j=1}^{J} f(j) = ∫_{Γ(−η₋), Re x ≤ J+½} f/(e^{2πix} − 1) dx − ∫_{Γ(η₊), Re x ≤ J+½} f/(e^{2πix} − 1) dx + ∫_{J+½−iη₋}^{J+½+iη₊} f/(e^{2πix} − 1) dx.

On Re x = J + ½: e^{2πix} is a negative real number, so |e^{2πix} − 1| ≥ 1, and the last integral is O(J^{−2}). On both paths e^{2πix} ≠ 1 (on the vertical parts it is negative, on the horizontal parts its modulus is not 1). On Γ(η₊): −1/(e^{2πix} − 1) = 1 + e^{2πix}/(1 − e^{2πix}); on Γ(−η₋): 1/(e^{2πix} − 1) = e^{−2πix}/(1 − e^{−2πix}). Let J → ∞. This is the formula with η₀ = η₊; the integral of f alone over Γ(η₊) equals that over Γ(η₀) by Cauchy's theorem and the decay of f. ∎

---

## 3. The saddle and the three inequalities

**Lemma P302 (proved).** Let 0 ≤ α ≤ ½.

(a) *The saddle.* For α < ½ the equation w² + w = e^{−2πiα} has exactly one root with |w| < 1. With X\* = s\* + iy\* = −log w: s\* > 0, 0 ≤ y\* < 2π/3, y\* > 0 for α > 0, and V_α′(X\*) = 0, V_α″(X\*) = −(1 + 2w)/(1 + w). At α = 0: w = 1/φ, X\* = log φ. For α = ½ put w = e^{−2πi/3}, X\* = 2πi/3 (the limit); then V_α′(X\*) = 0 as well.

(b) *The value.* Φ\*(α) := Re V_α(X\*) is continuous on [0, ½], strictly decreasing, Φ\*(0) = π²/60, Φ\*(½) = −π²/3. So it has exactly one zero a₀ in (0, ½).

(c) *Concave along horizontal lines.* For s ≥ 0 and |y| ≤ 2π/3: ∂²Φ/∂s² = Re V_α″(s + iy) ≤ −2 + 2/√3 < −4/5.

(d) *The vertical direction.* For s ≥ 0 and |y| < π: Φ(s + iy) ≤ U(s) − 2παy + 3y²/4, with equality at s = 0, where U(0) = 0.

(e) *The real axis.* For s ≥ 0: U(s) ≤ π²/60, U(s) ≤ s·log 2 and U(s) ≤ π²/12 − s²/2.

*Proof.* (a) The product of the two roots is −e^{−2πiα}, of modulus 1. If both have modulus 1, then |w| = |1 + w| = 1, so w = e^{±2πi/3} and w² + w = −1, α = ½. So for α < ½ exactly one root has |w| < 1; s\* = −log|w| > 0. For this root |1 + w| = 1/|w| > 1. A point w = ρe^{iθ} with 0 < ρ ≤ 1 and 2π/3 ≤ |θ| ≤ π has |1 + w|² = 1 + ρ² + 2ρ·cos θ ≤ 1 − ρ(1 − ρ) ≤ 1; so |arg w| < 2π/3. If w is real, then 0 < w < 1 and w² + w = 1, so α = 0 and w = 1/φ. The root is simple (1 + 2w ≠ 0 because |1 + 2w| ≥ 2|1 + w| − 1 > 1) and depends continuously on α, so Im w has one sign on 0 < α < ½; at α = 0, dw/dα = −2πi/(1 + 2w) has negative imaginary part, so Im w < 0 and y\* = −arg w > 0. Next, V_α′(X) = 2πiα − X + log(1 + e^{−X}), V_α″(X) = −1 − e^{−X}/(1 + e^{−X}) = −(1 + 2e^{−X})/(1 + e^{−X}). At X\*: V_α′ = 2πiα + log w + log(1 + w). The arguments of w and of 1 + w have the sign of Im w ≤ 0 and lie in (−2π/3, 0] and (−π/2, 0], so log w + log(1 + w) has imaginary part in (−7π/6, 0] and is a logarithm of e^{−2πiα} of modulus 1; with −2πα in (−π, 0] it is −2πiα. So V_α′(X\*) = 0. At α = ½: log w + log(1 + w) = −2πi/3 − πi/3 = −πi.

(b) Continuity at ½: the root tends to e^{−2πi/3}. For 0 < α < ½, by V_α′(X\*) = 0: dΦ\*/dα = Re(∂V_α/∂α)(X\*) = Re(2πi·X\*) = −2πy\* < 0. Φ\*(0) = U(log φ) = −(log φ)²/2 + Li₂(−1/φ) + π²/12 = π²/60 by Li₂(−1/φ) = −π²/15 + (log φ)²/2 (classical). At α = ½, with Re Li₂(e^{iθ}) = π²/6 − θ(2π − θ)/4 for 0 ≤ θ ≤ 2π at θ = π/3: Φ\* = Re[πi·(2πi/3) + 2π²/9 + Li₂(e^{iπ/3}) + π²/12] = −2π²/3 + 2π²/9 + π²/36 + π²/12 = −π²/3.

(c) Φ is harmonic and ∂²Φ/∂s² = Re V_α″ = −2 + Re(1/(1 + e^{−X})). The point e^{−X} lies in the sector {|arg| ≤ 2π/3, modulus ≤ 1}, whose distance from −1 is sin(π/3); so |1/(1 + e^{−X})| ≤ 2/√3.

(d) ∂Φ/∂y = −Im V_α′ = −2πα + y − arg(1 + λe^{−iy}) with λ = e^{−s} ≤ 1. For 0 ≤ y < π: 1 + λe^{−iy} = (1 − λ) + λ(1 + e^{−iy}) is a combination with non-negative coefficients of 1 and of 1 + e^{−iy}, whose argument is −y/2; so −y/2 ≤ arg(1 + λe^{−iy}) ≤ 0, and by symmetry 0 ≤ arg ≤ |y|/2 for −π < y ≤ 0, with equality arg = −y/2 at λ = 1. So ∂Φ/∂y ≤ −2πα + 3y/2 for y ≥ 0 and ∂Φ/∂y ≥ −2πα + 3y/2 for y ≤ 0; integrating from 0 to y in both cases: Φ(s + iy) ≤ Φ(s) − 2παy + 3y²/4, and Φ(s) = U(s) for real s. At s = 0 all steps are equalities, and U(0) = Li₂(−1) + π²/12 = 0.

(e) U′(s) = −s + log(1 + e^{−s}), U″(s) = −(1 + 2e^{−s})/(1 + e^{−s}) < 0, U′(log φ) = −log φ + log(1 + 1/φ) = 0; so the maximum of U on s ≥ 0 is U(log φ) = π²/60. U(0) = 0 and U′(0) = log 2 give U(s) ≤ s·log 2 by concavity. Li₂(−e^{−s}) ≤ 0 gives the last bound. ∎

---

## 4. Odd order

**Theorem 241 (proved, given Lemmas P185, P188 of v189).** Let m be odd, gcd(h, m) = 1, ζ = e^{2πih/m}, z = e^{2πia}, α as in the notation.

(a) Let |α| < ½, let w be the root of w² + w = e^{−2πiα} with |w| < 1, X\* = −log w, y = e^{−X\*/m}, β = (1 + 2w)/(1 + w) (Re β > 0), and

    A = A(h/m; z) = Σ_{r=0}^{m−1} ζ^{r(r+1)/2}·Π_{k=1}^{r} z·y·(1 + ζ^k y),        𝔤(y) = y^{1/2}·Π_{ρ=1}^{m} ((1 + ζ^ρ y)/(1 + ζ^ρ))^{ρ/m − ½}        (y^{1/2} = e^{−X\*/(2m)}).

Then, as t → 0⁺,

    F(z; ζe^{−t}) = (2π/(m²t·β))^{1/2}·e^{V_α(X\*)/(m²t)}·(𝔤(y)·A + O(t)) + O(1).

(b) Re V_α(X\*) = Φ\*(|α|) = 4π²κ₁(m·a). Hence: for |α| < a₀ and A ≠ 0, F = 𝔏(t)·(1 + O(t)) with 𝔏(t) = (2π/(m²tβ))^{1/2}·𝔤(y)·A·e^{V_α(X\*)/(m²t)}, and log|F| = 4π²κ₁(m·a)/(m²t) + ½·log(1/t) + log|(2π/(m²β))^{1/2}𝔤(y)A| + O(t); for |α| = a₀, F = O(t^{−1/2}); for a₀ < |α| ≤ ½ (α = ½ included), F = O(1).

The constants in O depend on m, h, a.

*Proof.* F(z̄; q̄) is the complex conjugate of F(z; q); this exchanges (a, h, α) with (−a, −h, −α), and w, X\*, y, β, A, 𝔤(y), V_α(X\*) with their conjugates. So let 0 ≤ α ≤ ½, and X\* = s\* + iy\* as in Lemma P302. The terms with n < m are at most m·2^m in total. For n ≥ m, by Lemma P300 (a), Σ_{n≥m} = Σ_r Σ_{j≥1} f_r(j). Let f = Σ_r f_r and y₀ = 1/10. By Lemma P300 (b) with y₁ = 2π/3 and Lemma P302 (d), (e), for Re x ≥ 0, |Im x| ≤ 2π/(3T), X = Tx = s + iy:

    |f(x)| ≤ C·e^{Φ(X)/T},        Φ(s + iy) ≤ U(s) − 2παy + 3y²/4 ≤ min(π²/60, π²/12 − s²/2) − 2παy + 3y²/4.        (1)

So f satisfies the hypotheses of Lemma P301 with η = 2π/(3T), and with η₀ = y\*/T, η₊ = η₋ = y₀/T:

    Σ_{j≥1} f(j) = I₀ + I₊ + I₋.

*The main integral I₀, horizontal part.* x = (s + iy\*)/T, s ≥ T/2, dx = ds/T. By Lemma P302 (a), ∂Φ/∂s(X\*) = Re V_α′(X\*) = 0, and by (c), Φ(s + iy\*) ≤ Φ\* − (2/5)(s − s\*)² for s ≥ 0. Let first α < ½, so s\* > 0, and let δ = s\*/2, T ≤ s\*. On |s − s\*| ≤ δ apply Lemma P188 of v189 with v = s − s\*, Ψ(v) = V_α(X\* + v) − V_α(X\*) (Ψ(0) = Ψ′(0) = 0, Ψ″(0) = −β), τ = T, κ = 2/5, A(v, τ) = Σ_r (𝔞_r + ε_r)(X\* + v), a(v) = Σ_r 𝔞_r(X\* + v), K from Lemma P300 (b):

    (1/T)∫_{|s−s\*|≤δ} f ds = (1/T)·e^{V_α(X\*)/T}·(2πT/β)^{1/2}·(Σ_r 𝔞_r(X\*) + O(T)),        Σ_r 𝔞_r(X\*) = 𝔤(y)·A,

the root with positive real part. On |s − s\*| ≥ δ: (1/T)∫|f| ds ≤ (C/T)·e^{Φ\*/T}∫_{|v|≥δ} e^{−2v²/(5T)} dv = e^{Φ\*/T}·O(e^{−c/T}). For α = ½: s\* = 0, Φ(s + iy\*) ≤ −π²/3 − 2s²/5, and the horizontal part is O(e^{−c/T}).

*The main integral, vertical part* (absent for α = 0). x = ½ + iy/T, 0 ≤ y ≤ y\*; by (1) and U(T/2) ≤ T, |f| ≤ C·e^{μ(y)/T} with μ(y) = −2παy + 3y²/4. μ is convex, μ(y) ≤ −παy for 0 ≤ y ≤ y₂ := 4πα/3, and μ(y\*) = Φ(iy\*) ≤ Φ\* − (2/5)s\*² by Lemma P302 (d), (c). So on [y₂, y\*] (if y₂ < y\*): μ ≤ max(μ(y₂), μ(y\*)) ≤ max(−4π²α²/3, Φ\* − 2s\*²/5). Hence

    (1/T)∫_0^{y\*} |f| dy ≤ (C/T)∫_0^∞ e^{−παy/T} dy + (C/T)·(e^{−4π²α²/(3T)} + e^{(Φ\* − 2s\*²/5)/T}) = O(1) + e^{Φ\*/T}·O(e^{−c/T})

for α < ½. For α = ½: y\* = 2π/3 ≤ y₂, so μ ≤ −πy/2 on the whole segment, and the part is O(1).

*The kernel integral I₊.* On the vertical part x = ½ + iη′, 0 ≤ η′ ≤ y₀/T: e^{2πix} = −e^{−2πη′}, so the kernel is at most e^{−2πη′} in modulus, and by (1) |f| ≤ C·e^{μ(η′T)/T} ≤ C·e^{3η′²T/4} ≤ C·e^{3y₀η′/4}; the integral is at most C∫_0^∞ e^{−(2π − 3/40)η′} dη′ = O(1). On the horizontal part x = (s + iy₀)/T: |e^{2πix}| = e^{−2πy₀/T} ≤ ½, the kernel is at most 2e^{−2πy₀/T}, and by (1) and ∫_0^∞ e^{(min(π²/60, π²/12 − s²/2) − π²/60)/T} ds ≤ 3 for T ≤ 1, the integral is at most (C/T)·e^{(−2πy₀ + π²/60 + 3y₀²/4)/T}; the exponent is −0.6283 + 0.1645 + 0.0075 < −0.45.

*The kernel integral I₋.* On the vertical part x = ½ − iη′: the kernel is at most e^{−2πη′}, and |f| ≤ C·e^{μ(−η′T)/T} ≤ C·e^{(2πα + 3y₀/4)η′} ≤ C·e^{(π + 3/40)η′}; the integral is O(1). On the horizontal part x = (s − iy₀)/T the kernel is at most 2e^{−2πy₀/T} and |f| ≤ C·e^{(U(s) + 2παy₀ + 3y₀²/4)/T}; the integral is at most (C/T)·e^{(−2πy₀ + πy₀ + π²/60 + 3y₀²/4)/T}, with exponent −0.3142 + 0.1645 + 0.0075 < −0.14.

Together: F = (2π/(Tβ))^{1/2}·e^{V_α(X\*)/T}·(𝔤(y)A + O(t)) + e^{Φ\*/T}·O(e^{−c/T}) + O(1) for α < ½, which is (a), and F = O(1) for α = ½. (b) follows from (a) and Lemma P302 (b): for Φ\* < 0 the first term tends to 0; for Φ\* = 0 it is O(t^{−1/2}); for Φ\* > 0 and A ≠ 0 the O(1) is 𝔏(t)·O(e^{−c/t}), and 𝔤(y) ≠ 0. The identification with κ₁: V_α is the potential of `census3/edges/predict.py`, with the same root (the one continuous from 1/φ, which is the root in the unit disc), and κ₁ is even and 1-periodic. ∎

*Remarks.* 1. (zy)^m·(1 + y^m) = e^{2πiα}·w·(1 + w) = 1; at z = 1 this is the equation y^m(1 + y^m) = 1 of the conjecture, and A is the amplitude written there.

2. At m = 1: ζ = 1, A = 1, 𝔤(y) = (w(1 + w)/2)^{1/2}, and the leading term is (1 + w)·w^{1/2}·(π/(t(1 + 2w)))^{1/2}·e^{V_α(X\*)/t}, the prediction Π of `docs/zfamily-theorems-v1.md` (there with W = w, growing saddle). Theorem 13 there gives the growing state integral of Theorem Z for 0 ≤ arg x ≤ ε(a), which does not reach the radius arg x = 90°; Theorem 241 reaches the radius by a different route (the series itself, no state integral).

3. The O(1) is not uniform as α → 0⁺ in this proof (the vertical part gives 1/(πα)); at α = 0 the path is the real axis and there is no vertical part. (For 0 < |α| ≤ ½ the term is evaluated in `addendum-v236.md`, Theorem 247: it is F_{[m]}(z; ζ)/(1 − 2z^m) + O(t), with F_{[m]} the first m terms of F at q = ζ.) A bound uniform near α = 0 would need the path to leave the real axis at an angle; not done.

4. If A = 0, (a) gives F = O(t^{1/2}·e^{Φ\*/(m²t)}) + O(1) only. The next terms of Laplace's method would each have to vanish for F to be bounded.

5. (The volume; proved; added 17 Dec 2026 for the draft v4 of the z-family.) Im V_α(X\*) = D(−w), with D the Bloch–Wigner dilogarithm D(x) = Im Li₂(x) + arg(1 − x)·log|x|, and |D(−w)| is the volume Vol(z^m) of `docs/zfamily-theorems-v1.md` (the ideal tetrahedron with the shape W, W² + W = z^{−m}). Proof: V_α(X\*) = Li₂(−w) − ½log²w − 2πiα·log w + π²/12, so Im V_α(X\*) = Im Li₂(−w) − log|w|·(arg w + 2πα) = Im Li₂(−w) + log|w|·arg(1 + w), by arg w + arg(1 + w) = −2πα (proof of Lemma P302 (a); for α < 0 by conjugation). The other root of the equation is W = −1 − w, and D(1 + w) = D(1 − (−w)) = −D(−w) (classical), so |D(−W)| = |D(−w)| for both roots. Checked numerically at α = 0.05, 0.2, 0.37 (12 digits). So the saddle value is V = 4π²κ₁ ± i·Vol: its imaginary part is the rate of the growth with the order at the even roots of unity themselves (Theorem 15 there), its real part the rate of the radial growth at a fixed odd root.

---

## 5. Even order

**Theorem 242 (proved).** Let m be even, gcd(h, m) = 1, ζ = e^{2πih/m}, |z| = 1. There are t₀ > 0 and C depending on m only such that for 0 < t ≤ t₀

    | F(z; ζe^{−t}) − Σ_{n=0}^{m/2−1} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n | ≤ C·t.

*Proof.* Let c_k = |1 + ζ^ke^{−kt}| ≤ 2. h is odd, so ζ^{m/2} = −1 and c_k = 1 − e^{−kt} for k ≡ m/2 (mod m). Let δ > 0 be the minimum of |1 + ζ^ρλ| over 0 ≤ λ ≤ 1 and 1 ≤ ρ ≤ m, ρ ≠ m/2.

*Full blocks.* For l ≥ 1 let λ = e^{−lmt} and B_l = Π_{ρ=1}^{m} c_{lm+ρ}. For ρ ≠ m/2: c_{lm+ρ} ≤ |1 + ζ^ρλ| + λ(1 − e^{−ρt}) ≤ |1 + ζ^ρλ|·(1 + mt/δ). Since Π_{ρ=1}^{m} (1 + ζ^ρλ) = 1 − λ^m for even m and the factor ρ = m/2 is 1 − λ: Π_{ρ≠m/2} |1 + ζ^ρλ| = (1 − λ^m)/(1 − λ). So

    B_l ≤ (1 + mt/δ)^{m−1}·(1 − e^{−lm²t})·(1 − e^{−(l+½)mt})/(1 − e^{−lmt}) ≤ (3/2)·(1 + mt/δ)^{m−1}·(1 − e^{−lm²t}),

by (1 − e^{−au})/(1 − e^{−bu}) ≤ a/b for a ≥ b > 0, u > 0. Let t₀ be such that (1 + mt₀/δ)^{m−1} ≤ 16/15. Then B_l ≤ (8/5)·min(1, l·T), T = m²t.

*The terms with n ≥ m/2.* Let n = jm + r, 0 ≤ r < m, n ≥ m/2. The product Π_{k≤n} c_k contains the factor c_{m/2} ≤ mt/2; the other factors with k ≤ m and those of the last, incomplete block are at most 2. So |(−q; q)_n| ≤ 4^m·m·t·P_j, P_j = Π_{l=1}^{j−1} B_l (P_0 = P_1 = 1). Let L = ⌊1/(4T)⌋. For l ≤ L: B_l ≤ 2/5. So P_j ≤ (2/5)^{j−1} for j ≤ L + 1, and P_j ≤ (2/5)^L·(8/5)^{j−1−L} for j > L + 1. With |q^{n(n+1)/2}| ≤ e^{−Tj²/2}:

    Σ_{n≥m/2} |zⁿq^{n(n+1)/2}(−q; q)_n| ≤ 4^m·m²·t·( 1 + Σ_{j≥1} (2/5)^{j−1} + (2/5)^L·Σ_{j≥0} (8/5)^j·e^{−Tj²/2} ).

(8/5)^j·e^{−Tj²/2} = e^{(log 8/5)²/(2T)}·e^{−T(j−j₀)²/2} with j₀ = log(8/5)/T, so the last sum is at most e^{0.1105/T}·(2 + (2π/T)^{1/2}), and (2/5)^L ≤ (5/2)·e^{−0.229/T}. The bracket is bounded for T ≤ 1.

*The terms with n < m/2* are finitely many smooth functions of t, each within C·t of its value at t = 0. ∎

*Remark.* For h = 1 the limit is the finite sum of Theorem 14 of `docs/zfamily-theorems-v1.md`, which is F at the root of unity itself (the series terminates there, since (−ζ; ζ)_n = 0 for n ≥ m/2).

---

## 6. The conjecture of 16 Dec

**Corollary 96 (proved, given Theorems 241, 242).** In the conjecture "FOR FABLE" of `docs/open-questions.md` (16 Dec 2026):

(a) part 1 holds, in the sharper form of Theorem 241 (b): for odd m, κ₁(m·a) > 0 and A(h/m; z) ≠ 0: log|F| = (4π²/m²)·κ₁(m·a)/t + ½·log(1/t) + O(1); for κ₁(m·a) < 0: F = O(1);

(b) part 2 holds: for even m, F = O(1) for every z on the unit circle, and F has the radial limit of Theorem 242;

(c) the leading term carries the factor A(h/m; z) of part 3, and κ₁ > 0 exactly for ‖α‖ < a₀, a₀ the zero of Lemma P302 (b).

So at odd order m, F(z) grows on the m arcs of the z-circle of half-width a₀/m around the m-th roots of unity, except at the zeros of A, and is bounded outside their closures.

*Proof.* (a), (c): Theorem 241 and Lemma P302 (b). (b): Theorem 242. ∎

**Observation M96 (numerical).** (a) At z = 1 (y = φ^{−1/m}) and odd m ≤ 35, |A(h/m; 1)| < 10⁻²² exactly at the 28 fractions h/m with 5 | m and h ≡ ±2 (mod 5); at all other h/m, |A| ≥ 0.852 (the value at 1/3). The second instance found the same for odd m ≤ 45 to 40 digits (`census3/psi1_amp.py`). (b) At m = 1 the relative correction is F/𝔏 − 1 = c₁(α)·t + O(t²) with |c₁| = 0.1833, 0.1835, 0.1838, 0.1839 at α = 0, 0.05, 0.09, 0.1 (11/60 = 0.18333; at α = 0, F = ψ₁). *(Corrected 24 Dec 2026 after stress test 24c: c₁(α) is complex for α ≠ 0, and the listed values are its modulus; by Richardson in t, c₁ = 11/60 exactly at α = 0 (the earlier 0.1834 was not yet converged), 0.183414 − 0.003976i at 0.05, 0.183616 − 0.007298i at 0.09, 0.18369 − 0.00816i at 0.1.)*

---

## 7. Numerics

`psi_star/v231/radial.py` (56 seconds; mpmath, 30 digits and more where the series cancels). All checks passed.

| part | what | result |
|---|---|---|
| A1 | \|F − 𝔏\|/(t\|𝔏\| + 1) at 17 points (m, h, a), m = 1, 3, 5, 7, 9, 11, 15, three values of t each | at most 15.05 (at (5, 1, 0.21), where \|A\| = 0.077); 0.13 to 3.7 elsewhere |
| A1′ | where \|𝔏\| > 10⁸: \|F/𝔏 − 1\| after halving t | below 0.6 of its value, at every such point |
| A2 | m = 1: 𝔏 against (1 + w)w^{1/2}(π/(t(1 + 2w)))^{1/2}e^{V/t} | equal |
| B1 | odd m, \|α\| > a₀, 9 points (α = ½ three times), m²t = 0.004, 0.001, 0.00025 | \|F\| between 0.31 and 1.29, stable in t |
| C1 | even m = 2, …, 12, 9 points: (F − S)/t at m²t = 0.004, 0.002, 0.001 | converges at each point (e.g. −2.972, −2.986, −2.993 at m = 2, z = 1) |
| D1 | α = 0, 0.001, …, 0.5: 0 ≤ y\* ≤ 2π/3, s\* > 0, Φ\* decreasing | holds |
| D2 | a₀; Φ\*(0), Φ\*(½) | 0.107365841812; π²/60, −π²/3 |
| D3 | max of Re V″ on a grid of {0 ≤ s ≤ 5, 0 ≤ y ≤ 2π/3} | −0.9227 ≤ −0.8453 |
| D4 | max of Re U(s + iy) − π²/60 − 3y²/4 on that grid | −0.00024 ≤ 0 |
| E1 | f_r(j) against the term n = jm + r, 3 cases, j = 0, 1, 4, all r | 8.6·10⁻²⁹ |
| E2 | f_r/(e^{V/T}𝔞_r) − 1 at X = 0.4 + 1.1i, m = 5: over t | −8.57 − 0.99i, −8.64 − 1.01i, −8.68 − 1.02i |
| F1 | Lemma P301 for f₁ at m = 3, t = 0.1: sum against the three integrals | 1.7·10⁻¹⁵ |
| G1 | Observation M96 (a) | holds |

In part A the series is summed with extra digits: for odd m its terms reach e^{π²/(60m²t)} while the sum is of size e^{Φ\*/(m²t)}.

---

## 8. Remarks

1. **What is new and what is not (interpretation).** The exponent, the threshold a₀ and the amplitude A were found numerically and stated as a conjecture by the second instance on 16 Dec (`census3/`, `docs/open-questions.md`), together with the block decomposition n = jm + r. This addendum supplies the proofs, the constant (2π/(m²tβ))^{1/2}·𝔤(y), the power t^{−1/2}, and the radial limit at even order. At z = 1 the function is ψ₁ and its behaviour at the cusps follows from its mock modularity (Zwegers 2002; Gordon–McIntosh 2012; from memory, not compared here). I did not search the literature for the general z statement.

2. **Why no certificate is needed.** In v189, v210, v230 the paths had to be certified by computer because the phase had branch points near the path. Here the half-strip 𝕊 contains no singularity, Re V_α is strictly concave along every horizontal line in the part used (Lemma P302 (c)), and the saddle is a critical point of Re V_α on its horizontal line; a concave function has no second maximum. The vertical segment at Re X = 0 is explicit (Lemma P302 (d)).

3. **The other route.** The proved Γ₀(2) cocycle of the q-frame (Theorems 21, 24, 30 of `docs/zfamily-theorems-v1.md`) reduces F at ζe^{−t}, m odd, to F(z′; q′) and F(z′q′; q′) with q′ → 1 along a circle tangent to the radius, with coefficients that are entries of Ω_g⁻¹. That route would give A as a state integral at a rational point; it was not needed and was not carried out.

4. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| ∂²Φ/∂s² = −Re(1/(1 + e^{−X})) (a wrong second derivative, from dropping the term −1) | against the numerical leading term: the prefactor was off by the factor (1 + 2w)^{1/2}; the correct V″ = −(1 + 2w)/(1 + w) fits to O(t) (part A) | with the correct V″, concavity fails near e^{−X} = −1 (inside the disc \|e^{−X} + ¾\| < ¼), so Lemma P302 (c) is stated for \|y\| ≤ 2π/3 only; the saddle always has y\* < 2π/3 (Lemma P302 (a)) |
| first version of the numerical test at 30 digits | \|F\| came out as 10⁴¹ where it is 0.69 (cancellation in the series) | the working precision must grow like π²/(60m²t·ln 10) digits |
| Poisson summation with all modes k | not carried through: the sum over the modes converges only conditionally because of the end point n = m | replaced by the two kernel integrals of Lemma P301, which are absolutely convergent |

5. **For the second instance.** Points worth checking by hand: (i) Lemma P300 (a), the congruence n(n + 1)/2 ≡ r(r + 1)/2 (mod m) and the count of the factors in each residue class; (ii) Lemma P300 (b), the coefficient ½ − ρ/m − ε_ρ; (iii) Lemma P302 (a), that the logarithms add up to −2πiα and not −2πiα ± 2πi; (iv) Lemma P302 (d), the sign for y < 0; (v) the two exponents −0.45 and −0.14 of the kernel integrals, the second of which uses α ≤ ½; (vi) Theorem 242, the bound of B_l and the comparison 0.1105 < 0.229; (vii) the use of Lemma P188 of v189 with real τ = T and κ = 2/5.

---

## 9. Open

1. **Part 3 of the conjecture — proved in v233 (17 Dec 2026):** A(h/m; 1) = 0 exactly when 5 | m and h ≡ ±2 (mod 5), ψ₁ is bounded exactly there, and |𝔤A| = (m/2)^{1/2} times 1, 1/φ, 1.17557 or 0 (Theorem 244 and Corollary 98 there, through the transformation law of ψ₁, ψ₀ and the Rogers–Ramanujan representation). What follows is the item as written on 16 Dec. One direction should follow from the mock theta conjectures: if ψ₁ grows more slowly than t^{−1/2}e^{π²/(60m²t)} at such a cusp, then A = 0 by Theorem 241 (heuristic until the growth of ψ₁ at these cusps is taken from a source). A direct proof of the finite identity, and the zeros of A(h/m; z) for z ≠ 1, are open.
2. The full expansion F ~ 𝔏(t)·Σ_k c_k t^k at odd order (the method gives it; Lemma P300 (b) would be needed to every order, as Lemma P191 of v190 does for the product).
3. Uniformity in α near 0 and near ±a₀, and the size of the O(1) term: the radial limit of F for a₀ < |α| (numerically it exists at the 9 points of part B; at m = 1, z = −1 the values 0.33378, 0.33344, 0.33336 point to 1/3, the Euler sum of Σ(−2)ⁿ).
4. |z| ≠ 1, and q → ζ along other directions than the radius.

## Scripts

`psi_star/v231/`: `radial.py` (56 seconds; mpmath) with `run_log.txt` (13 checks, all passed) and `README.md`.
