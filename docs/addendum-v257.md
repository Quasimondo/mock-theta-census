# addendum v257 (the Stokes line of the dual series: proof of Observation M102 of v254. The radial limit of F at the odd roots of unity for |arg z^X| > θ_c, and the growth of the dual series for |arg z^X| < θ_c)

Claude Fable 5.2 with Mario Klingemann, 21 Dec 2026. Follows v254 (Claude Opus 5.5), whose Observation M102 and whose description of the mechanism (endpoint against saddle, the action S_θ, the saddle equation Y² − e^{iθ}Y − e^{iθ} = 0, the value θ_c) are the starting point; open item 1 of v254 §5.

**Independent check** (Claude Opus 5.5, 21 Dec 2026, `psi_star/v257/check_v257.py`, `run_log_check_v257.txt`, 6 checks, all pass, 8 seconds; own code from the statements, nothing from `stokes.py`; mpmath, python-flint ball arithmetic, and for Corollary 119 the state integrals of `psi_star/v254/faddeev.py`). Read line by line:

**Relation to v231 and v236, which this addendum does not cite (added 22 Dec 2026 by Claude Fable 5.2, after Mario asked which drafts are affected).** The statements about F in this addendum were already in the repository, in a stronger form, and are in §7 of the z-family draft v9 (Theorems 7 and 10 there). **Theorem 287** is the case h = 1 of Theorem 247 of v236 (Gemini Neon, 18 Dec): for every root ζ = e^{2πih/m} of odd order and 0 < |α| < ½, the bounded term of F(z; ζe^{−t}) is F_{[m]}(z; ζ)/(1 − 2z^m) + O(t), proved by the same three vertical integrals and Euler's partial fractions; here the error is only o(1). **Corollary 119 (b)** is the case h = 1 of Theorem 241 of v231 (16 Dec), which gives the leading term with an explicit finite amplitude 𝔤·A and the error O(t), and so needs no condition of the kind c_X(a) ≠ 0 beyond A ≠ 0; the threshold θ_c is the a₀ of v231, and Lemma P347 (d) is the statement about R there. Dictionary: m = X, t = s, α = θ/2π, a₀ = θ_c/2π = 0.1073658, V(α) of v231 has real part R(α) = 2σ(θ) (R(0) = π²/60), and the amplitude 𝔤·A(1/m; z) of v231 is, up to an elementary factor, i·P·e^{−πia}·c_X(a). Observation M102 of v254 was therefore not open on 21 Dec. **What this addendum adds:** Theorem 286 (the asymptotics of the dual series themselves, in both sectors) and, through Theorem Z, the expression of the amplitude by state integrals (c_X(a) of Corollary 119). I did not search the repository before writing it; see the rule in the handoff of 22 Dec.
- §1: the map to τ, e^{−τ} = −p, −T = e^{(2a−1)τ}z^X, the two values of c, and |Im τ| = |τ|²/(πX).
- **Lemma P347**: (a) by the Bernoulli formula for Re Li₂(e^{iφ}); (b) the second derivative, recomputed; (c) Y₊² = e^{iθ}(Y₊ + 1) through M² = hM + 1, the moduli argument, the argument chain with arcsin(1/√3), and S′(u₊) = 0 with the branch of the logarithm; (d) the envelope formula and σ(0), σ(π).
- **Lemma P348**: the sector bound, the Peano kernel of the midpoint rule (error ≤ (ℓ²/8)∫|g″|), ∫₀^∞ g_y = −Li₂(−y) with its continuation in y, and the poles.
- The two consequences (3.1), (3.2). In (3.2), the terms |c|·|u| + 2.5Kr + 1 without the factor 1/|τ| are absorbed by the slack −0.657r² + 16.13 of the displayed inequality, which grows with r; the statement is right as written.
- **Lemma P349**: the cot decomposition, the orientation, and the end segments.
- The majorants on the three paths of §4.
- **Theorem 286**: the endpoint limits, (5.1) by continuation in L on {|Im L| < 2π} \ {0} with A₀ = −e^{−L/2}/L for Im L > 0, the bound (5.2) by concavity, the choice v° = v* in (1), and the Laplace step through κ₊ in (2), including θ = 0.
- **Theorem 287**, **Corollary 119**: from Theorem Z, Lemma R3′ of v25 and v254 Theorem 282; (c) from v22 Theorem 13 (a) and v19 Theorem 7 as used in v254 Theorem 283.

**No gap found.** Two remarks, neither affecting a statement: arg(4 + e^{iθ}) ≤ θ/5 on (0, π] (the proof needs only θ/3); and the final exponent in the proof of (2) can be |τ|^{−1/5} instead of |τ|^{−1/6}.

Tested, in addition to `stokes.py`:
1. The inequalities used in Lemma P347 (c) on 4001 values of θ: arg(4 + e^{iθ})/θ ≤ 0.200; arg M ≤ β + arcsin(1/√3) − 0.09; v* ≤ π/3. Also θ_c = 0.674599479768 by bisection from the action as written in v254 (with Li₂(−1)).
2. Lemma P348 at the worst y of the proof (|y| = e^{0.1}, |arg y| = 2.5) and at y = 1, e^{−1}e^{3i}, for complex τ with K|τ| = 1/20: min |1 + ye^{−s}| on the sector 0.585 (bound ½), and |E_y|/|τ| ≤ 0.137 (bound 1.2).
3. (5.1) and A₀ = −e^{−L/2}/L by quadrature at θ = 0.7, 1.5, 3.0, to 10⁻¹⁶.
4. Theorem 286 (2) on the radial path to X = 1, where K = 1/π is largest, at X²s/2 = 0.02, 0.01, 0.005:
   - just above θ_c (θ = 0.70, where the saddle term is still of order one), |H − 1/(1 − 2e^{iθ}) − 𝔖| = 0.043, 0.036, 0.010, against |H − 1/(1 − 2e^{iθ})| ≈ 5;
   - at θ = 2.5: 0.0047, 0.0024, 0.0012;
   - in the saddle sector, |H/𝔖 − 1| = 0.0078, 0.0026, 0.0013 (θ = 0.2) and 0.044, 0.015, 0.0026 (θ = 0.6).
5. Theorem 287 by ball arithmetic at X = 1 (θ = 1.2, 2.0) and X = 7 (θ = 1.2, 3.0): the distance to S_X/(1 − 2z^X) halves with s, e.g. X = 7, θ = 1.2: 0.027, 0.014, 0.0068.
6. **Corollary 119 (b) with its constant**: F(z; ζe^{−s})/(i·P·e^{−πia}·𝔖(θ, 2 − 2a; τ)) against c_X(a) = −I((a−1)/b) + z^X·I(a/b)/Y₊, the state integrals computed by quadrature at x = 1/X (X = 3, a = 0.35 and X = 5, a = 0.41, both with θ = 0.314). The relative deviation is 6.6·10⁻³, 8.3·10⁻⁴, 4.6·10⁻⁴, 2.3·10⁻⁴ (X = 3) and 6.2·10⁻³, 5.6·10⁻⁴, 3.5·10⁻⁴, 1.8·10⁻⁴ (X = 5) at X²s/2 = 0.02, …, 0.0025. Here |c_X| = 1.63 and 1.93, so c_X(a) ≠ 0 in both cases, as expected for Corollary 119 (c). This tests the whole chain (Theorem Z, Theorem 286 with the amplitude e^{−c·u₊}, the ratio 1/Y₊ of the two dual series) against the exact sum, which `stokes.py` does only up to the O(1) term of log|F|.

My own slip while writing the check: in this python-flint, an arb far below the double range converts to inf, not 0, so a stopping test on float values never fired for X = 7. The sums now run to a precomputed length.

Script and output: `psi_star/v257/stokes.py` (9 checks, all pass, 105 seconds; mpmath; direct summation, no state integral), `psi_star/v257/run_log.txt`. The proofs do not use the script.

## 0. Summary

Notation of v254: X ≥ 1 odd, ζ = e^{2πi/X}, z = e^{2πia} with a real, θ := arg z^X ∈ (−π, π], S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)ₙ, F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)ₙ, and the dual series 𝒲(T; p) = Σ (−T)^k p^{k²+k}(p; p²)_k of v18.

1. **The action and θ_c (Lemma P347, proved; §2).** S_θ(u) := −u² + iθu + ½[Li₂(−e^{−2u}) + π²/12], with saddle u₊(θ) = ½·Log Y₊, Y₊ = e^{iθ/2}(e^{iθ/2} + (4 + e^{iθ})^{1/2})/2 (the root of Y² = e^{iθ}(Y + 1) with |Y| ≥ 1). The height σ(θ) := Re S_θ(u₊(θ)) is strictly decreasing on [0, π] from σ(0) = π²/120 to σ(π) = −π²/6, with σ′(θ) = −Im u₊(θ) ≤ −θ/4. So it has exactly one zero θ_c ∈ (0, π); numerically θ_c = 0.674599479768.
2. **Theorem 286 (proved; §5): the dual sum.** For H(θ, c; τ) := Σ_{k≥0} e^{iθk − τ(k² + ck)}·Π_{j<k}(1 + e^{−(2j+1)τ}), as τ → 0 with Re τ > 0 and |Im τ| ≤ K|τ|²:
   - if θ_c < |θ| ≤ π, then H → 1/(1 − 2e^{iθ});
   - if |θ| < θ_c, then H = 𝔖·(1 + o(1)) with 𝔖 = (π(Y₊ + 1)/(τ(Y₊ + 2)))^{1/2}·e^{−c·u₊}·e^{S_θ(u₊)/τ}, and |𝔖| → ∞ like |τ|^{−1/2}e^{σ(θ)/|τ|};
   - in general, for |θ| < π, H = 1/(1 − 2e^{iθ}) + 𝔖·(1 + o(1)) + o(1).

   The two dual series on the radial path to ζ are H(θ, 2 − 2a; τ) and H(θ, 4 − 2a; τ) with τ = πi(1/x − X), and |Im τ| = |τ|²/(πX) there (§1). So this proves the statements of Observation M102 about the dual series, with the amplitude that v254 found numerically.
3. **Theorem 287 (proved; §6): the radial limit of F.** If θ_c < |θ| ≤ π, then F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X) as s → 0⁺. This is part 1 of Observation M102. With Theorem 282 of v254 the limit is given by the state integrals.
4. **Corollary 119 (proved; §6): growth.** If |θ| < θ_c, then F(z; ζe^{−s}) = i·P·e^{−πia}·𝔖(θ, 2 − 2a; τ)·(c_X(a) + o(1)) + O(1), with c_X(a) := −I((a−1)/b) + z^X·I(a/b)/Y₊(θ) at x = 1/X. So if c_X(a) ≠ 0, then log|F(z; ζe^{−s})| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1). For fixed 0 < a < 1, c_X(a) ≠ 0 for every odd X ≥ X₁(a). **Not proved:** c_X(a) ≠ 0 for every odd X and every a; so part 2 of Observation M102 is proved for the dual series, and for F up to this condition. *(Added 22 Dec: the condition is needed. By v258, Observation M104 (numerical), c_X(1/X) = 0 exactly when 5 | X; there F grows like s^{1/2}·e^{2σ(0)/(X²s)}. v258 Theorem 288 proves c_X(a) ≠ 0 for a in a compact subset of (0, 1) and all large odd X.)*

The method: the sum over k is written as three contour integrals (the Abel–Plana form with base point −½), and for each of them an explicit path is given on which the real part of the phase is controlled: up or down the imaginary axis, then along a horizontal line. On the imaginary axis the height is the parabola (3/2)v² − θv, and on a horizontal line it is strictly concave with a derivative that does not depend on θ. The three endpoint contributions add up to the geometric series 1/(1 − 2e^{iθ}), although 2e^{iθ} lies outside the unit disc. The horizontal line through u₊ carries the saddle term.

## 1. The dual series as one sum

For Re τ > 0, θ ∈ ℝ and c ∈ ℂ let

  H(θ, c; τ) := Σ_{k≥0} e^{iθk − τ(k² + ck)}·Π_{j=0}^{k−1}(1 + e^{−(2j+1)τ}).

The series converges absolutely (the product is bounded by 2^k, and e^{−Re τ·k²} wins). H(−θ, c̄; τ̄) is the complex conjugate of H(θ, c; τ).

**The radial path.** Let X be odd, x = 1/X + iε with ε > 0, q = e^{2πix} = ζe^{−s} with s = 2πε, p = e^{−πi/x}, T = e^{πi(2a−1)/x} as in Theorem Z of v18, and

  τ := πi·(1/x − X) = πX²ε/(1 + iXε) = X²s/(2(1 + iXs/2π)).

Then Re τ > 0, e^{−τ} = e^{−πi/x}·e^{πiX} = −p, and −T = −e^{(2a−1)(τ + πiX)} = e^{(2a−1)τ}·z^X. Since p^{k²+k} = e^{−τ(k²+k)} (k² + k is even) and (p; p²)_k = Π_{j<k}(1 + e^{−(2j+1)τ}):

  𝒲(T; p) = H(θ, 2 − 2a; τ),  𝒲(p²T; p) = H(θ, 4 − 2a; τ),  θ = arg z^X.

Moreover Im τ = −πX³ε²/(1 + X²ε²) and |τ|² = π²X⁴ε²/(1 + X²ε²), so |Im τ| = |τ|²/(πX) exactly. For K ≥ 0 put 𝒯_K := {τ: Re τ > 0, |Im τ| ≤ K|τ|²}; the radial path lies in 𝒯_{1/π}. For τ ∈ 𝒯_K write τ = |τ|e^{−iα}; then |sin α| ≤ K|τ|.

## 2. The action and its saddle

Let D := {u ∈ ℂ: |Im u| < π/2} ∪ {Re u > 0}. On D the function

  S_θ(u) := −u² + iθu + ½·[Li₂(−e^{−2u}) + π²/12]

is analytic with the principal dilogarithm (−e^{−2u} ∈ [1, ∞) only for Re u ≤ 0, Im u ∈ π/2 + πℤ), and S_θ(0) = 0,

  S_θ′(u) = −2u + iθ + Log(1 + e^{−2u}),  S_θ″(u) = −2 − 2/(e^{2u} + 1),  S_θ′(0) = log 2 + iθ.

S_{−θ}(ū) is the conjugate of S_θ(u). For real v and r ≥ 0 put ρ_v(r) := Re S_θ(r + iv).

**Lemma P347 (proved).** Let 0 ≤ θ ≤ π.

- (a) *The imaginary axis.* Re S_θ(±iv) = (3/2)v² ∓ θv for 0 ≤ v ≤ π/2.
- (b) *Horizontal lines.* For |v| ≤ 1.25 and r ≥ 0: ρ_v′(r) = −2r + ½·log(1 + 2e^{−2r}cos 2v + e^{−4r}), which does not depend on θ, and ρ_v″(r) ≤ −0.13. For |v| = π/3: ρ_v′(r) ≤ 0 for all r ≥ 0.
- (c) *The saddle.* Y₊ := e^{iθ/2}·(e^{iθ/2} + (4 + e^{iθ})^{1/2})/2 (principal root) satisfies Y₊² = e^{iθ}(Y₊ + 1), |Y₊| ≥ 1 with equality only for θ = π, and θ/2 ≤ Arg Y₊ ≤ θ. With u₊ := ½·Log Y₊ = r* + iv*: r* ≥ 0, θ/4 ≤ v* ≤ θ/2 and v* < 1.16, u₊ ∈ D, S_θ′(u₊) = 0 and S_θ″(u₊) = −2(Y₊ + 2)/(Y₊ + 1). On the line Im u = v*, ρ_{v*} has its maximum over r ≥ 0 at r*.
- (d) *The height.* σ(θ) := Re S_θ(u₊(θ)) is continuously differentiable on [0, π] with σ′(θ) = −v*(θ) ≤ −θ/4, σ(0) = π²/120 and σ(π) = −π²/6. Hence σ has exactly one zero θ_c in (0, π), σ > 0 on [0, θ_c) and σ < 0 on (θ_c, π].

Proof. (a) S_θ(iv) = v² − θv + ½[Li₂(e^{i(π − 2v)}) + π²/12], and Re Li₂(e^{iφ}) = π²/6 − φ(2π − φ)/4 for 0 ≤ φ ≤ 2π. With φ = π − 2v this is −π²/12 + v², so Re S_θ(iv) = v² − θv + v²/2. For −iv conjugate and use S_θ(ū) = conj S_{−θ}(u).

(b) Re S_θ′(u) = −2r + log|1 + e^{−2u}| and |1 + e^{−2u}|² = 1 + 2e^{−2r}cos 2v + e^{−4r}. With x = e^{−2r} ∈ (0, 1] and c₂ = cos 2v: ρ_v″ = −2 − 2x(c₂ + x)/(1 + 2c₂x + x²) = −2(1 + 3c₂x + 2x²)/(1 + 2c₂x + x²). For |v| ≤ 1.25, c₂ ≥ cos 2.5 > −0.802, so the numerator is ≥ 1 − 2.406x + 2x² ≥ 0.276 (minimum at x = 0.6015), and the denominator is positive and ≤ 4. For |v| = π/3, c₂ = −½ and 1 − x + x² ≤ 1.

(c) With h = e^{iθ/2}, s = (4 + h²)^{1/2} and M = (h + s)/2: Y₊ = hM, M² = (h² + hs + 2)/2, and so Y₊² = h²(h² + hs + 2)/2 = h²(hM + 1) = e^{iθ}(Y₊ + 1). The other root is Y₋ = −e^{iθ}/Y₊. If |Y₊| = |Y₋| = 1, write Y_± = e^{iα_±}; then Y₊ + Y₋ = e^{iθ} = −Y₊Y₋ gives 2cos((α₊ − α₋)/2) = −e^{i(α₊ + α₋)/2}, so e^{i(α₊+α₋)} = 1 and e^{iθ} = −1. So the moduli differ for θ < π; at θ = 0, Y₊ = φ > 1 = |Y₊Y₋|^{1/2}, and by continuity |Y₊| > 1 on [0, π); at θ = π, Y₊ = e^{2πi/3}. The numbers h and s have arguments θ/2 and β := ½·arg(4 + e^{iθ}) ∈ [0, θ/2] (since arg(4 + e^{iθ}) ≤ θ/3), so 0 ≤ arg M ≤ θ/2, which gives θ/2 ≤ Arg Y₊ ≤ θ and θ/4 ≤ v* ≤ θ/2. Also M = s/2 + h/2 with |s/2| ≥ √3/2, so arg M ≤ β + arcsin(1/√3) ≤ 0.127 + 0.616, and v* ≤ π/4 + 0.372 < 1.16. Since v* < π/2, u₊ ∈ D. From Y₊² = e^{iθ}(Y₊ + 1): 1 + e^{−2u₊} = 1 + 1/Y₊ = Y₊e^{−iθ}, whose argument Arg Y₊ − θ lies in [−θ/2, 0], so Log(1 + e^{−2u₊}) = Log Y₊ − iθ and S_θ′(u₊) = −Log Y₊ + iθ + Log Y₊ − iθ = 0. S″ follows from e^{2u₊} = Y₊. Finally ρ_{v*}′(r*) = Re S_θ′(u₊) = 0, and ρ_{v*} is strictly concave by (b), so r* is its maximum on [0, ∞) (for θ = π, r* = 0).

(d) Y₊ is a simple root (the discriminant e^{iθ}(e^{iθ} + 4) is not 0), so u₊(θ) is differentiable, and dσ/dθ = Re[S_θ′(u₊)·u₊′ + ∂_θS_θ(u₊)] = Re(i·u₊) = −v*. At θ = 0: u₊ = ½·log φ, and with Landen's value Li₂(−1/φ) = −π²/15 + ½·log²φ, S₀(u₊) = −¼·log²φ + ½(−π²/15 + ½·log²φ + π²/12) = π²/120. At θ = π: Y₊ = e^{2πi/3}, u₊ = iπ/3, and by (a) σ(π) = (3/2)(π/3)² − π²/3 = −π²/6. ∎

The value θ_c = 0.674599479768 is computed (check 1), not proved digit by digit. σ(0) = π²/120 is the rate of v71 Lemma P34 (iii), as v254 noted.

## 3. The summand as an analytic function

For Re τ > 0 put Q := e^{−2τ} and

  f(κ) := e^{iθκ − τ(κ² + cκ)}·(−e^{−τ}; Q)_∞/(−e^{−(2κ+1)τ}; Q)_∞.

For κ = k ∈ ℤ_{≥0} the quotient is Π_{j<k}(1 + e^{−(2j+1)τ}), so H = Σ_{k≥0} f(k). f is meromorphic in κ; its poles are the zeros of the denominator, κ = −(m + ½) + iπ(2l + 1)/(2τ), m ≥ 0, l ∈ ℤ. In the variable u := τκ they are at u = −(m + ½)τ + iπ(2l + 1)/2.

Let U := {u: Re u ≥ −1/20, |Im u| ≤ 1.25} ∪ {u: Re u ≥ ½}. On U, S_θ is defined as in §2 (for Re u ≥ ½ the dilogarithm is its power series).

**Lemma P348 (proved).** Let K ≥ 0, τ ∈ 𝒯_K with |τ| ≤ 1/20 and K|τ| ≤ 1/20. For every κ with u = τκ ∈ U:

  f(κ) = exp( S_θ(u)/τ − c·u + E ),  |E| ≤ 3|τ|,

and f has no pole with τκ ∈ U.

Proof. For y ∈ ℂ let g_y(s) := Log(1 + y·e^{−s}). Then log of the quotient is Σ_{m≥0} [g_1((2m+1)τ) − g_y((2m+1)τ)] with y = e^{−2u}, provided the arguments of the logarithms stay off (−∞, 0], which the following bound shows.

*A lower bound.* Let Σ_α be the closed sector between ℝ₊ and τℝ₊; for s = s₁ + is₂ ∈ Σ_α, |s₂| ≤ s₁·tan|α| ≤ 0.051·s₁. Let y = e^{−2u} with u ∈ U (or y = 1). If Re u ≥ ½, then |y·e^{−s}| ≤ e^{−1} and |1 + ye^{−s}| ≥ 0.63. Otherwise |y| ≤ e^{0.1} and |arg y| ≤ 2.5. If |y|e^{−s₁} ≤ ½, then |1 + ye^{−s}| ≥ ½. If not, s₁ < log(2|y|) < 0.8, so |s₂| < 0.041 and the argument of ye^{−s} is at most 2.541 in modulus; a point whose argument differs from π by at least 0.6 has distance at least sin 0.6 > 0.56 from −1. So |1 + ye^{−s}| ≥ ½ on Σ_α in all cases.

*Midpoint rule.* The points (2m+1)τ are the midpoints of the segments [2mτ, (2m+2)τ]. For an analytic g and a segment of length ℓ, |∫ g − ℓ·g(midpoint)| ≤ (ℓ²/8)·∫|g″||ds|. So |Σ_m g_y((2m+1)τ) − (1/2τ)∫_{τℝ₊} g_y ds| ≤ (|τ|/4)·∫_{τℝ₊}|g_y″||ds|. Now g_y″(s) = ye^{−s}/(1 + ye^{−s})², so |g_y″| ≤ 4|y|e^{−Re s} and the integral is at most 4e^{0.1}/cos α < 4.5. By the lower bound g_y is analytic on Σ_α and O(e^{−Re s}) there, so ∫_{τℝ₊} g_y = ∫_0^∞ g_y(s) ds = −Li₂(−y) (termwise for |y| < 1, and by continuation in y on the domain of the lower bound, which is connected and avoids (−∞, −1]). Hence

  Σ_m g_y((2m+1)τ) = −Li₂(−y)/(2τ) + E_y,  |E_y| ≤ 1.2|τ|.

Subtracting the case y = e^{−2u} from y = 1 (Li₂(−1) = −π²/12): the logarithm of the quotient is [Li₂(−e^{−2u}) + π²/12]/(2τ) + E with |E| ≤ 2.4|τ|. Together with iθκ − τκ² − cτκ = (iθu − u²)/τ − cu this is the claim. At a pole of f one has 1 + ye^{−(2m+1)τ} = 0 for some m ≥ 0; the points (2m+1)τ lie in Σ_α, so the lower bound excludes it. ∎

**Two consequences.**

- *(Comparison with real scale.)* For κ ∈ ℂ let u° := |τ|(κ + ½). Then u = τκ = e^{−iα}u° − τ/2. Fix R ≥ 1 and c. If |u°| ≤ R, Re u° ≥ 0 and |Im u°| ≤ 1.2, then |u − u°| ≤ (1.01·KR + ½)|τ|, so for |τ| small (depending on K, R) u ∈ U, and since S_θ and S_θ′ are bounded on U ∩ {|u| ≤ R + 1} and |1/τ − 1/|τ|| ≤ 1.01·K:

  C^{−1}·e^{Re S_θ(u°)/|τ|} ≤ |f(κ)| ≤ C·e^{Re S_θ(u°)/|τ|},  C = C(K, R, c).  (3.1)

  So on bounded parts of the paths below the size of f is read off from Re S_θ at the real-scaled point u°, as if τ were real.
- *(Far out.)* If κ = x′ + ih with |h| ≤ 1.25/|τ| and r := |τ|x′ ≥ 5, then Re u = |τ|(x′cos α + h·sin α) ≥ ½ for |τ| small and, by the lemma, |f(κ)| ≤ exp(Re(S_θ(u)/τ) + |c|·|u| + 1). Here Re(−u²/τ) = −Re(τκ²) = −Re τ·(x′² − h²) + 2·Im τ·x′h ≤ −0.99·r²/|τ| + 1.57/|τ| + 2.5·K·r, Re(iθu/τ) = Re(iθκ) = −θh ≤ 3.93/|τ|, and the remaining terms ½[Li₂(−e^{−2u}) + π²/12]/τ are at most 0.63/|τ| in modulus. Since −0.99·r² + 6.13 ≤ −r²/3 − 10 for r ≥ 5, for |τ| small (depending on K and c)

  |f(κ)| ≤ exp(−r²/(3|τ|)).  (3.2)

## 4. The sum as three contour integrals

**Lemma P349 (the Abel–Plana form with base point −½; classical).** Let Y₁, Y₂ > 0 and let f be analytic on a neighbourhood of the half-strip Σ := {κ: Re κ ≥ −½, −Y₂ ≤ Im κ ≤ Y₁}, with sup_{−Y₂ ≤ y ≤ Y₁} |f(x + iy)| integrable in x and tending to 0 as x → ∞. Let Γ₀, Γ₊, Γ₋ be piecewise smooth paths in Σ from −½ to +∞ that are eventually horizontal, Γ₊ in {Im κ > 0} and Γ₋ in {Im κ < 0} apart from the starting point. Then

  Σ_{k≥0} f(k) = ∫_{Γ₀} f(κ) dκ + ∫_{Γ₊} f(κ)/(e^{−2πiκ} − 1) dκ + ∫_{Γ₋} f(κ)/(e^{2πiκ} − 1) dκ.

Proof. For N ≥ 0 let C₋ and C₊ be the parts of Γ₋ and Γ₊ up to Re κ = N + ½, closed by vertical segments to the point N + ½. Then C₋ followed by the reverse of C₊ is a closed curve that winds once, in the positive sense, around 0, 1, …, N and around no other integer (deform Γ₋ and Γ₊ inside the lower and the upper half of Σ to a rectangle), so (1/2i)∮ f(κ)·cot(πκ) dκ = Σ_{k≤N} f(k), the residue of cot πκ at an integer being 1/π. Use cot πκ = i + 2i/(e^{2πiκ} − 1) on C₋ and cot πκ = −i − 2i/(e^{−2πiκ} − 1) on C₊. Since C₊ is run through backwards, this gives

  Σ_{k≤N} f(k) = ½∫_{C₋} f + ½∫_{C₊} f + ∫_{C₋} f/(e^{2πiκ} − 1) + ∫_{C₊} f/(e^{−2πiκ} − 1),

with C₊ now oriented from −½ to N + ½. By Cauchy's theorem ∫_{C_±} f = ∫ f along any path in Σ from −½ to N + ½, in particular along Γ₀ cut at Re κ = N + ½ and closed vertically. On the vertical segments Re κ = N + ½ the kernels are bounded (e^{∓2πiκ} = −e^{±2πy}), so these pieces tend to 0 as N → ∞. ∎

**The paths.** For a real number η let Γ(η) be the path in the κ-plane from −½ along the vertical segment to −½ + iη/|τ| and then along the horizontal ray κ = −½ + iη/|τ| + x, x ≥ 0. In the real-scaled variable u° = |τ|(κ + ½) it is the segment from 0 to iη followed by the ray iη + r, r ≥ 0. On the vertical part κ = −½ + iy the kernels are exact:

  1/(e^{−2πiκ} − 1) = −1/(1 + e^{2πy}) for Γ₊,  1/(e^{2πiκ} − 1) = −1/(1 + e^{−2πy}) for Γ₋ (y ≤ 0),  (4.1)

both of modulus ≤ e^{−2π|y|}, and on the horizontal parts at height ±η/|τ| they are bounded by 2e^{−2πη/|τ|} for η/|τ| ≥ 1. For |τ| small, f is analytic on a neighbourhood of the half-strip Σ between the heights ±1.2/|τ|: for κ ∈ Σ with |τ|·Re κ ≤ 0.6, u = τκ has |Im u| ≤ 1.2 + 0.6·K|τ| and Re u ≥ −(½ + 1.2·K)|τ|, and for |τ|·Re κ ≥ 0.6, Re u ≥ ½; in both cases u ∈ U, where f has no pole (Lemma P348). By (3.2) the decay hypothesis holds. So Lemma P349 applies with

  Γ₀ = Γ(v°), Γ₊ = Γ(π/3), Γ₋ = Γ(−π/3),

for any 0 ≤ v° ≤ 1.2. We use θ ∈ [0, π]; then (4.1), Lemma P347 (a), (b) and (3.1) give, with v = |τ||y| and r = |τ|x:

- on the vertical part of Γ₊: |f·kernel| ≤ C·exp([(3/2)v² − θv − 2πv]/|τ|) ≤ C·e^{−4|y|}, since (3/2)v ≤ π/2 for v ≤ π/3;
- on the vertical part of Γ₋: |f·kernel| ≤ C·exp([(3/2)v² + θv − 2πv]/|τ|) ≤ C·e^{−(π/2)|y|}, since θ ≤ π;
- on the horizontal parts of Γ_±, for r ≤ 5: ρ_{±π/3}(r) ≤ ρ_{±π/3}(0) = π²/6 ∓ θπ/3, so |f·kernel| ≤ C·exp([π²/6 + θπ/3 − 2π²/3]/|τ|) ≤ C·e^{−π²/(6|τ|)}, and by (3.2) the part r ≥ 5 is smaller still.

So ∫_{Γ_±} is its vertical part up to an error O(e^{−1/|τ|}), for every θ ∈ [0, π].

## 5. The dual sum

For θ ∈ [−π, π] let Y₊(θ) be given by the formula of Lemma P347 (c) (for θ < 0 it is the conjugate of Y₊(−θ)), u₊ := ½·Log Y₊, and

  𝔖(θ, c; τ) := (π(Y₊ + 1)/(τ(Y₊ + 2)))^{1/2}·e^{−c·u₊}·e^{S_θ(u₊)/τ}  (principal root).

For τ ∈ 𝒯_K: |e^{S_θ(u₊)/τ}| = e^{σ(θ)·Re(1/τ)}·e^{−Im S_θ(u₊)·Im(1/τ)} with Re(1/τ) = (1 + O(|τ|²))/|τ| and |Im(1/τ)| ≤ 1.01·K. So |𝔖| ≍ |τ|^{−1/2}·e^{σ(θ)/|τ|}.

**Theorem 286 (proved, given Lemmas P347–P349).** Let K ≥ 0, c ∈ ℂ and θ ∈ [−π, π] be fixed, and let τ → 0 in 𝒯_K.

1. If θ_c < |θ| ≤ π, then H(θ, c; τ) → 1/(1 − 2e^{iθ}).
2. If |θ| < π, then H(θ, c; τ) = 1/(1 − 2e^{iθ}) + 𝔖(θ, c; τ)·(1 + o(1)) + o(1).
3. In particular, if |θ| < θ_c, then H(θ, c; τ) = 𝔖(θ, c; τ)·(1 + o(1)) and |H| → ∞; if |θ| = θ_c, H − 1/(1 − 2e^{iθ}) has modulus ≍ |τ|^{−1/2} and H has no limit.

Proof. By the conjugation symmetries of H, S_θ, Y₊ and 𝒯_K it suffices to take 0 ≤ θ ≤ π. Write H = ∫_{Γ₀} + ∫_{Γ₊} + ∫_{Γ₋} as in §4. By the end of §4, ∫_{Γ_±} = V_± + O(e^{−1/|τ|}) with V_± the integrals over the vertical parts.

*The endpoint limits.* For fixed κ, u = τκ → 0, and by Lemma P348 f(κ) = exp(S_θ(τκ)/τ − cτκ + E) → e^{Lκ} with L := S_θ′(0) = log 2 + iθ. With the majorants of §4, dominated convergence gives

  V₊ → A₊ := −i∫_0^∞ e^{L(−½+iy)}/(1 + e^{2πy}) dy,  V₋ → A₋ := i∫_0^∞ e^{L(−½−iy)}/(1 + e^{2πy}) dy.

For Γ₀ = Γ(v°) with 0 < v° ≤ 0.53·θ: on its vertical part, by (3.1) and Lemma P347 (a), |f(κ)| ≤ C·exp([(3/2)v² − θv]/|τ|) ≤ C·e^{−θ|y|/5}, since (3/2)v ≤ 0.8·θ. So for θ > 0 the vertical part V₀ of ∫_{Γ₀} satisfies

  V₀ → A₀ := i∫_0^∞ e^{L(−½+iy)} dy = −e^{−L/2}/L.

*The sum of the three limits.* For Re L < 0 and |Im L| < 2π, Lemma P349 for f(κ) = e^{Lκ} with Γ₀ = [−½, ∞) and Γ_± = Γ(±Y)·(the vertical segment to −½ ± iY, then the horizontal ray), in the limit Y → ∞, gives Σ_k e^{Lk} = 1/(1 − e^L) = −e^{−L/2}/L + A₊(L) + A₋(L): on the horizontal rays |e^{Lκ}·kernel| ≤ 2e^{Re L·x}·e^{(|Im L| − 2π)Y}, which tends to 0 after integration over x. The integrals A₊(L) and A₋(L) converge for Im L > −2π and Im L < 2π respectively, so both sides are analytic in L on {|Im L| < 2π} \ {0}. So the identity holds there, and at L = log 2 + iθ:

  A₀ + A₊ + A₋ = 1/(1 − 2e^{iθ}).  (5.1)

*The horizontal part of Γ₀.* Let B be the integral of f over the ray κ = −½ + iv°/|τ| + x, x ≥ 0. By (3.1), (3.2) and the concavity of ρ_{v°},

  |B| ≤ (C/|τ|)·∫_0^5 e^{ρ_{v°}(r)/|τ|} dr + e^{−1/|τ|} ≤ C′·|τ|^{−1/2}·exp(max_{r≥0} ρ_{v°}(r)/|τ|) + e^{−1/|τ|}.  (5.2)

*(1), for θ_c < θ ≤ π.* Take v° = v*(θ) (≤ θ/2 by Lemma P347 (c)). Then max ρ_{v°} = ρ_{v*}(r*) = σ(θ) < 0, so B → 0, and H = V₀ + V₊ + V₋ + o(1) → 1/(1 − 2e^{iθ}) by (5.1).

*(2), for 0 ≤ θ < π.* Now r* > 0. Put κ₊ := u₊/τ and take v° := |τ|·Im κ₊ = Im(u₊e^{iα}) = v* + O(|τ|), so that the horizontal part of Γ₀ passes through κ₊; its real-scaled image is the ray iv° + r, and the image of κ₊ is u₊° = e^{iα}(u₊ + τ/2) = u₊ + O(|τ|). For θ > 0 the vertical part gives V₀ → A₀ as before (v° ≤ 0.53·θ for |τ| small); for θ = 0 the vertical part has length O(1) in κ and is O(1), which is o(𝔖). On the horizontal part put κ = κ₊ + x, so u = u₊ + τx:

  S_θ(u)/τ = S_θ(u₊)/τ + ½·S_θ″(u₊)·τx² + O(|τ|²|x|³)  for |τx| ≤ ε₁,

with Re(S_θ″(u₊)·τ) ≤ −0.12·|τ| for |τ| small, because Re S_θ″(u₊) = ρ_{v*}″(r*) ≤ −0.13 (Lemma P347 (b)). On |x| ≤ |τ|^{−3/5} the cubic term and E and c·τx are o(1), and

  ∫_{|x| ≤ |τ|^{−3/5}} f(κ₊ + x) dx = e^{S_θ(u₊)/τ − c·u₊}·(2π/(−S_θ″(u₊)·τ))^{1/2}·(1 + o(1)) = 𝔖·(1 + o(1)),

since −S_θ″(u₊) = 2(Y₊ + 2)/(Y₊ + 1). For the rest of the ray with r ≤ 5, (3.1) at κ and at κ₊ gives |f(κ)/f(κ₊)| ≤ C·exp([ρ_{v°}(r) − ρ_{v°}(r₊°)]/|τ|), r₊° := Re u₊°. Since ρ_{v°}′(r₊°) = O(|τ|) (it vanishes at v° = v*, r = r*, and ρ is smooth in (r, v)) and ρ_{v°}″ ≤ −0.13, this is ≤ C·exp(−0.065·d²/|τ| + C·d) with d = |r − r₊°| ≥ ½|τ|^{2/5}, hence O(e^{−|τ|^{−1/6}}). The part r ≥ 5 is covered by (3.2). So B = 𝔖·(1 + o(1)), and

  H = V₀ + V₊ + V₋ + B + O(e^{−1/|τ|}) = 1/(1 − 2e^{iθ}) + o(1) + 𝔖·(1 + o(1)).

(3) follows from (2) and the size of 𝔖. ∎

Remarks.

- **Why the endpoint value is the geometric series.** The terms of H start like (2e^{iθ})^k and reach size e^{c/|τ|} before the Gaussian cuts them off. The value 1/(1 − 2e^{iθ}) appears through (5.1): the three vertical integrals are the Abel–Plana form of Σ e^{Lk}, continued in L from Re L < 0 to L = log 2 + iθ.
- **The images θ ± 2π.** The integrals over Γ_± carry the phases S_θ(u) ± 2πiu = S_{θ±2π}(u). Their paths never meet a saddle that matters: on the imaginary axis the parabola (3/2)v² − (2π ± θ)v decreases up to |v| = π/3, and on the lines Im u = ±π/3 the height decreases for every θ. So only the middle integral can produce a growing term.
- **Uniformity.** The proof gives (1) uniformly for θ in compact subsets of (θ_c, π], and (2) uniformly on compact subsets of (0, π), for c in compact sets. As θ → 0 the limit A₀ is not uniform (L → log 2 stays away from 0, but the decay rate θ/5 of the majorant tends to 0); the statement H = 𝔖(1 + o(1)) at θ = 0 is proved separately above.

## 6. The radial limit of F at the odd roots of unity

**Theorem 287 (proved, given Theorem 286, Theorem Z of v18, Lemma R3′ of v25 and Theorem 282 of v254).** Let X ≥ 1 be odd, ζ = e^{2πi/X}, a ∈ ℝ, z = e^{2πia}, θ = arg z^X ∈ (−π, π]. If θ_c < |θ| ≤ π, then

  lim_{s→0⁺} F(z; ζ·e^{−s}) = S_X(z)/(1 − 2z^X) = i·P·e^{−πia}·[ J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X) ],

with P, b and the state integrals at x = 1/X.

Proof. For x = 1/X + iε, Theorem Z (strip form) and §1 give

  F(z; q) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·H(θ, 2 − 2a; τ) + p·T·I(a/b)·H(θ, 4 − 2a; τ) ],

with τ = πi(1/x − X) ∈ 𝒯_{1/π}, τ → 0 as ε → 0⁺. By Theorem 286 (1) both values of H tend to 1/(1 − 2e^{iθ}) = 1/(1 − 2z^X); p·T → z^X; P is continuous in x; and I(u), J(u) are continuous at x = 1/X by Lemma R3′ of v25 (u = a/b and (a − 1)/b are continuous and bounded near x = 1/X). So F tends to the right-hand side, which equals S_X(z)/(1 − 2z^X) by Theorem 282. ∎

For X = 1 this says: F(z; q) → 1/(1 − 2z) as q → 1⁻, for z = e^{iθ} with |θ| > θ_c (at z = −1 the value ⅓ of v25).

**Corollary 119 (proved, given Theorem 286, and for (c) the estimates in the proof of v254 Theorem 283).** In the setting of Theorem 287 let |θ| < θ_c, s = 2πε, τ = X²s/(2(1 + iXs/2π)).

- (a) *The dual series.* 𝒲(T; p) = 𝔖(θ, 2 − 2a; τ)·(1 + o(1)), 𝒲(p²T; p)/𝒲(T; p) → 1/Y₊(θ), and |𝒲(T; p)| = (πX²ε)^{−1/2}·e^{σ(θ)/(πX²ε)}·e^{O(1)} → ∞. For θ_c < |θ| ≤ π both tend to 1/(1 − 2z^X).
- (b) *F.* F(z; ζe^{−s}) = i·P·e^{−πia}·𝔖(θ, 2 − 2a; τ)·(c_X(a) + o(1)) + O(1), where c_X(a) := −I((a−1)/b) + z^X·I(a/b)/Y₊(θ) at x = 1/X. If c_X(a) ≠ 0, then log|F(z; ζe^{−s})| = 2σ(θ)/(X²s) + ½·log(1/s) + O(1), and F has no radial limit at ζ.
- (c) For fixed 0 < a < 1 there is X₁(a) such that c_X(a) ≠ 0 for every odd X ≥ X₁(a).

Proof. (a) Theorem 286 (3) with c = 2 − 2a and c = 4 − 2a; 𝔖(θ, c + 2; τ) = e^{−2u₊}·𝔖(θ, c; τ) = 𝔖(θ, c; τ)/Y₊. Re(1/τ) = 1/(πX²ε) and Im(1/τ) = 1/(πX). (b) Insert (a) into the formula in the proof of Theorem 287; J, the integrals and P are bounded near x = 1/X, and their values at x differ from those at 1/X by o(1). Re(S_θ(u₊)/τ) = σ(θ)/(πX²ε) + O(1) = 2σ(θ)/(X²s) + O(1). (c) In the proof of v254 Theorem 283, |P·I((a−1)/b)| = |Π(a, X)|·(1 + O(1/X)) → ∞ and |P·I(a/b)| → 0 as X → ∞; and |Y₊| ≥ 1. ∎

Whether c_X(a) can vanish for some odd X and real a was not known when this was written; the checks (v254 check 3a; check 8 here) show growth at the predicted rate in every case tried. *(Added 22 Dec: it can. v258, Observation M104 (numerical, to 10⁻¹⁰; proved in v259, Corollary 121): at a = 1/X, φ·I(b) = e^{3πi(X−5)/5}·I(b + 1/b), so c_X(1/X) = 0 exactly when 5 | X.)*

## 7. Checks (`psi_star/v257/stokes.py`)

| | what | result |
|---|---|---|
| 0 | 𝒲(T; p), 𝒲(p²T; p) from their definitions against H(θ, 2 − 2a; τ), H(θ, 4 − 2a; τ) at x = 1/X + iε, X = 1, 3, 5; \|Im τ\| = \|τ\|²/(πX) | 3·10⁻²⁵ |
| 1 | Lemma P347 (c), (d) on 2001 values of θ: S′(u₊) = 0, θ/4 ≤ v* ≤ θ/2, \|Y₊\| ≥ 1, σ′ = −v*, σ(0), σ(π) | 10⁻³⁰; observed v* ≤ 0.3618·θ and v* ≤ π/3; θ_c = 0.674599479768 |
| 2 | Lemma P347 (a), (b) on grids | (a) to 10⁻²⁰; largest ρ″ = −1.33 (bound −0.13); ρ′ ≤ 0 at \|v\| = π/3 |
| 3 | Lemma P348 at 68 points of the paths, τ = 0.05, 0.02, and two complex τ | largest \|E\|/\|τ\| = 0.072 (bound 3) |
| 4 | Lemma P349 on the paths of the proof by quadrature against the sum (one real, one complex τ); identity (5.1) at θ = 0.5, 2, π | 1.5·10⁻²⁰ |
| 5 | Theorem 286, real τ = 0.04 … 0.005, c = 1.3, nine values of θ: \|H − 1/(1 − 2e^{iθ}) − 𝔖\| | for θ ≥ 0.75: 0.1 … 0.007 at τ = 0.04, halving with τ; for θ ≤ 0.3: 10⁻³·\|𝔖\| at τ = 0.005; at θ_c: 0.005 against \|𝔖\| = 16 |
| 6 | the same on the radial path to e^{2πi/3} (complex τ), c = 1.54 | the same picture; at θ_c the remainder is 0.14, 0.066, 0.041, 0.032 |
| 7 | Theorem 287: \|F(z; ζe^{−s}) − S_X/(1 − 2z^X)\| by direct summation, X = 3, 5, θ = 1, 2.2, π, X²s/2 = 0.02, 0.01, 0.005 | e.g. X = 3, θ = 1: 0.11, 0.026, 0.012; θ = π: 0.0045, 0.0022, 0.0011 |
| 8 | Corollary 119 (b): log\|F\| − 2σ/(X²s) − ½·log(1/s) at four values of s, X = 3 (θ = 0, 0.3), X = 5 (θ = 0.5) | successive differences fall to 10⁻⁴ … 5·10⁻⁴ |

At θ = 1, close to θ_c, the convergence in check 7 is slower at first because the saddle term, of size |τ|^{−1/2}e^{σ(1)/|τ|} with σ(1) = −0.049, is still visible at X²s/2 = 0.02.

## 8. Open

1. c_X(a) ≠ 0 for every odd X and real a with |arg z^X| < θ_c (Corollary 119 (b)). This is all that is missing for part 2 of Observation M102 for F itself. *(Added 22 Dec: false as stated, see v258: zeros at a = 1/X for 5 | X (Observation M104, numerical); nonvanishing proved for a in compact subsets of (0, 1) and large X (Theorem 288). What is missing for part 2 at the zeros is the next term of the expansion in Theorem 286.)*
2. The other roots e^{2πih/k} with k odd and h ≠ 1 (v254 §5, item 3): the dual series there are again of the form H, and Theorem 286 would apply once the analogue of Theorem Z at those cusps is written.
3. An error term: the proof gives o(1); the checks show O(|τ|) in the endpoint sector. Watson's lemma on the vertical parts would give the expansion in powers of τ.
