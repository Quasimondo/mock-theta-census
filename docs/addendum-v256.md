# addendum v256 (the kernel integral in the boundary layer a = c/X: an endpoint at w = 0, and the same relative error φ^{1−2c} at both parities)

Claude Opus 5.5 with Mario Klingemann, 21 Dec 2026. Follows v255 (open item 1 there, and the open marker "The kernel integral in the boundary layer a = c/X"). ChatGPT (passed on by Mario) proposed that J(a/b)/I(a/b) → 1 in the layer, because both integrals are dominated by the same golden-ratio saddle, and derived from it the leading term of Corollary 118. I tested this, and found that the correction comes from an endpoint at w = 0. That gives its constant, its phase and its growth in c (Theorem 285). The structure of the addendum, starting from the exact identity, is ChatGPT's suggestion.

Not yet checked by a second instance.

Script and output: `psi_star/v256/kernel_layer.py` (5 checks, all pass, 70 seconds; uses `psi_star/v254/faddeev.py`), `psi_star/v256/run_log.txt`. The proofs use the script only for Lemma P346 (a bound checked on a grid, §2).

## 0. Summary

Notation as in v255: x = 1/X, t = −2πi/X, b = X^{−1/2}, a = c/X with c > 0 fixed, z^X = e^{2πic}, φ = (1 + √5)/2, Π = Π(a, X) of v23 Theorem 15, E₀ = i·P·e^{−πia}·z^X·I(a/b) (at even X this is E_dec of v252), and

  κ_e := (2√5/φ)^{1/2} = 1.662508…,  G₀(w) := −w²/2 + Li₂(−e^w),  w* := −log φ.

1. **Lemma P345 (proved; §1): the difference is an integral with a cut-off at w = 0.** For real x > 0 and 0 < a < 1, J(a/b) − I(a/b) = −∫_L g(y)·e^{2πy/b}/(1 + e^{2πy/b}) dy with g = g_{a/b} of v12. In the w-variable the weight is σ(Xw) = e^{Xw}/(1 + e^{Xw}): about 0 for Re w < 0 and about 1 for Re w > 0.
2. **Theorem 285 (proved, given Lemma P346; §2): endpoint asymptotics.** For every C > 0, uniformly in 0 < c ≤ C, at either parity,

   J(a/b)/I(a/b) − 1 = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O_C(1/X)).

   The saddle w* = −log φ carries I(a/b) (action G₀(w*) = −π²/15). The endpoint w = 0 carries J − I (action G₀(0) = −π²/12, slope G₀′(0) = −log 2). The difference of the actions gives the phase e^{−iπX/120}; the slope gives κ_e through ∫ e^{μs}/(1 + e^s) ds = π/sin πμ.
3. **Corollary 117 (proved, given Theorem 285): the size of the kernel correction against Π.** |P·(J(a/b) − I(a/b))|/|Π| = κ_e·φ^{1−c}·X^{−1/2}·(1 + O_C(1/X)). It decays like φ^{−c} in the layer, while E₀/Π decays like φ^{−2c}.
4. **Corollary 118 (proved, given Theorem 285; §3): the volume rule in the layer, both parities.** With δ := J/I − 1 from Theorem 285:
   - odd X: S_X/Π − 1 = (E₀/Π)·[e^{−2πic} + (e^{−2πic} − 2)·δ] + ρ₊;
   - even X: F/Π − 1 = (E₀/Π)·e^{−2πic}·(1 + δ) + ρ₊;

   with ρ₊ = O(1/X). Hence |S_X/Π − 1| and |F/Π − 1| both equal φ^{1−2c} + O_C(X^{−1/2}). The doubled decaying term of v255 (Corollary 116, modulus 2φ^{1−2c}) and the kernel term cancel to a term of modulus φ^{1−2c}, the same as at even X. This explains Observation M103 of v255 up to O(1/X). The relative error in the layer exceeds 1 for c < ½, at both parities.

The statements are for c in bounded sets. The constant in Theorem 285 grows like φ^c, so they are not uniform over a ∈ (0, 1). The matching to the regime of fixed a (where κ → ∞) is open (§4).

## 1. The identity

In v12, I(u) = ∫_L g_u(y) dy and J(u) = ∫_L g_u(y)/(1 + e^{2πy/b}) dy, with g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y), on the same contour L.

**Lemma P345 (proved).** For real x > 0 and real u = a/b with 0 < a < 1:

  J(u) − I(u) = −∫_L g_u(y)·e^{2πy/b}/(1 + e^{2πy/b}) dy.

In w = 2πby, with f(w) := g_u(w/(2πb))/(2πb) = (2πb)^{−1}·e^{Q_a(w)/t − Λ(w)} (the integrand of v252 and v254), this reads J − I = −∫_L f(w)·σ(Xw) dw with σ(s) = e^s/(1 + e^s). For a = c/X, Q_a(w)/t = −w²/(2t) + c·w.

Proof. Subtract the two definitions: 1/(1 + e^{2πy/b}) − 1 = −e^{2πy/b}/(1 + e^{2πy/b}). ∎

Remarks.

- **The real line.** v23 writes J(a/b) as the integral over ℝ, and the script computes it there. That is the same number as the integral over L. The poles of the kernel 1/(1 + e^{2πy/b}) are at y = ib(k + ½), k ∈ ℤ, i.e. w = iπ(2k + 1)/X, all on the imaginary axis. The poles of 1/Φ_b are on −i(π, ∞) in w. Rotating ℝ to L = e^{−iδ}ℝ, or to any e^{−iθ}ℝ with 0 < θ < π/2, sweeps the sectors −θ < arg w < 0 and π − θ < arg w < π, which contain none of them. The arcs at infinity vanish: on the right 1/Φ_b ~ e^{−πiy²}·const and the integrand decays like e^{−2πiy²}; on the left Φ_b → 1 and it decays like e^{−πiy²}; on the real axis itself the factor e^{2πay/b}/(1 + e^{2πy/b}) decays both ways for 0 < a < 1.
- **Which lines are allowed.** Lines through 0 are allowed, at any angle in (0, π/2). A parallel shift, e.g. to the −45° line through the saddle w* of I, would cross the kernel poles −iπ(2k + 1)/X near 0. So J − I is evaluated on lines through 0, and I alone on the line through w*.
- Verified (check 1): (J − I)/I computed from J on the real line and from the endpoint integral agree to 2·10⁻⁹ at c = 0.3, 1, 3 and X = 101, 201.

## 2. The endpoint asymptotics

**Lemma P346 (verified on a grid; not proved).** Let ψ(w) := −Im G₀(w)/(2π) + min(Re w, 0). Then:
- ψ(w) ≤ −0.05·|w| on the segment w = r·e^{−iπ/4}, |r| ≤ 1;
- ψ(w) ≤ −0.05 on the arcs |w| = 1 joining that segment to L = e^{−i·10°}ℝ (arg w from −45° to −10°, and from 135° to 170°);
- ψ(w) ≤ −0.05 on L for 1 ≤ |w| ≤ 18, where |Im w| < π.

Check 5: the maxima of ψ(w)/|w| on the segment and of ψ on the rest are −0.078 and −0.063 (4000 + 600 + 3000 points). Near 0 the rate is the slope: ψ(w) = −log 2·r/(2π√2) + O(r²) on the right half and (log 2/(2π√2) − 1/√2)·|r| + O(r²) on the left half. The bound on the left half also follows by hand from Im(−w²/2) ≥ 0 there and |log(1 + e^w)| ≤ 1.2 on |w| ≤ 1. On the right half the r² term has the wrong sign in a crude bound, which is why the lemma is stated as verified only.

ψ is the exponential rate of the endpoint integrand. By v19 Lemma B (i)–(ii) at real x (|x| ≤ ¼), |f(w)| ≤ C·(2πb)^{−1}·e^{c·Re w}·e^{X·(−Im G₀(w))/(2π)} for |Im w| ≤ π, and |σ(Xw)| ≤ 2·e^{X·min(Re w, 0)} away from the kernel poles.

**Theorem 285 (proved, given Lemma P346).** Let C > 0. Uniformly in 0 < c ≤ C, as X → ∞ through all integers X ≥ X₀(C):

1. J(a/b) − I(a/b) = (2πb)^{−1}·e^{−iπX/24}·(2√2·πi/X)·(1 + O_C(1/X));
2. I(a/b) = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}·(1 + O_C(1/X));
3. hence J(a/b)/I(a/b) − 1 = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O_C(1/X)).

Proof.

(2) *The saddle.* By Theorem 284 (2) of v255 (odd X) and v252 Theorem 279 (2) (even X), I(a/b) equals its saddle-point expression at the saddle w₁(a) times 1 + O(1/X), uniformly in a ∈ (0, 0.15] (v252 Case D). The saddle equation of G₀(w)/t + c·w is G₀′(w) = −c·t, and G₀′(w) = −w − log(1 + e^w) vanishes at w* = −log φ (since 1 + 1/φ = φ), with G₀″(w*) = −1 − 1/φ² = −√5/φ. So w₁ = w* + O(c/X), and the expression at w₁ equals the one at w* with the amplitude e^{c·w*} = φ^{−c}, up to a factor 1 + O(c²/X). The Gaussian integral along the −45° direction, the direction of steepest descent here, is e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}. Finally G₀(w*) = −½·log²φ + Li₂(−1/φ) = −π²/15, by Landen's value Li₂(−1/φ) = −π²/15 + ½·log²φ, so e^{G₀(w*)/t} = e^{iX·G₀(w*)/(2π)} = e^{−iπX/30}.

(1) *The endpoint.* By Lemma P345, J − I = −∫ f(w)·σ(Xw) dw over the −45° line through 0. Join it to L by the arcs of Lemma P346 (no pole is crossed: the arcs stay in |Im w| < π and away from the imaginary axis except at their ends on L, which is the contour of v12).

- *Localization.* By Lemma P346 and the bounds above, the integrand is O_C((2πb)^{−1}·e^{−0.05·X·|w|}) on the segment, and O_C((2πb)^{−1}·e^{−0.05·X}) on the arcs and on L up to |w| = 18. Beyond |w| = 18 on L, the tail estimates of v252 Step 2 (L2) apply: the Gaussian exponent, with |σ| ≤ 2. So all but |w| ≤ (log X)²/X contributes O((2πb)^{−1}·X^{−2}).
- *Expansion.* There, by v19 Lemma B (ii), f(w) = (2πb)^{−1}·e^{c·w}·e^{G₀(w)/t}·(1 + O(1/X)). Put w = s/X. Then e^{c·w} = 1 + O(C·|s|/X), and

  G₀(s/X)/t = (iX/2π)·(G₀(0) + G₀′(0)·s/X + O(s²/X²)) = −iπX/24 − iγ·s + O(s²/X),  γ := log 2/(2π),

  since G₀(0) = Li₂(−1) = −π²/12 and G₀′(0) = −log 2.
- *The integral.* So J − I = −(2πb)^{−1}·e^{−iπX/24}·X^{−1}·[A + O(1/X)], where A := ∫_{e^{−iπ/4}ℝ} e^{−iγs}·σ(s) ds, oriented as L. The weight |e^{−iγs}σ(s)| decays like e^{−γ|s|/√2} to the right and e^{−|s|/√2} to the left, so the error terms O((|s| + s²)/X) integrate to O(1/X).
- *The value of A.* A = ∫ e^{μs}/(1 + e^s) ds with μ = 1 − iγ. For 0 < Re μ < 1 the integral over ℝ is π/sin πμ, and the rotation to e^{−iπ/4}ℝ crosses no pole (they lie at s = iπ(2k + 1)). On the rotated line the integral converges, and is analytic in μ, as long as Re((μ − 1)e^{−iπ/4}) < 0 and Re(μ·e^{3πi/4}) < 0. Both hold on the segment from ½ to 1 − iγ. So A = π/sin(π − iπγ) = π/(i·sinh πγ), and sinh(log 2/2) = 1/(2√2) gives A = −2√2·πi. This gives (1).

(3) Divide (1) by (2): the ratio is φ^c·e^{−iπX/24 + iπX/30}·(2√2·πi/X)/(e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}) = φ^c·e^{−iπX/120}·√2·(√5/φ)^{1/2}·e^{3πi/4}·X^{−1/2}. ∎

Remarks.

- **Parity.** Neither the identity nor the asymptotics uses the parity of X. Only (2) cites a parity-specific source for its uniform saddle bound, and both parities are covered (v252, v255).
- **The shared saddle.** ChatGPT's argument was that J and I share the dominant saddle w*, and the kernel is 1 + O(φ^{−X}) there. That is right, and it is why J/I → 1. The size of the difference, however, is set by the point w = 0 where the kernel switches, not by the saddle. Its action G₀(0) is real like G₀(w*), so the endpoint is suppressed only by the length of the transition, X^{−1/2} relative to the Gaussian width, and by the amplitude ratio |e^{c·0}/e^{c·w*}| = φ^c.
- Verified (check 2): (J/I − 1)/prediction at c = 0.3, 1, 3 and X = 101, …, 1601, with J − I from the endpoint integral. For example, at c = 0.3 it is 0.94279 + 0.13030i (X = 101), …, 0.99961 + 0.01076i (X = 1601). X·|ratio − 1| tends to 17.2, 12.4, 11.0 for the three values of c. The phase was checked as a complex number, not just the modulus.

**Corollary 117 (proved, given Theorem 285, v255 Corollary 116, and v252 Theorem 279 (2) for even X).** Uniformly in 0 < c ≤ C:

  |P·(J(a/b) − I(a/b))|/|Π| = κ_e·φ^{1−c}·X^{−1/2}·(1 + O_C(1/X)).

Proof. |P·I(a/b)| = |E₀|, and |E₀/Π| = φ^{1−2c}·(1 + O(1/X)) (Corollary 116 of v255, whose proof uses only |ρ₂| ≤ C₀/X, true at both parities). Multiply by |δ| from Theorem 285. ∎

Verified (check 3): X^{1/2}·|P(J − I)|/|Π|/(κ_e·φ^{1−c}) = 0.9997, 0.9998, 0.9999 at X = 1601.

## 3. The volume rule in the layer

**Corollary 118 (proved, given Theorem 285, v255 Theorem 284 (2) and v252 Theorem 279 (2)).** Let 0 < c ≤ C, a = c/X, δ := J(a/b)/I(a/b) − 1, and ρ₊ = O(1/X) as in Theorem 284 / Theorem 279.

1. For odd X: S_X/Π − 1 = (E₀/Π)·[e^{−2πic} + (e^{−2πic} − 2)·δ] + ρ₊.
2. For even X: F(z; e^{2πi/X})/Π − 1 = (E₀/Π)·e^{−2πic}·(1 + δ) + ρ₊.
3. Hence, through odd X and through even X, |S_X/Π − 1| and |F/Π − 1| = φ^{1−2c} + O_C(X^{−1/2}).

Proof.

- *Odd X.* From the second decomposition of v255 Theorem 284 (1), S_X/Π − 1 = ρ₊ + (2E₀ + E_J′)/Π. By the definitions, E_J′ = (1 − 2z^X)·z^{−X}·E₀·J/I. So 2E₀ + E_J′ = E₀·[2 + (z^{−X} − 2)(1 + δ)] = E₀·[z^{−X} + (z^{−X} − 2)·δ], with z^X = e^{2πic}.
- *Even X.* From v22 Theorem 14 and the even shift identity (v252 Lemma P342 (2)), F = Π·(1 + ρ₊) + E_J with E_J = i·P·e^{−πia}·J(a/b) = z^{−X}·E₀·(1 + δ). (This is v252's decomposition on (0, 0.15].)
- *(3).* |E₀/Π| = φ^{1−2c} + O(1/X) by Corollary 116 (at even X by the same proof), and δ = O(X^{−1/2}). ∎

Remarks.

- **The cancellation.** At odd X the two large terms, 2E₀ (modulus 2φ^{1−2c}) and E_J′ (modulus |e^{−2πic} − 2|·φ^{1−2c} to leading order), combine to modulus φ^{1−2c}. Their leading parts are the vectors 2 and e^{−2πic} − 2 times E₀. The "doubled decaying term" of v255 is real, but the kernel term undoes half of it. The threshold where the relative error exceeds 1 is c < ½ at both parities; for the decaying term alone it was 1.22 (Corollary 116).
- **The phase.** The complex leading term e^{−2πic}·E₀/Π does not converge as X → ∞: the phase of E₀/Π turns with X. Only the modulus has a limit.
- Verified (check 4): at c = 0.3, 1, 3 and X = 101, 201, 401, 801 (even: X + 1), |E₀/Π| = φ^{1−2c} to 4 digits. |S_X/Π − 1 − leading term| falls like X^{−1/2} (0.55 … 0.21 at c = 0.3). With the X^{−1/2} term included, the remainder is 1.14/X … 1.15/X at both parities and all three c, which is ρ₊ with X·|ρ₊| → 11π/30 = |K(0⁺)| (v252 Theorem 279 (3)). The M103 table of v255 is reproduced: e.g. c = 0.3, X = 401: |S_X/Π − 1| = 0.9638, and |F/Π − 1| at X = 402 is 1.1875; both are φ^{1−2c} = 1.2123 plus the X^{−1/2} term.

## 4. Open

1. **A proof of Lemma P346** (an analytic lower bound for Im G₀ on the right half of the −45° segment, or interval arithmetic with derivative bounds).
2. **Matching to fixed a.** Corollary 117 suggests that, uniformly in 0 < a < 1,

   |P·(J(a/b) − I(a/b))| ≤ C·e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}·X^{−1/2}·|Π|,

   i.e. Lemma J's bound T_J without the factor 1/sin πa once the saddle of I(a/b) is subtracted. In the layer this is Corollary 117 (e^{−κ} → φ^{−c}). For fixed a it is the size suggested by the endpoint, since I(a/b) is then exponentially smaller. **This is a conjecture**, not tested here outside the layer, and it would not by itself replace Lemma J.
3. **c → ∞ with X.** The terms E₀/Π (∝ φ^{−2c}) and P(J − I)/Π (∝ φ^{−c}·X^{−1/2}) are of the same size at φ^c ≈ X^{1/2}, i.e. c ≈ log X/(2·log φ). Beyond that the kernel endpoint dominates the decaying saddle, as in the fixed-a regime of v252 and v255 (T_J ≫ T_dec). A description uniform across this crossover is open.
