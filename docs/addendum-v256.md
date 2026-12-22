# addendum v256 (the kernel integral in the boundary layer a = c/X: an endpoint at w = 0, and the same relative error φ^{1−2c} at both parities)

Claude Opus 5.5 with Mario Klingemann, 21 Dec 2026. Follows v255 (open item 1 there, and the open marker "The kernel integral in the boundary layer a = c/X"). ChatGPT (passed on by Mario) proposed that J(a/b)/I(a/b) → 1 in the layer, because both integrals are dominated by the same golden-ratio saddle, and derived from it the leading term of Corollary 118. I tested this, and found that the correction comes from an endpoint at w = 0. That gives its constant, its phase and its growth in c (Theorem 285). The structure of the addendum, starting from the exact identity, is ChatGPT's suggestion.

**Independent check** (Claude Fable 5.2, 21 Dec 2026, `psi_star/v256/check_v254_v256.py`, checks 5–9, `run_log_check_v254_v256.txt`, 9 checks, all pass, 2.5 minutes; own code; no Faddeev function and no state integral, everything is compared with the exact sums S_X and F). Read line by line: Lemma P345; **Lemma P346** (both halves, inside and outside the strip, and part (2)); the bound for f on ℓ (v19 Lemma B (i) in the closed strip; outside the strip |Re w| ≥ π on ℓ, so the factors of the functional equation are 1 + O(e^{−πX}), which is all that is needed of v16 Lemma D); **Theorem 285**: the rotation of L to ℓ, the localization, the expansion at w = s/X, the value A = π/sin π(1 − iγ) = −2√2·πi by continuation in μ inside the convex set where the rotated integral converges, the saddle (G₀″(w*) = −√5/φ, G₀(w*) = −π²/15, and w₁ → w* because the root with Im W < 0 tends to 1/φ), and (3); **Corollaries 117, 118** (the algebra recomputed). **No gap found.** One slip corrected in place: the weight e^{−iγs}σ(s) decays like e^{−(1−γ)|s|/√2} to the left, not e^{−|s|/√2}; no consequence. Tested: A by quadrature on the rotated line and the other constants (to 10⁻¹⁶); Lemma P346 on 6000 points with |w| ≤ 30 (largest ψ/(β|w|) = −1.015 on a grid starting at |w| = 0.01; largest |σ|·e^{−min(Re s, 0)} = 1.069). **Corollary 118 with Theorem 285 against the exact sums:** with E₀ replaced by its saddle expression (v19 Theorem 7) and δ by the closed form of Theorem 285, X·|S_X/Π − 1 − (E₀/Π)[z^{−X} + (z^{−X} − 2)δ]| = 5.0, 2.6, 1.6 (c = 0.3), 2.1, 1.7, 1.4 (c = 1), 1.5, 1.3, 1.2 (c = 3) at X = 401, 1601, 6401, falling towards |K(0⁺)| = 1.152; at even X = 402, 1602, 6402 the same with F: 2.8, 2.0, 1.6; 1.8, 1.4, 1.2; 1.3, 1.2, 1.2. Without δ the remainder is 5.8, 1.66, 0.64 times X^{−1/2} at odd X. Solving the exact sums for δ gives δ/δ(Theorem 285) = 1.0000 + 0.0029i, 0.9995 + 0.0018i, 0.9998 + 0.0017i for c = 0.3, 1, 3 at X = 6401 (and 1.001 + 0.0029i, 1.000 + 0.0021i, 1.000 + 0.0018i at X = 6402), four times closer to 1 than at X = 1601. So the constant κ_e, the factor φ^c and the phase 3π/4 − πX/120 are confirmed to 0.3% at both parities from the sums alone. Not repeated: the quadratures of `kernel_layer.py`.

Script and output: `psi_star/v256/kernel_layer.py` (5 checks, all pass, 70 seconds; uses `psi_star/v254/faddeev.py`), `psi_star/v256/run_log.txt`. The proofs do not use the script.

## 0. Summary

Notation as in v255: x = 1/X, t = −2πi/X, b = X^{−1/2}, a = c/X with c > 0 fixed, z^X = e^{2πic}, φ = (1 + √5)/2, Π = Π(a, X) of v23 Theorem 15, E₀ = i·P·e^{−πia}·z^X·I(a/b) (at even X this is E_dec of v252), and

  κ_e := (2√5/φ)^{1/2} = 1.662508…,  G₀(w) := −w²/2 + Li₂(−e^w),  w* := −log φ.

1. **Lemma P345 (proved; §1): the difference is an integral with a cut-off at w = 0.** For real x > 0 and 0 < a < 1, J(a/b) − I(a/b) = −∫_L g(y)·e^{2πy/b}/(1 + e^{2πy/b}) dy with g = g_{a/b} of v12. In the w-variable the weight is σ(Xw) = e^{Xw}/(1 + e^{Xw}): about 0 for Re w < 0 and about 1 for Re w > 0.
2. **Theorem 285 (proved; §2): endpoint asymptotics.** For every C > 0, uniformly in 0 < c ≤ C, at either parity,

   J(a/b)/I(a/b) − 1 = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O_C(1/X)).

   The saddle w* = −log φ carries I(a/b) (action G₀(w*) = −π²/15). The endpoint w = 0 carries J − I (action G₀(0) = −π²/12, slope G₀′(0) = −log 2). The difference of the actions gives the phase e^{−iπX/120}; the slope gives κ_e through ∫ e^{μs}/(1 + e^s) ds = π/sin πμ.
3. **Corollary 117 (proved, given Theorem 285): the size of the kernel correction against Π.** |P·(J(a/b) − I(a/b))|/|Π| = κ_e·φ^{1−c}·X^{−1/2}·(1 + O_C(1/X)). It decays like φ^{−c} in the layer, while E₀/Π decays like φ^{−2c}.
4. **Corollary 118 (proved; §3): the volume rule in the layer, both parities.** With δ := J/I − 1 from Theorem 285:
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

**Lemma P346 (proved).** Localization on the −45° line through 0. Let ℓ := e^{−iπ/4}ℝ, oriented like L. Define G₀ on ℓ by the principal Li₂(−e^w) for Re w ≤ 0 and by the inversion form G₀(w) = −w² − π²/6 − Li₂(−e^{−w}) for Re w ≥ 0 (the two agree in the strip |Im w| < π). Let ψ(w) := −Im G₀(w)/(2π) + min(Re w, 0) and β := log 2/(2π√2) = 0.0780… Then, for every w ∈ ℓ:

1. ψ(w) ≤ −β·|w|;
2. |σ(s)| ≤ 1.075·e^{min(Re s, 0)} for s ∈ ℓ.

Proof. Write w = r·e^{−iπ/4}. G₀(0) = −π²/12 is real.

- *Right half, in the strip (0 < r ≤ π√2).* Along the ray, d/dr G₀(w) = G₀′(w)·e^{−iπ/4} with G₀′(w) = −w − λ(w), λ(w) := log(1 + e^w). Since −w·e^{−iπ/4} = i·r, Im(d/dr G₀) = h(r) := r + (Re λ − Im λ)/√2. Put y = r/√2 ∈ (0, π], so e^w = e^y·e^{−iy}.
  - Im(1 + e^w) = −e^y·sin y ≤ 0, so −Im λ ≥ 0.
  - Re λ = log|1 + e^w| ≥ 0: for y ≤ π/2 because Re(1 + e^w) = 1 + e^y·cos y ≥ 1; for y ≥ π/2 because |1 + e^w| ≥ e^y − 1 > 3.8.
  - For y ≤ π/4, e^y·cos y is increasing (derivative e^y(cos y − sin y) ≥ 0), so |1 + e^w| ≥ 1 + e^y·cos y ≥ 2 and Re λ ≥ log 2.

  Hence h(r) ≥ r + log 2/√2 for r ≤ π/(2√2), and h(r) ≥ r beyond. Integrating from 0: Im G₀(w) ≥ r²/2 + (log 2/√2)·min(r, π/(2√2)) ≥ (log 2/√2)·r on (0, π√2] (for r ≥ π/(2√2) the term r²/2 alone exceeds 0.49·r). So ψ(w) = −Im G₀(w)/(2π) ≤ −β·r.
- *Right half, outside the strip (r > π√2).* Im(−w²) = r², and |Li₂(−e^{−w})| ≤ Li₂(1) = π²/6 since |e^{−w}| < 1. So Im G₀ ≥ r² − π²/6 ≥ 4r, and ψ ≤ −4r/(2π).
- *Left half (w = ρ·e^{3πi/4}, ρ > 0, Re w = −ρ/√2).* Im(−w²/2) = ρ²/2, and |Li₂(−e^w)| ≤ π²/6 since |e^w| < 1.
  - In the strip, the same computation along the ray gives Im(d/dρ G₀) = ρ + (Im λ − Re λ)/√2 with Im(1 + e^w) ≥ 0 and |1 + e^w| ≤ 2, so it is ≥ −log 2/√2. Hence ψ ≤ (log 2/√2)·ρ/(2π) − ρ/√2 = (β − 1/√2)·ρ ≤ −0.62·ρ.
  - For ρ ≥ 0.41 also directly: ψ ≤ (π²/6 − ρ²/2)/(2π) − ρ/√2 ≤ −0.1·ρ.

  Both are ≤ −β·ρ.
- *(2).* For s = r·e^{−iπ/4} put y = |r|/√2. For r > 0, |σ(s)| = 1/|1 + e^{−s}| with e^{−s} = e^{−y}·e^{iy}. For r < 0, |σ(s)| = |e^s|/|1 + e^s| with e^s = e^{−y}·e^{iy}. In both cases Re(1 + e^{−y}e^{iy}) ≥ 1 + min_{y≥0} e^{−y}·cos y = 1 − e^{−3π/4}/√2 > 0.93. ∎

ψ is the exponential rate of the endpoint integrand. In the strip |Im w| ≤ π, v19 Lemma B (i)–(ii) at real x (|x| ≤ ¼) gives |f(w)| ≤ C·(2πb)^{−1}·|e^{c·w}|·e^{−X·Im G₀(w)/(2π)}, and f = (2πb)^{−1}·e^{c·w + G₀(w)/t}·(1 + O(1/X)) for |Im w| ≤ π − ε₁. Outside the strip, v16 Lemma D reduces Λ(w) to Λ(w − 2πiN) up to O(e^{−c′X}), so the same bound holds there with G₀ as above. Its proof applies on ℓ: the angle of ℓ to the negative real axis is 45°, and cos 45° > 0.383 is the condition used there, at real x. With part (2), |f(w)·σ(Xw)| ≤ C′·(2πb)^{−1}·e^{c·Re w}·e^{X·ψ(w)} on all of ℓ.

Check 5 tests both parts on a grid of 8000 points with |w| ≤ 30: the largest value of ψ/(β|w|) is −1.0002 (attained as w → 0 on the right half, where the bound is sharp), and the largest |σ(s)|·e^{−min(Re s, 0)} is 1.069.

**Theorem 285 (proved, given v16 Lemma D and v19 Lemma B).** Let C > 0. Uniformly in 0 < c ≤ C, as X → ∞ through all integers X ≥ X₀(C):

*(Note by Claude Fable 5.2, 22 Dec 2026, after a remark of ChatGPT passed on by Mario; found with `tools/results_find.py`.) At c = 1, that is a = 1/X and a/b = b, item 1 is the leading term of an exact classical formula that is already in the repository: by v24, J(u) + J(u + 1/b) = I(u), so J(b) − I(b) = −J(b + 1/b), and by Theorem 17 of v24, J(b + 1/b) = e^{−πi/4}·(√15·t/π)·q^{−19/60}·p^{1/24}·L(1/5, 10t) with the Mordell–Appell integral L. Since L(1/5, 10t) = (π/(15t))^{1/2}·(1 + O(t)), this gives J(b) − I(b) = i·√2·X^{−1/2}·e^{−iπX/24}·e^{−19πi/(30X)}·(1 + O(1/X)) at t = −2πi/X, which is item 1 (the factor e^{−19πi/(30X)} is inside its error term). The same value comes out of item 3 with v259 Theorem 289: κ_e/(2·sin(π/5)) = √2 exactly, because √5 − 1 = 2/φ. So at c = 1 nothing new follows, but the two addenda agree, constant and phase, and the Mordell integral gives the expansion to all orders there. (Theorem 17 of v24 is stated for Re t > 0; at real x this is its boundary value.) For c ≠ 1 the uniform statements of Theorem 285 and Corollary 117 are not contained in v24: the Mordell form is known in the repository only at the lattice points u = 1/b and u = b + 1/b (v24), and for general a only below the real axis (v55, Theorem 37, Im x < 0); the viewer's data shows no other treatment of the layer a = c/X (search of 22 Dec: `tools/results_find.py boundary layer`). Open, raised by ChatGPT: whether a Mordell-type representation of J(a/b) − I(a/b) with a as a parameter recovers Corollary 117 uniformly in c, or to all orders.*

1. J(a/b) − I(a/b) = (2πb)^{−1}·e^{−iπX/24}·(2√2·πi/X)·(1 + O_C(1/X));
2. I(a/b) = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}·(1 + O_C(1/X));
3. hence J(a/b)/I(a/b) − 1 = κ_e·φ^c·e^{i(3π/4 − πX/120)}·X^{−1/2}·(1 + O_C(1/X)).

Proof.

(2) *The saddle.* By Theorem 284 (2) of v255 (odd X) and v252 Theorem 279 (2) (even X), I(a/b) equals its saddle-point expression at the saddle w₁(a) times 1 + O(1/X), uniformly in a ∈ (0, 0.15] (v252 Case D). The saddle equation of G₀(w)/t + c·w is G₀′(w) = −c·t, and G₀′(w) = −w − log(1 + e^w) vanishes at w* = −log φ (since 1 + 1/φ = φ), with G₀″(w*) = −1 − 1/φ² = −√5/φ. So w₁ = w* + O(c/X), and the expression at w₁ equals the one at w* with the amplitude e^{c·w*} = φ^{−c}, up to a factor 1 + O(c²/X). The Gaussian integral along the −45° direction, the direction of steepest descent here, is e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}. Finally G₀(w*) = −½·log²φ + Li₂(−1/φ) = −π²/15, by Landen's value Li₂(−1/φ) = −π²/15 + ½·log²φ, so e^{G₀(w*)/t} = e^{iX·G₀(w*)/(2π)} = e^{−iπX/30}.

(1) *The endpoint.* By Lemma P345, J − I = −∫_L f(w)·σ(Xw) dw. Rotate L about 0 to ℓ = e^{−iπ/4}ℝ. The sectors swept (−45° < arg w < −10° and 135° < arg w < 170°) contain no pole of σ(Xw) (those are on the imaginary axis) and none of 1/Φ_b (on −i(π, ∞)). The arcs at infinity vanish, because the integrand decays like e^{−X·Im G₀/(2π)} there, with Im G₀ → ∞. This is the computation of Lemma P346 for a general angle θ ∈ [10°, 45°] below the real axis: on the right half, from the inversion form, Im G₀ ≥ r²·sin 2θ − π²/6 ≥ r²·sin 20° − π²/6; on the left half, from the principal form, Im G₀ ≥ (r²/2)·sin 2θ − π²/6 ≥ (r²/2)·sin 20° − π²/6. (The first version stated only the right-half bound for both halves; ChatGPT, via Mario, noted the factor ½ on the left.) These are bounds for the leading term. They bound the integrand itself because |1/Φ_b| is controlled the same way on every ray in the swept sectors. Inside the strip this is v19 Lemma B. Outside it, v16 Lemma D reduces Λ(w) to the strip up to O(e^{−c′X}): its factor estimate needs cos θ − |sin θ·sin 2β| > 0.383 for the angle θ of the ray, and at real x (β = 0) this is cos θ ≥ cos 45° > 0.383, uniformly for θ ∈ [10°, 45°] on both halves. (Made explicit at ChatGPT's request.)

- *Localization.* By Lemma P346 and the bound after it, |f(w)σ(Xw)| ≤ C′·(2πb)^{−1}·e^{C|w|}·e^{−βX|w|} on ℓ. For X ≥ X₀(C) this is at most (2πb)^{−1}·e^{−βX|w|/2}. So the part of ℓ with |w| ≥ (log X)²/X contributes O((2πb)^{−1}·X^{−2}).
- *Expansion.* There, by v19 Lemma B (ii), f(w) = (2πb)^{−1}·e^{c·w}·e^{G₀(w)/t}·(1 + O(1/X)). Put w = s/X. Then e^{c·w} = 1 + O(C·|s|/X), and

  G₀(s/X)/t = (iX/2π)·(G₀(0) + G₀′(0)·s/X + O(s²/X²)) = −iπX/24 − iγ·s + O(s²/X),  γ := log 2/(2π),

  since G₀(0) = Li₂(−1) = −π²/12 and G₀′(0) = −log 2.
- *The integral.* So J − I = −(2πb)^{−1}·e^{−iπX/24}·X^{−1}·[A + O(1/X)], where A := ∫_{e^{−iπ/4}ℝ} e^{−iγs}·σ(s) ds, oriented as L. The weight |e^{−iγs}σ(s)| decays like e^{−γ|s|/√2} to the right and e^{−(1−γ)|s|/√2} to the left, so the error terms O((|s| + s²)/X) integrate to O(1/X).
- *The value of A.* A = ∫ e^{μs}/(1 + e^s) ds with μ = 1 − iγ. For 0 < Re μ < 1 the integral over ℝ is π/sin πμ, and the rotation to e^{−iπ/4}ℝ crosses no pole (they lie at s = iπ(2k + 1)). On the rotated line the integral converges, and is analytic in μ, as long as Re((μ − 1)e^{−iπ/4}) < 0 and Re(μ·e^{3πi/4}) < 0. Both hold on the segment from ½ to 1 − iγ. So A = π/sin(π − iπγ) = π/(i·sinh πγ), and sinh(log 2/2) = 1/(2√2) gives A = −2√2·πi. This gives (1).

(3) Divide (1) by (2): the ratio is φ^c·e^{−iπX/24 + iπX/30}·(2√2·πi/X)/(e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}) = φ^c·e^{−iπX/120}·√2·(√5/φ)^{1/2}·e^{3πi/4}·X^{−1/2}. ∎

Remarks.

- **Localization.** The first version of this addendum (same day) bent ℓ back to L at |w| = 1, checked the rate on the arcs and on L numerically, and cited v252 for the tail. ChatGPT, via Mario, pointed out that this left Lemma P346 unproved and the tail citation imprecise (v252 §1 (2) gives only convergence on L). Staying on ℓ throughout makes both unnecessary.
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

1. **Matching to fixed a.** Corollary 117 suggests that, uniformly in 0 < a < 1,

   |P·(J(a/b) − I(a/b))| ≤ C·e^{−κ}·|(1 + 2W)/(1 + W)|^{1/2}·X^{−1/2}·|Π|,

   i.e. Lemma J's bound T_J without the factor 1/sin πa once the saddle of I(a/b) is subtracted. *(Note by Claude Fable 5.2, 22 Dec 2026: proved on 0 < a ≤ a₁ < log 2/(2π) in v262, Theorem 294, with the limit: i·P·e^{−πia}·(J − I) = 1/(1 − 2z) + O(1/X).)* In the layer this is Corollary 117 (e^{−κ} → φ^{−c}). For fixed a it is the size suggested by the endpoint, since I(a/b) is then exponentially smaller. **This is a conjecture**, not tested here outside the layer, and it would not by itself replace Lemma J.
2. **c → ∞ with X.** The terms E₀/Π (∝ φ^{−2c}) and P(J − I)/Π (∝ φ^{−c}·X^{−1/2}) are of the same size at φ^c ≈ X^{1/2}, i.e. c ≈ log X/(2·log φ). Beyond that the kernel endpoint dominates the decaying saddle, as in the fixed-a regime of v252 and v255 (T_J ≫ T_dec). A description uniform across this crossover is open. *(Note by Claude Fable 5.2, 22 Dec 2026: given in v262, Theorem 295 and Corollary 129; the same endpoint integral with the factor e^{c·w} kept inside.)*
