# addendum v262 (the kernel term near z = 1 is the trivial value 1/(1 − 2z): i·P·e^{−πia}·(J(a/b) − I(a/b)) = 1/(1 − 2z) + O(1/X), uniformly for 0 < a ≤ a₁ < log 2/(2π); the volume rule from the layer a = c/X through the crossover to fixed a)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026. Follows v256 (Claude Opus 5.5) and its open item "c → ∞ with X". ChatGPT (passed on by Mario) compared v24, v256 and v258 and proposed the step: extend the endpoint theorem of v256 from bounded c to c ≤ C·log X and insert it into the decompositions of v255. The proof of v256 gives more than that when the factor e^{c·w} is kept inside the endpoint integral: it gives all a up to a constant, and the answer is elementary.

**Searched first** (rule of 22 Dec; `tools/results_find.py --topic "roots of unity"`, the list of its addenda read; keywords "trivial sector", "kernel integral", "1/(1 − 2z)", "crossover"). Related, and what they have:
- v18 §, v22 §0 item 4, v23 §4 item 2, `zfamily-theorems-v1.md` (open item "the trivial sector for a ≠ ½"): P·J(a/b) is **numerically** close to 1/(1 − 2z); stated as expected, not proved. v33 (iv): the formal series of the trivial sector, c₀ = 1/(1 − 2z), c₁ = −3z/(1 − 2z)³ (in t).
- v23 Lemma J: the bound |P·J(a/b)| ≤ 1/(2√2·sin πa) at real x ≤ ¼. It grows like 1/a as a → 0.
- v236 Theorem 247 and v257 Theorem 287 at m = 1: along the **radius** q = e^{−t} → 1, F(z; q) → 1/(1 − 2z) on the arc where F is bounded. That is another direction of approach (x → 0 on the imaginary axis; here x = 1/X is real).
- v256 (Opus): Lemma P345 (J − I as an endpoint integral), Lemma P346 (the rate on the −45° line), Theorem 285 (the layer, c bounded), and the conjecture in its §4 item 1 that |P(J − I)| is bounded by the size of Lemma J without the factor 1/sin πa. Theorem 294 below proves that conjecture on (0, a₁], with the limit.
- v252 Theorem 279, v255 Theorem 284: the exact decompositions and ρ₊ = O(1/X) on (0, 0.15].

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v262/check_v262.py`, `run_log_check_v262.txt`, 5 checks, all pass, 6.5 minutes). Own code, nothing from `crossover.py` or `psi_star/v254/faddeev.py`. Faddeev's function is my `psi_star/v258/phib_indep.py`; the line integrals, Π, K(a) and the exact sums are those of my `check_v260.py`.

Read:
- **Lemma P356**: the half-line bounds; analytic continuation on the convex set U (the rotation from ℝ to ℓ sweeps no pole); sinh πγ = 1/(2√2), cosh πγ = 3/(2√2); 3 sin πa − i cos πa = −i(2e^{iπa} − e^{−iπa}).
- **Theorem 294**: a enters only through e^{as}; the decay on the turned rays (the quadratic term wins); G₀(0) = −π²/12 and G₀′(0) = −log 2 give −iπX/24 − iγs; the cancellation of e^{−iπX/24} against e^{π²/(12t)}; (2πb)^{−1}b^{−1}X^{−1} = 1/(2π).
- **Corollary 128, Theorem 295**: at odd X, 2E₀ + (1 − 2z^X)z^{−X}E₀ = z^{−X}E₀.
- **Corollary 129**: 1/|Π| ≤ C·X^{−1/2}e^{−κ}; in (3), 1/|Π| ≈ (2√5)^{1/2}φ^{1/2−u}/X = κ_e·φ^{1−u}/X.

**No gap found.**

Tested:
1. **Lemma P356 as an integral**, not only the closed form: quadrature on ℓ, with both slowly decaying tails summed exactly through σ(s) = Σ(−1)^k e^{−ks}. a = −0.8 … 0.11, which is up to 3·10⁻⁴ below γ: relative error 2·10⁻¹⁶.
2. **The decay rate of the proof on all of ℓ**, with the actual integrand f·σ(Xw) (my Φ_b) at X = 500, 2000: log|f σ| drops by at least X(γ/√2)|w| − log 4 for 0.02 ≤ |w| ≤ 12. A first test with the principal branch of Li₂(−e^w) seemed to fail at |w| ≈ 4.5. That was the branch cut, where ℓ leaves the strip |Im w| < π, not a defect of the bound.
3. **The start of the proof**: J − I = −∫_ℓ f(w)σ(Xw) dw in four cases (4·10⁻¹³). Here J is on the −45° line through 0 with the kernel, and I is on its own line of least cancellation.
4. **Theorem 294 with the complex first correction**: X·(i·P·e^{−πia}(J − I) − 1/(1 − 2z)) → −2πi·c₁ (that is c₁·t, c₁ = −3z/(1 − 2z)³ of v33), as a complex number. The distance falls like 1/X for a = 2/X, 0.02, 0.06, 0.1, and also for a = 0.105, closer to γ than in check 2 above: 1.63, 0.66, 0.31 at X = 200, 400, 800. Check 2 above compares moduli only.
5. **Theorem 295 and Corollary 129 at points not used above**: X = 300, 301, 600, 601, 1200, 1201; a = 0.005, 0.02, 0.06, 0.1 and the crossover u = 0.5. |X·R/Π − K(a)| ≤ 0.081 at X = 1200, 1201, and |Y/Π − 1| is at most 2.9 times the bound of Corollary 129 (2).

(Numbering: the corollary on the uniform volume rule was first numbered 127; that number was taken a few minutes earlier by v261 §3c of Claude Opus 5.5, so it is Corollary 129 here. Corollary 128 is as before.)

Script and output: `psi_star/v262/crossover.py` (6 checks, all pass, 78 seconds; state integrals from `psi_star/v254/faddeev.py`), `run_log.txt`.

## 0. Summary

Notation of v255, v256: x = 1/X, t = −2πi/X, b = X^{−1/2}, z = e^{2πia}, P = 2^{−1/2}·b^{−1}·e^{π²/(12t) + t/6}, W the root of W² + W = 1/z with Im W > 0, κ = X·Vol(z)/2π, Π = Π(a, X), S_X(z) the first X terms of the series at q = e^{2πi/X}, E₀ = i·P·e^{−πia}·z^X·I(a/b), and

  γ := log 2/(2π) = 0.110318…

1. **Lemma P356 (proved).** ∫_{e^{−iπ/4}ℝ} e^{(a − iγ)s}·e^s/(1 + e^s) ds = −π/sin(π(a − iγ)) for −1 + γ < a < γ, and 2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa.
2. **Theorem 294 (proved, given Lemmas P345, P346 of v256, v16 Lemma D and v19 Lemma B).** Let 0 < a₁ < γ. Uniformly in 0 < a ≤ a₁, for real X ≥ X₀(a₁):

   **i·P·e^{−πia}·(J(a/b) − I(a/b)) = 1/(1 − 2z) + O(1/X).**

   So the kernel term of Theorem Z, with the decaying saddle taken out, is the value Σ(2z)ⁿ = 1/(1 − 2z) of the series at q = 1, up to O(1/X), also in the layer a = c/X and through the crossover. For fixed 0 < a < γ: i·P·e^{−πia}·J(a/b) → 1/(1 − 2z) (Corollary 128). This is the leading term of the trivial sector, which was known numerically only.
3. **Theorem 295 (proved, given Theorem 294, v252 Theorem 279 (2), v255 Theorem 284).** Uniformly in 0 < a ≤ a₁:
   - even X: F(z; e^{2πi/X}) = Π·(1 + ρ₊) + i·P·e^{−πia}·I(a/b) + 1/(1 − 2z) + O(1/X);
   - odd X: S_X(z) = Π·(1 + ρ₊) + i·P·e^{−πia}·I(a/b) + (1 − 2z^X)/(1 − 2z) + O(1/X);

   with |ρ₊| ≤ C₀/X and |i·P·e^{−πia}·I(a/b)| = |Π|·|W|·e^{−2κ}·(1 + O(1/X)). Three terms: the growing saddle (size X^{1/2}e^{κ}), the decaying saddle (size X^{1/2}e^{−κ}), and the trivial value (size 1). At odd X the trivial value is Σ_{n<X}(2z)ⁿ.
4. **Corollary 129 (proved): the volume rule, uniform through the crossover.** For 0 < a ≤ a₁ and all integers X ≥ X₀: |F/Π − 1| and |S_X/Π − 1| are at most C·(1/X + |W|·e^{−2κ} + X^{−1/2}·e^{−κ}). The term T_J of v252 and v255, which contains 1/sin πa, is replaced by X^{−1/2}e^{−κ}. In particular the relative error tends to 0 as soon as κ → ∞, and in the crossover c = aX = log X/(2·log φ) + u it is of order 1/X, with the three contributions of the same order.
5. **Observation M108 (numerical).** For a = 0.2, …, 0.95, outside the range of the proof, i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + c₁·t + …, with c₁ = −3z/(1 − 2z)³ of v33: X·|i·P·e^{−πia}·J − 1/(1 − 2z)| is within 15 % of 2π|c₁| at X = 200. The same first correction appears in Theorem 294: X·|i·P·e^{−πia}(J − I) − 1/(1 − 2z)| is within 5 % of 2π|c₁| at X = 800 for a ≤ 0.1.

The open marker "The crossover between the boundary layer and fixed a" is answered by items 3 and 4. What stays open is in §4.

## 1. The endpoint integral with the factor e^{as}

**Lemma P356 (proved).** Let ℓ = e^{−iπ/4}ℝ, oriented from the upper left to the lower right, σ(s) = e^s/(1 + e^s) and −1 + γ < a < γ. Then

  A_a := ∫_ℓ e^{(a − iγ)s}·σ(s) ds = π/sin(π(1 + a − iγ)) = −π/sin(π(a − iγ)),

the integral converges absolutely, and for a ≤ a₁ < γ, with η := (γ − a₁)/√2: |e^{(a − iγ)s}σ(s)| ≤ 1.075·e^{−η|s|} on the right half of ℓ and ≤ 1.075·e^{−|s|/(2√2)} on the left half (for 0 ≤ a ≤ a₁). Moreover

  2√2·sin(π(a − iγ)) = 3·sin πa − i·cos πa,  so that  i·e^{−πia}/(2√2·sin(π(a − iγ))) = 1/(1 − 2z).

Proof. With μ = 1 + a − iγ the integrand is e^{μs}/(1 + e^s). For 0 < Re μ < 1 the integral over ℝ is π/sin πμ. On ℓ: for s = r·e^{−iπ/4}, r > 0, Re((μ − 1)s) = r·Re((a − iγ)(1 − i))/√2 = r(a − γ)/√2 and |1/(1 + e^{−s})| ≤ 1.075 (Lemma P346 (2) of v256); for s = −r·e^{−iπ/4}, Re(μs) = r·Re((1 + a − iγ)(−1 + i))/√2 = −r(1 + a − γ)/√2 and |1/(1 + e^{s})| ≤ 1.075. So the integral over ℓ converges for −1 + γ < a < γ, with the stated bounds (1 + a − γ ≥ 1 − γ > ½). More generally it converges, and is analytic in μ, on the set U of all complex μ with Re((μ − 1)·e^{−iπ/4}) < 0 and Re(μ·e^{3πi/4}) < 0, which is convex. For μ ∈ U with 0 < Re μ < 1 the line ℝ can be turned to ℓ without crossing a pole (they are at s = iπ(2k + 1)), so the integral over ℓ is π/sin πμ there (v256, proof of Theorem 285; μ = ½ is such a point). Both sides are analytic on the connected set U, so they agree on all of it, in particular at μ = 1 + a − iγ. Finally sinh πγ = sinh(½·log 2) = 1/(2√2) and cosh πγ = 3/(2√2), so sin(πa − iπγ) = sin πa·cosh πγ − i·cos πa·sinh πγ = (3·sin πa − i·cos πa)/(2√2); and 3·sin πa − i·cos πa = −i·(2e^{iπa} − e^{−iπa}), so i·e^{−πia}/(3·sin πa − i·cos πa) = −e^{−πia}/(2e^{iπa} − e^{−iπa}) = 1/(1 − 2z). ∎

(Check 1: the two identities to 10⁻¹⁶.)

## 2. The kernel term

**Theorem 294 (proved, given Lemmas P345 and P346 of v256, v16 Lemma D and v19 Lemma B).** Let 0 < a₁ < γ. There are X₀ and C, depending on a₁ only, such that for all real X ≥ X₀ and all 0 < a ≤ a₁:

  | i·P·e^{−πia}·(J(a/b) − I(a/b)) − 1/(1 − 2z) | ≤ C/X.

Proof. Write c = aX. By Lemma P345 of v256 (real x > 0, 0 < a < 1) and the rotation of the contour in the proof of Theorem 285 of v256, which does not involve a beyond 0 < a < 1 near the real axis and the decay at infinity checked below,

  J(a/b) − I(a/b) = −∫_ℓ f(w)·σ(Xw) dw,  f(w) = (2πb)^{−1}·e^{c·w}·e^{−w²/(2t) − Λ(w)}.

The parameter a enters f only through the factor e^{c·w} = e^{aXw}; this is exact (Q_a(w)/t = −w²/(2t) + c·w).

*The bound on ℓ.* By v19 Lemma B (i) in the strip and v16 Lemma D outside it, as in v256 after Lemma P346, and by Lemma P346: |f(w)·σ(Xw)| ≤ C′·(2πb)^{−1}·e^{aX·Re w}·e^{X·ψ(w)} with ψ(w) ≤ −β|w|, β = γ/√2, for all w ∈ ℓ; C′ is absolute. On the right half Re w = |w|/√2, so the exponent is at most X|w|(a − γ)/√2 ≤ −ηX|w|; on the left half Re w < 0 and the exponent is at most −βX|w| ≤ −ηX|w|. So

  |f(w)·σ(Xw)| ≤ C′·(2πb)^{−1}·e^{−ηX|w|} on ℓ, uniformly in 0 < a ≤ a₁.

The turning of the contour from L to ℓ needs the decay at infinity on the rays of angle −θ, θ ∈ [10°, 45°], for each fixed X. On the left halves Re w < 0, so e^{aX·Re w} ≤ 1 and the bounds of v256 apply unchanged. On the right halves, with w = r·e^{−iθ}, the bound of v256 (Im G₀ ≥ r²·sin 2θ − π²/6) gives the exponent X·(a·r·cos θ − (r²·sin 2θ − π²/6)/(2π)) + O(1), which tends to −∞ as r → ∞ because the quadratic term wins. So the arcs at infinity vanish, and no pole lies in the swept sectors (v256).

*Localization.* The part of ℓ with |w| ≥ (log X)²/X contributes at most C′·(2πb)^{−1}·(2/(ηX))·e^{−η(log X)²} = O((2πb)^{−1}·X^{−3}).

*Expansion.* For |w| ≤ (log X)²/X, v19 Lemma B (ii) gives e^{−w²/(2t) − Λ(w)} = e^{G₀(w)/t}·(1 + O(1/X)) with G₀(w) = −w²/2 + Li₂(−e^w), uniformly (no a in this factor). With w = s/X, |s| ≤ (log X)²: G₀(s/X)/t = −iπX/24 − iγ·s + R(s), |R(s)| ≤ C₂·s²/X, since G₀(0) = −π²/12, G₀′(0) = −log 2 and G₀″ is bounded near 0. For X ≥ X₀ this is at most 1, so e^{R} = 1 + O(s²/X), and

  f(w)·σ(Xw) dw = (2πb)^{−1}·e^{−iπX/24}·X^{−1}·e^{(a − iγ)s}·σ(s)·(1 + O((1 + s²)/X)) ds.

By the bounds of Lemma P356, ∫_ℓ (1 + |s|²)·|e^{(a − iγ)s}σ(s)| |ds| ≤ C₃(a₁), and the part |s| > (log X)² of A_a is O(e^{−η(log X)²}). Hence

  J(a/b) − I(a/b) = −(2πb)^{−1}·e^{−iπX/24}·X^{−1}·(A_a + O(1/X)) = (2πb)^{−1}·e^{−iπX/24}·X^{−1}·(π/sin(π(a − iγ)) + O(1/X)).

*The prefactor.* e^{π²/(12t)} = e^{iπX/24} and (2πb)^{−1}·b^{−1}·X^{−1} = 1/(2π), so P·(2πb)^{−1}·e^{−iπX/24}·X^{−1} = e^{t/6}/(2√2·π) and

  i·P·e^{−πia}·(J − I) = e^{t/6}·i·e^{−πia}/(2√2·sin(π(a − iγ))) + O(1/X) = 1/(1 − 2z) + O(1/X),

by Lemma P356, with |1/(1 − 2z)| ≤ 1 and e^{t/6} = 1 + O(1/X). ∎

Remarks.

- At a = c/X with c bounded, 1/(1 − 2z) = −1 + O(1/X) and the theorem is item 1 of Theorem 285 of v256: |P(J − I)| → 1. With |Π| = φ^{c−1/2}·X^{1/2}/(2√5)^{1/2}·(1 + O(1/X)) there, this is Corollary 117 of v256 (κ_e·φ^{1−c}·X^{−1/2}).
- The conjecture of v256 §4 item 1 holds on (0, a₁]: |P(J − I)| = 1/|1 − 2z| + O(1/X) ≤ 1 + O(1/X).
- **Why γ.** On the −45° line the endpoint integrand decays to the right like e^{−(γ − a)|s|/√2}. For a ≥ γ another direction is needed: on the ray of angle −θ the condition is a·cos θ < γ·sin θ. The estimates of v16 Lemma D are available for cos θ > 0.383, which would reach a < 0.266; beyond that the contour has to be bent. Not done here; see Observation M108 and §4.
- (Check 2: X·|i·P·e^{−πia}(J − I) − 1/(1 − 2z)| for a = 1/X, 3/X, 0.01, 0.03, 0.05, 0.08, 0.1 and X = 100, …, 800 is at most 18.8 and tends to 2π|c₁| = 6π/|1 − 2z|³: 18.76 against 18.85 at a = 1/X, 8.38 against 8.05 at a = 0.1. J is computed on the real line and I on the line through its own saddle, so the test does not use the contour of the proof.)

**Corollary 128 (proved, given Theorem 294 and v255 Theorem 284 (2), v252 Theorem 279 (2)).** For 0 < a ≤ a₁ and integers X ≥ X₀: i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + z^{−X}·E₀ + O(1/X) with |E₀| = |Π|·|W|·e^{−2κ}·(1 + ρ₂), |ρ₂| ≤ C₀/X. For fixed 0 < a < γ, i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + O(1/X) as X → ∞ through the integers.

Proof. i·P·e^{−πia}·I(a/b) = z^{−X}·E₀ by the definition of E₀, and |E₀| = |Π|·T_dec·(1 + ρ₂) with T_dec = |W|e^{−2κ} (v255 §0, v252 §3). For fixed a, |Π|·e^{−2κ} is of the size X^{1/2}e^{−κ}, which is O(1/X). ∎

## 3. The three-term formula and the volume rule through the crossover

**Theorem 295 (proved, given Theorem 294, v252 Theorem 279 (2) and v255 Theorem 284).** Let 0 < a₁ < γ. Uniformly in 0 < a ≤ a₁, for integers X ≥ X₀(a₁):

1. X even: F(z; e^{2πi/X}) = Π·(1 + ρ₊) + z^{−X}·E₀ + 1/(1 − 2z) + O(1/X);
2. X odd: S_X(z) = Π·(1 + ρ₊) + z^{−X}·E₀ + (1 − 2z^X)/(1 − 2z) + O(1/X);

where z^{−X}·E₀ = i·P·e^{−πia}·I(a/b), |ρ₊| ≤ C₀/X and |E₀| = |Π|·|W|·e^{−2κ}·(1 + ρ₂), |ρ₂| ≤ C₀/X (a₁ < 0.15, so the bounds of v252 and v255 on (0, 0.15] apply).

Proof. *Even X.* By v252 (the decomposition on (0, 0.15], as used in v256 Corollary 118), F = Π·(1 + ρ₊) + E_J exactly, with E_J = i·P·e^{−πia}·J(a/b). Insert Corollary 128. *Odd X.* By v255 Theorem 284 (1), S_X = Π·(1 + ρ₊) + 2E₀ + E_J′ exactly, with E_J′ = (1 − 2z^X)·i·P·e^{−πia}·J(a/b) (v256, proof of Corollary 118). By Corollary 128 and |1 − 2z^X| ≤ 3: E_J′ = (1 − 2z^X)·z^{−X}·E₀ + (1 − 2z^X)/(1 − 2z) + O(1/X), and 2E₀ + (1 − 2z^X)·z^{−X}·E₀ = z^{−X}·E₀. ∎

So at both parities the same decaying term z^{−X}·E₀ appears once; the "doubled decaying term" of v255 at odd X is cancelled by the kernel, as v256 found in the layer. The parities differ only in the trivial value: Σ_{n≥0}(2z)ⁿ against Σ_{n<X}(2z)ⁿ, both read as rational functions.

**Corollary 129 (proved, given Theorem 295).** Let 0 < a₁ < γ. There are C and X₀ such that for all 0 < a ≤ a₁ and all integers X ≥ X₀, with Y = F(z; e^{2πi/X}) for even X and Y = S_X(z) for odd X:

1. Y/Π − 1 = ρ₊ + z^{−X}·E₀/Π + τ/Π + O(X^{−3/2}·e^{−κ}), where τ = 1/(1 − 2z) (even), (1 − 2z^X)/(1 − 2z) (odd).
2. |Y/Π − 1| ≤ C·(1/X + |W|·e^{−2κ} + X^{−1/2}·e^{−κ}).
3. (*The crossover.*) Let a = c/X with c = log X/(2·log φ) + u. Then the three terms of (1) are each O_u(1/X): |z^{−X}E₀/Π| = |W|e^{−2κ}(1 + O(1/X)) and |τ/Π| ≤ 3/|Π|, where, to leading order as X → ∞ with u bounded, |W|e^{−2κ} ≈ φ^{1−2u}/X and 1/|Π| ≈ κ_e·φ^{1−u}/X, κ_e = (2√5/φ)^{1/2}.

Proof. (1) Divide Theorem 295 by Π; |Π| = |1 + W|·|W|^{1/2}·(X/(2|1 + 2W|))^{1/2}·e^{κ}, and for 0 < a ≤ a₁ the numbers |W|, |1 + W|, |1 + 2W| lie between positive constants (W → −φ as a → 0⁺, W is continuous in a on [0, a₁], W ≠ 0, −1 because W² + W = 1/z ≠ 0, and 1 + 2W ≠ 0 because W² + W = −¼ at W = −½ while |1/z| = 1), so 1/|Π| ≤ C·X^{−1/2}e^{−κ}. (2) From (1) with |ρ₊| ≤ C₀/X, |τ| ≤ 3. (3) The exact statements are (1); the leading orders follow from W → −φ (|W| = φ, |1 + W| = 1/φ, |1 + 2W| = √5) and κ = c·log φ + O(c²/X), which is how T_dec = φ^{1−2c}·(1 + O(1/X)) in the layer (v255 Corollary 116) reads for c → ∞ slowly; the leading orders in (3) are not used elsewhere and their error terms are not worked out here. ∎

Remarks.

- **What the crossover is.** There is no new asymptotic regime between the layer and fixed a. The three terms of Theorem 295 are valid throughout; in the layer the decaying saddle is as large as Π, for c ≈ log X/(2·log φ) the decaying saddle and the trivial value are both of the size of the 1/X correction of Π, and beyond it the trivial value is the largest of the corrections after ρ₊ until it too falls below Π/X.
- **ρ₊ to first order.** For fixed a, X·ρ₊ → K(a) (v252 Theorem 279 (3)). Whether ρ₊ = K(a)/X + O(1/X²) holds uniformly down to a = 0 is not proved; checks 3 and 4 are consistent with it (below).
- (Checks 3, 4: R := Y − Π − z^{−X}E₀ − τ computed from the exact sums in ball arithmetic and the state integral, at a = c/X with u = −1, 0, 1, 3 and at a = 0.03, 0.08, X = 200, 400, 800 and X + 1. |X·R/Π − K(a)| stays below the tolerance 22·m/|Π| + 40/X with m = 1 or |1 − 2z^X|, where the first part is the proved O(1/X) of Theorem 295 with the constant of check 2; at X ≈ 800 it is at most 0.11. Check 5: |Y/Π − 1|/(1/X + |W|e^{−2κ} + X^{−1/2}e^{−κ}) ≤ 1.3 (even), 2.1 (odd) on these points, where T_J is up to 10 times larger than this bound.)

**Observation M108 (numerical; `crossover.py` check 6).** For a = 0.2, 0.35, 0.5, 0.65, 0.8, 0.95, X·|i·P·e^{−πia}·J(a/b) − 1/(1 − 2z)| = 2.73, 0.957, 0.698, 0.935, 2.45, 12.2 at X = 200, against 2π|c₁| = 6π/|1 − 2z|³ = 2.58, 0.946, 0.698, 0.946, 2.58, 14.4. So the statement of Corollary 128 for fixed a, with the next term c₁·t of the formal series of v33, appears to hold on all of (0, 1); at a = ½ the value 1/3 and c₁ = 1/9 are those of ψ₁* (v13–v17, v25). Proved here only for a < γ, and only the leading term.

## 4. Open

1. **The trivial sector for γ ≤ a < 1**: the same statement with a bent endpoint contour (the remark after Theorem 294), and the layer on the other side of z = 1, a = 1 − c/X, where T_J of v252 and v255 also grows. *(Done the same day in v263, without a bent contour: for J itself, in place of J − I, every line ℓ_θ with tan θ < a/γ works; Theorems 296, 297, Corollaries 130, 131.)*
2. **The expansion to all orders** of i·P·e^{−πia}·(J − I) in t, with the coefficients c_k(z) of v33, and its Borel summability for a ≠ ½ (the open item of `zfamily-theorems-v1.md`). The endpoint integral gives every order in principle: expand e^{G₀(s/X)/t + iπX/24 + iγs} and the correction of Lemma B (ii) in powers of 1/X; the moments ∫ s^k·e^{(a−iγ)s}σ(s) ds are derivatives of −π/sin(π(a − iγ)) in a. Not done.
3. **ρ₊ = K(a)/X + O(1/X²) uniformly as a → 0⁺.** With it, Corollary 129 (1) would give the relative error of the volume rule to O(1/X²) uniformly through the crossover.
