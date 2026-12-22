# addendum v263 (the kernel term is 1/(1 − 2z) for every a: i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + O(1/X) uniformly on [a₁, 1]; the three-term formula on the other side of z = 1; the volume rule with one bound on all of (0, 1))

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Try to attack point 3", the open ends of Theorem 12 of the z-family draft: a ≥ log 2/(2π), the side a → 1, all orders). Follows v262.

**Searched first** (rule of 22 Dec; the topic list "The z-family, roots of unity" and the keywords "trivial sector", "kernel integral", "Lemma J", "a → 1"). Related: everything listed in v262 (v18, v22, v23 Lemma J, v33, v236, v256, v257); v262 itself (Theorems 294, 295: the range 0 < a ≤ a₁ < γ, with J − I); v252 Theorem 279 and v255 Theorem 284 (the exact decompositions and the uniform bounds for ρ₁ on [0.15, 1), ρ₊ on (0, 0.15], ρ₂ on (0, 1)); v255 Corollary 116 (the size of the decaying term in the layer a = c/X). Nothing on the kernel integral for a ≥ γ beyond numerics (v262 Observation M108) and the bound of Lemma J.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v263/check_v263.py`, `run_log_check_v263.txt`, 6 checks, all pass, 4 minutes). Own code, nothing from `kernel_all_a.py` or `psi_star/v254/faddeev.py`. Faddeev's function is my `psi_star/v258/phib_indep.py`. Π, K(a) and the exact sums are those of my `check_v260.py`, `check_v262.py`; the line integrals are generalised to ℓ_θ.

Read:
- **Lemma P357**, all three parts: the derivatives along both rays; Re λ ≥ log 2 up to r_θ from d/dr(e^x cos Y) = e^x cos(Y + θ); the constants 0.088 > γ·sin θ and 4.44r against 0.37r; the left half outside the strip; the minimum of e^{−y cot θ}cos y at y = π/2 + θ.
- **Theorem 296**: the rotation from L to ℓ_θ, in either direction, sweeps no pole. The arcs are carried by the quadratic terms, so even for a < γ·tan 10° the integral on L converges, only not uniformly. U_θ is convex and contains (0, 1); μ = a − iγ ∈ U_θ ⟺ γ·tan θ < a < 1 + γ·tan θ. The sign of B_a agrees with v262 (there J − I gives +π/sin as well).
- **Theorem 297, Corollaries 130, 131**: |(1 + W)/(1 + 2W)| is bounded above and below on [0, 1]. W(1 − a′) = −1 − conj W(a′). Vol(z̄) = Vol(z) through D(conj u) = −D(u) and D(1 − u) = −D(u).

**No gap found.**

Tested:
1. **Lemma P357** at angles not used in check 1 above (5°, 15°, 40°, |w| ≤ 60, inside and outside the strip): right rate ≤ −1.0002·γ sin θ |w|, left ≤ −1.0000·η|w|, kernel constant 1.044. Then the rates **on the actual integrand** f/(1 + e^{Xw}) (my Φ_b) on ℓ₁₀, ℓ₃₀ at X = 500, 2000, for a = 2γ·tan θ, 0.5 and 1: left rate η_L, right rate γ·sin θ, up to log 4.
2. **J(a/b) is the same on ℓ₅, ℓ₂₀, ℓ₄₅** (7·10⁻¹⁵), and on the real line for a < 1. At a = 1 the real line does not work: there the integrand does not decay to the right on ℝ (J(1/b) is defined by continuity, v24), and the tilted lines are needed.
3. **Theorem 296 with the complex first correction**: X·(i·P·e^{−πia}·J − 1/(1 − 2z)) → −2πi·c₁ as a complex number (check 3 above compares moduli), for a = 0.2, 0.5, 0.9, 1 − 2/X and a = 1. The distance falls like 1/X: at a = 1 it is 4.91, 2.69, 1.39 at X = 200, 400, 800, against |2πc₁| = 18.85.
4. **Theorem 297 and Corollary 130 from the exact sums**, both parities (X = 300, …, 1201), at a = 0.12 (the piece [0.1, 0.15] of the proof of Corollary 130), 0.2, 0.5 and 0.9. X·R/Π → K(a) **as a complex number**, distance ≤ 0.0014 at X = 1200, 1201. So K(a) of v258/v262 is the limit of X·ρ₁ on [0.15, 1) as well, phase included (check 5 above has the moduli). |Y/Π − 1| is at most 1.6 times the bound of Corollary 130.
5. **Corollary 131**: W(1 − a′) = −1 − conj W(a′) and Vol(1 − a′) = Vol(a′) to 4·10⁻¹⁶ (Bloch–Wigner D computed here). At a = 1 − c/X (c = 0.7, 2, X = 200, …, 801), |E/Π| = φ^{−1−2c}·(1 + e) with |e| ≤ 5·10⁻⁴ falling like 1/X. X^{1/2}·(|Y/Π − 1| − φ^{−1−2c}) stays below 2.9, and X·|Y/Π − 1 − E/Π − τ/Π| below 4.8, falling to about 1 at X = 800.

My own slips, recorded. My first line search for I(a/b) on the −45° lines took the line of least cancellation. Near a = 1 some lines give values growing like e^{Xc}, which is numerical garbage, not a pole. The script now takes only lines whose neighbour gives the same value. At X = 1600 no such line exists near a = 1, so check 5 stops at X = 801; this is a limit of my quadrature, not of v263. With the corrected search, |E/Π| = |W|e^{−2κ} to 10⁻³ or better at a = 0.2, 0.5, 0.9 and 1 − 0.7/X. The same search was used in my checks of v260 and v262, but only at a ≤ 0.62 and a ≤ 0.1, where all lines agreed.

Script and output: `psi_star/v263/kernel_all_a.py` (6 checks, all pass, 154 seconds; state integrals from `psi_star/v254/faddeev.py`), `run_log.txt`.

## 0. Summary

Notation of v262: x = 1/X, t = −2πi/X, b = X^{−1/2}, z = e^{2πia}, γ = log 2/(2π), f(w) = (2πb)^{−1}·e^{−w²/(2t) + aXw − Λ(w)}, G₀(w) = −w²/2 + Li₂(−e^w), ψ₀(w) := −Im G₀(w)/(2π), ℓ_θ := e^{−iθ}ℝ.

**The idea.** v262 took J − I on the −45° line; its endpoint integrand decays to the right only for a < γ. For J itself the two halves change roles: J = ∫ f(w)/(1 + e^{Xw}) dw has, on the right, the factor e^{−Xw}, which turns a into a − 1 and always decays; on the left it decays exactly when a·cos θ > γ·sin θ. So J can be treated on any line ℓ_θ with tan θ < a/γ, and J − I is not needed.

1. **Lemma P357 (proved).** The bounds of Lemma P346 of v256 on every line ℓ_θ, 0 < θ ≤ 45°: ψ₀(w) ≤ −γ·sin θ·|w| on the right half; a·Re w + ψ₀(w) ≤ −(a·cos θ − γ·sin θ)·|w| on the left half; |1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)} for s ∈ ℓ_θ.
2. **Theorem 296 (proved, given Lemma P357, v16 Lemma D, v19 Lemma B).** For every 0 < a₁ ≤ 1 there are C and X₀ such that for all a₁ ≤ a ≤ 1 and real X ≥ X₀:

   **| i·P·e^{−πia}·J(a/b) − 1/(1 − 2z) | ≤ C/X.**

   With Theorem 294 of v262 the leading term of the trivial sector is now proved for every a ∈ (0, 1], uniformly up to and including z = 1 from the side a → 1.
3. **Theorem 297 (proved, given Theorem 296, v252 Theorem 279 (2), v255 Theorem 284).** Uniformly in 0.15 ≤ a < 1:
   - even X: F(z; e^{2πi/X}) = Π·(1 + ρ₁) + i·P·e^{−πia}·z^X·I(a/b) + 1/(1 − 2z) + O(1/X);
   - odd X: S_X(z) = Π·(1 + ρ₁) + i·P·e^{−πia}·z^X·I(a/b) + (1 − 2z^X)/(1 − 2z) + O(1/X);

   with |ρ₁| ≤ C₀/X and |i·P·e^{−πia}·z^X·I(a/b)| = |Π|·|W|·e^{−2κ}·(1 + O(1/X)). This is the three-term formula on the other side of z = 1. (On the side a → 0 the decaying term carries z^{−X} in place of z^X: Theorem 295.)
4. **Corollary 130 (proved): one bound on the whole circle.** There are absolute C and X₀ with

   |Y/Π − 1| ≤ C·(1/X + |W|·e^{−2κ} + X^{−1/2}·e^{−κ})  for all 0 < a < 1 and all integers X ≥ X₀,

   Y = F for even X and Y = S_X for odd X. This replaces T_J of v252 Theorem 279 (1) and v255 Theorem 284 (3), which grows like 1/sin πa at both ends, by a bounded term.
5. **Corollary 131 (proved): the layer on the other side.** For a = 1 − c/X, uniformly for 0 < c ≤ C₀: |Y/Π − 1| = φ^{−1−2c} + O(X^{−1/2}). On the side a = c/X it is φ^{1−2c} (v256): the two sides of z = 1 differ by the factor φ².

Open after this: the expansion of the kernel term to all orders (§4).

## 1. The lines ℓ_θ

G₀ is taken as in Lemma P346 of v256: the principal Li₂(−e^w) for Re w ≤ 0, the inversion form G₀(w) = −w² − π²/6 − Li₂(−e^{−w}) for Re w ≥ 0; they agree in the strip |Im w| < π. λ(w) := log(1 + e^w), so G₀′ = −w − λ.

**Lemma P357 (proved).** Let 0 < θ ≤ 45° and r_θ := (π/2 − θ)/sin θ.

1. (*Right half*, w = r·e^{−iθ}, r > 0.) Im G₀(w) ≥ ½·r²·sin 2θ + log 2·sin θ·min(r, r_θ) for r ≤ π/sin θ, and Im G₀(w) ≥ r²·sin 2θ − π²/6 ≥ 4r for r ≥ π/sin θ. Hence ψ₀(w) ≤ −γ·sin θ·|w| on the whole right half.
2. (*Left half*, w = −ρ·e^{−iθ}, ρ > 0.) Im G₀(w) ≥ ½·ρ²·sin 2θ − log 2·sin θ·ρ for ρ ≤ π/sin θ, and Im G₀(w) ≥ ½·ρ²·sin 2θ − π²/6 for all ρ. Hence for every real a with η := a·cos θ − γ·sin θ > 0: a·Re w + ψ₀(w) ≤ −η·|w| on the whole left half.
3. For s ∈ ℓ_θ: |1/(1 + e^s)| ≤ 1.075·e^{−max(Re s, 0)}.

Proof. G₀(0) = −π²/12 is real, so Im G₀(w) is the integral of Im(d G₀) along the ray.

(1) In the strip write w = x − iY with x = r·cos θ, Y = r·sin θ ∈ (0, π]. d/dr G₀ = (−w − λ)·e^{−iθ}, and −w·e^{−iθ} = −r·e^{−2iθ} has imaginary part r·sin 2θ, so Im(d/dr G₀) = r·sin 2θ + Re λ·sin θ − Im λ·cos θ. Im(1 + e^w) = −e^x·sin Y ≤ 0, so −Im λ ≥ 0. Re λ = log|1 + e^w| ≥ 0: for Y ≤ π/2 because Re(1 + e^w) = 1 + e^x·cos Y ≥ 1; for Y ≥ π/2 because x = Y·cot θ ≥ π/2 and |1 + e^w| ≥ e^x − 1 > 3.8. And for Y ≤ π/2 − θ: d/dr(e^x·cos Y) = e^x·cos(Y + θ) ≥ 0, so Re(1 + e^w) ≥ 2 and Re λ ≥ log 2. So Im(d/dr G₀) ≥ r·sin 2θ + log 2·sin θ for r ≤ r_θ and ≥ r·sin 2θ beyond; integrate. For r ≤ r_θ this gives ψ₀ ≤ −γ·sin θ·r. For r_θ ≤ r ≤ π/sin θ: r·sin 2θ/(4π) ≥ r_θ·sin 2θ/(4π) = (π/2 − θ)·cos θ/(2π) ≥ 0.088 > γ·sin θ, so ½·r²·sin 2θ/(2π) ≥ γ·sin θ·r. Outside the strip, Im(−w²) = r²·sin 2θ and |Li₂(−e^{−w})| ≤ π²/6; r²·sin 2θ = 2·cos θ·(r·sin θ)·r ≥ 2π·cos θ·r ≥ 4.44·r and π²/6 ≤ 0.37·r (r ≥ π/sin θ ≥ 4.44).

(2) In the strip, w = x + iy with x = −ρ·cos θ, y = ρ·sin θ ∈ (0, π]. d/dρ G₀ = (w + λ)·e^{−iθ}; w·e^{−iθ} = −ρ·e^{−2iθ} has imaginary part ρ·sin 2θ, and Im(λ·e^{−iθ}) = Im λ·cos θ − Re λ·sin θ ≥ −log 2·sin θ, because Im(1 + e^w) = e^x·sin y ≥ 0 and |1 + e^w| ≤ 2. Integrate. For all ρ: Im(−w²/2) = ½·ρ²·sin 2θ and |Li₂(−e^w)| ≤ π²/6 (|e^w| < 1). Now a·Re w + ψ₀(w) = −a·ρ·cos θ − Im G₀/(2π). In the strip this is ≤ −a·ρ·cos θ + γ·sin θ·ρ − ρ²·sin 2θ/(4π) ≤ −η·ρ. Outside the strip, ρ²·sin 2θ/(4π) = ρ·(ρ·sin θ)·cos θ/(2π) ≥ ρ·cos θ/2 ≥ 1.57 > π/12, so it is ≤ −a·ρ·cos θ ≤ −η·ρ.

(3) For s = r·e^{−iθ}, r > 0: 1/(1 + e^s) = e^{−s}/(1 + e^{−s}) with e^{−s} = e^{−y·cot θ}·e^{iy}, y = r·sin θ. The function e^{−y·cot θ}·cos y has its minimum at y = π/2 + θ, where it is −sin θ·e^{−(π/2 + θ)·cot θ} ≥ −e^{−3π/4}/√2 = −0.067 (increasing in absolute value with θ on (0, 45°]). So Re(1 + e^{−s}) ≥ 0.933 and |1/(1 + e^s)| ≤ 1.075·e^{−Re s}. For s = −r·e^{−iθ}, e^s = e^{−y·cot θ}·e^{iy} and the same bound gives |1/(1 + e^s)| ≤ 1.075. ∎

(Check 1: on θ = 10°, 20°, 30°, 45° and |w| ≤ 30, the largest value of ψ₀/(γ·sin θ·|w|) on the right is −1.0002, of the left rate over η|w| is −1.0000 (a = 0.05, …, 1), and the kernel constant is 1.069.)

## 2. The kernel term for every a

J(a/b) is the integral of v23 over the real line for 0 < a < 1; over L = e^{−10°i}ℝ it is the same number (v256, remark after Lemma P345) and is defined and continuous in a also at a = 1 (v24). In the variable w, by Lemma P345 of v256 and I(a/b) = ∫_L f dw:

  J(a/b) = ∫_L f(w)/(1 + e^{Xw}) dw.

**Theorem 296 (proved, given Lemma P357, v16 Lemma D and v19 Lemma B).** Let 0 < a₁ ≤ 1. There are X₀ and C, depending on a₁ only, such that for all real X ≥ X₀ and all a₁ ≤ a ≤ 1:

  | i·P·e^{−πia}·J(a/b) − 1/(1 − 2z) | ≤ C/X.

Proof. Fix θ ∈ (0, 45°] with γ·tan θ < a₁, and put η_L := a₁·cos θ − γ·sin θ > 0, η := min(η_L, γ·sin θ).

*The contour.* The integrand f(w)/(1 + e^{Xw}) has its poles on the imaginary axis (kernel: w = iπ(2k + 1)/X; 1/Φ_b: on −i(π, ∞)). Turning L to ℓ_θ sweeps sectors that contain none of them, and the arcs at infinity vanish by the bounds below, which hold on every ray between the two lines (on the right the term r²·sin 2θ′, on the left ½·ρ²·sin 2θ′ decides). So J(a/b) = ∫_{ℓ_θ} f(w)/(1 + e^{Xw}) dw.

*The bound on ℓ_θ.* As in v256 (after Lemma P346): in the strip |Im w| ≤ π, v19 Lemma B (i) at real x gives |f(w)| ≤ C′·(2πb)^{−1}·e^{aX·Re w}·e^{X·ψ₀(w)}; outside the strip v16 Lemma D gives the same bound (its bracket at real x is cos θ ≥ cos 45° > 0.383). With Lemma P357 (3):

- on the left half, |f/(1 + e^{Xw})| ≤ 1.075·C′·(2πb)^{−1}·e^{X·(a·Re w + ψ₀(w))} ≤ C″·(2πb)^{−1}·e^{−η_L·X·|w|}, by Lemma P357 (2) with a ≥ a₁ (the rate is decreasing in a for Re w < 0);
- on the right half, |f/(1 + e^{Xw})| ≤ 1.075·C′·(2πb)^{−1}·e^{X·((a − 1)·Re w + ψ₀(w))} ≤ C″·(2πb)^{−1}·e^{−γ·sin θ·X·|w|}, by Lemma P357 (1) and a ≤ 1.

So |f(w)/(1 + e^{Xw})| ≤ C″·(2πb)^{−1}·e^{−ηX|w|} on ℓ_θ, uniformly in a₁ ≤ a ≤ 1.

*Localization and expansion.* As in the proof of Theorem 294: the part |w| ≥ (log X)²/X contributes O((2πb)^{−1}·X^{−3}); for w = s/X, |s| ≤ (log X)², v19 Lemma B (ii) and G₀(s/X)/t = −iπX/24 − iγ·s + O(s²/X) give

  f(w)/(1 + e^{Xw}) dw = (2πb)^{−1}·e^{−iπX/24}·X^{−1}·e^{(a − iγ)s}/(1 + e^s)·(1 + O((1 + s²)/X)) ds,

and |e^{(a − iγ)s}/(1 + e^s)| ≤ 1.075·e^{−η|s|} on ℓ_θ (left: Re((a − iγ)s) = −(a·cos θ − γ·sin θ)|s|; right: Re((a − 1 − iγ)s) = −((1 − a)·cos θ + γ·sin θ)|s|). Hence

  J(a/b) = (2πb)^{−1}·e^{−iπX/24}·X^{−1}·(B_a + O(1/X)),  B_a := ∫_{ℓ_θ} e^{(a − iγ)s}/(1 + e^s) ds.

*The endpoint integral.* For complex μ, ∫_{ℓ_θ} e^{μs}/(1 + e^s) ds converges and is analytic on the convex set U_θ of all μ with Re(μ·e^{−iθ}) > 0 and Re((μ − 1)·e^{−iθ}) < 0. For real μ ∈ (0, 1), which lies in U_θ, the line ℝ can be turned to ℓ_θ (no pole in the swept sectors), so the integral is π/sin πμ there, and by analytic continuation on all of U_θ. μ = a − iγ lies in U_θ exactly when γ·tan θ < a < 1 + γ·tan θ. So B_a = π/sin(π(a − iγ)), and |sin(π(a − iγ))| ≥ sinh πγ = 1/(2√2).

*The prefactor.* As in Theorem 294: P·(2πb)^{−1}·e^{−iπX/24}·X^{−1} = e^{t/6}/(2√2·π), and i·e^{−πia}/(2√2·sin(π(a − iγ))) = 1/(1 − 2z) (Lemma P356 of v262). ∎

Remarks.

- **J and J − I.** On the same line both give the same endpoint value π/sin(π(a − iγ)); they differ by I(a/b), a saddle term. For a < γ·tan θ the line ℓ_θ passes the saddle of I on the side where J − I is the endpoint term, for a > γ·tan θ on the side where J is. For fixed a the saddle term is exponentially small either way; near a = 0 it is not (it is the decaying term of Theorem 295), and near a = 1 it does not occur in J at all.
- **At z = 1.** The theorem includes a = 1: i·P·e^{−iπ}·J(1/b) → −1, that is P·J(1/b) → −i. This is the kernel integral of ψ₁ (v24 Theorem 17, the Mordell integral M₁ = 2i·q^{11/60}·P·J(1/b) → 2).
- **Range.** The proof works for γ·tan θ < a < 1 + γ·tan θ; the upper end is not used.
- (Checks 2, 3: J on ℓ₂₀, on ℓ₃₅ and on the real line agree to 3·10⁻⁹. X·|i·P·e^{−πia}·J − 1/(1 − 2z)| for a = 0.06, 0.12, 0.3, 0.6, 0.9, 0.99, 1 − 3/X, 1 − 1/X, 1 and X = 100, …, 800 is bounded and at X = 800 within 5 % of 2π|c₁| = 6π/|1 − 2z|³ (v33): for example 18.74 against 18.85 at a = 1 and 0.796 against 0.797 at a = 0.6.)

## 3. The other side of z = 1, and the whole circle

**Theorem 297 (proved, given Theorem 296, v252 Theorem 279 (2) and v255 Theorem 284 (1), (2)).** Uniformly in 0.15 ≤ a < 1, for integers X ≥ X₀:

1. X even: F(z; e^{2πi/X}) = Π·(1 + ρ₁) + E + 1/(1 − 2z) + O(1/X);
2. X odd: S_X(z) = Π·(1 + ρ₁) + E + (1 − 2z^X)/(1 − 2z) + O(1/X);

where E := i·P·e^{−πia}·z^X·I(a/b) (E_dec of v252, E₀ of v255), |ρ₁| ≤ C₀/X and |E| = |Π|·|W|·e^{−2κ}·(1 + ρ₂), |ρ₂| ≤ C₀/X.

Proof. The exact decompositions are F = Π·(1 + ρ₁) + E + i·P·e^{−πia}·J(a/b) for even X (Theorem Z; v252 §3) and S_X = Π·(1 + ρ₁) + E + (1 − 2z^X)·i·P·e^{−πia}·J(a/b) for odd X (v255 Theorem 284 (1)), with the stated bounds for ρ₁ on [0.15, 1) and ρ₂ on (0, 1). Insert Theorem 296 with a₁ = 0.15; |1 − 2z^X| ≤ 3. ∎

**Corollary 130 (proved, given Theorems 295, 296, 297).** There are absolute constants C, X₀ such that for all 0 < a < 1 and all integers X ≥ X₀, with Y = F(z; e^{2πi/X}) (X even) or S_X(z) (X odd):

  |Y/Π − 1| ≤ C·(1/X + |W|·e^{−2κ} + X^{−1/2}·e^{−κ}).

Proof. |Π| = (X/2)^{1/2}·|(1 + W)/(1 + 2W)|^{1/2}·e^κ (v255), and |(1 + W)/(1 + 2W)| lies between positive constants for a ∈ [0, 1] (W is continuous there, W(1 + W) = 1/z ≠ 0, and 1 + 2W = 0 would give W² + W = −¼). So 1/|Π| ≤ C·X^{−1/2}·e^{−κ}. On (0, 0.1]: Corollary 129 of v262 (a₁ = 0.1 < γ). On [0.1, 0.15]: the exact forms F = Π·(1 + ρ₊) + i·P·e^{−πia}·J and S_X = Π·(1 + ρ₊) + 2E + (1 − 2z^X)·i·P·e^{−πia}·J with |ρ₊| ≤ C₀/X on (0, 0.15] (v252, v255), Theorem 296 with a₁ = 0.1, and |E/Π| ≤ (1 + C₀/X)·|W|e^{−2κ}. On [0.15, 1): Theorem 297. ∎

**Corollary 131 (proved, given Theorem 297 and v255 Corollary 116).** Let a = 1 − c/X. Uniformly for 0 < c ≤ C₀, as X → ∞ through the integers of either parity:

  |Y/Π − 1| = φ^{−1−2c} + O(X^{−1/2}),  and  |E/Π| = φ^{−1−2c} + O(1/X).

Proof. By Theorem 297, Y/Π − 1 = ρ₁ + E/Π + τ/Π + O(1/(X|Π|)) with |τ| ≤ 3 and 1/|Π| = O(X^{−1/2}); so it is enough to compute |E/Π| = |W|e^{−2κ}·(1 + ρ₂) at a = 1 − a′, a′ = c/X. The roots of W² + W = 1/z̄ are the conjugates of the roots for z, so W(1 − a′) = −1 − conj(W(a′)) (the conjugate of the root with negative imaginary part), and |W(1 − a′)| = |1 + W(a′)| = 1/|W(a′)| because |W(1 + W)| = 1. Vol(z̄) = Vol(z): Vol = |D(−W)| with the Bloch–Wigner function, D(conj u) = −D(u) and D(1 − u) = −D(u), so D(−W(1 − a′)) = D(1 + conj W(a′)) = −D(1 + W(a′)) = D(−W(a′)). Hence κ(1 − a′) = κ(a′) and |W|e^{−2κ} at 1 − a′ equals (|W|e^{−2κ} at a′)/|W(a′)|². At a′ = c/X the numerator is φ^{1−2c} + O(1/X) (v255 Corollary 116 with |ρ₂| ≤ C₀/X) and W(a′) = −φ + O(1/X). ∎

Remarks.

- The two sides of z = 1 are not mirror images: the growing saddle Π is the same function of |a − nearest integer| up to bounded factors, but the decaying term is larger by φ² on the side a → 0⁺ (|W| = φ there, 1/φ on the side a → 1⁻). In both layers the volume rule's leading term is off by a relative error of order one, and in both the trivial value enters at relative order X^{−1/2}: at even X, |τ/Π| = κ_e·φ^{−c}·X^{−1/2}·(1 + O(1/X)) on this side (check 6) against κ_e·φ^{1−c}·X^{−1/2} on the other (v256 Corollary 117).
- (Checks 4, 5: R := Y − Π − E − τ from the exact sums in ball arithmetic at a = 1 − c/X (c = 0.5, 1, 3), 0.9, 0.5, 0.2 and X = 200, 400, 800 and X + 1: X·|R/Π| stays below 1.8 + 22·m/|Π|, m = 1 or |1 − 2z^X|; at fixed a it is 1.155, 1.59, 1.29, which is X·|ρ₁| → |K(a)|. Check 6: |E/Π| = φ^{−1−2c}·(1 + e) with X|e| ≤ 0.25, and | |Y/Π − 1| − φ^{−1−2c} | ≤ |τ/Π| + 0.34/X on the 18 layer points.)

## 4. Open

1. **All orders.** i·P·e^{−πia}·J(a/b) ~ Σ_k c_k(z)·t^k with the coefficients of the formal series of F(z; e^{−t}) at t = 0 (v33: c₀ = 1/(1 − 2z), c₁ = −3z/(1 − 2z)³). Numerically the second term is right on all of (0, 1] (check 3; v262 Observation M108). The endpoint integral gives an expansion in powers of 1/X to every order once the expansion of log Φ_b beyond Lemma B (ii) is put in; that the coefficients are the c_k of the formal series needs an argument (for example analytic continuation in a from |z| < ½, where the series converges at q = 1). Not done. Borel summability for a ≠ ½ stays open with it.
2. ρ₊ = K(a)/X + O(1/X²) uniformly as a → 0⁺ (v262 §4 item 3), and the same for ρ₁ as a → 1⁻.
