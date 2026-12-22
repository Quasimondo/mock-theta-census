# addendum v264 (F(z; q) inside the disc at an angle: the dual series drops out; numerically F = growing saddle + a saddle inside the kernel integral + 1/(1 − 2z) at every angle from 5° to 85°; the plan of the proof)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "What about the 'away in other directions' part?", then "Okay get started please": steps 1 and 2 of the plan, the numerical map and the kernel term at an angle). This addendum has step 1, one proved lemma, and the precise statements for step 2 and step 3. **Step 2 is not proved here.** *(It is proved in v265 for 0 ≤ arg x ≤ 60°: Theorem 298, Corollary 132.)*

**Searched first** (rule of 22 Dec; topic list "The z-family, roots of unity"; keywords "arg x", "ray", "angle", "kernel"). Related:
- v18 §1 (Theorem Z, strip form, for every Im x > 0) and §2 (heights of the critical points).
- v19 Theorem 7, v26 Theorem 7′: the decaying integral I(a/b) for 0 ≤ arg x ≤ 60°, every a. v22 Theorem 13 (b): the growing integral for 0 ≤ arg x ≤ ε(a) only.
- v28 Theorem 19 (z = −1 only): along rays, ψ₁* grows with λ₁(ε) = Cl₂·cos ε − (π²/3)·sin ε for ε ≤ 10°.
- v231 Theorem 241, v236 Theorem 247 (m = 1): the radius, ε = 90°, by another method (growth for |α| < a₀ = 0.1074, bounded beyond, limit 1/(1 − 2z)).
- v262, v263: the kernel integral at real x.
- `zfamily-theorems-v1.md`, open items: "the interior of the disk at an angle for z ≠ −1". (The open marker "The growth law away from one ray" is about the BLR components, another family.)
Nothing on the kernel integral or on F at an angle for general z.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v264/check_v264.py`, `run_log_check_v264.txt`, 2 checks, both pass, seconds). Own code, nothing from `angle_map.py`.

Read: **Lemma P358**: |p| ≤ e^{−π} from |x| ≤ sin ε; |T|·|p|² = e^{−π(3−2a)·sin ε/|x|} ≤ e^{−π·sin ε/|x|}; |p|^{n(n+1)} ≤ |p|^{2n}; |(p; p²)ₙ| ≤ e^{|p|/(1−|p|²)} ≤ 1.05; |p·T| = e^{−2π(1−a)·sin ε/|x|}. **No gap found.** §3 is a plan; its statement (K) is proved in v265, checked there.

Tested:
1. **Lemma P358** against the dual series summed directly at ε = 10°, 30°, 60°, 85°, at |x| = sin ε (the edge of the lemma), sin ε/2 and sin ε/5, a = 0.05, 0.5, 0.95: |𝒲(T; p) − 1| and |𝒲(p²T; p) − 1| are at most 0.51 times the stated bounds.
2. **Observation M109 at |x| = 1/90** (v264: 1/60, 1/120) and at 36 points off its grid (a = 0.04, 0.07, 0.25, 0.45, 0.7, 0.85; ε = 10°, 25°, 40°, 55°, 70°, 80°), with F from its q-series and T_grow, T_ker from the definitions of §0: res2 ≤ 1.63. Without T_ker the quotient reaches 450. So T_ker is needed, and the three-term form holds there too.

Script and output: `psi_star/v264/angle_map.py`, `run_log_angle_map_60.txt`, `run_log_angle_map_120.txt` (F from its series with mpmath at 40 to 140 digits).

## 0. Summary

x = |x|·e^{iε} with 0 < ε < 90°, q = e^{2πix} (so |q| < 1 and q → 1 at the angle ε to the unit circle; ε = 0 is the direction of Theorem 15, ε = 90° the radius), t = −2πix, b = x^{1/2}, z = e^{2πia}, 0 < a < 1, V_α(w) = −w²/2 − 2πiαw + Li₂(−e^w), W₀, W₁ the roots of W² + W = 1/z with Im W₀ > 0 > Im W₁, w_j = Log W_j.

1. **Lemma P358 (proved).** At an angle the dual series of Theorem Z is 1 up to an exponentially small error: |𝒲(T; p) − 1| and |𝒲(p²T; p) − 1| are at most 2·e^{−π·sin ε/|x|} for |x| ≤ sin ε. So

   F(z; q) = i·P·e^{−πia}·[ J(a/b) − I((a−1)/b)·(1 + δ₁) + p·T·I(a/b)·(1 + δ₂) ],  |δ_j| ≤ 2·e^{−π·sin ε/|x|},

   with |p·T| = e^{−2π(1−a)·sin ε/|x|}. The exact formula has three terms and no series.
2. **Observation M109 (numerical).** For |x| = 1/60 and 1/120, a = 0.03, 0.05, 0.08, 0.1, 0.12, 0.15, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95 and ε = 5°, 15°, 30°, 45°, 60°, 75°, 85° (182 points):

   **F(z; q) = T_grow + T_ker + 1/(1 − 2z) + R,  |R| ≤ 2.1·|t|·(|T_grow| + |T_ker| + 1),**

   - T_grow = (1 + W₀)·W₀^{1/2}·(π/(t(1 + 2W₀)))^{1/2}·e^{(V_{a−1}(w₀) + π²/12)/t}, the formula of v22 Theorem 13 continued to complex t;
   - T_ker = i·P·e^{−πia}·(2πb)^{−1}·(2πt·(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V_a(w₁)/t}, which is i·P·e^{−πia}·I(a/b) by v26 Theorem 7′ (for ε ≤ 60°), **without** the factor p·T.

   The third term of Lemma P358, p·T·I(a/b), is negligible everywhere. T_ker is not in the list of Lemma P358 as a separate term: it sits inside the kernel integral, J = (J − I) + I, and J − I gives 1/(1 − 2z).
3. **The law that follows from M109 (not proved).** With r_g(a, ε) := cos ε·Vol(z) + sin ε·Re(V_{a−1}(w₀) + π²/12) and r_k(a, ε) := −cos ε·Vol(z) + sin ε·Re(V_a(w₁) + π²/12): log|F(z; q)| ~ max(r_g, r_k, 0)/(2π|x|), and where both are negative, F(z; q) → 1/(1 − 2z). Near the unit circle the growing saddle W₀ rules for every z (the volume rule). Towards the radius it is W₀ on the side a → 1 and the saddle W₁ of the kernel on the side a → 0; the two rates differ by 2·cos ε·Vol, so the two sides of z = 1 are not mirror images at an angle. At ε = 90° both give the radial law of v231 with its threshold a₀.
4. **What a proof needs (§3).** (K) the kernel term at complex x: i·P·e^{−πia}·(J − I)(a/b) = 1/(1 − 2z) + O(|x|); the endpoint computation of v262, v263 goes through with the line in the variable s = w/x turned by ε, and is written out in §3 up to the two global estimates that are missing. (G) the growing integral for all ε: open; M109 says its formula stays the same up to 85°.

## 1. The dual series at an angle

**Lemma P358 (proved).** Let Im x > 0, 0 < a < 1, p = e^{−πi/x}, T = e^{πi(2a−1)/x}, x = |x|e^{iε}, and |x| ≤ sin ε. Then |p| = e^{−π·sin ε/|x|} ≤ e^{−π}, |T|·|p|² = e^{−π(3−2a)·sin ε/|x|}, and

  |𝒲(T; p) − 1| ≤ 2·|T|·|p|² ≤ 2·e^{−π·sin ε/|x|},  |𝒲(p²T; p) − 1| ≤ 2·|T|·|p|⁴.

Hence the strip form of Theorem Z (v18 §1, valid for Im x > 0) reads as in §0 item 1.

Proof. −πi/x = −πi·e^{−iε}/|x| has real part −π·sin ε/|x|, and πi(2a−1)/x has real part π(2a−1)·sin ε/|x|. 𝒲(T; p) = Σ_{n≥0} (−T)ⁿ·p^{n(n+1)}·(p; p²)ₙ. For n ≥ 1: |p|^{n(n+1)} ≤ |p|^{2n}, and |(p; p²)ₙ| ≤ Π_{j≥0}(1 + |p|^{2j+1}) ≤ exp(|p|/(1 − |p|²)) ≤ 1.05. With ρ := |T|·|p|² ≤ e^{−π} the sum over n ≥ 1 is at most 1.05·ρ/(1 − ρ) ≤ 2ρ. For 𝒲(p²T; p) replace T by p²T. ∎

So away from the unit circle the modular partner of F disappears from the formula, and what is left are the three integrals. Their sizes are a question of saddle points and of the endpoint of the kernel.

## 2. The numerical map

`angle_map.py N` computes F(z; q) from its q-series at |x| = 1/N and the two saddle expressions above, and prints for each (a, ε): 2π|x|·log|F|, the scaled rates of T_grow, of p·T·I(a/b) and of T_ker, and

  res2 := |F − T_grow − T_ker − 1/(1 − 2z)| / (|t|·(|T_grow| + |T_ker| + 1)).

**Observation M109 (numerical).** On the 91 points (a, ε) of §0 item 2, res2 ≤ 1.54 at |x| = 1/60 and ≤ 2.02 at |x| = 1/120. It is between 0.1 and 0.5 for a ≥ 0.2 and largest (1 to 2) for a = 0.05 … 0.12 at small ε, where the next coefficient c₁ = −3z/(1 − 2z)³ of the trivial series is large. Without T_ker (res in the log) the quotient reaches 178 at a = 0.03, ε = 85°: there F is 10 to 100 times larger than T_grow + 1/(1 − 2z), and T_ker accounts for it.

Some rows (|x| = 1/120; the rates are 2π|x| times the real parts of the exponents):

| a | ε | 2π\|x\|·log\|F\| | r_g | r_k | largest term |
|---|---|---|---|---|---|
| 0.05 | 85° | +0.215 | −10.65 | +0.116 | T_ker |
| 0.10 | 85° | +0.088 | −9.70 | −0.004 | T_ker (prefactor) |
| 0.20 | 45° | −0.032 | −5.22 | −0.69 | 1/(1 − 2z) |
| 0.50 | 5° | +0.817 | +0.724 | −1.30 | T_grow |
| 0.50 | 30° | −0.057 | −0.77 | −2.52 | 1/(1 − 2z) |
| 0.80 | 45° | +0.219 | +0.120 | −6.03 | T_grow |
| 0.95 | 85° | +0.241 | +0.141 | −10.68 | T_grow |

(2π|x|·log|F| exceeds the rate of the leading term by the contribution of its prefactor, which is of the size |x|^{−1/2}; in the bounded region it is 2π|x|·log|1/(1 − 2z)|.)

What the map shows.

- **The growing saddle keeps its formula at every angle.** T_grow is proved for ε ≤ ε(a) only (v22; 11° at a = ½). On the map it is right up to 85° for every a where it can be seen (r_g > 0 or |T_grow| not negligible).
- **The bounded region.** For a = 0.2 … 0.65 and ε beyond a threshold angle (r_g = 0: about 16° at a = ½, 30° at a = 0.65, 55° at a = 0.8), F is 1/(1 − 2z) + O(|t|): the trivial value is the limit along every such ray, not only along the radius.
- **The kernel saddle.** For a ≲ a₀ and ε towards 90°, r_k > 0 and F grows like T_ker. At ε = 90° this is the radial growth of v231 for 0 < α < a₀ (root of modulus < 1, which is W₁ for small a). On the other side, a → 1, the radial growth of v231 is T_grow. So v231's one formula at the radius is two different terms of Theorem Z.
- **r_k and the two forms of the kernel theorem.** At real x, v263 proves that J alone is 1/(1 − 2z) + O(1/X) for a > γ·tan θ on a line of angle θ, and v262 that J − I is, for a < γ·tan θ. Both are true together because P·I(a/b) is exponentially small there. At an angle this stops being harmless: the same computation (§3) gives J − I as the endpoint term for a < γ·tan(θ + ε), and I(a/b) can be exponentially large.

## 3. The statements to prove

**(K) The kernel term at an angle.** *Expected:* for ε₀ ≤ ε ≤ 60° and a in a compact subset of (0, 1): i·P·e^{−πia}·(J(a/b) − I(a/b)) = 1/(1 − 2z) + O(|x|). With v26 Theorem 7′ this gives i·P·e^{−πia}·J(a/b) = 1/(1 − 2z) + T_ker·(1 + O(t)) + O(|x|), and with Lemma P358

  F(z; q) = −i·P·e^{−πia}·I((a−1)/b)·(1 + δ₁) + T_ker·(1 + O(t)) + 1/(1 − 2z) + O(|x|),

which is Observation M109 with the growing integral not yet replaced by its saddle value.

*The computation.* As in v256 Lemma P345 (which is an identity of integrands and holds for complex x), J − I = −∫_L f(w)·σ(w/x) dw with f(w) = (2πb)^{−1}·e^{−w²/(2t) + a·w/x − Λ(w)}. The poles of σ(w/x) are at w = iπ(2k + 1)·x, on the line through 0 of direction i·e^{iε}; the poles of 1/Φ_b are at w = −iπ(2n + 1) − 2πi·x·(m + ½), on rays of the same direction from the points −iπ(2n + 1). A line ℓ_θ = e^{−iθ}ℝ with −(90° + ε) < −θ < 90° − ε meets none of them. Near 0, with s = w/x: e^{a·w/x} = e^{as}, and G₀(w)/t = G₀(0)/t − iγ·s + O(s²·x), because w/t = i·s/(2π) whatever arg x is. So the endpoint integrand is again e^{(a − iγ)s}·σ(s) ds, now over the line s ∈ e^{−i(θ+ε)}ℝ, and its value is −π/sin(π(a − iγ)) when θ_s := θ + ε satisfies a/γ < tan θ_s < (1 + a)/γ (Lemma P356 of v262 and the remark on the set U in its proof, with θ_s in place of 45°). The prefactors combine to 1/(1 − 2z) as before. For J itself the condition is tan θ_s < a/γ, which needs a > γ·tan ε: at the angle ε the kernel integral contains no saddle term only for a > γ·tan ε.

*What is missing.* (i) The bound |f(w)·e^{−G₀(0)/t}| ≤ C·(2πb)^{−1}·e^{R_a(w)/|x|} on ℓ_θ with R_a(w) = Re(e^{−iε}·a·w) + Re(i·e^{−iε}·(G₀(w) − G₀(0)))/(2π): in the strip it is v19 Lemma B (0 ≤ arg x ≤ 60°); outside the strip v16 Lemma D has to be redone for these lines (its factors are 1 + O(e^{−ρ·cos θ_s/|x|}), so θ_s ≤ 90° − δ is needed). (ii) R_a(w) + (kernel) ≤ −η|w| on ℓ_θ. Along the right half, d/dr(2π·R_a) = 2πa·cos θ_s − r·sin(2θ + ε) − Re λ·sin θ_s − |Im λ|·cos θ_s in the strip, the formula of Lemma P357 with θ_s in two places; so the estimate has the same shape, with the conditions θ_s < 90° and 2θ + ε < 180°. Neither (i) nor (ii) is written out.

**(G) The growing integral.** *Expected:* −i·P·e^{−πia}·I((a−1)/b) = T_grow·(1 + O(t)) for 0 ≤ arg x ≤ 60° and every a (v22 Theorem 13 (b) has ε(a)). The route used for the decaying integral in v26 (Lemma V: on the contour of the real-x proof, Re V does not exceed its saddle value, so the estimate for τ = tan(arg x) = 0 carries over to every τ ≥ 0) should be tried first. Beyond 60° the estimates of Faddeev's function used throughout (v19 Lemma B) are not available, and the pole rays of 1/Φ_b turn towards the contour; the last 30° would have to be matched with v231.

## 4. Open

Everything in §3. In addition: the threshold curves r_g = 0 and r_k = 0 in the (a, ε) plane and what F does on them (two terms of equal size, as on the Stokes line of v257 at the radius).
