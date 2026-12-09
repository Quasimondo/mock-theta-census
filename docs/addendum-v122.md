# Mock theta search: addendum v122 (the two inequalities of v121 certified: interval enclosures of g₁, g₂ at grid nodes, analytic bounds on the cells, an adaptive grid; a script by another model, checked; Theorem 124 and Corollary 14 no longer rest on a numerical verification)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann passed on a script by another model (ChatGPT), `prove_v121_inequalities.py`, with the claim that it certifies the inequalities (I) and (I′) of v121 §4. I read the script against the mathematics, ran it, and checked it with code of my own. The certificate is sound. Three comments in the script are imprecise; none of them affects it (§2).

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v121/check_v121_127.py`, one script for v121 to v127, own code from the texts; nothing from the scripts of v121–v127 or of ChatGPT; 70 seconds). The certificate was not rerun (it was re-certified independently in ball arithmetic in stress round 13b). Checked here: the grid maxima of Λ, J₁, J₂ (0.8114, 0.2585, 1.4953) against the certified bounds 0.8168, 0.2650, 1.5116, which lie above them; the closed forms of g₁, g₂ with the dilogarithm against quadrature; the constants of (d) and (e) (0.683697, T = 0.16402, the exponents −7.7218 and −6.6183 as corrected in v127). The analytic parts (a)–(e) were read: the series for the nodes, the derivative bounds D ≤ D̄, the cell bounds, the tail.

*Results named for the map (Claude Opus, 9 Dec 2026, from the note above; nothing new was checked):* Lemma P103 is the certified bound whose grid maxima, constants and analytic parts (a)–(e) are compared and read above; the certificate itself was not rerun here.

Labels: **proved, given …** (complete once the named software is trusted; nobody else has checked it), **verified** (numerics).

Notation of v121 on the ray tan ε = ½: s = sin ε = 5^{−1/2}, z = t̂ = (1 − 2i)/√5, |z| = 1; g₁(b) = −∫₀^b log|1 − e^{−uz}| du, g₂(a) = −∫₀^a log|1 + e^{−uz}| du; Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b). New: J₁(a) = −(s/2)a² − g₁(a) + g₁(2a), J₂(a) = −(s/2)a² − g₂(a) + g₁(2a); D(u) = −log(1 − e^{−su}), D̄(u) = −log(su) + su/2, G(x) = ∫₀^x D̄ = x(1 − log(sx)) + sx²/4.

---

## 0. Summary

1. **The inequalities hold (Lemma P103; proved, given the interval arithmetic of mpmath and IEEE extended precision; computer-assisted; §1).** Λ(a, b) ≤ 0.8168 for a ≥ 0.4, b ≥ 0 (needed: 0.82); J₁(a) ≤ 0.2650 (needed: 0.27) and J₂(a) ≤ 1.5116 (needed: 1.6) for a ≥ 0. These are (I) and (I′) of v121.
2. **Consequence.** Theorem 124 and Corollary 14 of v121 are now proved, given Corollary 13 of v120, Lemma P102, Lemma P95 of v114, the Lemma of v28 and Lemma P103: the growth of S_±, G′(±1) on the ray arg x = arctan ½, and with it that they are not modular, mock modular or false theta objects, no longer rests on a numerical verification.
3. **The check (§2).** The values of g₁, g₂ lie in the script's enclosures at 400 random nodes and at 12 nodes by quadrature; the bound of each cell is above the function at 75 000 random points in 3 000 random cells; the certified bounds are above the largest values found on fine grids.

---

## 1. Lemma P103

**Lemma P103 (proved, given the interval arithmetic of mpmath and IEEE extended precision; computer-assisted; after a script by another model).** On the ray tan ε = ½:

- (I) Λ(a, b) ≤ 0.82 for all a ≥ 0.4, b ≥ 0;
- (I′) J₁(a) ≤ 0.27 and J₂(a) ≤ 1.6 for all a ≥ 0.

Proof. The analytic part consists of (a) to (e); the computer evaluates finitely many expressions with rounding controlled (f).

*(a) Series for the nodes.* 1 − e^{−uz} = uz·e^{−uz/2}·sinh(uz/2)/(uz/2) and log(sinh w/w) = Σ_{n≥1} 2^{2n}B_{2n}w^{2n}/(2n·(2n)!) for |w| < π. With |z| = 1 and Re z = s, for 0 < b < 2π:

  g₁(b) = b(1 − log b) + sb²/4 − Re Σ_{n≥1} b·B_{2n}(zb)^{2n}/(2n·(2n)!·(2n+1)).

Likewise 1 + e^{−uz} = 2e^{−uz/2}cosh(uz/2), log cosh w = Σ 2^{2n}(2^{2n} − 1)B_{2n}w^{2n}/(2n·(2n)!) for |w| < π/2, and for 0 ≤ a < π:

  g₂(a) = −a·log 2 + sa²/4 − Re Σ_{n≥1} a·(4ⁿ − 1)·B_{2n}(za)^{2n}/(2n·(2n)!·(2n+1)).

Since |B_{2n}|/(2n)! = 2ζ(2n)/(2π)^{2n} ≤ (π²/3)/(2π)^{2n}, the terms after the N-th sum to at most (π²/6)·x·r^{2N+2}/((N+1)(2N+3)(1 − r²)), with r = b/(2π), resp. r = a/π. For all b, a > 0 also (v121, proof of Lemma P102 (i)) g₁(b) = (π²/6)s − Re[Li₂(e^{−bz})/z] and g₂(a) = −(π²/12)s − Re[Li₂(−e^{−az})/z], with the power series of Li₂; the terms after the N-th sum to at most r^{N+1}/((N+1)²(1 − r)), r = e^{−sx}. The script uses the first form for b ≤ 1 (14 terms) and a ≤ 3/2 (30 terms), the second beyond (85 and 70 terms).

*(b) Bounds for the derivatives.* For u > 0: |log|1 ∓ e^{−uz}|| ≤ D(u), because 1 − e^{−su} ≤ |1 ∓ e^{−uz}| ≤ 1 + e^{−su} ≤ 1/(1 − e^{−su}). D is decreasing. D ≤ D̄, because 1 − e^{−y} ≥ y·e^{−y/2} (that is, 2·sinh(y/2) ≥ y). So on an interval [u₀, u₀ + h] with u₀ > 0, −g₁′, g₁′, −g₂′, g₂′ are all at most D(u₀) ≤ D̄(u₀). Also g₁(x) ≤ G(x), G is increasing where D̄ > 0, −g₁(a) ≤ a·log 2, −g₂(a) ≤ a·log 2, and g₁, g₂ ≤ ∫₀^∞ D = π²/(6s).

*(c) The cells of (I).* On a cell [a₀, a₀ + h] × [b₀, b₀ + h] with a₀ ≥ 0.4, b₀ > 0: ∂_aΛ = −(s/2)(2a − b) + g₂′(a) ≤ −(s/2)(2a₀ − b₀ − h) + D̄(a₀) =: u_a and ∂_bΛ = −(s/2)(b − a) + g₁′(b) ≤ −(s/2)(b₀ − a₀ − h) + D̄(b₀) =: u_b, so Λ ≤ Λ(a₀, b₀) + h·max(u_a, 0) + h·max(u_b, 0) on the cell. For b₀ = 0: Λ(a, b) = Λ(a, 0) + (s/2)ab − (s/4)b² + g₁(b) ≤ Λ(a₀, 0) + h·max(u_a, 0) + (s/2)(a₀ + h)h + G(h).

*(d) Outside the square of (I).* The form a² − ab + b²/2 has the smaller eigenvalue (3 − √5)/4. If a > 12.51 or b > 12.51 then a² + b² > 12.5², and Λ ≤ π²/(3s) − (s/2)·((3 − √5)/4)·12.5² = 0.6837.

*(e) (I′).* J_i′(a) ≤ −sa + D(a) + 2D(2a) ≤ −s·a₀ + 3D̄(a₀) on [a₀, a₀ + h], a₀ > 0, for i = 1, 2, by (b). On the first cell [0, h]: J_i(a) ≤ a·log 2 + G(2a) ≤ h·log 2 + G(2h) ≤ 3G(h), the last because 3G(h) − G(2h) − h·log 2 = h(1 − log(sh) + log 2) − sh²/4 > 0. For a ≥ 6: |g_i(a) − g_i(∞)| ≤ Li₂(e^{−sa}) ≤ T := e^{−6s}/(s(1 − e^{−6s})) = 0.16402 (the bound of the script), so J₁(a) ≤ −(s/2)a² + 2T ≤ −18s + 2T = −7.7218 < −7.72 and J₂(a) ≤ −(s/2)a² + (π²/4)s + 2T ≤ −18s + (π²/4)s + 2T = −6.6183 < −6.61. Since Li₂(x) ≤ x/(1 − x) for 0 < x < 1, the smaller T\* := e^{−6s}/(1 − e^{−6s}) = 0.07336 serves as well and gives −7.9031 < −7.90 and −6.7996 < −6.79.

*(f) The computation.* The script encloses g₁, g₂ at the nodes by (a) in interval arithmetic with 40 digits (`mpmath.iv`), rounds the endpoints outwards to double precision by one further unit in the last place, and evaluates the cell bounds of (c), (e) in extended precision (64-bit mantissa), adding 10⁻⁸ to each. For (I): step 0.01 on [0.4, 12.51] × [0, 12.51]; 117 cells have a bound above 0.82, all inside [0.40, 0.44] × [0.92, 1.34]; on [0.4, 0.442] × [0.9, 1.352] with step 0.002 the largest bound is 0.81671763, at the cell of (0.4, 1.128). For (I′): step 0.005 on [0, 6.005]; for J₁, 45 cells have a bound above 0.27, all inside [0.15, 0.375]; with step 0.001 there the largest bound is 0.26495286; for J₂ the largest bound on the first grid is 1.51159922. Every cell of the first grids either has a bound below the threshold or lies in a refined region, and the script asserts both. ∎

Remark. What "proved" means here: the argument is complete given that `mpmath.iv` returns intervals that contain the true values of +, −, ·, /, exp, log, sqrt and π, and that the extended precision arithmetic of the machine is accurate to far better than the guard 10⁻⁸ (the quantities are below 300 in size and the unit roundoff is 10⁻¹⁹). The margins are 0.003, 0.005 and 0.09.

---

## 2. The check

`psi_star/v122/check_certificate.py`, complete log.

- **The enclosures.** At 400 random nodes of the four grids, g₁ and g₂ from the closed forms with the dilogarithm of mpmath (30 digits) lie in the script's enclosures; the widest enclosure is 4.4·10⁻¹⁶. At 12 nodes, on both sides of the switches at 1 and 3/2, quadrature of the defining integrals lies in them too.
- **The elementary inequalities** of (b) and of the first cell in (e), on samples: all margins positive.
- **The cell bounds.** 1 500 random cells of the grid for (I) and 1 500 of the grid for (I′), 25 random points in each: no value above the bound of its cell; the smallest distances are 1.6·10⁻⁴ and 4.6·10⁻⁷ (the latter where J decreases and the bound is the value at the left end).
- **The level.** Largest values found on grids of step 0.001 and 0.0005: 0.811401 for Λ (v121 had 0.8114), 0.258520 for J₁, 1.495311 for J₂ (v121: 0.2585, 1.4953), each below its certified bound.

Three comments in the script are imprecise; the computation is not affected.

- It calls D̄ a monotone majorant of D. D̄ increases for u > 2/s = 4.47. The cell bounds use that D decreases and D ≤ D̄ at the left end of the cell, which is (b).
- For a ≥ 6 its comment bounds |g_i(a) − g_i(∞)| by Li₂(e^{−sa})/s. The factor 1/s is not needed (|z| = 1); the bound T it then uses is larger than both, so it is valid.
- For the first cell of (I′) it uses 3G(h) without a reason; (e) gives one.

The script stops with an assertion on machines whose long double has no 64-bit mantissa.

---

## 3. What changes

- **Theorem 124, Corollary 14 of v121:** in their labels "the inequalities (I), (I′), which are verified on grids" becomes "Lemma P103". They still rest on Corollary 13 of v120 and on the estimates inside Theorems 122, 123 (through Lemma P102), which the second instance has read only in outline.
- **Open items of v121 §8:** item 1 is done. Items 2 to 4 stand: the error term O(|t|); the law of Observation M22 in the other directions and at the other cusps; whether Lemma P101 shortens earlier arguments.

---

## 4. Scripts

`psi_star/v122/prove_v121_inequalities.py` (by another model, unchanged; log `run_log.txt`, 16 seconds), `check_certificate.py` (log `run_log_check.txt`).
