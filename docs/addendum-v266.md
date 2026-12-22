# addendum v266 (the growing integral at an angle: its saddle is the mountain pass at every angle up to 85°, and one contour serves a whole sector that contains the region where the saddle grows; numerical tests and the statement to prove)

Claude Fable 5.2 with Mario Klingemann, 22 Dec 2026 (Mario: "Okay do that": the cheap test announced after v265, whether the monotonicity idea of v26 carries over to the growing saddle). **Exploration: two numerical observations and one elementary lemma. Statement (G) of v264 is not proved here.**

**Searched first** (topic list "The z-family, roots of unity"; keywords "growing integral", "(L1)", "Lemma V", "sector"). Related:
- v22 Theorem 13 and its contour C = C₁ ∪ … ∪ C₅ (C₄ vertical through the saddle), (b): a sector 0 ≤ arg x ≤ ε(a) from a continuity argument; v27 §2 measures that sector (11° at a = ½).
- v19 Lemma L (Laplace's method on a contour with (L1), (L2)); v26 Lemma V (on the horizontal line through the decaying saddle, Re V is largest at the saddle, so (L1) at real x gives (L1) at every angle).
- v248 Theorem 272 (z = −1: the forward law inside a sector).
- v264, v265: F at an angle; what is missing is this integral.

**Independent check** (Claude Opus 5.5, 22 Dec 2026, `psi_star/v266/check_v266.py`, `run_log_check_v266.txt`, 3 checks, all pass, 11 seconds). Own code and other algorithms, nothing from the three scripts above.

Read: **Lemma P361**: (i) one step of the functional equation, and |p·w′| = e^{Re(e^{−iε}(w − iπ))/|x|}; (ii) E_ε = cos ε·E₀ + sin ε·E₉₀, from i·e^{−iε} = sin ε + i·cos ε; (iii) two opposite sectors of opening 45°. **No gap found.** The observations are numerical, as stated.

Tested:
1. **Lemma P361 (iii)**: the sectors of descent computed from V″(w₀) agree with the table in `run_log_quadrant.txt` to 0.05° for all nine a. In the middle direction, E₀ < 0 and E₉₀ < 0 hold directly.
2. **Observation M110 by another algorithm**: union-find, adding grid cells in order of height until the two ends connect, instead of bisection with a flood fill; grid step 0.025, the same window and ends. For a = 0.1, 0.5, 0.9 and ε = 0°, 30°, 60°, 85°: |c*| ≤ 3·10⁻⁴, and the cell that connects the ends lies within 0.023 of w₀. The saddle is the pass.
3. **Observation M111** on both sides of the stated ε_max, with connected-component labelling: a = 0.1 is connected at 25° and not at 30°; a = 0.3 at 65° and not at 70°; a = 0.5 is connected at 85°.

Scripts and outputs: `psi_star/v266/mountain_pass.py`, `quadrant_test.py`, `quadrant_sector.py` with their logs (flood fill on grids of step 0.02 to 0.03; no state integral is computed).

## 0. Summary

x = |x|e^{iε}, t = −2πix, 0 < a < 1, V(w) = −w²/2 − 2πi(a−1)w + Li₂(−e^w), W₀ the root of W² + W = 1/z with Im W₀ > 0, w₀ = Log W₀, V″(w₀) = −(1 + 2W₀)/(1 + W₀). The size of the integrand of I((a−1)/b) relative to its value at the saddle is e^{E_ε(w)/(2π|x|)} with

  E_ε(w) = Re(i·e^{−iε}·(V(w) − V(w₀))) = cos ε·E₀(w) + sin ε·E₉₀(w),  E₀ = −(Im V − Im V(w₀)),  E₉₀ = Re V − Re V(w₀).

1. **Lemma P361 (proved).** (i) Above the strip, for π ≤ Im w ≤ 3π and 0 ≤ ε ≤ 60°: |1/Φ_b(w)| ≤ C·(1 + |p·e^{w/x}|)·|e^{Li₂(−e^w)/t}| with the principal (periodic) dilogarithm; |p·e^{w/x}| ≤ 1 exactly on the side of the line through iπ of direction i·e^{iε} that contains −∞. So the height above the strip is E_ε plus 2π·max(0, Re(e^{−iε}(w − iπ))): to the right of that line the potential is the other branch. (ii) If a contour through w₀ lies, apart from w₀, in Q := {E₀ < 0} ∩ {E₉₀ < 0} and outside the wedge {Im w > π, 0 < arg(w − iπ) < 90° + ε_max}, then E_ε ≤ cos ε·E₀ on it for every 0 ≤ ε ≤ ε_max: condition (L1) at real x gives (L1) in the whole sector, with the same contour. (iii) At w₀ the directions s that point into Q are those with 90° < arg(V″(w₀)·s²) < 180°: two opposite sectors of opening 45°.
2. **Observation M110 (numerical): the saddle is the pass at every angle.** For a = 0.03, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.97 and ε = 0°, 5°, 15°, 30°, 45°, 60°, 75°, 85° (72 points), with the height of (i): the smallest level c at which the two ends of the contour are connected inside {height < c} is 0 within the grid (|c*| ≤ 5·10⁻⁴); they are connected inside {height < −0.002} united with the disc |w − w₀| < 0.12, and not without the disc. So for every such (a, ε) there is a contour on which the integrand is largest at w₀, and none on which it stays below: no other saddle takes over, up to 85°.
3. **Observation M111 (numerical): one contour for a sector.** For each a, the largest ε_max in steps of 5° for which the ends are connected inside Q outside the wedge of angle ε_max (so that Lemma P361 (ii) applies) is

   | a | 0.03 | 0.05 | 0.1 | 0.15 | 0.2 | 0.25 | 0.3 | 0.35 | 0.4 | ≥ 0.5 |
   |---|---|---|---|---|---|---|---|---|---|---|
   | ε_max | 10° | 15° | 25° | 30° | 40° | 55° | 65° | 75° | 80° | ≥ 85° |
   | angle where T_grow stops growing (r_g = 0) | 0.5° | 0.8° | 1.8° | 2.9° | 4.1° | 5.6° | 7.3° | 9.3° | 11.5° | 17° … 90° |

   So the sector that one contour covers contains, with a wide margin, the sector in which the growing saddle grows at all; for a ≥ 0.3 it contains all of 0 ≤ ε ≤ 60°. The contour of v22 is not of this kind: its piece C₄ is vertical, and the directions of (iii) are 119° … 179° (for example 120° … 165° at a = ½).
4. **What this means for (G).** The route of v26 works for the growing saddle, with a different contour. A proof needs: an explicit contour C_a in Q (through w₀ in a direction of (iii), ends as in v22), the two inequalities E₀ < 0, E₉₀ < 0 on it with the quadratic rate at w₀ (this is the work, as in v22 §3 and Lemma V of v26, or by interval arithmetic as in v122), and the bound (L2), which is Lemma P361 (i) together with v19 Lemma B. Then G = T_grow·(1 + O(t)) uniformly for 0 ≤ ε ≤ min(ε_max(a), 60°). For small a and larger ε, where T_grow is exponentially small against 1/(1 − 2z), only an upper bound for G is needed; M110 says a contour for it exists, depending on ε.

## 1. The lemma

**Lemma P361 (proved; (i) given v16 Lemma Φ (ii) and v19 Lemma B (i)).** Statements (i), (ii), (iii) of §0.

Proof. (i) One step of the functional equation in the direction i/b: 1/Φ_b(w) = (1 + p·w′)/Φ_b(w − 2πi), w′ = e^{w/x} (v16 Lemma D, v19 Lemma B (iii)). The point w − 2πi is in the closed strip, where 1/|Φ_b| ≤ C·|e^{Li₂(−e^{w})/t}| by Lemma B (i) (same e^w; 0 ≤ arg x ≤ 60°). |p·w′| = e^{Re((w − iπ)/x)} = e^{Re(e^{−iε}(w − iπ))/|x|}, which is ≤ 1 exactly for Re(e^{−iε}(w − iπ)) ≤ 0. In units of 1/(2π|x|) the factor 1 + |p·w′| ≤ 2·max(1, |p·w′|) adds 2π·max(0, Re(e^{−iε}(w − iπ))) to the height. This is what the analytic continuation of Li₂(−e^w) across its cut gives: Li₂(u) changes by −2πi·log u, log u = w − iπ, and Re(i·e^{−iε}·(−2πi)(w − iπ)) = 2π·Re(e^{−iε}(w − iπ)).

(ii) On the contour, outside the wedge, the height is E_ε (for Im w > π and arg(w − iπ) ≥ 90° + ε_max ≥ 90° + ε the extra term of (i) vanishes). E_ε = cos ε·E₀ + sin ε·E₉₀ ≤ cos ε·E₀ because E₉₀ ≤ 0 and sin ε ≥ 0. So if E₀ ≤ −c·min(d², d) on the contour (d the distance from w₀), then E_ε ≤ −c·cos ε·min(d², d).

(iii) V(w₀ + s) − V(w₀) = ½V″(w₀)·s² + O(s³). E₀ < 0 means Im(V″s²) > 0, E₉₀ < 0 means Re(V″s²) < 0; together 90° < arg(V″(w₀)·s²) < 180°. ∎

## 2. The tests

`mountain_pass.py`: on the grid −9 ≤ Re w ≤ 9, −0.9π < Im w < 2.9π (above the rays of poles of 1/Φ_b, which start at −iπ(2n + 1), and below the second ray of zeros at 3πi) the height of Lemma P361 (i) is computed, and the minimax level between the far left and the far right (|Im w| < 2 at Re w = 9) is found by bisection with a flood fill (8-neighbourhood). Output: Observation M110.

`quadrant_test.py`, `quadrant_sector.py`: the same with the set Q in place of a sublevel set. With the wedge forbidden: Observation M111. (With the wedge allowed and the potential changed inside it, the ends are connected inside Q for a ≥ 0.35 at every wedge angle tested, and for smaller a at 0° and 85° but not at 30°, 60°: the first log of `quadrant_test.py`.)

What the tests do not show: constants, the rate at the saddle, and anything outside the window of the grid. They are evidence that the contour exists, and they say where to look for it.

## 3. Open

Statement (G) with an explicit contour, as described in §0 item 4. *(22 Dec 2026: done in v267 for 0.30 ≤ a ≤ 0.95 and 0 ≤ ε ≤ 60°, Theorem 299, with a certified contour of the kind of Lemma P361 (ii).)* The natural first case is a ≥ 0.3 with one contour for 0 ≤ ε ≤ 60°; with v265 Corollary 132 that would give the full law of v264 for these a: F(z; q) = T_grow·(1 + O(t)) + T_ker·(1 + O(t)) + 1/(1 − 2z) + O(|x|).
