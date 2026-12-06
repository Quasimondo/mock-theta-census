# Brief: stress test, round 16d: the old analytic leftovers (Theorem 33, Lemma P5, 𝔱, round 12a's readings, Zwegers 2012)

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 16 has four briefs (see `docs/psi-star-stress-test-brief-v16a.md` §0); this is **16d**. Run it in a fresh session.

## 1. Why these items

These items have been carried from brief to brief since round 12b and were never started:
- Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i and −20 − 0.08i;
- Lemma P5 (ii) of v52 at −2 − 0.1i and −0.5 − 0.01i;
- 𝔱 on the radius (v74 §0 item 5);
- the readings round 12a leaned on: (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79;
- Zwegers 2012.

Round 15e (`docs/psi-star-stress-test-v15e.md`) did Priority 1 of its brief (v129) and Theorem 69 (b), and dropped the rest.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v16a.md` §2. "Own code" means nothing from `psi_star/v12`, `v30`, `v35`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130`. Your own code from rounds 4–15 may be reused:
- round 6's period quadrature P_quad;
- round 10's route T;
- your Theorem 38;
- round 12a's graded quadrature on the lines of v35;
- `stress15e/` (Φ_b on both sides of the axis, W from v71).

## 3. Pitfalls

- **Near the negative real axis** the route of round 12b lost hundreds of digits to cancellation. Do not repeat it at higher precision. Use a route whose cost does not grow with 1/|Im x|:
  - the period integral along a path at fixed distance from the axis, with the root continued by hand (P_quad);
  - for Lemma P5, Theorem 38 with c₀ = 0 below the axis.

  Before the hard points, check the new route against the old one at a point where both work (−2 − 0.05i, say).

## 4. What to test, in order of priority

**Priority 1: Theorem 33 and Lemma P5 (ii).**
- Theorem 33 at the four points of §1, by the route of §3, with the control point first.
- Lemma P5 (ii) at the two points.

**Priority 2: 𝔱 on the radius.**
- Implement 𝔱 from v72. Test v74 §0 item 5: 𝔱(−e^{−ε}) ~ (√2/(5^{1/4}ϕ))·e^{−π²/(20ε)} and W·𝔱 → 2/√5, at ε = 0.1 … 0.0125, with the rate of approach.

**Priority 3: readings and the source (only if time remains).**
- (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79: each read line by line, with one numerical test at a new point.
- Zwegers 2012 (*Mock Maass theta functions*, Q. J. Math. 63 (2012) 753–770): the definition of Φ_{a,b} and the transformation formula, against their quotation in Bringmann–Lovejoy–Rolen §2.3 (arXiv:1603.01783), if you can reach the paper. If not, say so; do not spend time searching mirrors.

## 5. Deliverables

- `psi_star/stress16d/` (scripts, `README.md`, `run_log.txt`).
- `docs/psi-star-stress-test-v16d.md` with **Readings**, **Dropped** and **Not tested**, on a branch `stress-test-v16d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- the briefs of rounds 14d, 15e and their reports; the reports of rounds 6, 10, 12a, 12b;
- `docs/addendum-v12.md`, `v35.md`, `v51.md`, `v52.md`, `v71.md` … `v74.md`, `v79.md`, `v83.md`.
