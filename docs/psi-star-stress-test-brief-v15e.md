# Brief: stress test, round 15e: what round 14d left (v129, v130; rounds 12a, 12b; Zwegers 2012)

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 15 is split into five briefs (15a: k = 1; 15b: k = 2, the analytic side; 15c: k = 3, 4 and v142; 15d: k = 2, the algebraic side; **15e, this one**); see `docs/psi-star-stress-test-brief-v15a.md` for the list. Run each in a fresh session.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda and did not check v129, v130.

## 1. Why these items

Round 14d (`docs/psi-star-stress-test-v14d.md`) did one item of its brief, Lemma P106 of v130 (it holds everywhere on the real line, at most 0.02 of the bound), and stopped. Its brief, `docs/psi-star-stress-test-brief-v14d.md`, stands; this brief repeats what was left, in the same order:

- **Proposition Q (iv) of v30 and Lemma P105 (v129):** the residues of the kernel integral for every non-real x. Proposition Q is under much of the project (Theorems 63, 65, 81–83 rest on it). Untested.
- **Theorem 69 (b) of v74 (v130):** the complete asymptotic series of W at the cusp R = −1, given Lemma P106 (now tested) and Theorem 68 of v74.
- **What round 12b dropped:**
  - Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i and −20 − 0.08i;
  - Lemma P5 (ii) of v52 at −2 − 0.1i and −0.5 − 0.01i;
  - v74 §0 item 5 (𝔱 on the radius).
- **What round 12a's readings leaned on:** (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79.
- **Zwegers 2012** against its quotation in Bringmann–Lovejoy–Rolen.

## 2. Rules, pitfalls

Sections 2 and 3 of `docs/psi-star-stress-test-brief-v14d.md` apply unchanged: own code (nothing from `psi_star/v12`, `v30`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130`); near the negative real axis use a route whose cost does not grow with 1/|Im x| (round 6's P_quad; your Theorem 38 with c₀ = 0), not round 12b's route at higher precision; residues twice (by a small circle and by the formula). Your own code from round 14d (`psi_star/stress14d/`) may be reused.

## 3. What to test, in order of priority

**Priority 1: v129.**
- Lemma P105 and Proposition Q (iv): read the proof; check the product formula of Φ_b on both sides of the axis numerically at random points; the residues at the poles of the kernel integral for six non-real x (two near the real axis from above, two from below, two with |x| > 3), by contour integrals and by the formula.

**Priority 2: v130 and the drops of round 12b.**
- Theorem 69 (b) of v74: read the proof in v130; the asymptotic series of W at R → −1 to five orders, fitted against the stated coefficients.
- Theorem 33 at the four points and Lemma P5 (ii) at the two points of §1, by the route of the pitfalls.
- v74 §0 item 5, if you implement 𝔱 from v72.

**Priority 3 (only if time remains).**
- The readings of round 12a: (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79, each with one numerical test at a new point.
- Zwegers 2012 (*Mock Maass theta functions*, Q. J. Math. 63 (2012) 753–770): the definition of Φ_{a,b} and the transformation formula against their quotation in Bringmann–Lovejoy–Rolen §2.3, if you can reach it; if not, say so.

## 4. Deliverables

- `psi_star/stress15e/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v15e.md` in the format of round 12b, with sections **Readings**, **Dropped** and **Not tested**.
- Work on a branch `stress-test-v15e`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 5. Context

- `docs/psi-star-stress-test-brief-v14d.md` (the full brief), `docs/psi-star-stress-test-v14d.md`;
- `docs/addendum-v30.md`, `v129.md`, `v74.md`, `v130.md`, `v51.md`, `v52.md`, `v12.md`, `v72.md`, `v73.md`, `v79.md`, `v83.md`, `v35.md`;
- the reports of rounds 10, 12a, 12b.
