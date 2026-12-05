# Brief: stress test, round 14d: old leftovers (v129, v130; rounds 12a, 12b; Zwegers 2012)

Written 5 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 14 is split into four briefs (**14a**: the foundations of "not mock modular"; **14b**: the member y = q and the two halves; **14c**: the rule and the rest of k = 2, 3, 4; **14d, this one**); see `docs/psi-star-stress-test-brief-v14a.md` for the list.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda and did not check v129, v130.

## 1. Why these items

- **v129, v130: two old statements proved late.**
  - Proposition Q (iv) of v30: the residues of the kernel integral for every non-real x. v129 proves it with Lemma P105, given the product formula of Φ_b on both sides of the real axis. Proposition Q is under much of the project (Theorems 63, 65, 81–83 rest on it).
  - Theorem 69 (b) of v74: the complete asymptotic series of W at the cusp R = −1. v130 proves it with Lemma P106, an Euler–Maclaurin expansion of a product with a remainder uniform on the real line.

  Neither has been tested by anyone.
- **What round 12b dropped** (`docs/psi-star-stress-test-v12b.md`, "Dropped", with what each would need):
  - Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i, and at −20 − 0.08i: route T lost more than 100 and 200 digits;
  - Lemma P5 (ii) of v52 at −2 − 0.1i and −0.5 − 0.01i: the admissible lines of v35 become nearly flat there;
  - v74 §0 item 5: 𝔱 on the radius.
- **What round 12a's readings leaned on without re-reading:** (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79 (Lemma Φ of v16 was done in round 13b).
- **Zwegers 2012** against its quotation in Bringmann–Lovejoy–Rolen: not reachable in rounds 11, 12a.

## 2. Rules

As in rounds 1–13 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap** (what is missing, and whether you could fill it).

"Own code" means nothing from:
- `psi_star/v12`, `v30`, `v51`, `v52`, `v72` … `v74`, `v79`, `v83`, `v129`, `v130`, including the check scripts of the other instance there.

Your own code from rounds 4–12 may be reused, in particular round 6's period quadrature (P_quad), round 10's route T, your Theorem 38 (series route below the axis), round 12a's graded quadrature on the lines of v35.

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Numerical pitfalls

- **Near the negative real axis** (Theorem 33, Lemma P5 (ii)), the route of round 12b lost hundreds of digits to cancellation. Do not repeat it at higher precision; use a route whose cost does not grow with 1/|Im x|, as 12b proposed: the period integral along a path at fixed distance from the axis with the root continued by hand (P_quad), and for Lemma P5 your Theorem 38 with c₀ = 0 below the axis. Before the hard points, check the new route against the old one at a point where both work (−2 − 0.05i, say).
- **Uniform remainders (Lemma P106).** "Uniform on the real line" is tested by the worst point, not by typical ones: scan the remainder over a fine grid including large |u|, and report the maximum against the bound.
- **Residues (Lemma P105).** Compute each residue twice: by a small circle and by the formula, and at x close to the real axis from above and below.

## 4. What to test, in order of priority

**Priority 1: v129 and v130.**

- **Lemma P105 and Proposition Q (iv) (v129):** read the proof; check the product formula of Φ_b on both sides of the axis numerically at random points; the residues at the poles of the kernel integral for six non-real x (two near the real axis from above, two from below, two with |x| > 3), by contour integrals.
- **Lemma P106 and Theorem 69 (b) (v130):** read the proof; the remainder of the Euler–Maclaurin expansion against its bound on a grid over the real line; the asymptotic series of W at R → −1 to five orders, fitted against the stated coefficients.

**Priority 2: round 12b's drops and round 12a's readings.**

- **Theorem 33** at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i, −20 − 0.08i, by the route of §3.
- **Lemma P5 (ii)** at −2 − 0.1i and −0.5 − 0.01i, by the route of §3.
- **v74 §0 item 5** (𝔱 on the radius), if you implement 𝔱 from v72.
- **Readings:** (B1) of v12, Lemma P50 of v83, Theorem 64 of v73, Theorem 77 (a) of v79; each with one numerical test at a point the addendum did not use.

**Priority 3: Zwegers 2012 (only if time remains).** If you can reach S. Zwegers, *Mock Maass theta functions*, Q. J. Math. 63 (2012) 753–770, compare the definition of Φ_{a,b} and the transformation formula with their quotation in Bringmann–Lovejoy–Rolen §2.3 (arXiv:1603.01783). Round 13c compared the paper with v95 through a summarising tool; this would be the source behind it. If you cannot reach it, say so; do not spend time searching.

## 5. Deliverables

- `psi_star/stress14d/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v14d.md` in the format of round 12b, with sections **Readings** and **Dropped**.
- Work on a branch `stress-test-v14d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v30.md` (Proposition Q), `v129.md`, `v74.md` (Theorems 68, 69), `v130.md`;
- `docs/addendum-v51.md`, `v52.md` (Theorem 33, Lemma P5), `v12.md` (B1), `v72.md`, `v73.md` (Theorem 64), `v79.md` (Theorem 77), `v83.md` (Lemma P50), `v35.md` (the lines);
- the reports of rounds 10, 12a, 12b.
