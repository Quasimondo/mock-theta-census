# Brief: stress test, round 12b: the leftovers that earlier rounds did not reach

Written 2 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 12 is split into two briefs, to run in parallel:
- **12a** (`docs/psi-star-stress-test-brief-v12a.md`): the foundations under the proof of M8 and M9.
- **12b, this one:** the items that rounds 6–11 left, some of them six rounds running.

**This round has nothing else in it.** Do the items in the order given. If an item cannot be done in reasonable time, label it **dropped** with the reason (the cost, what blocks it, and what would be needed). Then the overview can stop carrying it, and we can decide whether it is worth a dedicated effort.

The author of this brief wrote none of the addenda. It spot-checked v51, v52, v74 and v86's neighbours, but not these items.

## 1. What is in the round

From the README's "Not yet stress-tested" and the reports of rounds 9–11:

1. **Theorem 33 directly below the negative real axis**, |Im τ| < 0.005 (v51). Round 10 reached |Im τ| ≥ 0.005. Its quadrature at −2 − 0.02i did not finish in 40 minutes, and two restarts stopped −4 − 0.01i, −20 − 0.08i, −0.05 − 0.002i, −1 − 0.001i.
2. **v86's Observation M6 at Q → −1 and Q → i** (stopped by the restarts in round 10), and the **rest of M4**: x = 0.25 − 0.35i, and four a at −1.1 − 0.4i. Since round 10 M4 is a theorem (v90, given Theorem 89), so the rest of M4 is a check of a proved statement. M6 is still an observation.
3. **Lemma P5 (ii) of v52 near the cuts**: the continuation of the Mordell term across the positive real axis onto the second sheet (Priority 3 of rounds 9 and 10).
4. **v74's series beyond b₂ and its Borel analysis** (v74 §0 item 4): b_k ∈ ℚ(√5) exact to b₂₀ and beyond, and the Borel singularities v74 claims.
5. **From round 10's "Not tested":**
   - v86 §3 Remark 1 (single directions, general α);
   - Bringmann–Lovejoy–Rolen Theorem 1.1 against their paper (v85; the paper is open, arXiv:1603.01783);
   - the sign rule of round 10, 1.4 for even N.

(Theorem 84's control at other z is in 12a, Priority 2: it is the same test as Theorem 88 of v87.)

## 2. Rules

As in rounds 1–11 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, **dropped** (with the reason).

"Own code" means nothing from:
- `psi_star/v38`, `v51`, `v52`, `v72`–`v74`, `v85`, `v86`, including the check scripts of the other instance there.

Your own code from rounds 4–11 may be reused: the quadratures of rounds 4 and 6, Theorems 37 and 38, and `law_up.py` and the M4/M6 scripts of round 10.

**Long runs:** save partial results to disk as you go (one line per point, flushed), so that a restart of the environment does not lose finished points. Round 10 lost three items to restarts.

## 3. Numerical pitfalls

All of §3 of the briefs for rounds 6–11 applies. For these items:

- **Theorem 33 near the negative axis.**
  - The loss of digits grows like π|Re τ|/|Im τ|; round 10 estimated 200 digits at −1 − 0.001i.
  - Choose the working precision per point from that estimate.
  - Prefer the series route of round 6 where it converges.
  - If a point is out of reach, report the estimate and drop it, rather than run it for an hour.
- **Radial limits at Q → −1, i (M6).**
  - The expansions at roots of unity are asymptotic with large coefficients (v97, v98). Extrapolate by polynomial fits on [t_max/2, t_max], with t_max ≈ 0.004/k², and compare two node sets.
  - Compute the series far enough that they have converged at the smallest height: v97's first numerics were limited to 10⁻⁵ by a truncated lattice (v98 §0 item 5).
- **v74's Borel analysis.** Use exact b_k in ℚ(√5) (do not fit them). Find the singularities from the exact coefficients by ratio tests and Padé, as for ψ₁\* (`psi_star/resurgence/stokes/`, which you may read but not reuse as code).

## 4. What to test, in order

1. **v86 M6 at Q → −1 and Q → i**:
   - for the three solutions Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)}, at the four z of round 10 (0.7 − 0.4i, e^{0.6i}, −0.5 + 0.3i, 2 + 0.5i);
   - which solution has the values of the member as radial limits at each root? This is v86 §0 item 8;
   - also the rest of M4 (x = 0.25 − 0.35i, the four a at −1.1 − 0.4i).
2. **Theorem 33 at |Im τ| < 0.005**:
   - at −2 − 0.002i, −4 − 0.001i, −0.05 − 0.002i, and −1 − 0.001i if feasible;
   - per point, the digits lost and the method;
   - drop points that need more than about 30 minutes, with the estimate.
3. **Lemma P5 (ii) of v52**:
   - the continuation of the Mordell term M(x) across the positive real axis, along two paths;
   - on the second sheet, the sign change of the root on the part of the path from 0 to 1/x;
   - test at three x near the axis (Im x = ±0.05), and one x near the cut of −1/x.
4. **v74's series and its Borel analysis**:
   - b_k exactly to k = 40 (v74 gives b₂₀ = 3.7·10⁶ and b₄₀ = 6.0·10²⁴);
   - the location of the nearest Borel singularity and its type;
   - v74 §0 item 4's claim about it;
   - the statement on 𝔱, if it can be tested.
5. **Round 10's remainders**:
   - v86 §3 Remark 1;
   - Bringmann–Lovejoy–Rolen Theorem 1.1 read in the paper and compared with v85 §2 and Lemma P74 of v95;
   - the even-N sign rule of round 10, 1.4.

## 5. Deliverables

- `psi_star/stress12b/`: one script per item, fixed seeds, `README.md`, complete output as `run_log.txt`, partial results on disk.
- `docs/psi-star-stress-test-v12b.md` in the format of round 11, with a list **Dropped** (item, reason, what it would need).
- Work on a branch `stress-test-v12b`.

## 6. Context

- `docs/addendum-v51.md`, `v52.md` (Theorem 33, Lemma P5);
- `v72.md`–`v74.md`;
- `v85.md`, `v86.md`, `v89.md`, `v90.md`, `v97.md`, `v98.md` (the solutions Ĝ^{(i)}, M4–M6; limits at roots of unity);
- the reports of rounds 6, 9, 10 (`docs/psi-star-stress-test-v6.md`, `-v9.md`, `-v10.md`, "Not tested" sections);
- `psi_star/stress6/`, `stress10/`.
