# Brief: stress test, round 26b: the Bringmann–Lovejoy–Rolen block, what 25b left (v100, v101, v103, v109, v116, v119, v128, v136, v251 Theorem 278, v271)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **26b**; round 26 is described in `docs/psi-star-stress-test-brief-v26a.md` §0. Run it in a fresh session.

## 1. Why these items

Round 25b did all of its Priority 1 (v209, v249–v251, M21, v253) and none of the rest (`docs/psi-star-stress-test-v25b.md`, "Not tested"):

- **v251 Theorem 278** (all k, both families, in the Habiro ring): it needs the truncated lattice values of v154 Corollary 29 at level M + c. The formal identity is in Lean; the objects have not been compared with the series of BLR beyond small k.
- **v271** (Lemmas P366–P368, Corollary 138, Observations M112, M113): what the polynomials H_n of BLR count at 1/Q, and the collapse of v143, v146 there. Not started in 25b.
- **The observations of v101–v136:** M11–M14 (v101, v103; proved later through v106 and v151) to Q¹²⁰⁰, which needs the negative cone sums of the first family; M17 (v109), M23 (v116), M24 (v119), which need U, V of v117–v119; M27 (v136, proved in v137–v141); the closed forms of v128. In Lean: parts of M23 (given Theorems 122–124), M12, M17; the rest not.
- **v100** (the first search for a q-hypergeometric form of the negative halves at k = 2, not found there) is on the list too: the negative claim is cheap to re-run in a wider space.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v94` … `v141`, `v154`, `v251`, `v271`, including the check scripts, and nothing from `psi_star/stress25b` (read its report; its pitfall on underflow in the radial sums applies here too).

## 3. Pitfalls

- **"Verified to Q^N"** observations: re-verify to at least 2N, exactly.
- **Radial sums in double precision underflow** (25b: the second copy of the sum is lost and the limit comes out halved). Carry the products in log scale or use mpmath.
- **Negative cone sums:** enumerate the lattice points directly and check the cone boundaries (weight ½) against a brute-force count at small Q-exponent before going to Q¹²⁰⁰.

## 4. What to test, in order of priority

**Priority 1.**
- **v251 Theorem 278:** build the truncated lattice values of v154 Corollary 29 from their definition, and check the Habiro congruences of Theorem 278 exactly for k ≤ 4, both families, several M.
- **v271:** Lemmas P366–P368 and Corollary 138 exactly for the first cases beyond the text's; Observations M112, M113 to twice the text's range.
- **M11–M14** (v101, v103) exactly to Q¹²⁰⁰.

**Priority 2.**
- **M24** (v119): the slopes at α = 0, 0.6, 0.9, 1.2, 1.4, down to r = 0.002 or less, with fits.
- **M23** (v116): (a) on the rays below α = 1.107; (b), (c) off the ray α = 1.107.
- **M17** (v109): three new test points in the corrected range.
- **v128:** the closed forms of φ_α, ψ_m against Theorem 113 for the first 30 indices.
- **M27** (v136): spot-check against v137–v141.

**Priority 3.** **v100:** the search for a q-hypergeometric form at k = 2 in a wider space of summands (say, products of up to three q-Pochhammer symbols with exponents up to 3), and confirm that the form of v101 is the one found.

## 5. Deliverables

- `psi_star/stress26b/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v26b.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v26b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v100.md` … `v103`, `v109`, `v116` … `v119`, `v128`, `v136` … `v141`, `v154`, `v251`, `v271`; `docs/psi-star-stress-test-v25b.md`; `docs/lean-review.md`; `docs/stress-tests.md`; `docs/checking-pitfalls.md`.
