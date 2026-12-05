# Brief: stress test, round 15d: k = 2, the algebraic side: the rule as an integral, Theorem 113, Observation M15, the unread proofs

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 15 is split into five briefs (15a: k = 1; 15b: k = 2, the analytic side; 15c: k = 3, 4 and v142; **15d, this one**; 15e: what round 14d left); see `docs/psi-star-stress-test-brief-v15a.md` for the list. Run each in a fresh session.

Every round so far has finished Priority 1. Here, Priority 1 is the part that matters most.

The author of this brief wrote none of the addenda. It spot-checked v101–v108 and v128 (check notes there), and read none of the proofs.

## 1. Why these items

- **Theorem 110** (v102): the rule of v101 as one contour integral, with Lemma P81 given **Kronecker's identity, quoted from memory**. Round 14c did not reach it.
- **Theorem 113 and Corollary 9** (v105): two q-series for every component of the vector of v99, as Hecke-type double sums, given **Lemma 3.1 of Bringmann–Lovejoy–Rolen** and Bailey's lemma; **Lemma P104** (v128) gives the weights in closed form (checked symbolically by the author of this brief).
- **Observation M15** (v105): the rule gives the negative halves of all components, 76 identities, verified to Q³⁰⁰ (k = 2, 3) and Q¹⁰⁰ (k = 4). This, with M11, is the main open conjecture of the k ≥ 2 part; it deserves an independent test at higher order.
- **The proofs round 13a tested exactly but did not read:** Theorems 112, 114, 115 (v104, v105), Theorem 118 and Lemma P88 (v107: Rogers' and Schur's identities by Pascal's rule).
- **The sources of v106** that round 13a did not repeat: Schoeneberg's theorem on theta series of cosets (as stated in arXiv:2512.15334, Theorem 7.2) and Serre's valence formula (*A Course in Arithmetic*, VII §3).

## 2. Rules

As in rounds 1–14 (`docs/psi-star-stress-test-brief-v1.md` §2):
- own code;
- edges first;
- explicit constants;
- reproduce any violation by a second method at higher precision;
- do not edit the addenda or the consolidated documents;
- labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**, and for readings **holds** / **gap**.

"Own code" means nothing from `psi_star/v101` … `v108`, `v128`, including the check scripts of the other instance there. Your own code from rounds 13a, 14c may be reused (the rule with formal u_{−κ}).

**Readings count as tests.** For each proof read, say whether you read it line by line, and what it leans on that you did not re-read.

## 3. Pitfalls

- **Quoted from memory.** Kronecker's identity (Lemma P81) and Lemma 3.1 of the paper (Theorem 113): check the form used against a source if you can reach one (Bringmann–Lovejoy–Rolen, arXiv:1603.01783; for Kronecker, any standard reference on the Appell–Lerch/Kronecker sum); test each numerically at random arguments in any case.
- **The negative halves (M15)** need the lattice values of k = 1 (u_j = Ĝ(−Qʲ)) and the cone sums of the vector of v99 with the weights ½ on the boundary: the lattice values have half-integer coefficients; work with 2u_j.

## 4. What to test, in order of priority

**Priority 1: Observation M15 and Theorem 113.**
- **M15** at higher order: the 76 identities for k = 2, 3 to Q⁶⁰⁰ and k = 4 to Q²⁰⁰, with the rule computed by your own code and the negative cone sums from the vector of v99 (Lemma P79's weights). Control: a component paired with the wrong cone.
- **Theorem 113, Corollary 9** (v105): A_α, B_α against their Hecke-type double sums to Q³⁰⁰ for k = 2, 3, all α. Read the proof; Lemma 3.1 of the paper against the source and numerically.

**Priority 2: the rule as an integral.**
- **Theorem 110** (v102) with Lemmas P80, P81: read; the contour integral against the rule at three Q for k = 2 and k = 3; Kronecker's identity at random arguments.

**Priority 3: the unread proofs and the sources (only if time remains).**
- Read the proofs of Theorems 112, 114, 115, 118 and Lemma P88.
- Schoeneberg's theorem and Serre's valence formula against the sources named in v106 §2.

## 5. Deliverables

- `psi_star/stress15d/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v15d.md` in the format of round 13a, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v15d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v99.md` (the vector, Lemma P79), `v101.md` … `v108.md`, `v128.md`;
- `docs/blr-components-theorems-v1.md` §0.2 (notation);
- the reports of rounds 13a, 14c; Bringmann–Lovejoy–Rolen, arXiv:1603.01783.
