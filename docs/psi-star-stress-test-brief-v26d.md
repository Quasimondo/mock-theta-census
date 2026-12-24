# Brief: stress test, round 26d: the old ψ\* chapter, what rounds 13–16 left (v89–v92, v98, v110, v111, v116, v121–v123, v128; readings of Theorems 64, 77 (a))

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **26d**; round 26 is described in `docs/psi-star-stress-test-brief-v26a.md` §0. Run it in a fresh session.

## 1. Why these items

`docs/stress-tests.md` lists, after "Not yet stress-tested", what rounds 13 to 16d left out. Much of it is now in Lean (Theorem 33 of v51, Lemma P49 of v83, Theorems 63, 68, 71, 85, Lemmas P54, P56, P57, P63, Theorem 89 given P59; Lemma P101 of v121; parts of M23 and Corollaries 11–14 given Theorems 122–124). The leftovers that still matter:

- **v89–v92, v98:** Corollary 5 (b) of v98 and the constants of Lewis–Zagier (the list in `docs/stress-tests.md` files them under v89–v92), Observation M7 of v89 (16a did Theorems 90, 91, 93, 95, 96, 107, Lemma P69, Corollary 5 (a); 15a Theorems 92, 94, Lemmas P64–P66, P68).
- **v110, v111:** Theorem 121 below arg x = 1° and at a second u at small angles (16b did 1.7° and 1°); Lemma P97 (v116); Observations M23–M25 and M22 at further cusps (16b did (C₁)–(C₃), Lemmas P92 (iii), (iv), P93–P96, P98, P100, Observations M19–M22). Observations M18, M20 need the off-lattice solutions of v86.
- **Theorems 122–124** (v121–v123) are the hypotheses of the Lean results for Corollaries 11–14 and M23; they were audited in round 24e. Test them where 24e did not.
- **Schoeneberg's theorem and Serre's valence formula as used in v106** ((S) and (V) through Lemma P86; rounds 15d and 16c could not reach the sources) and **the constants of Lewis–Zagier against v97 Lemma P75, v98 Lemma P77 and Corollary 5**: these comparisons with the literature are filed as requests **L12** and **L13** in `docs/literature-requests.md` and are done by the local research session, which has the papers. **Do not read the sources yourself and do not ask for uploads.** Where L12, L13 have answers, test our statements against the quoted formulas; where they do not yet, test what needs no source (the numerical content) and list the comparison under "Not tested".
- **Lemma P104 of v128** (the closed forms of φ_α, ψ_m): exactly, beyond the indices of the text; no source needed.
- **Theorem 33 at −2 − 0.002i, −1 − 0.001i, −4 − 0.001i and −20 − 0.08i** was dropped twice (no route to N without cancellation). Theorem 33 is now proved in Lean, so this is low priority; try it only if you find a route without cancellation.
- **The readings of Theorem 64 (v73) and Theorem 77 (a) (v79)** (16d did (B1) of v12 and Lemma P50 of v83).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v73` … `v130`, including the check scripts, and nothing from `psi_star/stress13*` … `stress16*`, `stress24e` (read their reports, not their code).

## 3. Pitfalls

- **Small angles:** Theorem 121 below 1° needs quadrature on the cone itself (16b); the series converge too slowly there.
- **Cancellation near the negative axis** (Theorem 33): more than 100 digits are lost by the routes tried; say which route you use and how many digits survive.
- **Readings:** read the proof line by line, list every step checked, and say what was read but not checked.

## 4. What to test, in order of priority

**Priority 1.**
- **The readings of Theorem 64 (v73) and Theorem 77 (a) (v79)**, line by line, with a numerical check of each step that can be checked.
- **v110, v111:** Theorem 121 at arg x = 0.5°, 0.25° and at a second u; Lemma P97; Observations M22–M25 at two further cusps.
- **v98 Corollary 5 (b)** numerically (the L-values as lattice sums), and the constants of Lemmas P75, P77 against the answer to L13 if it is there; **v89 Observation M7**.

**Priority 2.**
- **Theorems 122–124** (v121–v123) at points 24e did not use (see `docs/psi-star-stress-test-v24e.md`).
- **v106 (S), (V):** against the answer to L12 if it is there (otherwise list as not tested); **Lemma P104 of v128** exactly beyond the text's indices.

**Priority 3.** Theorem 33 at the four hard points, only with a route that avoids the cancellation.

## 5. Deliverables

- `psi_star/stress26d/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v26d.md` in the format of round 23, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v26d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v73.md`, `v79`, `v86`, `v89` … `v92`, `v98`, `v106`, `v110`, `v111`, `v115` … `v123`, `v128`; `docs/literature-requests.md` (L12, L13); `docs/psi-star-stress-test-v13a.md` … `-v16d.md`, `-v24e.md` (reports only); `docs/lean-review.md`; `docs/stress-tests.md`; `docs/checking-pitfalls.md`.
