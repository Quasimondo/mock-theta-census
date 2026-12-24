# Brief: stress test, round 27: the statements Lean still assumes

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. One brief, one session. Run it in a fresh session.

## 0. Why this round is small

Lean now proves most of the repository from its own definitions (`lean/lean-status.json`, reviewed in `docs/lean-review.md`: 936 results, 868 completely proved). A stress test can still change what we believe is true in two places: statements Lean **takes as hypotheses**, and statements that were **used but never compared with direct computation**. This round tests only those. Re-verifying observations already labelled "verified, not proved", or measuring how far below their bounds proved errors are, is deliberately left out. (A first version of round 27 with four briefs was withdrawn for that reason.)

The hypotheses Lean still carries, apart from literature (Ramanujan's identity (L1), the Folsom–Males–Rolen–Storzer bound, which the texts also cite):
- the contour certificates **Lemmas P362, P363, P364 (b), (c), P365** (v267–v270), on which Lean's Theorems 299–302 and Corollaries 134–137 rest;
- **Lemma P298 (a) at the conjugate saddle** (v230) and **Lemma P304 (b)** (v232), on which Lean's Theorem 240, Corollary 95, Lemma P299 (d) and Lemma P305 rest (the certificate of P299 was rebuilt in round 24a and holds);
- **Theorem 183 (b)** of v179, on which Lean's v182 Theorem 190 (b), (c) rest.

## 1. What to test, in order of priority

**Priority 1: the certificates P362–P365.** They are computer-assisted (`psi_star/v267/certify_contour.py`, `psi_star/v268/certify_contour2.py`, `psi_star/v269/certify_window.py`, `certify_high.py`, `psi_star/v270/certify_z1.py`); no stress test has rebuilt them (round 23b tested the contours' consequences). Read each lemma's statement in its addendum, then certify it with your own interval (ball) arithmetic over the stated region of (a, arg x) and contour parameter: boxes that cover the region, with the derivative or Lipschitz bounds stated. Report for each lemma the number of boxes, the smallest margin and where it is. If a lemma fails, say exactly where, and whether a small change of the contour repairs it.

**Priority 2: the saddle lemmas.**
- **v230 Lemma P298 (a)** (the saddle series is universal; the rationality of ϱ_j), applied at the conjugate saddle û^σ = π − i·log φ: read the proof line by line (24a did not); compute ϱ_j for j ≤ 20 exactly or to 100 digits, test their rationality, and recover β₁ from them at y = e^{2πi/3}.
- **v232 Lemma P304 (b):** read line by line; check each step that can be checked numerically.

**Priority 3: v179 Theorem 183 (b)** (two variables, terms at negative indices): read line by line, and check the bounds |c_{j,j′}| ≤ C·t^{⌊(j−1+M)/N⌋+⌊(j′−1+M)/N⌋} numerically at two even orders N and three t.

**Priority 4: the paper's Theorem 2.4 near a = 0** (`papers/zfamily-1-exact-formula/main.tex`). Round 26c used it there without testing it. Compute both sides at a = 0.002, 0.005, 0.01, X up to 1600, with the paper's contour 𝖢 (Section 8.1), not the line L (24d, 25d: L fails beyond X ≈ 100).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2: your own code. "Own code" means nothing from `psi_star/v179`, `v182`, `v230` … `v232`, `v267` … `v270`, the paper's `anc/` and `review/`, or `psi_star/stress23b`, `stress24a`, `stress24d`, `stress25d`, `stress26c` (read their reports, not their code). Reading the certificate scripts to learn the region and the quantities certified is allowed; computing with them is not.

If a test needs a paper, do not read it and do not ask for uploads; list it under "Not tested".

## 3. Pitfalls

- **A certificate is not a grid.** Sampling is not enough; every box needs a rigorous enclosure.
- **Faddeev's function:** reach ≤ 10⁻¹² against its functional equations before using it (26c's checks are a good model).
- **Branch cuts** in Li₂ and the logarithms at the conjugate saddle (`docs/checking-pitfalls.md`).

## 4. Deliverables

- `psi_star/stress27/`: one script per block, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v27.md` in the format of round 23, with sections **Readings**, **Proposed changes to the text** (for the paper; do not edit `main.tex`) and **Not tested**.
- Work on a branch `stress-test-v27`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 5. Context

`docs/addendum-v179.md`, `v182`, `v230`, `v232`, `v267` … `v270`; `papers/zfamily-1-exact-formula/main.tex`; `docs/psi-star-stress-test-v23b.md`, `-v24a.md`, `-v26c.md` (reports only); `docs/lean-review.md`; `docs/checking-pitfalls.md`.
