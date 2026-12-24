# Brief: stress test, round 27d: v254–v273 and the z-family, what rounds 23–26 left (the contour certificates P362–P365 first)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **27d**; round 27 is described in `docs/psi-star-stress-test-brief-v27a.md` §0. Run it in a fresh session.

## 1. Why these items

- **The contour certificates of v267–v270 (Lemmas P362, P363, P364 (b), (c), P365).** Lean formalises Theorems 299–302 and Corollaries 134–137 *given* these lemmas, so they are now the hypotheses on which that block rests. They are computer-assisted (`certify_contour.py`, `certify_high.py` and others in `psi_star/v267` …), and no stress test has rebuilt them (23b tested the contours' consequences, not the certificates). Rebuild them with your own interval arithmetic.
- **From 23a:** Theorem 288 at small a for X ≥ 81 (more than 10¹² cancellation on straight lines: use a bent contour or more digits); v257 Theorem 286 (the dual sum H) by itself; Corollary 122 for all a = k/X (only k = 1 was tested; Lean certifies the table for odd X ≤ 75).
- **From 23b:** v266 Observations M110, M111 as such; G at real x for a = 0.05, 0.1 at |x| ≤ 1/160.
- **From 23d:** v260 at odd k; Corollary 124 along sequences where |𝒲_{[h]}| is small.
- **From 24c, 25c, 26c:** v233 Corollary 98; v237 Observation M99 (b) and the 𝔭₅-adic valuations prime by prime (Lean has M99 (a) with the valuations 1 and 9); the growth statements of v231, v236, v237, v241 at m = 45 (Lean has Theorems 247, 259 whole); the g₃ radial limits at ‖α‖ < 1/6 for 7 ≤ k ≤ 12; v243 Theorem 261 (f) for W₂, L, ψ, φ, ν, Ψ₃ at negative bases.
- **The paper Part I** (`papers/zfamily-1-exact-formula/main.tex`): Theorem 2.4 itself at large X near a = 0, with the paper's contour 𝖢 (26c used Theorem 2.4 and did not test it there); Lemma 5.2 (ii)'s O(|x|³) and the C·2^N of Lemma 5.3 for N ≥ 2 (24d).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v231` … `v273`, the paper's `anc/` and `review/`, or `psi_star/stress23a`, `stress23b`, `stress23d`, `stress24c`, `stress24d`, `stress25c`, `stress25d`, `stress26c` (read their reports, not their code).

## 3. Pitfalls

- **A certificate is not a grid.** Rebuilding P362–P365 means interval (ball) arithmetic on boxes that cover the stated region, with the derivative or Lipschitz bounds stated; report the number of boxes, the smallest margin and where it is.
- **Contours near a = 0:** use the contour 𝖢 (Section 8.1 of the paper), not the line L, beyond X ≈ 100 (24d, 25d).
- **Faddeev's function:** 26c's checks (inversion, functional equation, series against the integral) are a good model; reach ≤ 10⁻¹² before using it.
- **Valuations in ℤ[ζ_m]:** compute exactly, not from floating norms.

## 4. What to test, in order of priority

**Priority 1.**
- **Lemmas P362, P363, P364 (b), (c), P365:** rebuild the certificates in your own interval arithmetic over the stated (a, arg x) regions; report margins. If one fails, say exactly where.
- **The paper's Theorem 2.4** at a = 0.002, 0.005, 0.01, X up to 1600, with the contour 𝖢, against the exact sum.

**Priority 2.**
- **Theorem 288** at small a, X ≥ 81 with a bent contour; **v257 Theorem 286** alone; **Corollary 122** for all k at three odd X > 75.
- **v266 M110, M111**; **v260** at odd k; **Corollary 124** along small |𝒲_{[h]}|.
- **v237 M99 (b)** and its valuations prime by prime; **v233 Corollary 98**.

**Priority 3.** The growth statements at m = 45; the g₃ radial limits at ‖α‖ < 1/6, 7 ≤ k ≤ 12; v243 Theorem 261 (f) for the six other functions; Lemmas 5.2 (ii), 5.3 of the paper.

## 5. Deliverables

- `psi_star/stress27d/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v27d.md` in the format of round 23, with sections **Readings**, **Proposed changes to the text** (for the paper; do not edit `main.tex`) and **Not tested**.
- Work on a branch `stress-test-v27d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v231.md` … `v273`; `papers/zfamily-1-exact-formula/main.tex` and `review/review-opus.md` (the review only after your tests); `docs/psi-star-stress-test-v23a.md`, `-v23b.md`, `-v23d.md`, `-v24c.md`, `-v24d.md`, `-v25c.md`, `-v25d.md`, `-v26c.md` (reports only); `docs/lean-review.md`; `docs/checking-pitfalls.md`.
