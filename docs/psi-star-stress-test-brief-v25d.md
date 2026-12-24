# Brief: stress test, round 25d: the z-family, what rounds 24c and 24d left (v233; v234, v237; the paper Part I)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **25d**; round 25 is described in `docs/psi-star-stress-test-brief-v25a.md` §0. Run it in a fresh session.

## 1. Why these items

- **v233** (ψ₁ and ψ₀ at every root of unity of odd order, where the amplitude vanishes): on the list "not yet stress-tested". Lean has Theorem 244, Corollary 98 and Lemmas P306, P307.
- **Round 24c, "Not tested":** v234 Observation M97 (b) (W_j = A(h/m; ζ^j) for all j), v237 Observation M99 (b) (the moving-z growth at h ≡ ±2), the 𝔭₅-adic valuations of M99 prime by prime (24c tested only the norm), and m > 35 in the growth statements (the pitfall suggests m ≤ 45).
- **Round 24d, "Not tested":** Theorem 2.3 of the paper (`papers/zfamily-1-exact-formula/main.tex`) at complex x for a near 0 and 1; Theorem 2.5 at a = 0.01, X ≥ 100 and a = 0.05, X = 200 (24d's double-precision line through w₀ failed there); Section 11 (Theorem 2.6) read line by line, and Theorems 2.1, 2.2, 2.6 recomputed; a spot-check of the concordance (the ten entries against the addenda).

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v231` … `v246`, `census3/psi1_amp.py`, the paper's `anc/` and `review/`, or `psi_star/stress24c`, `stress24d` (reports may be read).

## 3. Pitfalls

- **Near a = 0 the critical point w₀ approaches Im w = π** (24d): use the paper's five-piece contour 𝖢, or mpmath at 30+ digits, not a straight line in double precision. Cross-check every value against Theorem 2.4 at real x.
- **Step size:** the kernel 1/(1 + e^{w/x}) and Φ_b vary on the scale x; a fixed step fails at large X (24d found errors up to 50 % at X ≥ 200 with step 0.02).
- **Saddle branches:** z·dA/dz must be taken along y = y(z) (24c's first version held y fixed and missed by a factor 0.6–1.6).
- **Valuations:** compute in ℤ[ζ_m] exactly (resultants or an explicit prime ideal), not from floating norms.

## 4. What to test, in order of priority

**Priority 1.**
- **The paper, Theorem 2.5 at the edge a → 0:** X|ρ₁|, Xρ₂, |E_J| at a = 0.01, 0.02, 0.05 for X up to 400, with a contour that works; does C(a) grow like a power of 1/a, and how?
- **The paper, Theorem 2.3 (ii) at complex x** for a = 0.02, 0.05, 0.95, 0.98, arg x = π/12, π/6, π/3.
- **The paper, Section 11:** read Theorem 2.6 and its proof line by line; recompute Theorems 2.1, 2.2, 2.6 at three new points each; spot-check the concordance.

**Priority 2.**
- **v233:** Theorem 244 and Corollary 98 at m = 3, 5, 7, 9, 15, 25 and all h, including the points where A vanishes (z = 1, 5 | m, h ≡ ±2), to small t with fits.
- **v234 M97 (b)** numerically for odd m ≤ 45; **v237 M99 (b)**; the valuations of M99 prime by prime above 5.
- **The growth statements of v231, v236, v237, v241 at m = 45** (one or two h each).

**Priority 3.** Anything in v233 not covered above, and the remarks of v233 §3.

## 5. Deliverables

- `psi_star/stress25d/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v25d.md` in the format of round 23, with sections **Readings**, **Proposed changes to the text** (for the paper; do not edit `main.tex`) and **Not tested**.
- Work on a branch `stress-test-v25d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v231.md` … `v237`, `v241`; `papers/zfamily-1-exact-formula/main.tex` and `review/review-opus.md` (read the review only after your tests); `docs/psi-star-stress-test-v24c.md`, `-v24d.md` (reports only); `docs/lean-review.md`; `docs/checking-pitfalls.md`.
