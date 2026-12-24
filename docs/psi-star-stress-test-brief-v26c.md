# Brief: stress test, round 26c: the z-family and g₃, what 25c and 25d left (v231–v243, the paper Part I)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **26c**; round 26 is described in `docs/psi-star-stress-test-brief-v26a.md` §0. Run it in a fresh session.

## 1. Why these items

From the sections "Not tested" of `docs/psi-star-stress-test-v25c.md` and `-v25d.md`:

- **v243 Theorem 262 and Lemma P328 (c)** (χ, ρ over ℤ[ω₃]; the Eisenstein resonance): not tested in 25c.
- **v243 Theorem 261 (a), (b), (d)** (the κ-optimality certificates for σ\*, Euler, H) and **(f)** (negative bases b ≤ −2): 25c recomputed only (e).
- **The g₃ radial limits at cusps with ‖α‖ < 1/6 and 7 ≤ k ≤ 12** (v238 Theorem 251): they need 60-digit theta products; 25c did k ≤ 6 there. Near ‖α‖ = 1/6 the convergence degenerates; 25c saw slow convergence at ‖α‖ = 0.2 and 0.133.
- **v233 Corollary 98** (needs 𝔤 and A of v231), **v234 Observation M97 (b)**, **v237 Observation M99 (b)** and the 𝔭₅-adic valuations of M99 prime by prime, and **the growth statements of v231, v236, v237, v241 at m = 45**: not run in 25d.
- **The paper Part I** (`papers/zfamily-1-exact-formula/main.tex`): Theorem 2.5 at a = 0.95, 0.98 beyond X = 400 and at a < 0.01; Theorem 2.3 (ii) at |x| < 0.01. 25d found that sup_X X|ρ₁| ≈ 0.62/a near a = 0, from a term of the size of T_dec; test that law further (a = 0.005, 0.002; X to 4000) and whether near a = 1 the constant stays 1.15.

Most of v231–v265 is in Lean now (Corollary 96, Lemmas P300, P301, Theorem 271 (3), …; see `docs/lean-review.md`). Lean does not contain the numerical tables, the irrationality certificates of v243, or the growth constants at m = 45.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v231` … `v246`, the paper's `anc/` and `review/`, or `psi_star/stress24c`, `stress24d`, `stress25c`, `stress25d` (read their reports, not their code).

## 3. Pitfalls

- **Removable 0/0 in G at 1 + X₀^{3k′} = 0** (25c): evaluate F_Sch there, not G.
- **The contour for I((a − 1)/b) near a = 0** (25d): use the paper's contour 𝖢 (Section 8.1), not the line L, beyond X ≈ 100.
- **Valuations in ℤ[ζ_m]:** compute exactly (resultants or an explicit prime ideal), not from floating norms.
- **κ-optimality:** a minimisation on a grid is not a certificate; if you certify, use interval arithmetic on the derivative.

## 4. What to test, in order of priority

**Priority 1.**
- **v243 Theorem 262, Lemma P328 (c):** exactly for the first cases; the resonance mechanism of P328 (c) at the points the text names.
- **v243 Theorem 261 (a), (b), (d), (f):** recompute the optimal κ and the exponents with your own minimisation and an interval certificate of the minimum; (f) at b = −2, −3, −5, −7 with the linear forms computed directly, as 25c did for b > 0.
- **The paper:** Theorem 2.5 at a = 0.002, 0.005 (X to 4000) and a = 0.95, 0.98 (X to 1600); Theorem 2.3 (ii) at |x| = 0.005, 0.002.

**Priority 2.**
- **v233 Corollary 98** at m = 3, 5, 7, 9, 15, 25; **v234 M97 (b)** for odd m ≤ 45; **v237 M99 (b)** and its valuations above 5, prime by prime.
- **The growth statements of v231, v236, v237, v241 at m = 45**, one or two h each.

**Priority 3.** The g₃ radial limits at ‖α‖ < 1/6, 7 ≤ k ≤ 12 (60-digit theta products), and the rate near ‖α‖ = 1/6.

## 5. Deliverables

- `psi_star/stress26c/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v26c.md` in the format of round 23, with sections **Readings**, **Proposed changes to the text** (for the paper; do not edit `main.tex`) and **Not tested**.
- Work on a branch `stress-test-v26c`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

`docs/addendum-v231.md` … `v243`; `papers/zfamily-1-exact-formula/main.tex` and `review/review-opus.md` (read the review only after your tests); `docs/psi-star-stress-test-v25c.md`, `-v25d.md`; `docs/lean-review.md`; `docs/checking-pitfalls.md`.
