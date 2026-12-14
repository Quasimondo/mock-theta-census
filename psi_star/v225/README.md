# psi_star/v225

Script for `docs/addendum-v225.md`: the arc at q = −1 at the level of the sixth roots of unity (Theorem 236; statement (ii) of Corollary 88 of v221).

    python3 arc.py > run_log.txt      # about 45 seconds; 11 checks; python-flint, numpy, mpmath

- Part A (certified: ball arithmetic at grid points, Lipschitz constants proved in the addendum): Lemma P285. A1 the boundary of G″ = [−1.54, 0.75] × [−1.2, 1.2] and the winding number; A2 the point x_♭ = −1.47; A3 the point p with f(p) = 0.47·e^{iπ/3}; A4 the ray from p; A5 the statement (K) on a grid of 688 746 nodes and 9 826 values of σ; A6 the inequalities (e1) to (e7); A7 the lines and the constants.
- Part B (arithmetic): the exponents of Theorem 236 on the circle t = √V/(6√n), the ratios and signs used for the contours.
- Part C (numerical): the remainder of the series of g_i at |τ| = 0.05, σ up to 20; the coefficients p(n) against C_J(n) + S₆(n) for n up to 6402, and the terms between the cuts ⌊√n/2⌋ and ⌊0.77√n⌋; the polygon of the proof of Lemma P286 at ten values of σ, by continuation of the inverse of f.

It imports the engine of `psi_star/v214/large_orders.py` for the β_j. The contour was proposed by ChatGPT (relayed by Mario Klingemann, 13 Dec 2026) with a script for the range σ ≤ √15 in a smaller rectangle; this script is written anew for the rectangle of v222, the range to σ = 20 and a condition (K) that depends on σ.
- `check_v225.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v225.txt`.
