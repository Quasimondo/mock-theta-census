# Addendum v267 scripts (`psi_star/v267/`)

For `docs/addendum-v267.md` (Lemma P362, Theorem 299, Corollary 134): the growing integral I((a−1)/b) for x → 0 at an angle up to 60°, 0.30 ≤ a ≤ 0.95. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v267.py`; see the check note at the top of the addendum).

## Files

- `certify_contour.py`: **the certificate of Lemma P362.** Ball arithmetic (python-flint 0.9.0, Arb). For 65 boxes of a it fixes the direction of the line through the saddle and the height of the left ray, and certifies on the contour Im D ≥ 0.05·min(d², d) and Re D ≤ 0, and the geometric facts (outside the wedge of 60°, inside the strip where needed). Near the saddle by the sign of d²·V″; elsewhere by mean value enclosures with adaptive bisection; on the two infinite rays by one point and monotonicity. `python3 certify_contour.py` (seconds) writes `contours.json`; `python3 certify_contour.py a_lo a_hi angle` tries another range.
- `run_log_certify.txt`: its output. `contours.json`: the table of the 65 contours (direction, height, case, ranges).
- `check_theorem.py`, `run_log_check.txt`: four numerical checks in floating point (the contours sampled; the enclosures against sampled values; Theorem 299 against quadrature over the contour at |x| = 1/40, 1/80 and three angles; the same integral over a second contour). 23 s. It imports `certify_contour.py` and reads `contours.json`.

## Check files (Claude Opus 5.5)

- `check_v267.py`: the independent check (4 checks, 36 seconds; check 2 reruns the certificate at 128 bits).
- `run_log_check_v267.txt`: its output.
