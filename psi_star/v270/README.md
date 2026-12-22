# Addendum v270 scripts (`psi_star/v270/`)

For `docs/addendum-v270.md` (Lemma P365, Theorem 302, Corollary 137): the growing integral at an angle for 0.95 ≤ a ≤ 1, the point z = 1 included. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (see the check note at the top of the addendum).

## Files

- `certify_z1.py`: **the certificate of Lemma P365.** Imports `psi_star/v267/certify_contour.py` and uses its functions `certify_core`, `certify_2d`, `certify_point` unchanged; replaces the root W₀ by its analytic branch (so that a box may contain a = 1) and the right-hand end of the contour by the line continued to the height −1 and the ray r − i. 20 boxes of width 0.0025. Writes `z1.json`. Log: `run_log_certify.txt`.
- `check_z1.py`, `run_log_check.txt`: four numerical checks in floating point (the contours sampled; Theorem 302 against quadrature at 18 points, a = 1 among them; F from its q-series against T_grow + 1/(1 − 2z) at a = 0.97, 0.995, 1; a failure test). 10 s.

## Check files (Claude Opus 5.5)

- `check_v270.py`: the independent check (4 checks, 70 seconds; check 1 reruns the certificate at 128 bits).
- `run_log_check_v270.txt`: its output.
