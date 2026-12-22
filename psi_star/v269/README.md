# Addendum v269 scripts (`psi_star/v269/`)

For `docs/addendum-v269.md` (Lemma P364, Theorem 301, Corollary 136): the growing integral at an angle, completed for 0.05 ≤ a ≤ 0.99 and 0 ≤ arg x ≤ 60°. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (see the check note at the top of the addendum).

## Files

- `certify_window.py`: **the certificate of Lemma P364 (b).** The script of `psi_star/v268/` with the two inequalities of a window of angles [e1, e2] (Im(e^{−i e}D) ≥ 0.05·min(d², d) for e = e1 and e = e2) in place of Im D ≥ c·m, Re D ≤ 0, and the ray of zeros of the angle e2. Windows [15°, 30°] and [30°, 60°], 0.05 ≤ a ≤ 0.30, 2 s. Writes `windows.json`. Log: `run_log_certify_window.txt`.
- `certify_high.py`: **the certificate of Lemma P364 (c).** Imports `psi_star/v267/certify_contour.py` and runs its function `box` on 16 boxes of width 0.0025 for 0.95 ≤ a ≤ 0.99. Writes `high.json`. Log: `run_log_certify_high.txt`.
- `check_theorem3.py`, `run_log_check.txt`: four numerical checks in floating point (the window contours sampled, also at angles inside the windows; the contours for a ≥ 0.95 sampled; Theorem 301 against quadrature at twenty points; a failure test). 14 s. It reads the two json files and imports `certify_window.py`.

## Check files (Claude Opus 5.5)

- `check_v269.py`: runs `../v268/check_v268.py`, the independent check of v268 and v269.
- `run_log_check_v269.txt`: its output.
