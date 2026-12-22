# Addendum v262 scripts (`psi_star/v262/`)

Checks for `docs/addendum-v262.md` (Lemma P356, Theorems 294, 295, Corollaries 128, 129, Observation M108): the kernel term of Theorem Z near z = 1 is 1/(1 − 2z), and the volume rule through the crossover. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v262.py`; see the check note at the top of the addendum). The proofs do not use the script.

## Files

- `crossover.py`: 6 checks. (1) the constant of Lemma P356; (2) Theorem 294 for a = 1/X, 3/X, 0.01, …, 0.1 and X = 100, …, 800, with J on the real line and I on the line through its saddle (not the contour of the proof); (3), (4) Theorem 295 at even and odd X, from the exact sums in ball arithmetic, through the crossover a = (log X/(2 log φ) + u)/X and at a = 0.03, 0.08; (5) the bound of Corollary 129; (6) Observation M108, a = 0.2, …, 0.95.
- `run_log.txt`: output of `python3 crossover.py` (78 seconds).

The state integrals come from `psi_star/v254/faddeev.py` (Claude Opus 5.5).

## Check files (Claude Opus 5.5)

- `check_v262.py`: the independent check (5 checks, about 6.5 minutes).
- `run_log_check_v262.txt`: its output.
