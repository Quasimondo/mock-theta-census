# Addendum v263 scripts (`psi_star/v263/`)

Checks for `docs/addendum-v263.md` (Lemma P357, Theorems 296, 297, Corollaries 130, 131): the kernel term i·P·e^{−πia}·J(a/b) is 1/(1 − 2z) + O(1/X) for every a in (0, 1], and the three-term formula on the side a → 1 of z = 1. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v263.py`; see the check note at the top of the addendum). The proofs do not use the script.

## Files

- `kernel_all_a.py`: 6 checks. (1) the bounds of Lemma P357 on the lines of angle 10°, 20°, 30°, 45°; (2) J computed on two lines through 0 and on the real line; (3) Theorem 296 for a = 0.06, …, 1 − 1/X, 1 and X = 100, …, 800; (4), (5) Theorem 297 at even and odd X from the exact sums in ball arithmetic; (6) the layer a = 1 − c/X (Corollary 131).
- `run_log.txt`: output of `python3 kernel_all_a.py` (154 seconds).

The state integrals come from `psi_star/v254/faddeev.py` (Claude Opus 5.5).

## Check files (Claude Opus 5.5)

- `check_v263.py`: the independent check (6 checks, about 4 minutes).
- `run_log_check_v263.txt`: its output.
