# Addendum v264 scripts (`psi_star/v264/`)

Exploration for `docs/addendum-v264.md` (Lemma P358, Observation M109): F(z; e^{2πix}) for x → 0 at an angle. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v264.py`; see the check note at the top of the addendum).

## Files

- `angle_map.py [N]`: for |x| = 1/N (default 60), a = 0.03 … 0.95 and arg x = 5° … 85°: F from its q-series (mpmath, 40 to 140 digits), the growing saddle T_grow, the term p·T·I(a/b) and the kernel saddle T_ker from their saddle formulas, 1/(1 − 2z), the scaled rates, and the two quotients res (with p·T·I) and res2 (with T_ker) described in the docstring.
- `run_log_angle_map_60.txt`, `run_log_angle_map_120.txt`: the outputs for N = 60 and N = 120.

Nothing in the addendum's one proved statement (Lemma P358) uses the script.

## Check files (Claude Opus 5.5)

- `check_v264.py`: the independent check (2 checks).
- `run_log_check_v264.txt`: its output.
