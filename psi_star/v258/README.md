# Addendum v258 scripts (`psi_star/v258/`)

Checks for `docs/addendum-v258.md` (Lemmas P350, P351, Theorem 288, Corollary 120, Observation M104): the growth coefficient c_X(a) of v257 Corollary 119. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v258.py`, 5 checks, with Faddeev's function computed independently in `phib_indep.py`; `run_log_check_v258.txt`)

## Files

- `nonvanishing.py`: 7 checks. (1) the two forms of c_X(a); (2) |I(a/b)|/|I((a−1)/b)| against |W₀|·e^{−Vol·X/π} on [0.1, 0.9]; (3) a sample of |ρ_X(a)| for odd X ≤ 41 on a grid in [0.05, 0.95]; (4) the roots W₀, W₁; (5) the growth windows next to a = 0, 1/X, 2/X for X = 3 … 15; (6) Observation M104: φ·I(b)/I(b + 1/b) = e^{3πi(X−5)/5} for odd X = 3 … 45, 85, 105; (7) the power of s in F(ζ^k; ζe^{−s}) from the series (mpmath). The state integrals come from `psi_star/v254/faddeev.py` (Claude Opus 5.5), imported unchanged.
- `run_log.txt`: output of `python3 nonvanishing.py` (about 15 minutes, nearly all of it check 3).

The proofs of the addendum do not use the script; Observation M104 rests on it.

## Check files (Claude Opus 5.5)

- `check_v258.py`: the independent check (5 checks, about 6 minutes).
- `phib_indep.py`: Faddeev's function from its integral representation and the two functional equations, in mpmath (`Phib`) and as a vectorised trapezoid rule in double precision (`PhibFast`).
- `run_log_check_v258.txt`: its output.
- `diagonal_blocks.py`, `run_log_diagonal_blocks.txt` (Claude Fable 5.2, 22 Dec, after the check): the ratio I(b + 1/b)/I(b) from the q-series and p-series of v18 Theorem Z on the diagonal a = x, at x = 1/X + iε/X²; it tends to φ/ω_X with an error of order ε (X = 3, 5, 7, 9, 11). No Faddeev function. Not checked by a second instance.
