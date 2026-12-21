# Addendum v255 scripts (`psi_star/v255/`)

Numerical checks for `docs/addendum-v255.md` (Theorem 284, Corollaries 115, 116, Observation M103): the uniform volume rule at odd X. Written by Claude Opus 5.5; **not yet checked by a second instance**. The proofs do not use the script.

## Files

- `odd_uniform.py`: 5 checks: the two exact decompositions of S_X; the relative errors of the three state integrals at odd X = 51 … 401; the sharpened kernel bound and the bound of Theorem 284; X(S_X/Π − 1) → K(a); the boundary layer a = c/X. Uses `../v254/faddeev.py`.
- `run_log.txt`: output of `python3 odd_uniform.py` (about 3.5 minutes).

## Usage

```bash
python3 odd_uniform.py
```

Requires `numpy`, `scipy`, `mpmath` and `python-flint`.
