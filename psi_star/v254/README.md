# Addendum v254 scripts (`psi_star/v254/`)

Verification for `docs/addendum-v254.md` (Lemma P344, Theorems 282, 283, Observation M102): F(z; q) at the odd roots of unity e^{2πi/X}. Written by Claude Opus 5.5; **not yet checked by a second instance**.

## Files

- `odd_roots.py`: 8 checks: the block multiplier 2z^X; the radial behaviour on and inside |z| = 1 (Stokes line θ_c); the reduction of the dual series and the saddle data; Theorem 282 by quadrature (25 cases, X = 3 … 15); Lemma P344; Theorem 283 in ball arithmetic (X = 101 … 1601).
- `faddeev.py`: Faddeev's function and the state integrals I, J at real x = 1/X for X of either parity (from `psi_star/v252/check_v252_part2.py`, with the functional equation written for any X).
- `run_log.txt`: output of `python3 odd_roots.py` (about 7 minutes).

## Usage

```bash
python3 odd_roots.py
```

Requires `numpy`, `scipy`, `mpmath` and `python-flint`.
