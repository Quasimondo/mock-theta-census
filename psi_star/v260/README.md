# Addendum v260 scripts (`psi_star/v260/`)

Checks for `docs/addendum-v260.md` (Lemma P353, Theorems 291, 292, Corollary 124, Observation M105): F(z; e^{2πih/k}) for a fixed odd numerator h and even k. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v260.py`; see the check note at the top of the addendum)

## Files

- `fixed_numerator.py`: 5 checks. (1) the dual series near a primitive h-th root of unity on the radial path, h = 1, …, 9; (2) the exact formula of Theorem 291 by quadrature of the three integrals at x = h/k, with Faddeev's function from `psi_star/v258/phib_indep.py` (Claude Opus 5.5, imported unchanged), seven cases; (3) (k/h)·|F_k/(𝒲_{[h]}·Π) − 1| for h = 1, 3, 5, 7, k ≤ 1616; (4) the rate, and min |𝒲_{[3]}| = √3 − 1; (5) the roots of 𝒲_{[h]}(T; p) for odd h ≤ 31.
- `run_log.txt`: output of `python3 fixed_numerator.py` (about six minutes; most of it is check 2).

The proofs of the addendum do not use the script; Observation M105 rests on check 5.

## Check files (Claude Opus 5.5)

- `check_v260.py`: the independent check (4 checks, about 3 minutes).
- `run_log_check_v260.txt`: its output.
