# Addendum v259 scripts (`psi_star/v259/`)

Checks for `docs/addendum-v259.md` (Lemma P352, Theorems 289, 290, Corollaries 121–123): the state integral I(u) on the lattice b·ℤ + b⁻¹·ℤ. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v259.py`, 5 checks, with the independent Φ_b of `../v258/phib_indep.py`; `run_log_check_v259.txt`)

## Files

- `lattice.py`: 11 checks. The identities (R1)–(R5) as integer power series to order 240; the modular matrices of the Rogers–Ramanujan pair; the four D's and Theorem 289 from the q- and p-series of Theorem C (v12); the lattice coefficients λ_{m,n}; Theorem 289 at x = 1/X by quadrature (state integrals from `psi_star/v254/faddeev.py`, imported unchanged); the zeros of c_X(k/X) for odd X ≤ 75; the two relations between fifth-order mock theta functions without the kernel integral.
- `run_log.txt`: output of `python3 lattice.py` (6 seconds).

The proofs of the addendum do not use the script, except that the classical identities are quoted from memory and are verified here, and the table of Corollary 122 is computed here.

## Check files (Claude Opus 5.5)

- `check_v259.py`: the independent check (5 checks, about 7 minutes).
- `run_log_check_v259.txt`: its output.
