# Scripts of addendum v39 (the sign twist at the fixed point z = −1, y = −q^{1/2}, on both sides of the real axis)

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 s1_twist.py` (about 3 minutes, 20 digits); `fit_log.txt` is the output of `python3 s2_fit.py` (about 1 minute).

- `s1_twist.py [a b] [digits]`
  - a: above the axis, three τ: the law w = N + M·w(r̃); trace and determinant of E = M·M′; the homogeneous solution D₊; the doubled law; the solvability condition; the solution w_c; the scalar f from both components and at −1/τ.
  - b: below the axis, three τ: trace and determinant of E; the solvability condition; w_c in the continued law; M·V(R̃) = ρ·V(R).
- `s2_fit.py`: exploratory least-squares fit of power-series solutions in R below the axis (degrees 4, 6, 8).
- `p1_proof.py [a b]`: the steps of the proof of Proposition T; output in `proof_log.txt` (about 1 minute).
  - a: the two series identities 𝐡·diag(1, −1)·V(R̃) = (1 − i)(1, i)ᵀ and swap·M̃·(1, i)ᵀ = V(R)/R, 30 digits.
  - b: the factorisation of M(τ) below the axis through the modulus 1/τ, the closed forms of the constants and of ρ, and det M.
- `twist.py`: `uv` (the series), `NM` (the kernel integrals N and the matrix M of state integrals at a modulus in either half-plane), `nahm`, `Dplus`, `Vlow`.
- `other.py`: from v38 (only its dilogarithm and break points are used). `common.py`, `a1_formula.py`: from v30, unchanged.

- `check_further_v39.py` (Claude Opus, 9 Dec 2026): further independent check; output in `check_further_v39_log.txt`.
