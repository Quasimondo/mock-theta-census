# Scripts of addendum v35 (lines that do not pass through 0: all y, the fixed point of S; the inverse matrix)

Python 3 with mpmath, numpy and sympy. Run from inside this folder. `run_log.txt` is the output of `python3 e1_scalar.py`, `python3 h2_ext.py`, `python3 u1_series.py 40`, in this order (about 4 minutes).

- `h2_ext.py [a b c]`
  - a: Theorem Y′ at 13 cases, 20 digits: the tail Σ_{n≥k} of the series against ν·[J_k − …] with the kernel integral over a line of the strip k; the test whether κ + kx lies in the sector Σ(x), and one case inside it (no line).
  - b: at six points: Theorem 26 (S) with the shifted lines; the frame under the lattice shift (all rows); the scalar identity; Theorem 27, conj W(Q′)·W(Q)·𝐀_lat(Q) against the unit matrix.
  - c: y = −q^{1/2} in double precision: the first row of 𝐒_y against the 20-digit quadrature and its Fourier modes on circles in x around 0.5 and 1.
- `e1_scalar.py`: the exponent identity in the proof of Theorem 27, exact.
- `u1_series.py [N]`: exact coefficients of U(z; r) = Σ zⁿ r^{n(n+1)} (−r; r²)ₙ at z = ±1/r, ±1, ±r.
- `lines.py`: the height of a point over a direction, the window of admissible heights for the strip k (`window`), the choice of the line (`choose`), the integral over it (`gline`, break points on a uniform grid), the kernel integral J_k (`Jk`), 𝐒_y with these lines (`Smat2`), the sector test (`in_sector`).
- `geny.py`: from v34, unchanged. `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged.
- `check_v35_lemmaE.py` (Claude Opus, 14 Dec 2026): independent check of Lemma E′ (added 2 Dec); output in `run_log_check_v35_lemmaE.txt`.
