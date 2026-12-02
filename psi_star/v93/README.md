# psi_star/v93

Scripts for `docs/addendum-v93.md` (the member y = q on the lattice: the second cone sum; the law of v86 as a period relation).

- `m9.py [order]` (python-flint, exact integer power series; order 3000 in 15 seconds), output `run_log_m9.txt`: Observation M9, P₃ = −Ĝ(−1/Q)/Q, all coefficients below the order.
- `period.py` (mpmath, 22 digits, 90 seconds), output `run_log_period.txt`:
  1. Observation M10: the coefficients of the law of v86 at a = ½ and a = ½ + x against the matrix N;
  2. the relation g(x) − N·g(−1/x)/x = ψ(x) with g from the double sums of v92 and ψ from the kernel integrals;
  3. Lemma P70 and Corollary 2 (c): 2g = ψ(x) + N·ψ(−1/x)/x, and the same against the two cone sums.

`period.py` uses `psi_star/v55/k1_below.py` and `psi_star/v56/y1_below.py` for the integrals below the axis.

Run: `python3 m9.py 3000 > run_log_m9.txt; python3 period.py > run_log_period.txt`.
