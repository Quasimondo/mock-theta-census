# psi_star/v156

Script of `docs/addendum-v156.md` (Theorem 150, Lemmas P149, P150, Corollary 30: Observation M36 (a) of v151 for every k).

- `theta.py` (python-flint, exact). Arguments `[KMAX] [ORD] [PERIODS]`, default `8 100 2` (5 seconds); `python3 theta.py 12 200 3` takes about 70 seconds.
  Parts: 1 the numerator N vanishes at s^m; 2 the three divisions of Lemma P149 and the orders of the quotient; 3 the kernel as Lambda2 N2, against Lambda N' and against the definition with the polynomials Y_kappa; 4 the orders of the coefficients xi_d; 5 the two quasi-periodicities, coefficient by coefficient; 6 Theorem 150; 7 the order of the polynomials Y_kappa(r, rho) (Corollary 30 (d)).
- `run_log.txt`: the default run. `run_log_12_200.txt`: `python3 theta.py 12 200 3`.

Independent check (Claude Opus, 6 Dec 2026): `check_v156.py` (own code; 99 seconds; log `run_log_check_v156.txt`): the coefficients of N/Theta'' by quadrature against the definition, Theorem 150 on them, Lemma P149 (ii), (RN), Theorem 150 exactly at low order, Corollary 30 (d); see the note at the top of the addendum.
