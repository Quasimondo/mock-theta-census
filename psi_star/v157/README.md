# psi_star/v157

Script of `docs/addendum-v157.md` (Theorem 151, Lemmas P151, P152, Observation M38: the homogeneous parts of the row sums for every k; Observation M31 of v145 in part).

- `homog.py` (python-flint, exact). Arguments `[KMAX] [ORD]`, default `5 40` (about 5 seconds); `python3 homog.py 7 50` takes about 20 seconds.
  Parts: 1 Lemma P151 (the solutions a_kappa, b_kappa as constant terms against two theta functions); 2 Theorem 151 (i), the left side from the definition; 3 Theorem 151 (ii); 4 Observation M38 (a): the size of the coefficients of (Q)_inf^p xi_d0; 5 Observation M38 (b): the size of the coefficients of (Q)_inf^2 and (Q)_inf^3 times the homogeneous parts; 6 Lemma P152 (the kernel coefficients as double sums of Hecke type).
- `run_log.txt`: the default run. `run_log_7_50.txt`: `python3 homog.py 7 50`.

Independent check of v157 and v158 (Claude Opus, 6 Dec 2026): `check_v157_158.py` (own code; 101 seconds; log `run_log_check_v157_158.txt`); see the notes at the top of the two addenda.
