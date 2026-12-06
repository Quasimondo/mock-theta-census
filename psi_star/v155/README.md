# psi_star/v155

Script of `docs/addendum-v155.md` (Lemma P148, Observation M37: the method of v154 for k >= 2, a negative result).

- `rows.py` (python-flint, exact). Arguments `[ORD] [KMAX]`, default `60 4` (1 second); `python3 rows.py 120 5` takes 2 seconds.
  Parts: 1 the bracket of L(sz) + L(s/z) against the negative cone sums; 2 k = 1: the bracket of F = S + L(sz) + L(s/z) against the finite sum of Corollary 29 of v154; 3 k = 2: Lemma P148 for f = F from the characters, the weights Y_kappa(r, rho) and the polynomials pi_kappa; 4 Observation M37 (a): the bracket of F for k >= 2 is not a polynomial; 5 Observation M37 (b): the partner made of partial theta functions.
- `run_log.txt`: the default run. `run_log_120_5.txt`: `python3 rows.py 120 5`.

Independent check (Claude Opus, 6 Dec 2026): `check_v155.py` (own code; `python3 check_v155.py 240 5`, 5 seconds, results below Q^120 for k <= 5; log `run_log_check_v155.txt`); see the note at the top of the addendum.
