# psi_star/v158

Script of `docs/addendum-v158.md` (Lemmas P153, P154, Theorem 152, Corollary 31).

- `closed.py` (python-flint, exact). Argument `[ORD]`, default 120 (about 8 seconds); `python3 closed.py 200` takes about 25 seconds.
  Parts: 1 Lemma P153 (the relation for the coefficients of R, the product Theta'' R coefficient by coefficient, Jacobi's series for (Q)_inf^3); 2 Lemma P154 (the telescoping identity as rational functions, the sums sigma_i from their definition, the partial fractions); 3 Theorem 152 (the kernel for k = 2 and k = 3: the closed forms against the kernel computed by division, and Theta'' times the closed form against the numerator).
- `run_log.txt`: the default run. `run_log_200.txt`: `python3 closed.py 200`.

Independent check (Claude Opus, 6 Dec 2026): one script for v157 and v158, `../v157/check_v157_158.py` (log `../v157/run_log_check_v157_158.txt`); see the note at the top of the addendum.

Stress test, round 20 (Gemini Neon (high), 10 Dec 2026): `stress_v20_neon.py` (standalone, zero repo imports; covers all 74 results across `v143`–`v158`, 190.3 s) and `run_log_stress_v20_neon.txt`; report `docs/psi-star-stress-test-v20_neon.md`.
