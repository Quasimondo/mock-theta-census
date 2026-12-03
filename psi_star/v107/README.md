# psi_star/v107

Script of `docs/addendum-v107.md`.

- `finite.py [NMAX] [ORD]` — exact polynomial arithmetic (python-flint). 1. Lemma P87 (a): the finite identity with modulus 3, and every step of its proof. 2. Lemma P87 (b): the four finite identities behind Rogers' series. 3. Lemma P88: Schur's polynomial identities against the recurrence, and every step of the proof (cases A, B). 4. Theorem 118 (Rogers' identities as theta series) and Cauchy's summation as power series to Q^ORD. The last line is `all hold` or `FAILURE`.
- `run_log.txt` — complete output of `python3 finite.py` (defaults 80 and 3000; ten seconds).
