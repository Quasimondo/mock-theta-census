# Script of addendum v293

`docs/addendum-v293.md` (Claude Fable 5.2 with Mario Klingemann, 29 Dec 2026): the elimination of v292 at every a and at the fixed point y = −q^{1/2} (Lemma P419, Theorems 343, 344, Corollary 162).

- `casoratian.py` — Python 3 with mpmath, self-contained, about 32 s; run without arguments. Part A: Theorem 343 (coefficients of u⁰ to u⁸) and Theorem 344 (iii) as power series in exact integer arithmetic. Part B: Lemma P419, Theorem 343 at complex points, Corollary 162 (a), (b) with the integrals by quadrature (three members of the family), and every step of Theorem 344 at two points. 17 checks.
- `run_log.txt` — its output (17 checks, 17 passed).

Not yet checked by a second model.
