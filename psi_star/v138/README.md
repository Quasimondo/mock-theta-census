# psi_star/v138

Script of `docs/addendum-v138.md` (Theorem 132: for k = 4 the array K°(i, m) = P_{i+m+1,2i+1} has rank two; Lemma P111; Corollary 16; with another model).

- `odd.py` — exact (Laurent polynomials in Q with integer coefficients, polynomials in w; nothing is truncated). 1. K° against the sum of v136, the reflection, the basis rows at i = 0, 1. 2. The telescoping certificate with two parameters of Lemma P111 (c). 3. The system (A°), (B°), (a°), (b°) of Theorem 132 on the finite sums, with the terms at negative i. 4. A_m, B_m from the recurrences against the rows i = 0, 1, rank two, the values A₂, B₂, A₃, B₃ and P_{4,1}.
- `run_log.txt` — complete output (under a second).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v140/check_v137_140.py` (one script for v137–v140; one second; log `psi_star/v140/run_log_check_v137_140.txt`); see the note at the top of the addendum.
