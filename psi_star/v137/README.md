# psi_star/v137

Script of `docs/addendum-v137.md` (Theorem 131: for k = 4 the array K(i, m) = P_{i+m,2i} has rank two; Lemmas P109, P110; Corollary 15; with another model).

- `system.py` — exact (Laurent polynomials in Q with integer coefficients, polynomials in w; nothing is truncated). 1. K against the sum of v136, the reflection. 2. The contiguous relations (C1) to (C3) of Lemma P110. 3. The polynomials R_d, S_d, the recurrence (R) and the two telescoping certificates of Lemma P109 (d). 4. The system (A), (B), (a), (b) of Theorem 131 on the finite sums, with the terms at negative i. 5. C_m, D_m from the recurrences against the direct sums, rank two, the symmetric form, the case m = 2, (C4).
- `run_log.txt` — complete output (under a second).

Run from inside this folder.

Independent check (Claude Opus, 6 Dec 2026): `psi_star/v140/check_v137_140.py` (one script for v137–v140; one second; log `psi_star/v140/run_log_check_v137_140.txt`); see the note at the top of the addendum.
