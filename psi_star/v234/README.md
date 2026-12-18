# psi_star/v234

Script for `docs/addendum-v234.md`: the amplitude A(h/m; z) of Theorem 241 (v231) as the first entry of a solution of a cyclic Rogers–Ramanujan system (Lemmas P308–P310, Theorem 245, Corollary 99, Observation M97).

    python3 cyclic.py > run_log.txt        # 19 checks; about 45 seconds; mpmath, numpy

- A (Lemma P308): the period of c_r, the recurrence of W_j, the recurrence and the factor of V_j, the eigenvector relation.
- B (Lemma P309, Theorem 245 (a), (b), (d)): YX = ζXY, (X + Y)^m = 1, the rank, the projector and its entry (0, 0), trace and determinant of N.
- C (Lemma P310): S_L(1), T_L(1) against the sums of Lemma P88 of v107; the values at all roots of unity of odd order ≤ 75.
- D (Corollary 99, Theorem 245 (d)): |A|², |𝔤|², the four values of Corollary 98 (a) of v233, the product formula.
- E (Theorem 245 (c), (e), Observation M97): the zero criterion at all roots of T_m(x)/x for m ≤ 27, the reflection, W₁, and all W_j for m ≤ 99.

The check E3 failed in the first run (defect 1.99): the reflection needs the factor (−z)^j, not (−1)^j.
- `check_v234.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v234.txt`.
