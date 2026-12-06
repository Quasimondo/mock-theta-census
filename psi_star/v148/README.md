# psi_star/v148

Script of `docs/addendum-v148.md` (Observations M34, M35, Lemmas P123 to P125, Corollary 24).

    python3 corr.py                # default: M = 400 (order in s), kappa <= 40; 30 seconds
    python3 corr.py 600 60         # part 1 for kappa <= 60 below Q^298; 67 seconds

Needs python-flint; part 3 uses mpmath.

| Part | What |
| --- | --- |
| 1 | Observation M34 (a): u_{-kappa} = -(1/2) Q^(kappa/2) CT[Theta E H_kappa L(sz)], the lattice values from the cone sums of k = 1 and the three-term relation; Lemma P123 (ii): CT[Theta E z^N] = tau(N) - tau(N-2); the double sums over a, b >= 0 for P_1 and Q P_3 below Q^1000 |
| 2 | Observation M34 (b): S(z) - Pi(z)/E(z) = -(L(sz) + L(s/z)) |
| 3 | Lemma P124 (ii) (Kronecker), the partial fractions of 1/((x)_inf (Q/x)_inf), the poles of S: mpmath, 30 digits |
| 4 | pi = -c + pi~, pi~(1) = 2^kappa - F_{kappa+1}, the lowest term; the Mehler formula for the Rogers-Szego polynomials at Q |
| 5 | Observation M35 (a): the dual sequence of pi~ |
| 6 | Observation M35 (b): the single sums of k = 2 with c, pi, pi~ |

`run_log.txt` is the default run, `run_log_60.txt` the run `python3 corr.py 600 60`.

    python3 failed.py              # 8 seconds; log: run_log_failed.txt

`failed.py` keeps two computations of section 6, Remark 1 of the addendum: (A) the fit of the dual sequence of c + pi~ by a region of the pentagonal index with linear bounds, which fails (the best constants leave 848 of 1215 monomials wrong for 12 <= r <= 30); (B) a relation with step 5 for the sums lambda_N = sum gamma_n s^n tau(n+N), which holds but was not connected with (gamma) of Lemma P125.

    python3 check_v148.py          # about seven minutes; log: run_log_check_v148.txt

`check_v148.py` is the independent check by the second model (Claude Opus), own code: M34 (a) and (b) (moment form) for kappa <= 9 below Q^20 by direct expansion, Lemma P123 (ii), Corollary 24 below Q^600, Lemma P125 (gamma), Lemma P124, section 4 and M35 (a) for 12 <= r <= 61, with controls. Needs python-flint, scipy, mpmath.
