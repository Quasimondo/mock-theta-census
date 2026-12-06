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
