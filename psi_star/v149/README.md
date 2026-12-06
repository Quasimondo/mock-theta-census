# psi_star/v149

Script of `docs/addendum-v149.md` (Theorem 144: Observation M34 (a) of v148 for every kappa; Lemmas P126 to P130; Corollary 25).

    python3 proof.py               # default: ORD = 160 (order in Q), kappa <= 24; 4 seconds; log: run_log.txt
    python3 proof.py 300 40        # 14 seconds; log: run_log_300.txt

Needs python-flint. Exact arithmetic. Each step of the proof is checked on its own:

| Part | What |
| --- | --- |
| 1 | Lemma P126: the expansion of Theta against the product; CT[Theta H_m z^N] from the coefficients of Theta |
| 2 | the identity (C) between products, as polynomial identities |
| 3 | Lemma P127 (i), (ii): x_m from the definition; the two-term recurrence |
| 4 | Lemma P127 (iii) |
| 5 | Lemma P128 (i): the q-Mehler formula at t = s, u = sw, coefficient by coefficient |
| 6 | Lemma P129: the transform of the three-term relation, with random starting values |
| 7 | Lemma P128 (ii) and the relation for G_i |
| 8 | Lemma P130: the points of the cones of P_1, P_3 against the terms a >= b >= 0 of the double sums, one by one, with signs and weights |
| 9 | Theorem 144 against the lattice values from the cone sums and the three-term relation |
| 10 | Corollary 25 (Lemma P80 of v102 against Theorem 144) |
| 11 | the second form of x_m (section 6, Remark 2) |

    python3 check_v149.py [N]      # independent check by the second model (Claude Opus); N = 160: 26 seconds, N = 300: 5 minutes

`check_v149.py`: own code, every lemma of §2 to §4 and Corollary 25, Lemma P130 point by point, Theorem 144 through the double sums for kappa <= 24; logs `run_log_check_v149.txt`, `run_log_check_v149_300.txt`.

`check_chen_yin.py` (Claude Opus, 6 Dec 2026; under a second): Lemma 2.5 and (2.15) of Chen–Yin, arXiv:2610.00967, exactly below q^160; log `run_log_chen_yin.txt`. Pointer in v149 §7 item 2.
