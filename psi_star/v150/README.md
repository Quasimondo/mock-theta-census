# psi_star/v150

Script of `docs/addendum-v150.md` (Theorem 145: the six rules of k = 2 are the negative cone sums; Lemmas P131 to P134; Corollary 26).

    python3 k2.py                  # default: ORD = 300 (order in Q); 10 seconds; log: run_log.txt

Needs python-flint. Exact arithmetic. Each step of the proof is checked on its own:

| Part | What |
| --- | --- |
| 1 | Lemma P131 (i): the q-Hermite series with weights Q^(kappa^2/4 - j kappa/2) against H_j times the theta series Xi, coefficient by coefficient |
| 2 | Lemma P132: T_0(m), T_1(m) from their definition against the table (T_1 .. T_4 of Rogers' identities) |
| 3 | T_1 T_2 - Q T_3 T_4 = (Q)_inf^2 and Lemma P133 |
| 4 | Theorem 118 (Rogers' identities) as used |
| 5 | Lemma P131 (iii): the six single sums over the lattice values against the double sums Gamma_{j,eps} |
| 6 | Theorem 145: the six rules, by the formulas of Theorems 111, 114 from the lattice values, against the cone sums of k = 2 |
| 7 | Lemma P134: for P = 3, 5, 7, 9, 11 and every component, the terms a >= b >= 0 of the double sum against the points of the cone, one by one, with signs and weights |

Independent check (Claude Opus, 6 Dec 2026): `check_v150.py` (own code, exact; `python3 check_v150.py 300`, 7 seconds; log `run_log_check_v150.txt`): Lemmas P131–P134 and Theorem 145 each on its own, with controls; see the note at the top of the addendum.
