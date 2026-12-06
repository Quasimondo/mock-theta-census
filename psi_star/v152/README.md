# psi_star/v152

Script of `docs/addendum-v152.md` (Theorem 147: Observation M15 for every series B_alpha of every k; Lemmas P138 to P140).

    python3 bfamily.py             # default: KMAX = 5, ORD = 30; 7 seconds; log: run_log.txt
    python3 bfamily.py 7 50        # 80 seconds; log: run_log_7_50.txt

Needs python-flint. Exact arithmetic. Each step of the proof on its own:

| Part | What |
| --- | --- |
| 1 | Lemma P138: the recurrence of the weights psi_r at q = 1/Q against their closed form (Lemma P104 of v128); psi_r(1) = gamma_r; the telescoping step of its proof |
| 2 | Lemma P139 (i), (ii): the operator identity on random Laurent polynomials; multiplication by z + 1/z through tau; CT[Theta E H_kappa] = 2 s^kappa |
| 3 | Lemma P139 (iii) in the free module on 1, v_0, v_-1: only the three-term relation is used, so it holds for every solution |
| 4 | Theorem 147 from the definitions: lattice values of all indices by the three-term relation from the cone sums of k = 1, the sums M_rho[psi_r], the matrix C, against the cone sums of k plus the polynomial |
| 5 | Lemma P140 (prepared for the series A_alpha): the recurrence of m_j = phi_{2j+3}(x')/x' and the identity in the free module |

Independent check (Claude Opus, 6 Dec 2026): `check_v152.py` (own code; `python3 check_v152.py 50 2,3,4,5`, 33 seconds; log `run_log_check_v152.txt`); see the note at the top of the addendum.
