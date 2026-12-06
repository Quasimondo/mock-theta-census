# psi_star/v153

Script of `docs/addendum-v153.md` (Theorem 148: Observation M15 for every series A_alpha of every k; Corollary 28: Observation M15 in full; Lemmas P141 to P144).

    python3 afamily.py             # default: KMAX = 4, ORD = 30; 3 seconds; log: run_log.txt
    python3 afamily.py 7 50        # 31 seconds; log: run_log_7_50.txt

Needs python-flint. Exact arithmetic. Each step of the proof on its own:

| Part | What |
| --- | --- |
| 1 | Lemma P141: the divided difference of the q-Hermite polynomials, and the moments with the raised index, as polynomial identities |
| 2 | Lemma P142: the theta series at rho' = k+1-rho against those at rho at the argument z/s; the sum over rho and i from its definition (E_i, the numerators of M(k+1,2k+1), partial sums of theta coefficients) against w_c(n) |
| 3 | Lemma P143: the double sums calW(a) against the cone sums; calW(P - a) - calW(a) as series; w_c(0) |
| 4 | Lemma P144: the values m_n(1/Q) from the closed form of phi_alpha; the telescoping step |
| 5 | Theorem 148 from the definitions: lattice values of all indices by the three-term relation from the cone sums of k = 1, the sums M^3_rho[phi_alpha], the matrix C, against the cone sums of k and the polynomial |

Independent check (Claude Opus, 6 Dec 2026): `check_v153.py` (own code; `python3 check_v153.py 72 2,3,4,5`, 44 seconds; log `run_log_check_v153.txt`); see the note at the top of the addendum.
