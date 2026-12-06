# psi_star/v151

Scripts of `docs/addendum-v151.md` (Theorem 146: Observation M30 (a) for every k and every row; Corollary 27: the rules of F₁(k, ℓ), A₃(k, ℓ), F₃(k, ℓ) are the negative cone sums for every k; Lemmas P135 to P137; Observation M36).

    python3 proof.py               # default: KMAX = 6, ORD = 40; 7 seconds; log: run_log_proof.txt
    python3 proof.py 8 80          # 4 minutes; log: run_log_proof_8_80.txt
    python3 kernel.py              # default: k = 1..8, ORD = 70, NMAX = 16; 74 seconds; log: run_log_kernel.txt

Need python-flint. Exact arithmetic.

`proof.py`: each step of the proof on its own.

| Part | What |
| --- | --- |
| 1 | Lemma P135 (i): the finitized character of M(k, k+1) at 1/Q times Q^((L^2-(rho-r)^2)/4) is the polynomial Y_L(r, rho); the bound of (iv) for its order, and the observed order |
| 2 | Lemma P135 (ii): the moments CT[Theta z^N H_L] from the coefficients of Theta; the expansion of z^N + z^-N in q-Hermite polynomials, as polynomial identities with exact divisions by (Q)_L |
| 3 | Lemma P135 (iii): sum_L Y_L(r, rho) mu(N, L)/(Q)_L against the coefficients of (z^-r - z^r)(vartheta_rho - vartheta_-rho), as polynomial identities |
| 4 | Lemma P136: the sum over rho with the numerators of M(k+1, 2k+1) against -z^-1 J(z) B_beta(z), coefficient by coefficient, with b_beta from its definition |
| 5 | Theorem 146 from the definitions: lattice values by the three-term relation from the cone sums of k = 1, the sums N_{r,rho}, the matrix C, against the cone sums of k |

`kernel.py`: the Laurent coefficients of the kernel calX_{r,rho}(z), summed from the definition with a cut in kappa. A cross-check, not a step of the proof (the proved bound for the order of Y_kappa covers the cut only to a low order; see the docstring).

| Part | What |
| --- | --- |
| 1 | Lemma P137 (ii) through the Laurent coefficients: all rows, all l, -2 <= n <= 16. This was the test of v150 §7 Remark 1, made before the proof was found |
| 2 | calX_{r,rho} = U_{r-1} calX_{1,rho}; Observation M36 (a), with the number of orders of Q compared |
| 3 | Theta calX_{1,rho} = (1/z - z)(vartheta_rho - vartheta_-rho) |
| 4 | Observation M36 (b): k = 3, the Ising characters |

Independent check (Claude Opus, 6 Dec 2026): `check_v151.py` (own code, exact; `python3 check_v151.py 80 5`, 22 seconds, log `run_log_check_v151.txt`; `python3 check_v151.py 60 7`, 25 seconds, log `run_log_check_v151_k7.txt`): Lemmas P135 (i)–(iii), P136 and Theorem 146, with controls; see the note at the top of the addendum.
