# v224: the other side of the odd-even series

Script for `docs/addendum-v224.md` (a numerical experiment).

    python3 mirror.py        # about 10 seconds; mpmath (imports the engine of ../v214)

Parts:

- A: O(1/q) = G(-1; q) term by term; the two combinations of G(i; q), G(-i; q) at -q; g(n) as a difference of two counts (n <= 30); the two neighbours of O in the family G(s; q) are Rogers's sums.
- B: at q = 1, G(-1; e^{-eps}) against (2/sqrt 5)^{1/2} e^{-pi^2/(20 eps)} sum alpha_j (-eps)^j.
- C: the coefficients g(n) for n up to 6401 against (-1)^n Re[(1 - i) Z_J(n)].
- D: G(-1; q) is not a false theta function.
- E: the series v_3, v_4 of Kalita, Kundu, Storzer, Wang (arXiv:2607.01210) are T and 1 - P: their identity (10) to q^3700, the constants of their Theorem B against the exact coefficients, and the form of the remainder at the zeros of the cosine.
- G: Observation M92: V_1(n) to 80000, its two-term formula, and the 86 triples of the same sign against the shifted places and those of El Bachraoui (arXiv:2604.08013).
- F: Corollary 90 (the two-term formula for V_4 = -p) and Observation M91 (the 33 exceptional pairs of V_4 below 12000 are at floor(t_m + 17 sqrt(3)/216)).

`run_log.txt` is the complete output (12 checks, "all checks passed: True").
- `check_v224.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v224.txt`.
- `check_kksw_reading.py` (Claude Opus, 17 Dec 2026): checks made while reading arXiv:2607.01210 (identity (36) as printed fails, its corrected form holds to q^400; the end of the major arc); output in `run_log_check_kksw_reading.txt`.
