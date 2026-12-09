# psi_star/v195

Script of `docs/addendum-v195.md` (Observation M12 of v101 proved: the double sum for σ\*).

- `m12.py` — 19 checks, about 4 seconds, exact integer power series, no libraries. Lemma P202 (the window sums Ω(M)), Lemma P203 (the recurrence A_j = (1 + Q^{−j−1})A_{j+1} − 2), Lemma P204 (the limit of A_{−κ} + 2κ), Theorem 205 (a), Lemma P205, Lemma P206 with its two formulas for C(Q^j), Theorem 205 (b) = Observation M12 below Q²⁰⁰⁰, Corollary 55 (two sums of tails and the limit in the proof of (b)), Cohen's cone sum for σ\* (classical, quoted from memory), and for k = 1: Lemma P207 (three-term relation, limit, the sums of Theorem 94 (b) of v92 for −4 ≤ k ≤ 4, the cone sums P₁, P₃ as a check that uses Theorem 103) and Corollary 56.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 m12.py > run_log.txt`.

- `check_v195.py` (Claude Opus, 9 Dec 2026): independent check of the whole addendum; output in `run_log_check_v195.txt`.
