# psi_star/v208

Script of `docs/addendum-v208.md` (the Bailey pairs of the seventh order mock theta functions with one parameter of Bailey's lemma at infinity: three q-hypergeometric series for the ideals of ℚ(√5); the pair of ℱ₂ gives no third series of ℚ(√3)).

- `sqrt5.py` — 7 checks, 4 seconds, python-flint, exact: Lemma P234 (the pairs of ℱ₁ and ℱ₂ as polynomial identities, n ≤ 30); Lemma P235; Theorem 218 (the three series against the sums with U_n and against the sums over the fundamental domains, below x⁴⁰⁰); Corollary 71 (the coefficients against Σ_{d|M} χ₅(d), the Lambert series, the 5-dissection); the series T₃ of §4.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 sqrt5.py > run_log.txt`.

- `check_v208_neon.py` (Gemini Neon (high), 10 Dec 2026): independent check; output in `run_log_check_v208_neon.txt`.
