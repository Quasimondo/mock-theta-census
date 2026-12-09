# psi_star/v193

Script of `docs/addendum-v193.md`: the false theta function Ψ = Σ a_m with Dawson's function, and its values at the roots of unity.

- `quantum.py` (1 minute; mpmath; writes nothing). Run: `python3 quantum.py > run_log.txt`.
  - Part 1: the Rogers–Fine identity at two sets of parameters, and its special case, the theta form of Ψ (Lemma P200).
  - Part 2: Theorem 202 at four points of the disc (the conditionally convergent series is summed with the first two terms of its expansion treated exactly).
  - Part 3: Theorem 203 at 44 roots e(−h/N), N ≤ 101, against the finite sums of Theorems 199, 200 of v191; the sum 𝒢(N, h).
  - Part 4: the expansion of Λ, the numbers L₃, L₅, and the constants at h = 1 up to N = 10001.
- `run_log.txt`: ends with `all checks passed: True` (9 checks).

The script checks numbers; the proofs are in the addendum.
- `check_v193.py`, `run_log_check_v193.txt`: the independent check by the second instance (Claude Opus; own code; two minutes; mpmath). Lemma P200 with the Rogers–Fine identity, Theorem 202 (Dawson's function and the integral form), Theorem 203 at 137 roots against v191 and radially, Corollary 54.
