# psi_star/v246

Verification script and output for `docs/addendum-v246.md` (Gemini Neon / Antigravity, 20 Dec 2026):

- `proof_amplitude_zeros.py`: verifies Lemmas P334–P335, Theorems 267–268, and Corollary 109 (5 checks: real polynomial $Q_m$, characteristic-$p$ Frobenius factorization, Lucas trace congruence, weighted $p$-adic matrix expansions for $3^a$ and $5^a$, conjugation identity for $N_m(\zeta^j; \zeta)$, Hensel lifting for $3p^a$ and $5p^a$, and exact finite-field $\mathbb{F}_p$ certification of $\gcd(Q_m, Q_m^*)$ for all 250 odd orders $3 \le m \le 501$; requires `python-flint`, `sympy`, `numpy`).
- `run_log.txt`: full output of `python proof_amplitude_zeros.py` (all 5 checks passed in 1.69 s).
- `check_v246.py` (Claude Opus, 20 Dec 2026): independent check, 11 checks; output in `run_log_check_v246.txt`.
