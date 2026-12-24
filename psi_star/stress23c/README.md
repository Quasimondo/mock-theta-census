# Stress test round 23c (own code)

Brief: `docs/psi-star-stress-test-brief-v23c.md`. Report: `docs/psi-star-stress-test-v23c.md`.
Nothing from `psi_star/v189` … `v232` (check scripts included) is imported or copied.
Reused own code and data from earlier rounds: the exact-series functions of round 4b (`psi_star/stress4b/core4b.py`,
copied into `p1.py`), the coefficients beta_j fitted in round 4b (`psi_star/stress4b/fits_cache.txt`, 120 values,
820 digits) and alpha_j fitted in round 5 (`psi_star/stress5/own_layers.pkl`, key (1, 0, 1), 80 values, 300 digits).
Their accuracy is measured in `p1.py`/`p3.py`: beta_j by parity (relative 1e-45 at j = 60, 1e-12 at j = 90, 1e-4 at
j = 100); alpha_0..4 against the exact values of the note (1e-120).

| script | what |
|---|---|
| `p1.py` | exact OE(n), c(n), p(n), V1(n) to n = 32999 (control: Ramanujan's identity on all coefficients); Theorem 231, Corollary 82 (a) along both subsequences, Theorem 233, Corollary 91 (c), Corollary 83 (a), Theorem 243 and Corollary 97 (n <= 26199, where alpha suffices); `block_243_window`: R4 at consecutive n |
| `p3.py` | Theorem 235 (a) (|beta_j| 0.48^j/j!), the rate of beta_j; Corollary 95 / 97 (c) (the cut M_J against M_80) |

No random numbers are used. `run_all.sh` runs everything (about 3 minutes); `run_log.txt` is the concatenated output.
