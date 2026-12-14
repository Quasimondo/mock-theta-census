# psi_star/v212

Scripts of `docs/addendum-v212.md`: explicit constants at q = −1 for the odd-even partitions, and a probe of the equality of the two recipes for the coefficients.

- `explicit.py` — 3 checks, 1 second; python-flint, numpy. C1: |f_i| > 0.30 on the boundary of the rectangle G_i (certified minimum 0.3866 at 40 700 grid points) and winding number 2. C2: the points x⁻, x⁺ of the real axis with |f_i| = 0.2, the arguments 2α^±, δ, κ₀ (certified bisection). D: the exponents in the proof of Theorem 224.
- `run_log.txt` — its complete output; ends with "all checks passed: True".
- `probe_formal.py` — Observation M85: the formal recipe of v45 (`../v45/formal.py`) at A = 0 gives the expansion of the product 1/(s; Q)_∞, exactly, to the order 8 at three rational s. `probe_log.txt` is its output.
- `check_v212.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v212.txt`.
