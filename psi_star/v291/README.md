# Verification scripts for addendum v291

Self-contained verification of `docs/addendum-v291.md` (Lemmas P415–P416, Theorems 340–341, Corollary 160): exact Borel summability of $S(\tau)$ and $S^\sigma(\tau) = S(-\tau)$ at $q = 1$, global $360^\circ$ continuation and exact half-turn involution $\widetilde{J}_0(e^{i\pi}r) = J_2(r),\; \widetilde{J}_2(e^{i\pi}r) = J_0(r)$, exact all-instanton Stokes jumps across both real half-axes, unconditional proof of Observation M86 and $R_{\mathrm{conv}}(B_1) = 2\pi^2/5$, and the resurgent dual-factor law for $\mathcal{O}(e^{-\tau})$ and $G(-1; e^{-\tau})$.

## Files

- `verify_q1_borel.py` — Runs all 6 checks (including 128-bit `python-flint` Arb certification of the $5 + 5$ straight-line descent patches, `[40/40]` Padé–Borel comparisons across all four quadrants, exact Cauchy dispersion and Cauchy–Borel integral checks, Observation M86 to $j = 80$, and dual-factor checks near $\operatorname{Re}\tau = 0$). Imports `psi_star/v214/large_orders.py` and `psi_star/v290/verify_borel_exact.py`.
- `run_log.txt` — Saved output of `python verify_q1_borel.py`.

## How to run

Requires Python 3 with `mpmath`, `numpy`, and `python-flint` (Arb).

```bash
python psi_star/v291/verify_q1_borel.py
```
