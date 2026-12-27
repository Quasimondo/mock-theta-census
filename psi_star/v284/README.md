# Verification for addendum v284

Exact bilateral asymptotic and exponential decay of $B(z; \zeta e^{-t}) = F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t})$ across the entire unit circle $|z| = 1$ at every primitive odd-order root of unity $\zeta = e^{2\pi i h/m}$, all-orders perturbative antiquantum agreement on all bounded arcs $a_0 < |\alpha| \le \frac{1}{2}$, and exact $m = 3$ single-saddle cancellation at $\alpha = \frac{1}{2}$.

## Files
- `verify_bilateral_decay.py`: runs all five symbolic (`sympy`) and 30–120-digit numerical (`mpmath`) check groups supporting Lemmas P399–P400, Theorem 327, Corollary 153, and Observation M115.
- `run_log.txt`: exact stdout from running `python verify_bilateral_decay.py`.

## How to run
```bash
python verify_bilateral_decay.py | tee run_log.txt
```
