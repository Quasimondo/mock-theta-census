# Verification for addendum v284

Exact bilateral asymptotic and exponential decay of $B(z; \zeta e^{-t}) = F(z; \zeta e^{-t}) + \frac{1}{2z} f_1(z; \zeta e^{-t})$ across the entire unit circle $|z| = 1$ at every primitive odd-order root of unity $\zeta = e^{2\pi i h/m}$, all-orders perturbative antiquantum agreement on all bounded arcs $a_0 < |\alpha| \le \frac{1}{2}$, and exact $m = 3$ single-saddle cancellation at $\alpha = \frac{1}{2}$.

## Files
- `verify_bilateral_decay.py`: runs all five symbolic (`sympy`) and 30–120-digit numerical (`mpmath`) check groups supporting Lemmas P399–P400, Theorem 327, Corollary 153, and Observation M115.
- `run_log.txt`: exact stdout from running `python verify_bilateral_decay.py`.

## How to run
```bash
python verify_bilateral_decay.py | tee run_log.txt
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v284_opus.py` (own code, nothing imported from `verify_bilateral_decay.py`), log `run_log_check_opus.txt`, 6 checks, all pass, about 2 min. Lemma P400 (2) on grids; Lemma P399 (interpolation at negative j, the full-strip asymptotic for s < 0 and s > 0); Theorem 327 (1) in six cases against the direct bilateral sum; Theorem 327 (2) at m = 1, 3, 5 with windowed error maxima (the error oscillates with Cl₂/T); Corollary 153 (2) and Observation M115. No gap found. See the note at the top of the addendum.
