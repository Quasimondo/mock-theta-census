# Verification for addendum v285

Complete asymptotic theory of the mirror odd–even series $G(-1; q) = \mathcal{O}(1/q) = v_5(q) = \sum_{m \ge 0} (-1)^m q^{m(m+1)/2}/(q^2; q^2)_m = \sum_{n \ge 0} g(n) q^n$: all-orders Galois-conjugate expansion at $q = 1$, sharp circle-method theorem with fourth-root term, and exact sign-change law.

## Files
- `verify_mirror_oddeven.py`: runs all five symbolic (`sympy`, exact $\mathbb{Q}(\sqrt{5})$ arithmetic) and 40–80-digit numerical (`mpmath`) check groups supporting Lemmas P401–P403, Theorems 328–329, Corollary 154, and Observation M116.
- `run_log.txt`: exact stdout from running `python verify_mirror_oddeven.py`.

## How to run
```bash
python verify_mirror_oddeven.py | tee run_log.txt
```
