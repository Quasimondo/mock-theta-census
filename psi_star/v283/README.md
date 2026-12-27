# Verification for addendum v283

Direct, self-contained proof of `v24` Theorem 17 (evaluating the $z = 1$ and $z = q$ kernel integrals $M_1 = 2i q^{11/60} P J(1/b)$ and $M_0 = 2i q^{29/60} P J(b + 1/b)$ as the fifth-order Mordell integrals $\sqrt{60t/\pi}\,L(2/5, 10t)$ and $\sqrt{60t/\pi}\,L(1/5, 10t)$) without using any fifth-order mock theta transformation laws.

## Files
- `verify_mordell_direct.py`: runs all five symbolic (`sympy`) and 30-digit numerical (`mpmath`) checks supporting Lemmas P395–P398, Theorem 326, and Corollary 152.
- `run_log.txt`: exact stdout from running `python verify_mordell_direct.py`.

## How to run
```bash
python verify_mordell_direct.py | tee run_log.txt
```
