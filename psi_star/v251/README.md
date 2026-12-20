# psi_star/v251

Verification script for [addendum v251](../../docs/addendum-v251.md): Habiro congruences and radial limits for the full lattice sequences $u_{-\kappa}$ (first family, factor $2$) and $V_{-\kappa}$ (second family, factor $1$), a unified master $q$-binomial Habiro congruence recovering Cohen's $\sigma/\sigma^*$ and Kontsevich–Zagier $U(-1; q)$, and all-$k$ Habiro congruences for both BLR families $F_1, F_3$ and $F_2, F_4$.

## Files

- `proof_blr_habiro_allk.py`: six independent checks covering Lemma P340, Theorem 276, Lemma P341, Theorem 277, and Theorem 278 (1)–(2) (both families at $k = 2, 3$ and all $\ell$).
- `run_log.txt`: recorded output of `python psi_star/v251/proof_blr_habiro_allk.py`.
- `check_v251.py`, `run_log_check_v251.txt`: independent check by the second model (Claude Opus; 18 checks, python-flint and numpy, about 45 seconds).

## Usage

Run in a Python environment with `sympy` and `mpmath` installed:

```bash
python psi_star/v251/proof_blr_habiro_allk.py
```
