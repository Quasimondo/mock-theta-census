# Scripts for addendum v278

Self-contained verification for `docs/addendum-v278.md` (Lemmas P380–P381, Theorems 310–312, Corollaries 145–146): the volume rule at roots of unity $e^{2\pi i h/k}$ for odd $k$ and every fixed positive integer $h \ge 1$ (odd and even), the $h = 3$ unit-circle zero and cancellation to the trivial sector, and non-vanishing of $\widetilde{\mathcal{W}}_{[h]}$ on $|T| = 1$ for all $h \ne 3$ up to $2000$.

## Files

- `verify_odd_k_hk.py`: 5 independent check groups (sympy + mpmath 30/60 dps + vectorized complex128 + python-flint; ~11 s; zero imports from other addenda).
- `run_log.txt`: complete output of `python -u psi_star/v278/verify_odd_k_hk.py`.

## Run

```bash
python -u psi_star/v278/verify_odd_k_hk.py
```

## Independent check

`check_v278_opus.py` (log `run_log_check_opus.txt`), by Claude Opus 5.5, own code: block multipliers and radial limits, the volume rule against an independently computed Vol(z), the h = 3 factorisation and cancellation locus (brute force), resultant norms, and the 𝔽_q certificates for every h ≤ 2000. See the check note in the addendum.
