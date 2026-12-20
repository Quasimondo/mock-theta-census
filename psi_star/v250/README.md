# psi_star/v250

Verification script for [addendum v250](../../docs/addendum-v250.md): two-variable refinement in $x$ of `v249` Theorem 273, and a direct $q$-series proof of the factor-$2$ radial limits for $P_1$ and $P_3$ at every root of unity (resolving `v249` Remark 2 and Remark 9.4 / Question (4) of the BLR $k = 1$ paper).

## Files

- `proof_blr_habiro.py`: six independent checks covering Lemma P338, Theorem 274 (two-variable congruences mod $(q)_M$ in $\mathbb{Z}[q, q^{-1}, x]$, exact match with the `v249` Theorem 273 quotients at $x = 1$, and univariate congruences up to $M = 20$), exact two-variable double-sum and row-sum power-series identities, Lemma P339 (uniform radial tail-product bound), Theorem 275 (strip-interior decomposition and factor-$2$ radial limits for $P_1$ and $P_3$), and the discontinuous jump at $x = 1$ together with the single-sum $n \ge m$ tail.
- `run_log.txt`: recorded output of `python psi_star/v250/proof_blr_habiro.py`.

## Usage

Run in a Python environment with `sympy` and `mpmath` installed:

```bash
python psi_star/v250/proof_blr_habiro.py
```
- `check_v250.py` (Claude Opus, 20 Dec 2026): independent check, 5 checks; output in `run_log_check_v250.txt`.
