# `psi_star/v282` — Verification for Addendum v282

Verification script for `docs/addendum-v282.md` (Wheeler's full-lattice partner of fifth-order $f_0$, unconditional proof of both unary-theta closed forms for $f_0 + 2\psi_0$ and $f_1 + 2\psi_1$, and non-modularity / non-Jacobi-modularity of the bilateral $z$-family $\mathcal{B}(z; q)$).

## Files

- `verify_bilateral_zfamily.py` — self-contained verification of Lemma P392, Theorem 323, Lemma P393, Theorem 324 (including exact integer $q$-series equality to $q^{180}$, exceeding the Sturm bound $144$ on $\Gamma_1(20) \cap \Gamma_0(160)$), Lemma P394, Theorem 325, and Corollaries 150–151.
- `run_log.txt` — captured output of `python psi_star/v282/verify_bilateral_zfamily.py`.

## Running

```bash
python psi_star/v282/verify_bilateral_zfamily.py
```

Requires `sympy` and `mpmath`.
