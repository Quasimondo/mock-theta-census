# Addendum v290 verification & 128-bit Arb certification

Verifies `docs/addendum-v290.md` (**Lemmas P412–P414**, **Theorems 338–339**, **Corollary 159**): exact Borel summability of the two saddle series $S_+, S_-$ of $\mathcal{O}(-q)$ at $q = -1$, exact analytic continuation of $K_+, K_-$ to the $360^\circ$ cut plane $\mathbb{C} \setminus i\mathbb{R}_{\le 0}$, exact Stokes multiplier $+i$ across $\arg\xi = +\pi/2$, and the exact resurgent dual-factor law (proving `v226` Observations M93–M94, `v228` Observation M95, `v227` §8 items 2–3, `v228` §8 items 1 & 3, and `v229` §6 items 1 & 3).

## Files
- `verify_borel_exact.py`: 5 check groups combining 128-bit `python-flint` Arb descent certificates (14 patches for $I_-$ on $[-88^\circ, 268^\circ]$, 15 patches for $I_+$ on $[0.2^\circ, 235.5^\circ]$) with independent `mpmath` Faddeev-$\Phi_b$ quadrature and Padé–Borel summation (`[40/40]` from exact $\beta_j$, $j \le 80$, imported from `psi_star/v214/large_orders.py`).
- `run_log.txt`: full stdout log of `python -u psi_star/v290/verify_borel_exact.py`.

## Usage
```bash
python -u psi_star/v290/verify_borel_exact.py
```
