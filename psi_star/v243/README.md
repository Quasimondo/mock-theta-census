# v243: Global iteration-count optimization, negative base q = -1/b, and all seven third-order mock theta functions

Verification code for `docs/addendum-v243.md` (Lemma P328, Theorems 261–262, Corollary 105).

## Files

- `opt_and_third_order.py` — self-contained verification script with 5 checks:
  1. **Check 1 (Lemma P328):** Symbolic verification (`sympy`) of the $F_c(z; Q)$ $q$-difference equation, diagonal $[M/M]$ Padé vanishing and closed-form remainder ($M = 1, 2, 3$), the exact polynomial identity for $R(u)$ in the Eisenstein-resonance generating-function proof ($s = 0, 1, 2, 3$), negative-base cyclotomic evaluation bounds $|\log_b |\Phi_d(-b)| - \varphi(d)|$, and consecutive-term ratio bounds at $|b| \ge 2$.
  2. **Check 2 (Theorem 261):** Exact analytic certificates of global $\kappa$-optimality on $(0, \infty)$ for all five families (Euler's product $\kappa^* = 3/2$; Cohen's $\sigma^*$ $\kappa^* = 3/2$; $\psi, \phi, \nu$ $\kappa^* = 1$; $\Psi_3$ $\kappa^* = 1$; and $W_2, L$ improved at $\kappa^* = 0.9347817951\ldots$ from $6.5585\ldots$ to $6.5037980901\ldots$), fine-grid numerical cross-check, and exact `python-flint` degree, divisibility, and linear-form checks at $q = \pm 1/2$ for $W_2, L, (q; q)_\infty, \sigma^*$.
  3. **Check 3 (Theorem 262):** 110-digit verification of the first-order Rogers–Fine representations of $f(\pm 1/b)$, $\omega(\pm 1/b)$, $\chi(\pm 1/b)$, and $\rho(\pm 1/b)$ at $b = 2, 3$.
  4. **Check 4 (Theorem 262):** Exact `python-flint` divisibility and full gcd exhaustion for $f(q)$ and $\omega(q)$ ($M = 4, 6, 8, 10, 12$), plus integer linear forms at $b = \pm 2, \pm 3$.
  5. **Check 5 (Theorem 262):** Exact `python-flint` divisibility in $\mathbb{Z}[\omega_3][q]$ by the double disjoint cyclotomic product $g_M = g_M^{(0)} g_M^{(1)}$ for $\chi(q)$ and $\rho(q)$ ($M = 6, 12, 18, 24$), degree asymptotics up to $M = 2000$ ($\frac{5}{48} M^2$ and $\frac{5}{24} M^2$), exact $\mathbb{Z}[\omega_3]$ linear forms at $b = \pm 2, \pm 3$ yielding $\mu \le \frac{168}{53} = 3.1698\ldots$, and a planted-rational negative control.
- `run_log.txt` — captured output of running `opt_and_third_order.py`.

## Running

```bash
source /home/mario/venvs/general/bin/activate
python psi_star/v243/opt_and_third_order.py
```
- `check_v243.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v243.txt`.
