# Addendum v240 code — Quasi-periodic rationality congruence for third-order mock theta functions ψ(±1/b), φ(±1/b), ν(±1/b), false theta Ψ₃(1/b), and sharpened window bound for W₂(1/b) and L(1/b)

Verification script for [`docs/addendum-v240.md`](../../docs/addendum-v240.md) (Lemmas P323–P324, Theorems 255–257).

## Files

- `mock_theta_irrationality.py` — 5 self-contained checks using exact integer polynomials (`python-flint` `fmpz_poly`), symbolic algebra (`sympy`), and 400-digit real arithmetic (`mpmath`):
  1. Symbolic verification of Lemma P323 (first-order $q$-difference equation, closed-form $[M/M]$ Padé remainder for $H_{u_0}(z; Q) = \sum_{n \ge 0} (u_0; Q)_n z^n$ at $M = 1, 2, 3$, and exact $p$-step quasi-periodic recursion for $p = 1, 2, 3, 4$).
  2. Series identities at $b = 2, 3$ to $< 10^{-220}$ for all six third-order mock theta values $\psi(\pm 1/b)$, $\phi(\pm 1/b)$, $\nu(\pm 1/b)$ and Ramanujan's false theta value $\Psi_3(1/b)$.
  3. Theorem 255 ($\mu(\psi(\pm 1/b)), \mu(\phi(\pm 1/b)), \mu(\nu(\pm 1/b)) \le 3$): exact degree bounds, exact Gauss-identity degree formulas, exact polynomial and integer divisibility by $g_M$ at $M = 4, 6, 8, 10$ ($b = 2$, plus spot check at $b = 3$), non-proportionality, and $\mu_{\mathrm{obs}} < 3$.
  4. Theorem 256 ($\mu(\Psi_3(1/b)) \le 7/3$): exact $\deg(g_M) = M^2$, exact equality $\gcd(B, A) = \pm g_M$, and $\mu_{\mathrm{obs}} \to 7/3$.
  5. Lemma P324 & Theorem 257: exhaustive check of the residue inequality for all $p \le 30$, exact polynomial and integer divisibility by $g_M^{(0, \mathrm{sharp})} g_M^{(1)}$ for $W_2(1/2)$ and $L(1/2)$ at $M = 4, 6, 8, 10$, asymptotic constant $\frac{18\pi^2}{7(\pi^2 - 6)} = 6.5585471058\ldots$, and planted rational negative control for $\psi(1/2)$.
- `run_log.txt` — captured output of `python psi_star/v240/mock_theta_irrationality.py`.

## Running

```bash
python psi_star/v240/mock_theta_irrationality.py
```
- `check_v240.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v240.txt`.
