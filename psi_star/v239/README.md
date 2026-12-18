# Addendum v239 code — Cyclotomic content of q-Padé approximants for G_a(z; Q) and irrationality exponents of σ*(1/b), (1/b; 1/b)_∞, W₂(1/b), and L(1/b)

Verification script for [`docs/addendum-v239.md`](../../docs/addendum-v239.md) (Lemmas P320–P322, Theorems 252–254, Observation M100).

## Files

- `cyclotomic_irrationality.py` — 5 self-contained checks using exact integer polynomials (`python-flint` `fmpz_poly`), symbolic algebra (`sympy`), and 400-digit real arithmetic (`mpmath`):
  1. Symbolic verification of Lemma P320 (first-order $q$-difference equation and closed-form diagonal Padé remainder for $G_a(z; Q) = \sum_{n \ge 0} \frac{(Q; Q)_n}{(a; Q)_n} z^n$, $M = 1, 2, 3$) and Lemma P322 ($Q_M(z; 0, Q)$ expansion, $S_{M, M}(r)$ closed form, and palindromic identity for $S_{M, m}(r)$, $M = 2, 3$).
  2. Series identities at $b = 2, 3$ to $< 10^{-220}$ for Euler's $(1/b; 1/b)_\infty = 1 - q G_0(q; q)$, Cohen's $\sigma^*(1/b) = -2q G_0(q; q^2)$, CFLZ $W_2(1/b) = \frac{-2q}{1+q} G_{-q^3}(q; q^2)$, and LNR $L(1/b) = \frac{q}{1+q^2} G_{-q^4}(q; q^2)$.
  3. Theorems 252 ($\sigma^*(1/b)$) and 253 ($(1/b; 1/b)_\infty$): exact degree bounds, exact equality of $\gcd(B, A)$ with the proved cyclotomic product $g_M$, exact integer divisibility, non-proportionality $\Delta_M \neq 0$, observed exponents at $M = 4, 6, 8, 10$, and asymptotic constants $\frac{1025\pi^2}{525\pi^2 - 1622} = 2.842035191173551\ldots$ and $\frac{41\pi^2}{21\pi^2 - 30} = 2.282804450943181\ldots$.
  4. Theorem 254 ($W_2(1/b)$ and $L(1/b)$): exact degree bounds $\deg_q(p_m) \le 4M^2 + 2(s-1)M - m(m+s-1)$ and $D_s(M) = 6M^2 + (s+2)M + (s-3)$, coprimality and divisibility of the double cyclotomic divisor $g_M^{(0)} \cdot g_M^{(1)}$ (window + odd-$d$ congruence), exact integer linear forms at $M = 4, 6, 8, 10$, non-proportionality, and asymptotic constant $\frac{54\pi^2}{21\pi^2 - 134} = 7.274724621191046\ldots$.
  5. Planted rational negative control (replacing $\sigma^*(1/2)$ by its 8-term rational truncation fails the decay hypothesis with $\log_2|\Lambda| > 500$).
- `run_log.txt` — captured output of `python psi_star/v239/cyclotomic_irrationality.py`.

## Running

```bash
python psi_star/v239/cyclotomic_irrationality.py
```
- `check_v239.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v239.txt`.
