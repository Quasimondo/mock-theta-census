# Scripts for addendum v286

Resolves `docs/addendum-v54.md` §4 items 1, 2, and 4 and `docs/open-questions.md` line 27:
1. Self-contained proofs of $\chi_0(1/q) = 2 - A(q)$, $\chi_1(1/q) = -q B(q)$, and $f^\star(q) = f(q)$ (Lemma P404, Theorem 330).
2. Universal $g_3$ identities and third-order $\omega$ outside the unit disc, both for $\omega(1/q)$ and for $\omega^\star(q) = g_{3,3}(q; q^2)$ matching `v54` Theorem 36 (Lemma P405, Theorem 331).
3. Explicit convergent-both-sides $q$-hypergeometric representations of $\chi_0, \chi_1$ (Theorem 332) and all ten fifth-order mock theta functions (Corollary 155) matching every entry of `v53` Theorem 35 outside $|q| = 1$.

## Files
- `verify_v54_outside.py`: runs all four check groups (symbolic proof of Lemma P404 (1), exact integer power-series checks to $q^{100}$–$q^{150}$, and 45-digit direct complex evaluations inside $|q| < 1$ and outside $|q| > 1$).
- `run_log.txt`: complete output of `python verify_v54_outside.py`.

## Requirements
Python 3 with `sympy` and `mpmath`.

## Running
```bash
python verify_v54_outside.py
```
