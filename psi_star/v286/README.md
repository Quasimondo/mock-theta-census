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

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v286_opus.py` (own code, nothing imported from `verify_v54_outside.py`; python-flint exact series to q¹⁶⁰ and mpmath at 40 digits), log `run_log_check_opus.txt`, 22 checks, all pass, 2 s. Lemma P404 (1) from the q-binomials; both Bailey pairs; the Bailey sums of Theorem 330 term by term; f⋆ = f; (†) and (RF) at random complex parameters; Lemma P405 (a)–(c) and the quoted Entry 9.5.1 at three complex (w, Q); Theorem 331; Theorem 332 (1)–(4); all ten rows of Corollary 155 inside (exact) and outside (direct summation at three points with |q| > 1, against v53 Theorem 35). No gap. Corrected in the addendum: Ramanujan's f(1/q) has the denominator (−q;q)²∞ (the remark after Theorem 331); the ten Φ/Ψ identities are Andrews–Garvan's (3.1)_R–(3.10)_R, proved through Hickerson's (0.9), (0.10).
