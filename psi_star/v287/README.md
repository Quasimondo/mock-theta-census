# Scripts for addendum v287

Resolves `docs/addendum-v54.md` §4 item 3 (`docs/addendum-v38.md` §7 item 5): orders 7 and 11 (and general prime orders $p \ge 5$) outside the unit disc via `v53` Proposition P7, together with self-contained $q$-reversal Bailey-pair proofs of Ramanujan's three seventh-order mock theta functions $\mathcal{F}_0(1/q), \mathcal{F}_1(1/q), \mathcal{F}_2(1/q)$.

## Files
- `verify_orders7_11.py`: runs all four check groups (general-prime character & sine-sum proof of Lemma P406; Order-7 and Order-11 S-laws above and below the real axis to 30+ digits for Theorem 333; symbolic $\mathbb{Z}[q]$ check of Lemma P407; exact integer power-series check to $q^{150}$ and direct complex $|q| > 1$ evaluation of $\mathcal{F}_0, \mathcal{F}_1, \mathcal{F}_2$ for Theorem 334 and Corollary 156).
- `run_log.txt`: complete output of `python verify_orders7_11.py`.

## Requirements
Python 3 with `sympy` and `mpmath`.

## Running
```bash
python verify_orders7_11.py
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v287_opus.py` (own code, nothing imported from `verify_orders7_11.py`; python-flint exact series to q²⁰⁰, mpmath at 35 digits), log `run_log_check_opus.txt`, 16 checks, all pass, 71 s. Lemma P406 for all primes below 60; the S-laws above the axis tested from scratch at orders 5, 7 (raw q-series) and 11 (Zagier's double sum), with N⁽ᵖ⁾ by my own quadrature; the false theta vectors below the axis for p = 5, 7, 11; Lemma P407, the three Bailey pairs and Theorem 334 exactly; Corollary 156 by direct summation at |q| > 1. No gap. Literature for Theorem 334 filed as L19.
