# psi_star/v92

Scripts for `docs/addendum-v92.md` (the member y = q at z = −1: the closed form of v85 for the negative half of the Maass waveform as a double sum; Observation M8).

- `forms.py` (mpmath, 60 digits, 30 seconds), output `run_log_forms.txt`:
  - A: Lemma P68 in exact rational arithmetic;
  - B: Theorem 94 (a), C(ζ) from the definitions of v85 against the double sum;
  - C: Theorem 94 (b), (c), the lattice values of the solution of v85 (the rule), k = −3, …, 4, and their three-term relation;
  - D: Theorem 95, the five forms of 𝔐 = (Q)∞ΣQ^{ab}/(Q)_{a+b−1};
  - E: Theorem 96, the function F(x), its equation, the entire function F̃, its values at Qⁱ, the coefficients of F;
  - F: the diagonal 𝔇 against the product and the boundary series.
- `m8.py [order]` (python-flint, exact integer power series; default 3000, order 6000 in 70 seconds), output `run_log_m8.txt` (order 6000): Observation M8, P = −½𝔐, and its two parts (open cone, boundary), all coefficients below the order.
- `structure.py` (sympy, 30 seconds), output `run_log_structure.txt`:
  1. Lemma P69, the two reflections, on a box;
  2. two Bailey pairs relative to a = 1 that would give M8 in one step;
  3. the pair with β_n = qⁿ/(aq;q)_{2n} for general a;
  4. sharp tails of the theta series of the diagonal against the tails of its q-hypergeometric series.

Run: `python3 forms.py > run_log_forms.txt; python3 m8.py 6000 > run_log_m8.txt; python3 structure.py > run_log_structure.txt`.

- `check_further_v92.py` (Claude Opus, 9 Dec 2026): further independent check of the results the first check left out that need no integrals; output in `check_further_v92_log.txt`.
