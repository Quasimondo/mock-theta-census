# psi_star/v105

Scripts of `docs/addendum-v105.md`.

- `components.py [order] [kmax]` — exact power series (python-flint; the weights by sympy). For every k from 2 to kmax, every ℓ, every odd α ≤ 2k + 1 and both families of series (A_α from the Bailey pair relative to 1, B_α from the pair relative to q):
  - the series against its Hecke form (Theorem 113);
  - the series against the positive cone sum of the component (α, β) plus the Laurent polynomial of Corollary 9;
  - the rule of v101 applied to the series against the negative cone sum plus the same Laurent polynomial at 1/Q (Observation M15).
  The last line of the output is `all equal` or the number of failures.
- `run_log.txt` — complete output of `python3 components.py 300 3` (about two minutes). `run_log_k4.txt` — `python3 components.py 100 4`.
- `alpha3.py [order]` — k = 2, the components with α = 3: A. the two components as Rogers' series times the single sums 𝔴_± (Theorem 114 with Observation M15) and the inverse form; B. Theorem 115 (the pairings as characters of M(5,7) with second index 2); C. the finite identities of Lemma P84; D. the weights as Taylor coefficients of one function. `run_log_alpha3.txt` — output at order 300.
- `ternary.py [R]` — §5: Rogers' products as theta series, the isometry of Lemma P85, and the comparison of the two lattice measures on the box |M|, |Y|, |X| ≤ R. `run_log_ternary.txt` — output for R = 60.

Needs python-flint and sympy.
