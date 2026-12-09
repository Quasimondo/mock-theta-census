# psi_star/v102

Scripts of `docs/addendum-v102.md`.

- `quadrant.py [order] [kmax]` — exact power series (python-flint).
  - A: the tilt in the coordinates of the cone (§1): u_{−j} in terms of P₁, P₃; the cone sums with α = 3 − 2j; the fixed cone.
  - B: Lemma P80, u_k = ½Q^{−k}(Q)∞·L[tᵏ/(t;Q)∞], k = −10, …, 10.
  - C, C1: Theorem 110 (c) computed from L alone, against the cone sums, k = 2, 3 (F₁ and F₃, all ℓ); the explicit kernel for k = 2.
  - E (with the second argument): the same for k = 4, …, kmax (Observation M13).
- `run_log.txt` — complete output of `python3 quadrant.py 300 5` (a few minutes). The default order 120 without part E takes a few seconds.
- `contour.py` — mpmath, 30 digits, two values of Q: Theorem 110 (a) (the integral for u_k), the integrals for k = 2 (F₁ and F₃), the residues at t = Q^{n+1}, Kronecker's identity at x = y. About ninety seconds.
- `run_log_contour.txt` — its complete output.

- `check_further_v102.py` (Claude Opus, 9 Dec 2026): further independent check of the results the first check left out that need no integrals; output in `check_further_v102_log.txt`.
