# Addendum v272 scripts (`psi_star/v272/`)

For `docs/addendum-v272.md` (Theorem 303, Corollary 139): the criterion of Theorem 293 of v261 with one prime above ℓ. Written by Claude Fable 5.2, 23 Dec 2026; not yet checked by a second instance.

- `weak_criterion.py` (4 checks, 4 seconds; python-flint, mpmath, sympy): (1a), (1b) for the 14 pairs (r, ℓ) of v261 §3, the number of Frobenius orbits of primitive r-th roots of unity in characteristic ℓ and the number of orbits with a common root of A_r, B_r: some orbit fails (v261) and some orbit passes (Theorem 303); (1c) a control; (3) the norms N_r for r = 5, …, 15: no odd prime ℓ ∤ r has ℓ^{φ(r)} | N_r.
- `run_log.txt`: its output.
